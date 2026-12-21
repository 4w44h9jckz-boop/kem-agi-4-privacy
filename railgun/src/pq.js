'use strict';
// Post-quantum suites for Railgun's note encryption, with no contract or circuit change.
//
// A suite is the hybrid (spec/lean/PQSAP.lean `hybrid`, here railgun/spec/pool.mjs) of
//   - Railgun's key agreement as today: Ed25519 ECDH between blinded viewing keys, the
//     "ciphertext" being the two blinded keys already in CommitmentCiphertext, and
//   - a post-quantum KEM, whose ciphertext travels in `memo` as the envelope
//       suite_id (1 byte) || kem_ciphertext || the engine's own memo bytes,
// combined by SHA3-256 over both secrets, both ciphertexts and the suite id into the AES-256-GCM
// key the engine's note encryption uses. The receiver is `poolReceive` of that hybrid with
// Railgun's note AEAD. The post-quantum KEMs are the wallet crate's (libcrux ML-KEM-768,
// liboqs FrodoKEM-640) through wallet/target/release/kemtool.
//
// `memo` is inside boundParams, whose hash is a public input of the proof, and Transact
// emits it verbatim (railgun/NOTES.md), so the envelope is bound by the proof and reaches
// receivers through the existing event.

const { spawn } = require('child_process');
const crypto = require('crypto');
const path = require('path');
const { engine, REPO_ROOT } = require('./env');
const R = require('./railgun');

const { ByteUtils, ByteLength, TransactNote } = R.E;
const { getNoteBlindingKeys, getSharedSymmetricKey } = engine('utils/keys-utils');
const { hashBoundParamsV2 } = engine('transaction/bound-params');
const { getChainFullNetworkID } = engine('chain/chain');

// Ids from erc/erc-agile-kem-suites.md's experimental range (0xf0 to 0xfe): these suites
// combine Railgun's own key agreement with a post-quantum KEM, so they are not ERC suites,
// and they never appear in an ERC-6538 meta-address.
const SUITES = {
  0xf1: { id: 0xf1, name: 'Railgun ECDH + ML-KEM-768', kem: 'ML-KEM-768', ctBytes: 1088 },
  0xf2: { id: 0xf2, name: 'Railgun ECDH + FrodoKEM-640', kem: 'FrodoKEM-640', ctBytes: 9752 }, // salted FrodoKEM-640-AES (liboqs 0.16.0)
};
const COMBINER_LABEL = Buffer.from('railgun-pq/v1');

const hex = (b) => Buffer.from(b).toString('hex');
const unhex = (h) => Buffer.from(h.replace(/^0x/, ''), 'hex');

// ---------------------------------------------------------------- kemtool, one process
class KemTool {
  constructor() {
    const bin = process.env.KEMTOOL || path.join(REPO_ROOT, 'wallet', 'target', 'release', 'kemtool');
    this.child = spawn(bin, ['--serve'], { stdio: ['pipe', 'pipe', 'inherit'] });
    this.pending = [];
    this.buf = '';
    this.child.stdout.on('data', (d) => {
      this.buf += d.toString();
      let i;
      while ((i = this.buf.indexOf('\n')) >= 0) {
        const line = this.buf.slice(0, i);
        this.buf = this.buf.slice(i + 1);
        const p = this.pending.shift();
        if (p) p(JSON.parse(line));
      }
    });
  }
  request(obj) {
    return new Promise((resolve) => {
      this.pending.push(resolve);
      this.child.stdin.write(`${JSON.stringify(obj)}\n`);
    });
  }
  close() {
    this.child.stdin.end();
  }
}
let kemtool;
const kt = () => (kemtool ||= new KemTool());
const closeKemTool = () => kemtool && kemtool.close();

/** The post-quantum half as a KEM (pool.mjs shape). Coins are 32 random bytes. */
function pqKem(name, timings) {
  return {
    keygen: async (seed) => {
      const r = await kt().request({ op: 'keygen', kem: name, seed: hex(seed) });
      if (r.error) throw new Error(`kemtool refused keygen: ${r.error}`);
      return [unhex(r.pk), unhex(r.sk)];
    },
    encaps: async (pk, seed) => {
      const r = await kt().request({ op: 'encaps', kem: name, pk: hex(pk), seed: hex(seed) });
      if (r.error) throw new Error(`kemtool refused the key: ${r.error}`);
      return [unhex(r.ss), unhex(r.ct)];
    },
    decaps: async (sk, ct) => {
      const r = await kt().request({ op: 'decaps', kem: name, sk: hex(sk), ct: hex(ct) });
      if (timings) timings.push(r.us);
      return r.error ? Buffer.alloc(32) : unhex(r.ss);
    },
  };
}

/**
 * Railgun's key agreement as a KEM: encapsulation is the sender's side (blinding keys from the
 * note's randomness, ECDH with the sender's viewing key); its ciphertext is the pair of blinded
 * keys; decapsulation is the receiver's ECDH with the blinded sender key.
 */
const railgunEcdh = {
  encaps: async (receiverViewingPublicKey, { senderViewingKeyPair, random, senderRandom }) => {
    const k = await getNoteBlindingKeys(senderViewingKeyPair.pubkey, receiverViewingPublicKey, random, senderRandom);
    const ss = await getSharedSymmetricKey(senderViewingKeyPair.privateKey, k.blindedReceiverViewingKey);
    return [ss, k];
  },
  decaps: async (viewingPrivateKey, k) => getSharedSymmetricKey(viewingPrivateKey, k.blindedSenderViewingKey),
};

/** The combiner: SHA3-256 over the suite id, both secrets and both ciphertexts. */
function combiner(suiteId) {
  return (ssEcdh, ssPq, ctEcdh, ctPq) => {
    if (!ssEcdh) return Buffer.alloc(32); // ECDH refused (invalid point): a key that opens nothing
    return crypto
      .createHash('sha3-256')
      .update(COMBINER_LABEL)
      .update(Buffer.from([suiteId]))
      .update(Buffer.from(ssEcdh))
      .update(Buffer.from(ssPq))
      .update(Buffer.from(ctEcdh.blindedSenderViewingKey))
      .update(Buffer.from(ctEcdh.blindedReceiverViewingKey))
      .update(Buffer.from(ctPq))
      .digest();
  };
}

/**
 * Railgun's note AEAD (AES-256-GCM over the note fields and the memo text, as the engine does)
 * in pool.mjs's shape: `enc` gives the CommitmentCiphertext fields, `dec` the note or null.
 */
function railgunAead(ctx) {
  return {
    enc: async (key, { note, senderMasterPublicKey, senderViewingPrivateKey }) =>
      note.encryptV2(R.TXID_V2, key, senderMasterPublicKey, note.senderRandom, senderViewingPrivateKey),
    dec: async (key, sealed) => {
      try {
        const note = await TransactNote.decrypt(
          R.TXID_V2, ctx.chain, ctx.user.addressData, sealed.ciphertext, key, sealed.memo, sealed.annotationData,
          ctx.user.viewingKeyPair.privateKey, sealed.blindedReceiverViewingKey, sealed.blindedSenderViewingKey,
          false, false, ctx.tokenDataGetter, sealed.blockNumber, undefined,
        );
        if (ByteUtils.nToHex(note.hash, ByteLength.UINT_256) !== ByteUtils.formatToByteLength(sealed.hash, ByteLength.UINT_256)) return null;
        return note;
      } catch {
        return null;
      }
    },
  };
}

/** Splits a memo into (suite, kem ciphertext, the engine's memo), or null if it is not an envelope. */
function parseEnvelope(memoHex) {
  const m = unhex(memoHex || '0x');
  if (m.length < 1) return null;
  const s = SUITES[m[0]];
  if (!s || m.length < 1 + s.ctBytes) return null;
  return { suite: s, ct: m.subarray(1, 1 + s.ctBytes), engineMemo: `0x${hex(m.subarray(1 + s.ctBytes))}` };
}

// ---------------------------------------------------------------- sender

/**
 * Replaces the ciphertext of output `index` of an unsigned engine request (before it is signed
 * and proved) with the hybrid suite's, and recomputes the bound parameters' hash. The note
 * commitment does not depend on the ciphertext, so the other public inputs are unchanged.
 */
async function hybridizeOutput({ request, index, note, sender, receiverPq, suiteId }) {
  const pool = await import('../spec/pool.mjs');
  const suite = SUITES[suiteId];
  const K = pool.hybrid(railgunEcdh, pqKem(suite.kem), combiner(suiteId));
  const coins = [{ senderViewingKeyPair: sender.viewingKeyPair, random: note.random, senderRandom: note.senderRandom }, crypto.randomBytes(32)];
  const [key, [ctEcdh, ctPq]] = await K.encaps([note.receiverAddressData.viewingPublicKey, receiverPq.pk], coins);
  const sealed = await railgunAead({}).enc(key, { note, senderMasterPublicKey: sender.addressKeys.masterPublicKey, senderViewingPrivateKey: sender.viewingKeyPair.privateKey });
  const { noteCiphertext, noteMemo, annotationData } = sealed;
  const memo = Buffer.concat([Buffer.from([suiteId]), ctPq, unhex(ByteUtils.hexlify(noteMemo, false))]);
  request.boundParams.commitmentCiphertext[index] = {
    ciphertext: [
      ByteUtils.hexlify(`${noteCiphertext.iv}${noteCiphertext.tag}`, true),
      ByteUtils.hexlify(noteCiphertext.data[0], true),
      ByteUtils.hexlify(noteCiphertext.data[1], true),
      ByteUtils.hexlify(noteCiphertext.data[2], true),
    ],
    blindedSenderViewingKey: ByteUtils.hexlify(ctEcdh.blindedSenderViewingKey, true),
    blindedReceiverViewingKey: ByteUtils.hexlify(ctEcdh.blindedReceiverViewingKey, true),
    memo: `0x${hex(memo)}`,
    annotationData: ByteUtils.hexlify(annotationData, true),
  };
  request.publicInputs.boundParamsHash = hashBoundParamsV2(request.boundParams);
  return { memoBytes: memo.length, envelopeBytes: 1 + ctPq.length };
}

// ---------------------------------------------------------------- receiver

/**
 * A Railgun user with post-quantum keys for the given suites: from random seeds in memory, or
 * derived from `seed` (hex) and `label` when given.
 */
async function addPqKeys(user, suiteIds, seed, label) {
  user.pq = {};
  for (const id of suiteIds) {
    const coins = seed ? crypto.createHash('sha256').update(Buffer.from(seed, 'hex')).update(`railgun pq/${label}/${id}`).digest() : crypto.randomBytes(32);
    const [pk, sk] = await pqKem(SUITES[id].kem).keygen(coins);
    user.pq[id] = { pk, sk };
  }
  return user;
}

/**
 * Trial-decrypts a commitment for a PQ-aware user: a Transact commitment whose memo is an
 * envelope of a suite the user holds goes through `poolReceive(hybrid, aead)`; anything else
 * through today's decryption (R.tryDecrypt). Returns {note, ms, suite, kemUs}.
 */
async function tryDecryptPq(user, chain, commitment, tokenDataGetter) {
  const t0 = process.hrtime.bigint();
  const env = commitment.commitmentType === R.E.CommitmentType.TransactCommitmentV2 ? parseEnvelope(commitment.ciphertext.memo) : null;
  if (env && user.pq && user.pq[env.suite.id]) {
    const pool = await import('../spec/pool.mjs');
    const kemUs = [];
    const K = pool.hybrid(railgunEcdh, pqKem(env.suite.kem, kemUs), combiner(env.suite.id));
    const c = commitment.ciphertext;
    const blinded = {
      blindedSenderViewingKey: ByteUtils.hexStringToBytes(c.blindedSenderViewingKey),
      blindedReceiverViewingKey: ByteUtils.hexStringToBytes(c.blindedReceiverViewingKey),
    };
    const sealed = { ...c, ...blinded, memo: env.engineMemo, hash: commitment.hash, blockNumber: commitment.blockNumber };
    const note = await pool.poolReceive(K, railgunAead({ chain, user, tokenDataGetter }), [user.viewingKeyPair.privateKey, user.pq[env.suite.id].sk], { kemCt: [blinded, env.ct], sealed });
    if (note) return { note, ms: Number(process.hrtime.bigint() - t0) / 1e6, suite: env.suite.id, kemUs: kemUs[0] };
  }
  const r = await R.tryDecrypt(user, chain, commitment);
  return { ...r, ms: Number(process.hrtime.bigint() - t0) / 1e6, suite: null };
}

// ---------------------------------------------------------------- addresses and the version 3 commitment

const { bech32m } = require('@scure/base');

/** The suite list's format version, and the commitment's (erc/erc-agile-kem-suites.md, Section 4). */
const LIST_V1 = 0x01;
const COMMITMENT_V3 = 0x03;
/** The commitment's length: the version byte and 30 bytes of SHA3-256. */
const COMMITMENT_LEN = 31;
/**
 * The commitment's domain label. The construction is the ERC's version 3 commitment; the label
 * differs from its "pqsap/meta/v1" because the committed bytes are a Railgun suite list, not an
 * ERC meta-address, so neither can be read as the other under one commitment.
 */
const COMMITMENT_LABEL = 'pqsap/railgun/suites/v1';
/** Each suite's post-quantum public key length. */
const PK_BYTES = { 0xf1: 1184, 0xf2: 9616 };
/** The reserved suite ids (the profile's reserved_ids), which a list must not carry. */
const RESERVED = new Set([0x00, 0xff]);
/** The address version that carries a commitment, after today's version 1. */
const ADDRESS_V2 = 0x02;
/** Today's address fields after the version byte: master public key, network id, viewing public key. */
const V1_FIELDS = 32 + 8 + 32;

/**
 * The suite list a receiver delivers off chain, in its order of preference:
 * 0x01 || n || (id || u16be(len) || pk)*.
 */
function suiteListBytes(user, order) {
  const ids = order || Object.keys(user.pq).map(Number);
  const parts = [Buffer.from([LIST_V1, ids.length])];
  for (const id of ids) {
    const pk = Buffer.from(user.pq[id].pk);
    const len = Buffer.alloc(2);
    len.writeUInt16BE(pk.length);
    parts.push(Buffer.from([id]), len, pk);
  }
  return Buffer.concat(parts);
}

/** 0x03 || SHA3-256("pqsap/railgun/suites/v1" || list)[0..30]. */
function commitment(listBytes) {
  const h = crypto.createHash('sha3-256').update(COMMITMENT_LABEL).update(listBytes).digest();
  return Buffer.concat([Buffer.from([COMMITMENT_V3]), h.subarray(0, COMMITMENT_LEN - 1)]);
}

/**
 * Decodes a suite list, as the ERC decodes a meta-address: the version must be 1 (a value that
 * is itself version 3 is a commitment, not a list), at least one entry, distinct ids, no reserved
 * id, the right key length for a suite this wallet knows, no trailing bytes. Unknown suites are
 * skipped.
 * Returns { suites: [{ id, pk }], skipped } or throws an Error whose message is the reason.
 */
function decodeSuiteList(b) {
  const bytes = Buffer.from(b);
  if (bytes.length === 0) throw new Error('Empty');
  if (bytes[0] === COMMITMENT_V3) throw new Error('IsCommitment');
  if (bytes[0] !== LIST_V1) throw new Error(`Version(${bytes[0]})`);
  if (bytes.length < 2) throw new Error('Truncated');
  const n = bytes[1];
  if (n === 0) throw new Error('NoEntries');
  let at = 2;
  const suites = [];
  const skipped = [];
  const seen = new Set();
  for (let k = 0; k < n; k += 1) {
    if (at + 3 > bytes.length) throw new Error('Truncated');
    const id = bytes[at];
    const len = bytes.readUInt16BE(at + 1);
    if (at + 3 + len > bytes.length) throw new Error('Truncated');
    const pk = bytes.subarray(at + 3, at + 3 + len);
    at += 3 + len;
    if (seen.has(id)) throw new Error(`Duplicate(${id})`);
    seen.add(id);
    if (RESERVED.has(id)) throw new Error(`Reserved(${id})`);
    if (!SUITES[id]) { skipped.push(id); continue; }
    if (len !== PK_BYTES[id]) throw new Error(`KeyLength(${id},${len})`);
    suites.push({ id, pk });
  }
  if (at !== bytes.length) throw new Error(`Trailing(${bytes.length - at})`);
  return { suites, skipped };
}

function v1Payload(addressData) {
  const mpk = ByteUtils.nToHex(addressData.masterPublicKey, ByteLength.UINT_256, false);
  const vpk = ByteUtils.formatToByteLength(addressData.viewingPublicKey, ByteLength.UINT_256);
  // The network id field, as the engine forms it (chain id xor "railgun").
  const net = Buffer.from(getChainFullNetworkID(addressData.chain), 'hex');
  const rg = Buffer.from('railgun', 'utf8');
  const x = Buffer.alloc(8);
  for (let i = 0; i < 8; i += 1) x[i] = net[i] ^ (rg[i] || 0);
  return Buffer.concat([unhex(mpk), x, unhex(vpk)]);
}

/**
 * Address version 2: today's fields and the version 3 commitment to the suite list (104 bytes).
 * The list itself is delivered off chain. `commitmentBytes` overrides the commitment, for tests.
 */
function encodeAddressV2Commitment(user, order, commitmentBytes) {
  const c = commitmentBytes || commitment(suiteListBytes(user, order));
  const payload = Buffer.concat([Buffer.from([ADDRESS_V2]), v1Payload(user.addressData), c]);
  return { address: bech32m.encode('0zk', bech32m.toWords(payload), 10_000), payloadBytes: payload.length, commitment: c };
}

/** Address version 3: today's fields and the whole suite list (the post-quantum keys in the address). */
function encodeAddressV3Keys(user) {
  const payload = Buffer.concat([Buffer.from([0x03]), v1Payload(user.addressData), suiteListBytes(user)]);
  return { address: bech32m.encode('0zk', bech32m.toWords(payload), 100_000), payloadBytes: payload.length };
}

/** The commitment a version 2 address carries. Throws if it carries none or one of another length. */
function addressCommitment(addressV2) {
  const payload = Buffer.from(bech32m.fromWords(bech32m.decode(addressV2, 10_000).words));
  if (payload[0] !== ADDRESS_V2) throw new Error('NotACommitmentAddress');
  const c = payload.subarray(1 + V1_FIELDS);
  if (c.length !== COMMITMENT_LEN) throw new Error(`CommitmentLength(${c.length})`);
  if (c[0] !== COMMITMENT_V3) throw new Error(`CommitmentVersion(${c[0]})`);
  return c;
}

/**
 * The sender's check of a suite list delivered off chain against the receiver's address (the
 * ERC's Section 4.1): the list is used only if its commitment equals the one in the address the
 * sender holds and it decodes. Returns { ok: true, suites, skipped } or { ok: false, error }.
 */
function openSuiteList(addressV2, listBytes) {
  try {
    const c = addressCommitment(addressV2);
    if (!commitment(listBytes).equals(c)) return { ok: false, error: 'Mismatch' };
    return { ok: true, ...decodeSuiteList(listBytes) };
  } catch (e) {
    return { ok: false, error: String(e.message) };
  }
}

/** The suite a sender uses: the first in the receiver's order that it implements and does not deny. */
function chooseSuite(opened, deny = []) {
  return opened.ok ? opened.suites.find((x) => SUITES[x.id] && !deny.includes(x.id)) || null : null;
}

module.exports = {
  SUITES,
  hybridizeOutput,
  addPqKeys,
  tryDecryptPq,
  parseEnvelope,
  suiteListBytes,
  commitment,
  decodeSuiteList,
  encodeAddressV2Commitment,
  encodeAddressV3Keys,
  addressCommitment,
  openSuiteList,
  chooseSuite,
  COMMITMENT_LABEL,
  COMMITMENT_LEN,
  closeKemTool,
  pqKem,
};
