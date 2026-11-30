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
      return [unhex(r.pk), unhex(r.sk)];
    },
    encaps: async (pk, seed) => {
      const r = await kt().request({ op: 'encaps', kem: name, pk: hex(pk), seed: hex(seed) });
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

// ---------------------------------------------------------------- addresses (scenario 7)

const { bech32m } = require('@scure/base');

/** The suite list a receiver publishes: n || (id || len(2) || pk)*. */
function suiteListBytes(user) {
  const parts = [Buffer.from([Object.keys(user.pq).length])];
  for (const [id, { pk }] of Object.entries(user.pq)) {
    const len = Buffer.alloc(2);
    len.writeUInt16BE(pk.length);
    parts.push(Buffer.from([Number(id)]), len, Buffer.from(pk));
  }
  return Buffer.concat(parts);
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

/** Version 2: today's fields and the SHA3-256 of the suite list (105 bytes). */
function encodeAddressV2Hash(user) {
  const h = crypto.createHash('sha3-256').update(suiteListBytes(user)).digest();
  const payload = Buffer.concat([Buffer.from([0x02]), v1Payload(user.addressData), h]);
  return { address: bech32m.encode('0zk', bech32m.toWords(payload), 10_000), payloadBytes: payload.length, suiteListHash: h };
}

/** Version 3: today's fields and the whole suite list (the post-quantum keys in the address). */
function encodeAddressV3Keys(user) {
  const payload = Buffer.concat([Buffer.from([0x03]), v1Payload(user.addressData), suiteListBytes(user)]);
  return { address: bech32m.encode('0zk', bech32m.toWords(payload), 100_000), payloadBytes: payload.length };
}

/** Decodes a v2 address and checks a suite list against its hash: the list, or null. */
function checkSuiteList(addressV2, listBytes) {
  const d = bech32m.decode(addressV2, 10_000);
  const payload = Buffer.from(bech32m.fromWords(d.words));
  if (payload[0] !== 0x02) return null;
  const h = payload.subarray(payload.length - 32);
  return crypto.createHash('sha3-256').update(listBytes).digest().equals(h) ? listBytes : null;
}

module.exports = {
  SUITES,
  hybridizeOutput,
  addPqKeys,
  tryDecryptPq,
  parseEnvelope,
  suiteListBytes,
  encodeAddressV2Hash,
  encodeAddressV3Keys,
  checkSuiteList,
  closeKemTool,
  pqKem,
};
