#!/usr/bin/env node
'use strict';
// The checklist kit's adapter for this repository's Railgun integration (railgun/): Railgun's own
// contracts and circuits (fetched by railgun/fetch.sh) on one local chain, with the hybrid suites
// of railgun/src/pq.js in the memo. It answers the kit's requests (checklist/README.md, "The
// adapter protocol"), one JSON object per line on stdin and one per line on stdout, with the code
// railgun/scenarios.js runs: R.buildTransfer, PQ.hybridizeOutput, PQ.tryDecryptPq,
// PQ.openSuiteList, PQ.chooseSuite, the contract's validateTransaction and transact, and
// PQ.pqKem (the wallet's kemtool).
//
// The alias suite 0xfe is 0xf1 under another id: the same keys, KEM and ciphertext length, so
// only the suite id in the combiner tells the two apart. It is registered in this process only.
//
// Usage: node checklist/adapters/railgun.js [--network devnode|hardhat]
// Needs railgun/fetch.sh's checkout and wallet/target/release/kemtool. Logs go to stderr.

const path = require('path');
const crypto = require('crypto');
const readline = require('readline');

const RAILGUN = path.resolve(__dirname, '..', '..', 'railgun');
const rq = require('module').createRequire(path.join(RAILGUN, 'package.json'));
const { ethers } = rq('ethers');
const env = rq('./src/env');
const { startChain } = rq('./src/node');
const { deployRailgun } = rq('./src/deploy');
const R = rq('./src/railgun');
const PQ = rq('./src/pq');

const arg = (n, d) => (process.argv.indexOf(`--${n}`) >= 0 ? process.argv[process.argv.indexOf(`--${n}`) + 1] : d);
const NETWORK = arg('network', 'devnode');
const ALIAS = 0xfe;
const ALIAS_OF = 0xf1;
const log = (...a) => console.error('[railgun adapter]', ...a);
const hex = (b) => Buffer.from(b).toString('hex');
const unhex = (h) => Buffer.from(String(h).replace(/^0x/, ''), 'hex');
const jsonable = (x) => JSON.parse(JSON.stringify(x, (_, v) => (typeof v === 'bigint' ? v.toString() : v)));

PQ.SUITES[ALIAS] = { ...PQ.SUITES[ALIAS_OF], id: ALIAS, name: `${PQ.SUITES[ALIAS_OF].name}, under the alias id 0xfe` };

let S = null; // the chain, the contracts, the sender A and the attacker E, made on first use
const receivers = [];
const paid = [];
const openings = [];

async function setup() {
  if (S) return S;
  log(`starting ${NETWORK} and deploying Railgun`);
  const node = await startChain(NETWORK);
  const { signer, provider } = node;
  const chain = { type: 0, id: Number(node.info.chainId) };
  const pkg = env.circuitArtifacts();
  const dep = await deployRailgun(signer, [{ nullifiers: 1, commitments: 2, vkey: pkg.getArtifact(1, 2).vkey }]);
  const { railgun } = dep;
  const A = await R.newUser(chain);
  const E = await R.newUser(chain);
  const reqs = [];
  for (let i = 0; i < 12; i += 1) reqs.push(await R.shieldRequest(signer, A, dep.addresses.token, 10n ** 18n));
  await (await railgun.shield(reqs)).wait();
  const s = { node, signer, provider, chain, dep, railgun, A, E, iface: railgun.interface, from: await signer.getAddress(),
    tokenDataGetter: new (env.engine('token/token-data-getter').TokenDataGetter)(undefined), prover: R.makeProver({}) };
  s.events = await R.fetchCommitments(railgun);
  await R.scan(A, chain, s.events, new R.CommitmentTree());
  s.aNotes = A.notes.slice();
  S = s;
  return s;
}

async function freshTree(s) {
  s.events = await R.fetchCommitments(s.railgun);
  s.tree = new R.CommitmentTree();
  for (const ev of s.events) s.tree.insert(ev.startPosition, ev.commitments.map((c) => (c.hash.startsWith('0x') ? c.hash : `0x${c.hash}`)));
}

async function validate(s, struct) {
  const data = s.iface.encodeFunctionData('validateTransaction', [struct]);
  const v = s.iface.decodeFunctionResult('validateTransaction', await s.provider.call({ to: s.dep.addresses.railgunProxy, from: s.from, data }));
  return { valid: v[0] === true, reason: v[1] };
}

async function mine(s, struct, gasLimit) {
  const data = s.iface.encodeFunctionData('transact', [[struct]]);
  const tx = gasLimit ? await s.signer.sendTransaction({ to: s.dep.addresses.railgunProxy, data, gasLimit }) : await s.railgun.transact([struct]);
  return s.provider.waitForTransaction(tx.hash);
}

const ops = {
  hello: async () => ({
    name: 'railgun',
    protocol: 'Railgun (contracts and circuits fetched by railgun/fetch.sh) with the hybrid suites of railgun/src/pq.js',
    suites: [
      { id: 0xf1, name: PQ.SUITES[0xf1].name },
      { id: 0xf2, name: PQ.SUITES[0xf2].name },
      { id: ALIAS, name: PQ.SUITES[ALIAS].name, alias_of: ALIAS_OF },
    ],
    // kemtool's inputs are 32-byte seeds it expands itself, not the KEMs' own inputs.
    kems: [
      { name: 'ML-KEM-768', descriptor: 'ML-KEM-768', native: false, inputs: { keygen: 32, encaps: 32 } },
      { name: 'FrodoKEM-640', descriptor: 'FrodoKEM-640-AES (salted)', native: false, inputs: { keygen: 32, encaps: 32 } },
    ],
    ops: ['receiver', 'relist', 'describe', 'choose', 'pay', 'scan', 'submit', 'open', 'attacker_spend', 'receiver_spend', 'kem', 'ciphertexts'],
  }),

  // A Railgun user with post-quantum keys for the listed suites; the alias gets 0xf1's keys and
  // is not listed. The address is the version 2 address (the commitment) and the suite list
  // delivered off chain.
  receiver: async (q) => {
    const s = await setup();
    const real = q.suites.filter((id) => id !== ALIAS);
    const u = await PQ.addPqKeys(await R.newUser(s.chain), real);
    if (q.suites.includes(ALIAS)) u.pq[ALIAS] = u.pq[ALIAS_OF];
    const list = PQ.suiteListBytes(u, real);
    const v2 = PQ.encodeAddressV2Commitment(u, real);
    receivers.push({ u, v2: v2.address, order: real });
    return { rid: receivers.length - 1, address: JSON.stringify({ v2: v2.address, list: hex(list) }), list: hex(list) };
  },

  // The receiver's address for another suite list (bytes the kit encodes, which may list suites
  // this wallet does not know): a version 2 address with the receiver's keys and the list's
  // commitment, and the list delivered beside it.
  relist: async (q) => {
    const r = receivers[q.rid];
    if (!r) return { unsupported_or_bad_request: 'no such receiver' };
    const list = unhex(q.list);
    const v2 = PQ.encodeAddressV2Commitment(r.u, r.order, PQ.commitment(list));
    return { address: JSON.stringify({ v2: v2.address, list: hex(list) }), list: hex(list) };
  },

  // The receiver's part of its delivery descriptor: its suites and post-quantum keys in order,
  // and the commitment its version 2 address carries.
  describe: async (q) => {
    const r = receivers[q.rid];
    return { suites: r.order.map((id) => ({ id: `0x${id.toString(16)}`, pk: hex(r.u.pq[id].pk) })), commitment: hex(PQ.addressCommitment(r.v2)) };
  },

  // The sender's check of the delivered list against the address, and its choice.
  choose: async (q) => {
    const a = JSON.parse(q.address);
    const opened = PQ.openSuiteList(a.v2, unhex(a.list));
    const pick = PQ.chooseSuite(opened, q.deny || []);
    return { chosen: pick ? { suite: `0x${pick.id.toString(16)}` } : null, list_check: opened.ok ? 'ok' : opened.error };
  },

  // A transfer from A to the address's receiver under the chosen suite, proved; mined unless
  // `hold` (then `submit` sends it).
  pay: async (q) => {
    const s = await setup();
    const a = JSON.parse(q.address);
    const opened = PQ.openSuiteList(a.v2, unhex(a.list));
    const pick = PQ.chooseSuite(opened, q.deny || []);
    if (!pick) return { refused: opened.ok ? 'no acceptable suite' : opened.error };
    const r = receivers.find((x) => x.v2 === a.v2);
    if (!r) return { unsupported_or_bad_request: 'the adapter pays only receivers it made' };
    await freshTree(s);
    const utxo = s.aNotes.shift();
    if (!utxo) return { unsupported_or_bad_request: 'the sender has no shielded note left' };
    const built = await R.buildTransfer({
      chain: s.chain, sender: s.A, receiver: r.u, tree: s.tree, utxo, tokenAddress: s.dep.addresses.token, value: 4n * 10n ** 17n, prover: s.prover,
      beforeSign: async (request, outputs) => { await PQ.hybridizeOutput({ request, index: 0, note: outputs[0], sender: s.A, receiverPq: { pk: pick.pk }, suiteId: pick.id }); },
    });
    const p = { built, suite: pick.id, memo: built.struct.boundParams.commitmentCiphertext[0].memo, commitment: null };
    if (!q.hold) {
      const rcpt = await mine(s, built.struct);
      if (rcpt.status !== 1) return { refused: 'the transfer reverted' };
      const ev = (await R.fetchCommitments(s.railgun)).filter((e) => e.txid === rcpt.hash.replace(/^0x/, '') || e.transactionHash === rcpt.hash).pop();
      p.commitment = ev.commitments[0];
    }
    paid.push(p);
    return { pid: paid.length - 1, suite: pick.id, envelope: p.memo.replace(/^0x/, ''), mined: !q.hold };
  },

  // The receiver's trial decryption of the mined commitment, with its memo replaced.
  scan: async (q) => {
    const s = await setup();
    const p = paid[q.pid];
    if (!p.commitment) return { unsupported_or_bad_request: 'not mined' };
    const c = structuredClone(p.commitment);
    c.ciphertext.memo = `0x${q.envelope}`;
    try {
      const r = await PQ.tryDecryptPq(receivers[q.rid].u, s.chain, c, s.tokenDataGetter);
      return r.note ? { found: true, suite: r.suite, note_state: 'opened', note: String(r.note.value) } : { found: false };
    } catch (e) {
      return { error: String(e.message || e).slice(0, 200) };
    }
  },

  // The held transaction with its memo replaced: validateTransaction, then sent. A refused one
  // is sent with a fixed gas limit and must revert or be rejected at submission.
  submit: async (q) => {
    const s = await setup();
    const p = paid[q.pid];
    const struct = structuredClone(p.built.struct);
    struct.boundParams.commitmentCiphertext[0].memo = `0x${q.envelope}`;
    const v = await validate(s, struct);
    try {
      const rcpt = await mine(s, struct, v.valid ? undefined : 3_000_000);
      if (rcpt.status === 1 && !p.commitment) {
        const ev = (await R.fetchCommitments(s.railgun)).filter((e) => e.txid === rcpt.hash.replace(/^0x/, '') || e.transactionHash === rcpt.hash).pop();
        p.commitment = ev.commitments[0];
      }
      return { accepted: rcpt.status === 1, validateTransaction: v.valid, reason: v.reason };
    } catch (e) {
      return { accepted: false, validateTransaction: v.valid, reason: String((e.error && e.error.message) || e.shortMessage || e.message).slice(0, 200) };
    }
  },

  // The decrypted note (value, random, token, note public key), as a KEM break would give it.
  // The note object stays in this process; the kit holds its index.
  open: async (q) => {
    const s = await setup();
    const p = paid[q.pid];
    const r = await PQ.tryDecryptPq(receivers[q.rid].u, s.chain, p.commitment, s.tokenDataGetter);
    if (!r.note) return { unsupported_or_bad_request: 'not the receiver\'s payment' };
    openings.push({ note: r.note, position: p.commitment.utxoIndex });
    return { opening: { oid: openings.length - 1, holds: 'the decrypted note: value, random, token and note public key', value: String(r.note.value), position: p.commitment.utxoIndex } };
  },

  // The attacker E holds the opening and its own keys, and tries to prove a spend of the note
  // (railgun/scenarios.js scenario 5).
  attacker_spend: async (q) => {
    const s = await setup();
    const o = openings[q.opening.oid];
    await freshTree(s);
    try {
      const forged = await R.buildTransfer({ chain: s.chain, sender: s.E, receiver: s.E, tree: s.tree, utxo: { note: o.note, tree: 0, position: o.position }, tokenAddress: s.dep.addresses.token, value: o.note.value / 2n, prover: s.prover });
      const v = await validate(s, forged.struct);
      return { accepted: v.valid, proved: true, reason: v.reason };
    } catch (e) {
      return { accepted: false, proved: false, why: String(e.message || e).split('\n')[0].slice(0, 200) };
    }
  },

  // The receiver spends the note with its spending key, back to A, and the transfer is mined.
  receiver_spend: async (q) => {
    const s = await setup();
    const p = paid[q.pid];
    const u = receivers[q.rid].u;
    const r = await PQ.tryDecryptPq(u, s.chain, p.commitment, s.tokenDataGetter);
    if (!r.note) return { accepted: false, why: 'not found' };
    await freshTree(s);
    const back = await R.buildTransfer({ chain: s.chain, sender: u, receiver: s.A, tree: s.tree, utxo: { note: r.note, tree: 0, position: p.commitment.utxoIndex }, tokenAddress: s.dep.addresses.token, value: 10n ** 17n, prover: s.prover });
    const rcpt = await mine(s, back.struct);
    return { accepted: rcpt.status === 1 };
  },

  // Railgun's post-quantum KEMs as pq.js calls them (kemtool), on kemtool's 32-byte seeds.
  // pq.js returns 32 zero bytes when decapsulation fails; that is reported as an error.
  kem: async (q) => {
    const k = PQ.pqKem(q.kem);
    if (q.do === 'keygen') {
      const [pk, sk] = await k.keygen(unhex(q.seed));
      return { pk: hex(pk), sk: hex(sk) };
    }
    if (q.do === 'encaps') {
      try {
        const [ss, ct] = await k.encaps(unhex(q.pk), unhex(q.m));
        return { ct: hex(ct), ss: hex(ss) };
      } catch (e) {
        if (String(e.message).startsWith('kemtool refused')) return { error: e.message.slice(0, 200) };
        throw e;
      }
    }
    if (q.do === 'decaps') {
      const ss = await k.decaps(unhex(q.sk), unhex(q.ct));
      return ss.every((b) => b === 0) ? { error: 'refused (pq.js gives 32 zero bytes)' } : { ss: hex(ss) };
    }
    return { unsupported_or_bad_request: q.do };
  },

  // The ciphertexts on the chain: Transact commitments by the memo's suite id, and Shield
  // commitments, from the contract's events.
  ciphertexts: async () => {
    const s = await setup();
    const evs = await R.fetchCommitments(s.railgun);
    const bySuite = {};
    let n = 0;
    for (const ev of evs) for (const c of ev.commitments) {
      n += 1;
      const e = c.commitmentType === R.E.CommitmentType.TransactCommitmentV2 ? PQ.parseEnvelope(c.ciphertext.memo) : null;
      const k = e ? `0x${e.suite.id.toString(16)}` : c.commitmentType === R.E.CommitmentType.TransactCommitmentV2 ? 'transact, no suite id' : 'shield';
      bySuite[k] = (bySuite[k] || 0) + 1;
    }
    const blocks = evs.map((e) => Number(e.blockNumber)).filter((x) => x >= 0);
    return { stored: n, by_suite: bySuite, first_block: Math.min(...blocks), last_block: Math.max(...blocks) };
  },
};

async function main() {
  const rl = readline.createInterface({ input: process.stdin });
  for await (const line of rl) {
    if (!line.trim()) continue;
    let ans;
    try {
      const q = JSON.parse(line);
      ans = ops[q.op] ? await ops[q.op](q) : { unsupported_or_bad_request: `unsupported op ${q.op}` };
    } catch (e) {
      ans = { unsupported_or_bad_request: String(e.stack || e).slice(0, 400) };
    }
    process.stdout.write(`${JSON.stringify(jsonable(ans))}\n`);
  }
  PQ.closeKemTool();
  if (S) await S.node.stop();
  process.exit(0); // the prover's workers would keep the process alive
}

main().catch((e) => { console.error(e); process.exit(1); });
