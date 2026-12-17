#!/usr/bin/env node
'use strict';
// PLAN.md section 6: Railgun's note KEM swapped to a hybrid post-quantum suite, and its
// post-quantum half swapped again, on Railgun's own contracts and circuits (fetched at
// 36bcf5e by railgun/fetch.sh), on one local chain.
//
//   node railgun/scenarios.js [--network devnode|hardhat|rpc] [--out-dir DIR] [--repeat N]
//
// 1 a transfer as today; 2 a hybrid transfer (ECDH + ML-KEM-768, the KEM ciphertext in memo);
// 3 the post-quantum half switched to FrodoKEM-640; 4 a relayer altering the memo envelope;
// 5 a decrypted opening without the spending key; 6 shields to another user and to oneself;
// 7 the receiver's address. Writes bench/results/<date>-railgun-scenarios-<network>.json.
// Keys are generated in memory and never printed.
//
// The record names the delivery profiles the transfers run under (src/profiles.js): output 0 of a
// hybrid transfer under checklist/descriptors/profiles/railgun.json, every other output (today's
// transfers, and the change back to the sender) under railgun-v1.json. It lists the bytes of each
// output's CommitmentCiphertext and each receiver address, with the verdict expected from
// checklist/experiments/check.py.

const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { ethers } = require('ethers');
const env = require('./src/env');
const { startChain } = require('./src/node');
const { deployRailgun } = require('./src/deploy');
const R = require('./src/railgun');
const PQ = require('./src/pq');
const PR = require('./src/profiles');

const arg = (n, d) => (process.argv.indexOf(`--${n}`) >= 0 ? process.argv[process.argv.indexOf(`--${n}`) + 1] : d);
const NETWORK = arg('network', 'devnode');
const OUT_DIR = path.resolve(arg('out-dir', path.join(env.REPO_ROOT, 'bench', 'results')));
const REPEAT = Number(arg('repeat', '50'));
const log = (...a) => console.error('[railgun]', ...a);
const hr = () => process.hrtime.bigint();
const ms = (t0) => Number(hr() - t0) / 1e6;
const bytes = (h) => ethers.dataLength(h);
const stats = (xs) => {
  const s = xs.slice().sort((a, b) => a - b);
  return { n: s.length, mean: +(s.reduce((a, b) => a + b, 0) / s.length).toFixed(4), median: +s[Math.floor(s.length / 2)].toFixed(4) };
};

class Scenario {
  constructor(name) {
    this.name = name;
    this.checks = [];
    this.transactions = [];
    this.measures = {};
    this.notes = [];
    this.t0 = hr();
    log(`== ${name}`);
  }
  check(what, pass, detail = {}) {
    log(`  [${pass ? 'pass' : 'FAIL'}] ${what}`);
    this.checks.push({ check: what, pass: !!pass, detail });
  }
  tx(what, rcpt, data) {
    this.transactions.push({ what, hash: rcpt.hash, block: rcpt.blockNumber, gas_used: Number(rcpt.gasUsed), status: rcpt.status, calldata_bytes: data ? bytes(data) : undefined });
  }
  done() {
    return { scenario: this.name, pass: this.checks.every((c) => c.pass), seconds: +(ms(this.t0) / 1000).toFixed(1), checks: this.checks, transactions: this.transactions, measures: this.measures, notes: this.notes };
  }
}

async function main() {
  const railgunCommit = env.checkCheckout();
  const versions = env.versions();
  const started = new Date();
  const profiles = PR.profileIds([PR.HYBRID, PR.TODAY]);
  const produced = new PR.Produced();
  const chainNode = await startChain(NETWORK);
  const out = [];
  try {
    const { signer, provider } = chainNode;
    const chain = { type: 0, id: Number(chainNode.info.chainId) };
    const pkg = env.circuitArtifacts();
    const dep = await deployRailgun(signer, [{ nullifiers: 1, commitments: 2, vkey: pkg.getArtifact(1, 2).vkey }]);
    const { railgun } = dep;
    const tokenAddress = dep.addresses.token;
    const iface = railgun.interface;
    const from = await signer.getAddress();

    const A = await R.newUser(chain); // sender
    const B = await PQ.addPqKeys(await R.newUser(chain), [0xf1, 0xf2]); // receiver, post-quantum aware
    const C = await PQ.addPqKeys(await R.newUser(chain), [0xf1, 0xf2]); // a post-quantum-aware bystander
    const legacyB = { ...B, pq: undefined }; // B's keys in a wallet that knows only today's scheme
    const E = await R.newUser(chain); // attacker for scenario 5
    const tokenDataGetter = new (env.engine('token/token-data-getter').TokenDataGetter)(undefined);

    // Five notes for A.
    const shieldReqs = [];
    for (let i = 0; i < 5; i += 1) shieldReqs.push(await R.shieldRequest(signer, A, tokenAddress, 10n ** 18n));
    const st = await railgun.shield(shieldReqs);
    await st.wait();
    let events = await R.fetchCommitments(railgun);
    let tree = new R.CommitmentTree();
    await R.scan(A, chain, events, tree);
    const freshTree = async () => {
      events = await R.fetchCommitments(railgun);
      tree = new R.CommitmentTree();
      for (const ev of events) tree.insert(ev.startPosition, ev.commitments.map((c) => (c.hash.startsWith('0x') ? c.hash : `0x${c.hash}`)));
    };
    const aNotes = A.notes.slice(); // A's shielded notes, each spent at most once, in order (two more are shielded for scenario 7)
    const unspent = () => aNotes.shift();
    const shieldNoteValue = aNotes[0].note.value; // a shielded note's value, after the shield fee
    const timings = {};
    const prover = R.makeProver(timings);
    const value = 4n * 10n ** 17n;

    async function transfer(suiteId, receiverPq, utxoIn) {
      const utxo = utxoIn || unspent();
      let env1 = null;
      const built = await R.buildTransfer({
        chain, sender: A, receiver: B, tree, utxo, tokenAddress, value, prover,
        beforeSign: suiteId ? async (request, outputs) => { env1 = await PQ.hybridizeOutput({ request, index: 0, note: outputs[0], sender: A, receiverPq: receiverPq || { pk: B.pq[suiteId].pk }, suiteId }); } : undefined,
      });
      return { built, env: env1, fullProveMs: timings.fullProveMs };
    }
    async function mine(struct, gasLimit) {
      const data = iface.encodeFunctionData('transact', [[struct]]);
      const tx = gasLimit ? await signer.sendTransaction({ to: dep.addresses.railgunProxy, data, gasLimit }) : await railgun.transact([struct]);
      const rcpt = await provider.waitForTransaction(tx.hash);
      return { rcpt, data };
    }
    async function scanAll(user, decrypt) {
      await freshTree();
      const found = [];
      let errors = 0;
      for (const ev of events) for (const c of ev.commitments) {
        try {
          const r = await decrypt(user, c);
          if (r.note) found.push({ position: c.utxoIndex, value: r.note.value, suite: r.suite ?? null, ms: r.ms, kemUs: r.kemUs, c });
        } catch (e) {
          errors += 1;
        }
      }
      return { found, errors };
    }
    const pqDecrypt = (u, c) => PQ.tryDecryptPq(u, chain, c, tokenDataGetter);
    const legacyDecrypt = (u, c) => R.tryDecrypt(u, chain, c);

    // The bytes each transfer produced, for the record: output 0 goes to the receiver (B's
    // version 2 address and suite list for a hybrid transfer, a version 1 address otherwise),
    // output 1 is the change back to the sender, under today's delivery.
    const today = (label, u) => ({ label, profile: PR.TODAY, address: u.address });
    const hybrid = (label, u) => ({ label, profile: PR.HYBRID, address: PQ.encodeAddressV2Commitment(u).address, list: PQ.suiteListBytes(u) });
    const to = { A: today('A', A), B: today('B', B), Bpq: hybrid('B', B) };
    const mined = (m) => ({ sent: 'mined', tx: m.rcpt.hash, status: m.rcpt.status });
    function recordTransfer(where, struct, receiver, sender, sent) {
      const cc = struct.boundParams.commitmentCiphertext;
      for (const [i, d] of [[0, receiver], [1, sender]]) {
        produced.envelope(d.profile, where, cc[i], { receiver: i === 0 ? d.label : `${d.label} (change)`, output: i, ...sent });
        produced.address(d.profile, where, d.address, { receiver: d.label, ...(d.list ? { list: d.list } : {}) });
      }
    }

    // ------------------------------------------------------------ 1
    let s = new Scenario('1: a transfer as today, proved, mined, found by the receiver');
    const t1 = await transfer(null);
    const m1 = await mine(t1.built.struct);
    s.tx('transfer A -> B, today\'s note encryption', m1.rcpt, m1.data);
    recordTransfer(s.name, t1.built.struct, to.B, to.A, mined(m1));
    let scanB = await scanAll(B, pqDecrypt);
    s.check('mined, and B found the note', m1.rcpt.status === 1 && scanB.found.some((f) => f.value === value && f.suite === null), { found: scanB.found.length });
    s.measures = { gas: Number(m1.rcpt.gasUsed), calldata_bytes: bytes(m1.data), memo_bytes: bytes(t1.built.struct.boundParams.commitmentCiphertext[0].memo), full_prove_ms: Math.round(t1.fullProveMs) };
    out.push(s.done());
    const base = { gas: Number(m1.rcpt.gasUsed), calldata: bytes(m1.data), request: t1.built.request };

    // ------------------------------------------------------------ 2 and 3
    const hybridRuns = {};
    for (const [n, suiteId] of [[2, 0xf1], [3, 0xf2]]) {
      const suite = PQ.SUITES[suiteId];
      s = new Scenario(`${n}: a hybrid transfer, ${suite.name}, the KEM ciphertext in memo, same circuit and contracts`);
      await freshTree();
      const utxo = unspent();
      const t = await transfer(suiteId, undefined, utxo);
      const struct = t.built.struct;
      // The same spend with today's note encryption, from the same chain state, for a matched
      // comparison: a transfer's gas also depends on where its outputs land in the commitment
      // tree, so the difference between two mined transfers at different positions is not the
      // envelope's cost.
      const tToday = await transfer(null, undefined, utxo);
      const estimate = async (x) => Number(await provider.estimateGas({ to: dep.addresses.railgunProxy, from, data: iface.encodeFunctionData('transact', [[x]]) }));
      const estHybrid = await estimate(struct);
      const estToday = await estimate(tToday.built.struct);
      const calldataToday = bytes(iface.encodeFunctionData('transact', [[tToday.built.struct]]));
      const contractHash = BigInt(await railgun.hashBoundParams(struct.boundParams));
      s.check('the contract hashes the bound parameters, envelope included, to the proof\'s public input', contractHash === t.built.request.publicInputs.boundParamsHash, {});
      const m = await mine(struct);
      s.tx(`hybrid transfer A -> B (${suite.name})`, m.rcpt, m.data);
      recordTransfer(s.name, struct, to.Bpq, to.A, mined(m));
      recordTransfer(s.name, tToday.built.struct, to.B, to.A, { sent: 'eth_estimateGas only: the same spend with today\'s note encryption, for the added gas' });
      s.check('proved with Railgun\'s circuit and mined by Railgun\'s contract, unchanged', m.rcpt.status === 1, { gas: Number(m.rcpt.gasUsed) });
      const ev = (await R.fetchCommitments(railgun)).filter((e) => e.txid === m.rcpt.hash.replace(/^0x/, '') || e.transactionHash === m.rcpt.hash).pop() || (await R.fetchCommitments(railgun)).slice(-1)[0];
      const emittedMemo = ev.commitments[0].ciphertext.memo;
      s.check('Transact emits the envelope verbatim', ethers.hexlify(emittedMemo).toLowerCase() === struct.boundParams.commitmentCiphertext[0].memo.toLowerCase(), { memo_bytes: bytes(struct.boundParams.commitmentCiphertext[0].memo) });
      scanB = await scanAll(B, pqDecrypt);
      const hit = scanB.found.find((f) => f.suite === suiteId);
      s.check('B, with the new address version, finds and decrypts it', !!hit && hit.value === value, { suite: hit && hit.suite });
      const legacy = await scanAll(legacyB, legacyDecrypt);
      s.check('a wallet that knows only today\'s scheme skips it without error', legacy.errors === 0 && !legacy.found.some((f) => f.position === hit.position), { errors: legacy.errors, legacy_found_positions: legacy.found.map((f) => f.position) });
      const scanC = await scanAll(C, pqDecrypt);
      s.check('a post-quantum-aware bystander does not find it', !scanC.found.some((f) => f.position === hit.position), {});
      // Scan time per note: B's hit, C's miss (same commitment), and today's classical note.
      const hitTimes = [];
      const kemTimes = [];
      const missTimes = [];
      for (let i = 0; i < REPEAT; i += 1) {
        const h = await pqDecrypt(B, hit.c);
        hitTimes.push(h.ms);
        if (h.kemUs) kemTimes.push(h.kemUs / 1000);
        missTimes.push((await pqDecrypt(C, hit.c)).ms);
      }
      // Proving time with and without the envelope: the same witness generation and proof.
      const { groth16 } = env.snarkjs();
      const art = pkg.getArtifact(1, 2);
      const proveTimes = { without: [], with: [] };
      for (let i = 0; i < 3; i += 1) {
        let tp = hr();
        await groth16.fullProve(R.E.Prover.formatRailgunInputs(base.request), art.wasm, art.zkey);
        proveTimes.without.push(ms(tp));
        tp = hr();
        await groth16.fullProve(R.E.Prover.formatRailgunInputs(t.built.request), art.wasm, art.zkey);
        proveTimes.with.push(ms(tp));
      }
      s.measures = {
        gas: Number(m.rcpt.gasUsed), calldata_bytes: bytes(m.data),
        estimated_gas: estHybrid, estimated_gas_same_spend_today: estToday,
        added_gas_per_output: estHybrid - estToday, added_calldata_bytes_per_output: bytes(m.data) - calldataToday,
        mined_gas_minus_scenario_1: Number(m.rcpt.gasUsed) - base.gas,
        envelope_bytes: t.env.envelopeBytes, memo_bytes: t.env.memoBytes,
        full_prove_ms_without_envelope: stats(proveTimes.without), full_prove_ms_with_envelope: stats(proveTimes.with),
        scan_ms_per_note_hit: stats(hitTimes), scan_ms_per_note_miss_pq_aware: stats(missTimes), kem_decaps_ms: kemTimes.length ? stats(kemTimes) : null,
      };
      hybridRuns[suiteId] = { struct, hit };
      out.push(s.done());
    }
    // Today's notes, for comparison: B's classical note from scenario 1.
    {
      const classical = (await scanAll(B, pqDecrypt)).found.find((f) => f.suite === null);
      const times = [];
      for (let i = 0; i < REPEAT; i += 1) times.push((await pqDecrypt(B, classical.c)).ms);
      out[0].measures.scan_ms_per_note_hit = stats(times);
    }

    // ------------------------------------------------------------ 4
    s = new Scenario('4: a relayer that alters the memo envelope makes the proof fail');
    await freshTree();
    const t4 = await transfer(0xf1);
    const valid = await iface.decodeFunctionResult('validateTransaction', await provider.call({ to: dep.addresses.railgunProxy, from, data: iface.encodeFunctionData('validateTransaction', [t4.built.struct]) }));
    s.check('the transaction as proved validates', valid[0] === true, { result: [valid[0], valid[1]] });
    const alterations = {
      'one byte of the KEM ciphertext flipped': (m) => { const b = ethers.getBytes(m); b[1 + 100] ^= 1; return ethers.hexlify(b); },
      'suite id relabelled 0xf1 -> 0xf2': (m) => { const b = ethers.getBytes(m); b[0] = 0xf2; return ethers.hexlify(b); },
      'envelope stripped (today\'s memo only)': (m) => ethers.hexlify(ethers.getBytes(m).slice(1 + 1088)),
    };
    // What railgun.json reads in each altered memo: a flipped ciphertext byte still splits into
    // the envelope's fields, so only the proof refuses it; 0xf2 is a listed suite, whose
    // 9,752-byte FrodoKEM-640 ciphertext does not fit in 1 + 1,088 bytes; and the engine's own memo
    // bytes (none here) are shorter than a suite id.
    const alteredExpect = {
      'one byte of the KEM ciphertext flipped': 'valid',
      'suite id relabelled 0xf1 -> 0xf2': 'invalid',
      'envelope stripped (today\'s memo only)': 'invalid',
    };
    for (const [label, f] of Object.entries(alterations)) {
      const altered = structuredClone(t4.built.struct);
      altered.boundParams.commitmentCiphertext[0].memo = f(altered.boundParams.commitmentCiphertext[0].memo);
      const v = await iface.decodeFunctionResult('validateTransaction', await provider.call({ to: dep.addresses.railgunProxy, from, data: iface.encodeFunctionData('validateTransaction', [altered]) }));
      // Sent anyway, with a fixed gas limit: the devnode mines it and it reverts; Hardhat's node
      // refuses a reverting transaction at submission. Either is a refusal; the reason is kept.
      let outcome;
      try {
        const sent = await mine(altered, 3_000_000);
        s.tx(`altered by a relayer: ${label}`, sent.rcpt, sent.data);
        outcome = { mined_status: sent.rcpt.status, refused: sent.rcpt.status === 0 };
      } catch (e) {
        const msg = String((e.error && e.error.message) || e.shortMessage || e.message).slice(0, 200);
        outcome = { rejected_at_submission: msg, refused: /Invalid Snark Proof/.test(msg) };
      }
      s.check(`refused: ${label}`, v[0] === false && outcome.refused, { validateTransaction: [v[0], v[1]], ...outcome });
      const expect = alteredExpect[label];
      const note = expect === 'valid' && v[0] === false
        ? `the profile reads these bytes and the drill refuses them: validateTransaction returns "${v[1]}", since memo is in the bound parameters, whose hash is a public input of the proof`
        : undefined;
      produced.envelope(PR.HYBRID, s.name, altered.boundParams.commitmentCiphertext[0], {
        expect, receiver: 'B', output: 0, alteration: label, sent: { validateTransaction: [v[0], v[1]], ...outcome }, note,
      });
    }
    const ok4 = await mine(t4.built.struct);
    s.tx('the unaltered transaction', ok4.rcpt, ok4.data);
    recordTransfer(s.name, t4.built.struct, to.Bpq, to.A, mined(ok4));
    s.check('the unaltered transaction is still accepted', ok4.rcpt.status === 1, {});
    out.push(s.done());

    // ------------------------------------------------------------ 5
    s = new Scenario('5: with a decrypted opening and without the spending key, no valid proof');
    await freshTree();
    const bNote = (await scanAll(B, pqDecrypt)).found.find((f) => f.suite === 0xf1);
    // The attacker holds B's decrypted opening (as a KEM break would give) and its own keys.
    const stolen = { note: bNote.c && (await PQ.tryDecryptPq(B, chain, bNote.c, tokenDataGetter)).note, tree: 0, position: bNote.position };
    s.notes.push(`opening known to the attacker: value ${stolen.note.value}, random, token and note public key of commitment ${bNote.position}`);
    let attempt;
    try {
      const forged = await R.buildTransfer({ chain, sender: E, receiver: E, tree, utxo: stolen, tokenAddress, value: stolen.note.value / 2n, prover });
      const v = await iface.decodeFunctionResult('validateTransaction', await provider.call({ to: dep.addresses.railgunProxy, from, data: iface.encodeFunctionData('validateTransaction', [forged.struct]) }));
      attempt = { proved: true, validates: v[0], reason: v[1] };
    } catch (e) {
      const causes = [];
      for (let c = e; c && causes.length < 4; c = c.cause) causes.push(String(c.message || c).split('\n')[0].slice(0, 300));
      attempt = { proved: false, error: causes[0], causes };
    }
    s.check('the attacker cannot produce a proof that the contract accepts', !(attempt.proved && attempt.validates), attempt);
    // B can still spend it: a KEM break costs privacy only.
    B.notes = [{ note: stolen.note, tree: 0, position: bNote.position }];
    const back = await R.buildTransfer({ chain, sender: B, receiver: A, tree, utxo: B.notes[0], tokenAddress, value: 10n ** 17n, prover });
    const m5 = await mine(back.struct);
    s.tx('B spends the same note with its spending key', m5.rcpt, m5.data);
    // The attacker's attempt above never leaves buildTransfer (witness generation fails), so its
    // ciphertexts are sent nowhere and not recorded.
    recordTransfer(s.name, back.struct, to.A, to.B, mined(m5));
    s.check('the note is still B\'s to spend', m5.rcpt.status === 1, {});
    s.notes.push('The circuit needs the spending key\'s EdDSA signature over the public inputs and the nullifying key behind the note public key (railgun/NOTES.md); a decrypted opening has neither. A quantum attacker could also attack BN254 Groth16 and BabyJubJub directly, which no KEM swap addresses.');
    out.push(s.done());

    // ------------------------------------------------------------ 6
    s = new Scenario('6: a shield to another user has no room for a post-quantum ciphertext; a shield to oneself needs no KEM');
    const shieldFn = iface.getFunction('shield');
    const shieldCiphertextType = shieldFn.inputs[0].arrayChildren.components.find((c) => c.name === 'ciphertext').format('full');
    s.measures.shield_ciphertext_abi = shieldCiphertextType;
    s.check('ShieldCiphertext is fixed-size: no variable-length field to carry a KEM ciphertext', !/bytes(?!\d)/.test(shieldCiphertextType.replace(/bytes32/g, '')), { type: shieldCiphertextType });
    const toB = await R.shieldRequest(signer, B, tokenAddress, 10n ** 17n);
    const sh = await railgun.shield([toB]);
    const shr = await sh.wait();
    s.tx('shield to B as today (ECDH only)', shr, sh.data);
    // The same shield with a suite id and an ML-KEM-768 ciphertext appended to the calldata.
    const extra = ethers.concat([sh.data.slice(0, 2) === '0x' ? iface.encodeFunctionData('shield', [[await R.shieldRequest(signer, B, tokenAddress, 10n ** 17n)]]) : '0x', '0xf1', ethers.hexlify(crypto.randomBytes(1088))]);
    const tx2 = await signer.sendTransaction({ to: dep.addresses.railgunProxy, data: extra });
    const r2 = await tx2.wait();
    s.tx('shield to B with 1 + 1088 bytes appended to the calldata', r2, extra);
    const shieldLogs = await railgun.queryFilter(railgun.filters.Shield(), r2.blockNumber, r2.blockNumber);
    const eventDataBytes = shieldLogs.map((l) => bytes(l.data));
    const plainLogs = await railgun.queryFilter(railgun.filters.Shield(), shr.blockNumber, shr.blockNumber);
    s.check('trailing calldata is accepted but the Shield event does not carry it', r2.status === 1 && eventDataBytes[0] === bytes(plainLogs[0].data), { event_data_bytes_with_trailing: eventDataBytes[0], event_data_bytes_plain: bytes(plainLogs[0].data) });
    s.notes.push('So a post-quantum ciphertext for a shield to another user needs a contract change to travel in the Shield event (and be bound to the shield); trailing calldata would reach receivers only through transaction inputs, outside the ABI and the events wallets scan.');
    // Shield to oneself: the random is derived from A's viewing key, so A finds the note by its
    // public key alone, decrypting nothing.
    const selfRandom = crypto.createHash('sha256').update(Buffer.from(A.viewingKeyPair.privateKey)).update('self-shield/0').digest().subarray(0, 16);
    const selfNote = new R.E.ShieldNoteERC20(A.addressData.masterPublicKey, `0x${selfRandom.toString('hex')}`, 10n ** 17n, tokenAddress);
    const shieldKeySig = await signer.signMessage(R.E.ShieldNote.getShieldPrivateKeySignatureMessage());
    const selfReq = await selfNote.serialize(ethers.getBytes(ethers.keccak256(shieldKeySig)), A.addressData.viewingPublicKey);
    const sh3 = await railgun.shield([selfReq]);
    const r3 = await sh3.wait();
    s.tx('shield to oneself', r3, sh3.data);
    const poseidon = env.engine('utils/poseidon').poseidon;
    const expectedNpk = poseidon([A.addressData.masterPublicKey, BigInt(`0x${selfRandom.toString('hex')}`)]);
    const selfLogs = await railgun.queryFilter(railgun.filters.Shield(), r3.blockNumber, r3.blockNumber);
    const npks = selfLogs.flatMap((l) => l.args.commitments.map((c) => BigInt(c.npk)));
    s.check('A finds its own shield from its derived randomness, with no key agreement and no KEM', npks.includes(expectedNpk), {});
    out.push(s.done());

    // ------------------------------------------------------------ 7
    s = new Scenario("7: the receiver's address: a version 3 commitment to its suite list, delivered off chain, or the keys in the address");
    const v1 = B.address;
    const v2 = PQ.encodeAddressV2Commitment(B);
    const v3 = PQ.encodeAddressV3Keys(B);
    const { decodeAddress } = env.engine('key-derivation/bech32');
    let legacyErr = null;
    try { decodeAddress(v2.address); } catch (e) { legacyErr = [String(e.message), e.cause && String(e.cause.message)].filter(Boolean).join(': '); }
    // The same payload under today's 127-character limit cannot exist; to see the version check
    // itself, a v2 payload whose version byte the engine reads:
    const { bech32m } = require('@scure/base');
    let versionErr = null;
    try {
      const short = Buffer.concat([Buffer.from([0x02]), Buffer.alloc(72)]);
      decodeAddress(bech32m.encode('0zk', bech32m.toWords(short), 127));
    } catch (e) { versionErr = [String(e.message), e.cause && String(e.cause.message)].filter(Boolean).join(': '); }
    const list = PQ.suiteListBytes(B);
    s.measures = {
      v1_chars: v1.length, v1_payload_bytes: 73,
      v2_commitment_chars: v2.address.length, v2_commitment_payload_bytes: v2.payloadBytes, commitment_bytes: v2.commitment.length,
      v3_keys_chars: v3.address.length, v3_keys_payload_bytes: v3.payloadBytes,
      suite_list_bytes: list.length, engine_address_length_limit: 127,
    };
    s.check("today's engine refuses the new versions instead of misreading them", !!legacyErr && !!versionErr, { v2_error: legacyErr, any_version_2_error: versionErr });
    s.check('the v2 address carries the 31-byte commitment 0x03 || SHA3-256(label || suite list)[0..30]',
      PQ.addressCommitment(v2.address).equals(PQ.commitment(list)) && v2.commitment.length === 31 && v2.commitment[0] === 0x03, { label: PQ.COMMITMENT_LABEL });
    const tampered = Buffer.from(list);
    tampered[10] ^= 1;
    // Each case: the address the sender holds and the list delivered to it.
    const refusedCases = {
      tampered: [v2.address, tampered],
      another_receivers_list: [v2.address, PQ.suiteListBytes(C)],
      the_same_keys_reordered: [v2.address, PQ.suiteListBytes(B, [0xf2, 0xf1])],
      a_list_that_is_itself_version_3: [PQ.encodeAddressV2Commitment(B, undefined, PQ.commitment(v2.commitment)).address, v2.commitment],
      a_30_byte_commitment: [PQ.encodeAddressV2Commitment(B, undefined, v2.commitment.subarray(0, 30)).address, list],
    };
    const refusals = Object.fromEntries(Object.entries(refusedCases).map(([k, [a, l]]) => [k, PQ.openSuiteList(a, l).error]));
    // B's address as the drill pays it, which today's engine refuses; the address with the keys in
    // it, which no form of railgun.json describes; and the refused cases, which railgun.json reads
    // as invalid too (a commitment that does not match the list, a list or an address that fits
    // no form).
    const engineRefuses = legacyErr
      ? `the profile reads these bytes and today's engine refuses them: decodeAddress's length limit (${legacyErr.replace(v2.address, '<this address>')}), and its version check at any length (${versionErr}); the drill's openSuiteList accepts them`
      : undefined;
    produced.address(PR.HYBRID, s.name, v2.address, { receiver: 'B', list, note: engineRefuses });
    produced.address(PR.HYBRID, s.name, v3.address, { receiver: 'B', expect: 'invalid', case: 'the post-quantum keys in the address (version 3), measured only' });
    for (const [k, [a, l]] of Object.entries(refusedCases)) produced.address(PR.HYBRID, s.name, a, { receiver: 'B', list: l, expect: 'invalid', case: k, drill: refusals[k] });
    s.check("a sender refuses a delivered list that does not match: tampered, another receiver's, reordered, itself version 3, or under a 30-byte commitment",
      refusals.tampered === 'Mismatch' && refusals.another_receivers_list === 'Mismatch' && refusals.the_same_keys_reordered === 'Mismatch'
        && refusals.a_list_that_is_itself_version_3 === 'IsCommitment' && refusals.a_30_byte_commitment === 'CommitmentLength(30)', refusals);
    const latest = async (m) => (await R.fetchCommitments(railgun)).filter((e) => e.txid === m.rcpt.hash.replace(/^0x/, '') || e.transactionHash === m.rcpt.hash).pop() || (await R.fetchCommitments(railgun)).slice(-1)[0];
    // Two more notes for A, for the two transfers below.
    const spentOrHeld = new Set(A.notes.map((n) => n.position));
    const sh7 = await railgun.shield([await R.shieldRequest(signer, A, tokenAddress, 10n ** 18n), await R.shieldRequest(signer, A, tokenAddress, 10n ** 18n)]);
    await sh7.wait();
    await freshTree();
    await R.scan(A, chain, events, null);
    aNotes.push(...A.notes.filter((n) => n.note.value === shieldNoteValue && !spentOrHeld.has(n.position)));
    s.check('A holds two more shielded notes for the transfers below', aNotes.length >= 2, { unspent_shielded_notes: aNotes.length });
    // A pays through the commitment: B's list, delivered off chain, checked against B's address.
    const opened = PQ.openSuiteList(v2.address, list);
    const pick = PQ.chooseSuite(opened);
    await freshTree();
    const t7 = await transfer(pick.id, { pk: pick.pk });
    const m7 = await mine(t7.built.struct);
    s.tx(`transfer A -> B under ${PQ.SUITES[pick.id].name}, the key taken from B's delivered list after checking it against B's address`, m7.rcpt, m7.data);
    recordTransfer(s.name, t7.built.struct, to.Bpq, to.A, mined(m7));
    const pos7 = (await latest(m7)).commitments[0].utxoIndex;
    let scan7 = await scanAll(B, pqDecrypt);
    s.check("the sender accepts B's list, pays under its first suite, and B finds the note",
      opened.ok && pick.id === 0xf1 && m7.rcpt.status === 1 && scan7.found.some((f) => f.position === pos7 && f.suite === 0xf1 && f.value === value),
      { suite: pick.id, position: pos7, gas: Number(m7.rcpt.gasUsed) });
    // B rotates its post-quantum keys and gives out a new address; its Railgun keys are unchanged.
    const B2 = await PQ.addPqKeys({ ...B }, [0xf1, 0xf2]);
    const v2new = PQ.encodeAddressV2Commitment(B2);
    const stale = PQ.openSuiteList(v2new.address, list);
    s.check("after B's new address, the old list, though the sender still holds it, is refused",
      !v2new.commitment.equals(v2.commitment) && stale.error === 'Mismatch', { old_list_against_new_address: stale.error });
    produced.address(PR.HYBRID, s.name, v2new.address, { receiver: 'B, new keys', list, expect: 'invalid', case: 'the old list against the new address', drill: stale.error });
    const freshList = PQ.openSuiteList(v2new.address, PQ.suiteListBytes(B2));
    const pick2 = PQ.chooseSuite(freshList);
    await freshTree();
    const t8 = await transfer(pick2.id, { pk: pick2.pk });
    const m8 = await mine(t8.built.struct);
    s.tx(`transfer A -> B under ${PQ.SUITES[pick2.id].name}, from B's new list`, m8.rcpt, m8.data);
    recordTransfer(s.name, t8.built.struct, hybrid('B, new keys', B2), to.A, mined(m8));
    const pos8 = (await latest(m8)).commitments[0].utxoIndex;
    scan7 = await scanAll(B2, pqDecrypt);
    const oldKeys = await scanAll(B, pqDecrypt);
    s.check('the sender pays from the new list, and B finds the note with its new keys and not with its old ones',
      freshList.ok && m8.rcpt.status === 1 && scan7.found.some((f) => f.position === pos8 && f.suite === pick2.id) && !oldKeys.found.some((f) => f.position === pos8),
      { suite: pick2.id, position: pos8, gas: Number(m8.rcpt.gasUsed) });
    s.measures.transfer_gas_via_commitment = Number(m7.rcpt.gasUsed);
    s.notes.push(`Carrying the keys makes a ${v3.address.length}-character address, past the engine's 127-character limit and bech32's 90-character design length; the 31-byte commitment keeps it at ${v2.address.length} characters, with the list delivered off chain and checked against it.`);
    s.notes.push(`The commitment is the ERC's version 3 construction under its own label, "${PQ.COMMITMENT_LABEL}", since the committed bytes are a Railgun suite list, not an ERC meta-address. No registry holds a Railgun address, so a superseded list is refused by a sender that holds the receiver's new address; a sender still holding only the old address cannot tell.`);
    out.push(s.done());
  } finally {
    PQ.closeKemTool();
    await chainNode.stop();
  }
  const pass = out.every((x) => x.pass);
  const day = started.toISOString().slice(0, 10);
  fs.mkdirSync(OUT_DIR, { recursive: true });
  let file = path.join(OUT_DIR, `${day}-railgun-scenarios-${NETWORK}.json`);
  for (let k = 2; fs.existsSync(file); k += 1) file = path.join(OUT_DIR, `${day}-railgun-scenarios-${NETWORK}-${k}.json`);
  const result = {
    retrieved: started.toISOString(), commit: versions.repoCommit, worktree_dirty: versions.uncommittedChangesInRailgunOrChain,
    command: `node railgun/scenarios.js ${process.argv.slice(2).join(' ')}`.trim(),
    inputs: { network: NETWORK, railgun_contract_commit: railgunCommit, circuit: '01x02', repeat: REPEAT, suites: PQ.SUITES, transfer_value: '4e17' },
    versions, network: chainNode.info, machine: { cpu: require('os').cpus()[0].model, nproc: require('os').cpus().length },
    all_pass: pass, scenarios: out,
    profiles, produced: produced.items(),
  };
  fs.writeFileSync(file, `${JSON.stringify(result, (k, v) => (typeof v === 'bigint' ? v.toString() : v), 2)}\n`);
  console.log(`${file} ${pass ? 'all pass' : 'SOME CHECKS FAIL'}`);
}

main().then(
  () => process.exit(0), // snarkjs and the provider keep handles open
  (e) => {
    PQ.closeKemTool();
    console.error(e);
    process.exit(1);
  },
);
