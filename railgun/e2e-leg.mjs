#!/usr/bin/env node
// The Railgun legs of the end-to-end run (wallet/src/bin/e2e.rs, PLAN.md section 5), on the
// run's own chain:
//
//   node railgun/e2e-leg.mjs <prepare|pay|switch> <rpc-url> <state-dir>
//
// with RAILGUN_E2E_SEED (hex) and RAILGUN_PK (a key the run funded) in the environment. Every
// Railgun and post-quantum key is derived from the seed, so the state kept between steps in
// <state-dir> is public (addresses, positions, code hashes). Prints one JSON object:
// {pass, step, checks, transactions, profiles, produced}, where `produced` lists the envelope of
// every output of the step's transfers and the receiver addresses they went to, under the
// delivery profile each runs under (src/profiles.js), for checklist/experiments/check.py.
//
//   prepare: deploy Railgun from the checkout; shield to the sender A; the receiver B holds
//            keys for 0xf1 (Railgun ECDH + ML-KEM-768, the X-Wing-like suite) and 0xf2
//            (Railgun ECDH + FrodoKEM-640), and a v2 address carrying the version 3
//            commitment to that suite list, which A receives off chain and checks.
//   pay:     A pays B under 0xf1; B finds the note and spends it.
//   switch:  0xf1 is denied (X-Wing's canary); A pays B under 0xf2 with the same contracts.

import { createRequire } from 'module';
import fs from 'fs';
import path from 'path';

const require = createRequire(import.meta.url);
const { ethers } = require('ethers');
const env = require('./src/env');
const { startChain } = require('./src/node');
const { deployRailgun } = require('./src/deploy');
const R = require('./src/railgun');
const PQ = require('./src/pq');
const PR = require('./src/profiles');

const [step, url, stateDir] = process.argv.slice(2);
const seed = process.env.RAILGUN_E2E_SEED;
process.env.RPC_URL = url;
const statePath = path.join(stateDir, 'railgun-state.json');
const result = { step, checks: [], transactions: [], profiles: PR.profileIds([PR.HYBRID, PR.TODAY]) };
const produced = new PR.Produced();
const where = `e2e, ${step} (Railgun)`;
const check = (what, pass, detail = {}) => result.checks.push({ check: what, pass: !!pass, detail });
const txRecord = (what, rcpt) => result.transactions.push({ what: `Railgun: ${what}`, hash: rcpt.hash, block: rcpt.blockNumber, gas_used: String(rcpt.gasUsed), status: rcpt.status === 1 });

async function main() {
  env.checkCheckout();
  const node = await startChain('rpc');
  try {
    const { signer, provider } = node;
    const chain = { type: 0, id: Number(node.info.chainId) };
    const A = await R.newUser(chain, seed, 'A');
    const B = await PQ.addPqKeys(await R.newUser(chain, seed, 'B'), [0xf1, 0xf2], seed, 'B');
    const tokenDataGetter = new (env.engine('token/token-data-getter').TokenDataGetter)(undefined);
    const pkg = env.circuitArtifacts();

    if (step === 'prepare') {
      const dep = await deployRailgun(signer, [{ nullifiers: 1, commitments: 2, vkey: pkg.getArtifact(1, 2).vkey }]);
      const reqs = [];
      for (let i = 0; i < 3; i += 1) reqs.push(await R.shieldRequest(signer, A, dep.addresses.token, 10n ** 18n));
      const sh = await dep.railgun.shield(reqs);
      txRecord('shield three notes to the sender', await sh.wait());
      const events = await R.fetchCommitments(dep.railgun);
      await R.scan(A, chain, events, new R.CommitmentTree());
      const code = {};
      for (const k of ['railgunProxy', 'railgunLogic']) code[k] = ethers.keccak256(await provider.getCode(dep.addresses[k]));
      fs.writeFileSync(statePath, JSON.stringify({ addresses: dep.addresses, code, spent: [] }));
      const v2 = PQ.encodeAddressV2Commitment(B);
      check('Railgun deployed from the checkout at 36bcf5e on the run\'s chain, three notes shielded to the sender', A.notes.length === 3, { deploy_gas: dep.gas, proxy: dep.addresses.railgunProxy });
      const opened = PQ.openSuiteList(v2.address, PQ.suiteListBytes(B));
      produced.address(PR.HYBRID, where, v2.address, { receiver: 'B', list: PQ.suiteListBytes(B), sent: 'off chain' });
      check('the receiver lists 0xf1 (ECDH + ML-KEM-768) then 0xf2 (ECDH + FrodoKEM-640) behind a v2 address carrying the 31-byte commitment, and the list it delivers off chain matches it',
        opened.ok && opened.suites.map((x) => x.id).join() === [0xf1, 0xf2].join(), { v2_address_chars: v2.address.length, commitment_bytes: v2.commitment.length, suite_list_bytes: PQ.suiteListBytes(B).length });
      return;
    }

    const state = JSON.parse(fs.readFileSync(statePath, 'utf8'));
    const railgun = new ethers.Contract(state.addresses.railgunProxy, env.contractArtifact('contracts/logic/RailgunSmartWallet.sol', 'RailgunSmartWallet').abi, signer);
    const tokenAddress = state.addresses.token;
    const timings = {};
    const prover = R.makeProver(timings);
    const scanAndTree = async () => {
      const events = await R.fetchCommitments(railgun);
      const tree = new R.CommitmentTree();
      await R.scan(A, chain, events, tree);
      return { events, tree };
    };
    // Output 0 goes to the receiver, output 1 is the change back to the sender: a hybrid
    // transfer pays B's version 2 address under railgun.json, and the change, like every output
    // of a plain transfer, runs under today's delivery (railgun-v1.json).
    const today = (label, u) => ({ label, profile: PR.TODAY, address: u.address });
    const recordTransfer = (struct, receiver, sender, rcpt) => {
      const cc = struct.boundParams.commitmentCiphertext;
      for (const [i, d] of [[0, receiver], [1, sender]]) {
        produced.envelope(d.profile, where, cc[i], { receiver: i === 0 ? d.label : `${d.label} (change)`, output: i, sent: 'mined', tx: rcpt.hash, status: rcpt.status });
        produced.address(d.profile, where, d.address, { receiver: d.label, ...(d.list ? { list: d.list } : {}) });
      }
    };
    const payB = async (suiteId) => {
      // A holds B's v2 address and the suite list B delivered off chain, and uses a key from the
      // list only if the list matches the commitment in the address.
      const opened = PQ.openSuiteList(PQ.encodeAddressV2Commitment(B).address, PQ.suiteListBytes(B));
      const entry = opened.ok && opened.suites.find((x) => x.id === suiteId);
      if (!entry) throw new Error(`B's delivered suite list is refused or lacks 0x${suiteId.toString(16)}: ${opened.error}`);
      const { tree } = await scanAndTree();
      const utxo = A.notes.find((n) => n.note.value === 10n ** 18n - 25n * 10n ** 14n && !state.spent.includes(n.position));
      const built = await R.buildTransfer({
        chain, sender: A, receiver: B, tree, utxo, tokenAddress, value: 4n * 10n ** 17n, prover,
        beforeSign: async (request, outputs) => PQ.hybridizeOutput({ request, index: 0, note: outputs[0], sender: A, receiverPq: { pk: entry.pk }, suiteId }),
      });
      const rcpt = await (await railgun.transact([built.struct])).wait();
      recordTransfer(built.struct, { label: 'B', profile: PR.HYBRID, address: PQ.encodeAddressV2Commitment(B).address, list: PQ.suiteListBytes(B) }, today('A', A), rcpt);
      state.spent.push(utxo.position);
      txRecord(`A pays B under 0x${suiteId.toString(16)} (${PQ.SUITES[suiteId].name})`, rcpt);
      return { rcpt, proveMs: timings.fullProveMs };
    };
    const findB = async (suiteId) => {
      const events = await R.fetchCommitments(railgun);
      const tree = new R.CommitmentTree();
      const found = [];
      for (const ev of events) {
        tree.insert(ev.startPosition, ev.commitments.map((c) => (c.hash.startsWith('0x') ? c.hash : `0x${c.hash}`)));
        for (const c of ev.commitments) {
          const r = await PQ.tryDecryptPq(B, chain, c, tokenDataGetter);
          if (r.note) found.push({ note: r.note, position: c.utxoIndex, suite: r.suite, tree: c.utxoTree });
        }
      }
      return { found: found.filter((f) => f.suite === suiteId), tree };
    };

    if (step === 'pay') {
      const p = await payB(0xf1);
      check('a hybrid transfer under 0xf1 is proved and mined by Railgun\'s unchanged contracts', p.rcpt.status === 1, { gas: String(p.rcpt.gasUsed), full_prove_ms: Math.round(p.proveMs) });
      const { found, tree } = await findB(0xf1);
      check('the receiver finds it', found.length === 1, {});
      const spend = await R.buildTransfer({ chain, sender: B, receiver: A, tree, utxo: found[0], tokenAddress, value: 10n ** 17n, prover });
      const rcpt = await (await railgun.transact([spend.struct])).wait();
      recordTransfer(spend.struct, today('A', A), today('B', B), rcpt);
      txRecord('B spends the note it received', rcpt);
      check('and spends it', rcpt.status === 1, {});
    } else if (step === 'switch') {
      const code = {};
      for (const k of ['railgunProxy', 'railgunLogic']) code[k] = ethers.keccak256(await provider.getCode(state.addresses[k]));
      check('no contract change since prepare', code.railgunProxy === state.code.railgunProxy && code.railgunLogic === state.code.railgunLogic, {});
      const p = await payB(0xf2);
      check('with 0xf1 denied, the sender uses 0xf2 (FrodoKEM-640 as the post-quantum half), same circuit', p.rcpt.status === 1, { gas: String(p.rcpt.gasUsed) });
      const { found } = await findB(0xf2);
      check('the receiver finds it, with no transaction of its own', found.length === 1, {});
    } else {
      throw new Error(`unknown step ${step}`);
    }
    fs.writeFileSync(statePath, JSON.stringify(state));
  } finally {
    PQ.closeKemTool();
    await node.stop();
  }
}

main()
  .then(() => {
    result.pass = result.checks.length > 0 && result.checks.every((c) => c.pass);
    result.produced = produced.items();
    console.log(JSON.stringify(result, (k, v) => (typeof v === 'bigint' ? v.toString() : v)));
    process.exit(0); // snarkjs and the provider keep handles open
  })
  .catch((e) => {
    PQ.closeKemTool();
    console.log(JSON.stringify({ step, pass: false, error: String(e && e.message).slice(0, 2000), checks: result.checks, transactions: result.transactions }));
    process.exit(1);
  });
