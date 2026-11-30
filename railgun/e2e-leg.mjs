#!/usr/bin/env node
// The Railgun legs of the end-to-end run (wallet/src/bin/e2e.rs, PLAN.md section 5), on the
// run's own chain:
//
//   node railgun/e2e-leg.mjs <prepare|pay|switch> <rpc-url> <state-dir>
//
// with RAILGUN_E2E_SEED (hex) and RAILGUN_PK (a key the run funded) in the environment. Every
// Railgun and post-quantum key is derived from the seed, so the state kept between steps in
// <state-dir> is public (addresses, positions, code hashes). Prints one JSON object:
// {pass, step, checks, transactions, ...}.
//
//   prepare: deploy Railgun from the checkout; shield to the sender A; the receiver B holds
//            keys for 0x11 (Railgun ECDH + ML-KEM-768, the X-Wing-like suite) and 0x12
//            (Railgun ECDH + FrodoKEM-640) and a v2 address committing to both.
//   pay:     A pays B under 0x11; B finds the note and spends it.
//   switch:  0x11 is denied (X-Wing's canary); A pays B under 0x12 with the same contracts.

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

const [step, url, stateDir] = process.argv.slice(2);
const seed = process.env.RAILGUN_E2E_SEED;
process.env.RPC_URL = url;
const statePath = path.join(stateDir, 'railgun-state.json');
const result = { step, checks: [], transactions: [] };
const check = (what, pass, detail = {}) => result.checks.push({ check: what, pass: !!pass, detail });
const txRecord = (what, rcpt) => result.transactions.push({ what: `Railgun: ${what}`, hash: rcpt.hash, block: rcpt.blockNumber, gas_used: String(rcpt.gasUsed), status: rcpt.status === 1 });

async function main() {
  env.checkCheckout();
  const node = await startChain('rpc');
  try {
    const { signer, provider } = node;
    const chain = { type: 0, id: Number(node.info.chainId) };
    const A = await R.newUser(chain, seed, 'A');
    const B = await PQ.addPqKeys(await R.newUser(chain, seed, 'B'), [0x11, 0x12], seed, 'B');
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
      const v2 = PQ.encodeAddressV2Hash(B);
      check('Railgun deployed from the checkout at 36bcf5e on the run\'s chain, three notes shielded to the sender', A.notes.length === 3, { deploy_gas: dep.gas, proxy: dep.addresses.railgunProxy });
      check('the receiver lists 0x11 (ECDH + ML-KEM-768) then 0x12 (ECDH + FrodoKEM-640) behind a v2 address', !!PQ.checkSuiteList(v2.address, PQ.suiteListBytes(B)), { v2_address_chars: v2.address.length, suites: Object.keys(B.pq).map(Number) });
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
    const payB = async (suiteId) => {
      const { tree } = await scanAndTree();
      const utxo = A.notes.find((n) => n.note.value === 10n ** 18n - 25n * 10n ** 14n && !state.spent.includes(n.position));
      const built = await R.buildTransfer({
        chain, sender: A, receiver: B, tree, utxo, tokenAddress, value: 4n * 10n ** 17n, prover,
        beforeSign: async (request, outputs) => PQ.hybridizeOutput({ request, index: 0, note: outputs[0], sender: A, receiverPq: { pk: B.pq[suiteId].pk }, suiteId }),
      });
      const rcpt = await (await railgun.transact([built.struct])).wait();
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
      const p = await payB(0x11);
      check('a hybrid transfer under 0x11 is proved and mined by Railgun\'s unchanged contracts', p.rcpt.status === 1, { gas: String(p.rcpt.gasUsed), full_prove_ms: Math.round(p.proveMs) });
      const { found, tree } = await findB(0x11);
      check('the receiver finds it', found.length === 1, {});
      const spend = await R.buildTransfer({ chain, sender: B, receiver: A, tree, utxo: found[0], tokenAddress, value: 10n ** 17n, prover });
      const rcpt = await (await railgun.transact([spend.struct])).wait();
      txRecord('B spends the note it received', rcpt);
      check('and spends it', rcpt.status === 1, {});
    } else if (step === 'switch') {
      const code = {};
      for (const k of ['railgunProxy', 'railgunLogic']) code[k] = ethers.keccak256(await provider.getCode(state.addresses[k]));
      check('no contract change since prepare', code.railgunProxy === state.code.railgunProxy && code.railgunLogic === state.code.railgunLogic, {});
      const p = await payB(0x12);
      check('with 0x11 denied, the sender uses 0x12 (FrodoKEM-640 as the post-quantum half), same circuit', p.rcpt.status === 1, { gas: String(p.rcpt.gasUsed) });
      const { found } = await findB(0x12);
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
    console.log(JSON.stringify(result, (k, v) => (typeof v === 'bigint' ? v.toString() : v)));
    process.exit(0); // snarkjs and the provider keep handles open
  })
  .catch((e) => {
    PQ.closeKemTool();
    console.log(JSON.stringify({ step, pass: false, error: String(e && e.message).slice(0, 2000), checks: result.checks, transactions: result.transactions }));
    process.exit(1);
  });
