#!/usr/bin/env node
'use strict';
// Scenario 1 of PLAN.md section 6: a Railgun private transfer exactly as today, on a local chain.
//
//   node railgun/baseline.js [--network devnode|hardhat|rpc] [--out-dir DIR] [--repeat N]
//                            [--prove-repeat N] [--no-probes]
//
// Deploys Railgun's contracts from the checkout fetched by railgun/fetch.sh (commit 36bcf5e),
// shields an ERC20 to user A, has A send part of it privately to user B with a real Groth16
// proof from the circuit artifacts the checkout's own tests use, mines it, and has B find
// and decrypt the note by trial decryption of the Transact event. Writes one dated JSON file.
// Probes (eth_call only, nothing mined): the proof's public inputs as the contract computes
// them, a memo altered after proving, and the gas of the same transaction with a memo of
// 1 + 1088, 1 + 9720 (round-3 FrodoKEM-640) and 1 + 9752 (salted FrodoKEM-640) bytes through the
// contract's gas-estimation bypass.
// The record names the delivery profile of today's transfer,
// checklist/descriptors/profiles/railgun-v1.json (src/profiles.js), and lists the bytes of each
// output's CommitmentCiphertext it sent (the transfer's and the probes') and of both users'
// addresses, with the verdict expected from checklist/experiments/check.py.

const fs = require('fs');
const path = require('path');
const { ethers } = require('ethers');
const env = require('./src/env');
const { startChain } = require('./src/node');
const { deployRailgun, SNARK_SCALAR_FIELD } = require('./src/deploy');
const R = require('./src/railgun');
const PR = require('./src/profiles');

function arg(name, def) {
  const i = process.argv.indexOf(`--${name}`);
  return i >= 0 ? process.argv[i + 1] : def;
}
const NETWORK = arg('network', 'devnode');
const OUT_DIR = path.resolve(arg('out-dir', path.join(__dirname, 'results')));
const REPEAT = Number(arg('repeat', '200'));
const PROVE_REPEAT = Number(arg('prove-repeat', '5'));
const PROBES = !process.argv.includes('--no-probes');
const VERIFICATION_BYPASS = '0x000000000000000000000000000000000000dEaD';

const hr = () => process.hrtime.bigint();
const msSince = (t0) => Number(hr() - t0) / 1e6;
const log = (...a) => console.error('[baseline]', ...a);

function calldataStats(hex) {
  const b = ethers.getBytes(hex);
  let zero = 0;
  for (const x of b) if (x === 0) zero += 1;
  return { bytes: b.length, zeroBytes: zero, nonzeroBytes: b.length - zero, tokens: zero + 4 * (b.length - zero) };
}

function stats(xs) {
  const s = xs.slice().sort((a, b) => a - b);
  const mean = s.reduce((a, b) => a + b, 0) / s.length;
  return { n: s.length, meanMs: +mean.toFixed(4), medianMs: +s[Math.floor(s.length / 2)].toFixed(4), minMs: +s[0].toFixed(4), maxMs: +s[s.length - 1].toFixed(4) };
}

async function main() {
  const railgunCommit = env.checkCheckout();
  const startedAt = new Date();
  const result = {
    retrieved: startedAt.toISOString(),
    commit: null,
    command: `node railgun/baseline.js ${process.argv.slice(2).join(' ')}`.trim(),
    scenario: 'PLAN.md section 6, scenario 1: a transfer as today, proved, mined and found by the receiver',
    versions: env.versions(),
    machine: { cpu: require('os').cpus()[0].model, nproc: require('os').cpus().length },
  };
  result.commit = result.versions.repoCommit;
  const profiles = PR.profileIds([PR.TODAY]);
  const produced = new PR.Produced();
  result.inputs = { network: NETWORK, railgunContractCommit: railgunCommit, shieldValue: '1e18', transferValue: '4e17', shieldFeeBP: 25, circuit: '01x02', repeat: REPEAT, proveRepeat: PROVE_REPEAT };

  log(`starting ${NETWORK}`);
  const chainNode = await startChain(NETWORK);
  try {
    const { signer, provider } = chainNode;
    result.network = chainNode.info;
    const chain = { type: 0, id: Number(chainNode.info.chainId) };

    // Deploy, with the 1x2 verifying key from the circuit artifacts package.
    const pkg = env.circuitArtifacts();
    const art12 = pkg.getArtifact(1, 2);
    log('deploying Railgun from the checkout');
    let t0 = hr();
    const dep = await deployRailgun(signer, [{ nullifiers: 1, commitments: 2, vkey: art12.vkey }]);
    result.deploy = { gas: dep.gas, runtimeCodeBytes: dep.runtimeCodeBytes, wallMs: Math.round(msSince(t0)) };
    const { railgun, token } = dep;
    const tokenAddress = dep.addresses.token;

    const alice = await R.newUser(chain);
    const bob = await R.newUser(chain);
    const tree = new R.CommitmentTree();

    // Shield 1e18 to Alice.
    log('shielding to A');
    const shieldReq = await R.shieldRequest(signer, alice, tokenAddress, 10n ** 18n);
    t0 = hr();
    const shieldTx = await railgun.shield([shieldReq]);
    const shieldRcpt = await shieldTx.wait();
    result.shield = {
      txHash: shieldRcpt.hash,
      gasUsed: Number(shieldRcpt.gasUsed),
      calldata: calldataStats(shieldTx.data),
      wallMs: Math.round(msSince(t0)),
      ciphertextWords: { encryptedBundle: 3, shieldKey: 1, bytes: 128 },
    };

    // Alice scans and finds her shielded note.
    let events = await R.fetchCommitments(railgun);
    const aliceShieldScan = await R.scan(alice, chain, events, tree);
    if (alice.notes.length !== 1) throw new Error('A did not find the shielded note');
    const onchainRoot = BigInt(await railgun.merkleRoot());
    if (onchainRoot !== tree.root) throw new Error('local tree root differs from the contract');
    const utxo = alice.notes[0];
    result.shield.foundByA = { value: utxo.note.value.toString(), position: utxo.position, decryptMs: aliceShieldScan[0].ms };

    // Alice sends 4e17 to Bob, change back to herself: 1 nullifier, 2 commitments.
    log('proving the transfer A -> B (1x2)');
    const timings = {};
    const prover = R.makeProver(timings);
    const transferValue = 4n * 10n ** 17n;
    const built = await R.buildTransfer({ chain, sender: alice, receiver: bob, tree, utxo, tokenAddress, value: transferValue, prover });
    const { struct } = built;
    result.proof = {
      circuit: `${struct.nullifiers.length}x${struct.commitments.length}`,
      fullProveMs: Math.round(timings.fullProveMs),
      verifyMs: Math.round(timings.verifyMs),
      proveRailgunMs: Math.round(built.proveRailgunMs),
      note: 'fullProve = witness generation + Groth16 prove (snarkjs, WASM witness); verify = snarkjs local verify inside the engine Prover',
    };
    if (PROVE_REPEAT > 0) {
      // The same witness inputs proved again (the engine caches proofs, so snarkjs is called directly).
      const { groth16 } = env.snarkjs();
      const inputs = R.E.Prover.formatRailgunInputs(built.request);
      const times = [];
      for (let i = 0; i < PROVE_REPEAT; i += 1) {
        const tp = hr();
        await groth16.fullProve(inputs, art12.wasm, art12.zkey);
        times.push(msSince(tp));
      }
      result.proof.fullProveRepeat = stats(times);
    }

    // The public inputs, as the contract forms them (Verifier.verify): [merkleRoot, hashBoundParams, nullifiers, commitments].
    const contractHash = BigInt(await railgun.hashBoundParams(struct.boundParams));
    const engineHash = R.hashBoundParamsV2(struct.boundParams);
    const cc = struct.boundParams.commitmentCiphertext;
    result.publicInputs = {
      count: 2 + struct.nullifiers.length + struct.commitments.length,
      boundParamsHashContractEqualsEngine: contractHash === engineHash,
      boundParamsHashLessThanField: contractHash < SNARK_SCALAR_FIELD,
      perOutputCiphertext: cc.map((c) => ({
        ciphertextWords: c.ciphertext.length,
        annotationDataBytes: ethers.dataLength(c.annotationData),
        memoBytes: ethers.dataLength(c.memo),
        abiEncodedBytes: ethers.dataLength(
          ethers.AbiCoder.defaultAbiCoder().encode(
            ['tuple(bytes32[4] ciphertext, bytes32 blindedSenderViewingKey, bytes32 blindedReceiverViewingKey, bytes annotationData, bytes memo)'],
            [c],
          ),
        ) - 32,
      })),
    };

    if (PROBES) {
      log('probes (eth_call only)');
      const iface = railgun.interface;
      const from = await signer.getAddress();
      const call = async (fn, args, callFrom) => iface.decodeFunctionResult(fn, await provider.call({ to: dep.addresses.railgunProxy, from: callFrom, data: iface.encodeFunctionData(fn, args) }));
      const probe = {};
      const valid = await call('validateTransaction', [struct], from);
      probe.validateTransactionAsProved = [valid[0], valid[1]];
      const altered = structuredClone(struct);
      altered.boundParams.commitmentCiphertext[0].memo = ethers.concat([struct.boundParams.commitmentCiphertext[0].memo, '0x01']);
      const alteredRes = await call('validateTransaction', [altered], from);
      probe.validateTransactionMemoAlteredAfterProving = [alteredRes[0], alteredRes[1]];
      produced.envelope(PR.TODAY, 'probe: a memo altered after proving', altered.boundParams.commitmentCiphertext[0], {
        receiver: 'B', output: 0, sent: { validateTransaction: [alteredRes[0], alteredRes[1]] },
        note: alteredRes[0] === false
          ? `the profile reads these bytes (sealed_note takes the rest) and the drill refuses them: validateTransaction returns "${alteredRes[1]}", since memo is in the bound parameters, whose hash is a public input of the proof`
          : undefined,
      });
      probe.boundParamsHashChangesWithMemo = BigInt(await railgun.hashBoundParams(altered.boundParams)) !== contractHash;
      // Gas of the same transaction with bigger memos, through the contract's own estimation path
      // (tx.origin == VERIFICATION_BYPASS returns the computed validity as true; the pairing still runs).
      const withMemo = (bytes) => {
        const s = structuredClone(struct);
        if (bytes > 0) s.boundParams.commitmentCiphertext[0].memo = ethers.hexlify(ethers.randomBytes(bytes));
        return s;
      };
      probe.bypassEstimateGas = {};
      for (const [label, bytes] of [['memo 0 B (as today)', 0], ['memo 1+1088 B (suite id + ML-KEM-768 ct)', 1089], ['memo 1+9720 B (suite id + round-3 FrodoKEM-640 ct)', 9721], ['memo 1+9752 B (suite id + salted FrodoKEM-640 ct)', 9753]]) {
        const s = withMemo(bytes);
        const data = iface.encodeFunctionData('transact', [[s]]);
        const gas = await provider.estimateGas({ to: dep.addresses.railgunProxy, from: VERIFICATION_BYPASS, data });
        const hashOk = BigInt(await railgun.hashBoundParams(s.boundParams)) < SNARK_SCALAR_FIELD;
        probe.bypassEstimateGas[label] = { memoBytes: bytes, gas: Number(gas), calldata: calldataStats(data), hashBoundParamsOk: hashOk };
        // The memo-less probe sends the transfer's own bytes, recorded below.
        if (bytes > 0) {
          produced.envelope(PR.TODAY, `probe: ${label}`, s.boundParams.commitmentCiphertext[0], {
            receiver: 'B', output: 0, sent: 'eth_estimateGas only, from the verification bypass address: a random memo of an envelope\'s size, which the proof does not cover',
          });
        }
      }
      result.probes = probe;
    }

    // Mine the transfer.
    log('sending transact');
    const data = railgun.interface.encodeFunctionData('transact', [[struct]]);
    t0 = hr();
    const tx = await railgun.transact([struct]);
    const rcpt = await tx.wait();
    result.transfer = {
      txHash: rcpt.hash,
      status: rcpt.status,
      gasUsed: Number(rcpt.gasUsed),
      calldata: calldataStats(data),
      wallMs: Math.round(msSince(t0)),
      nullifierSpentOnChain: await railgun.nullifiers(struct.boundParams.treeNumber, struct.nullifiers[0]),
    };
    // Output 0 to B, output 1 the change back to A: both today's delivery to a version 1 address.
    for (const [i, label, u] of [[0, 'B', bob], [1, 'A', alice]]) {
      produced.envelope(PR.TODAY, result.scenario, struct.boundParams.commitmentCiphertext[i], { receiver: i === 0 ? label : `${label} (change)`, output: i, sent: 'mined', tx: rcpt.hash, status: rcpt.status });
      produced.address(PR.TODAY, result.scenario, u.address, { receiver: label });
    }
    if (NETWORK === 'devnode') {
      // devnode's block line splits the block's gas into execution and (EIP-8037) state gas.
      const line = (h) => chainNode.nodeLog().find((l) => l.toLowerCase().includes(h.toLowerCase()));
      result.shield.devnodeLog = line(shieldRcpt.hash);
      result.transfer.devnodeLog = line(rcpt.hash);
    }

    // Bob scans every commitment (both outputs of the transfer) by trial decryption.
    log('receiver scan');
    events = await R.fetchCommitments(railgun);
    const bobTree = new R.CommitmentTree();
    t0 = hr();
    const bobScan = await R.scan(bob, chain, events, bobTree);
    const bobScanMs = msSince(t0);
    if (bob.notes.length !== 1) throw new Error(`B found ${bob.notes.length} notes`);
    const bobNote = bob.notes[0].note;
    if (bobNote.value !== transferValue) throw new Error('B decrypted a wrong value');
    if (BigInt(await railgun.merkleRoot()) !== bobTree.root) throw new Error('B tree root differs from the contract');
    const aliceTree = new R.CommitmentTree();
    await R.scan(alice, chain, events, aliceTree);
    result.receiver = {
      found: true,
      value: bobNote.value.toString(),
      tokenMatches: bobNote.tokenData.tokenAddress.toLowerCase() === tokenAddress.toLowerCase(),
      position: bob.notes[0].position,
      scanAllCommitmentsMs: +bobScanMs.toFixed(3),
      trials: bobScan.map((t) => ({ ...t, ms: +t.ms.toFixed(3) })),
      senderChangeFoundByA: alice.notes.some((n) => n.note.value === 10n ** 18n - 25n * 10n ** 14n - transferValue),
    };

    // Repeated timings of the receiver's trial decryption of the transfer's two ciphertexts.
    const transact = events.find((e) => e.commitments[0].commitmentType === R.E.CommitmentType.TransactCommitmentV2);
    const hit = transact.commitments.find((c) => c.utxoIndex === bob.notes[0].position);
    const miss = transact.commitments.find((c) => c.utxoIndex !== bob.notes[0].position);
    const hits = [];
    const misses = [];
    for (let i = 0; i < REPEAT; i += 1) {
      hits.push((await R.tryDecrypt(bob, chain, hit)).ms);
      misses.push((await R.tryDecrypt(bob, chain, miss)).ms);
    }
    result.receiver.decryptOwnNote = stats(hits);
    result.receiver.trialDecryptOtherNote = stats(misses);
    result.wallMs = Math.round(Number(new Date() - startedAt));
  } finally {
    await chainNode.stop();
  }

  result.profiles = profiles;
  result.produced = produced.items();

  fs.mkdirSync(OUT_DIR, { recursive: true });
  const day = result.retrieved.slice(0, 10);
  let file = path.join(OUT_DIR, `${day}-railgun-baseline-${NETWORK}.json`);
  for (let i = 2; fs.existsSync(file); i += 1) file = path.join(OUT_DIR, `${day}-railgun-baseline-${NETWORK}-${i}.json`);
  fs.writeFileSync(file, `${JSON.stringify(result, (k, v) => (typeof v === 'bigint' ? v.toString() : v), 2)}\n`);
  log(`wrote ${path.relative(process.cwd(), file)}`);
  console.log(JSON.stringify({ file, transfer: result.transfer, proof: result.proof, receiver: { decryptOwnNote: result.receiver.decryptOwnNote, trialDecryptOtherNote: result.receiver.trialDecryptOtherNote }, probes: result.probes }, (k, v) => (typeof v === 'bigint' ? v.toString() : v), 2));
}

main().then(
  () => process.exit(0),
  (err) => {
    console.error(err);
    process.exit(1);
  },
);
