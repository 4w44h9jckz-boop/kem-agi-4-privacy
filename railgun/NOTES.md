# Railgun: the contracts at `36bcf5e`, the baseline transfer, and what a KEM swap would touch

Findings for PLAN.md section 6, collected 2026-11-30. References are `file:line` in the fetched
checkout of `https://github.com/Railgun-Privacy/contract` at commit
`36bcf5ed7cf94bfafb6e1a303e1832c769c16780` (`contracts/...`, `helpers/...`, `test/...`), in the MIT
engine `@railgun-community/engine` 9.9.1 as installed under `railgun/node_modules`
(`engine:dist/...`), and in `https://github.com/Railgun-Privacy/circuits-v2` at commit
`0aa2d13763a9fcfbb7b7ea9c02e004e71f1394bb` (`circuits:src/...`). None of the contract, test-helper or
circuit code is copied here: Railgun's contracts carry `UNLICENSED` and the circuits repository says
"No License is provided for any party under any circumstances". Only references and paraphrases
appear below.

## Reproduce

```sh
railgun/fetch.sh                                 # clone at 36bcf5e into /root/deps/railgun-contract, yarn install --frozen-lockfile, hardhat compile
npm ci --prefix railgun                          # the engine (MIT) and ethers
node railgun/baseline.js --network devnode       # on chain/devnode.py (EELS, fork bogota)
node railgun/baseline.js --network hardhat       # on the checkout's own `hardhat node` (Hardhat 2.28.3, Osaka)
```

`fetch.sh` is idempotent; `RAILGUN_CONTRACT_DIR` moves the checkout. It needs github.com,
registry.npmjs.org, `ipfs-lb.com` (the circuit artifacts tarball, 1 016 470 991 bytes, pinned by
sha512 in the checkout's `yarn.lock:4420-4425`) and binaries.soliditylang.org (solc 0.8.17, fetched by
Hardhat). From an empty yarn cache it took 1 min 27 s here; `npm ci` 3 s. Checked from a clean copy
of `railgun/` and `chain/` with an empty yarn cache and a fresh checkout directory: fetch, `npm ci`
and a Hardhat run all passed.

`baseline.js` options: `--network devnode|hardhat|rpc` (`rpc` uses `RPC_URL` and a funded key in
`RAILGUN_PK`), `--out-dir DIR` (default `railgun/results/`), `--repeat N` (receiver decryption
timings, default 200), `--prove-repeat N` (extra proofs of the same witness, default 5),
`--no-probes`. For `devnode` and `hardhat` it starts the node on a free port, generates the funding
key in memory and funds it (`--fund` at devnode start, `hardhat_setBalance` on Hardhat); the key is
never printed or written. Railgun keys come from a BIP-39 mnemonic generated in memory by the
engine. `DEVNODE_PYTHON` overrides `/root/deps/venv/bin/python`.

The run writes `railgun/results/<date>-railgun-baseline-<network>.json` with the repository commit,
the command, the inputs and the versions. PLAN.md section 7 puts every number in `bench/results/`;
this session was limited to `railgun/`, so the two files of this run sit in `railgun/results/` and
should move there (or rerun with `--out-dir bench/results`).

The JSON files of this run say `uncommittedChangesInRailgunOrChain: true`: `railgun/` was not yet
committed when they were made.

The circuit source cited below is not needed to run anything; to read it:

```sh
git clone https://github.com/Railgun-Privacy/circuits-v2 /root/deps/railgun-circuits-v2
git -C /root/deps/railgun-circuits-v2 checkout 0aa2d13763a9fcfbb7b7ea9c02e004e71f1394bb
```

The contract test suite, unmodified, in the checkout:

```sh
cd /root/deps/railgun-contract
npx hardhat test --skip-long-tests        # = `yarn test` (package.json:13); no real proofs
npx hardhat test test/logic/railgunlogic.ts test/logic/railgunsmartwallet.ts test/logic/verifier.ts test/logic/snark.ts   # long tests on: real Groth16 proofs
```

## Versions

| What | Version |
|---|---|
| Railgun contracts | `36bcf5e` (2026-08-15, "Ensure @railgun-community/deployments is latest") |
| Solidity | 0.8.17, optimizer 200 runs (`hardhat.config.ts:20-24`) |
| Hardhat | 2.28.3 (EDR 0.12.0-next.22), default hardfork Osaka |
| yarn | 1.22.22 (the commit names 1.22.21 in `packageManager`; the lockfile is v1 either way) |
| Circuit artifacts | npm `railgun-circuit-test-artifacts` 0.0.1, from `https://ipfs-lb.com/ipfs/QmPvs6Lws1MS4CTMAQ6P3WfyFpWFKGu7o6cSbWCu3vgXLW/railgun-circuit-test-artifacts-0.0.1.tgz` (`package.json:49`), sha512 `97uCx9np...F2qw==` checked |
| snarkjs | 0.5.0 (`package.json:50`, `yarn.lock:4890-4893`), loaded from the checkout's `node_modules` |
| Engine | `@railgun-community/engine` 9.9.1 (MIT), with ethers 6.14.3 |
| Circuit source (read only) | `Railgun-Privacy/circuits-v2` `0aa2d13` (2025-08-22); the artifacts' signals match its `JoinSplit`, but that they were compiled from this commit is not checked |
| Node | 22.23.5 |
| devnode | `chain/devnode.py`, EELS `21f50fe` fork bogota, CPython 3.12 |
| Machine | 4 vCPU Intel Xeon 2.10 GHz (shared cloud machine) |

## 1. The contracts

### The ciphertext structs

- `CommitmentCiphertext` (`contracts/logic/Globals.sol:38-44`): `bytes32[4] ciphertext` (the comment
  gives the order IV and tag, 16 bytes each; the encoded MPK, sender MPK XOR receiver MPK; random and
  amount, 16 bytes each; token), `bytes32 blindedSenderViewingKey`, `bytes32
  blindedReceiverViewingKey`, `bytes annotationData` ("only for sender to decrypt"), `bytes memo`
  ("added to note ciphertext for decryption"). Four fixed words, two fixed keys, two variable fields.
  The contract never parses any of them. (The engine orders the three data words as encoded MPK,
  token, random‖value, `engine:dist/note/transact-note.js:154-159`, `:276-281`; the test helper as
  the comment says, `helpers/logic/note.ts:318-326`.)
- `ShieldCiphertext` (`Globals.sol:46-49`): `bytes32[3] encryptedBundle` (shared IV 16, tag 16,
  random 16, sender IV 16, receiver viewing public key 32) and `bytes32 shieldKey` (the public key
  the shared key is computed from). Fixed size: 128 bytes, no variable field. `ShieldRequest`
  (`Globals.sol:21-24`) is a preimage and this ciphertext, nothing else.
- `BoundParams` (`Globals.sol:57-67`): `uint16 treeNumber`, `uint72 minGasPrice`, `UnshieldType
  unshield`, `uint64 chainID`, `address adaptContract`, `bytes32 adaptParams`,
  `CommitmentCiphertext[] commitmentCiphertext` (one per output, minus the unshield output).
- `Transaction` (`Globals.sol:69-76`): proof, `merkleRoot`, `nullifiers[]`, `commitments[]`,
  `boundParams`, `unshieldPreimage`.

### The proof's public inputs

`Verifier.verify` (`contracts/logic/Verifier.sol:87-125`) picks the verifying key by
(`nullifiers.length`, `commitments.length`) (`:88-95`, "Verifier: Key not set" otherwise) and forms
`2 + n + c` inputs (`:98-112`): `merkleRoot`, `hashBoundParams(boundParams)`, the nullifiers, the
commitments. `hashBoundParams` is exactly `uint256(keccak256(abi.encode(_boundParams))) %
SNARK_SCALAR_FIELD` (`Verifier.sol:63-65`) over the whole calldata struct, so every field above is
hashed, including every output's `annotationData` and `memo`. `Snark.verify` requires each input
below the field (`contracts/logic/Snark.sol:156-162`), which the reduction guarantees. The
`unshieldPreimage` is not in the hash; it is bound by requiring its hash to be the last commitment
(`contracts/logic/RailgunLogic.sol:446-464`).

In the circuit, `boundParamsHash` is a public signal (`circuits:src/library/joinsplit.circom:10`),
and the spending key's EdDSA-Poseidon signature covers Poseidon(merkleRoot, boundParamsHash,
nullifiers, commitments) (`joinsplit.circom:37-56`). The memo is therefore bound twice: by the
Groth16 statement and by the spender's signature.

The baseline checks that the contract's `hashBoundParams` equals the engine's `hashBoundParamsV2`
(`engine:dist/transaction/bound-params.js:9-15`) on the real transaction. Both the engine and the
test helper (`helpers/logic/transaction.ts:99-115`) encode `minGasPrice` as `uint48` where the
contract has `uint72`; the ABI encoding is the same word for any value below 2^48.

One exception exists by design: when `tx.origin` is `0x…dEaD`, `Verifier.verify` returns true
whatever the pairing says (`Verifier.sol:117-124`, `Globals.sol:10`), for gas estimation. Nobody
holds that key, so no mined transaction can use it; `eth_call`/`eth_estimateGas` can, and the probes
below do.

### Events

- `Transact(uint256 treeNumber, uint256 startPosition, bytes32[] hash, CommitmentCiphertext[]
  ciphertext)` (`RailgunLogic.sol:65-70`), emitted in `RailgunSmartWallet.transact`
  (`contracts/logic/RailgunSmartWallet.sol:199-201`, only when there is at least one commitment). The
  ciphertext array is built by copying each `boundParams.commitmentCiphertext[i]` struct whole
  (`RailgunLogic.sol:528-531`), so `memo` and `annotationData` are emitted verbatim.
- `Shield(uint256 treeNumber, uint256 startPosition, CommitmentPreimage[] commitments,
  ShieldCiphertext[] shieldCiphertext, uint256[] fees)` (`RailgunLogic.sol:72-78`), emitted at
  `RailgunSmartWallet.sol:84`; the ciphertext is copied verbatim from the request (`:74`), the
  preimage is the fee-adjusted one (`:66-68`, `RailgunLogic.sol:258-264`).
- `Action(address caller, TXConfig[] txconfigs)` (`RailgunLogic.sol:60-63`) carries each
  transaction's `boundParamsHash` (`Globals.sol:14-19`, `RailgunSmartWallet.sol:129-136`, `:172`);
  `Nullified(uint16, bytes32[])` (`RailgunLogic.sol:82`).

### Every check on `memo`, `annotationData` and ciphertext lengths

- `memo` and `annotationData` appear in the contracts only as the two struct fields
  (`Globals.sol:42-43`). No contract reads their length or content; nothing caps them.
- The only ciphertext length checks are on the array: `commitmentCiphertext.length` must equal
  `commitments.length - 1` with an unshield (`RailgunLogic.sol:440-444`) and `commitments.length`
  without (`:465-469`); `sumCommitments` (`:400-414`) sizes the event arrays from it.
- No gas-related cap touches them. The gas-related checks are `tx.gasprice >= minGasPrice`
  (`RailgunLogic.sol:425`, type-0 only) and the precompile calls' `sub(gas(), 2000)`
  (`Snark.sol:50`, `:75`, `:132`). The proxy (`contracts/proxy/Proxy.sol:59-89`) forwards calldata
  whole.
- There is no relay adapt at this commit: `contracts/adapt/Relay.sol` was removed in `7bc4ffc`
  ("Remove deprecated contracts", 2026-07-30). Its last version (`7bc4ffc^:contracts/adapt/Relay.sol`)
  checked only `gasleft() > minGasLimit` (`:312`) and hashed nullifiers and action data into
  `adaptParams`; nothing on `memo`.

### Shields

A shield has no proof. `shield` (`RailgunSmartWallet.sol:21-91`) validates the preimage
(`:54-57`, value non-zero, npk in field, `RailgunLogic.sol:219-233`), checks the blocklist
(`:60-63`), pulls the tokens minus the fee (`:66-68`), hashes the adjusted preimage (`:71`), copies
the ciphertext (`:74`) and emits it (`:84`). What the ciphertext holds (engine
`engine:dist/note/shield-note.js:58-82`, test helper `helpers/logic/note.ts:246-276`):
`encryptedBundle[0]` = AES-256-GCM IV‖tag, `[1]` = the GCM-encrypted 16-byte note random ‖ a CTR IV,
`[2]` = the receiver's 32-byte viewing public key under AES-256-CTR keyed by the shield private key
(so the shielder can later see whom it shielded to), and `shieldKey` = the shield private key's
Ed25519 public key. The GCM key is SHA-256 of the Ed25519 point shared between `shieldKey` and the
receiver's viewing key. The wallet SDK derives the shield private key as keccak256 of the EOA's
signature over `RAILGUN_SHIELD` (`shield-note.js:32-35`; the baseline does the same). Value, token
and npk are public in the preimage.

A shield to another user has no variable-length field anywhere: neither in `ShieldCiphertext` nor in
`ShieldRequest` nor in `shield(ShieldRequest[])`. A KEM ciphertext has nowhere to go without a
contract change (PLAN scenario 6, as expected). A shield to oneself needs no KEM: the random can be
derived from one's own key.

## 2. How the repository's tests prove, and the suite's result

- **Circuit artifacts.** npm `railgun-circuit-test-artifacts` 0.0.1 (above), loaded by
  `helpers/logic/artifacts.ts:1`; 91 circuits, every (nullifiers, commitments) with n + c ≤ 14, each a
  brotli `wasm.br`, `zkey.br` and `vkey.json`. Its 01x02 `zkey.br` and `vkey.json` are byte-identical
  to those under the IPFS directory listed for 01x02 in `helpers/logic/artifactsIPFSHashes.ts:3`
  (`QmWFEVTT…`, fetched and compared). The verifying keys the checkout's VKeySetter task loads
  (`tasks/deploy/vkeysetter/artifacts.json`, 54 circuits, 01x02 under `QmZab8os…`) have the same
  `alpha1` but a different `delta2`: a different phase-2 setup of the same circuit shape. So the
  baseline proves with the test setup the repository's own tests use, not with the keys that
  VKeySetter file holds.
- **snarkjs** 0.5.0, `groth16.fullProve(inputs, wasm, zkey)` with the WASM witness generator
  (`helpers/logic/prover.ts:47-53`); the engine's `Prover` calls the same function
  (`engine:dist/prover/prover.js:25-48`, `:206-243`).
- **Circuit sizes.** `--skip-long-tests` (the default `yarn test`, `package.json:13`) makes no real
  proof: the smart-wallet tests send from the bypass origin with zero proofs
  (`test/logic/railgunsmartwallet.ts:31-34`, `helpers/logic/transaction.ts:484-518`), and the dummy
  proof test uses the subset 1x2, 2x3, 8x4, 12x2 (`helpers/logic/artifacts.ts:44-61`). Without the
  flag, `test/logic/verifier.ts:189-269` proves and verifies on chain one transaction for every one of
  the 91 circuits, and `test/logic/railgunlogic.ts:800-825` proves one transaction and checks
  `validateTransaction`.
- **Circuit inputs** (`helpers/logic/transaction.ts:57-75`, engine `prover.js` `formatRailgunInputs`):
  public `merkleRoot`, `boundParamsHash`, `nullifiers`, `commitmentsOut`; private `token`,
  `publicKey` (BabyJubJub spending key), `signature` (R8x, R8y, S), `randomIn`, `valueIn`,
  `pathElements`, `leavesIndices`, `nullifyingKey`, `npkOut`, `valueOut` — the signals of
  `circuits:src/library/joinsplit.circom:9-25`.
- **Note encryption (sender).** Blinding: the 15-byte sender random (zero when the sender shows its
  address) XOR the 16-byte note random, hashed with SHA-512 to an Ed25519 scalar r; the blinded keys
  are r·V_sender and r·V_receiver (`engine:dist/utils/keys-utils.js:113-136`,
  `helpers/global/crypto.ts:265-314`). Shared key = SHA-256 of the point (sender viewing scalar)·
  (blinded receiver key) (`keys-utils.js:154-168`, `crypto.ts:246-258`), which equals (receiver
  viewing scalar)·(blinded sender key). AES-256-GCM, random 16-byte IV, 16-byte tag, over the blocks
  encoded MPK, token, random‖value, memo text; `ciphertext[0]` = IV‖tag, `ciphertext[1..3]` = the
  three 32-byte blocks, `memo` = the encrypted memo text, which the same GCM stream and tag cover
  (`engine:dist/note/transact-note.js:144-178`, `engine:dist/transaction/transaction.js:176-221`).
  `annotationData` = AES-256-CTR under the sender's own viewing private key of output type ‖ sender
  random, 15 zero bytes, wallet source: 62 bytes with its IV (`engine:dist/note/memo.js:111-133`).
- **Receiver.** For each Transact commitment: shared key from its viewing private key and
  `blindedSenderViewingKey`, GCM-decrypt `ciphertext[1..3] ‖ memo` with IV and tag from
  `ciphertext[0]`, decode, and keep the note only if Poseidon(Poseidon(MPK, random), token, value)
  equals the on-chain commitment (`engine:dist/wallet/abstract-wallet.js:348-393`,
  `transact-note.js:222-238`, `helpers/logic/note.ts:397-439`). A GCM failure throws and
  `decryptLeaf` turns it into "not mine" (`abstract-wallet.js:328-337`). Shields: shared key from
  `shieldKey`, GCM-decrypt the random, rebuild the note from the public preimage
  (`abstract-wallet.js:396-433`).
- **Test-suite result** (unmodified, Hardhat 2.28.3 in-process network):
  - `npx hardhat test --skip-long-tests`: **98 passing** in 38 s (41 s wall), every suite (governance,
    logic, proxy, token, treasury).
  - `npx hardhat test test/logic/{railgunlogic,railgunsmartwallet,verifier,snark}.ts` with long tests
    on: **33 passing** in 6 min 45 s, including "Should verify proofs" (a real proof per circuit, all
    91, verified by the deployed Verifier) and "Should validate transaction" (a real proof through
    `validateTransaction`).

## 3. The baseline transfer (scenario 1)

`railgun/baseline.js` with `railgun/src/`. It uses no test helper of the checkout: from the checkout
it reads only its build output (ABI and bytecode, `railgun/src/env.js`), the circuit artifacts package
and snarkjs, at runtime by path. Everything Railgun-specific on the wallet side is the MIT engine as it
ships: BIP-32 key derivation, `ShieldNoteERC20.serialize`, the V2 `Transaction` builder (outputs,
blinding, shared keys, `encryptV2`, bound parameters, public and private inputs), `signEDDSA` over the
Poseidon sighash, `Prover.proveRailgun` (with its local verification), `V2Events` for decoding, and
`TransactNote.decrypt` for scanning. The glue (`railgun/src/railgun.js`) is a wallet object with the
four methods the engine's `Transaction` asks of a wallet, an artifact getter for the package, a
Poseidon commitment tree (`railgun/src/merkle.js`), and a scan loop that mirrors
`AbstractWallet.createScannedDBCommitments` (receive side).

Steps: deploy as the checkout's `deploy:test` task does (`tasks/deploy/test.ts:48-126`) but with the
real `RailgunSmartWallet` where that task uses its test stub: Poseidon T3/T4 libraries with the
bytecode the checkout's compile task generates (`tasks/overrides.ts:24-38`), `RailgunSmartWallet`
linked to them behind a `PausableUpgradableProxy` owned by a `ProxyAdmin`, `initializeRailgunLogic` with 25 bp fees, the 1x2 verifying key, a `TestERC20`); shield
1e18 to user A (A receives 9.975e17 after the fee); A finds the note by trial decryption and rebuilds
the tree (its root must equal the contract's `merkleRoot`); A sends 4e17 to B with the change to
itself (1x2), proved with the 01x02 artifacts of the test package (section 2); probes by `eth_call`; the transfer is mined; B
scans every commitment (the shield and both outputs), finds exactly one note, value 4e17, the right
token, and a tree root equal to the contract's; A finds its change.

Results (`railgun/results/2026-11-30-railgun-baseline-devnode.json` and `…-hardhat.json`; both runs
with 200 decryption repeats and 5 extra proofs):

| | devnode (EELS bogota) | Hardhat 2.28.3 (Osaka, as mainnet today) |
|---|---|---|
| transfer (1x2) gas used | 1 380 860 (execution 1 185 020 + EIP-8037 state 195 840) | 1 074 796 |
| transfer calldata | 1 892 bytes (974 zero) | 1 892 bytes (976 zero) |
| of which per output: `CommitmentCiphertext` ABI-encoded | 384 bytes (4 words, 2 keys, `annotationData` 62 B, `memo` 0 B) | same |
| shield (1 note) gas used / calldata | 1 414 309 (execution 924 709 + state 489 600) / 356 bytes | 850 709 / 356 bytes |
| proving, first proof: witness + Groth16 (`fullProve`) | 1 181 ms | 1 234 ms |
| proving, 5 more proofs of the same witness | mean 978 ms (923–1 004) | mean 1 023 ms (976–1 058) |
| local `groth16.verify` in the engine's Prover | 117 ms | 127 ms |
| receiver: trial decryption that finds its note (shared key, GCM, re-hash) | mean 0.575 ms, median 0.535 ms (n = 200) | mean 0.648 ms, median 0.559 ms |
| receiver: trial decryption of a note not its own (GCM fails) | mean 0.312 ms, median 0.301 ms | mean 0.361 ms, median 0.313 ms |
| receiver: scan of all 3 commitments (shield + 2 outputs) | 3.6 ms | 3.1 ms |
| whole run, wall | 48 s | 13 s |

Proving and decryption happen in Node and do not depend on the chain; the two columns are two runs
of the same code. The devnode gas is bogota's (EIP-8037 state gas: the transfer creates two storage
slots, the nullifier and the new root in `rootHistory`, 97 920 each) and is not today's mainnet cost;
the Osaka column is. Deployment gas is in the JSON files (the `RailgunSmartWallet` runtime is 23 981
bytes, under both forks' code size limits).

Checks made by the run, all passed on both networks: the local tree root equals the contract's
`merkleRoot` after the shield and after the transfer; the contract's `hashBoundParams` equals the
engine's `hashBoundParamsV2`; `validateTransaction` returns `(true, "")` for the proved transaction
(by `eth_call`); the transfer is mined with status 1 and its nullifier is marked spent; B finds
exactly one note, 4e17 of the deployed token; A finds its 5.975e17 change.

Probes (`eth_call` and `eth_estimateGas` only, nothing mined, before the transfer is sent):

| Probe | devnode | Hardhat (Osaka) |
|---|---|---|
| the proved transaction with one byte appended to output 0's `memo`: `validateTransaction` | `(false, "Invalid Snark Proof")` | same |
| `eth_estimateGas` of the same `transact`, from the bypass origin, memo 0 B | 1 405 113 | 1 091 588 |
| … output 0's memo = 1 + 1 088 random bytes (suite id + ML-KEM-768 ciphertext) | 1 435 434 (+30 321) | 1 121 902 (+30 314) |
| … output 0's memo = 1 + 9 720 random bytes (suite id + FrodoKEM-640 ciphertext) | 1 673 728 (+268 615) | 1 360 112 (+268 524) |

The bypass path still runs the pairing and every other check (the estimate for today's transaction
is 16 800 above its mined gas on Hardhat, 24 300 on devnode), so these estimates show that a
1 089- or 9 721-byte memo goes through `transact` with no revert; the deltas (about 28 gas per memo
byte: 16 for non-zero calldata, 8 for the event's log data, the rest for copying and hashing) are
estimator figures, not gas used, and the plan's measurement of scenarios 2 and 3 replaces them with
mined, proved transactions.

## 4. Feasibility of scenarios 2–5 (assessed before they were built)

These were the findings before building. The scenarios have since been built and run, in
`railgun/scenarios.js`; `railgun/README.md` has the results.

**Scenario 2: an ML-KEM-768 ciphertext (1 088 B) and a suite id in `memo`.** Feasible with no
contract and no circuit change.

- Contract: `memo` is an unbounded `bytes` (`Globals.sol:43`) that no contract checks (section 1); it
  is hashed into the public input `boundParamsHash` (`Verifier.sol:63-65`, `:102`), so the proof binds
  it, and the `Transact` event emits it verbatim (`RailgunLogic.sol:528-531`,
  `RailgunSmartWallet.sol:199-201`). The probe sends a 1 089-byte memo through `transact` on both
  networks without a revert: +1 120 calldata bytes per output (35 ABI words) and about +30 300 gas
  per output (estimate).
- Circuit: it sees only `boundParamsHash` (`joinsplit.circom:10`, `:37-56`); the circuit is chosen by
  the input and output counts alone (`Verifier.sol:88-95`).
- Wallet side, which is where the change lies. The engine already uses `memo`: it carries the
  GCM-encrypted memo text, inside the same GCM stream and tag (`transact-note.js:154-177`), and the
  receiver appends `memo` to the GCM data (`transact-note.js:228`). So the envelope must be framed,
  `memo = suite_id ‖ kem_ct ‖ encrypted memo text`. A wallet that knows only today's scheme runs GCM
  over that with its ECDH-only key, authentication fails, `TransactNote.decrypt` throws and
  `decryptLeaf` returns "not mine" (`abstract-wallet.js:328-337`): the note is skipped without error,
  the same path as the baseline's failed trial decryptions (0.31–0.36 ms each). Today's memo has no
  framing, so a new wallet tells the formats apart by trying: a legacy memo longer than 1 088 bytes
  fails the hybrid parse or tag, then decrypts as legacy.
- Sender history: the engine decrypts the sender's own sent notes with the key from
  `blindedReceiverViewingKey` (`abstract-wallet.js:372`, `:385`). With a hybrid key the sender cannot
  recompute the KEM secret, so it must keep it for itself, e.g. sealed in `annotationData`, which is
  also unbounded, sender-only (`memo.js:111-133`) and bound by the proof. A wallet format change, not a
  contract one.
- Other places that derive the same key and would follow: the broadcaster's fee-note check
  (`engine:dist/validation/extract-transaction-data-v2.js:214`) and Ledger clear-signing
  (`engine:dist/transaction/clear-sign-verify.js:77`; under clear-sign the device encrypts the note
  itself, `transaction.js:195-198`, so the device would have to encapsulate; its 32-byte memo cap,
  `engine:dist/wallet/clear-sign.js:33`, `:203-205`, is on the memo text shown on the device, not on
  the contract field).
- The receiver's address (scenario 7): today's 0zk address encodes the MPK and the Ed25519 viewing
  key only (`engine:dist/key-derivation/bech32.js`); the 1 184-byte ML-KEM-768 public key needs a new
  address version or a lookup.

**Where the hybrid key slots in (engine 9.9.1).**

- Sender: `Transaction.finalizeTransactionRequest`, `engine:dist/transaction/transaction.js:176-181`
  computes the blinded keys (`getNoteBlindingKeys`) and the per-output key
  `getSharedSymmetricKey(senderViewingKeys.privateKey, blindedReceiverViewingKey)`; `:206` passes it to
  `note.encryptV2(txidVersion, sharedKey, …)`; `:213-221` builds the `CommitmentCiphertext`, with
  `memo` at `:220`. The hybrid replaces `sharedKey` there by a combiner over the 32-byte ECDH key and
  the KEM secret (with the suite id and the KEM ciphertext) and prefixes `memo` with the suite id and
  the KEM ciphertext. `encryptV2` and AES-256-GCM stay as they are.
- Receiver: `AbstractWallet.createScannedDBCommitments`, V2 branch,
  `engine:dist/wallet/abstract-wallet.js:366-393` (key at `:371`, `decryptLeaf` with `memo` at `:375`)
  into `TransactNote.decrypt`, `engine:dist/note/transact-note.js:222-238` (memo appended to the GCM
  data at `:228`, `AES.decryptGCM` at `:233`). The hybrid parses `memo`, decapsulates, combines, and
  passes the remainder of `memo` on.
- `getSharedSymmetricKey` itself (`engine:dist/utils/keys-utils.js:154-168`: SHA-256 of the Ed25519
  point) sees neither the KEM ciphertext nor the suite, so the combiner belongs at the call sites
  above, which have both. Shields use the same function (`shield-note.js:58-82`,
  `abstract-wallet.js:396-433`) but have no room for a KEM ciphertext (section 1).

**Scenario 3: FrodoKEM-640 (9 720 B).** Same answer: no contract or circuit check depends on the
length. The probe's 9 721-byte memo passes `transact`: +9 728 calldata bytes and about +268 500 gas per
output (estimate). The limits that do exist are network rules, not Railgun's: geth's transaction pool
refuses transactions over 128 KiB (a 1x2 with two FrodoKEM outputs is about 21 KB; the engine caps a
transaction at 5 outputs, `transaction.js:131-134`, about 50 KB; a batch of several Railgun
transactions in one `transact` call could approach the cap); EIP-7825 caps a transaction at 2^24 gas
(about 1.07 M + 0.27 M per FrodoKEM output, far below for one transaction); the EIP-7623 calldata
floor is not binding (43 414 tokens, about 0.46 M, against 1.36 M used).

**Scenario 4: a relayer alters `memo` after proving.** Verification fails, through exactly this path:
the altered bytes change `abi.encode(boundParams)`, so `hashBoundParams` (`Verifier.sol:63-65`,
called at `:102`) gives a different `inputs[1]` from the one proved; the pairing check in
`Snark.verify` (`Snark.sol:147-179`, called via `Verifier.sol:115`) returns false, `Verifier.verify`
returns it (`:123`), `validateTransaction` returns `(false, "Invalid Snark Proof")`
(`RailgunLogic.sol:472-473`), and `transact` reverts with `RailgunSmartWallet: Invalid Snark Proof`
(`RailgunSmartWallet.sol:113-116`). The probe shows the `validateTransaction` result on both networks
for one appended byte. A relayer cannot re-prove with its own memo either: the circuit checks the
spender's EdDSA signature over a hash that includes `boundParamsHash` (`joinsplit.circom:37-56`). The
only path around the check is the gas-estimation origin `0x…dEaD` (`Verifier.sol:117-124`), which no
key controls. The same holds for `annotationData`, the blinded keys and the four ciphertext words.

**Scenario 5: a decrypted opening, without the spending key.** No valid proof. The opening a KEM
break yields is the encoded MPK, random, value, token and memo text: enough to recompute
npk = Poseidon(MPK, random) and the commitment and to link the note to the receiver's public address,
which is the privacy loss. Spending needs three private inputs the opening does not contain: the
BabyJubJub spending public key and an EdDSA-Poseidon signature by its private key over the message
hash (`joinsplit.circom:17-18`, `:48-56`), and the nullifying key, with
Poseidon(publicKey.x, publicKey.y, nullifyingKey) = MPK (`:68-71`), npk = Poseidon(MPK, randomIn)
(`:81-83`) and nullifier = Poseidon(nullifyingKey, leafIndex)
(`circuits:src/library/nullifier-check.circom:10-17`). The spending key is on its own BIP-32 path
`m/44'/1984'/0'/0'/i'` (`engine:dist/key-derivation/wallet-node.js:16`) and its public key is never
published (the address carries the MPK, a Poseidon hash of it); the nullifying key is Poseidon of the
32-byte viewing private key (`wallet-node.js:89-92`), so even a discrete-log break of the viewing key,
which yields the Ed25519 scalar (SHA-512 of that seed, clamped), not the seed, does not give it.
Without a satisfying witness the witness generator stops on a constraint, so there is nothing to
prove. A KEM break costs privacy, not funds. The limit of this claim: a quantum adversary that can
break the KEM's elliptic-curve half can also take discrete logs on BN254, recover the Groth16 setup
trapdoors from the proving key and forge proofs, and break BabyJubJub EdDSA for any published key. That
is a property of the proof system and the signature, independent of the note KEM, and outside what a
KEM swap can fix.

**Blockers.** None for scenarios 2–5 on the contract or circuit side. What they need is wallet code:
the memo framing, the combiner at the call sites above, a sender-side copy of the KEM secret for the
sender's history, and a receiver address that carries (or points to) the post-quantum key. Scenario 6
(a shield to another user) needs a contract change: `ShieldCiphertext` is fixed at 128 bytes.

## 5. Fallback

Not needed: the circuit artifacts were obtained (IPFS tarball, integrity checked) and run, in the
checkout's own tests and in the baseline.

## Third-party code

| Code | License | How it is used |
|---|---|---|
| Railgun contracts, tests, helpers (`Railgun-Privacy/contract` at `36bcf5e`) | `UNLICENSED` | fetched by `fetch.sh` outside the repository; build output read at runtime; never copied |
| `railgun-circuit-test-artifacts` 0.0.1 | no license field | installed by the checkout's `yarn.lock`; read at runtime |
| Railgun circuits (`Railgun-Privacy/circuits-v2` at `0aa2d13`) | "No License is provided" | read outside the repository, cited only |
| snarkjs 0.5.0 | GPL-3.0 | loaded at runtime from the checkout's `node_modules`; not a dependency here |
| `@railgun-community/engine` 9.9.1 | MIT | npm dependency |
| ethers 6.14.3 | MIT | npm dependency |
| engine's transitive dependencies | include `@railgun-community/circomlibjs` (GPL-3.0) | installed into `node_modules` only |
