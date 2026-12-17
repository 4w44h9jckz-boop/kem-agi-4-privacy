# Railgun at `36bcf5e`: the contracts, the baseline transfer, and what a KEM swap touches

In this note we give our findings for the KEM swap in Railgun (`README.md`), collected on
2026-11-30. References are `file:line` in the fetched checkout of
`https://github.com/Railgun-Privacy/contract` at `36bcf5ed7cf94bfafb6e1a303e1832c769c16780`
(`contracts/...`, `helpers/...`, `test/...`), in the MIT engine `@railgun-community/engine` 9.9.1
under `railgun/node_modules` (`engine:dist/...`), and in
`https://github.com/Railgun-Privacy/circuits-v2` at `0aa2d13763a9fcfbb7b7ea9c02e004e71f1394bb`
(`circuits:src/...`). Railgun's contracts carry `UNLICENSED`, and the circuits repository says "No
License is provided for any party under any circumstances", so none of their code is copied here,
only references and paraphrases.

## Reproduce

```sh
railgun/fetch.sh                                 # clone at 36bcf5e into /root/deps/railgun-contract, yarn install --frozen-lockfile, hardhat compile
npm ci --prefix railgun                          # the engine (MIT) and ethers
node railgun/baseline.js --network devnode       # on chain/devnode.py (EELS, fork bogota)
node railgun/baseline.js --network hardhat       # on the checkout's own `hardhat node` (Hardhat 2.28.3, Osaka)
```

`fetch.sh` is idempotent, and `RAILGUN_CONTRACT_DIR` moves the checkout. It needs github.com,
registry.npmjs.org, `ipfs-lb.com` (the circuit artifacts tarball, 1,016,470,991 bytes, pinned by
sha512 in the checkout's `yarn.lock:4420-4425`) and binaries.soliditylang.org (solc 0.8.17, for
Hardhat). From an empty yarn cache it took 1 min 27 s, and `npm ci` 3 s. Fetch, `npm ci` and a
Hardhat run also passed from a clean copy of `railgun/` and `chain/`, an empty yarn cache and a
fresh checkout directory.

`baseline.js` takes `--network devnode|hardhat|rpc` (`rpc` uses `RPC_URL` and a funded key in
`RAILGUN_PK`), `--out-dir DIR` (default `railgun/results/`), `--repeat N` (receiver decryption
timings, default 200), `--prove-repeat N` (extra proofs of the same witness, default 5) and
`--no-probes`. On `devnode` and `hardhat` it starts the node on a free port and funds a key it
generates in memory, never printed or written. Railgun keys come from a BIP-39 mnemonic the engine
generates in memory. `DEVNODE_PYTHON` overrides `/root/deps/venv/bin/python`. The records in
`bench/results/` were written with `--out-dir bench/results` from a clean worktree
(`uncommittedChangesInRailgunOrChain` is false).

The circuit source cited below is not needed to run anything. To read it, and to run the
checkout's unmodified tests:

```sh
git clone https://github.com/Railgun-Privacy/circuits-v2 /root/deps/railgun-circuits-v2
git -C /root/deps/railgun-circuits-v2 checkout 0aa2d13763a9fcfbb7b7ea9c02e004e71f1394bb
```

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

The ciphertext structs:
- `CommitmentCiphertext` (`contracts/logic/Globals.sol:38-44`): `bytes32[4] ciphertext`,
  `bytes32 blindedSenderViewingKey`, `bytes32 blindedReceiverViewingKey`, `bytes annotationData`
  (for the sender alone to decrypt, by its comment), `bytes memo` (appended to the note ciphertext
  for decryption, by its comment). Four fixed words, two fixed keys, two variable fields, none of
  which the contract parses. The comment orders the words as IV and tag, the encoded MPK (sender
  MPK XOR receiver MPK), random and amount, token. The engine orders the data words as encoded MPK,
  token, random || value
  (`engine:dist/note/transact-note.js:154-159`, `:276-281`), the test helper as the comment does
  (`helpers/logic/note.ts:318-326`)
- `ShieldCiphertext` (`Globals.sol:46-49`): `bytes32[3] encryptedBundle` (shared IV 16, tag 16,
  random 16, sender IV 16, receiver viewing public key 32) and `bytes32 shieldKey`, the public key
  the shared key comes from. 128 bytes, no variable field. `ShieldRequest` (`Globals.sol:21-24`) is
  a preimage and this ciphertext only
- `BoundParams` (`Globals.sol:57-67`): `uint16 treeNumber`, `uint72 minGasPrice`, `UnshieldType
  unshield`, `uint64 chainID`, `address adaptContract`, `bytes32 adaptParams`,
  `CommitmentCiphertext[] commitmentCiphertext` (one per output, minus the unshield output)
- `Transaction` (`Globals.sol:69-76`): proof, `merkleRoot`, `nullifiers[]`, `commitments[]`,
  `boundParams`, `unshieldPreimage`

The proof's public inputs. `Verifier.verify` (`contracts/logic/Verifier.sol:87-125`) picks the
verifying key by (`nullifiers.length`, `commitments.length`) (`:88-95`, "Verifier: Key not set"
otherwise) and forms `2 + n + c` inputs (`:98-112`): `merkleRoot`, `hashBoundParams(boundParams)`,
the nullifiers, the commitments. `hashBoundParams` reduces the keccak256 of the whole ABI-encoded
struct modulo the SNARK scalar field (`Verifier.sol:63-65`), so every output's `annotationData`
and `memo` is hashed. `Snark.verify` requires each input below the field
(`contracts/logic/Snark.sol:156-162`), which the reduction guarantees. `unshieldPreimage` is bound
by requiring its hash to be the last commitment (`contracts/logic/RailgunLogic.sol:446-464`). In
the circuit, `boundParamsHash` is a public signal (`circuits:src/library/joinsplit.circom:10`), and
the spending key's EdDSA-Poseidon signature covers Poseidon(merkleRoot, boundParamsHash,
nullifiers, commitments) (`joinsplit.circom:37-56`). Thus the memo is bound twice, by the Groth16
statement and by the spender's signature.

The baseline checks the contract's `hashBoundParams` against the engine's `hashBoundParamsV2`
(`engine:dist/transaction/bound-params.js:9-15`) on the real transaction. The engine and the test
helper (`helpers/logic/transaction.ts:99-115`) encode `minGasPrice` as `uint48` where the contract
has `uint72`, which gives the same ABI word below 2^48.

Note that one exception exists by design: when `tx.origin` is `0x...dEaD`, `Verifier.verify`
returns true whatever the pairing says (`Verifier.sol:117-124`, `Globals.sol:10`), for gas
estimation. No one holds that key, so no mined transaction can use it, while `eth_call` and
`eth_estimateGas` can, and the probes below do.

Events:
- `Transact(uint256 treeNumber, uint256 startPosition, bytes32[] hash, CommitmentCiphertext[]
  ciphertext)` (`RailgunLogic.sol:65-70`), emitted in `RailgunSmartWallet.transact`
  (`contracts/logic/RailgunSmartWallet.sol:199-201`, only with at least one commitment). It copies
  each `boundParams.commitmentCiphertext[i]` struct whole (`RailgunLogic.sol:528-531`), so `memo`
  and `annotationData` are emitted verbatim
- `Shield(uint256 treeNumber, uint256 startPosition, CommitmentPreimage[] commitments,
  ShieldCiphertext[] shieldCiphertext, uint256[] fees)` (`RailgunLogic.sol:72-78`), emitted at
  `RailgunSmartWallet.sol:84`, with the ciphertext copied verbatim from the request (`:74`) and the
  fee-adjusted preimage (`:66-68`, `RailgunLogic.sol:258-264`)
- `Action(address caller, TXConfig[] txconfigs)` (`RailgunLogic.sol:60-63`) carries each
  transaction's `boundParamsHash` (`Globals.sol:14-19`, `RailgunSmartWallet.sol:129-136`, `:172`);
  and `Nullified(uint16, bytes32[])` (`RailgunLogic.sol:82`)

Every check on `memo`, `annotationData` and ciphertext lengths:
- `memo` and `annotationData` appear only as the two struct fields (`Globals.sol:42-43`). No
  contract reads their length or content
- the only length checks are on the array: `commitmentCiphertext.length` equals
  `commitments.length - 1` with an unshield (`RailgunLogic.sol:440-444`) and `commitments.length`
  without (`:465-469`); `sumCommitments` (`:400-414`) sizes the event arrays from it
- the gas checks, a gas price of at least `minGasPrice` (`RailgunLogic.sol:425`, type-0 only) and
  the precompile calls, which pass all gas but 2,000 (`Snark.sol:50`, `:75`, `:132`), do not touch
  them. The proxy (`contracts/proxy/Proxy.sol:59-89`) forwards calldata whole
- there is no relay adapt at this commit: `contracts/adapt/Relay.sol` was removed in `7bc4ffc`
  ("Remove deprecated contracts", 2026-07-30). Its last version
  (`7bc4ffc^:contracts/adapt/Relay.sol`) checked only that the gas left exceeds `minGasLimit`
  (`:312`), and hashed nullifiers and action data into `adaptParams`

Shields. A shield has no proof. `shield` (`RailgunSmartWallet.sol:21-91`) validates the preimage
(`:54-57`: value non-zero, npk in the field, `RailgunLogic.sol:219-233`), checks the blocklist
(`:60-63`), pulls the tokens minus the fee (`:66-68`), hashes the adjusted preimage (`:71`), copies
the ciphertext (`:74`) and emits it (`:84`). In the ciphertext (`engine:dist/note/shield-note.js:58-82`,
`helpers/logic/note.ts:246-276`), `encryptedBundle[0]` is the AES-256-GCM IV || tag, `[1]` the
GCM-encrypted 16-byte note random || a CTR IV, `[2]` the receiver's 32-byte viewing public key under
AES-256-CTR keyed by the shield private key (so the shielder can see whom it shielded to), and
`shieldKey` that key's Ed25519 public key. The GCM key is SHA-256 of the Ed25519 point shared
between `shieldKey` and the receiver's viewing key. The wallet SDK, and the baseline, derive the
shield private key as keccak256 of the EOA's signature over `RAILGUN_SHIELD`
(`shield-note.js:32-35`). Value, token and npk are public in the preimage. Neither
`ShieldCiphertext`, `ShieldRequest` nor `shield(ShieldRequest[])` has a variable-length field, so a
KEM ciphertext for a shield to another user needs a contract change (scenario 6, as expected
before the work). A shield to oneself needs no KEM, since the random can come from one's own key.

## 2. How the repository's tests prove

- circuit artifacts: npm `railgun-circuit-test-artifacts` 0.0.1, loaded by
  `helpers/logic/artifacts.ts:1`, with 91 circuits, every (nullifiers, commitments) with
  n + c <= 14, each a brotli `wasm.br`, `zkey.br` and `vkey.json`. Its 01x02 `zkey.br` and
  `vkey.json` are byte-identical to the IPFS directory listed for 01x02 in
  `helpers/logic/artifactsIPFSHashes.ts:3` (`QmWFEVTT...`, fetched and compared). The checkout's
  VKeySetter task loads keys (`tasks/deploy/vkeysetter/artifacts.json`, 54 circuits, 01x02 under
  `QmZab8os...`) with the same `alpha1` and another `delta2`: a different phase-2 setup of the same
  shape. Thus the baseline proves with the test setup the repository's own tests use, and not with
  the VKeySetter keys
- snarkjs 0.5.0 `groth16.fullProve(inputs, wasm, zkey)`, with the WASM witness generator
  (`helpers/logic/prover.ts:47-53`); the engine's `Prover` calls the same function
  (`engine:dist/prover/prover.js:25-48`, `:206-243`)
- `--skip-long-tests` (the default `yarn test`, `package.json:13`) makes no real proof: the
  smart-wallet tests send from the bypass origin with zero proofs
  (`test/logic/railgunsmartwallet.ts:31-34`, `helpers/logic/transaction.ts:484-518`), and the dummy
  proof test uses 1x2, 2x3, 8x4 and 12x2 (`helpers/logic/artifacts.ts:44-61`). Without the flag,
  `test/logic/verifier.ts:189-269` proves and verifies on chain one transaction for each of the 91
  circuits, and `test/logic/railgunlogic.ts:800-825` proves one and checks `validateTransaction`
- circuit inputs (`helpers/logic/transaction.ts:57-75`, engine `prover.js` `formatRailgunInputs`),
  the signals of `circuits:src/library/joinsplit.circom:9-25`: public `merkleRoot`,
  `boundParamsHash`, `nullifiers`, `commitmentsOut`; private `token`, `publicKey` (the BabyJubJub
  spending key), `signature` (R8x, R8y, S), `randomIn`, `valueIn`, `pathElements`,
  `leavesIndices`, `nullifyingKey`, `npkOut`, `valueOut`
- the sender's note encryption. The 15-byte sender random (zero when the sender shows its address)
  XOR the 16-byte note random is hashed with SHA-512 to an Ed25519 scalar r, and the blinded keys
  are r*V_sender and r*V_receiver (`engine:dist/utils/keys-utils.js:113-136`,
  `helpers/global/crypto.ts:265-314`). The shared key is SHA-256 of (sender viewing
  scalar)*(blinded receiver key) (`keys-utils.js:154-168`, `crypto.ts:246-258`), equal to (receiver
  viewing scalar)*(blinded sender key). AES-256-GCM, with a random 16-byte IV and a 16-byte tag,
  covers encoded MPK, token, random || value and the memo text: `ciphertext[0]` is IV || tag,
  `ciphertext[1..3]` the three blocks, and `memo` the encrypted memo text under the same stream and
  tag (`engine:dist/note/transact-note.js:144-178`, `engine:dist/transaction/transaction.js:176-221`).
  `annotationData` is AES-256-CTR under the sender's own viewing private key of output type ||
  sender random, 15 zero bytes, wallet source: 62 bytes with its IV (`engine:dist/note/memo.js:111-133`)
- the receiver, per Transact commitment, takes the shared key from its viewing private key and
  `blindedSenderViewingKey`, GCM-decrypts `ciphertext[1..3] || memo` with the IV and tag of
  `ciphertext[0]`, and keeps the note only if Poseidon(Poseidon(MPK, random), token, value) equals
  the onchain commitment (`engine:dist/wallet/abstract-wallet.js:348-393`,
  `transact-note.js:222-238`, `helpers/logic/note.ts:397-439`). `decryptLeaf` turns a GCM failure
  into "not mine" (`abstract-wallet.js:328-337`). A shield's note is rebuilt from the public
  preimage and the random decrypted under the key from `shieldKey` (`abstract-wallet.js:396-433`)

The unmodified test suite on Hardhat 2.28.3's in-process network: `--skip-long-tests` gives 98
passing in 38 s (41 s wall), every suite (governance, logic, proxy, token, treasury). The long tests
of `test/logic/{railgunlogic,railgunsmartwallet,verifier,snark}.ts` give 33 passing in 6 min 45 s,
among them "Should verify proofs" (a real proof for each of the 91 circuits, verified by the
deployed Verifier) and "Should validate transaction" (a real proof through `validateTransaction`).

## 3. The baseline transfer (scenario 1)

`railgun/baseline.js` with `railgun/src/` uses no test helper of the checkout. It reads only the
checkout's build output (ABI and bytecode, `railgun/src/env.js`), the circuit artifacts and
snarkjs, at runtime by path. The wallet side is the MIT engine as it ships: BIP-32 key derivation,
`ShieldNoteERC20.serialize`, the V2 `Transaction` builder (outputs, blinding, shared keys,
`encryptV2`, bound parameters, inputs), `signEDDSA` over the Poseidon sighash,
`Prover.proveRailgun` with its local verification, `V2Events` and `TransactNote.decrypt`. The glue
(`railgun/src/railgun.js`) is a wallet object with the four methods the engine's `Transaction`
asks for, an artifact getter, a Poseidon commitment tree (`railgun/src/merkle.js`) and a scan loop
that mirrors the receive side of `AbstractWallet.createScannedDBCommitments`.

It deploys as the checkout's `deploy:test` task does (`tasks/deploy/test.ts:48-126`), with the real
`RailgunSmartWallet` in place of that task's test stub: Poseidon T3/T4 libraries with the bytecode
of the checkout's compile task (`tasks/overrides.ts:24-38`), `RailgunSmartWallet` linked to them
behind a `PausableUpgradableProxy` owned by a `ProxyAdmin`, `initializeRailgunLogic` with 25 bp
fees, the 1x2 verifying key and a `TestERC20`. It shields 1e18 to A, who receives 9.975e17 after
the fee, finds the note by trial decryption and rebuilds the tree. A sends 4e17 to B with the
change to itself (1x2), proved with the test package's 01x02 artifacts. The probes run, the
transfer is mined, and B scans all three commitments.

From `bench/results/2026-11-30-railgun-baseline-{devnode,hardhat}-2.json` (commits `72e2aec` and
`9c5d15c`), each with 200 decryption repeats and 5 extra proofs:

| | devnode (EELS bogota) | Hardhat 2.28.3 (Osaka, as mainnet today) |
|---|---|---|
| transfer (1x2) gas used | 1,380,848 (execution 1,185,008 + EIP-8037 state 195,840) | 1,074,832 |
| transfer calldata | 1,892 bytes (975 zero) | 1,892 bytes (973 zero) |
| of which per output: `CommitmentCiphertext` ABI-encoded | 384 bytes (4 words, 2 keys, `annotationData` 62 B, `memo` 0 B) | same |
| shield (1 note) gas used / calldata | 1,414,321 (execution 924,721 + state 489,600) / 356 bytes | 850,709 / 356 bytes |
| proving, first proof: witness + Groth16 (`fullProve`) | 1,217 ms | 1,197 ms |
| proving, 5 more proofs of the same witness | mean 1,022 ms (962-1,068) | mean 1,006 ms (961-1,047) |
| local `groth16.verify` in the engine's Prover | 145 ms | 131 ms |
| receiver: trial decryption that finds its note (shared key, GCM, re-hash) | mean 0.606 ms, median 0.547 ms (n = 200) | mean 0.635 ms, median 0.539 ms |
| receiver: trial decryption of a note not its own (GCM fails) | mean 0.349 ms, median 0.311 ms | mean 0.346 ms, median 0.302 ms |
| receiver: scan of all 3 commitments (shield + 2 outputs) | 3.1 ms | 3.3 ms |
| whole run, wall | 54 s | 12 s |

Proving and decryption run in Node, so the two columns are two runs of the same code. The devnode
gas is bogota's: the transfer creates two storage slots, the nullifier and the new root in
`rootHistory`, at 97,920 state gas each. The Osaka column is today's mainnet cost. Deployment gas is
in the records; the `RailgunSmartWallet` runtime is 23,981 bytes, under both forks' code size
limits.

On both networks:
- the local tree root equals the contract's `merkleRoot` after the shield and after the transfer
- the contract's `hashBoundParams` equals the engine's `hashBoundParamsV2`
- `validateTransaction` returns `(true, "")` for the proved transaction
- the transfer is mined with status 1 and its nullifier marked spent
- B finds one note, 4e17 of the deployed token, with a tree root equal to the contract's
- A finds its 5.975e17 change

The probes, by `eth_call` and `eth_estimateGas` before the transfer is sent:
- with one byte appended to output 0's `memo`, `validateTransaction` returns
  `(false, "Invalid Snark Proof")` on both networks
- `eth_estimateGas` of the same `transact` from the bypass origin, with output 0's `memo` set to
  random bytes of each envelope size, is in `README.md`. Against no memo, 1 + 1,088 bytes add 30,345
  gas on the devnode and 30,325 on Hardhat, 1 + 9,720 bytes add 268,736 and 268,695, and 1 + 9,752
  bytes add 269,555 and 269,501

The bypass path still runs the pairing and every other check, and its estimate for today's
transaction is about 24,300 above the mined gas on the devnode and 16,800 on Hardhat. Thus a
1,089- or 9,753-byte memo goes through `transact` without a revert, at about 28 gas per memo byte:
16 for non-zero calldata, 8 for the event's log data, the rest for copying and hashing. Scenarios 2
and 3 measure the added gas on mined, proved transactions.

## 4. What the swap touches

We wrote this section before building scenarios 2 to 5 in `railgun/scenarios.js`, and `README.md`
has their results.

Scenario 2, an ML-KEM-768 ciphertext (1,088 B) and a suite id in `memo`:
- the contract: `memo` is an unbounded `bytes` (`Globals.sol:43`) that no contract checks. It is
  hashed into `boundParamsHash` (`Verifier.sol:63-65`, `:102`), so the proof binds it, and
  `Transact` emits it verbatim (`RailgunLogic.sol:528-531`, `RailgunSmartWallet.sol:199-201`). A
  1,089-byte memo adds 1,120 calldata bytes per output (35 ABI words) and about 30,300 gas
  (estimate)
- the circuit sees only `boundParamsHash` (`joinsplit.circom:10`, `:37-56`), and the input and
  output counts alone choose it (`Verifier.sol:88-95`)
- the wallet carries the change. The engine already puts the GCM-encrypted memo text in `memo`,
  under the note's GCM stream and tag (`transact-note.js:154-177`), and the receiver appends `memo`
  to the GCM data (`transact-note.js:228`). Thus the envelope is framed as
  `memo = suite_id || kem_ct || encrypted memo text`. A wallet that knows only today's scheme fails
  GCM authentication with its ECDH-only key, `TransactNote.decrypt` throws and `decryptLeaf`
  returns "not mine" (`abstract-wallet.js:328-337`), the path of the baseline's failed trial
  decryptions (about 0.3 ms). A legacy memo has no framing, so a new wallet tries both: a legacy
  memo longer than 1,088 bytes fails the hybrid parse or tag, then decrypts as legacy
- the engine decrypts the sender's sent notes with the key from `blindedReceiverViewingKey`
  (`abstract-wallet.js:372`, `:385`). With a hybrid key the sender cannot recompute the KEM secret,
  so it keeps it, e.g. sealed in `annotationData`, which is unbounded, sender-only
  (`memo.js:111-133`) and bound by the proof. That changes the wallet format and no contract
- two other places derive the same key: the broadcaster's fee-note check
  (`engine:dist/validation/extract-transaction-data-v2.js:214`) and Ledger clear-signing
  (`engine:dist/transaction/clear-sign-verify.js:77`). Under clear-signing the device encrypts the
  note (`transaction.js:195-198`), so it would have to encapsulate. Its 32-byte memo cap
  (`engine:dist/wallet/clear-sign.js:33`, `:203-205`) is on the memo text the device shows; the
  contract field has none
- today's 0zk address encodes only the MPK and the Ed25519 viewing key
  (`engine:dist/key-derivation/bech32.js`), so the 1,184-byte ML-KEM-768 key needs a new address
  version or a lookup (scenario 7)

Where the hybrid key goes in engine 9.9.1:
- sender: `Transaction.finalizeTransactionRequest` (`engine:dist/transaction/transaction.js:176-181`)
  computes the blinded keys (`getNoteBlindingKeys`) and the per-output key
  `getSharedSymmetricKey(senderViewingKeys.privateKey, blindedReceiverViewingKey)`; `:206` passes it
  to `note.encryptV2(txidVersion, sharedKey, ...)`; `:213-221` builds the `CommitmentCiphertext`,
  with `memo` at `:220`. The hybrid replaces `sharedKey` with a combiner over the 32-byte ECDH key
  and the KEM secret (with the suite id and the KEM ciphertext), and prefixes `memo` with the suite
  id and the KEM ciphertext. `encryptV2` and AES-256-GCM stay
- receiver: the V2 branch of `AbstractWallet.createScannedDBCommitments`
  (`engine:dist/wallet/abstract-wallet.js:366-393`, the key at `:371`, `decryptLeaf` with `memo` at
  `:375`) into `TransactNote.decrypt` (`engine:dist/note/transact-note.js:222-238`, memo appended
  to the GCM data at `:228`, `AES.decryptGCM` at `:233`). The hybrid parses `memo`, decapsulates,
  combines and passes the rest of `memo` on
- `getSharedSymmetricKey` (`engine:dist/utils/keys-utils.js:154-168`, SHA-256 of the Ed25519 point)
  sees neither the KEM ciphertext nor the suite, so the combiner goes at the call sites above,
  which have both. Shields use the same function (`shield-note.js:58-82`,
  `abstract-wallet.js:396-433`) but have no room for a KEM ciphertext

Scenario 3, FrodoKEM-640 (the round-3 design then; `README.md` has the salted one's figures): no
contract or circuit check depends on the length either. A 9,721-byte memo passes `transact`, adding
9,728 calldata bytes and about 268,700 gas per output (estimate). The limits that exist are network
rules. geth's transaction pool refuses transactions over 128 KiB; a 1x2 with two FrodoKEM outputs is
about 21 KB, and the engine caps a transaction at 5 outputs (`transaction.js:131-134`), about 50 KB,
though a batch of several Railgun transactions in one `transact` could approach the cap. EIP-7825
caps a transaction at 2^24 gas, far above 1.07 M + 0.27 M per FrodoKEM output. The EIP-7623 calldata
floor does not bind: about 43,460 tokens, or about 0.46 M gas, against 1.36 M used.

Scenario 4, a relayer that alters `memo` after proving. The altered bytes change
`abi.encode(boundParams)`, so `hashBoundParams` (`Verifier.sol:63-65`, called at `:102`) gives an
`inputs[1]` other than the one proved. The pairing check in `Snark.verify` (`Snark.sol:147-179`,
via `Verifier.sol:115`) returns false, `Verifier.verify` returns it (`:123`),
`validateTransaction` returns `(false, "Invalid Snark Proof")` (`RailgunLogic.sol:472-473`), and
`transact` reverts with `RailgunSmartWallet: Invalid Snark Proof`
(`RailgunSmartWallet.sol:113-116`). A relayer cannot re-prove with its own memo, since the circuit
checks the spender's EdDSA signature over a hash that includes `boundParamsHash`
(`joinsplit.circom:37-56`). The only way around the check is the gas-estimation origin
`0x...dEaD` (`Verifier.sol:117-124`), which no key controls. The same holds for `annotationData`,
the blinded keys and the four ciphertext words.

Scenario 5, a decrypted opening without the spending key. A KEM break yields the encoded MPK,
random, value, token and memo text: enough to recompute npk = Poseidon(MPK, random) and the
commitment, and to link the note to the receiver's public address, which is the privacy loss.
Spending needs three private inputs the opening lacks: the BabyJubJub spending public key, an
EdDSA-Poseidon signature by its private key over the message hash (`joinsplit.circom:17-18`,
`:48-56`), and the nullifying key, with Poseidon(publicKey.x, publicKey.y, nullifyingKey) = MPK
(`:68-71`), npk = Poseidon(MPK, randomIn) (`:81-83`) and nullifier = Poseidon(nullifyingKey,
leafIndex) (`circuits:src/library/nullifier-check.circom:10-17`). The spending key is on its own
BIP-32 path `m/44'/1984'/0'/0'/i'` (`engine:dist/key-derivation/wallet-node.js:16`), and its public
key is never published: the address carries the MPK, a Poseidon hash of it. The nullifying key is
Poseidon of the 32-byte viewing private key (`wallet-node.js:89-92`), and a discrete-log break of
the viewing key yields the Ed25519 scalar (SHA-512 of that seed, clamped) and does not yield the
seed. Without a satisfying witness the generator stops on a constraint, so a KEM break costs
privacy only. A quantum adversary that breaks the KEM's elliptic-curve half can also take discrete
logs on BN254, recover the Groth16 setup trapdoors from the proving key and forge proofs, and break
BabyJubJub EdDSA for any published key. That belongs to the proof system and the signature, and no
note KEM swap fixes it.

Thus nothing on the contract or circuit side blocks scenarios 2 to 5. They need wallet code: the
memo framing, the combiner at the call sites above, a sender-side copy of the KEM secret, and an
address that carries or points to the post-quantum key. Scenario 6, a shield to another user,
needs a contract change, since `ShieldCiphertext` is fixed at 128 bytes.

## 5. Fallback

Had Railgun's circuit artifacts not run here, scenarios 1 to 4 would have computed the bound
parameters' hash over both ciphertexts and checked that the proof's public inputs keep their
shape, a weaker result. It was not needed, since the circuit artifacts were obtained (the IPFS
tarball, integrity checked) and run, in the checkout's own tests and in the baseline.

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
