# railgun: swapping Railgun's note KEM

In this directory we swap Railgun's note encryption to a hybrid post-quantum suite, then swap the
post-quantum half again, on Railgun's own contracts and circuits, with neither changed.
`scenarios.js` tests seven scenarios with real Groth16 proofs, on the local chain (`chain/`) and on
Hardhat ([Run](#run), [Results](#results)), and `spec/differential.py` compares the pool code with
the Lean model's trace. Note that no proof covers this directory's code.

Railgun's contracts carry `UNLICENSED`. `fetch.sh` clones them at commit `36bcf5e` into
`/root/deps/railgun-contract`, outside the repository, and builds them there. The scripts load the
checkout's compiled contracts, snarkjs and circuit test artifacts at runtime, and nothing of
theirs is copied here. Railgun's engine, `@railgun-community/engine` 9.9.1, is MIT and an npm
dependency. `NOTES.md` has the findings on the contracts, with `file:line` references into the
checkout.

## How the swap works

- a suite is the specification's `hybrid` (`spec/pool.mjs`, a port of the pool shape in
  `spec/lean/PQSAP.lean`) of Railgun's key agreement as today, Ed25519 ECDH between the blinded
  viewing keys of each `CommitmentCiphertext`, and a post-quantum KEM: ML-KEM-768 for `0xf1`,
  salted FrodoKEM-640-AES from liboqs 0.16.0 for `0xf2` (9,752-byte ciphertext). Both KEMs come
  from the wallet crate through `wallet/target/release/kemtool --serve`
- the ids are in the experimental range `0xf0` to `0xfe` of `erc/erc-agile-kem-suites.md`. With
  Railgun's key agreement and their own combiner, these are not the ERC's suites and never appear
  in an ERC-6538 meta-address. Until `6db4049` they were `0x11` and `0x12`, ids a later ERC could
  assign
- the note's AES-256-GCM key is SHA3-256 over the suite id, both shared secrets and both
  ciphertexts
- the KEM ciphertext travels in `memo` as `suite_id || kem_ciphertext || the engine's memo bytes`,
  and `memo` is in the bound parameters, whose hash is a public input of the proof. `Transact`
  emits it verbatim, and no contract checks its length
- the engine builds the sender's unsigned transaction. `src/pq.js` then replaces the receiver's
  output ciphertext, through a hook in `buildTransfer`, and recomputes the bound parameters' hash
  before signing and proving. The note commitment does not depend on the ciphertext, so the
  proof's other public inputs stay the same
- the receiver runs the hybrid's `poolReceive` with Railgun's note AEAD (`tryDecryptPq` in
  `src/pq.js`). A note without an envelope it knows goes through today's decryption
- `spec/differential.py` checks that `spec/pool.mjs` on the specification's toy suites prints
  Lean's 124 pool lines, and it does

## Run

```bash
railgun/fetch.sh
```

```bash
npm ci --prefix railgun
```

```bash
(cd wallet && cargo build --release)
```

```bash
node railgun/scenarios.js --network devnode
```

```bash
node railgun/scenarios.js --network hardhat
```

```bash
node railgun/baseline.js --network devnode --out-dir bench/results
```

```bash
python3 railgun/spec/differential.py /root/.elan/bin/lake
```

`cargo build` produces `kemtool`. `devnode` is `chain/devnode.py` (the execution specs, fork
bogota), and `hardhat` the checkout's Hardhat node (Osaka, today's mainnet rules). `baseline.js`
runs today's transfer alone, with its probes. `e2e-leg.mjs` is the Railgun part of the end-to-end
run (`wallet/src/bin/e2e.rs`). Keys are generated in memory or derived from a seed in the
environment, and never printed.

The records of `scenarios.js` and `baseline.js` name the delivery profiles their transfers run
under, with the ids the scripts compute (`src/profiles.js`):
`checklist/descriptors/profiles/railgun.json` for output 0 of a hybrid transfer, and
`railgun-v1.json` for today's transfers and every change output. Under `produced` they list each
output's CommitmentCiphertext as the profile's envelope, and each receiver address (with the suite
list a version 2 address commits to), with the verdict each run expects. `e2e-leg.mjs` lists its
transfers' bytes the same way, and the end-to-end run puts them in its record.
`python3 checklist/experiments/check.py <record>` reads these bytes under the profiles.

## Results

From these records in `bench/results/`, each from a clean worktree:
- `2026-12-01-railgun-scenarios-devnode-2.json` and `-hardhat-2.json` (commit `9a8836a`): all 30
  checks pass on both chains
- `2026-11-30-railgun-baseline-{devnode,hardhat}-2.json`
- `2026-11-30-railgun-differential-trace.json`
- `2026-12-17-railgun-scenarios-{devnode,hardhat}.json` and
  `2026-12-17-railgun-baseline-{devnode,hardhat}.json` (commit `b69026e`): the same 30 checks pass
  on both chains, and the records list each output's envelope and each address under the profiles;
  `checklist/experiments/check.py` reads all of them as the runs expect
- `2026-12-21-railgun-scenarios-{devnode,hardhat}.json` and
  `2026-12-21-railgun-baseline-{devnode,hardhat}.json` (commit `4a307a8`): the same again, after
  the delivery descriptor drafts' follow-up, under both profiles' current ids

Older scenario records stay there: `2026-11-30-railgun-scenarios-{devnode,hardhat}-3.json` with
the salted FrodoKEM, and earlier ones with the round-3 FrodoKEM (9,720-byte ciphertext).

The added gas compares the same spend from the same state, built with the envelope and with today's
encryption. The difference between two mined transfers does not measure it, since tree position
alone moved a transfer's gas by 65,522 on Hardhat between outputs at positions 5-6 and 7-8. Before
`9a8836a` this README used that difference (+95,320 and +102,668 for `0xf1`, and about 4,000 off
for `0xf2`), and the records keep it as `mined_gas_minus_scenario_1`. The 2026-12-01 records
without `-2` ran with seven shielded notes and do not give this figure.

| Per transfer (1 input, 2 outputs, one to the receiver) | Hardhat (Osaka) | devnode (bogota) |
|---|---|---|
| today's transfer: gas | 1,069,469 | 1,368,409 |
| today's transfer: calldata | 1,892 B | 1,892 B |
| `0xf1` (+ ML-KEM-768): added gas per output | +30,252 | +30,271 |
| `0xf1`: added calldata per output | +1,120 B | +1,120 B |
| `0xf2` (+ salted FrodoKEM-640): added gas per output | +269,440 | +269,482 |
| `0xf2`: added calldata per output | +9,760 B | +9,760 B |
| proving without the envelope / with it (median of 3, ms) | 1,068 / 1,024 (`0xf1`), 1,156 / 1,130 (`0xf2`) | 995 / 1,146 (`0xf1`), 939 / 926 (`0xf2`) |
| receiver, own note, median: today | 0.54 ms | 0.53 ms |
| receiver, own note, median: `0xf1` | 1.08 ms | 0.92 ms |
| receiver, own note, median: `0xf2` | 1.96 ms | 2.02 ms |
| KEM decapsulation alone: `0xf1` / `0xf2` | 0.034 / 0.39 ms | 0.033 / 0.39 ms |

The envelope changes only the bound parameters' hash and never enters the circuit, so proving
time is the same within noise. Note that the receiver times include a round trip to `kemtool` per
note, about 0.5 ms.

`baseline.js` also estimates today's transfer with a memo of each envelope size, through the
contract's gas-estimation path. These estimates agree with the added gas above (+30,325 and
+269,501 on Hardhat):

| memo | Hardhat | devnode |
|---|---|---|
| none | 1,091,625 | 1,405,101 |
| 1 + 1,088 B | 1,121,950 | 1,435,446 |
| 1 + 9,720 B (round-3) | 1,360,320 | 1,673,837 |
| 1 + 9,752 B (salted) | 1,361,126 | 1,674,656 |

### Scenarios

| Scenario | Result |
|---|---|
| 1, a transfer as today | proved with a real Groth16 proof (Railgun's 1x2 circuit artifacts), mined, and found by the receiver |
| 2, ECDH + ML-KEM-768 | the contract's hash of the bound parameters, envelope included, equals the proof's public input; the unchanged contracts mined it; `Transact` emits the envelope verbatim; the receiver decrypts the note. Its keys in a wallet that knows only today's scheme skip it without error, and a post-quantum-aware bystander does not find it |
| 3, ECDH + FrodoKEM-640 | as scenario 2, with a 9,753-byte envelope (9,721 with the round-3 FrodoKEM) |
| 4, a relayer alters the envelope | a flipped byte of the KEM ciphertext, the suite id relabeled from `0xf1` to `0xf2`, and a stripped envelope each make `validateTransaction` return `Invalid Snark Proof`. Sent anyway, each reverted on the devnode and was refused at submission on Hardhat. The unaltered transaction then went through |
| 5, a decrypted opening, no spending key | an attacker with the receiver's decrypted note (value, random, token, note public key) and its own keys cannot make a proof: witness generation fails (`Assert Failed`). The receiver then spent the note |
| 6, shields | `ShieldCiphertext` is `(bytes32[3] encryptedBundle, bytes32 shieldKey)`, with no room for a KEM ciphertext, so a shield to another user needs a contract change to put one in the `Shield` event. Calldata appended to a shield is accepted but does not reach the event (576 bytes of event data either way). A shield to oneself needs no KEM: the shielder derives the randomness from its own viewing key and finds the note by its public key |
| 7, the receiver's address | below |

Thus a KEM break costs privacy only. A quantum attacker could also attack Groth16 on BN254 and
BabyJubJub directly, which no KEM swap addresses.

Scenario 7. Today's address is 127 characters, the engine's limit. With the post-quantum keys in
it, it is 17,420. Today's engine refuses that form and the next one rather than misreading them, so
a new version needs an engine update in any case.
- address version 2 carries today's fields and the ERC's 31-byte version 3 commitment to the suite
  list, `0x03 || SHA3-256(label || list)[0..30]` (`src/pq.js`), under the label
  `pqsap/railgun/suites/v1`. The label is Railgun's own, since the committed bytes are a Railgun
  suite list, `0x01 || n || (id || u16be(len) || pk)*`. The address is 177 characters, and the
  10,808-byte list is delivered off chain
- `openSuiteList` accepts a list only if it decodes and matches the commitment in the address the
  sender holds. It refuses a tampered list, another receiver's list, the same keys reordered, a
  list that is itself version 3, and a 30-byte commitment
- the sender pays under the first suite of the checked list, and the receiver finds the note
- after the receiver rotates its keys and gives out a new address, the old list, still held by the
  sender, is refused, and a payment from the new list is found with the new keys only
- with no registry for Railgun addresses, only a sender that holds the new address refuses a
  superseded list. The ERC's registry entry makes that refusal automatic

Nothing here re-sends a payment under another suite, since the end-to-end run's switch step and
scenarios 2 and 3 each make a new note. A wallet that re-sent a pending payment would have to carry
the original note's opening in the new envelope, for the receiver to check against the existing
commitment.

### Against what would show the claim wrong

The first three rows were fixed before the work, with the claim that closes this section.

| Would show it wrong | Result |
|---|---|
| scenario 2 or 3 needs a contract or circuit change | no: `memo` has no length limit, the wallet contract no other check, and `Transact` emits it verbatim |
| scenario 4's altered envelope verifies | no |
| scenario 5 yields a valid proof | no |
| the fallback was needed (checking only the bound parameters' hash and the shape of the proof's public inputs, if the circuit could not run) | no: every transfer was proved with the real circuit artifacts and mined |

Thus Railgun can swap its note KEM to a hybrid post-quantum suite, and swap the post-quantum
half again, with no circuit or contract change. Only shields to another user need a contract
change.
