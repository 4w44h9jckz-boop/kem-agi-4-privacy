# railgun: swapping Railgun's note KEM

This directory covers PLAN.md section 6. It swaps Railgun's note encryption to a hybrid
post-quantum suite, then swaps the post-quantum half again, on Railgun's own contracts and
circuits with neither changed.

Railgun's contracts carry `UNLICENSED`. `fetch.sh` clones them at commit `36bcf5e` outside the
repository (into `/root/deps/railgun-contract`) and builds them there. Nothing of theirs is
copied here. The scripts load the checkout's compiled contracts, snarkjs and circuit test
artifacts at runtime. Railgun's MIT engine (`@railgun-community/engine` 9.9.1) is an npm
dependency. `NOTES.md` has the findings about the contracts, with `file:line` references into
the checkout.

## How the swap works

**Suites.** A suite is the specification's `hybrid` (`spec/pool.mjs`, the JavaScript port of
`spec/lean/PQSAP.lean`'s pool shape) of two parts:
- Railgun's key agreement as today: Ed25519 ECDH between the blinded viewing keys that every
  `CommitmentCiphertext` already carries.
- A post-quantum KEM: `0xf1` uses ML-KEM-768 and `0xf2` uses FrodoKEM-640-AES, the salted
  standard variant from liboqs 0.16.0 (9,752-byte ciphertext). Both come from the
  wallet crate (libcrux and liboqs), through `wallet/target/release/kemtool --serve`.

**Suite ids.** They come from the experimental range (`0xf0` to `0xfe`) of
`erc/erc-agile-kem-suites.md`. These suites use Railgun's own key agreement and a different
combiner, so they are not the ERC's suites, and they never appear in an ERC-6538 meta-address.
They were `0x11` and `0x12` until `6db4049`, ids a later ERC could assign.

**Key.** The note's AES-256-GCM key is SHA3-256 over the suite id, both shared secrets and both
ciphertexts.

**Envelope.** The KEM ciphertext travels in `memo` as
`suite_id || kem_ciphertext || the engine's memo bytes`. `memo` is inside the bound parameters,
whose hash is a public input of the proof, and the `Transact` event emits it verbatim. No contract
checks its length.

**Sender.** The engine builds the unsigned transaction. `src/pq.js` then replaces the receiver's
output ciphertext, through a hook in `buildTransfer`, and recomputes the bound parameters' hash
before the request is signed and proved. The note commitment does not depend on the ciphertext,
so the proof's other public inputs are unchanged.

**Receiver.** It runs `poolReceive` of that hybrid with Railgun's note AEAD (`src/pq.js`,
`tryDecryptPq`). A note without an envelope it knows goes through today's decryption.

**Differential trace.** `spec/differential.py` checks that `spec/pool.mjs`, run on the
specification's toy suites, prints Lean's 124 pool lines. It does.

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

`fetch.sh` clones and builds the contracts at `36bcf5e`. The `cargo build` produces `kemtool`.
`--network devnode` runs on `chain/devnode.py` (the execution specs, fork bogota), and
`--network hardhat` on the checkout's Hardhat node (Osaka, today's mainnet rules). The baseline
transfer also runs alone, with its probes, through `baseline.js`.

`e2e-leg.mjs` is the Railgun part of the end-to-end run (`wallet/src/bin/e2e.rs`). Keys are
generated in memory or derived from a seed in the environment, and are never printed.

## Results

From these files in `bench/results/`, each recorded with a clean worktree:
- `2026-12-01-railgun-scenarios-devnode-2.json` and `-hardhat-2.json` (commit `9a8836a`): the
  version 3 commitment in scenario 7, and added gas measured at matched state;
- `2026-11-30-railgun-baseline-{devnode,hardhat}-2.json`;
- `2026-11-30-railgun-differential-trace.json`.

All 30 checks pass on both chains. The earlier scenario records are kept. They include
`2026-11-30-railgun-scenarios-{devnode,hardhat}-3.json`, with the salted FrodoKEM, and the
earlier ones with the round-3 FrodoKEM (9,720-byte ciphertext).

**A correction to the added gas.** Until `9a8836a`, the added gas per output was the hybrid
transfer's mined gas minus scenario 1's. Their outputs land at different positions in the
commitment tree, and position alone changes a transfer's gas by tens of thousands: 65,522 on
Hardhat between outputs at positions 5-6 and at 7-8. So the earlier `0xf1` figures, +95,320 and
+102,668, were mostly position cost, and the earlier `0xf2` figures were off by about 4,000.
Scenarios 2 and 3 now build the same spend twice from the same state, with the envelope and with
today's encryption, and take the difference of the two gas estimates. The old difference is kept
as `mined_gas_minus_scenario_1`. `baseline.js`'s estimates with memos of each size agree, at
+30,325 and +269,501 on Hardhat. The first records of 2026-12-01, without `-2`, ran with seven
shielded notes and mix in position cost differently; do not read them for this figure.

| Per transfer (1 input, 2 outputs, one output to the receiver) | Hardhat (Osaka) | devnode (bogota) |
|---|---|---|
| Today's transfer: gas | 1,069,469 | 1,368,409 |
| Today's transfer: calldata | 1,892 B | 1,892 B |
| `0xf1` (+ ML-KEM-768): added gas per output | +30,252 | +30,271 |
| `0xf1`: added calldata per output | +1,120 B | +1,120 B |
| `0xf2` (+ salted FrodoKEM-640): added gas per output | +269,440 | +269,482 |
| `0xf2`: added calldata per output | +9,760 B | +9,760 B |
| Proving, without the envelope / with it (median of 3, ms) | 1,068 / 1,024 (`0xf1`), 1,156 / 1,130 (`0xf2`) | 995 / 1,146 (`0xf1`), 939 / 926 (`0xf2`) |
| Receiver, own note, median: today | 0.54 ms | 0.53 ms |
| Receiver, own note, median: `0xf1` | 1.08 ms | 0.92 ms |
| Receiver, own note, median: `0xf2` | 1.96 ms | 2.02 ms |
| KEM decapsulation alone: `0xf1` / `0xf2` | 0.034 / 0.39 ms | 0.033 / 0.39 ms |

`baseline.js` also estimates, through the contract's own gas-estimation path, today's transfer
with a memo of each envelope size. These are estimates, not mined gas:

| memo | Hardhat | devnode |
|---|---|---|
| none | 1,091,625 | 1,405,101 |
| 1 + 1,088 B | 1,121,950 | 1,435,446 |
| 1 + 9,720 B (round-3) | 1,360,320 | 1,673,837 |
| 1 + 9,752 B (salted) | 1,361,126 | 1,674,656 |

The envelope does not enter the circuit; it changes only the bound-parameters hash, so proving
time is the same within noise. The receiver times include a round trip to `kemtool` per note
(about 0.5 ms), beyond the KEM's own decapsulation shown in the last row.

### Scenarios

1. **A transfer as today.** It was proved with a real Groth16 proof (Railgun's 1x2 circuit
   artifacts), mined, and found by the receiver.
2. **ECDH + ML-KEM-768.** The contract's hash of the bound parameters, envelope included, equals
   the proof's public input, and the transfer was mined by the unchanged contracts. `Transact`
   emits the envelope verbatim. The receiver found and decrypted the note. The receiver's own
   keys, in a wallet that knows only today's scheme, skip it without error, and a
   post-quantum-aware bystander does not find it.
3. **ECDH + FrodoKEM-640.** Everything from scenario 2 holds for the 9,753-byte envelope (9,721 bytes with the round-3 FrodoKEM).
4. **A relayer altering the envelope.** Three changes were tried: flipping one byte of the KEM
   ciphertext, relabelling the suite id from `0xf1` to `0xf2`, and stripping the envelope. Each
   makes `validateTransaction` return `Invalid Snark Proof`. Sent anyway, each altered transaction
   reverted on the devnode, and Hardhat's node refused it at submission. The unaltered
   transaction was then accepted.
5. **A decrypted opening without the spending key.** An attacker holding the receiver's
   decrypted note (value, random, token, note public key) and its own keys cannot make a proof:
   witness generation fails (`Assert Failed`). The receiver then spent the same note, so a KEM
   break costs privacy only. A quantum attacker could also attack Groth16 on BN254 and
   BabyJubJub directly, which no KEM swap addresses.
6. **Shields.** `ShieldCiphertext` is `(bytes32[3] encryptedBundle, bytes32 shieldKey)`, which
   leaves no room for a KEM ciphertext. A shield to another user therefore needs a contract
   change for a post-quantum ciphertext to travel in the `Shield` event, bound to the shield.
   Appending one to the calldata is accepted but does not reach the event (576 bytes of event
   data either way). A shield to oneself needs no KEM: the shielder derives the note's
   randomness from its own viewing key and finds the note by its public key.
7. **The receiver's address.** Today's address is 127 characters, which is the engine's limit.
   Carrying the suite list with its post-quantum keys makes it 17,420 characters. Today's engine
   refuses that form and the next one rather than misreading them, so a new version needs an
   engine update in any case.
   - **The commitment.** Address version 2 carries today's fields and the ERC's 31-byte version 3
     commitment to the suite list (`src/pq.js`): `0x03 || SHA3-256(label || list)[0..30]`, under
     the label `pqsap/railgun/suites/v1`. The label is not the ERC's, because the committed
     bytes are a Railgun suite list, `0x01 || n || (id || u16be(len) || pk)*`, not an ERC
     meta-address. The address is 177 characters, and the 10,808-byte list is delivered off
     chain.
   - **The sender's check.** `openSuiteList` refuses a list unless it matches the commitment in
     the address the sender holds and it decodes. Scenario 7 refuses a tampered list, another
     receiver's list, the same keys reordered, a list that is itself version 3, and a 30-byte
     commitment.
   - **Paying.** The sender pays under the first suite of the checked list, and the receiver
     finds the note.
   - **Rotation.** The receiver rotates its post-quantum keys and gives out a new address. The
     old list, which the sender still holds, is refused. A payment from the new list is found
     with the new keys and not the old ones.
   - **No registry.** No registry holds a Railgun address, so only a sender that holds the new
     address refuses a superseded list. The ERC's registry entry makes that refusal
     automatic.

### Re-sent payments

Nothing in `railgun/` re-sends a payment under another suite. The end-to-end run's switch step,
and scenarios 2 and 3, each make a new payment with a new note. A wallet that re-sent a pending
payment under another suite would have to carry the original note's opening (its secrets) in the
new envelope, for the receiver to check against the existing commitment, rather than make a new
note.

### Against the plan's falsifiers

- **Scenario 2 or 3 needs a contract or circuit change:** no. There is no length limit on
  `memo`, no other check in the wallet contract, and `Transact` emits it verbatim.
- **Scenario 4's altered envelope verifies:** no.
- **Scenario 5 yields a valid proof:** no.
- **The fallback was needed:** no. Every transfer was proved with the real circuit artifacts and
  mined.

The claim holds as stated. Railgun can swap its note KEM to a hybrid post-quantum suite, and
swap the post-quantum half again, with no circuit and no contract change; only shields to
another user need a contract change.
