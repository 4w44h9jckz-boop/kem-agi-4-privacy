<!-- Draft of the appendix to POST.md, not yet published. -->

# Appendix: A Walk Through the Companion Repository

In this appendix we walk through the companion repository, so that a reader can find, run and check what the post relies on. Every script writes a dated JSON record to `bench/results/` with its commit, command and inputs, and never overwrites one. Every number below is copied from such a record, named with its commit at first use. [`README.md`](README.md) has the status of each part and the third-party code, and each directory's README the detail.

| The post | Where |
|---|---|
| adding a suite needs only that KEM's correctness proof | `spec/lean/` |
| a suite type that carries correctness, IND-CCA and ANO-CCA | `spec/vcvio/` |
| the envelope, deny lists, canaries, the pause rule, keys off chain behind a commitment, day 0, smart-account stealth addresses, no PKE left | `wallet/` on `chain/` |
| a KEM ciphertext in Railgun's `memo` | `railgun/` |
| the benchmark tables and the stock on mainnet | `bench/` |

The wallet implements an ERC draft for agile KEM suites in stealth addresses, `erc/erc-agile-kem-suites.md` (not filed). What is still open between the two is at the end.

## The specification in Lean

`spec/lean/` models the SAP in core Lean 4, for correctness only:
- `PQSAP.lean`: a KEM with explicit coins, a spend scheme of ERC-5564 scheme 1's shape, and the SAP defined once over both. From the KEM's correctness alone, scanning finds and the one-time key spends every honest payment (`scan_correct`, `spend_correct`). A hybrid is correct when both halves are (`hybrid_correct`), and Railgun's pool shape delivers its notes given the AEAD's correctness too (`pool_receive_correct`). Its toy KEMs are insecure by design
- `Lists.lean`: the ERC's ordered lists of suites and spending schemes, the sender's choice under deny lists, the scanner and the pause rule. Every payment under any deny lists is found, and its key and note open (`pay_found`), under the spending scheme chosen when the schemes' addresses never coincide (`pay_found_under_chosen`). A denied suite is never chosen (`pay_not_denied`), and an unauthenticated change after a notice pauses payments until the trusted entry is back (`pause`, `pause_resumes`). Under a commitment the sender pays only from a delivered meta-address that matches it, `pay_found` holds as before, and the pause rule applies unchanged (`payCommitted_matches`, `pay_found_committed`, `pause_committed`). Non-interference (`pay_noninterference`, `scan_noninterference`) is the functional core of "adding a suite cannot weaken the others"
- `Swap.lean`: commit `75ec0de` adds a fourth toy suite, with 19 lines added and none deleted, all in `PQSAP.lean`, and the list theorems cover it as they stand
- `Trace.lean` prints the toy suites' outputs for the differential traces below, and `Axioms.lean` the axioms each theorem rests on

For readers new to Lean, [`spec/TUTORIAL.md`](spec/TUTORIAL.md) walks through these files, and the VCVio layer below, one proof at a time.

The model leaves out the KDF binding on bytes (one type per suite stands in for it), the meta-address encoding, canaries, the flagged-implementation rule and every probabilistic property, and its perfect correctness ignores ML-KEM's small decryption failure probability.

```bash
cd spec/lean && lake build && lake env lean Axioms.lean
python3 spec/check_spec.py <path-to-lake> --swap 75ec0de --privacy --erc-swap 346722b
```

In `2026-12-03-lean-spec-check-4.json` (commit `7ce549b`) all 16 checks pass: Lean 4.36.0 builds both Lean packages with no warnings, the 15 `#eval` lines print what they should, and the 35 names of `spec/lean/Axioms.lean` and the 139 of `spec/vcvio/Axioms.lean` rest only on Lean's standard axioms.

## The privacy layer in VCVio

`spec/vcvio/` builds on [VCVio](https://github.com/Verified-zkEVM/VCV-io) at `0ac1b41` and imports the core model. Its `ERCSuite` is the suite type the post asks for: a KEM, its correctness, and its IND-CCA and ANO-CCA (VCVio's `IND_CCA_Game` and key-revealing `ANO_CCA_Game`), each a named reduction to a stated assumption with its bound, so a suite cannot be built without naming them. The type cannot check that they hold, though: a cited property is its own assumption (`ERCSuite.ofCited`), whose advantage then appears by name in every bound on the suite. No assumption is an `axiom` or a `sorry`.

| Term | Status |
|---|---|
| a suite's correctness gives VCVio's perfect correctness of its KEM | proved |
| `Lists.lean`'s payment theorems, on lists of `ERCSuite`s | proved |
| X25519, as a Diffie-Hellman KEM over a module (curve, clamping and encodings not modelled), is correct | proved |
| X25519's ciphertext does not depend on the receiver's key, i.e. ciphertext-only anonymity | proved, no hardness assumption |
| X-Wing is correct if ML-KEM-768 is | proved |
| ML-KEM's correctness | assumed, a hypothesis |
| ML-KEM-768's and ML-KEM-1024's IND-CCA and ANO-CCA | assumed, cited: FIPS 203 and HHK17, Maram and Xagawa, the FIPS 203 conditions of CRYPTREC-EX-3502-2025 |
| X-Wing's IND-CCA, the suite record's field | proved in the random oracle model, from either half: from ML-KEM-768's IND-CCA alone, or from X25519's strong Diffie-Hellman with ML-KEM-768's C2PRI |
| X-Wing's ANO-CCA | assumed, cited: Bao and Pan |
| a hybrid in X-Wing's shape is IND-CCA if its first half is, the combiner a PRF keyed by the first half's shared secret | proved, in the standard model |
| the same hybrid is IND-CCA if its second half is and its first half is C2PRI, the combiner a PRF keyed by the second half's shared secret | proved, in the standard model |
| X-Wing's X25519 side: IND-CCA from X25519's strong Diffie-Hellman and ML-KEM-768's C2PRI, the combiner a random oracle | proved, with a guessing term proved at most $q/\|F\|$ |
| X-Wing's ML-KEM side: IND-CCA from ML-KEM-768's IND-CCA alone, the combiner a classical random oracle | proved, with a guessing term proved at most $q/\|SS\|$ |
| for any KEM, key-revealing ANO-CCA is at most twice IND-CCA plus ciphertext-only anonymity; for the hybrid, with its first half's IND-CCA | proved, in the standard model |
| the hybrid's ciphertext-only anonymity from its halves' | stated, not proved |
| SAP receiver unlinkability from the chosen suite's IND-CCA and ANO-CCA, the derivations a random oracle | stated, not proved; the game and the bound are defined |

IMPORTANT: five privacy theorems are proved, and two of them, X-Wing's X25519 side and its ML-KEM side, together fill X-Wing's suite record's IND-CCA field. `Privacy/HybridINDCCA.lean` proves, in the standard model, that a hybrid whose key is $F_{ss_1}(ss_2, c_2, pk_2)$, X-Wing's shape, is IND-CCA if its first half is correct and IND-CCA and $F$ is a PRF keyed by the first half's shared secret. For an adversary $A$ against the hybrid, with $B$, $B'$ and $D$ the three reductions written in the file as VCVio programs,

$$\mathrm{Adv}^{ind\text{-}cca}(A) \le \mathrm{Adv}^{ind\text{-}cca}_1(B) + \mathrm{Adv}^{prf}_F(D) + \mathrm{Adv}^{ind\text{-}cca}_1(B')$$

The proof is four game hops, each an equality of output distributions, and it assumes nothing of the second half. The other direction is false in this shape as "IND-CCA if either half is": the combiner does not read the first half's ciphertext, so the second half also needs the first half's ciphertext second-preimage resistance (C2PRI), as X-Wing's own proof does. With it, `Privacy/HybridINDCCASecond.lean` proves the other direction, with $F'$, the combiner keyed by the second half's shared secret, a PRF, and $C$ a fourth reduction:

$$\mathrm{Adv}^{ind\text{-}cca}(A) \le \mathrm{Adv}^{ind\text{-}cca}_2(B) + \mathrm{Adv}^{prf}_{F'}(D) + \mathrm{Adv}^{c2pri}_1(C) + \mathrm{Adv}^{ind\text{-}cca}_2(B')$$

One of its steps is identical until a bad query, the second preimage, which the C2PRI reduction outputs. The third, `Privacy/HybridANOCCA.lean`, splits key-revealing ANO-CCA for any KEM into IND-CCA, twice, and ciphertext-only anonymity, $\mathrm{Adv}^{ano\text{-}cca}(A) \le \mathrm{Adv}^{ind\text{-}cca}(R_1) + \mathrm{Adv}^{wano\text{-}cca}(A) + \mathrm{Adv}^{ind\text{-}cca}(R_0)$. For the hybrid, the IND-CCA terms come from the first-half theorem, so its ANO-CCA rests on its ciphertext-only anonymity. Deriving that from the halves', as Bao and Pan do with a random oracle, is still open. X25519 alone, a raw Diffie-Hellman KEM, is NOT IND-CCA: decapsulating $2 \cdot c^*$ returns $2 \cdot ss^*$. So X-Wing's X25519 side needs its own proof, with a random oracle, and the fourth, `Privacy/XWingROM.lean`, gives it. With the combiner a random oracle and $B$ and $C$ two reductions written as VCVio programs,

$$\mathrm{Adv}^{ind\text{-}cca}(A) \le \Pr[\mathrm{preHit}] + \mathrm{Adv}^{sdh}(B) + \mathrm{Adv}^{c2pri}_1(C)$$

$\Pr[\mathrm{preHit}]$ is the probability that the adversary asks for the challenge's combiner input before the challenge exists. If the adversary makes $q$ oracle and decapsulation queries before the challenge and the generator has order $|F|$, it is at most $q/|F|$ (`preHit_le`): the first phase leaves at most $q$ entries in the table, and the challenge's X25519 ciphertext $r \cdot g$ is drawn afterwards. The strong Diffie-Hellman reduction never learns the receiver's X25519 secret: it answers decapsulation queries from a table that the decision oracle keeps consistent with the random oracle. X-Wing's suite record is built on this theorem (`Privacy/XWingSuite.lean`). Its KEM is the hybrid with the key $H(ss_1, ss_2, c_2, pk_2)$ for a function $H$, and its IND-CCA is stated in the random oracle model: the game runs the same hybrid with $H$ a random oracle, and three proved equations say the two agree when the oracle answers with $H$. The bound above rests on X25519, which a quantum adversary breaks. The first theorem, from ML-KEM-768 alone, is about a combiner keyed by ML-KEM-768's secret, so it does not reach the record. The fifth, `Privacy/XWingMLKEM.lean`, proves that direction for the record's combiner, a random oracle on $(ss_1, ss_2, c_2, pk_2)$, and assumes nothing of X25519. With $B$ one reduction, a VCVio program that runs $A$ with a lazily sampled oracle of its own and answers $A$'s decapsulation queries with ML-KEM-768's,

$$\mathrm{Adv}^{ind\text{-}cca}(A) \le \mathrm{Adv}^{ind\text{-}cca}_1(B) + \Pr[\mathrm{mlHit}]$$

Programming the oracle, as for the X25519 side, bounds $A$'s advantage by the probability that its run asks for the challenge's combiner input. $B$ gets the challenge's ML-KEM-768 ciphertext with either its secret or an independent uniform one, builds the combiner input from it, and outputs whether $A$'s run asked for that input. With the real secret this is the probability above. With the uniform one it is $\Pr[\mathrm{mlHit}]$, and the input then holds a uniform secret $A$ never sees, so with $q$ oracle and decapsulation queries in all it is at most $q/|SS|$ (`mlHit_le`), by VCVio's lemma on oracles keyed by a hidden seed. The record's IND-CCA field takes the smaller of the two routes' advantages plus the larger of the two guessing terms, so it is small if either half holds. The oracle is classical: a quantum adversary may query SHA3-256 in superposition, and that, the quantum random oracle model, is not modelled here.

The rows marked stated are NOT proved, and the step from a list of suites to the chosen one rests on the non-interference of `Lists.lean` plus a reduction still on paper. For one payment and an adversary $A$ making $q$ derivation queries, with $B_{ind}$ and $B_{ano}$ its reductions against the chosen suite and $SS$ the suite's shared secrets, the unlinkability statement reads

$$\mathrm{Adv}^{unlink}(A) \le 2\left(\mathrm{Adv}^{ind\text{-}cca}(B_{ind}) + q/|SS|\right) + \mathrm{Adv}^{ano\text{-}cca}(B_{ano})$$

What remains is written at the top of `XWing.lean` and `Unlinkability.lean`: the reductions as VCVio programs, the decapsulation oracle on queries that reuse half of the challenge, the game hops with the random oracle's bad event, and, for unlinkability, a hypothesis that the tweak acts transitively on the spending key. The two hybrid files show the first two, and an identical-until-bad step, for the standard-model case, and `XWingROM.lean` shows all three with a random oracle. Once the hybrid's anonymity from its halves is proved, X-Wing's ANO-CCA follows from its halves' instead of being cited, and the unlinkability game has to run in the random oracle model for X-Wing, as its IND-CCA does. Note that X25519's proved anonymity is the ciphertext-only one, Bao and Pan's weak anonymity, while `ERCSuite`'s key-revealing game also hands the adversary the shared secret, which for X25519 needs decisional Diffie-Hellman.

The swap is measured at this level too: commit `346722b` adds a third toy suite with 3 lines, all in `Privacy/Toy.lean`, and `SwapERC.lean` checks that the list theorems cover it. The record above lists the table under `privacy.terms`, and [`spec/vcvio/README.md`](spec/vcvio/README.md) has the detail.

```bash
cd spec/vcvio && lake update && lake build && lake env lean Axioms.lean
```

## A local chain with frame transactions

No client accepts EIP-8141 frame transactions over RPC today, so `chain/devnode.py` runs the execution specification (EELS) at commit `21f50fe`, fork bogota, behind JSON-RPC. Its gas includes EIP-8037's state gas, so it is not mainnet's, and it has no mempool, so mempool rules are checked against the EIP's text. `chain/setup.sh` installs EELS by commit outside the repository, and `chain/test_devnode.py` checks the node without writing a record. See [`chain/README.md`](chain/README.md).

## The wallet

`wallet/` is a Rust crate that mirrors `PQSAP.lean`: the SAP written once over a `Kem` trait, a suite registry and the post's envelope. On bytes, the KDF binding (`kem::Bound`) replaces the model's per-suite types, and is itself a `Kem`, correct whenever the inner one is. It is the reference implementation of the ERC draft at `1fd883a` ([`wallet/README.md`](wallet/README.md) goes section by section), and differs from that draft only in X-Wing's version, draft-06, whose test vectors equal draft-11's. From `2026-11-30-wallet-suites-6.json` (commit `ced7eea`, as for the next three records):

| Id | Suite | Implementation | Envelope, 52-byte note, bytes | Scan, not the receiver's / the receiver's, median $\mu$s |
|---|---|---|---:|---:|
| `0x01` | X-Wing | libcrux-kem 0.0.11 | 1,190 | 98.553 / 201.814 |
| `0x03` | ML-KEM-1024 | libcrux-ml-kem 0.0.12 | 1,638 | 37.64 / 138.229 |

Each KEM returned the encapsulated secret on all 10,000 random cases, which is evidence for the model's one hypothesis, not a proof. Scenarios 1 to 8 run on a fresh chain each, with X-Wing then ML-KEM-1024 as the receiver's suites, and all 49 checks pass in `2026-11-30-wallet-scenarios-5.json`:

| Scenario | Result |
|---|---|
| 1. pay under X-Wing | a 2,825-byte entry for 9,996,696 gas, almost all state gas, and a payment for 255,862 |
| 2. deny X-Wing | the sender falls back to ML-KEM-1024 (266,855 gas) with no receiver transaction, and with both denied does not pay |
| 3. add a suite | commit `ce9b5f1` adds ML-KEM-1024: 74 lines in its own file, 1 in the suite list, none deleted |
| 4. relabel an envelope | not found, since it fails at parsing; `wallet/tests/relabel.rs` isolates the KDF binding, which refuses it too |
| 5. claim a canary | every watching wallet denies X-Wing from the chain alone |
| 6. a stealth frame account | one frame transaction deploys it, verifies and rotates its key and writes its entry: 10,181,656 gas, 58,552 less than three transactions; forged registry writes refused |
| 7. a canary in validation | the chain rejects the account's ECDSA-signed transaction, and by the EIP's text the public mempool must too |
| 8. no PKE | a seed shared once, the spending key tweaked by $\mathrm{PRF}(k_{AB}, \mathtt{tweak}, i)$: 204,600 gas a payment, 205,016 and 205,032 with memos of 26 and 27 bytes, nothing announced |

Scenario 8 tweaks a secp256k1 key, so it shows the construction, not a spending scheme that survives a CRQC. Scenarios 2, 3 and 4 are the first of the ERC's behaviour tests, and `erc_behaviours` runs the other five and a sixth for keys off chain, with all 27 checks passing in `2026-11-30-erc-behaviour-tests-5.json` (commit `1f12ffc`):
- A: after an ECDSA-break notice, a forged new key or removal pauses payments until the registry shows the trusted entry again
- B and C: one of $N$ = 3 canaries claimed by its poster denies nothing, all three deny the suite and change nothing else
- D: crafted ciphertexts under a flagged implementation are kept, not decapsulated, until a fixed one ships
- E: a 2,865-byte entry listing `0x02` (10,107,659 gas) is paid at the account address, and one frame transaction of 196,509 gas deploys the account and rotates its validator
- F: a receiver registers the 31-byte commitment to its meta-address for 129,605 gas, against 9,996,732 for the same entry in full on the same chain, and it takes one storage slot. The sender refuses a meta-address that does not match, pays from the one delivered as `st:eth:0x...`, and the receiver finds it. After a new commitment (31,685 gas) the old meta-address is refused and the new one pays

The end-to-end run takes one receiver from prepare to retire, with Railgun's legs on the same chain, and `2026-12-01-e2e.json` (commit `4decb07`) records all 19 checks passing in 52 seconds, Railgun's payments taken from the receiver's delivered suite list after checking it against its commitment. Registering both suites takes one frame transaction (10,178,678 gas), a claimed canary makes three wallets deny X-Wing with no transaction or admin key, the next payments use ML-KEM-1024 and, in Railgun, `0xf2`, and one frame transaction (935,239 gas) rotates the key and replaces the entry. The old X-Wing payment is still found, marked public.

The conformance vectors in `erc/assets/vectors/` were written by the crate at `1f12ffc`, from public labels, version 3 commitments included. A rerun reproduces them byte for byte, and `wallet/tests/vectors.rs` recomputes them ([their README](erc/assets/vectors/README.md)). The ERC's candidate, ML-KEM-768 with the salted FrodoKEM-640-AES, is outside its suites, since the salted FrodoKEM has no anonymity proof. `0x02` is held for it, not assigned, so a default build skips an entry listing `0x02` as an unknown suite and pays under the next one, and only `--features candidate` adds it, for local experiments. Its last records are at `074fdbb`: a 10,910-byte envelope (`2026-11-30-wallet-suites-5.json`), and 41,929,926 gas to register its 12,061-byte entry and 731,912 to pay under it (`2026-11-30-wallet-scenarios-4.json`).

```bash
cd wallet && cargo test --release
cd wallet && cargo run --release --bin scenarios     # or measure, erc_behaviours, e2e, vectors
python3 wallet/scripts/differential.py <path-to-lake>
```

The last command runs the toy suites through the crate's generic SAP and pool code, which print the same 364 lines as `Trace.lean` (`2026-11-30-differential-trace.json`, commit `ddee102`).

## Railgun

`railgun/` swaps Railgun's note KEM to a hybrid PQ suite, then swaps the PQ half again, on Railgun's own contracts and circuit artifacts, changing neither. The contracts carry `UNLICENSED`, so `railgun/fetch.sh` clones them at commit `36bcf5e` outside the repository, and nothing of theirs is copied in (`railgun/NOTES.md` cites them by `file:line`). A suite is the model's `hybrid` of Railgun's Ed25519 ECDH and a PQ KEM, ML-KEM-768 for `0xf1` and the salted FrodoKEM-640-AES for `0xf2`. Their ids are experimental, since they keep Railgun's own key agreement and are not the ERC's suites. The KEM ciphertext travels in `memo`, which the proof binds through the hash of its bound parameters and the `Transact` event emits verbatim.

All 30 checks pass on both chains, in `2026-12-01-railgun-scenarios-devnode-2.json` and `2026-12-01-railgun-scenarios-hardhat-2.json` (commit `9a8836a`). Per transfer with 1 input and 2 outputs, the added gas measured from the same spend at the same state:

| | Hardhat (Osaka) | devnode (bogota) |
|---|---:|---:|
| today's transfer, gas / calldata bytes | 1,069,469 / 1,892 | 1,368,409 / 1,892 |
| `0xf1`, added per output, gas / calldata bytes | 30,252 / 1,120 | 30,271 / 1,120 |
| `0xf2`, added per output, gas / calldata bytes | 269,440 / 9,760 | 269,482 / 9,760 |

Earlier records gave `0xf1` as +95,320 and +102,668. That was the difference from another mined transfer whose outputs sat elsewhere in the commitment tree, and position alone moves a transfer's gas by tens of thousands. The circuit does not see the envelope, so proving takes the same time with or without it, within noise. The scenarios also show that:
- altering, relabelling or stripping the envelope makes the proof fail
- the receiver's decrypted note without its spending key gives no proof, so a KEM break costs privacy only
- a shield to another user has no room for a PQ ciphertext, and needs a contract change
- the receiver's address is 127 characters today, the engine's limit, and 17,420 with its PQ keys. With the ERC's 31-byte version 3 commitment to its suite list it is 177 characters, and the sender pays only from a delivered list that matches the commitment, so a tampered, foreign or superseded list is refused

The JavaScript port of the model's pool prints the same 124 pool lines as Lean (`2026-11-30-railgun-differential-trace.json`, commit `260ea8e`). `railgun/baseline.js` runs today's transfer alone with its probes, including gas estimates with a memo of each envelope size (`2026-11-30-railgun-baseline-devnode-2.json`, commit `72e2aec`, and `2026-11-30-railgun-baseline-hardhat-2.json`, commit `9c5d15c`). See [`railgun/README.md`](railgun/README.md).

```bash
railgun/fetch.sh && npm ci --prefix railgun && (cd wallet && cargo build --release)
node railgun/scenarios.js --network devnode      # or --network hardhat
python3 railgun/spec/differential.py <path-to-lake>
```

## Benchmarks and the census

`bench/data/` measures and collects, and `bench/analysis/` derives:
- `bench_kems.py` runs liboqs 0.16.0's `speed_kem`, X25519 and secp256k1 ECDH: `2026-11-26-bench-kems.json`
- the two census scripts count ciphertexts on mainnet through Blockscout, and Railgun's tree size by `eth_call`: `2026-11-26-erc5564-announcements.json` (296 announcements), `2026-11-26-privacy-ciphertext-census-umbra.json` (25,556) and `2026-11-26-railgun-commitment-tree-size.json` (at most 316,091 Railgun leaves)
- `kem_privacy_costs.py` derives each KEM's download, scan time, calldata, blob share and registry gas into `2026-11-30-kem-privacy-costs.json` (commit `40a0570`), and `kem_best_worst_excluding.py` the best and worst cases without Classic McEliece, which has no unconditional anonymity proof, into `2026-11-30-kem-best-worst-without-classic-mceliece.json` (same commit)

The four records of 2026-11-26 were collected by the same scripts before this repository existed, so their `commit` names that workspace (`8ae98b7`, and `abc5932` for Umbra). The post's tables round the derived records, e.g. ML-KEM-768's scan is 12.568 $\mu$s, and its download at a million entries a day 1,114.85 MiB. The timings come from one shared cloud machine, so they are a scale, not a benchmark of record.

```bash
python3 bench/data/bench_kems.py <liboqs-build-dir> 5a1a854
python3 bench/data/fetch_privacy_ciphertext_census.py umbra     # or railgun-state; and fetch_erc5564_announcements.py
python3 bench/analysis/kem_privacy_costs.py
```

## What is still open with the ERC draft

`notes/erc-and-post.md` keeps the points between this repository and the ERC draft. Still open:
- the X-Wing version, pinned at filing
- "IND-CCA if either half is": for X-Wing's combiner, which leaves ML-KEM's ciphertext out, the X25519 side also needs ML-KEM-768's ciphertext second-preimage resistance, and X25519 alone is not IND-CCA, as the privacy layer above shows. Both sides are now proved for the suite record in the classical random oracle model, not the quantum one
- the draft's Reference Implementation section lists the version 3 commitment as not yet implemented, which the crate does since `1f12ffc`, and its VCVio paragraph lists the hybrid's second-half direction as stated, which is proved since `2b02403` for a second half that is IND-CCA on its own
- which anonymity: the draft, like the post, defines ANO-CCA as "a ciphertext does not reveal which public key it was made for", while VCVio's game is key-revealing. The two differ for X-Wing's X25519 half, and the key-revealing one is what composes in a hybrid
