# Where to look first

Ordered by what a mistake would cost: a leaked viewing key or a linked payment first, a wrong
document last. Each item names the claim (`claims.md`) and the seam (`seams.md`) it belongs to.

## 1. The code between the proofs and the bytes (C9, C10, S5, S6)

- [ ] `spec/kem/CT/EmitRust.lean`: that each statement and operation prints with the meaning
  `spec/kem/CT/Lang.lean` gives it. Shifts by 64 or more, division and remainder by zero, `mulhi`,
  arithmetic shift right, and loads past the end of an array (0 in Lean, a panic in Rust).
- [ ] `spec/kem/rust/src/ct.rs`: the barrier on x86-64 and AArch64 (`asm!` with `inout(reg)`),
  the `black_box` fallback, and the volatile overwrites.
- [ ] `spec/kem/rust/src/lib.rs`: the two calls to `ct::declassified`, both on the result of a
  key check, and that nothing else secret reaches a branch outside the generated code.
- [ ] The barriers carry the result. Compiled without them, the Rust gets conditional jumps on the
  receiver's key in SampleNTT's compaction (`2026-12-11-kem-ct-rust-5.json`,
  `memcheck_without_barriers`). Memcheck ran one input per operation, on the crate's own harness,
  on x86-64 with rustc 1.97.0. The wallet's binary, AArch64 and other compilers were not checked.
- [ ] The published bit: SampleNTT publishes whether an entry's five SHAKE128 blocks fell short,
  with probability 2^-261.24 per entry (`spec/kem/KemImpl/MLKEM/Sample.lean`,
  `2026-12-11-kem-loop-bounds-2.json`, which takes the XOF output as uniform).

## 2. The wallet code around the KEM (C10, C12, C13, S7)

- [ ] `wallet/src/suites/xwing.rs:71`: `x25519_low_order` compares with `LOW_ORDER.contains`,
  which stops at the first differing byte. A sender runs it on the receiver's key (`pk_ok`,
  `wallet/src/suites/xwing.rs:115`), so its time depends on the key, which the recipient-key
  theorems are meant to exclude. A comparison that reads all 32 bytes of all seven points, with no
  early exit, removes the dependence.
- [ ] `wallet/src/suites/xwing.rs:157`: a ciphertext whose X25519 part is a low-order point
  decapsulates to 32 zero bytes. Section 2 of the draft says a well-formed ciphertext not made for
  the key gives a pseudorandom value. The zero value is the same under every key, so it does not
  tell keys apart, and the scan finds nothing with it; but it is a second difference between the
  wallet and the draft, besides the X-Wing version, and the Lean model of X-Wing does not have it.
- [ ] Secret keys are `Vec<u8>` values, cloned and dropped without being overwritten (C13).
- [ ] Sender randomness is `rand::random()` (`wallet/src/wallet.rs:466`, `wallet/src/suite.rs:189`):
  `rand` 0.8's thread-local generator, seeded from the operating system. Reused randomness to one
  receiver repeats `ss` and the note key under a fixed nonce (draft, "Sender randomness").
- [ ] Key generation and encapsulation randomness derived from a wallet seed with labels
  (`sub_seed`, `expand` in `wallet/src/kem.rs`): domain separation between suites and uses.

## 3. The assumptions behind the privacy claims (C4 to C7, S1, S2)

- [ ] `rpAdvantage` (`spec/vcvio/Privacy/OpenAno.lean`) is assumed in the suite's route to X-Wing's
  anonymity; Bao and Pan prove a one-stage variant on paper (C6). Its header gives the expected
  route: the second key rejects the challenge ciphertext, and implicit rejection's `J(z, ·)` is
  pseudorandom there.
- [ ] The second route (`XWingPCA.lean`, `MLKEMCollision.lean`) assumes ML-KEM-768's wANO-PCA and
  the collision resistance of `keyFn` and `hk` against the named programs `redCR` and `redKey`.
  Check that `MLKEMColl.mlkem` runs VCVio's ML-KEM.KeyGen_internal, Encaps_internal and
  Decaps_internal, that `kin` and `keyFn` follow FIPS 203's Algorithm 18, and that VCVio's model
  of those algorithms matches FIPS 203.
- [ ] ML-KEM's anonymity is cited for round-3 Kyber (Maram and Xagawa) and, for FIPS 203, through
  ERC-8441's report of CRYPTREC's conditions, which nothing here proves.
- [ ] Every random-oracle proof is in the classical model; the cited anonymity results are in the
  quantum random oracle model.
- [ ] The model leaves out the curve, encodings, decryption failures and X-Wing's key generation
  from one seed (S2).
- [ ] Unlinkability is proved for one payment, with no scanning oracle.
- [ ] Suite independence: the reduction is on paper (C2).

## 4. The leakage model (C9)

- [ ] Division and remainder are the only variable-time operations in `LeakModel.std`. ML-KEM's and
  X-Wing's main programs do not pass under `LeakModel.mulVar`. Check the target cores' multipliers
  and shifters.
- [ ] The exact index is observed, which is stricter than a cache line; speculation and power are
  outside the model. A device that decapsulates X-Wing from the seed runs ML-KEM key generation,
  the computation Nie et al. (ePrint 2026/3166) attack, once per announcement it scans.

## 5. The specifications (C11, S3, S4)

- [ ] `spec/kem/KemSpec/MLKEM.lean` and `spec/kem/KemSpec/XWing.lean` against FIPS 203 and
  draft-06, for the paths no vector reaches.
- [ ] The programs against the specifications in the same places: SampleNTT's compaction, the
  conditional subtractions, decapsulation's comparison and selection.

## 6. The evidence (`evidence.md`)

- [ ] The wallet's protocol records predate suites `0x01` and `0x03` on kem-ct. Re-run them, and
  `cargo test` in `wallet/`, before relying on C3 and C14.
- [ ] The conformance vectors come from the wallet alone; recompute some from the draft's text.

## Open items

| Item | Claim | State |
|---|---|---|
| a proof that the note stays confidential | C8 | open |
| unlinkability of several payments to one receiver | C4 | open |
| the suite-independence reduction in Lean | C2 | on paper |
| `rpAdvantage` for ML-KEM-768 | C6 | assumed |
| ML-KEM-768's wANO-PCA; the collision resistance of `keyFn` and `hk` | C6 | assumed |
| a proof that the printer preserves the programs' meaning and trace | C9 | open; tested |
| a proof that the programs compute FIPS 203 and X-Wing | C11 | open; tested |
| the low-order comparison in the wallet in constant time | C10 | open |
| overwriting the wallet's secret keys | C13 | open |
| a review by someone outside the repository | all | not done; no real keys before it |

## For the owner, not the auditor

These are decisions or texts that belong to the draft's author:
- the X-Wing version to pin at filing; the code follows draft-06
- whether the draft allows suite `0x01`'s zero secret for low-order X25519 ciphertexts, or the
  wallet should change (item 2)
- lines of the draft that no longer match the repository: Security Considerations, "Anonymity of
  each suite", on what the machine-checked version needs of ML-KEM-768 (now bounded by
  `OpenAno.openAno_le` with `rpAdvantage` assumed, or, by the second route, ML-KEM-768's wANO-PCA
  and the collision resistance of its key derivation); and the obligations table under "Adding a
  suite": its unlinkability row says "open for X-Wing's suite", now proved in the random oracle
  model, and its implementation row names SymCrypt for `0x03` and Jazzline for `0x01`, while the
  reference implementation now runs kem-ct for both
