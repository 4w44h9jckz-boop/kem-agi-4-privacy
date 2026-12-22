# Where to look first

We order the items by what a mistake would cost, i.e. a leaked viewing key or a linked payment
first and a wrong document last. Each item names the claim (`claims.md`) and the seam (`seams.md`)
it belongs to.

## 1. The code between the proofs and the bytes (C9, C10, S5, S6)

- [ ] `spec/kem/CT/EmitRust.lean`: that each statement and operation prints with the meaning
  `spec/kem/CT/Lang.lean` gives it, in particular shifts by 64 or more, division and remainder by
  zero, `mulhi`, arithmetic shift right, and loads past the end of an array (0 in Lean, a panic in
  Rust). Also where the barriers go (`strict`, `exp`, `stmt`): every operation on a value computed
  from a parameter array, and every load from such an array, must get one
- [ ] `spec/kem/rust/src/ct.rs`: the barrier on x86-64 and AArch64 (`asm!` with `inout(reg)`),
  the `black_box` fallback, and the volatile overwrites
- [ ] `spec/kem/rust/src/lib.rs`: the two calls to `ct::declassified`, both on the result of a
  key check, and that nothing else secret reaches a branch outside the generated code
- [ ] constant time in the Rust rests on the barriers. Compiled without them, it gets conditional
  jumps on the receiver's key in SampleNTT's compaction, and loads from an address that depends
  on whether decapsulation's ciphertext re-encrypts (`2026-12-22-kem-ct-rust-2.json`,
  `memcheck_without_barriers`). Memcheck ran one input per operation, on the crate's own harness,
  on x86-64 with rustc 1.97.0. The wallet's binary, AArch64 and other compilers were not checked
- [ ] the published bit: SampleNTT publishes whether an entry's five SHAKE128 blocks fell short,
  with probability 2^-261.24 per entry (`spec/kem/KemImpl/MLKEM/Sample.lean`,
  `2026-12-22-kem-loop-bounds.json`, which takes the XOF output as uniform)

## 2. The wallet code around the KEM (C10, C12, C13, S7)

- [ ] `wallet/src/suites/xwing.rs:71`: `x25519_low_order` compares with `LOW_ORDER.contains`,
  which stops at the first differing byte. A sender runs it on the receiver's key (`pk_ok`,
  `wallet/src/suites/xwing.rs:115`), so its time depends on the key, which the recipient-key
  theorems are meant to exclude. A comparison that reads all 32 bytes of all seven points, with no
  early exit, removes the dependence
- [ ] `wallet/src/suites/xwing.rs:157`: a ciphertext whose X25519 part is a low-order point
  decapsulates to 32 zero bytes, with which the scan finds nothing. Section 2 of the draft allows
  this failure (it MAY fail, as BoringSSL, noble-post-quantum and libcrux do). The zero value is
  the same under every key, so it does not tell keys apart. The Lean model of X-Wing returns the
  combiner's output instead, as draft-06's `Decapsulate` does
- [ ] secret keys are `Vec<u8>` values, cloned and dropped without being overwritten (C13)
- [ ] sender randomness is `rand::random()` (`wallet/src/wallet.rs:466`, `wallet/src/suite.rs:189`),
  i.e. `rand` 0.8's thread-local generator, seeded from the operating system. Reused randomness to
  one receiver repeats `ss` and the note key under a fixed nonce (draft, "Sender randomness")
- [ ] key generation and encapsulation randomness derived from a wallet seed with labels
  (`sub_seed`, `expand` in `wallet/src/kem.rs`): domain separation between suites and uses

## 3. The assumptions behind the privacy claims (C4 to C7, S1, S2)

- [ ] `rpAdvantage` (`spec/vcvio/Privacy/OpenAno.lean`) is assumed in the suite's route to X-Wing's
  anonymity, and Bao and Pan prove a one-stage variant on paper (C6). Its header gives the
  expected route: the second key rejects the challenge ciphertext, and implicit rejection's
  `J(z, ·)` is pseudorandom there
- [ ] the second route (`XWingPCA.lean`, `MLKEMCollision.lean`) assumes ML-KEM-768's wANO-PCA and
  the collision resistance of `keyFn` and `hk` against the named programs `redCR` and `redKey`.
  Check that `MLKEMColl.mlkem` runs VCVio's ML-KEM.KeyGen_internal, Encaps_internal and
  Decaps_internal, that `kin` and `keyFn` follow FIPS 203's Algorithm 18, and that VCVio's model
  of those algorithms matches FIPS 203
- [ ] ML-KEM's anonymity is cited for round-3 Kyber (Maram and Xagawa) and, for FIPS 203, through
  ERC-8441's report of CRYPTREC's conditions, which nothing here proves
- [ ] every random-oracle proof is in the classical model, while the cited anonymity results are
  in the quantum random oracle model
- [ ] the model leaves out the curve and its encodings, except for X25519 on byte strings in
  `SpecSuites.lean`, whose correctness is a hypothesis. ML-KEM's decryption failures are a
  correctness error with a bound that is a hypothesis in the `Err` files and `SpecSuites.lean`,
  and perfect correctness stands in for them elsewhere. X-Wing's seed is expanded by SHAKE256
  taken as a pseudorandom generator, a named term (S2)
- [ ] the link to `spec/kem` (`spec/vcvio/Privacy/Link.lean`): the statements `core`, `Lengths`,
  `Closed` and `epsDom`, and the value of `eps_dom`. FIPS 203, Appendix B bounds by `2^-261` the
  probability that one entry needs more than 5 blocks; `mlkemEpsDom` and `xwingEpsDom` are named
  terms, and the step from that value to them is not proved (S1, S2)
- [ ] the correctness bounds `delta1` and `delta` are hypotheses, with FIPS 203's `2^-164.8` and
  `2^-174.8` cited, and `xwingSpecSuite`'s correctness bound also carries SHAKE256's generator
  term (C5, `trust-base.md`)
- [ ] unlinkability is proved for `n` payments to one of two receivers at `n` times the one-payment
  bound with no scanning oracle, and for one payment with a scan oracle; scans over `n` payments
  are not done (C4)
- [ ] suite independence: the reduction is on paper (C2)

## 4. The leakage model (C9)

- [ ] division and remainder are the only variable-time operations in `LeakModel.std`. ML-KEM's and
  X-Wing's main programs do not pass under `LeakModel.mulVar`. Check the target cores' multipliers
  and shifters
- [ ] the exact index is observed, which is stricter than a cache line, and speculation and power
  are outside the model. A device that decapsulates X-Wing from the seed runs ML-KEM key
  generation, the computation Nie et al. (ePrint 2026/3166) attack, once per announcement it scans

## 5. The specifications (C11, S3, S4)

- [ ] `spec/kem/KemSpec/MLKEM.lean` and `spec/kem/KemSpec/XWing.lean` against FIPS 203 and
  draft-06, for the paths no vector reaches
- [ ] the statements of `mlkem_refines` and `xwing_refines` (`spec/kem/KemSpec/Refine.lean`,
  `spec/kem/KemImpl/Correct/Refine.lean`): the domain, and where `progInputs` and `progOutput`
  read and write. Lean checks the proofs themselves

## 6. The evidence (`evidence.md`)

- [ ] the wallet's newest records ran on kem-ct at `a2b30ea`, `96aa4ea`, `e2df343`, `2d0b411` and
  `13ffd48`, and the differential trace at `c3eeb13` (`evidence.md`). Before relying on C3 and
  C14, check with `audit/check.py` that their inputs have not changed
- [ ] the conformance vectors come from the wallet alone, so recompute some from the draft's text

## Open items

| Item | Claim | State |
|---|---|---|
| a proof that the note stays confidential | C8 | open |
| unlinkability of several payments to one receiver | C4 | proved, by a hybrid over the payments |
| unlinkability against an adversary who sees scans | C4 | proved for one payment; open for `n` payments |
| the privacy bounds on `spec/kem`'s ML-KEM and X-Wing | C5 to C7 | proved for the suites on the specifications and on ML-KEM-1024's programs, within `eps_dom` (cited); X-Wing's programs as one suite, with the seed's expansion, open |
| ML-KEM's correctness error in place of perfect correctness | C1, C5 to C7 | proved in the `Err` files and `SpecSuites.lean`, the bound a hypothesis; perfect correctness remains in `xwingSuite`, `OpenAno.lean` and the X25519 route |
| `eps_dom`, the correctness bounds and SHAKE256's generator term | C5 to C7 | cited or assumed, as named terms |
| the suite-independence reduction in Lean | C2 | on paper |
| `rpAdvantage` for ML-KEM-768 | C6 | assumed |
| ML-KEM-768's wANO-PCA; the collision resistance of `keyFn` and `hk` | C6 | assumed |
| a proof that the printer preserves the programs' meaning and trace | C9, C11 | open; tested |
| a proof that the programs compute FIPS 203 and X-Wing | C11 | proved for the Lean programs; tested for the Rust |
| a proof that the input checks compute FIPS 203's checks | C12 | proved for the Lean programs; tested for the Rust |
| the low-order comparison in the wallet in constant time | C10 | open |
| overwriting the wallet's secret keys | C13 | open |
| a review by someone outside the repository | all | not done; no real keys before it |
