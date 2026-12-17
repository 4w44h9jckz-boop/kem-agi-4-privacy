# Trust base

In this file we list what every result in `claims.md` rests on.

IMPORTANT: an error in any item here can make a claim false without any check in the repository
failing.

## Lean

- Lean 4.36.0 (`lean-toolchain` in `spec/lean`, `spec/vcvio`, `spec/kem`) and its kernel. Proofs
  that evaluate the checker use `decide +kernel`, which the kernel evaluates, and no proof uses
  `native_decide`
- axioms: `propext`, `Classical.choice`, `Quot.sound`. Each package fails to build if a
  declaration depends on another axiom: `spec/lean/Checks/Axioms.lean`,
  `spec/vcvio/PrivacyChecks/Axioms.lean`, `spec/kem/Checks/Axioms.lean`. In `spec/kem` the
  exceptions are the lemmas proved with `bv_decide`, which adds one axiom per proof saying that its
  compiled SAT check succeeded. They are listed by name in `spec/kem/Checks/Axioms.lean`, and none
  is used by the ML-KEM or X-Wing programs
- no `sorry`: the axiom checks would fail on `sorryAx`
- `spec/vcvio` depends on VCVio at `0ac1b41` and, through VCVio's pins, Mathlib at `fc4f59e`
  (`spec/vcvio/lake-manifest.json`; the record `2026-12-17-lean-spec-check-2.json` lists every pin).
  It imports `spec/lean` and `spec/kem` by path, so the theorems of `Link.lean`,
  `LinkMLKEM.lean` and `LinkXWing.lean` rest on `mlkem_refines` and `xwing_refines`, which use none
  of the `bv_decide` lemmas. In that record each of the privacy layer's 1,070 declarations rests
  only on the three standard axioms.
  VCVio's definitions of the games, of the random-oracle runtime and its lemmas (the programming
  lemma, the hidden-seed lemma, identical-until-bad), its collision-resistance game
  (`crAdvantage`) and its model of FIPS 203's internal algorithms
  (`LatticeCrypto/MLKEM/Internal.lean`, used by `MLKEMCollision.lean`) are trusted as stated.
  They are not reviewed here
- `spec/lean` and `spec/kem` use no library beyond Lean's own

## Definitions a person has to read

The theorems are only as good as their statements, and these are the definitions they rest on:
- the security games: VCVio's `KEMScheme.IND_CCA_Game` and `KEMScheme.ANO_CCA_Game`, the games of
  `spec/vcvio/Privacy/XWingROM.lean` (strong Diffie-Hellman, C2PRI), `OpenAno.lean`
  (`openAnoAdvantage`, `rpAdvantage`), `XWingPCA.lean` (`pcaAdvantage`, `dcAdvantage`),
  `MLKEMCollision.lean` (`mlkem`, `keyFn`, `hk`), `Unlinkability.lean` (`unlinkGame`),
  `UnlinkabilityScan.lean` (`scanGame`), `UnlinkabilityChannel.lean` (`chanGame`) and
  `SeedPRG.lean` (`prgAdvantage`)
- the suite type and its model: `ERCSuite` and `SecModel` (`spec/vcvio/Privacy/Suite.lean`); the
  correctness error `KEM.corrErr` (`spec/vcvio/Privacy/XWingErr.lean`) and the suite type with a
  bound on it, `ERCSuiteErr` (`spec/vcvio/Privacy/SuiteErr.lean`)
- the link to `spec/kem`: `core`, `Lengths`, `Closed` and `epsDom` (`spec/vcvio/Privacy/Link.lean`),
  which turn a byte-level KEM into a core KEM and name the probability outside the programs'
  domain
- the protocol model: `spec/lean/PQSAP.lean`, `spec/lean/Lists.lean`
- the leakage model, the constant-time theorem statements and the correctness statements
  (`mlkem_refines`, `xwing_refines`, `RefinesOn` and the domains), pinned as Lean prints them in
  `spec/kem/Checks/Statements.lean`; `spec/kem/REVIEW.md`, items 1 to 4
- the specifications in `spec/kem/KemSpec` (item 5)

## Cited results

A cited result becomes a named advantage term in Lean. Note that no cited proof was checked here.

| Source | Used for | Note |
|---|---|---|
| FIPS 203; Hofheinz, Hövelmanns and Kiltz (TCC 2017) | ML-KEM's IND-CCA | FIPS 203 does not claim anonymity |
| Maram and Xagawa, ePrint 2022/1696 | anonymity of round-3 Kyber | covers round 3, not FIPS 203 |
| CRYPTREC-EX-3502-2025, Section 4 | anonymity of FIPS 203's ML-KEM, under conditions | the draft cites it as ERC-8441 reports it; its conditions are not proved here |
| Grubbs, Maram and Paterson, ePrint 2021/708 | the definition of key-revealing ANO-CCA; anonymity of round-3 FrodoKEM | |
| Bao and Pan, ePrint 2026/396 (full version of their PKC 2026 paper) | X-Wing's anonymity on paper (Corollaries 1 and 2); weak anonymity with IND-CCA gives full anonymity (Lemma 1); ML-KEM-768's wANO-CCA* and WCPR-CCA, which are `openAnoAdvantage` and `rpAdvantage` (Theorems 4 and 6) | read in full from the Open Cryptology mirror's copy (PDF dated 2026-02-26; whether ePrint has a later version is not checked); classical random oracle model only; proofs read, not checked step by step (`claims.md` C6) |
| draft-connolly-cfrg-xwing-kem-06 | X-Wing as implemented, and its Appendix C vectors | the draft ERC pins draft-06; draft-06's three vectors equal draft-11's (`wallet/tests/xwing_drafts.rs`) |
| RFC 7748, FIPS 202 | X25519, SHA3 and SHAKE | X25519's correctness on byte strings (`delta2 = 0`) is not proved |
| FIPS 203, Table 1 | the decryption failure rates `2^-164.8` (ML-KEM-768) and `2^-174.8` (ML-KEM-1024), the values of the correctness bounds `delta1` and `delta` | that they bound `KEM.corrErr` of the specification in the core model is not proved |
| FIPS 203, Appendix B (Table 4) | `eps_dom`: one matrix entry needs more than 5 SHAKE128 blocks with probability at most `2^-261` | `mlkemEpsDom` and `xwingEpsDom` are named terms, and the step from this value to them is not proved |
| the FrodoKEM specification | decryption failure probabilities `2^-138.7`, `2^-199.6` and `2^-252.5` for FrodoKEM-640, -976 and -1344, the `delta` of `FrodoLWE.lean`'s theorems; the expansion of `A` from `seedA` treated as ideal | FrodoKEM is no suite of the draft (`README.md`, "Scope") |

## Assumptions stated in Lean

| Term | Where | Status |
|---|---|---|
| ML-KEM's correctness | hypothesis `hM` of `xwingSuite` and `mlkem1024Suite`, and of the list theorems | assumed; perfect correctness stands in for decryption failures here, in `OpenAno.lean` and in the X25519 route of C5 |
| ML-KEM's correctness error at most `delta1` (ML-KEM-768) or `delta` (ML-KEM-1024) | hypotheses `h1` of `xwingSuiteErr` and `xwingSpecSuite`, and `hdelta` of `mlkem1024SuiteErr`, `mlkem1024SpecSuite` and `mlkem1024ProgSuite` (`spec/vcvio/Privacy/SuiteErr.lean`, `spec/vcvio/Privacy/SpecSuites.lean`) | assumed; FIPS 203 (Table 1) lists `2^-164.8` and `2^-174.8` (table above) |
| X25519's correctness error on byte strings at most `delta2` | hypothesis `h2` of `xwingSpecSuite` | assumed; `delta2 = 0` follows from `x25519KEM.Correct` (RFC 7748), which is not proved |
| `eps_dom`: the probability that key-generation coins give a matrix seed for which SampleNTT needs more than 1029 SHAKE128 blocks for some entry, `mlkemEpsDom p` and `xwingEpsDom` | `spec/vcvio/Privacy/LinkMLKEM.lean`, `spec/vcvio/Privacy/LinkXWing.lean`, `SpecSuites.lean` | cited from FIPS 203, Appendix B (table above); not proved |
| SHAKE256 as a pseudorandom generator from X-Wing's 32-byte seed to its 96 bytes of key coins, `SeedPRG.prgAdvantage` | `spec/vcvio/Privacy/SeedPRG.lean`; `xwingSpecSuite`'s IND-CCA and ANO-CCA fields and its correctness bound | assumed |
| ML-KEM-768's and ML-KEM-1024's IND-CCA and ANO-CCA | `ERCSuite.ofCited`, `mlkem1024Suite`; `ERCSuiteErr.ofCited`, `mlkem1024SpecSuite`, `xwingSpecSuite` | cited (table above) |
| ML-KEM-768's rejection pseudorandomness, `rpAdvantage` | `spec/vcvio/Privacy/OpenAno.lean` | assumed; Bao and Pan prove a one-stage variant on paper (Theorem 6, C6); needed only for the suite's route of C6 |
| ML-KEM-768's wANO-PCA, `pcaAdvantage` | `spec/vcvio/Privacy/XWingPCA.lean` | assumed; needed only for the plaintext-checking route of C6 |
| the collision resistance of ML-KEM's shared-secret derivation `keyFn` and of `H` on honest keys `hk` | `spec/vcvio/Privacy/MLKEMCollision.lean` | assumed against the named programs `redCR` and `redKey`; needed only for the plaintext-checking route of C6 |
| X25519's strong Diffie-Hellman, `strongDHAdvantage` | `spec/vcvio/Privacy/XWingROM.lean` | assumed; needed only for the X25519 route of C5 |
| ML-KEM-768's C2PRI, `c2priAdvantage` | `XWingROM.lean`, `HybridINDCCASecond.lean` | assumed; needed only for the X25519 route of C5 |
| the combiner and the derivations as a classical random oracle | `XWingSuite.lean`, `UnlinkabilityROM.lean`, `Unlinkability.lean`, `UnlinkabilityScanROM.lean`, `SpecSuites.lean`, `UnlinkabilitySpec.lean` | a model, not an assumption with an advantage; a quantum adversary may query SHA3-256 in superposition, which is not modeled |
| the tweak hides the spending key, `TweakHides` | `Unlinkability.lean` | proved from transitivity (`tweakHides_of_transitive`) |
| the channel's PRF, `UnlinkChannel.prfAdvantage` | `spec/vcvio/Privacy/UnlinkabilityChannel.lean` | assumed for an abstract `F`; with the hash a random oracle it is at most `qH / \|K\|` (`romPrf_le`), but the channel game with the adversary given the hash is not proved |
| decision LWE for FrodoPKE, `lweAdvantage` | `spec/vcvio/Privacy/FrodoPKE.lean`, `spec/vcvio/Privacy/FrodoLWE.lean` | assumed; its advantages are terms of salted FrodoKEM's IND-CCA and ANO-CCA bounds, with `A` uniform and FrodoKEM's correctness error `delta` a hypothesis (table above) |

## The leakage model

`LeakModel.std` (`spec/kem/CT/Lang.lean`): an attacker sees every branch, the exact index of every
load and store, every loop's bounds, the operands of division and remainder, and every
declassified value. Multiplication, the high half of a product and shifts by any amount are
taken to be constant time, which is an assumption about the target CPU that nothing checks
(`spec/kem/REVIEW.md`, item 1). Under `LeakModel.mulVar`, which adds multiplication, ML-KEM's and
X-Wing's key generation, encapsulation and decapsulation do not pass; ML-KEM's two input checks
do. Speculative execution, power, electromagnetic emission and cache effects finer than the exact
index are outside the model. Power analysis is a practical threat to unmasked ML-KEM: Nie et al.
(ePrint 2026/3166) recover keys from one power trace of key generation on a Cortex-M4, targeting
the forward NTT of `s` and `e` (`spec/kem/README.md`, "What the model does not cover").

## Code that is trusted without a proof

- the printer `spec/kem/CT/EmitRust.lean`, and the hand-written `spec/kem/rust/src/ct.rs` (the
  barrier, the index conversion, division as Lean defines it, the overwriting of buffers) and
  `spec/kem/rust/src/lib.rs` (the API, the byte conversion, the input checks)
- the C printer `spec/kem/CT/EmitC.lean`, whose output the memcheck and sanitizer runs test
- the wallet's own code (`wallet/src`), which is tested, not proved
- the scripts that write the records (`spec/kem/record.py`, `spec/kem/rust/record.py`,
  `spec/check_spec.py`, `wallet/scripts/differential.py`) and `spec/kem/check.py`

## Tools and machine

From the records: rustc and cargo 1.97.0, valgrind 3.22.0, Node 22.23.5 for WebAssembly, Python
3.13.18 and NumPy 2.5.3 for the loop bounds, on a shared Intel Xeon with 4 cores. Note that
memcheck's verdicts hold for the machine code it ran.

## Third-party code the wallet links

From `wallet/Cargo.toml`: `sha3` 0.10 (the draft's derivations), `chacha20poly1305` 0.10 (the
note), `k256` 0.13 (secp256k1 spending keys), `rand` 0.8 (sender randomness), `zeroize` 1,
`serde_json`, `hex`, `alloy-primitives` and `alloy-sol-types` 1.7 and `ureq` 3.5 (chain access).
`libcrux-ml-kem` 0.0.12, `libcrux-kem` 0.0.11 and `symcrust` (SymCrypt at `c2e575a`) are linked
for comparison and for the candidate `0x02`; suites `0x01` and `0x03` do not call them. None of
these crates is reviewed here.
