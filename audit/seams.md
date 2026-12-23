# Seams

We call a seam a place where one layer meets the next without a proof that they agree. For each
seam we say what crosses it, what bridges it now, and what an auditor should check by hand.

## S1. Papers to the Lean games and assumptions

What crosses: the properties the draft cites (Section 2.2; Security Considerations, "Anonymity of
each suite") become named terms in Lean statements.

Bridged by: a person reading each source, and `ERCSuite.ofCited` (`spec/vcvio/Privacy/Suite.lean`),
which makes a cited property its own assumption through the identity reduction, so that its
advantage appears by name in every bound that uses the suite.

Check by hand:
- that VCVio's `KEMScheme.IND_CCA_Game` and the key-revealing `KEMScheme.ANO_CCA_Game` (VCVio at
  `0ac1b41`) are the games of the cited papers: which oracles the adversary gets, which
  ciphertexts it may not query, and, for ANO-CCA, that it receives the encapsulated key, as
  Grubbs, Maram and Paterson define it
- the model of each cited result against the model of the Lean term. The anonymity results for
  Kyber and ML-KEM are in the quantum random oracle model; the Lean terms are advantages against
  the KEM as a function, in VCVio's standard-model runtime
- that Maram and Xagawa's result for round-3 Kyber says anything about FIPS 203, and which of
  CRYPTREC's conditions for FIPS 203 are shown anywhere (`trust-base.md`)
- the terms assumed in Lean and not cited as stated: `rpAdvantage`
  (`spec/vcvio/Privacy/OpenAno.lean`; Bao and Pan prove a one-stage variant), ML-KEM-768's
  wANO-PCA (`XWingPCA.lean`), the collision resistance of `keyFn` and `hk`
  (`MLKEMCollision.lean`), X25519's strong Diffie-Hellman and ML-KEM-768's C2PRI as used in
  `spec/vcvio/Privacy/XWingROM.lean`, and SHAKE256 as a pseudorandom generator
  (`SeedPRG.prgAdvantage`, `spec/vcvio/Privacy/SeedPRG.lean`)
- the values cited for a named term or a hypothesis: `eps_dom` (`mlkemEpsDom`, `xwingEpsDom`)
  from FIPS 203, Appendix B (Table 4), which bounds by `2^-261` the probability that one matrix
  entry needs more than 5 SHAKE128 blocks, and the correctness bounds `delta1` and `delta` from
  FIPS 203, Table 1 (`2^-164.8` for ML-KEM-768 and `2^-174.8` for ML-KEM-1024). Nothing here
  proves that these values bound the Lean terms (`spec/vcvio/Privacy/LinkMLKEM.lean`,
  `spec/vcvio/Privacy/SpecSuites.lean`)

## S2. The VCVio model to the KEMs as bytes

What crosses: `xwingSuite` and `mlkem1024Suite` are suites over abstract KEMs, and so are the
theorems of `XWing*.lean`, `OpenAno.lean` and `MLKEMCollision.lean`.

Bridged by: `spec/vcvio` imports `spec/kem` by path. `spec/vcvio/Privacy/Link.lean` proves that
two core KEMs that agree on every key-generation coin outside a set of probability `eps` have
IND-CCA and ANO-CCA advantages within `2 eps` and `4 eps` and correctness errors within `eps`, and
that a program that refines its specification (`RefinesOn`) on a domain that key generation keeps
meets this with `eps = eps_dom`. `spec/vcvio/Privacy/LinkMLKEM.lean` and
`spec/vcvio/Privacy/LinkXWing.lean` apply it with `mlkem_refines` and `xwing_refines` (C11) to
ML-KEM-512, -768 and -1024 and X-Wing. `LinkXWing.lean` also proves that `XWing.det` is the hybrid
`hybridFn` over ML-KEM-768's specification, X25519 on byte strings and SHA3-256 with draft-06's
input order and label. From these, `spec/vcvio/Privacy/SpecSuites.lean` builds the suites on the
specifications and the programs (`xwingSpecSuite`, `mlkem1024SpecSuite`, `mlkem1024ProgSuite`),
and `spec/vcvio/Privacy/UnlinkabilitySpec.lean` proves unlinkability for them. `eps_dom` is a
named term, cited and not proved (S1).

Not bridged: X-Wing's programs as one suite (`xwingProg_indcca` and `xwingProg_anocca` take
independent coins for the halves and leave out the seed's expansion); VCVio's model of FIPS 203's
internal algorithms in `MLKEMCollision.lean` to `spec/kem`; and `kem-ct`, the Rust printed from
the programs (S5).

What the model leaves out (`spec/vcvio/README.md`, end of "Proved, assumed and open"):
- the curve and its encodings: in `XWing*.lean`, X25519 is a module over a field `F` with a
  generator `g`, and the strong Diffie-Hellman route stays there. `SpecSuites.lean` uses X25519 on
  byte strings as `spec/kem` writes it from RFC 7748, with its correctness a hypothesis (`delta2`)
  that nothing here proves
- SHA3-256 itself: a function, or a classical random oracle. The quantum random oracle model is
  not modeled
- ML-KEM's decryption failures: perfect correctness stands in for them in `xwingSuite`,
  `mlkem1024Suite`, `OpenAno.lean` and the X25519 route. `XWingErr.lean`, `XWingANOErr.lean`,
  `SuiteErr.lean`, `SeedPRG.lean` and `SpecSuites.lean` carry a correctness error `KEM.corrErr`
  instead, bounded by a hypothesis (`delta1`, `delta`) whose value FIPS 203 lists (S1)
- X-Wing's key generation from one 32-byte seed: in `hybridFn` (`spec/vcvio/Privacy/XWing.lean`)
  each half draws its own coins, while draft-06 expands one seed with SHAKE256 into both halves'
  keys, and its secret key is that seed. `SeedPRG.lean` and `xwingSpecSuite` cover the expansion,
  with SHAKE256's advantage as a pseudorandom generator a named term (`SeedPRG.prgAdvantage`) that
  nothing here proves. `MLKEMCollision.lean` draws ML-KEM's seeds `d` and `z` uniformly, and
  `xwingProg_indcca` and `xwingProg_anocca` draw the halves' coins independently
- ML-KEM's hash functions in `MLKEMCollision.lean`: VCVio's model of FIPS 203's internal
  algorithms keeps `G`, `H`, `J`, the PRF, the XOF and the encoding abstract

Check by hand: the statements of `Link.lean` (`core`, `Lengths`, `Closed`, `epsDom`), i.e. that
the core KEM of a byte-level KEM reads its coins and byte strings as the specification does and
that `eps_dom` is the probability FIPS 203's Appendix B bounds; and that nothing the model leaves
out matters for the cited and proved bounds. `LinkXWing.lean` proves that `XWing.det`'s combiner
is SHA3-256 over draft-06's `ss_M || ss_X || ct_X || pk_X || label`, so the combiner's input needs
no check beyond `spec/kem/KemSpec/XWing.lean` against draft-06 (S3).

## S3. The standards to the Lean specifications

What crosses: `spec/kem/KemSpec/MLKEM.lean`, `spec/kem/KemSpec/XWing.lean`,
`spec/kem/KemSpec/X25519.lean` and `spec/kem/KemSpec/Keccak.lean` are written from FIPS 203,
draft-06, RFC 7748 and FIPS 202, section by section.

Bridged by: the vectors (liboqs, NIST ACVP, draft-06 Appendix C) in `check-mlkem` and
`check-xwing`; the constants recomputed from their definitions (`2026-12-10-kem-constants.json`).

Check by hand: `spec/kem/REVIEW.md`, item 5. The vectors exercise only the paths they reach, and
a branch no vector reaches, e.g. a rare rejection-sampling case, is checked only by reading.

## S4. The specifications to the constant-time programs

What crosses: `spec/kem/KemImpl/MLKEM.lean` and `spec/kem/KemImpl/XWing.lean` are second
implementations, written in the constant-time language, of what `KemSpec` computes.

Bridged by: `mlkem_refines` and `xwing_refines` (`spec/kem/KemImpl/Correct/Main.lean`) prove that
the programs return what `KemSpec` returns, for ML-KEM-512, -768 and -1024 and X-Wing, on every
input where each entry of the matrix samples within 1,029 SHAKE128 blocks (C11). Both also
reproduce the same vectors, and decapsulating a flipped ciphertext gives the implicit-rejection key
(`check-mlkem`, `check-xwing`, in `2026-12-23-kem-ct-families.json`). The Rust printed from the
programs agrees with libcrux on 1,000 random rounds per KEM. After the caller's checks on the
lengths, the input checks (`ekCheckProg`, `dkCheckProg`) return what FIPS 203's checks return on
every input (`mlkem_inputChecks`, C12). Of the other families, FrodoKEM's programs with SHAKE
(FrodoKEM-640, -976 and -1344, salted and ephemeral) are proved to refine `Frodo.det p` on every
input of the right lengths (`frodo_refines`, `spec/kem/KemImpl/Correct/FrodoKem.lean`, in
`2026-12-23-kem-ct-families.json`). The AES sets and the other families are tested only.

Check by hand: the statements in `spec/kem/KemSpec/Refine.lean` (`RefinesOn`, `MLKEM.domain`,
`XWing.domain`) and `spec/kem/KemImpl/Correct/Refine.lean` (`progMLKEM`, `progXWing`): that the
domain leaves out only inputs where sampling runs long, and that `progInputs` and `progOutput`
pass the inputs and read the outputs in the arrays the Rust wrapper uses.

## S5. The constant-time programs to the Rust

What crosses: `spec/kem/CT/EmitRust.lean` prints each program as one Rust function. The printer is
not verified.

Bridged by: `spec/kem/check.py` fails if `spec/kem/rust/src/gen/` is not what the printer prints
now; the Rust agrees with the Lean interpreter on 49 cases, the sender's prepared keys and X-Wing's
combiner included (`spec/kem/rust/tests/data/interpreter.txt`), with the vectors, and with libcrux
(`2026-12-23-kem-ct-rust.json`).

Check by hand, in `spec/kem/CT/EmitRust.lean` and `spec/kem/rust/src/ct.rs`:
- that each operation has Lean's meaning: wrapping arithmetic on `u64`, shifts by 64 or more,
  division and remainder by zero, `mulhi`, arithmetic shift right
- that every operation on a secret value and every load from a secret array passes through the
  barrier, and every index through `ix()`. Secret is what `strict` leaves secret: everything
  computed from a parameter array, with every parameter secret. `emit-rust` checks that policy
  with `check`, as compiled Lean, not in the kernel
- out-of-range indices: in Lean a load past the end gives 0 (`spec/kem/CT/Lang.lean`,
  `State.load`) and a store grows the array; in Rust both panic. No theorem says every index is
  in range; the tests, and AddressSanitizer on the C printed from the same programs, found none
- the hand-written wrapper `spec/kem/rust/src/lib.rs`: byte conversion, the length checks, the
  order of the key checks, where it declassifies (`ct::declassified`), and that it overwrites its
  buffers

## S6. The Rust to machine code

What crosses: rustc 1.97.0 compiles the printed Rust. Constant time is a property of the Lean
programs, and nothing proves that the compiler keeps it.

Bridged by:
- the value barrier (`spec/kem/rust/src/ct.rs`): an empty `asm!` on x86-64 and AArch64, which the
  compiler cannot see through, and `core::hint::black_box` elsewhere
- valgrind memcheck on x86-64 with the secrets and the receiver's key marked undefined, which
  reports nothing, while two control functions in the harness are reported
- the build without barriers, which memcheck reports (`2026-12-23-kem-ct-rust.json`,
  `memcheck_without_barriers`)

Check by hand:
- memcheck flags a branch or an address that depends on undefined bytes on the path it ran: one
  input per operation. It does not see variable-time instructions, and it ran on the crate's own
  harness, not on the wallet's binary
- AArch64 was not run. WebAssembly was run for bytes, not for timing; `black_box` is best effort
  there, and the engine compiles the code again
- a different rustc, LLVM, target CPU flags or LTO setting gives different machine code

## S7. kem-ct to the wallet's suites

What crosses: `wallet/src/suites/xwing.rs` and `wallet/src/suites/mlkem1024.rs` call kem-ct's API
and add code of their own.

The added code:
- X-Wing: `pk_ok` refuses a key whose X25519 part is one of seven low-order points, by
  `LOW_ORDER.contains` (`wallet/src/suites/xwing.rs:71`, `wallet/src/suites/xwing.rs:115`);
  `decaps_checked` refuses such a ciphertext, and `Kem::decaps` maps the refusal to 32 zero bytes
  (`wallet/src/suites/xwing.rs:130`, `wallet/src/suites/xwing.rs:157`)
- the keys and the encapsulation randomness come from a wallet seed through `sub_seed` and
  `expand` (SHAKE256 with a label, `wallet/src/kem.rs`)
- sender randomness from `rand::random()`; secret keys as `Vec<u8>`, not overwritten

Bridged by: the wallet's tests and `kemdiff` (`2026-12-23-kem-differential.json`), which run the
suites with these checks against other implementations, low-order keys and ciphertexts included.

Check by hand: the items in `focus.md`, section 2, "The wallet code around the KEM".

## S8. The Lean protocol model to the wallet's protocol code

What crosses: `spec/lean/PQSAP.lean` and `spec/lean/Lists.lean` model the protocol over any KEM;
`wallet/src/sap.rs`, `wallet/src/wallet.rs` and `wallet/src/kem.rs` implement it over bytes.

Bridged by: the structure mirrors the model by hand (`wallet/README.md`, "How it mirrors the
specification"); `wallet/scripts/differential.py` runs both on the same inputs and compares their
traces, on the toy suites only (`2026-12-16-differential-trace.json`, at `c3eeb13`).

Check by hand: the byte encodings, which the model does not have (lengths, the meta-address, the
envelope, the announcement), and whether the differential trace's inputs changed since its
commit (`evidence.md`).

## S9. The draft to the wallet's bytes

What crosses: the draft's encodings and derivations (Sections 3, 6, 10.5, 10.6) and the
conformance vectors under `erc/assets/vectors/`.

Bridged by: the vectors, generated by the wallet at `1f12ffc` and checked by
`wallet/tests/vectors.rs`; the behavior tests on the test chain
(`wallet/src/bin/erc_behaviours.rs`).

Check by hand: that the vectors match the draft's text, by recomputing a few by hand or with a
second implementation. Note that no implementation other than the wallet has produced them.
