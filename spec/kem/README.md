# KEM specifications and constant-time implementations in Lean

This package holds, for each KEM family the suites draft considers, an executable
specification written from the standard and an implementation in a small language whose
leakage Lean models. Each implementation comes with a theorem that it is constant time. It
uses core Lean only (no Mathlib), `leanprover/lean4:v4.36.0`. For ML-KEM and X-Wing there is
also a theorem that the implementation computes the specification, on every input where each
entry of the matrix `Â` samples within 1,029 SHAKE128 blocks; an entry needs more with
probability 2^-275,393.57 (`analysis/bounds.py`). For ML-KEM-512, -768 and -1024 a further
theorem says that the two input-check programs compute FIPS 203's checks (Sections 7.2 and 7.3)
on every input. For FrodoKEM-640, -976 and -1344 with SHAKE, salted and ephemeral, a theorem says
that the implementation computes the specification on every input of the right lengths. The
other families' correctness, and that of FrodoKEM with AES, is tested on vectors, and the printed
C and Rust against the interpreter and under memcheck. The last full run is
`bench/results/2026-12-22-kem-ct-families.json`, at `8ac068f`: every check passed, and of its
1,824 theorems none rests on an axiom beyond Lean's three standard ones except 28 that also rest
on `bv_decide`'s ("What the build enforces").

Nobody outside this repository has reviewed it. Do not use the programs, or the C and Rust
printed from them, with real keys.

[`REVIEW.md`](REVIEW.md) is written for a reviewer: it separates what the machine checks from
what needs a person, and lists each program's public inputs and declassified values.

| To | Read or run |
|---|---|
| see what is claimed | `REVIEW.md`, then `Checks/Statements.lean`: the leakage model and every theorem statement, as Lean prints them |
| check the proofs | `lake build`, which also fails on an axiom outside the allowed set, a changed statement, or the kernel's checking turned off |
| check that generated files and records are current | `python3 check.py lake`, after `lake build` |
| run everything and write a record | `python3 record.py ...` (`REVIEW.md`, "How to check it again") |
| use or test the Rust printing of ML-KEM and X-Wing | [`rust/README.md`](rust/README.md) |

## The constant-time model (`CT/`)

`CT/Lang.lean` defines the language: 64-bit words in named variables and named arrays,
assignment, array load and store, sequencing, `if`, `for` with evaluated bounds, `while` with a
fuel bound, and `declassify`. `exec` runs a program and returns its final state and a leakage
trace. The trace records:

- the condition of every branch and loop test;
- the bounds of every `for`;
- the array and index of every load and store;
- the operands of every variable-time operation;
- every declassified value.

Which operations are variable-time is a parameter. `LeakModel.std` treats division and remainder
as variable time. That is true of most CPUs and was the cause of KyberSlash. `LeakModel.mulVar`
adds multiplication, for cores whose multiplier exits early.

`CT/Check.lean` defines a `Policy`, the variables and arrays an attacker may know. Everything
not listed is secret. It also defines `check`, a checker in the style of Jasmin's: branch
conditions, loop bounds and memory indices must be public, the operands of variable-time
operations must be public, and a secret value can reach a public variable or array only through
`declassify`. The proved theorems:

- `ct_sound`: if `check` passes, two runs from states that agree on the public variables and
  arrays produce the same trace, or traces that are equal up to a `declassify` whose values
  differ.
- `ct_sound_noDeclass` / `ConstantTime.of_check`: if there is no `declassify`, the traces are
  equal. `ConstantTime lk p s` is that statement.
- `ct_sound_declassPub` / `ConstantTime.of_checkPub`: the same when every declassified
  expression is public under the policy (ML-KEM's sampler where `ρ` is public).
- `run_eq`: `run`, the interpreter the checks use, computes the same final state as `exec`.

These rest on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
For a given program, the `check` call is evaluated by the kernel (`decide +kernel`), so a
program's constant-time theorem rests on the same three axioms.

`CT/Lib.lean` has branch-free comparison, selection, array compare and conditional move. Its
KyberSlash example shows that the checker rejects ML-KEM's old division-based Compress₁ and
accepts the multiply-and-shift fix. It also proves that the two agree on every input below `q`.
Those bit-level proofs use `bv_decide`, so they also depend on a `bv_decide` native-computation
axiom, which `#print axioms` lists.

### What the model does not cover

- The program as it runs on a CPU. The theorem is about this language. `CT/EmitC.lean` prints
  programs as C, statement for statement, and `CT/EmitRust.lean` prints ML-KEM and X-Wing as Rust
  (`rust/`), but neither printer is verified, and the C compiler can add branches or table lookups
  (or remove them). `ctc/run.sh` covers part of this gap by testing. It compiles the printed C
  with gcc and clang at -O2 and -O3 and compares the output with the interpreter's. It then runs
  the binary under valgrind's memcheck with the secret inputs marked undefined, so memcheck
  reports any branch or memory address in the binary that depends on them. Two negative
  controls (a secret table index and a secret branch) must be flagged. It tests one binary on one
  input. Memcheck does not see variable-time instructions such as division.
- Microarchitectural effects outside the leakage model: speculative execution, cache-line
  versus exact-index leakage (the model leaks the exact index, which is stricter), and
  frequency scaling.
- Power and electromagnetic side channels. They need masking, which is a different model.
  Nie et al. (ePrint 2026/3166) recover ML-KEM keys from one power trace of key generation on an
  ARM Cortex-M4, attacking the forward NTT of `s` and `e`. They profile on the target device
  itself, using the known-answer self-test that FIPS 140-3 requires at power-up, and report
  93.8% of keys recovered across 15 wolfSSL 5.9.4 builds and 86.6% across 5 OpenSSL 4.0.3
  builds (not re-run here). The crate is not masked, and its key generation runs the same
  computation. It runs no self-test, so that profiling route needs a wallet to add one. X-Wing
  decapsulation from the 32-byte seed runs ML-KEM-768 key generation again on every call (2.50M of
  10.77M instructions, `bench/results/2026-12-15-kem-ct-profile.json`), so a device that scans
  announcements computes the NTT of the same secret once per announcement, unless it decapsulates
  with a prepared key, which runs that key generation once, in `prepare` (`rust/README.md`,
  "Prepared keys"). That last point is our reading; the paper does not discuss X-Wing. A hardware
  wallet that scans needs a masked implementation.
- Policies. A policy that marks a secret as public makes the theorem say less. Each family's
  policy is listed next to its theorem; review those lists.

## Specifications (`KemSpec/`)

`KemSpec/Bytes.lean` has byte, hex and vector-file helpers. `KemSpec/Keccak.lean` is FIPS 202:
Keccak-f[1600], with its ρ offsets and round constants computed as the standard's algorithms
define them, plus SHA3-256, SHA3-512, SHAKE128 and SHAKE256. Each family adds
`KemSpec/<Family>.lean`.

## Implementations (`KemImpl/`)

`KemImpl/Keccak.lean` is Keccak-f[1600] and the sponge in the constant-time language, with the
state in an array. Its theorems `keccakF_ct` and `shake256_ct` prove it constant time with every
input secret. FrodoKEM, HQC, BIKE, Classic McEliece, NTRU and Kopis use it. ML-KEM and X-Wing use
`KemImpl/MLKEM/Hash.lean` instead, which keeps the state in 25 lane variables, as the X25519
programs keep their limbs: G, H, J and PRF keep it in the lanes from the first input block to
the last output block, and SampleNTT's XOF loads it from an array, permutes it and stores it back
once per block, because the state has to outlive the loops that sample `Â` between blocks.
Each family adds `KemImpl/<Family>.lean`.

## Functional correctness (`KemSpec/Refine.lean`, `KemImpl/Correct/`)

`KemSpec/Refine.lean` states what a correct ML-KEM or X-Wing implementation computes. A
`DetKEM` is a KEM's three algorithms with the randomness passed in as bytes: `keyGen coins`,
`encaps ek coins` and `decaps dk ct`. `RefinesOn sz D impl spec` says that `impl` returns what
`spec` returns on every input of the lengths in `sz` that lies in the domain `D`.
`MLKEM.det p` is FIPS 203's `KeyGen_internal`, `Encaps_internal` and `Decaps_internal`, and
`XWing.det` is draft-06's `GenerateKeyPairDerand`, `EncapsulateDerand` and `Decapsulate`.
`KemSpec/FrodoRefine.lean` does the same for FrodoKEM: `Frodo.det p` is the draft's key
generation, encapsulation and decapsulation (Section 7) for parameter set `p`, key generation
reading `s || seedSE || z` and encapsulation `u || salt`, and `Frodo.sizes p` gives the lengths.

The domain is there because of SampleNTT. The specification reads SHAKE128 until it has 256
coefficients, with no bound on the number of blocks; the programs here read
`sampleBlocks + sampleFuel` blocks and stop. `MLKEM.domain p nb` holds the inputs where every
entry of `Â` finishes within `nb` blocks, and `XWing.domain nb` is the same for X-Wing's
ML-KEM-768 half. FrodoKEM samples from a fixed number of SHAKE output bytes, so its theorem holds
on `Domain.all`.

`KemImpl/Correct/Refine.lean` reads a program as a `DetKEM` (`progMLKEM p`, `progXWing`): it
writes each input into its array, one byte per cell, runs the program and reads the outputs
back. `progFrodo p` (`KemImpl/Correct/FrodoKem.lean`) does the same for FrodoKEM; its
decapsulation program takes the ciphertext and the four fields of `sk` (`s`, `pk`, `S^T`, `pkh`)
as separate arrays, which `progFrodo` cuts from `sk` as `KemCheck/Frodo.lean` does. An optimized implementation, as a Lean function or as a program of `CT/`, is checked the
same way: it is correct when its `DetKEM` refines `MLKEM.det p` or `XWing.det`, or refines
`progMLKEM p` or `progXWing` on the same domain, since `mlkem_refines` and `xwing_refines` then
give the rest (`RefinesOn.trans`).

What `KemImpl/Correct/` proves. The building blocks are proved for any array and variable
names that pass a decidable condition, which `decide` settles once the names are concrete:

| Program | Files | Main theorem | Equal to |
|---|---|---|---|
| Keccak-f[1600], on an array and on 25 lane variables | `Keccak.lean`, `SpongeLanes.lean` | `run_keccakF`, `run_permuteS` | `KemSpec.Keccak.keccakF` |
| SHA3-256, SHA3-512, SHAKE256 on lane variables | `Sponge*.lean` | `run_sha3_256S`, `run_sha3_512S`, `run_shake256S` | FIPS 202 |
| SampleNTT's SHAKE128 stream | `Xof.lean` | `run_xofAbsorbS`, `run_xofBlockS_shake` | `shake128` |
| the matrix `Â` from `ρ` (SampleNTT on each entry) | `GenMatrix.lean` | `genMatrixOK` | `sampleNTT` where it finishes within `sampleBlocks + sampleFuel` blocks |
| copy, ByteEncode_d, ByteDecode_d (1 ≤ d ≤ 12), SamplePolyCBD | `Codec.lean` | `run_copyS`, `run_encodeS`, `run_decodeS`, `run_cbdS` | FIPS 203 §4.2 |
| NTT, inverse NTT, Compress, Decompress, add, subtract, dot product | `Poly*.lean` | `run_nttS`, `run_invNttS`, `run_compressS`, `run_decompressS`, `run_addS`, `run_subS`, `run_dotS` | FIPS 203 §4.3, §4.2.1, §2.4 |
| X25519 | `X25519*.lean` | `run_x25519` | RFC 7748 |
| K-PKE.KeyGen, Encrypt, Decrypt; PRF with SamplePolyCBD; ciphertext compare and select | `Kpke*.lean` | `run_kpkeKeyGenS`, `run_kpkeEncryptS`, `run_kpkeDecryptS`, `run_prfCbdS`, `run_memEq`, `run_cmovArr` | FIPS 203 §5 |
| ML-KEM's `KeyGen_internal`, `Encaps_internal`, `Decaps_internal` | `MLKEM*.lean` | `run_keyGenS`, `run_encapsS`, `run_decapsS` | FIPS 203 §6 |
| ML-KEM-512, -768, -1024 | `Main.lean` | `mlkem_refines` | `MLKEM.det p` on `MLKEM.domain p` |
| ML-KEM-512, -768, -1024: the input checks (`ekCheckProg`, `dkCheckProg`) | `MLKEMChecks.lean` | `mlkem_inputChecks` | `checkEncapsKey`, `checkDecapsInput` on every input |
| X-Wing | `XWing*.lean`, `Main.lean` | `xwing_refines` | `XWing.det` on `XWing.domain` |
| FrodoKEM's SHAKE calls | `FrodoSponge.lean` | `run_fshake` | `Params.shake` |
| FrodoKEM's Pack, Unpack, Encode, Decode, sampling, copies | `FrodoBits.lean`, `FrodoCodec.lean`, `FrodoSample.lean` | `run_pack`, `run_unpack`, `run_encode`, `run_decode`, `run_sampleMatrix`, `run_copyArr` | draft §6.1 to §6.6 |
| `A` from `seedA` with SHAKE128 (§6.7.2) and the products `A S + E`, `S' A + E'`, `S' B + E'' + Encode(u)`, `C - B' S` | `FrodoMatrix.lean` | `run_kgLoop`, `run_bpLoop`, `run_maskLoop`, `run_cpLoop`, `run_dmLoop` | `matMul`, `matAdd`, `matSub` of `KemSpec/Frodo.lean` |
| FrodoKEM key generation, encapsulation, decapsulation | `FrodoKem.lean` | `keyGen_correct`, `encaps_correct`, `decaps_correct` | draft §7.1 to §7.3 |
| FrodoKEM-640, -976, -1344 with SHAKE, salted and ephemeral | `FrodoKem.lean` | `frodo_refines` | `Frodo.det p` on `Domain.all` |

The results to cite are `KemImpl.Correct.mlkem_refines` and `KemImpl.Correct.xwing_refines`
(`KemImpl/Correct/Main.lean`), `KemImpl.Correct.mlkem_inputChecks`
(`KemImpl/Correct/MLKEMChecks.lean`), and `KemImpl.Correct.frodo_refines`
(`KemImpl/Correct/FrodoKem.lean`); `Checks/Statements.lean` pins their statements and the
definitions they use. All four rest on Lean's three standard axioms. The ML-KEM theorems under
them hold for any prefix and any places with constant offsets, so X-Wing applies them at its own
array names (`keyGenC`, `encapsC`, `decapsC`). Not covered: the C and Rust printers, FrodoKEM
with AES (its matrix `A` comes from AES-128, which has no proof here), and the other families.

Prepared keys. A receiver that decapsulates many ciphertexts with one key can sample `Â` once
per key, and for X-Wing expand the seed once. `MLKEM.prepareProg p` samples `Â` in NTT form from
the `ρ` of the encapsulation key, and `MLKEM.decapsPreparedProg p` runs decapsulation's steps
with `Â` read from its input (`KemImpl/MLKEMPrepared.lean`). `XWing.prepareProg` runs X-Wing's
seed expansion and samples `Â`, and `XWing.decapsPreparedProg` skips both
(`KemImpl/XWingPrepared.lean`). `progMLKEMPrepared p` and `progXWingPrepared` are the `DetKEM`s
whose decapsulation runs the prepare program and then the prepared one on the arrays it wrote
(`carryArrs`). `KemImpl.Correct.mlkem_prepared_refines` (ML-KEM-512, -768, -1024) and
`KemImpl.Correct.xwing_prepared_refines` (`KemImpl/Correct/Prepared.lean`) say that they refine
`MLKEM.det p` and `XWing.det` on the domains of `mlkem_refines` and `xwing_refines`, with no other
condition, through `RefinesOn.trans` with those two theorems; they rest on Lean's three standard
axioms. Each new program has its constant-time theorem (`mlkem768_prepare_ct`,
`mlkem768_decaps_prepared_ct`, `xwing_prepare_ct`, `xwing_decaps_prepared_ct` and the others for
ML-KEM-512 and -1024), and `Checks/Statements.lean` pins all of these statements. No store of the
prepared decapsulation writes an array of the prepared key: `mlkem512_decaps_prepared_keeps` and
the others (`KemImpl/Correct/PreparedScan.lean`) evaluate the write set `Stmt.wa`
(`CT/Logic.lean`), and `run_arr_of_not_mem` and `exec_arr_of_not_mem` (`CT/Frame.lean`) give
that a run leaves those arrays as they were. From it, `mlkem_scan_prepared_refines` and
`xwing_scan_prepared_refines` state that decapsulating a list of ciphertexts in turn with the
arrays one preparation left (`scanPrepared`) returns, for each, the specification's shared secret
on the same domains; each call starts with every other array empty and every variable 0. The
Rust printer prints a parameter array outside `Stmt.wa` as `&[u64]`, so `decaps_prepared` reads
the prepared key's buffers in place, and rustc checks that the printed function does not write
them. In the Rust
crate the programs are `prepare` and `decaps_prepared`, and FIPS 203's hash check on the
decapsulation key runs once per key, in `prepare`, as Section 7.3 allows. ML-KEM-768's
`decaps_prepared` runs 0.80 million instructions per call against 2.75 million for `decaps`, and
X-Wing's 3.35 million against 10.08 million (`bench/results/2026-12-22-kem-ct-profile-3.json`,
`rust/README.md`, "Prepared keys").
`XWing.combineProg` (`KemImpl/XWingCombine.lean`) is X-Wing's X25519 half and combiner alone,
for a receiver that decapsulates ML-KEM-768 with other code: it takes the key's X25519 keys, the
ML-KEM-768 shared secret and the ciphertext. `xwing_combine_ct` proves it constant time with the
ciphertext public, and the crate prints it as `combine_prepared`. That it returns what
`decapsPreparedProg` returns given the ML-KEM-768 secret of the same key is not proved; the
crate's tests compare the two.

Prepared keys for the sender. A sender who pays one recipient more than once can sample the
recipient's `Â` once. `MLKEM.prepareEkProg p` samples `Â` from the `ρ` in `ek`; it is
`prepareProg p` (`prepareEkProg_eq`). `MLKEM.encapsPreparedProg p` runs encapsulation's steps
with `Â` read from its input, and `encapsProg_split` states that encapsulation is the two in
turn, after the decoding of `ek` (`KemImpl/MLKEMEncapsPrepared.lean`). For X-Wing only the
ML-KEM-768 part is prepared: `XWing.prepareEkProg` samples `Â` from the `ρ` in `pk`, and
`XWing.encapsPreparedProg` runs X-Wing's encapsulation with it (`KemImpl/XWingEncapsPrepared.lean`).
`progMLKEMEncPrepared p` and `progXWingEncPrepared` are the `DetKEM`s whose encapsulation runs the
two in turn, and `KemImpl.Correct.mlkem_encaps_prepared_refines` and
`KemImpl.Correct.xwing_encaps_prepared_refines` (`KemImpl/Correct/EncapsPrepared.lean`) say that
they refine `MLKEM.det p` and `XWing.det` on the same domains, with no other condition; they rest
on Lean's three standard axioms. No store of the prepared encapsulation writes an array of the
prepared key (`mlkem512_encaps_prepared_keeps` and the others), and
`mlkem_encaps_many_prepared_refines` and `xwing_encaps_many_prepared_refines` state that
encapsulating several times in turn with one prepared key (`encapsManyPrepared`) returns, each
time, the specification's ciphertext and shared secret. Each program has its constant-time
theorem (`mlkem768_prepare_ek_ct`, `mlkem768_encaps_prepared_ct`, `xwing_prepare_ek_ct`,
`xwing_encaps_prepared_ct` and the others), and both keep the recipient-key property of
`KemImpl/RecipientKey.lean`: the trace of `prepareEkProg` is the same for any two recipients'
keys up to the bit per entry of `Â` that encapsulation publishes (`_prepare_ek_trace`), and the
trace of `encapsPreparedProg` is the same on any two inputs (`_encaps_prepared_trace`).
`Checks/Statements.lean` pins these statements. In the Rust crate the programs are `prepare_ek`
and `encaps_prepared_derand`, and FIPS 203's modulus check on the encapsulation key runs once per
key, in `prepare_ek`, as Section 7.2 allows (`rust/README.md`, "Prepared keys").

Of the input checks, `ekCheckProg p` reads an encapsulation key of `384k + 32` bytes and
`dkCheckProg p` a decapsulation key of `768k + 96` bytes; each sets the variable `Mok`. A
program's lengths are fixed when it is built, so the type checks on the lengths are the
caller's. `mlkem_ekCheck` says that on every key of the right length `ekCheckProg` sets `Mok` to
1 if the key passes the modulus check of Section 7.2 (`checkEncapsKey`) and to 0 if not;
`mlkem_dkCheck` says the same of `dkCheckProg` and the hash check of Section 7.3,
`H(dk[384k : 768k + 32]) = dk[768k + 32 : 768k + 64]`. `mlkem_inputChecks` puts the type checks
in front (`progCheckEk`, `progCheckDk`, which compute what `implCheckEk` and `implCheckDk` of
`KemCheck/MLKEM.lean` compute on the vectors) and says the result is `checkEncapsKey` and
`checkDecapsInput` of `KemSpec/MLKEM.lean` on every input.

## What the build enforces (`Checks/`, `check.py`)

`lake build` builds two check modules besides the libraries. They add no declaration; the build
fails if one fails.

- `Checks/Axioms.lean` goes through every declaration of every module under `CT/`, `KemSpec/`
  and `KemImpl/` (`Kem.lean` imports them all) and fails if one depends on an axiom other than
  `propext`, `Classical.choice` and `Quot.sound`. The exception is `bv_decide`, whose proofs
  each add an axiom stating that a compiled certificate checker accepted them: 15 lemmas listed
  by name may use their own, and 13 listed theorems built on them may use those. The list must
  be exact. The module also fails if the kernel's checking is turned off (`debug.skipKernelTC`).
- `Checks/Statements.lean` prints the definitions of the leakage model, the definitions the
  statements use, `ct_sound`, and the statement of every constant-time theorem and every
  recipient-key theorem, and `#guard_msgs` compares each with the text in the file. A change to
  any of them fails the build until the file is regenerated, so it shows in the diff. It also
  pins the functional-correctness theorems (the three refinement theorems and the three
  input-check theorems) and the definitions they use.

The package turns `autoImplicit` off, so a misspelled name in a statement is an error rather than
a new variable the statement quantifies over.

`python3 check.py lake` checks what the build cannot: that `Kem.lean` imports every module and
`Checks/Statements.lean` pins every constant-time theorem (`--write` regenerates both), that the
policy lists in `KemImpl/RecipientKey.lean` and the table at the end of `REVIEW.md` are what the
code computes, that no Lean source uses `skipKernelTC`, `implemented_by`, `extern` or `unsafe`
(the vector checks run compiled code, and these would let it differ from the definitions the
theorems are about), and that the latest records in `bench/results` passed and ran on the current
sources. The layout of these checks follows the `formal/` directory of leanSPHINCS.

## Checks (`KemCheck/`, `vectors/`)

- `vectors/gen_keccak.py` writes SHA-3 and SHAKE vectors from Python's `hashlib`.
- `vectors/gen_kem.sh` builds liboqs's reference code for every KEM covered. It checks liboqs
  against the NIST KAT digests liboqs ships, then runs `vectors/kemvec.c`. That harness
  replaces liboqs's random number generator with SHAKE256 of a fixed label and records every
  request, so a specification can replay key generation and encapsulation byte for byte. Each vector
  also holds a ciphertext with its last byte flipped and the key decapsulation returns for it,
  to test implicit rejection.

```bash
cd spec/kem
python3 vectors/gen_keccak.py vectors/keccak.json
lake build check-keccak && .lake/build/bin/check-keccak vectors/keccak.json
./vectors/gen_kem.sh <liboqs-0.16.0 source> <work dir>
```

Each family has an executable `check-<family>` that takes the vector directory and prints a
PASS or FAIL line for each check.

```bash
lake build emit-c && .lake/build/bin/emit-c <dir>
./ctc/run.sh <dir>/barrier
./ctc/run.sh <dir>/plain --report
./ctc/sanitize.sh <dir>/plain
```

prints the registered programs as C, twice (see "C and memcheck" below), runs the compiler
and memcheck checks above, and runs the plain printing under AddressSanitizer and
UndefinedBehaviorSanitizer (clang needs its runtime, `libclang-rt-18-dev` on Ubuntu).

`check-recipient` asks whether each encapsulation's trace would still pass `check` with the
receiver's public key secret (`REVIEW.md`, "Does encapsulation time depend on whom the sender
pays?"); `KemImpl/RecipientKey.lean` has the theorems for the families where it does.
`analysis/bounds.py` computes the probability that each bounded loop reaches its bound, that
ML-KEM's sampler takes its rare branch, and how much Algorithm 7 as printed tells about `ρ`.
`analysis/constants.py` checks each constant the specifications take from a document against its
derivation or the property its construction needs (`REVIEW.md`, "Constants and choices taken from
the documents").

## Status

Ten families (X25519 counts with X-Wing, and Xiphos with Kopis), each with a specification, a
constant-time implementation, a vector check and constant-time theorems for every parameter set
listed. `check-<family>` runs the specification and the constant-time program on the vectors, so
a PASS line means both reproduce them. The record,
`bench/results/2026-12-22-kem-ct-families.json`, has the counts, the commit, the inputs and the
hash of every vector file.

| Family | Written from | Parameter sets | Vectors |
|---|---|---|---|
| ML-KEM | FIPS 203 | 512, 768, 1024 | liboqs 0.16.0; NIST ACVP-Server ML-KEM keyGen and encapDecap |
| X25519 | RFC 7748 | | Python `cryptography` (OpenSSL), including high-bit and non-canonical u-coordinates |
| X-Wing | draft-connolly-cfrg-xwing-kem-06 | | the three vectors of draft-06 Appendix C |
| NTRU | NTRU round 3 specification (2020) | HPS-2048-509, HPS-2048-677, HPS-4096-821, HRSS-701 | liboqs 0.16.0 |
| sntrup761 | NTRU Prime round 3 (2020) | sntrup761 | liboqs 0.16.0 |
| Kopis | C2SP kopis v1.0.0 | 512, 768, 1024 | C2SP CCTV kopis vectors, and more from CCTV's `kopis.py` |
| Xiphos | draft ZIP "Xiphos: Diversifiable Kopis" (Zcash ZIPs PR 1499) | 512, 768, 1024 | made here from the draft's pseudocode over `kopis.py`; no reference implementation exists |
| CSIDH | Castryck et al., Asiacrypt 2018 | CSIDH-512, CSIDH-1024 | the authors' reference implementation, version 20261201 |
| FrodoKEM | draft-longa-cfrg-frodokem, revision 04 | 640, 976, 1344 with AES and SHAKE; eFrodoKEM-640 | liboqs 0.16.0 |
| HQC | HQC specification of 22/08/2025 | HQC-1, HQC-3, HQC-5 | liboqs 0.16.0 |
| Classic McEliece | round-4 specification (2022) | 348864, 348864f, 460896 | liboqs 0.16.0 |
| BIKE | round 4, version 5.1 | L1, L3, L5 | liboqs 0.16.0 |

SHA-512 (FIPS 180-4, for sntrup761) is checked against Python's `hashlib`.

### What each program publishes

Most programs have no `declassify`, or declassify only public values, and their theorem is
`ConstantTime`: the trace depends on the public inputs only. The others publish a value on
purpose. Their theorem is `ct_sound`'s weaker form, and the argument that the published value is
harmless is in the file, not in Lean.

| Program | Published | Why it is harmless |
|---|---|---|
| ML-KEM key generation; X-Wing key generation, decapsulation | per entry of `Â`, whether five SHAKE128 blocks gave fewer than 256 coefficients; only then, the further candidates' accept bits | the bit is set with probability 2^-261.24 per entry |
| sntrup761 key generation | one bit per candidate `g`: whether it was invertible in R/3 | a rejected candidate is discarded; the reference publishes the same bit |
| FrodoKEM-AES key generation | `seedA`, 16 bytes | it is part of the public key |
| HQC key generation, decapsulation | `dn`, a batch flag of the fixed-weight sampler | see `KemImpl/HQC/Theorems.lean` |
| Classic McEliece key generation, encapsulation | the success bit of each attempt | failed attempts are discarded and the next one uses fresh bytes |
| CSIDH action | `kz`: whether this round's kernel point is the point at infinity | a heuristic argument from the constant-time CSIDH papers, not a proof |

### Variable-time multipliers

`check-mulvar` runs the checker on one parameter set of each family under both leakage models.
Under `LeakModel.mulVar`, which treats multiplication as variable time, it accepts SHAKE256,
SHA-512, ML-KEM's two input checks, and all of HQC and Classic McEliece. It rejects ML-KEM key
generation, encapsulation and decapsulation, X25519, X-Wing, NTRU, sntrup761, Kopis, Xiphos,
CSIDH, FrodoKEM and BIKE: they multiply secret values. On a core whose multiplier exits early,
those programs are not covered by any theorem here. `check-mulvar --review` prints, for the
same programs, the arrays each takes as public input and the variables it declassifies (the
table in `REVIEW.md`).

### C and memcheck

`emit-c` prints, besides the Keccak programs and the two negative controls, key generation,
encapsulation and decapsulation for one parameter set of each KEM (ML-KEM-768, X-Wing,
NTRU-HPS-2048-509, sntrup761, Kopis-768, FrodoKEM-640-SHAKE, HQC-1, Classic-McEliece-348864,
BIKE-L1), X25519, and CSIDH-512 key generation. Inputs are fixed pseudorandom bytes;
encapsulation takes the public key that key generation printed, and decapsulation the ciphertext
that encapsulation printed. `emit-c` checks that decapsulation returns the encapsulated key.
An input array is marked secret for memcheck unless the program's policy declares it public. A
`declassify` is printed as the assignment followed by a request that marks the variable defined.

Each program is printed twice:

- `plain/`: statement for statement, as above.
- `barrier/`: the same, with every variable read and every computed value passed through an
  empty assembly statement that the compiler must assume changes the value (`ct_vb`). The
  compiler then cannot use what it would otherwise infer about a value, such as that a mask is 0
  or all ones.

The plain printing is not safe to compile. Under memcheck, with secrets undefined, the plain
builds of eight of the nine KEMs are reported with clang, and BIKE and HQC also with gcc;
FrodoKEM, X25519 and CSIDH are not. In the cases whose machine code was read:

- ML-KEM-768 decapsulation, clang -O2: the final copy `ss ^ (m & (K ^ ss))`, which picks the
  real or the rejection key, becomes a `cmove` that picks one of the two buffers' addresses, and
  a load from it. The address read depends on whether the ciphertext was valid. This is the
  compiler behavior reported for the Kyber reference implementation in 2024 ("Clangover").
  X-Wing, NTRU and Kopis decapsulation get the same kind of report under clang -O2.
- sntrup761 decapsulation, clang: the same pointer `cmove`, and conditional jumps on secret
  signs.
- Classic McEliece decapsulation, clang: conditional jumps on secret bits.
- BIKE, clang: the same pointer `cmove`.
- HQC with gcc, and BIKE with gcc -O3: loops vectorized into shifts by a secret amount
  (`psllq %xmm, %xmm`). Memcheck reports a vector shift by an undefined amount; the model, like
  x86, treats shifts as constant time, so these reports are not leaks.
- HQC key generation and decapsulation with gcc: the fixed-weight sampler's inner loop over
  `rt` in `[0, 66)`, which compares `rt` with the secret count `ny`. gcc counts it with
  `rt - ny`, from `-ny` to `66 - ny`, and addresses `sy` from `sy + 8·ny`. The addresses read
  and the number of iterations are those of the C, but memcheck sees them computed from `ny`
  and reports one address and one loop test. Not a leak; the barrier printing stops gcc from
  doing this.

The record lists every report (`memcheck_reports`), with the kind and count of memcheck errors.
The barrier printing must pass: the record's check fails on any memcheck report there.

### Rust

`emit-rust` prints ML-KEM-512, ML-KEM-768, ML-KEM-1024 and X-Wing (key generation, the key
checks, encapsulation, decapsulation, and both on a prepared key) and the sampler as Rust
in `rust/src/gen/`, with a value
barrier on every operation on a value computed from a secret input, the receiver's key and the
ciphertext included, and `check.py` fails if those files are stale. `rust/` is the crate around
them, which the wallet's suites `0x01` and `0x03` run. `rust/record.py` runs its tests: against the
interpreter, the vectors and libcrux, under memcheck with two controls, and built for
WebAssembly (`rust/README.md`). `--features plain` compiles a copy without the barriers, to
compare: memcheck then reports conditional jumps on ρ in SampleNTT's compaction step and, in
decapsulation, loads from an address that depends on whether the ciphertext re-encrypts, and the
barriers cost at most 7 percent of the time (`bench/results/2026-12-22-kem-ct-rust-2.json`, at
`8ac068f`).

### Gaps

- Functional correctness is proved for ML-KEM and X-Wing (see above), on the domain where
  SampleNTT finishes within the blocks the programs read, for ML-KEM's input checks on every
  input, and for FrodoKEM with SHAKE on every input. It is not proved for the printed C and Rust.
  FrodoKEM with AES and the other families are tested on vectors;
  for them what is proved is arithmetic: the word-level operations each family builds on agree
  with the integer operations of the specification (modular reduction, compression, field
  multiplication, carries, masks).
  These lemmas are in `KemImpl/MLKEM/Arith.lean`,
  `KemImpl/NTRU/Lemmas.lean`, `KemImpl/Kopis/Proofs.lean`,
  `KemImpl/X25519/{Proofs,MulProof,SqProof}.lean`, `KemImpl/Isogeny/Fp.lean`,
  `KemImpl/Frodo/Proofs.lean`, `KemImpl/HQC/Theorems.lean`, `KemImpl/McEliece/GF.lean` and
  `KemImpl/BIKE/Proofs.lean`.
- Axioms. Several of those lemma files use `bv_decide`, which adds a native-computation
  axiom to the lemmas that call it. `inventory.py` lists each theorem's axioms, and the record
  keeps the list.
- Classic McEliece covers three of the parameter sets; the larger ones are not
  implemented.
- Xiphos has only vectors made here, so its check compares two transcriptions of one draft.
- CSIDH is a group action for key exchange, not a KEM. The MIKE KEM built on it is not
  implemented.
- One binary, one input. The C and memcheck check covers one parameter set per family on
  one input, compiled on one machine. So does the sanitizer check: the language returns 0 for a
  load outside an array, and only the sanitizers see such a load in the C, on those inputs.
- The receiver's key. Encapsulation policies take the receiver's public key as public.
  FrodoKEM-AES encapsulation depends on it (`check-recipient`, run on FrodoKEM-640-AES; the
  other parameter sets share its code). The other 28 encapsulation programs provably do not,
  ML-KEM and X-Wing up to a bit set with probability 2^-261.24 per matrix entry (below 2^-257 for
  some entry of a key), and neither does ML-KEM's encapsulation key check, the sender's
  preparation of the key (up to the same bit) or the encapsulation on the prepared key
  (`KemImpl/RecipientKey.lean`).
