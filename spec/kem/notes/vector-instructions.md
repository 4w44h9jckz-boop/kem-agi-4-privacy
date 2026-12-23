# Vector instructions for the constant-time programs (PLAN 16.7)

## TLDR;

In this note we design vector instructions for the programs of `spec/kem` (PLAN 16.7): where
they would pay, how the language, the checker, the printers and the emitters would carry them,
what the soundness and correctness proofs need, and the order to build it in. Nothing here is
built. The numbers are from the records named, or arithmetic on them. The facts about compilers,
models and vendor lists were checked on 2026-12-23 ("What was checked"); what was not is marked
unverified.

We TL;DR:
- sampling `Â` is 73 percent of ML-KEM-768's encapsulation instructions and 78 percent of
  ML-KEM-1024's, and every entry of `Â` runs the same instructions on its own data; X25519 is 35
  percent of X-Wing's encapsulation, in two calls that do not depend on each other
- run n instances of one checked program in lockstep, one instance per lane ("batching"). A
  program that passes `check` with every per-instance input secret has one trace for all inputs,
  so the lanes never disagree on a branch or an index
- add no type to the IR. A batch is n renamed copies of one checked statement, and a new theorem,
  `batch_sound`, proves that the lockstep run gives each copy's result with one copy's trace.
  `ct_sound`, `check` and the pinned leakage model stay as they are
- use one vector shape, 4 lanes of 64 bits, with the IR's own operations lane by lane, and no
  shuffle with secret control, no gather and no masked load or store
- stage 1 computes four Keccak-f states at once, printed for Rust (AVX2) and C; stage 2 samples
  four entries of `Â` at once, which by arithmetic on the profile takes ML-KEM-768's
  encapsulation from 2.30 to 1.18 million instructions if a batch costs what one entry costs now
- the generated Rust needs no `unsafe` on rustc 1.97.0: AVX2 and NEON intrinsics are safe inside
  `#[target_feature]` functions, and a batch keeps its arrays as arrays of vectors. The vector
  barrier and the dispatch are hand-written in `src/ct.rs` and `src/lib.rs`
- the pinned ARM64 model has NEON, classified against Arm's DIT list, so a NEON emitter can be
  proved as the scalar one was; x86lean has no 256-bit shift of 64-bit lanes and no leakage
  trace, and the Wasm semantics has no `v128`
- vectors inside one instance (16 lanes of 16 bits for the NTT, as libcrux has them) come last,
  and only if the batched stages leave a large gap

## Where vectors would pay

Millions of instructions per call of the default build (value barriers), from
`bench/results/2026-12-23-kem-ct-profile.json` (commit `e49eff1`, rustc 1.97.0,
valgrind-3.22.0; `rust/README.md`, "Where the time goes"). `Â` is the sum of the record's three
sections for it (compaction, SHAKE128, candidates).

| | kem-ct | `Â` | share | X25519 | share | libcrux |
|---|---:|---:|---:|---:|---:|---:|
| ML-KEM-512 keygen | 1.13 | 0.74 | 66.0% | | | 0.16 |
| ML-KEM-512 encaps | 1.20 | 0.74 | 62.2% | | | 0.15 |
| ML-KEM-512 decaps | 1.38 | 0.74 | 53.9% | | | 0.16 |
| ML-KEM-768 keygen | 2.20 | 1.68 | 76.6% | | | 0.21 |
| ML-KEM-768 encaps | 2.30 | 1.69 | 73.2% | | | 0.21 |
| ML-KEM-768 decaps | 2.56 | 1.68 | 65.8% | | | 0.22 |
| ML-KEM-1024 keygen | 3.69 | 2.99 | 81.0% | | | 0.29 |
| ML-KEM-1024 encaps | 3.81 | 2.99 | 78.5% | | | 0.31 |
| ML-KEM-1024 decaps | 4.13 | 2.98 | 72.2% | | | 0.33 |
| X-Wing keygen | 2.83 | 1.68 | 59.3% | 0.62 | 21.9% | 0.74 |
| X-Wing encaps | 3.55 | 1.68 | 47.3% | 1.24 | 35.0% | 1.27 |
| X-Wing decaps | 5.89 | 3.36 | 57.0% | 1.24 | 21.1% | 1.50 |

In ML-KEM-768's encapsulation the rest is G, H and J (0.17), the NTT and its inverse (0.19), the
noise (0.04) and the products (0.03). Note that libcrux's counts are of its AVX2 code (the record
lists `generate_keypair_avx2` and `encapsulate_avx2` among the functions that ran), which is why
ML-KEM's instruction ratio is 1.5 to 2.0 times its time ratio (`rust/README.md`). In time,
`kem-ct` takes 5.1 to 7.5 times libcrux's for ML-KEM and 2.3 to 2.9 times for X-Wing
(`bench/results/2026-12-23-kem-ct-rust.json`).

libcrux-ml-kem 0.0.12 (read in the cargo registry) holds 16 coefficients of 16 bits per AVX2
vector and reduces with `mm256_mulhi_epi16` and `mm256_mullo_epi16`; libcrux-sha3 0.0.12 has
`avx2::x4`, four Keccak states in one set of AVX2 registers, and `neon::x2`. Its AVX2 sampler
cannot be followed here: it loads a shuffle from a table at an index made from the acceptance
mask (`src/vector/avx2/sampling.rs:54`) and writes at the running count (line 74), so its memory
addresses depend on `ρ`, which `KemImpl/RecipientKey.lean` rules out for this repository.

Which programs run the same trace on several sets of data, i.e. can be batched:
- the `k²` entries of `Â`. Each entry runs `xofAbsorbS`, five `xofBlockS`, the candidate slots
  and 10 compaction rounds (`KemImpl/MLKEM/Sample.lean`), with every index a function of loop
  counters. With `ρ` secret (`genMatrixPubKey`) the only public names besides the counters are
  the entry's offset `o` and what the rare branch declassifies. An entry costs 0.186 to 0.187
  million instructions (the `Â` sections of ML-KEM-768's encapsulation over its 9 entries, and
  of ML-KEM-512's over its 4)
- Keccak-f on several states: the XOF's, one per entry, and the PRF's SHAKE256 calls in
  `prfCbdS`, one per noise polynomial (2k in key generation, 2k + 1 in encryption)
- the NTT and its inverse across polynomials (`forR i 0 (cst k) (nttS … (polyAt Y (v i)))`
  in `KemImpl/MLKEM/KPKE.lean`), and the products across the rows of `Â`
- X-Wing's two X25519 calls in encapsulation (`Xe_` and `Xs_`, `KemImpl/XWing.lean:75–76`) and
  the two in decapsulation (the base multiplication in `expandS`, and `Xd_`): each pair shares
  the scalar and differs in the point, and `x25519_ct` makes only counters public

Which are parallel only inside one instance, and need vector loads of neighboring cells:
- the butterflies of one NTT layer, 128 independent ones, which is what libcrux vectorizes
- the slot updates of one compaction round: slot `s` reads `s` and `s + 2^r` and writes `s`, in
  ascending order, so the updates of a round read only old cells and do not depend on each other
- the limb products of an X25519 field multiplication: 256 with the 16 limbs of 16 bits this
  note was written against, 25 with the 5 limbs of 51 bits of PLAN 16.3
  (`KemImpl/X25519/Field.lean`), whose high halves come from `mulhi`, which has no vector form

Which are not parallel: G, H and J, each one sponge whose Keccak-f calls follow each other; the
255 steps of the X25519 ladder; the rare branch of SampleNTT, which declassifies and loops on its
own data; and the byte encodings, which are small (0.04 million in ML-KEM-768's encapsulation).

A serial hash can still share a multi-state call. Note 000003 of anthropics/crypto-notes (commit
`a9d52cd`, MIT or CC0, "Scheduling Keccak") gives each serial hash one state of a call and fills
the call's other states with the sampler's streams. For ML-KEM-768's encapsulation the 27
permutations of the matrix fill the three spare states of the nine four-state calls H(ek) needs,
and on x86-64 that note measures 22 to 37 percent of the encapsulation's time from this alone
(its numbers, not re-run here). Here H(ek) is 0.17 million instructions with G and J, so the gain
is a share of those, once stage 1's four-state call exists. The schedule depends only on the
parameter set, so it is written into the program and its trace does not depend on data; under
`ρ` secret, H(ek) is over the receiver's key and is as secret as the sampler's streams beside it.
In a batch the copies differ in their inputs and in what they absorb, so this needs a call on four
states as a unit of the program (stage 1's `keccak4S`) more than four copies of one sponge.

What batching `Â` could give, by arithmetic on the record (nothing here was measured): if a batch of
four entries costs c times one entry now, ML-KEM-768's encapsulation becomes 0.62 + 0.56c million
instructions (nine entries in three batches, or two batches and one entry alone), i.e. 1.18
million at c = 1; ML-KEM-1024's becomes 0.82 + 0.75c (1.57 at c = 1, sixteen entries in four
batches); ML-KEM-512's 0.45 + 0.19c (0.64). X-Wing's encapsulation would go from 3.55 to 2.43 at
c = 1; batching its two X25519 calls in two lanes would remove at most another 0.62 million, and
depends on PLAN 16.3 ("Risks and open questions"). Even at c = 1 ML-KEM-768 stays at about 5.6
times libcrux's instructions, so batching adds to items 3 to 5 of the list in `rust/README.md`
("Where the time goes").

## Batching

Let `t` be a statement that passes `check lk p t` and declassifies only public expressions
(`t.declassPub p`, `CT/Check.lean:415`). `ct_sound_declassPub` (`CT/Check.lean:477`) says that
two runs from states that agree on `p`'s public names have equal traces and end agreeing on them.
Thus n runs from such states agree, at every step, on every branch, loop bound, index and public
value, and differ only in secret names. A machine can run them in lockstep: one scalar per public
name, one n-lane vector per secret name, one vector cell per index of a secret array.

The proposal is a new file, `CT/Batch.lean`, with a batched semantics and its theorem (a sketch;
the names are fixed in stage 1):

```lean
structure BState (n : Nat) where
  pub  : State                 -- the public names, once
  lane : Fin (n + 1) → State   -- the secret names, per lane

def execB (lk : LeakModel) (p : Policy) : Stmt → BState n → BState n × List Obs

theorem batch_sound (lk : LeakModel) (p : Policy) (t : Stmt)
    (hc : check lk p t = true) (hd : t.declassPub p = true)
    (σ : Fin (n + 1) → State) (hσ : ∀ l, LowEq p (σ 0) (σ l)) :
    (execB lk p t (pack p σ)).2 = (exec lk t (σ 0)).2 ∧
    ∀ l, unpack p (execB lk p t (pack p σ)).1 l = (exec lk t (σ l)).1
```

`execB` evaluates an expression once when `expPub` holds and lane by lane otherwise; a load from
a public array is one load, from a secret array one vector load at the public index; branches,
loop bounds and `declassify` are evaluated once. Its trace is a single trace. The proof is an
induction on the statement along `ct_sound_declassPub`, with `evalE_pub` (`CT/Check.lean:69`)
for the expressions computed once. `ct_sound`, `check`, `LeakModel` and `Checks/Statements.lean`
do not change.

A batch is written in the IR as n copies of one statement under renamings with disjoint images,
in sequence, e.g. `block [xofBlockS "h0" "S0" "C0", xofBlockS "h1" "S1" "C1", …]`. Thus every
existing tool reads it as an ordinary program: `check` proves its constant-time theorem, `run`
and the correctness proofs see n scalar computations, and a printer without vector support
prints it as today. A printer with vector support recognizes it with a decidable test,
`isBatch`, and prints it through `execB`. Two lemmas join the two readings:
- a renaming lemma: `exec` of a renamed statement is the renamed `exec`, by induction on the
  statement
- `batch_seq`: when `isBatch` accepts the copies and the copies' public inputs are equal, the run
  of the copies, read at copy l's names, is lane l of `execB` of the first copy, and the copies'
  trace is n repetitions of lane 0's. The copies write disjoint names, so the frame lemmas of
  `CT/Logic.lean` (`run_get_of_not_mem`, `run_cell_of_not_mem`, on `Stmt.wv` and `Stmt.wa`) carry
  each copy past the others

The policy the printer already computes for barriers (`strict` in `CT/EmitRust.lean`: every
parameter array secret, the rest inferred by `CT/Infer.lean`) gives the split between scalars and
vectors. A round-constant table that each copy writes is public and becomes one scalar table.

A loop over the lanes would keep the IR text short, but each secret variable would have to become
an array cell, and the printer would have to show the iterations independent. We prefer the
copies, at the cost of n times the text in `check`'s kernel run, which each stage records.

Two things cannot be inside a batch, and stay in scalar code around it:
- a `declassify` of a secret value, here SampleNTT's rare branch: the lanes would publish
  different values and their traces would part
- a public input that differs between lanes, here an entry's offset `o` and the bytes `i` and
  `j` appended to `ρ`. The bytes become per-lane secret inputs; the stores at `o + s` move out of
  the batch, which leaves its slots in a per-lane array for scalar code to copy

## The language

Options:
- A. Batching as above. No new syntax or semantics in `CT/Lang.lean`; a vector is the n lanes of
  one secret name, and a public name meets it as a broadcast. Lanes become scalars again only at
  a batch's edges, in scalar code
- B. Vector statements as Lean functions that build scalar statements, e.g. a vector assignment
  that expands to n assignments on `x0 … x3`, a vector load that expands to n loads of
  neighboring cells, and a constant permute that expands to n copies. The IR does not change, so
  `ct_sound` applies to the expansion and secrecy is tracked per lane. The printer recognizes the
  expansions as it recognizes batches. B reaches inside one instance, which A does not
- C. First-class vectors: a type of lanes in `Exp` and `Stmt`, new constructors and a new leakage
  case for each. Every induction on statements changes: `CT/Check.lean`, `CT/Logic.lean`,
  `CT/Infer.lean`, both printers, `KemCheck/MulVar.lean`, and the simulations of `spec/a64` and
  `spec/wasm`. The pinned statements of the leakage model change, which reopens item 1 of
  `REVIEW.md`

We recommend A for stages 1 to 5, B if stage 6 is needed, and C not at all.

The vector shape is 4 lanes of 64 bits. Every IR value is a `UInt64` and every operation is
defined on 64-bit words, so a lane computes what the scalar program computes and no lemma about
narrower words is needed. AVX2 registers hold 4 such lanes; NEON and `simd128` registers hold 2,
so a 4-lane vector is two registers there. One batch width for all targets keeps one set of
programs and theorems; `batch_sound` holds for any n, so two-lane batches (two X25519 calls) use
the same theorem.

How the IR's operations map, lane by lane. The AVX2 and NEON names were checked against
Intel's list and the ARM64 model ("What was checked"); what the instructions do, e.g. with the
shift counts below, is from the vendors' manuals and was not re-read here, and neither was the
`simd128` column (unverified).

| IR | AVX2 | NEON (A64) | `simd128` |
|---|---|---|---|
| `add`, `sub` | `vpaddq`, `vpsubq` | `ADD`, `SUB` `.2D` | `i64x2.add`, `sub` |
| `and`, `or`, `xor` | `vpand`, `vpor`, `vpxor` | `AND`, `ORR`, `EOR` | `v128.and`, `or`, `xor` |
| `not`; `~~~a &&& b` | `vpxor` with ones; `vpandn` | `NOT`; `BIC` | `v128.not`; `andnot` |
| `shl`, `shr`, one count | `vpsllq`, `vpsrlq` | `SHL`, `USHR`; `USHL` | `i64x2.shl`, `shr_u` |
| `shl`, `shr`, count per lane | `vpsllvq`, `vpsrlvq` | `USHL` | none |
| `sar` | none (`vpsraq` is AVX-512) | `SSHR`, `SSHL` | `i64x2.shr_s` |
| `mul` | none (`vpmullq` is AVX-512) | none for `.2D` | `i64x2.mul` |
| `mul`, both below 2^32 | `vpmuludq` | `XTN`, `UMULL` | a shuffle, `i64x2.extmul_low_i32x4_u` |
| `mulhi` | none | none | none |
| `div`, `mod` | none | none | none |
| a cell, public index | `vmovdqu` | `LDR`/`STR Q`, two per vector | `v128.load`, `v128.store` |

Gaps the printer fills:
- `sar` on AVX2: `(x + 2^63) >>> k − 2^(63 − k)` in three instructions, or `vpcmpgtq` against
  zero when `k = 63`, which is `csubqE`'s case (`KemImpl/MLKEM/Arith.lean`)
- the shift count. The IR's shifts take the count mod 64, as `UInt64` does; `vpsllq` with a count
  of 64 or more gives 0, and `USHL` reads a signed byte. The printer masks a count to 6 bits
  unless it is a constant below 64. Whether `i64x2.shl` takes its count mod 64 is from the
  specification's text and was not run (unverified)
- `mul` of operands below 2^32: the NTT's products are below q², and Barrett's `x · M` has
  `x < 2^28` and `M = 330282857 < 2^29` (`divqE`), so both fit `vpmuludq`. The printer cannot know
  the bounds. Stage 3 decides between a pattern the programs write, `(a &&& 0xFFFFFFFF) * (b &&&
  0xFFFFFFFF)`, whose semantics is the IR's and whose masks need a lemma on each operand's range,
  and a new operation, which is option C. We recommend the pattern
- `mulhi` has no vector form on any of the three, so a program with `mulhi` on secret values is
  not batched

Shuffles, permutes and transposes are not needed by batching, whose lanes never exchange data.
They are needed inside one instance (option B), with constant control only.

## The leakage semantics and the checker

What a vector instruction leaks, as the repository's models and the vendors' lists put it:
- a load or store of a whole vector: its address and width, as the ARM64 model records for every
  access (`spec/a64/README.md`, "The model"). In a batch the address is the array's base plus 32
  times a public index, so it is a function of the scalar trace's index
- lane-wise arithmetic, logic and shifts: nothing, for the instructions on Intel's DOIT list and
  in Arm's DIT set ("What was checked"). Both are vendor statements; Intel's page says its list
  says nothing about power, thermal or frequency channels
- shuffles with constant control (`VPSHUFD`, `VPERMQ`, `VPUNPCKLQDQ`; `ZIP`, `UZP`, `TRN`, `EXT`):
  nothing beyond the instruction, by the same lists
- shuffles whose control is data (`VPSHUFB`, `VPERMD`, `TBL`): on the lists, so their timing is
  data-independent by the vendors' statements, but they look up a table at a secret index inside
  a register. The IR has no such construct, and we do not add one
- gathers (`VPGATHERDQ`, `VPGATHERQQ`) and masked loads and stores (`VPMASKMOVQ`, `MASKMOVDQU`):
  not on Intel's list, and their addresses come from a vector. No printer or emitter writes them

Secrecy is per name of the scalar program under A: all lanes of a name share its label, and
since every lane runs the checked program from states that agree on the public names, `check`'s
verdict on the program is the verdict on each lane. Under B secrecy is per lane, since each lane
is its own scalar name. Under C the simple rule is per vector (a vector is public when all its
lanes are, and a lane taken from a secret vector is secret), which is coarser than B.

The leak models apply lane by lane. `LeakModel.std` makes `div` and `mod` variable time and
`check` makes their operands public, so in a batch every division is uniform and computed once,
as a scalar; no vector division arises. Under `LeakModel.mulVar` a multiplication of a secret
value is refused as today. Under `std` the vector multiplications used (`vpmuludq`, `UMULL`,
`i64x2.mul`) rest on the same kind of vendor statement as the scalar `mul`; `vpmuludq` is on
Intel's list and `UMULL` in Arm's set, and `simd128` has no such list.

What changes in the soundness proof: under A nothing in `ct_sound`; the new theorems are
`batch_sound`, the renaming lemma and `batch_seq`, and the batch program's constant-time theorem
comes from `check` as every other one does. The machine-level trace does change: one vector
load replaces n scalar loads at the same index. The printers are not verified, so the memcheck
test checks that step for Rust and C, and stage 4's simulation proves it for ARM64.

## The correctness proofs

Under A a batched program is still a program of `CT/Lang.lean`, and its correctness proof stays
in the scalar `run` semantics. The building blocks' lemmas are stated for any prefix, e.g.
`run_xofBlockS pfx S outA` (`KemImpl/Correct/Xof.lean:153`), `run_permuteS q T`
(`KemImpl/Correct/SpongeLanes.lean:74`) and `run_keccakF pfx S`
(`KemImpl/Correct/Keccak.lean:294`), so n copies are proved by applying the lemma n times and
framing each copy past the others with `CT/Logic.lean`. No proof is about `execB`.

The programs that change are proved against the current ones, which `mlkem_refines` and
`xwing_refines` already prove correct: a proof that the new program refines `progMLKEM p` or
`progXWing` on the same domain gives, with `RefinesOn.trans` (`KemSpec/Refine.lean`), that it
refines the specification (`rust/README.md`, "Where the time goes"). For SampleNTT, the current
program reuses one set of scratch arrays (`S`, `C`, `W`) for every entry, and the batched one has
one per lane. Each entry overwrites its scratch before reading it (`xofAbsorbS` zeroes `S`, the
slots write every cell of `W`), so an entry's result depends only on `ρ`, `i` and `j`, and the
lemmas `run_entry` (`KemImpl/Correct/GenMatrix.lean:1929`) is built from, among them
`run_xofAbsorbS`, `run_slots`, `run_comp` and `run_rare`, apply to each lane at its own prefix.
The constant-time and recipient-key theorems are proved again by `check`, and
`check-recipient`'s two-input trace comparison runs again.

## The printers

Checked on rustc 1.97.0 with small files compiled outside the repository ("What was checked"):
- inside a function with `#[target_feature(enable = "avx2")]`, the AVX2 intrinsics a batch needs
  compile without `unsafe`, among them `_mm256_xor_si256`, `_mm256_andnot_si256`,
  `_mm256_slli_epi64`, `_mm256_sllv_epi64`, `_mm256_mul_epu32`, `_mm256_set_epi64x` and
  `_mm256_extract_epi64`; so do arrays of vectors (`[__m256i; 25]`) indexed as `a[i]`, and calls
  between functions with the same attribute
- calling such a function from one without the attribute needs `unsafe` (E0133), with
  `-C target-feature=+avx2` too; rustc's note says that enabling the feature in the build
  configuration does not remove the requirement
- loads and stores through pointers (`_mm256_loadu_si256`, `vld1q_u64`, `v128_load`) need
  `unsafe`
- `#[inline(always)]` cannot be combined with `#[target_feature]`; `#[inline]` can
- NEON intrinsics need `#[target_feature(enable = "neon")]` to be safe, although NEON is part of
  the aarch64 targets; `simd128` intrinsics compiled without `unsafe` for `wasm32-wasip1`
- `std::simd` is unstable on 1.97.0 (E0658, `portable_simd`) and compiles on
  nightly-2026-06-01

Thus the generated Rust stays free of `unsafe`:
- each batch is one generated function with `#[target_feature(enable = "avx2")]`, secret scalars
  as `__m256i`, secret arrays as `[__m256i; n]` on the stack (as PLAN 16.2 put the scalar ones),
  public names as `u64`, and indices through `ix()` and bounds checks as today
- the edges convert with `_mm256_set_epi64x` and four `_mm256_extract_epi64`, both safe; what they
  cost is read from the assembly in stage 1
- `src/ct.rs` gets `vbv`, the vector barrier: an empty `asm!` with `inout(ymm_reg)` and the
  options of `vb`, in a function with the AVX2 attribute and `#[inline]`. The compiler keeps it:
  `x ^ vbv(x)` was not folded to zero. The printer puts it where it puts `vb` today, on every
  operation on a secret value and every load from a secret array, i.e. one barrier per four
  lanes. Whether rustc inlines it everywhere is read from the assembly in stage 1
- `src/lib.rs` dispatches: `is_x86_feature_detected!("avx2")`, then the batch in an `unsafe`
  block with a SAFETY comment, else the scalar functions, which stay as they are. This and the
  barrier are the only new `unsafe`, both hand-written
- on aarch64 the same with `vreg` and the NEON attribute; NEON needs no detection there, but the
  call still needs `unsafe`. The SHA-3 instructions (`EOR3`, `BCAX`, `RAX1`, `XAR`) are optional
  (FEAT_SHA3) and would need `is_aarch64_feature_detected!("sha3")`; whether their intrinsics are
  stable on 1.97.0 was not checked
- on wasm32 the choice is made per build (`-C target-feature=+simd128`), since Wasm has no
  detection; the barrier there is `black_box` on each lane or on the vector, which the README
  already calls best effort, and the repository makes no constant-time claim on Wasm
- `std::simd` would give one source for all targets, but it needs nightly while the crate builds
  on stable, and its lowering is the compiler's choice. We do not use it

The `plain` feature prints the batches without `vbv`, as it does the scalar code, so the barrier
cost stays measurable ("Without the barriers"). `check.py` compares the new generated files with
the printer's output as it does the others, and `scripts/optimize.py` cannot be used for these
stages, since they change the programs, `src/ct.rs` and `src/lib.rs`, which it freezes.

The C printer prints a batch as a function with `__attribute__((target("avx2")))` on `__m256i`
values from `<immintrin.h>`, loads and stores with `_mm256_loadu_si256` and `_mm256_storeu_si256`,
and the barrier `static inline __m256i ct_vbv(__m256i x) { __asm__("" : "+x"(x)); return x; }`.
gcc 13.3.0 and clang 18.1.3 at `-O2` keep it (`x ^ ct_vbv(x)` was not folded); the NEON form,
with the constraint `"+w"`, compiles with clang 18.1.3 for `aarch64-linux-gnu` and keeps the
`asm` (compiled only). `ctc/time.py` builds with `-mavx2`; selection at run time
(`__builtin_cpu_supports`) was not checked. Memcheck follows AVX2: a gcc `-O2` program with
`vpsllq`, `vpsrlq`, `vpandn`, `vpxor` and `vmovdqu` on a state marked undefined was not reported,
and its control, a branch on the result, was. valgrind-3.22.0 reports AVX2 through CPUID:
libcrux-ml-kem 0.0.12 picks its AVX2 code at run time (`libcrux_platform::simd256_support()`),
and that code ran under callgrind in the profile record.

## The emitters and their proofs

ARM64. The pinned model (google-deepmind/code-verification at `d0650dd`, `spec/a64/model.lock.json`)
has 32 vector registers of 128 bits and the AdvSIMD integer instructions a batch needs: `ADD` and
`SUB` on `.2D`, `AND`, `BIC`, `ORR`, `EOR`, `BSL`, `CMGT`, `USHL` and `SSHL`, shifts by immediate
(`SHL`, `USHR`, `SSHR`, `SLI`, `SRI`), `NOT`, `NEG`, `XTN`, `UMULL` and `SMULL`, the permutes `ZIP`,
`UZP`, `TRN`, `EXT` and `TBL`, the loads and stores `LDR`/`STR Q`, `LDP`/`STP`, `LD1`–`LD4` and
`ST1`–`ST4`, and the SHA-3 instructions `EOR3`, `BCAX`, `RAX1` and `XAR`. Its `isDitCovered`
(`Arm64/Trusted/Linux/Effects.lean`, which cites Arm's `ISA_A64_xml_A_profile-2026-06`) marks the
non-saturating integer ones, the loads and stores, `TBL`, `UMULL`, `SMULL` and the SHA-3 ones as
DIT-covered, the saturating ones as not, and vector floating point as variable time. The emitter
would need:
- vector slots of 16 bytes in the context block and an allocation of `Q` registers beside
  `x1`–`x15`
- the new instruction forms in `A64/Encode.lean`, with `decode_enc` for each, and one lemma per
  form in `A64/Proof/Machine.lean`
- the simulation of `A64/Proof/Sim.lean` from `run` to `execB`, relating lane l of a secret name
  to lane l of its slot or register; `emit_trace` for batches then follows from `batch_sound`'s
  trace equation, and the two-run structure of the current proof carries over
- `emitWith`'s check that every instruction is DIT-covered, unchanged

x86-64. x86lean (bitminetech/x86lean at `34cb6ab`, `spec/x86/model.lock.json`) has SSE on XMM
registers (`PADDQ`, `PXOR`, `PAND`, `PANDN`, `POR`, `PSLLQ` and `PSRLQ` by immediate, `PMULUDQ`,
`PMULDQ`, `PSHUFD`, `PSHUFB`, `MOVDQU`) and VEX forms: 256-bit packed add, subtract and logic
(`vexbin256`), 256-bit loads and stores, `VPSRAW` and `VPSRAD`, `VPBROADCASTD`, `VINSERTI128`
and `VEXTRACTI128`. We found no 256-bit `VPSLLQ` or `VPSRLQ` and no `VPERMQ`, and its notes say
there is no `PSRAQ` outside AVX-512. The model has no leakage trace and the scalar emitter has no
proof yet (`spec/x86/README.md`), and `isDoitData` (`X64/Emit.lean:355`) lists scalar
instructions only. Thus AVX2 code reaches users through the Rust and C printers. Note that the
model's SSE subset covers a two-lane batch of the operations Keccak needs, which is the smaller
step once the scalar proof exists.

Wasm. The semantics has `i32` and `i64` only (`spec/wasm/README.md`, "The semantics"), and
`Wasm/Binary.lean` classifies the `0xFD` prefix, the vector instructions, as outside the subset.
`spectest.lock.json` pins 33 files of WebAssembly/spec at `281d7a7`, none of them SIMD; the same
commit has `test/core/simd/simd_i64x2_arith.wast`, `simd_bitwise.wast`, `simd_bit_shift.wast`,
`simd_load.wast` and `simd_i64x2_extmul_i32x4.wast` (fetched; none was run). It would take a `v128`
type, the instructions of the table with their `Wasm/Num.lean` lemmas, the trace of `v128` loads
and stores, the validator's cases, those test files in the lock, and the simulation extended as
for ARM64. The engine's compiler stays outside the proof, as for scalar Wasm.

## Staged plan

Smallest useful step first. Each stage fixes its claim, and what would show it wrong, before the
work, as `wallet/README.md` does for its scenarios, and ends with a record in `bench/results/`
and the theorems in the axiom scan.

### Stage 1: Keccak-f on four states, for Rust and C

- `CT/Batch.lean`: `execB`, `batch_sound`, the renaming lemma, `isBatch` and `batch_seq`
- `KemImpl/Keccak4.lean`: `keccak4S`, i.e. `tableS` once and `loadLanesS`, `permuteS` and
  `storeLanesS` at four prefixes on four state arrays; `keccak4S_ct` by `check` with the four
  states secret; `run_keccak4S` from `run_loadLanesS`, `run_permuteS` and `run_storeLanesS` four
  times and the frame lemmas
- `CT/EmitRust.lean` and `CT/EmitC.lean`: print a statement that `isBatch` accepts as one AVX2
  function with `vbv`, and refuse a partial match; the scalar printing does not change
- `src/ct.rs`: `vbv`; `src/lib.rs`: the dispatch, inside the crate only
- tests: the function against the Lean interpreter's run of `keccak4S`, as `cargo test` does for
  every printed function, and against `check-keccak`'s vectors; the memcheck test with the four
  states marked undefined; a timing against four calls of the scalar print, with C's in
  `ctc/time.py`

Claim: the AVX2 function returns what the interpreter returns on every tested input, memcheck
reports nothing on it, it takes at most half the time of four scalar calls in Rust and in C, the
generated files contain no `unsafe`, and `batch_sound` needs no hypothesis beyond `check`,
`declassPub` and equal public inputs.

| Would show it wrong | How it is checked |
|---|---|
| an output differs from the interpreter's or the vectors | `cargo test --release`, `check-keccak` |
| memcheck reports a jump or an address that depends on a state | the memcheck test, AVX2 path |
| the batch takes more than 0.5 times four scalar calls | 11 runs each, as `scripts/printer_ab.py` |
| `unsafe` in `src/gen/`; `isBatch` accepts copies sharing a name | `check.py`, a negative test |
| `batch_sound` needs another hypothesis, or an axiom beyond the three | the build's axiom scan |

### Stage 2: SampleNTT on four entries of `Â`

- `genMatrix4S` in `KemImpl/MLKEM/Sample.lean`: for each group of up to four entries, scalar code
  writes each entry's `ρ ‖ j ‖ i` into its lane's input; the batch runs `xofAbsorbS`, five
  `xofBlockS`, the slots and the 10 compaction rounds; scalar code copies each lane's first 256
  slots to `A` at `o` and runs the existing `declassify` and rare branch per entry. For
  ML-KEM-768's nine entries both layouts are measured: three batches with one lane idle, or two
  batches and one entry alone
- proofs: the new program refines `genMatrixS`'s callers through `RefinesOn.trans`, from the parts
  of `run_entry` at four prefixes; `mlkem_refines` and `xwing_refines` again; the constant-time
  theorems under both of the sampler's policies, the recipient-key theorems
  (`KemImpl/RecipientKey.lean`) and `Checks/Statements.lean`'s pins
- schedule: H(ek) in the spare lane of the batches, as note 000003 does ("Where vectors would
  pay"), and in decapsulation J(z || c) beside it; measured with and without
- printers: as stage 1, with shifts by a public count (`r + 16`) and `ltBit`; wired into
  ML-KEM-512, -768, -1024 and X-Wing behind the dispatch

Claim: ML-KEM-768's encapsulation takes at most 1.61 million instructions (35 percent fewer than
the 2.48 million of `bench/results/2026-12-22-kem-ct-profile-3.json`, against which the claim was
set; c ≤ 1.76 in the arithmetic above) and at most 0.75 of its current time; every output is
unchanged; memcheck reports nothing; the recipient-key property holds as before; the kernel's
build time for the changed modules is recorded and at most twice the current one.

| Would show it wrong | How it is checked |
|---|---|
| more than 1.61 million instructions for ML-KEM-768's encapsulation | `scripts/profile.py` |
| more than 0.75 of the current time | `record.py`, 11 runs, beside libcrux as a control |
| an output changes | the vectors, `cargo test --release`, the wallet's differential test |
| a memcheck report on the AVX2 path | the memcheck test |
| a recipient-key theorem fails, or the two traces differ | `lake build`, `check-recipient` |
| the build time of the changed modules more than doubles | the build log in the record |

### Stage 3: the NTT, the noise and the products across polynomials

Batch `nttS` and `invNttS` over the polynomials of a loop (2k in key generation, k and k + 1 in
encryption), `prfCbdS`'s SHAKE256 calls (through `keccakF`, on 63 variables) and `dotS` over the
rows. The polynomials sit at `i · 256` in one array, so a lane's cells are 256 words apart; the
stage either changes the layout to interleaved cells, with the proofs that use it, or transposes
at the edges, and measures both. It decides `mul32` ("The language"). Claim: at least 0.10 million
fewer instructions in ML-KEM-768's encapsulation than stage 2's record, else the stage stops at
the NTT. Wrong if the saving is smaller, or any check of stage 2 fails.

### Stage 4: an ARM64 NEON emitter, proved

Emit stages 1 to 3's batches as NEON code (two `Q` registers per 4-lane vector, or two-lane
batches), with the proof described above. Claim: `emit_correct` and `emit_trace` hold for
batches with only the three axioms, every emitted instruction is DIT-covered by the model's
`isDitCovered`, `llvm-mc` assembles the listing to the same bytes, and runs under the model end
as `execB` does. Wrong if any of these fails, or if the proof needs a hypothesis that
`emit_correct` for scalar programs does not.

### Stage 5: Wasm `simd128`

The semantics first, with the specification's SIMD tests for the instructions used added to the
lock and passing; then the emitter and its proof as in stage 4. Claim: the spec tests pass,
`emit_correct` and `emit_trace` hold for batches, and the modules return the vectors' outputs.
No constant-time claim is made on Wasm, as today.

### Stage 6: vectors inside one instance

Only if, after stages 2 and 3, ML-KEM-768's encapsulation still takes more than three times
libcrux's time in `record.py`. Option B, with 16 lanes of 16 bits for the NTT or 8 lanes of 32
bits for the compaction (a slot word fits in 32 bits: value in bits 0–11, displacement in
16–25, acceptance in 31), in a note of its own, since narrower lanes need lemmas about narrower
words.

Not planned: an AVX2 emitter under x86lean before its scalar proof and leakage trace exist; and
AVX-512. Batching X25519 waited on PLAN 16.3's choice of field representation, which is now five
limbs; it is not scheduled.

## Risks and open questions

- the vendor lists are statements by the vendors. Intel's DOIT page (ID 768547, "Updated
  2/23/2026") says its instructions "may have variable latency for reasons unrelated to the data
  values" and that the list does not make them resistant to power, thermal or frequency channels.
  Some Intel cores need `DOITM` set before the list applies (`spec/x86/README.md`); Intel's
  separate guidance on it was not read here (unverified), and neither the crate nor the printed C
  sets it, for scalar or vector code. Arm's guarantee holds with `PSTATE.DIT` set, which the
  crate does not set either. AMD's guidance was not read (unverified)
- attacks on vector units, none re-run here (all unverified): Downfall, or Gather Data Sampling
  (Moghimi, USENIX Security 2023), which leaks through gathers on some Intel cores, one more reason
  never to emit them; NetSpectre (Schwarz et al., ESORICS 2019), which used the power-up delay of
  the AVX2 unit as a channel; Hertzbleed (Wang et al., USENIX Security 2022), where frequency
  scaling makes run time depend on data through power, scalar or vector; GoFetch (Chen et al.,
  USENIX Security 2024), Apple's data memory-dependent prefetcher acting on values in memory; and
  PortSmash (Aldaya et al., IEEE S&P 2019), contention for execution ports between SMT threads
- register pressure: Keccak's 25 lanes and its temporaries exceed AVX2's 16 registers, so a batch
  spills. Within a block `xofBlockS` keeps the state in 25 lane variables, and the compiler
  decides which stay in registers; stage 1 measures which form is faster
- PLAN 16.3: X25519 is 21 to 35 percent of X-Wing's instructions. Five limbs of 51 bits need
  `mulhi`, which has no vector form; ten limbs of 25.5 bits fit `vpmuludq` and `UMULL`.
  libcrux-kem 0.0.11 reaches X25519 through libcrux-curve25519 0.0.10 and libcrux-hacl-rs 0.0.7's
  `curve25519_51` module, which by its name is 5 limbs of 51 bits; its code was not read
  (unverified). 16.3 picked five limbs, so batching X25519 needs a second representation and its
  proofs
- the recipient-key property rules out libcrux's sampler and any compaction whose addresses follow
  the accepted candidates; option B's compaction inside one entry must keep its addresses fixed
- the kernel's time: n copies multiply the text `check` evaluates; stage 2 bounds it
- `isBatch` and `execB`'s printed reading run compiled, as `check` does in `emit-rust`
  (`KemCheck/EmitRust.lean`), and the printers are not verified; the tests and memcheck cover
  Rust and C, and stage 4 proves the ARM64 path
- AVX-512 has `VPSRAQ`, `VPMULLQ`, `VPROLQ` and `VPTERNLOGQ` on the DOIT list, which would remove
  the three-instruction `sar`, the multiplication gap, and most of Keccak's rotations and χ;
  `VPCOMPRESSD` and `VPCOMPRESSQ` are not on it (`VCOMPRESSPD` and `VCOMPRESSPS` are). Its effect
  on clock frequency was not measured here (unverified)
- 4 × 64 against 8 × 32: the compaction's slot words fit in 32 bits, so 8 lanes would double its
  width at the cost of a 32-bit lane semantics (stage 6)
- Wasm engines: which ones accept `simd128`, and how they lower it, was not checked (unverified)
- the stages change programs, so the frozen-file rule of `scripts/optimize.py` does not cover
  them, and each needs a person to review its theorem statements and pins (`REVIEW.md`)

## What was checked

On 2026-12-23, on the shared machine (Intel Xeon @ 2.10GHz, with `avx2`, `bmi2` and `avx512f`):
- tools: rustc 1.97.0 (2d8144b78 2026-07-07), cargo 1.97.0, nightly-2026-06-01 (rustc
  1.98.0-nightly 14210df0e 2026-05-31), Rust's standard library for `x86_64-unknown-linux-gnu`,
  `aarch64-unknown-linux-musl` and `wasm32-wasip1`, gcc 13.3.0, clang 18.1.3, valgrind-3.22.0
- the Rust and C statements of "The printers", with files of a few lines compiled to metadata or
  assembly in a scratch directory and deleted after; nothing in the repository was built
- the ARM64 model's instructions and `isDitCovered`, in `Arm64/Trusted/ISA/SimdFp.lean`,
  `Arm64/Trusted/ISA/Syntax.lean` and `Arm64/Trusted/Linux/Effects.lean` at `d0650dd`, fetched
  and matched against `spec/a64/model.lock.json`'s hashes
- x86lean's instructions in its `X86/Syntax.lean`, `Vex.lean`, `YmmHi.lean` and `Coverage.lean`
  at `34cb6ab`, matched against `spec/x86/model.lock.json`'s hashes
- Intel's "Data Operand Independent Timing Instructions" page (ID 768547, updated 2/23/2026),
  fetched on 2026-12-23: `VPADDQ`, `VPSUBQ`, `VPAND`, `VPOR`, `VPXOR`, `VPANDN`, `VPSLLQ`,
  `VPSRLQ`, `VPSLLVQ`, `VPSRLVQ`, `VPMULUDQ`, `VPMULDQ`, `VPSHUFB`, `VPSHUFD`, `VPERMQ`, `VPERMD`,
  `VPERM2I128`, `VPBLENDD`, `VPCMPGTQ`, `VPUNPCKLQDQ`, `VPBROADCASTQ`, `VINSERTI128`,
  `VEXTRACTI128` and `VMOVDQU` are listed, and so are the SSE forms of those that have one;
  `VPGATHERDQ`, `VPGATHERQQ`, `VPMASKMOVD`, `VPMASKMOVQ`, `MASKMOVDQU`, `VPCOMPRESSD`,
  `VPCOMPRESSQ` and `VPERMB` are not
- libcrux-ml-kem 0.0.12 and libcrux-sha3 0.0.12, read in the cargo registry; libcrux-kem 0.0.11's
  path to X25519 by module names only
- WebAssembly/spec at `281d7a7`: the SIMD test files named above exist; none was run
