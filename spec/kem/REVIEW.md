# Checking the constant-time KEM implementations

## TLDR;

For each KEM family the suites draft considers, we wrote an executable specification in Lean from the standard, and a second implementation in a small language whose timing leakage Lean models, with a proof that the implementation is constant time. This note is for a reviewer: it separates what the machine has checked from what needs a person, and gives the commands to check it again.

We TL;DR:
- the checker, its soundness proof, the run of the checker on each program, and the agreement of specification and implementation with the test vectors need no review
- for ML-KEM-512, -768, -1024 and X-Wing, Lean also proves that the programs compute the specification: key generation, encapsulation and decapsulation return the specification's bytes on every input of the right lengths where SampleNTT finishes within the 1,029 SHAKE128 blocks the programs read per matrix entry (`KemImpl/Correct/Main.lean`); an entry needs more with probability 2^-275,393.57. For ML-KEM-512, -768 and -1024 Lean also proves that FIPS 203's input checks (`ekCheckProg`, `dkCheckProg`), after the type checks on the lengths that the caller runs, return what the specification's checks return on every input (`KemImpl/Correct/MLKEMChecks.lean`). For FrodoKEM-640, -976 and -1344 with SHAKE, salted and ephemeral, Lean proves that key generation, encapsulation and decapsulation return the specification's bytes on every input of the right lengths (`KemImpl/Correct/FrodoKem.lean`). Not proved: the other families' key generation, encapsulation and decapsulation, and FrodoKEM's with AES, whose agreement with the specification rests on the vectors
- a reviewer needs to check seven things: the leakage model, the theorem statements, the inputs each program takes as public, the values programs publish on purpose, that each specification says what its standard says, the step from the language to machine code, and the axioms the arithmetic lemmas add
- the step to machine code is tested, not proved: printed as plain C, eight of the nine KEMs get memcheck reports under clang, and in ML-KEM-768 decapsulation the machine code reads an address that depends on whether the ciphertext was valid; printed with value barriers, memcheck reports nothing. ML-KEM and X-Wing are also printed as Rust with barriers (`rust/`), which the wallet runs; memcheck reports nothing there either. Compiled without the barriers, the Rust gets conditional jumps on the receiver's key in SampleNTT's compaction step (`rust/README.md`)
- a second pass, looking for what those checks miss, found that ML-KEM, X-Wing and FrodoKEM-AES encapsulation took time that depends on the recipient's public key, which matters when the key is known only to the recipient's senders. ML-KEM's sampler now squeezes a fixed five SHAKE128 blocks per matrix entry and keeps the accepted candidates without branching on them, and a theorem shows ML-KEM's and X-Wing's traces independent of the key except for a bit that is set with probability below 2^-257, as it does for the other families; FrodoKEM-AES still depends on it. The same pass found that five programs read past an array in the printed C, without effect on any output (fixed); and that CSIDH's round bound left the action unfinished with probability 2^-72 (raised)
- the constants the specifications take from their documents were recomputed or checked against the property their construction needs, with a control for each check; all hold, FrodoKEM's noise tables included. What is still taken on trust is listed in "Constants and choices taken from the documents"

Paths below are relative to `spec/kem`. The record of the last full run is `bench/results/2026-12-23-kem-ct-families.json`, at `e49eff1`: 1,853 theorems, none with `sorryAx`, and none resting on an axiom beyond `propext`, `Classical.choice` and `Quot.sound` except 28 that also rest on `bv_decide`'s axioms (item 7). The 176 constant-time theorems (148 strict, 28 relaxed, those for the sender's prepared keys and X-Wing's combiner included), the recipient-key theorems and the correctness theorems `mlkem_refines`, `xwing_refines`, `mlkem_inputChecks` and `frodo_refines` use only those three, and the build's own checks passed. The loop-bound figures are in `bench/results/2026-12-23-kem-loop-bounds.json`, at `e49eff1`, the constants checks in `bench/results/2026-12-10-kem-constants.json`, and the Rust crate's tests in `bench/results/2026-12-23-kem-ct-rust.json`, at `12df313`.

## What is built

```text
 standard (FIPS 203, RFC 7748, ...)
        |  written by hand, section by section
        v
 KemSpec/<Family>.lean ----------+
                                 |  check-<family>: both reproduce
 vectors (liboqs, NIST ACVP,     +--> the vectors, and decapsulation of a
 draft appendices, ...) ---------+    flipped ciphertext gives the reject key
                                 |
 KemImpl/<Family>.lean ----------+
 (the constant-time language)
        |
        +--> check (run by Lean's kernel) + ct_sound (proved once)
        |      = theorem: the trace depends only on the public inputs
        |        (and on the values the program declassifies)
        |
        +--> CT/EmitC.lean (not verified) --> C --> gcc, clang --> valgrind memcheck,
        |                                                         AddressSanitizer, UBSan
        |
        +--> CT/EmitRust.lean (not verified) --> Rust (rust/, ML-KEM and X-Wing) --> rustc
                                                 --> vectors, libcrux, valgrind memcheck, wasm32
```

Ten families: ML-KEM, X25519 and X-Wing, NTRU, sntrup761, Kopis and Xiphos, CSIDH, FrodoKEM, HQC, Classic McEliece, BIKE. The README's status table lists the documents, parameter sets and vector sources.

## What the machine checks

- `ct_sound` (`CT/Check.lean:186`) is proved once, for every program: if `check` passes, two runs from states that agree on what the policy calls public give equal traces, or traces equal up to a `declassify` whose values differ. `ConstantTime.of_checkPub` (`CT/Check.lean:535`) adds that when `check` also finds every declassified expression public, the traces are equal.
- For each program and parameter set, `check` is evaluated by Lean's kernel (`by decide +kernel`), so the program's theorem rests on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and nothing else. `inventory.py` prints each theorem's axioms, and the record keeps the list.
- `check` also enforces that a variable or array the policy calls public only ever receives public data: assigning to a public variable needs a public right-hand side, loading into one needs a public array and index, and storing into a public array needs a public value. So the long public lists in the policies (loop counters, positions in a sampler, the matrix expanded from a public seed) need no review: had one of them received a secret, the theorem would not have been proved. What `check` cannot know is whether the inputs it is told are public are public in the protocol (item 3).
- `lake build` also builds `Checks/`. `Checks/Axioms.lean` fails if any declaration depends on an axiom other than those three, except the `bv_decide` lemmas of item 7, listed by name, or if the kernel's checking is turned off. `Checks/Statements.lean` holds the model of item 1 and the statements of item 2 as Lean prints them, and fails if one changes; `check.py` checks that it holds every constant-time theorem.
- `check-<family>` runs the specification and the implementation on the vectors, `emit-c` checks that each decapsulation returns the encapsulated key, and `check-mulvar` runs the checker under the stricter leakage model.
- `KemImpl.Correct.mlkem_refines` and `KemImpl.Correct.xwing_refines` prove that ML-KEM's and X-Wing's programs refine their specifications (`KemSpec.RefinesOn`, `KemSpec/Refine.lean`) on every input of the right lengths where each entry of `Â` finishes within 1,029 SHAKE128 blocks (`MLKEM.domain`, `XWing.domain`). The proof goes up from Keccak-f: the sponge, the codecs, the NTT and the other polynomial builders, the matrix sampler, K-PKE, ML-KEM's internal algorithms, X25519 and X-Wing's combiner (`KemImpl/Correct/`, listed in the README). Both theorems rest on the three standard axioms.
- `KemImpl.Correct.mlkem_inputChecks` proves, for ML-KEM-512, -768 and -1024, that the type checks on the lengths followed by `ekCheckProg` or `dkCheckProg` (`progCheckEk`, `progCheckDk`) return what the specification's `checkEncapsKey` (Section 7.2) and `checkDecapsInput` (Section 7.3) return, on every input. `mlkem_ekCheck` and `mlkem_dkCheck` give the programs' result on keys of the right length: `Mok` is 1 if the modulus check, or the hash check, passes and 0 if not. The three theorems rest on the three standard axioms.
- `KemImpl.Correct.frodo_refines` proves that FrodoKEM's programs refine `Frodo.det p` (`KemSpec/FrodoRefine.lean`) for the six SHAKE parameter sets (640, 976 and 1344, salted and ephemeral) on every input of the right lengths (`Domain.all`): sampling reads a fixed number of SHAKE output bytes, so no domain is needed. The proof composes lemmas for the SHAKE calls, Pack, Unpack, Encode, Decode, the sampler, the rows of `A`, and the four matrix loops (`KemImpl/Correct/Frodo*.lean`), and rests on the three standard axioms. The AES parameter sets are not covered: their `A` comes from the AES-128 program, which has no correctness proof.

## What needs a person

### 1. The leakage model

`CT/Lang.lean` defines the language and `exec`, which returns the final state and a trace. The trace has five kinds of observation:

```lean
inductive Obs where
  | branch (b : Bool)            -- each if, and each while test
  | addr (a : Arr) (i : Word)    -- each load and store: the array and the exact index
  | bounds (lo hi : Word)        -- each for loop's bounds
  | op (o : BinOp) (x y : Word)  -- the operands of a variable-time operation
  | declass (v : Word)           -- each declassified value
```

Which operations are variable time is a parameter. `LeakModel.std` makes division and remainder variable time (the cause of KyberSlash) and everything else constant: multiplication, the high half of a product, and shifts by any amount. That is the usual assumption for current x86-64 and 64-bit Arm cores; it is an assumption about the target, not something checked here. `LeakModel.mulVar` adds multiplication, for cores whose multiplier exits early. Under it only HQC and Classic McEliece still pass, besides SHAKE256, SHA-512 and ML-KEM's two input checks (`check-mulvar`).

Things to decide:
- whether the exact index is the right granularity (it is stricter than a cache line)
- whether your target shifts in constant time: no model here makes shifts variable time, and HQC's programs shift by secret amounts
- what the model leaves out: speculative execution, power and electromagnetic leakage, and the compiler (item 6)

### 2. The theorem statements

```lean
def ConstantTime (lk : LeakModel) (p : Policy) (s : Stmt) : Prop :=
  ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → (exec lk s σ₁).2 = (exec lk s σ₂).2
```

`Checks/Statements.lean` has each definition of the model and each theorem statement as Lean prints them, in the order of items 1 and 2; the build fails if one changes, so a change shows in that file's diff.

`LowEq p σ₁ σ₂` says the two states agree on every variable and array `p` calls public. A program with no `declassify` gets `ConstantTime`, and so does a program whose declassified expressions are all public under its policy (`ConstantTime.of_checkPub`): ML-KEM encapsulation and decapsulation and X-Wing encapsulation declassify the sampler's values, which there come from the public `ρ`. A program that declassifies a secret gets `ct_sound`'s form, `Related`: equal traces (and states that still agree on the public part), or traces whose first difference is a declassified value. That form says nothing about the traces after that first difference, so for those programs the claim rests on item 4.

For functional correctness, the statements are `mlkem_refines` and `xwing_refines`, with the definitions they use: `RefinesOn`, `MLKEM.det` and `XWing.det` (which arguments go to FIPS 203's `KeyGen_internal`, `Encaps_internal` and `Decaps_internal`, the key-generation coins read as `d ‖ z`, and to draft-06's X-Wing), the domains (`MLKEM.domain`, `XWing.domain`: the inputs where every entry of `Â` finishes within the blocks the programs read), and `progMLKEM`/`progXWing` (which arrays the programs read and write, the names the vector checks use). For FrodoKEM, the statement is `frodo_refines`, with `Frodo.det` (which arguments go to the draft's Section 7 algorithms: key-generation randomness read as `s || seedSE || z`, encapsulation randomness as `u || salt`, and encapsulation's output reordered to `(ss, ct)`), `Frodo.sizes`, and `progFrodo` (which arrays the programs read and write; decapsulation receives `sk` cut into its four fields, as `KemCheck/Frodo.lean` passes it). For FIPS 203's input checks, the statements are `mlkem_ekCheck`, `mlkem_dkCheck` and `mlkem_inputChecks`, with `checkEncapsKey` and `checkDecapsInput` (the specification's Sections 7.2 and 7.3, type checks included) and `progCheckEk`/`progCheckDk` (the type checks on the lengths, then the program; `mlkem_dkCheck` states the hash check in its own text). Outside the statements: the random bit generator.

Each theorem names a program definition, and the vector check runs the same definition: `mlkem768_decaps_ct` is about `KemImpl.MLKEM.decapsProg mlkem768`, and `check-mlkem` runs `KemImpl.MLKEM.decapsProg`. A reviewer can confirm this per family in `KemCheck/<Family>.lean`.

### 3. The inputs each program takes as public

From the code (`check-mulvar --review`, table at the end), these are the only arrays the programs read as public without writing them:

| Input | Programs | Why it is public |
|---|---|---|
| `ek`, `pk` | every encapsulation; ML-KEM decapsulation | the receiver's public key |
| `ct` | every decapsulation | the ciphertext, sent in the clear |
| `pk`, `pkh` | FrodoKEM decapsulation | the copy of the public key and its hash that the secret key holds |
| `inA` | CSIDH | the curve the action starts from: `E₀` for key generation, the peer's public key for a shared secret |

Some programs take less: HQC declares nothing public, not even its keys and ciphertexts, and X-Wing decapsulation takes only the ciphertext and re-derives the ML-KEM public key from the seed, keeping it secret. Every other array in the policies is written by the program, and `check` verified what goes into it. Whether the receiver's public key should count as public depends on the protocol; the section on the recipient's key below asks what happens when it does not.

### 4. The values programs publish on purpose

| Program | Published | Argument |
|---|---|---|
| FrodoKEM key generation with AES | `seedA`, 16 bytes | the first 16 bytes of the public key (`KemImpl/Frodo/ConstantTime.lean`) |
| ML-KEM key generation; X-Wing key generation and decapsulation | per entry of `Â`, whether five SHAKE128 blocks gave fewer than 256 coefficients (`f`); only if so, the count so far (`n`) and whether each further candidate is accepted (`d1`, `d2`) | `f` is set with probability 2^-261.24 per entry, below 2^-257 for some entry at every level (`KemImpl/MLKEM/Sample.lean`, module comment) |
| sntrup761 key generation | per candidate `g`, whether it was invertible in R/3 | a rejected candidate is discarded and the next is drawn from fresh randomness; the reference publishes the same bit (`KemImpl/NTRUPrime.lean`, `sntrup761_keygen_ct`) |
| Classic McEliece key generation, encapsulation | the success bit of each attempt | a failed attempt is discarded and the next uses fresh bytes (`KemImpl/McEliece/KeyGen.lean`, `Encap.lean`) |
| HQC key generation, decapsulation | `dn`, whether a batch of 136 candidates filled the fixed-weight vector | rejections are independent of the positions accepted when the XOF output is uniform (`KemImpl/HQC.lean`, module comment) |
| CSIDH action | `kz`, whether this round's kernel point is the point at infinity | the argument of the constant-time CSIDH papers, which is a heuristic: Elligator 2 points are not exactly uniform (`KemImpl/Isogeny.lean`) |

For the first, check that the program publishes those 16 bytes and nothing derived from other secrets. For ML-KEM, check that `f` is the only value published outside the rare branch and the probability in `analysis/bounds.py`; ML-KEM encapsulation and decapsulation and X-Wing encapsulation declassify the same values, but there `check` shows them public. For the next three, check the independence argument. The last one is not a proof, and the file says so.

### 5. The specifications against the standards

The vectors test what they reach. For ML-KEM and X-Wing, the implementation is proved equal to the specification on the domain of item 2, so their vectors test the specification against the standard. Each specification names its document and version and uses its section numbers, so it can be read side by side with the standard. For every KEM with liboqs vectors, the vectors exercise key generation, encapsulation, decapsulation, and decapsulation of a ciphertext with a flipped byte. ML-KEM is also checked against NIST's ACVP vectors.

Paths that a handful of random vectors take rarely, if ever, are where a transcription error could hide: the retry in sntrup761 key generation, Classic McEliece's key generation retries, rejections in the fixed-weight samplers, CSIDH's check that a peer's curve is supersingular. Whether a given vector set reaches them is not recorded. Xiphos has no vectors from an independent implementation: its check compares two transcriptions of one draft.

### 6. From the language to the machine

`CT/EmitC.lean` prints each program as C, statement for statement. The printer is not verified. `ctc/run.sh` compiles the output with gcc 13.3 and clang 18.1 at -O2 and -O3, compares the output with the Lean interpreter's, and runs it under valgrind's memcheck with the secret inputs marked undefined. Memcheck then reports any branch, conditional move or memory address computed from them. Two negative controls, a secret table index and a secret branch, must be reported.

Printed plainly, the C is not safe to compile. In ML-KEM-768 decapsulation the last step copies the real key or the rejection key into `ss` under a mask:

```c
v_Mvm = (UINT64_C(0) - (UINT64_C(1) - v_Meq));
...
a_ss[v_Mvi] = (v_Mvx ^ (v_Mvm & (v_Mvy ^ v_Mvx)));
```

clang 18.1 at -O2 sees that the mask is 0 or all ones, and compiles the loop into a choice between the two buffers' addresses followed by a load:

```text
lea    0x17cfd(%rip),%rax        # the buffer holding the rejection key
cmove  %rbx,%rax                 # or ss, depending on the comparison
movups (%rax),%xmm0              # the address read depends on it
```

Which buffer is read depends on whether the ciphertext was valid. This is the compiler behavior reported for the Kyber reference implementation in 2024 ("Clangover"). The plain printing of eight of the nine KEMs gets memcheck reports with clang, and BIKE and HQC also with gcc; the README lists what was found in the machine code, and the record lists every report.

Printed with value barriers (every variable read and every computed value passed through an empty `asm` statement the compiler must assume changes it), all 32 programs pass memcheck with both compilers at both levels, and the negative controls are still reported.

Not every report is a leak. Memcheck tracks which values were computed from secrets, not whether a branch or an address actually changes with them. It reports vector shifts by a secret amount (HQC's plain gcc builds, and BIKE's at gcc -O3), which are constant time on x86. It also reports HQC's fixed-weight sampler under gcc, which counts the loop over `rt` with `rt - ny` (`ny` is secret): the addresses read and the number of iterations are those of the C, but they are computed from `ny`. The README lists the cases whose machine code was read.

What this does not show: it is one input on one machine, and memcheck does not see variable-time instructions such as division.

`CT/EmitRust.lean` prints ML-KEM-768, ML-KEM-1024 and X-Wing as Rust (`rust/src/gen/`), with the barrier on every operation on a secret value and every load from a secret array, where secret is whatever is computed from a parameter, the receiver's key and the ciphertext included (`CT.EmitRust.strict`; the function is printed only if `check` passes with that policy): an empty `asm` statement on x86-64 and AArch64, and `core::hint::black_box`, which Rust calls best effort, elsewhere. Indices are bounds-checked, so a panic can come only from an index, which the theorems show public. This printer is not verified either. `rust/record.py` compares the printed functions with the interpreter, runs the vectors and 1,000 random rounds per KEM against libcrux, runs every function under memcheck with the secret inputs and the receiver's public key undefined (no report; both controls reported), and runs the tests built for wasm32-wasip1. For WebAssembly that says only that the bytes are right: the engine compiles the code again, and nothing here checks what it makes. With `--features plain` the crate also compiles the same programs without barriers, to compare: the bytes are the same, memcheck reports 38 conditional jumps, all at SampleNTT's compaction step and on values computed from ρ, and the barriers cost at most 15 percent of the time (`rust/README.md`, `bench/results/2026-12-23-kem-ct-rust.json`).

### 7. Axioms in the arithmetic lemmas

Besides the constant-time theorems, some files prove that word-level arithmetic agrees with the specification's integer arithmetic (modular reduction, compression, field multiplication). Several use `bv_decide`, which adds an axiom to each proof stating that a compiled certificate checker accepted it. `Checks/Axioms.lean` lists them: 15 lemmas call `bv_decide` and 13 theorems use those lemmas, and the build fails if any other declaration depends on such an axiom or if a listed one no longer does. Apart from ML-KEM, X-Wing and FrodoKEM with SHAKE (`mlkem_refines`, `xwing_refines`, `frodo_refines`), no family's key generation, encapsulation or decapsulation is proved equal to its specification; for the others, FrodoKEM with AES included, that is tested on vectors.

## Does encapsulation time depend on whom the sender pays?

The encapsulation theorems take the receiver's public key as public, as the standards do. In a stealth-address payment the key is known to the receiver's senders, not to everyone, and someone who can time the sender's machine should not learn whom it pays. Likewise, a receiver's decapsulation that reads the receiver's own public key would mark the device as that key's owner to someone timing the scanning.

`check-recipient` runs `check` with the key arrays made secret, on one parameter set per family. Its policy is inferred (`CT/Infer.lean`): start from the program's own policy, drop the key, and drop every public variable or array that then receives non-public data, until nothing changes. The inference is not proved; it only proposes a policy for `check`. Results:

| Program | With the receiver's key secret |
|---|---|
| encapsulation of NTRU-HPS-2048-509, sntrup761, Kopis-768, Xiphos-768, FrodoKEM-640-SHAKE, HQC-1, Classic-McEliece-348864, BIKE-L1 | trace independent of the key |
| FrodoKEM-640-SHAKE decapsulation (`pk`, `pkh` from the secret key) | independent of them |
| CSIDH-512 action (`inA`) | independent of it; the program's constant tables stay public |
| ML-KEM-768 and X-Wing encapsulation, ML-KEM-768 decapsulation | independent of it up to the sampler's bit `f` (item 4) |
| X-Wing decapsulation (not run) | reads no public key: it re-derives the ML-KEM key from the seed, and its own theorem already takes that key secret |
| FrodoKEM-640-AES encapsulation and decapsulation | depends on `seedA`: this AES reads its S-box at key-dependent indices |

`check-recipient` also runs ML-KEM and X-Wing on two inputs that differ only in `ρ`, without relying on the inference: the traces are equal, 576,878 observations for ML-KEM-768 encapsulation, 606,813 for decapsulation and 578,771 for X-Wing encapsulation. FrodoKEM-640-AES on two inputs that differ in `seedA` first differs at an S-box read, `aesS[135]` against `aesS[118]`.

There is a theorem per parameter set: `KemImpl/RecipientKey.lean` proves, for 28 parameter sets, that two runs on any inputs give the same trace, or traces whose first difference is a published bit: for Classic McEliece the success bit of the fixed-weight retry, which depends on the sender's randomness only; for ML-KEM and X-Wing the sampler's `f`. It also proves FIPS 203's encapsulation key check, which a sender runs on the recipient's key first (X-Wing's on its ML-KEM-768 part), independent of the key for each ML-KEM parameter set, with no published bit (`_ekcheck_trace`); `KemImpl/MLKEM.lean`'s own theorem for the check takes the key as public. For a sender that prepares the recipient's key once (`prepareEkProg`, `encapsPreparedProg`, for ML-KEM-512, -768, -1024 and X-Wing), the preparation's trace is the same up to the sampler's `f` (`_prepare_ek_trace`), and the prepared encapsulation's trace is the same on any two inputs, with no published bit (`_encaps_prepared_trace`). The `_trace` statements mention no policy, and they rest on the three standard axioms. `analysis/recipient_policies.py` regenerates the policies used as witnesses.

Before 2026-12-11 the ML-KEM programs ran SampleNTT as Algorithm 7 is printed, with a branch on each candidate and as many blocks as it took. In ML-KEM-768 encapsulation the two runs then had 317,836 observations each, and at observation 16,719, right after reading the three bytes of a candidate group, one run kept the candidate and the other rejected it. How much that sampler tells depends on what the observer sees (`analysis/bounds.py`, with XOF output taken as uniform; the value is fixed per receiver, so it repeats on every payment to them):
- the number of SHAKE128 blocks squeezed for `Â`: an ML-KEM-768 key needs 27 with probability 0.927 and 28 or more with probability 0.073 (0.39 bits); ML-KEM-512 and -1024 need an extra block with probability 0.033 and 0.125
- the number of 3-byte groups read per entry, where the loop count shows: 37 bits for ML-KEM-768
- the accept and reject decisions, as a branch per candidate seen through a microarchitectural channel: about 219 bits per entry, enough to tell any two keys apart, though recovering `ρ` from it alone would still be a search over 2^256 values

FIPS 203 treats `ρ` as public, which it is in FIPS 203's setting; this is not a flaw in ML-KEM. The programs now squeeze five blocks per entry (560 candidates; the chance that they hold fewer than 256 accepted ones for some of the k² entries is below 2^-257 at every level), give each candidate a slot holding its value, an acceptance bit and the number of rejected candidates before it, and move the accepted ones down in ten rounds of masked moves at fixed addresses (`KemImpl/MLKEM/Sample.lean`). `check-mlkem` compares the result with the specification's `Â`, including runs with one to four blocks first, which take the rare branch. The cost is the trace length: 576,878 observations against 317,836 for ML-KEM-768 encapsulation. FrodoKEM-AES needs an AES without tables.

## Loops with a bound

The language has no unbounded loop: `whl` takes a bound, and at the bound the loop stops without a signal (`CT/Lang.lean`, `execWhile`). Every while loop in the programs (`analysis/bounds.py`; "heuristic" means a matrix or point is taken to behave like a uniformly random one):

| Loop | Bound | P(bound reached) | Output then |
|---|---|---|---|
| ML-KEM SampleNTT, per entry | 5 SHAKE128 blocks, then, in the rare branch, 1024 more (57,344 iterations) | 2^-275,394 | an entry of `Â` with the missing coefficients left at 0 |
| sntrup761 key generation | 16 draws of `g` | 2^-482 | a key whose `g` is not invertible |
| Classic McEliece key generation | 1000 attempts | 2^-491 (348864), 2^-487 (460896), heuristic | the key of the last failed attempt |
| Classic McEliece FixedWeight | 256 attempts | 2^-302 (348864), 2^-163 (460896) | an error vector of the wrong weight |
| HQC fixed-weight sampler | 10,000 batches of 136 | below 2^-10,000,000 (Chernoff bound) | a vector of lower weight |
| CSIDH action | 100 rounds (was 60) | 2^-133 (512), 2^-151 (1024), heuristic; at 60 rounds 2^-72 and 2^-88 | a wrong curve |

FIPS 203 Appendix B allows SampleNTT a bound of at least 280 iterations and gives 2^-261 for reaching it; the script computes 2^-261.24, a check on its method. When the bound is reached, Appendix B asks for intermediate results to be destroyed and a fixed return value; the program does neither, at a probability of 2^-275,394. The sntrup761 figure is exact: x^761 − x − 1 has irreducible factors of degrees 19, 60 and 682 modulo 3, so a uniform `g` fails to be invertible with probability 8.6·10^-10. CSIDH private-key sampling reads a fixed number of random requests and falls short with probability 2^-129.7 (512) and 2^-145.1 (1024); the comment in `KemImpl/Isogeny.lean` had called this far less likely than 2^-128, and now gives the numbers.

## Memory in the printed C

In the language, a load from outside an array returns 0 and a store outside it grows the array (`CT/Lang.lean`). The printed C sizes each array from one interpreter run, so a load the interpreter answered with 0 from outside an array is out of bounds in C. `ctc/sanitize.sh` compiles every program with AddressSanitizer and UndefinedBehaviorSanitizer (gcc and clang, -O1) and runs it on its test input. The first runs found five programs reading past an array, from four causes:
- NTRU-HPS encapsulation and decapsulation: the fixed-type sampler read five bytes for each 30-bit word, and for the last word the fifth byte lies past the random input
- NTRU-HPS again: unpacking 11-bit fields read three bytes for each, and for the last field of the public key the third byte lies past its 699 bytes
- BIKE encapsulation: the public key was read as 193 words of 8 bytes, 1544 bytes, from a 1541-byte key
- BIKE key generation and decapsulation: the barrel shifter's first pass reads the doubled polynomial of n words up to word n + 2^J − 1, where J is the number of shifter steps (448 for BIKE-L1), and it was written only up to word 2n (386)

The bytes read were masked off, or reached only scratch words the result never uses, so no output, vector or theorem changed; in C each read was undefined behavior. The programs now stay in range: NTRU reads the last byte of a field only when the field reaches it (a branch on the public bit offset), BIKE reads only the key's bytes into its last word, and the doubled polynomial is zero-filled up to the last word read. All 32 programs then pass under both compilers. This covers the test inputs; the language still allows a read outside an array, and only the sanitizers catch one.

## Constants and choices taken from the documents

A constant copied from a standard could be wrong by mistake, or chosen to weaken the scheme. `analysis/constants.py` reads the constants from the Lean specifications, so it checks the values the code uses, and for each one either recomputes it or checks the property its construction needs. Where a value looks like a choice, it also checks that no smaller value would do. Each check has a control: the same check run on a wrong value, which must reject it. All 35 checks pass and all 16 controls behave as expected.

| Constant | Check |
|---|---|
| Keccak round constants and rotation offsets, SHA-512's initial value and round constants, the AES S-box | not copied: the specifications compute them from the definitions in FIPS 202, FIPS 180-4 and FIPS 197 |
| ML-KEM `q = 3329`, `ζ = 17` | `q` prime, 256 divides `q − 1`; 17 has order 256, and no smaller number does |
| NTRU `n` (509, 677, 821, 701) | prime, and 2 and 3 have order `n − 1`, so `Φₙ` is irreducible modulo 2 and 3 |
| sntrup761 `p = 761, q = 4591, w = 286` | `p` and `q` prime, `2p ≥ 3w`, `q ≥ 16w + 1`, and `x⁷⁶¹ − x − 1` irreducible modulo 4591 (Rabin's test) |
| HQC `n` (17669, 35851, 57637) | the smallest prime above `n1·n2` modulo which 2 is primitive, as the parameter's definition says |
| HQC's field polynomial and Reed-Solomon generators | `x⁸ + x⁴ + x³ + x² + 1` primitive; the generators are proved equal to `(x + α)⋯(x + α^2δ)` (`KemImpl/HQC/Theorems.lean`) |
| BIKE `r` (12323, 24659, 40973) | prime, with 2 primitive |
| Classic McEliece `f(z)`, `F(y)` | irreducible over GF(2) and over GF(2^m) |
| CSIDH-512 and CSIDH-1024 `p` | prime, 3 modulo 8; the small primes are the smallest odd primes, and the last one (587, 983) is the smallest that makes `p` prime |
| X25519 | `2²⁵⁵ − 19` is prime and the largest prime below `2²⁵⁵`; `a24 = (486662 − 2)/4` |
| X-Wing's label | the ASCII bytes `\.//^\` |
| FrodoKEM's tables `T_X` | the Rényi divergence of each table's distribution from the rounded Gaussian of the draft's `σ` (2.8, 2.3, 1.4), minus 1, is 3.237, 1.395 and 2.636 × 10^-5, which the draft's Table 4 prints as 3.24, 1.40 and 2.64 |

Taken on trust here:
- Curve25519's `A = 486662`. RFC 7748 gives a procedure that regenerates it; running it needs point counting, which this repository does not do.
- The security level of every parameter set: lattice estimates, information-set decoding costs, CSIDH's quantum cost. Nothing here re-runs them.
- BIKE's threshold constants (0.0069722, 13.530 and 36 for BIKE-L1) and its decryption-failure rate, on which its IND-CCA claim depends. Nothing here derives the constants or measures the rate.
- Kopis and Xiphos: their parameters have no derivation to check, the specification is from November 2026, and Xiphos's only vectors come from a second transcription of the same draft.
- CSIDH-1024's prime list, taken from an implementation's `constants.c`; the checks above confirm its structure, not its provenance.
- X-Wing's combiner hashes neither the ML-KEM ciphertext nor its public key. That is sound if ML-KEM is C2PRI, which the X-Wing authors argue; the proofs in `spec/lean` carry it as an assumption.
- FIPS 203's treatment of the encapsulation key as public in the encapsulation theorems (the recipient theorems drop it), and the leakage model (see above).
- The liboqs vectors come from implementations; what they show is that an independent transcription of the document agrees with them. ML-KEM is also checked against NIST's ACVP sets.

Suggestions that carry a number are recomputed rather than taken on trust, whether they come from a document or from this repository: FIPS 203 Appendix B's minimum of 280 iterations (2^-261, reproduced), the five SHAKE128 blocks the ML-KEM programs squeeze per matrix entry (short for some entry with probability below 2^-257) and CSIDH's 100 rounds (2^-133), all in `analysis/bounds.py`. The suites draft fixes the ChaCha20-Poly1305 nonce on the grounds that `note_key` is used once; that holds only while sender randomness never repeats to the same receiver, and the draft's Security Considerations now say what happens when it does.

## How to check it again

```bash
cd spec/kem
```

```bash
lake build && python3 check.py "$(command -v lake)"
```

`lake build` checks the proofs, the axioms and the pinned statements; `check.py` then checks that the generated files and the records are current.

```bash
./vectors/gen_kem.sh <liboqs-0.16.0 source> <work dir>
```

```bash
python3 record.py "$(command -v lake)" ../../bench/results/<date>-kem-ct-families.json <vector root>
```

`record.py` builds everything (the kernel runs each `check`), runs every check program, prints and runs both C printings, and lists each theorem's axioms. Its docstring lists what the vector root holds. To look at one compiled program:

```bash
lake build emit-c && .lake/build/bin/emit-c /tmp/ctc
```

This takes about five minutes, most of it CSIDH-512 key generation in the interpreter.

```bash
KEEP=1 ./ctc/run.sh /tmp/ctc/plain --report
```

```bash
objdump -d --no-show-raw-insn /tmp/ctc/plain/mlkem768_decaps.clang-O2 | less
```

```bash
./ctc/sanitize.sh /tmp/ctc/plain
```

```bash
lake build check-recipient && .lake/build/bin/check-recipient
```

```bash
python3 analysis/bounds.py
```

```bash
python3 analysis/constants.py lake   # five seconds
```

The Rust crate, with the same vector root plus NIST's ACVP sets and draft-06's X-Wing vectors (its docstring lists them); it needs valgrind, Node and the wasm32-wasip1 target:

```bash
python3 rust/record.py <vector root>
```

## The public inputs and declassified variables of each program

Printed by `check-mulvar --review`, one parameter set per family. "Public inputs" are the arrays the policy calls public that the program never writes; "public arrays it writes" were checked by `check`.

| Program | Public inputs | Public arrays it writes | Declassified |
|---|---|---|---|
| SHAKE256 (100 to 200 bytes) | none | none | none |
| SHA-512 (200 bytes) | none | none | none |
| ML-KEM-768 keygen | none | none | `MKaf`, `MKan`, `MKad1`, `MKad2` |
| ML-KEM-768 encaps | `ek` | `MEA`, `MEaB`, `MEaC`, `MEaS`, `MEaW`, `MEahfK` | `MEaf`, `MEan`, `MEad1`, `MEad2` |
| ML-KEM-768 decaps | `ek`, `ct` | `MEA`, `MEaB`, `MEaC`, `MEaS`, `MEaW`, `MEahfK` | `MEaf`, `MEan`, `MEad1`, `MEad2` |
| ML-KEM-768 ek check | `ek` | none | none |
| ML-KEM-768 dk check | none | none | none |
| X25519 | none | none | none |
| X-Wing keygen | none | none | `MkKaf`, `MkKan`, `MkKad1`, `MkKad2` |
| X-Wing encaps | `pk` | `WpkX`, `MeEA`, `MeEaB`, `MeEaC`, `MeEaS`, `MeEaW`, `MeEahfK` | `MeEaf`, `MeEan`, `MeEad1`, `MeEad2` |
| X-Wing decaps | `ct` | `WctM`, `WctX` | `MkKaf`, `MkKan`, `MkKad1`, `MkKad2`, `MdEaf`, `MdEan`, `MdEad1`, `MdEad2` |
| NTRU-HPS-2048-509 keygen | none | none | none |
| NTRU-HPS-2048-509 encaps | `pk` | none | none |
| NTRU-HPS-2048-509 decaps | `ct` | none | none |
| sntrup761 keygen | none | none | `kagain` |
| sntrup761 encaps | `pk` | none | none |
| sntrup761 decaps | `ct` | none | none |
| Kopis-768 keygen | none | none | none |
| Kopis-768 encaps | `pk` | none | none |
| Kopis-768 decaps | `ct` | none | none |
| Xiphos-768 keygen | none | none | none |
| Xiphos-768 encaps | `pk` | none | none |
| Xiphos-768 decaps phase 1 | `ct` | none | none |
| Xiphos-768 decaps phase 2 | `ct` | none | none |
| CSIDH-512 keygen | `inA` | `cP`, `cOne`, `cZero`, `cR2`, `cMinusOne`, `cUnit`, `ell`, `bud`, `lK`, `exL`, `exI` | `kz` |
| CSIDH-512 action | `inA` | `cP`, `cOne`, `cZero`, `cR2`, `cMinusOne`, `cUnit`, `ell`, `bud`, `lK`, `exL`, `exI` | `kz` |
| FrodoKEM-640-SHAKE keygen | none | none | none |
| FrodoKEM-640-SHAKE encaps | `pk` | `Bpk` | none |
| FrodoKEM-640-SHAKE decaps | `ct`, `pk`, `pkh` | `Bp`, `Cm`, `Bpk` | none |
| FrodoKEM-640-AES keygen | none | `seedA`, `Arow`, `aesS`, `aesT`, `aesRK` | `dl_y` |
| HQC-1 keygen | none | none | `dn` |
| HQC-1 encaps | none | none | none |
| HQC-1 decaps | none | none | `dn` |
| Classic-McEliece-348864 keygen | none | none | `okp` |
| Classic-McEliece-348864 encaps | `pk` | none | `okp` |
| Classic-McEliece-348864 decaps | `ct` | none | none |
| BIKE-L1 keygen | none | `kg_isched` | none |
| BIKE-L1 encaps | `pk` | none | none |
| BIKE-L1 decaps | `ct` | none | none |
