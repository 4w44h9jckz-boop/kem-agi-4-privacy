# Checking the constant-time KEM implementations

## TLDR;

For each KEM family the suites draft considers, we wrote an executable specification in Lean from the standard, and a second implementation in a small language whose timing leakage Lean models, with a proof that the implementation is constant time. This note is for a reviewer: it separates what the machine has checked from what needs a person, and gives the commands to check it again.

We TL;DR:
- the checker, its soundness proof, the run of the checker on each program, and the agreement of specification and implementation with the test vectors need no review
- a reviewer needs to check seven things: the leakage model, the theorem statements, the inputs each program takes as public, the seven values programs publish on purpose, that each specification says what its standard says, the step from the language to machine code, and the axioms the arithmetic lemmas add
- the step to machine code is tested, not proved: printed as plain C, eight of the nine KEMs get memcheck reports under clang, and in ML-KEM-768 decapsulation the machine code reads an address that depends on whether the ciphertext was valid; printed with value barriers, memcheck reports nothing

Paths below are relative to `spec/kem`. The record of the last full run is `bench/results/2026-12-09-kem-ct-families.json`.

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
        +--> CT/EmitC.lean (not verified) --> C --> gcc, clang --> valgrind memcheck
```

Ten families: ML-KEM, X25519 and X-Wing, NTRU, sntrup761, Kopis and Xiphos, CSIDH, FrodoKEM, HQC, Classic McEliece, BIKE. The README's status table lists the documents, parameter sets and vector sources.

## What the machine checks

- `ct_sound` (`CT/Check.lean:186`) is proved once, for every program: if `check` passes, two runs from states that agree on what the policy calls public give equal traces, or traces equal up to a `declassify` whose values differ.
- For each program and parameter set, `check` is evaluated by Lean's kernel (`by decide +kernel`), so the program's theorem rests on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and nothing else. `inventory.py` prints each theorem's axioms, and the record keeps the list.
- `check` also enforces that a variable or array the policy calls public only ever receives public data: assigning to a public variable needs a public right-hand side, loading into one needs a public array and index, and storing into a public array needs a public value. So the long public lists in the policies (loop counters, positions in a sampler, the matrix expanded from a public seed) need no review: had one of them received a secret, the theorem would not have been proved. What `check` cannot know is whether the inputs it is told are public are public in the protocol (item 3).
- `check-<family>` runs the specification and the implementation on the vectors, `emit-c` checks that each decapsulation returns the encapsulated key, and `check-mulvar` runs the checker under the stricter leakage model.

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

`LowEq p σ₁ σ₂` says the two states agree on every variable and array `p` calls public. A program with no `declassify` gets `ConstantTime`. A program with one gets `ct_sound`'s form, `Related`: equal traces (and states that still agree on the public part), or traces whose first difference is a declassified value. That form says nothing about the traces after that first difference, so for those programs the claim rests on item 4.

Each theorem names a program definition, and the vector check runs the same definition: `mlkem768_decaps_ct` is about `KemImpl.MLKEM.decapsProg mlkem768`, and `check-mlkem` runs `KemImpl.MLKEM.decapsProg`. A reviewer can confirm this per family in `KemCheck/<Family>.lean`.

### 3. The inputs each program takes as public

From the code (`check-mulvar --review`, table at the end), these are the only arrays the programs read as public without writing them:

| Input | Programs | Why it is public |
|---|---|---|
| `ek`, `pk` | every encapsulation; ML-KEM decapsulation | the receiver's public key |
| `ct` | every decapsulation | the ciphertext, sent in the clear |
| `pk`, `pkh` | FrodoKEM decapsulation | the copy of the public key and its hash that the secret key holds |
| `inA` | CSIDH | the curve the action starts from: `E₀` for key generation, the peer's public key for a shared secret |

Some programs take less: HQC declares nothing public, not even its keys and ciphertexts, and X-Wing decapsulation takes only the ciphertext and re-derives the public key from the seed (item 4). Every other array in the policies is written by the program, and `check` verified what goes into it.

### 4. The values programs publish on purpose

| Program | Published | Argument |
|---|---|---|
| ML-KEM key generation | `ρ`, 32 bytes | part of the public key it outputs (`KemImpl/MLKEM.lean`, module comment) |
| X-Wing key generation, decapsulation | `ρ`; `ρ` and the ML-KEM public key, 1184 bytes | the first part of the X-Wing public key (`KemImpl/XWing.lean`, "Declassification") |
| FrodoKEM key generation with AES | `seedA`, 16 bytes | the first 16 bytes of the public key (`KemImpl/Frodo/ConstantTime.lean`) |
| sntrup761 key generation | per candidate `g`, whether it was invertible in R/3 | a rejected candidate is discarded and the next is drawn from fresh randomness; the reference publishes the same bit (`KemImpl/NTRUPrime.lean`, `sntrup761_keygen_ct`) |
| Classic McEliece key generation, encapsulation | the success bit of each attempt | a failed attempt is discarded and the next uses fresh bytes (`KemImpl/McEliece/KeyGen.lean`, `Encap.lean`) |
| HQC key generation, decapsulation | `dn`, whether a batch of 136 candidates filled the fixed-weight vector | rejections are independent of the positions accepted when the XOF output is uniform (`KemImpl/HQC.lean`, module comment) |
| CSIDH action | `kz`, whether this round's kernel point is the point at infinity | the argument of the constant-time CSIDH papers, which is a heuristic: Elligator 2 points are not exactly uniform (`KemImpl/Isogeny.lean`) |

For the first three, check that the program publishes exactly those bytes and nothing derived from other secrets. For the next three, check the independence argument. The last one is not a proof, and the file says so.

### 5. The specifications against the standards

The vectors test what they reach. Each specification names its document and version and uses its section numbers, so it can be read side by side with the standard. For every KEM with liboqs vectors, the vectors exercise key generation, encapsulation, decapsulation, and decapsulation of a ciphertext with a flipped byte. ML-KEM is also checked against NIST's ACVP vectors.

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

Which buffer is read depends on whether the ciphertext was valid. This is the compiler behaviour reported for the Kyber reference implementation in 2024 ("Clangover"). The plain printing of eight of the nine KEMs gets memcheck reports with clang, and BIKE and HQC also with gcc; the README lists what was found in the machine code, and the record lists every report.

Printed with value barriers (every variable read and every computed value passed through an empty `asm` statement the compiler must assume changes it), all 32 programs pass memcheck with both compilers at both levels, and the negative controls are still reported.

Not every report is a leak. Memcheck tracks which values were computed from secrets, not whether a branch or an address actually changes with them. It reports vector shifts by a secret amount (HQC's plain gcc builds, and BIKE's at gcc -O3), which are constant time on x86. It also reports HQC's fixed-weight sampler under gcc, which counts the loop over `rt` with `rt - ny` (`ny` is secret): the addresses read and the number of iterations are those of the C, but they are computed from `ny`. The README lists the cases whose machine code was read.

What this does not show: it is one input on one machine, and memcheck does not see variable-time instructions such as division.

### 7. Axioms in the arithmetic lemmas

Besides the constant-time theorems, some files prove that word-level arithmetic agrees with the specification's integer arithmetic (modular reduction, compression, field multiplication). Several use `bv_decide`, which adds a native-computation axiom to the lemmas that call it. `inventory.py` lists them. No family's key generation, encapsulation or decapsulation is proved equal to its specification; that is tested on vectors.

## How to check it again

```bash
cd spec/kem
```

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

## The public inputs and declassified variables of each program

Printed by `check-mulvar --review`, one parameter set per family. "Public inputs" are the arrays the policy calls public that the program never writes; "public arrays it writes" were checked by `check`.

| Program | Public inputs | Public arrays it writes | Declassified |
|---|---|---|---|
| SHAKE256 (100 to 200 bytes) | none | none | none |
| SHA-512 (200 bytes) | none | none | none |
| ML-KEM-768 keygen | none | `MR`, `MKA`, `MKaB`, `MKaC`, `MKaS`, `MKahfC`, `MKahfB`, `MKahfR`, `MKahfP`, `MKahfK` | `My` |
| ML-KEM-768 encaps | `ek` | `MEA`, `MEaB`, `MEaC`, `MEaS`, `MEahfC`, `MEahfB`, `MEahfR`, `MEahfP`, `MEahfK` | none |
| ML-KEM-768 decaps | `ek`, `ct` | `MEA`, `MEaB`, `MEaC`, `MEaS`, `MEahfC`, `MEahfB`, `MEahfR`, `MEahfP`, `MEahfK` | none |
| ML-KEM-768 ek check | `ek` | none | none |
| ML-KEM-768 dk check | none | none | none |
| X25519 | none | none | none |
| X-Wing keygen | none | `MkR`, `MkKA`, `MkKaB`, `MkKaC`, `MkKaS`, `MkKahfC`, `MkKahfB`, `MkKahfR`, `MkKahfP`, `MkKahfK` | `Mky` |
| X-Wing encaps | `pk` | `WpkX`, `MeEA`, `MeEaB`, `MeEaC`, `MeEaS`, `MeEahfC`, `MeEahfB`, `MeEahfR`, `MeEahfP`, `MeEahfK` | none |
| X-Wing decaps | `ct` | `WctM`, `WctX`, `Wekp`, `MkR`, `MkKA`, `MkKaB`, `MkKaC`, `MkKaS`, `MkKahfC`, `MkKahfB`, `MkKahfR`, `MkKahfP`, `MkKahfK`, `MdEA`, `MdEaB`, `MdEaC`, `MdEaS`, `MdEahfC`, `MdEahfB`, `MdEahfR`, `MdEahfP`, `MdEahfK` | `Mky`, `Wdy` |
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
