# KEM specifications and constant-time implementations in Lean

This package holds, for each KEM family the suites draft considers, an executable
specification written from the standard and an implementation in a small language whose
leakage Lean models. Each implementation comes with a theorem that it is constant time. It
uses core Lean only (no Mathlib), `leanprover/lean4:v4.36.0`.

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

- **The program as it runs on a CPU.** The theorem is about this language. `CT/EmitC.lean`
  prints programs as C, statement for statement, but the printer is not verified, and the C
  compiler can add branches or table lookups (or remove them). `ctc/run.sh` covers part of this
  gap by testing. It compiles the printed C with gcc and clang at -O2 and -O3 and compares the
  output with the interpreter's. It then runs the binary under valgrind's memcheck with the
  secret inputs marked undefined, so memcheck reports any branch or memory address in the binary
  that depends on them. Two negative controls (a secret table index and a secret branch) must be
  flagged. That is a test of one binary on one input, not a proof. Memcheck does not see
  variable-time instructions such as division.
- **Microarchitectural effects outside the leakage model:** speculative execution, cache-line
  versus exact-index leakage (the model leaks the exact index, which is stricter), and
  frequency scaling.
- **Power and electromagnetic side channels.** They need masking, which is a different model.
- **Policies.** A policy that marks a secret as public makes the theorem say less. Each family's
  policy is listed next to its theorem; review those lists.

## Specifications (`KemSpec/`)

`KemSpec/Bytes.lean` has byte, hex and vector-file helpers. `KemSpec/Keccak.lean` is FIPS 202:
Keccak-f[1600], with its ρ offsets and round constants computed as the standard's algorithms
define them, plus SHA3-256, SHA3-512, SHAKE128 and SHAKE256. Each family adds `KemSpec/<Family>.lean`.

## Implementations (`KemImpl/`)

`KemImpl/Keccak.lean` is Keccak-f[1600] and the sponge in the constant-time language. Its
theorems `keccakF_ct` and `shake256_ct` prove it constant time with every input secret. Each
family adds `KemImpl/<Family>.lean`.

## Checks (`KemCheck/`, `vectors/`)

- `vectors/gen_keccak.py` writes SHA-3 and SHAKE vectors from Python's `hashlib`.
- `vectors/gen_kem.sh` builds liboqs's reference code for every KEM covered. It checks liboqs
  against the NIST KAT digests liboqs ships, then runs `vectors/kemvec.c`. That harness
  replaces liboqs's random number generator with SHAKE256 of a fixed label and records every
  request, so a specification can replay key generation and encapsulation exactly. Each vector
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
lake build emit-c && .lake/build/bin/emit-c <dir> && ./ctc/run.sh <dir>
```

prints the registered programs as C and runs the compiler and memcheck checks above.

## Status

The record in `bench/results` lists what each family's check covers and which theorems are proved.
