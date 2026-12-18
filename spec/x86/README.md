# x86-64 machine code from the constant-time IR

## TLDR;

In this README we describe the x86-64 back end of `spec/kem` (PLAN 13.5), next to the ARM64 one
in `spec/a64`. It emits x86-64 machine code from the IR of `spec/kem/CT/Lang.lean` in Lean,
checks the bytes against LLVM, runs the small programs under the x86-64 model of `x86lean`, and
runs every program natively. Note that nothing here is proved yet: unlike `spec/a64`, there is
no theorem that the emitted code computes what the IR computes, and the model has no leakage
trace to state constant time on.

We TL;DR:
- fetch `x86lean` (bitminetech/x86lean, Apache-2.0, Lean core only) at a pinned commit, patch
  one proof step so that it builds with Lean v4.36.0, the toolchain of `spec/kem`, and check
  every file against `model.lock.json`
- emit every program `spec/kem` prints as C, and ML-KEM-1024's three, as x86-64 instructions in
  the model's syntax (`X64/Emit.lean`), and encode them as bytes (`X64/Encode.lean`)
- check the bytes two ways: `llvm-mc` assembles the printed listing to the same bytes, and
  `llvm-objdump` reads the bytes back as the listing's instructions
- check that every instruction is a data instruction in Intel's list of instructions with data
  operand independent timing (DOIT), control flow on public values, a `div` for each of the
  program's divisions, which `spec/kem` makes public, or the `ud2` of a store check
- run the small programs under the model and compare the final memory with the interpreter's,
  and run every program natively from the same starting block and compare the final block with
  the interpreter's
- run ML-KEM-768, ML-KEM-1024 and X-Wing natively on published vectors and time them next to
  the Rust crate `spec/kem` generates (`native.py`)

## The model

`x86lean` models an x86-64 instruction as an operation and its encoded length (`X86.Instr`). It
does not decode bytes: its trust base takes the decoding from Intel's XED (`TRUSTBASE.md`
upstream). A program is a list of instructions at addresses, and `X86.runP` runs it step by step
until the machine stops or leaves the code. Memory is an association list over a zero
background.

The model is part of what a run under it trusts. The pinned commit, the fetched paths and the
sha256 of each file are in `model.lock.json`. On v4.36.0 one proof in `X86/Theorems.lean` fails,
and `v4.36.patch` replaces that one step with a proof of the same statement.

## The code

The code is one function with the System V calling convention and no stack frame. `rdi` points
to a context block that holds one 8-byte slot per variable and each array at a fixed offset with
a fixed capacity, the same layout as `spec/a64`'s. Then:

- `rsi`, `r8` to `r11`, `rbx`, `rbp` and `r12` to `r15` hold the intermediate values of an
  expression, one register per depth; `rax`, `rcx` and `rdx` are scratch. The function saves
  and restores only the callee-saved registers its code uses. An expression that needs more
  than 11 registers is refused at compile time
- `mulhi` is `mul`, and shifts take their amount from `cl`, which the CPU takes mod 64, as the
  IR does
- `/` and `%` are `div`, which faults on zero, so the code tests the divisor first and skips the
  `div` when it is zero, giving what the IR gives. The branch depends on the divisor only, which
  is public
- a load past an array's capacity gives 0 through two `cmov`s, with no branch, as the
  interpreter does; a store past it ends at `ud2` (SIGILL)
- every branch uses the 32-bit form, written `{disp32}` in the listing so that `llvm-mc` does
  not shorten it

## Running it

```
cd spec/x86
python3 -I fetch.py           # the model into .deps/, patched and checked against model.lock.json
lake build                    # the model, spec/kem's programs and X64
lake build emit-x64
```

Then, from the repository root:

```
spec/x86/.lake/build/bin/emit-x64 OUT    # --no-families for the small set; --model-fuel=N also
                                         # runs the Keccak programs under the model
python3 -I spec/x86/check.py OUT         # llvm-mc and llvm-objdump against the encoder's bytes
python3 -I spec/x86/native.py OUT VECTORS --rust
```

`spec/kem` must be built first (`lake build` in `spec/kem`). `VECTORS` is `spec/kem`'s vector
root, as for `spec/a64/qemu.py`. `native.py` writes `bench/results/<date>-x64-native.json` on a
committed tree; with `--dry` it runs every check and writes nothing. Its times are only
meaningful on an otherwise idle machine.

## Files

- `fetch.py`, `model.lock.json`, `v4.36.patch`: the pinned commit, the paths fetched (a shallow,
  sparse checkout), the patch, and the sha256 of each file after it
- `lakefile.toml`: the package, with the model and `spec/kem` as path requirements
- `X64/Smoke.lean`: imports the model and `spec/kem`'s IR together
- `X64/Encode.lean`: the encoder and the AT&T listing printer, for the forms the emitter uses
- `X64/Emit.lean`: the emitter, and the instruction classes the check uses (`isDoitData`,
  `isControl`)
- `X64/Run.lean`: the code placed in a model program, the System V call's starting state, and
  `runCount`, which is `runP` with a step count (`runCount_fst`)
- `X64/Harness.lean`, `X64/Tests.lean`, `X64/Entries.lean`, `EmitX64.lean`: the programs, their
  inputs and `emit-x64`
- `check.py`: the LLVM checks; `stub.s`, `native.py`: the native harness and its record

## What it does not cover

- a proof. The emitter is not proved correct against the model; the only theorem is
  `runCount_fst`. The proof for `spec/a64` (PLAN 13.3) is the template
- the DOIT list. `isDoitData` is written from Intel's list and not checked against it by a
  tool. The code does not set `DOITM`, the bit that some cores need before the DOIT timing
  applies; the caller sets it, on a core that has it
- leakage. The model has no trace of addresses or branches, so constant time rests on the IR's
  theorem and on the instruction check above
- whole KEM programs under the model. Each store adds to the memory's list and each load reads
  through it, so a run's time grows with the square of its stores; they run natively instead
- speed. The code keeps every variable in memory and is not tuned
- speculation, caches and power, as in `spec/kem`
