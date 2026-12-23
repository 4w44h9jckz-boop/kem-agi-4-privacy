# ARM64 machine code from the constant-time IR

## TLDR;

In this README we describe a Lake package for the ARM64 back end of `spec/kem` (PLAN 13). The
goal is to emit ARM64 machine code from the IR of `spec/kem/CT/Lang.lean` in Lean, and to prove
once, for every program, that the code computes what `exec` computes and that its trace depends
only on the IR's trace. Every program that passes `check` would then keep its constant-time
theorem as machine code, and the programs proved equal to their specification would keep that
too.

We TL;DR:
- fetch the trusted ARM64 model of `arm64-semantics` (google-deepmind/code-verification,
  Apache-2.0) at a pinned commit, check every file against `model.lock.json`, and build it with
  Lean v4.36.0, the toolchain of `spec/kem`
- emit every program `spec/kem` prints as C as ARM64 instructions in the model's own syntax
  (`A64/Emit.lean`), and encode them as words (`A64/Encode.lean`)
- check each word two ways: the model's decoder gives back the instruction the emitter chose,
  and `llvm-mc` assembles the printed listing to the same bytes
- check that every instruction is in Arm's `FEAT_DIT` list, as the model defines it, except
  `udiv` for the program's own divisions, which `spec/kem` already makes public, and `brk`
- run small programs under the model, step by step, and compare the final memory with the
  interpreter's final state
- prove, for every program and every input, that the emitted code ends as `run` does and that
  its trace on the model is fixed by the IR's trace (`A64/Proof/`, PLAN 13.3), so each
  `ConstantTime` theorem of `spec/kem` carries over to the machine code
- prove one function that clang 18.1.3 compiles at `-O2`, ML-KEM's 32-word conditional copy,
  correct and constant-time on the same model (`A64/Clang/`, PLAN 13.6)

## The model

The model executes bytes: an instruction is fetched from memory as a 32-bit word and decoded by
the model's trusted decoder, then executed by `execInstPure` (`Arm64/Trusted/ISA/Eval.lean`). The
step relation is `Arm64.Step` (`Arm64/Trusted/ISA/Semantics.lean`). Each step also yields leakage
events (`Arm64/Trusted/Linux/Effects.lean`): the `pc`, the outcome of each conditional branch,
the address and width of every load and store, the operands of `udiv`, and the operands of any
instruction outside Arm's `FEAT_DIT` list. These are close to the IR's trace (branch, array
index, operands of variable-time operations).

The model is part of what a theorem here trusts, with the Lean kernel. Its authors test it
against LLVM, Unicorn and Arm's Sail model (`arm64-semantics/Arm64/TESTING.md` upstream); that
testing is not re-run here.

## The emitter

A program becomes one function with no stack frame. `x0` points to a context block, the only
memory the code touches: one 8-byte slot per variable, three hidden slots per loop nesting depth,
then each array at a fixed offset with a fixed capacity. `x1` to `x15` hold the intermediate
values of an expression, `x16` an array's address, `x17` scratch, and `x30` the return address.
Branches are relative, so the code runs wherever it is loaded.

Each construct follows `CT.run`:
- the operations map to `add sub mul umulh and orr eor lslv lsrv asrv udiv`, with `msub` after
  `udiv` for the remainder, `orn` for complement and `sub` from `xzr` for negation. ARM64's shifts
  take the amount mod 64 and its `udiv` returns 0 on division by zero, as `UInt64` does in Lean
- a load past an array's capacity gives 0 without a branch (two `csel`s), as the interpreter
  gives 0 past an array's end
- a store past an array's capacity runs `brk #1`. The interpreter grows the array instead, so
  each capacity is the size the interpreter's run reached, as for the C printer
- a `for` loop evaluates its bounds once, keeps the count and the iteration number in its hidden
  slots, and sets the loop variable before each iteration; a `while` loop checks its fuel before
  its condition

The emitter refuses, with a message, an expression that needs more than 15 registers, more than
4,096 slots, or a branch that does not reach.

Every instruction the emitter writes is in Arm's `FEAT_DIT` list, the instructions whose timing
does not depend on their data when `PSTATE.DIT` is set, as the model's `isDitCovered` defines
it, except two. One is `udiv`, for the IR's `/` and `%`: `spec/kem`'s default leakage model
already counts division as variable-time, so a program that passes `check` divides only public
values. The other is the `brk #1` of a store past a capacity, which depends only on an index, and
`check` makes indices public. `emitWith` refuses any other instruction outside the list, and
counts the `udiv`s against the program's `/` and `%`.

## What we found

`emit-a64` emits the 32 programs `spec/kem/ctc/` compiles besides its negative controls (the
three Keccak programs, and key generation, encapsulation and decapsulation of one parameter set
per family), the two negative controls, and seven tests. Every one compiles, every word decodes
to the instruction the emitter chose, and every listing assembles with `llvm-mc` (LLVM 18.1.3)
to the same bytes (`bench/results/2026-12-18-a64-emit.json`, at b080806). The 32 programs come
to 802,241 instructions; the largest is X-Wing's decapsulation, at 119,712 instructions (478,848
bytes). They need at most 10 of the 15 expression registers (HQC-1's decapsulation and Classic
McEliece's encapsulation) and 1,177 slots, and the longest branch, in CSIDH-512, spans 90,302
instructions, where a conditional branch reaches 262,143. Every instruction is in Arm's
`FEAT_DIT` list but 60 `udiv`s, in the ML-KEM and X-Wing programs and BIKE's key generation, one
for each of their `/` and `%`, and the `brk #1`s of the store checks. The record at 11e1c32
(`bench/results/2026-12-18-a64-emit-2.json`) adds ML-KEM-1024's three programs, for 13.4: 35
programs, 846,976 instructions and 84 `udiv`s, with the same checks passing. The record at 24934bc
(`bench/results/2026-12-22-a64-emit.json`) gives the same counts for every program. Since then
PLAN 16.3 (X25519 in five limbs of 51 bits) and PLAN 16.6 (ML-KEM's and X-Wing's Keccak on 25
lane variables) changed the ML-KEM, X25519 and X-Wing programs. At e49eff1
(`bench/results/2026-12-23-a64-emit.json`) the 35 programs come to 731,446 instructions, with
the same checks passing. The largest is now CSIDH-512's key generation, at 95,853 instructions
(383,412 bytes), no program needs more than 887 slots, and the only `udiv`s are the 4 of BIKE's
key generation, since the ML-KEM and X-Wing programs no longer use `/` or `%`. The registers
and the longest branch are as above.

The tests and the two negative controls run under the model and end with the interpreter's
final state: every operation on edge-case operands, loops with no iterations or with bounds near
`2^64`, while loops that stop on their fuel or on their condition, loads past a capacity, arrays
at large offsets, and an expression that needs all 15 registers. An expression that needs 16 does
not compile, and a store past a capacity stops the machine at `brk #1`.

The 32 programs do not run under the model here. Its memory is a function, and each store wraps
the previous one, so each step gets slower as the run goes on, and a run's time grows with the
square of its stores. Lemmas that say what each instruction does to memory would let the runner
keep memory flat, and 13.3 needs them anyway. Whole programs run under `qemu-aarch64` instead.

`qemu.py` links each ML-KEM and X-Wing program with `stub.s`, a start-up stub with no libc, and
runs it under `qemu-aarch64` 8.2.2 on liboqs 0.16.0's, NIST ACVP's and X-Wing draft-06's vectors
(PLAN 13.4). Every vector gives the expected outputs: 28, 28 and 16 for each ML-KEM parameter
set's key generation, encapsulation and decapsulation, and 3 for each of X-Wing's
(`bench/results/2026-12-23-a64-qemu.json`, at e49eff1). Times per call under qemu, median of 5
runs of 100 calls, next to `spec/kem/rust`'s crate built for `aarch64-unknown-linux-musl` under
the same qemu:

| program | emitted (µs) | Rust crate (µs) | ratio |
|---|---|---|---|
| ML-KEM-768 keygen | 1,835.4 | 421.2 | 4.36 |
| ML-KEM-768 encaps | 1,949.6 | 467.2 | 4.17 |
| ML-KEM-768 decaps | 2,183.2 | 536.0 | 4.07 |
| ML-KEM-1024 keygen | 3,043.8 | 707.4 | 4.30 |
| ML-KEM-1024 encaps | 3,161.4 | 1,720.4 | 1.84 |
| ML-KEM-1024 decaps | 3,334.9 | 840.8 | 3.97 |
| X-Wing keygen | 2,436.7 | 499.2 | 4.88 |
| X-Wing encaps | 3,110.3 | 616.0 | 5.05 |
| X-Wing decaps | 5,252.7 | 1,130.7 | 4.65 |

The stub and the vectors are the ones `2026-12-18-a64-qemu.json` ran (at ac24590, 3.0 to 4.4
times the crate's time). Since then the crate got faster with PLAN 16.2, and PLAN 16.3 and 16.6
changed the emitted code and the crate, which is printed from the same programs. In this run the
crate's ML-KEM-1024 encapsulation took 1,720.4 µs, against 707.4 µs for its key generation and
840.8 µs for its decapsulation, which gives that row its low ratio.

Note that qemu-user translates the code to x86-64, so these times compare the two under the same
emulator only; they say nothing about ARM64 hardware, nor about timing in the constant-time
sense, which is the proof's.

## The proof

`A64/Proof/Main.lean` states what the emitter guarantees, for every IR program `s` that
`compile` accepts and every IR state `σ`. A `Frame` fixes where the code, the context block and
the return address are, and the memory at the call; `Frame.WF` is what the caller provides: the
code fetches back as `compile`'s instructions (`fetch_of_enc` derives this from the encoder's
bytes at an aligned, executable address), the block is mapped read-write and does not overlap
the code, nothing wraps the address space, and nothing executable sits at the return address.
The machine starts at the first instruction with `PSTATE.DIT` set, `x0` at the block, `x30` at
the return address, and the block holding `σ` (`Inv`, `Enc`).

- `emit_correct`: some run stops, and every run that stops either returns with the block holding
  `run s σ`, memory outside the block unchanged and no `.varTime` effect, or, when a store of
  the IR's run goes past its array's capacity, ends at `brk #1` (exit status 101)
- `emit_trace`: two inputs with equal IR traces give equal machine traces: the same `pc`s,
  branch outcomes, load and store addresses and `udiv` operands
- `emit_ct`: for a program with a `ConstantTime .std` theorem, two inputs that agree on the
  public part give traces the model calls constant-time equivalent (`ctTraceEquiv`)
- `emit_correct_layout`, `emit_ct_layout`: the same for the layout `emit-a64` uses
- `mlkem768_decaps_machine_ct` (`A64/Proof/Families.lean`): ML-KEM-768 decapsulation's
  constant-time theorem, carried over to its machine code. Every other program follows the same
  line with its own theorem, and `emit_correct_layout` turns each theorem about `run` into one
  about the final memory

The proof is a simulation of two runs at once, by induction on the program (`Sim.lean`), over
one lemma per instruction form (`Machine.lean`) and the memory lemmas (`Mem.lean`, `Block.lean`).
Each step of the run is the only step the model allows from its state, so the result holds for
every run of the model that stops (`Run.unique`). `decode_enc` (`Decode.lean`) proves that the
model's decoder gives back each instruction the encoder writes. Every theorem rests on
`propext`, `Classical.choice` and `Quot.sound` only; no `sorry`, `native_decide` or
`bv_decide`. The record at e49eff1 (`bench/results/2026-12-23-a64-emit.json`) prints the axioms
of all 324 theorems in `A64/`, those of 13.6 included, after a cold build of `A64` in 37 s.

## A function compiled by clang

`A64/Clang/` proves one function that clang compiles, instead of our emitter (PLAN 13.6). The
function is `cmov32`, the IR program for step 10 of ML-KEM decapsulation: it copies the 32 words
of `x` into `r` when `c` is 1 and keeps `r` when `c` is 0, with a mask and no branch on `c`.
`print-clang` prints it with `spec/kem`'s C printer (value barrier on), and `clang.py` compiles it
with clang 18.1.3 at `-O2 -ffreestanding --target=aarch64-linux-gnu` and checks that `.text` is
the 15 words of `A64/Clang/Code.lean`. `decode_words` proves that the model decodes them to the
instructions listed there.

For a call where `x0`, `x1` and `x2` point at `c`, `r` and `x`, the code sits at an executable
address, `r` is mapped read-write and apart from the code and from `x`, and nothing executable
sits at the return address (`Call.WF`), `A64/Clang/Proof.lean` proves:

- `cmov32_run`: the code returns with `r[j] = r[j] ^^^ ((0 - c) &&& (x[j] ^^^ r[j]))` for every
  `j < 32`, memory outside `r` and every permission unchanged, and `x13` to `x30` and `sp`
  unchanged
- `cmov32_unique`: every run that stops ends there, with the trace `trace A`
- `cmov32_ct`: two calls with the same addresses give equal traces, with no effect of unknown
  timing, whatever `c`, `r` and `x` hold. `trace A` depends only on the addresses
- `cmov32_ir`: for `c` in {0, 1}, `r` ends as the IR's `run cmov32` leaves it
- `fetch_of_words`: the 15 words, placed at an aligned, executable address, fetch as the
  instructions

The proof walks the three steps before the loop, 32 passes of 11 steps, and the return, over
per-instruction lemmas (`A64/Clang/Steps.lean`). It holds for these 15 words only: another
clang version or flag gives other words, and `clang.py` then fails. The record at 11e1c32 runs
`clang.py` and prints the theorems' axioms.

## Running it

```
cd spec/a64
python3 -I fetch.py           # the model into .deps/, checked against model.lock.json
lake build                    # the model, spec/kem's programs and A64
lake build emit-a64
.lake/build/bin/emit-a64 out  # listings, code and manifest.tsv; --no-families for the small set
python3 -I check.py out       # llvm-mc against the emitter's bytes
```

`spec/kem` must be built first (`lake build` in `spec/kem`). From the repository root,
`python3 -I spec/a64/record.py LAKE OUT.json` runs all of this from a clean commit and writes a
record. `python3 -I spec/a64/qemu.py OUT VECTORS --rust` runs the ML-KEM and X-Wing programs
under `qemu-aarch64` on `spec/kem`'s vectors and writes a record (`--dry` writes none). After `lake build print-clang`, `python3 -I spec/a64/clang.py` from the root checks
the clang function's words.

## Files

- `fetch.py`, `model.lock.json`: the pinned commit, the paths fetched (a shallow, sparse checkout),
  and the sha256 of each of the 133 files
- `lakefile.toml`: the package, with the model and `spec/kem` as path requirements
- `A64/Smoke.lean`: the instruction words `llvm-mc` gives for the forms the emitter uses, and the
  kernel-checked theorem that the model decodes each of them (PLAN 13.1)
- `A64/Encode.lean`: the encoder and the listing printer, for the forms the emitter uses
- `A64/Emit.lean`: the layout of the context block and the emitter
- `A64/Run.lean`: `step`, one step of `Arm64.Step` as a function (`step_sound`), the starting
  memory, and the comparison with the interpreter
- `A64/Harness.lean`, `A64/Tests.lean`, `A64/Entries.lean`, `EmitA64.lean`: the programs, their
  inputs and `emit-a64`
- `A64/Proof/`: the proof (`Main.lean` for the statements), and `A64/Proof.lean`
- `A64/Clang/`, `PrintClang.lean`, `clang.py`: the clang function, its proof (PLAN 13.6), its C
  source and the check of clang's words
- `check.py`: the `llvm-mc` check; `record.py`: the record
- `stub.s`, `qemu.py`: the start-up stub and the qemu run (PLAN 13.4)

## What it does not cover

- programs `compile` refuses (an expression that needs 16 registers, more than 4,096 slots, a
  branch that does not reach). The theorems assume `compile` succeeded, as it does for every
  program above
- whether the model matches a CPU. A proof about the model says nothing about a core where it
  is wrong
- `PSTATE.DIT`. The code does not set it; the caller sets it before the call, on a core that has
  `FEAT_DIT`
- speed. The code keeps every variable in memory and is not tuned: about 1.8 to 5.0 times the
  Rust crate's time under qemu. No time on ARM64 hardware
- speculation, caches and power, as in `spec/kem`
