# x86-64 machine code from the constant-time IR

## TLDR;

In this README we describe the x86-64 back end of `spec/kem` (PLAN 13.5), next to the ARM64 one
in `spec/a64`. It emits x86-64 machine code from the IR of `spec/kem/CT/Lang.lean` in Lean,
checks the bytes against LLVM and against the decoder of note 000015 of anthropics/crypto-notes,
runs the small programs under the x86-64 model of `x86lean`, and runs every program natively.
Two theorems cover every program the emitter accepts. Against `x86lean`, the emitted function
computes what the IR computes (PLAN 13.7, `X64/Proof/`): run under `X86.runP` it stops, either
after returning with the context block holding what the IR's `run` computes, or at `ud2` when a
store goes past its array's capacity, and memory outside the block and the 48 bytes below `rsp`
is as it was. On note 000015's processor model, whose steps yield the events an observer of
timing sees, the code leaks only what the IR trace records (PLAN 13.8, `X64/Leak/`): two runs
from blocks that hold IR states with equal IR traces give the same events under the note's
standard observer. With `spec/kem`'s constant-time theorems, two inputs that agree on the public
names give the same events.

We TL;DR:
- fetch `x86lean` (bitminetech/x86lean, Apache-2.0, Lean core only) at a pinned commit, patch
  one proof step so that it builds with Lean v4.36.0, the toolchain of `spec/kem`, and check
  every file against `model.lock.json`
- fetch note 000015's processor model (anthropics/crypto-notes, MIT or CC0) at a pinned commit,
  which builds unchanged with v4.36.0, and check every file against `isa.lock.json`
- emit every program `spec/kem` prints as C, and ML-KEM-1024's three, as x86-64 instructions in
  the model's syntax (`X64/Emit.lean`), and encode them as bytes (`X64/Encode.lean`)
- check the bytes two ways: `llvm-mc` assembles the printed listing to the same bytes, and
  `llvm-objdump` reads the bytes back as the listing's instructions
- check that the note's decoder reads every instruction's bytes as the instruction the leakage
  theorem is about, except `ud2` and `sar` by `cl`, which it has no row for
- check that every instruction is a data instruction in Intel's list of instructions with data
  operand independent timing (DOIT), control flow on public values, a `div` for each of the
  program's divisions, which `spec/kem` makes public, or the `ud2` of a store check
- run the small programs under the model and compare the final memory with the interpreter's,
  and run every program natively from the same starting block and compare the final block with
  the interpreter's
- run ML-KEM-768, ML-KEM-1024 and X-Wing natively on published vectors and time them next to
  the Rust crate `spec/kem` generates (`native.py`)
- prove that the emitted code computes what the IR computes on `x86lean`, and that its events
  on the note's model are fixed by the IR trace

## The models

`x86lean` models an x86-64 instruction as an operation and its encoded length (`X86.Instr`). It
does not decode bytes: its trust base takes the decoding from Intel's XED (`TRUSTBASE.md`
upstream). A program is a list of instructions at addresses, and `X86.runP` runs it step by step
until the machine stops or leaves the code. Memory is an association list over a zero
background.

The model is part of what a run under it trusts. The pinned commit, the fetched paths and the
sha256 of each file are in `model.lock.json`. On v4.36.0 one proof in `X86/Theorems.lean` fails,
and `v4.36.patch` replaces that one step with a proof of the same statement.

Note 000015 of anthropics/crypto-notes (MIT or CC0) models x86-64 and AArch64 for timing. A
step (`Isa.Core.step`) runs the instruction at an address and yields an event: the address of
the instruction, the address, size and direction of its access to memory, and the words on
which time may depend that the observer's rules name. The values the architecture leaves
unspecified, such as the flags after `shl` or `mul`, come from an argument of the step, so a
theorem about runs holds for any of them. The standard observer (`Observer.standard`) has ten
of the note's rules, and two of them concern this code. The division rule shows a `div`'s
dividend and divisor. The reload rule shows the word that a `mov` of 32 or 64 bits loads from a
register plus a constant, and the word a `pop` loads; the note bases it on measurements on Ice
Lake (its README, not re-run here). `fetch_isa.py` fetches the model's modules and its x86-64
decoder at commit a9d52cd as a shallow, sparse checkout, and `isa.lock.json` holds the sha256
of each file. The note pins Lean v4.34.1, and these modules build unchanged with v4.36.0.

## The code

The code is one function with the System V calling convention and no stack frame. `rdi` points
to a context block that holds one 8-byte slot per variable and each array at a fixed offset with
a fixed capacity, the same layout as `spec/a64`'s. Then:

- `rsi`, `r8` to `r11`, `rbx`, `rbp` and `r12` to `r15` hold the intermediate values of an
  expression, one register per depth; `rax`, `rcx` and `rdx` are scratch. An expression that
  needs more than 11 registers is refused at compile time
- the function pushes the callee-saved registers its code uses. Before `ret` it copies `rsp` to
  `rax`, loads each register back from `[rax*1 + 8 k]` and adds the pushes' bytes to `rsp`
- every load has an index register. A slot is stored to as `[rdi + off]` and loaded from as
  `[rdi*1 + off]`, with `rdi` as an index and no base, and an array word is `[rdi + 8 i + off]`.
  None of the loads is a plain load in the sense of the reload rule, which a `pop` is at any
  address (PLAN 13.8)
- `mulhi` is `mul`, and shifts take their amount from `cl`, which the CPU takes mod 64, as the
  IR does
- `/` and `%` are `div`, which faults on zero, so the code tests the divisor first and skips the
  `div` when it is zero, giving what the IR gives. The branch depends on the divisor only, which
  is public
- a load past an array's capacity gives 0 through two `cmov`s, with no branch, as the
  interpreter does; a store past it ends at `ud2` (SIGILL)
- every branch uses the 32-bit form, written `{disp32}` in the listing so that `llvm-mc` does
  not shorten it

## What we found

`emit-x64` emits the 32 programs `spec/kem` prints as C, ML-KEM-1024's three, the two negative
controls and eight tests (`bench/results/2026-12-23-x64-emit.json`, at e49eff1). The Keccak and
family programs come to 699,197 instructions and 3,900,692 bytes; the largest is CSIDH-512's key
generation, at 92,592 instructions (519,416 bytes). They need at most 10 of the 11 expression
registers and 887 slots, and run 4 `div`s, all in BIKE's key generation. Every listing assembles
with `llvm-mc` (LLVM 18.1.3) to the encoder's bytes, `llvm-objdump` reads every program back as
the listing's instructions, note 000015's decoder reads every instruction's bytes as the
instruction the leakage theorem is about, except `ud2` and `sar` by `cl`, and every
instruction's length in the model's syntax is its encoding's. The tests and the negative controls
run under the model and end as the interpreter does; an expression that needs 12 registers is
refused, and a store past a capacity stops at `ud2`.

`native.py` links each program with `stub.s`, a start-up stub with no libc, and runs it on this
machine (`bench/results/2026-12-23-x64-native.json`, at e49eff1). Every ML-KEM-768, ML-KEM-1024 and
X-Wing vector gives the expected outputs, and all 43 programs `emit-x64` ran under the
interpreter, the families' included, end natively with the interpreter's variables and arrays.
Times per call, median of 5 runs of 100 calls, next to `spec/kem/rust`'s crate on the same
machine (an Intel Xeon at 2.1 GHz):

| program | emitted (µs) | Rust crate (µs) | ratio |
|---|---|---|---|
| ML-KEM-768 keygen | 499.7 | 143.5 | 3.48 |
| ML-KEM-768 encaps | 535.6 | 148.4 | 3.61 |
| ML-KEM-768 decaps | 576.9 | 168.5 | 3.42 |
| ML-KEM-1024 keygen | 805.6 | 238.3 | 3.38 |
| ML-KEM-1024 encaps | 781.7 | 249.1 | 3.14 |
| ML-KEM-1024 decaps | 808.5 | 272.9 | 2.96 |
| X-Wing keygen | 610.2 | 192.1 | 3.18 |
| X-Wing encaps | 715.3 | 246.4 | 2.90 |
| X-Wing decaps | 1,416.0 | 403.4 | 3.51 |

At 625533f the code ran at 2.8 to 4.3 times the crate's time (`2026-12-18-x64-native.json`); the
crate got faster after that with PLAN 16.2.

The counts and times above come from the code after PLAN 13.8, which changed every load of a
slot to the indexed form and the epilogue from `pop`s to indexed loads. Each load of a slot now
has a SIB byte and a 32-bit displacement, and each function that saves registers adds a `mov`
and an `add` to its return, so the code is longer. PLAN 16.3 (X25519 in five limbs of 51 bits)
and PLAN 16.6 (ML-KEM's and X-Wing's Keccak on 25 lane variables) changed the ML-KEM, X25519 and
X-Wing programs, and the crate printed from them. At 24934bc, before these three, the Keccak and
family programs came to 806,273 instructions and 4,308,465 bytes with 84 `div`s
(`2026-12-22-x64-emit.json`), and the code ran at 2.7 to 4.9 times the crate's time
(`2026-12-22-x64-native.json`).

## Running it

```
cd spec/x86
python3 -I fetch.py           # the model into .deps/, patched and checked against model.lock.json
python3 -I fetch_isa.py       # note 000015's model into .deps/, checked against isa.lock.json
lake build                    # the models, spec/kem's programs and X64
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
meaningful on an otherwise idle machine. `check.py OUT --json FILE` writes the LLVM checks as a
record.

## The proof

`X64/Proof/Main.lean` has `emit_correct`. Take code that `compile` returned, sitting in a model
program at its encoded lengths (`CodeAt`), run from its first instruction with `rdi` pointing at a
block that holds an IR state (`Enc`), `rsp` pointing at a canonical return address with no
instruction, and the 56 bytes from `rsp - 48` outside the block. Then some number of steps stops
the machine, and every run that stops stops there. If every store of the IR run fits its array,
it has returned (`rip` at the return address, `rsp` 8 above) and the block holds the IR's final
state; otherwise it stopped at `ud2`. `emit_correct_layout` is the same for `layout`, and
`emit_correct_stub` at the addresses `X64/Run.lean` uses. The proof follows `spec/a64`'s: a
simulation per expression and statement (`Expr.lean`, `Stmt.lean`), loops by induction on the
iterations or fuel left (`Loop.lean`), then the prologue, body, epilogue and `ret`. `Basic.lean`
states the relation. The theorems rest on `propext`, `Classical.choice` and `Quot.sound`. The
model is trusted as above, including its encoded lengths.

`X64/Leak/Main.lean` has `emit_trace` (PLAN 13.8), on note 000015's model. The code `compile`
returned sits in the model's environment at its encoded lengths, each instruction read through
`isaInstr` (`X64/Isa.lean`, `CodeAt`). Two machine states start at its first instruction with
`rdi` pointing at a block that holds an IR state (`Enc`), `rsp` pointing at a return address
where the environment has no instruction, and the 56 bytes from `rsp - 48` outside the block.
If the two IR states have equal IR traces under `LeakModel.std`, then whatever unspecified
values the two runs take, both stop after the same number of steps with the same list of
events (`Both`). Either both return, each block holding the IR's final state, or both stop at
`ud2`. The other registers and the rest of memory may differ between the two states, the
caller's callee-saved registers included. `emit_trace_stopped` says that any two runs that stop
have the same events, and `emit_ct` gives such runs for a program with a `ConstantTime .std`
theorem and two IR states that agree on what its policy makes public (`LowEq`).

The proof runs the two machines side by side over the IR's statements, as `spec/a64`'s does
(`Expr.lean`, `Stmt.lean`, `Loop.lean`), over one lemma per instruction form (`Step.lean`). Each
of those reads the instruction's meaning from the note's `sem` and checks what the standard
observer is shown. The events of straight-line code are written out in what the two runs
share: the addresses of the instructions, the block's address, the index of each array access
and the operands of each division, which the IR trace records. A branch goes the same way in
both runs because the IR trace records its condition. `Mem.lean` has the block's memory on the
note's byte-addressed memory. These theorems rest on the same three axioms.

## Files

- `fetch.py`, `model.lock.json`, `v4.36.patch`: the pinned commit, the paths fetched (a shallow,
  sparse checkout), the patch, and the sha256 of each file after it
- `fetch_isa.py`, `isa.lock.json`: note 000015's model, the pinned commit, the paths fetched (a
  shallow, sparse checkout) and the sha256 of each file
- `lakefile.toml`: the package, with the two models and `spec/kem` as path requirements
- `X64/Smoke.lean`: imports the two models and `spec/kem`'s IR together
- `X64/Encode.lean`: the encoder and the AT&T listing printer, for the forms the emitter uses
- `X64/Emit.lean`: the emitter, and the instruction classes the check uses (`isDoitData`,
  `isControl`)
- `X64/Run.lean`: the code placed in a model program, the System V call's starting state, and
  `runCount`, which is `runP` with a step count (`runCount_fst`)
- `X64/Harness.lean`, `X64/Tests.lean`, `X64/Entries.lean`, `EmitX64.lean`: the programs, their
  inputs and `emit-x64`
- `check.py`: the LLVM checks; `stub.s`, `native.py`: the native harness and its record
- `X64/Isa.lean`: each emitted form as an instruction of note 000015's model (`isaInstr`), and
  the check against the note's decoder (`decodeOk`)
- `X64/Proof.lean`, `X64/Proof/`: the proof that the emitter is correct for values (PLAN 13.7);
  `Layout.lean` is `spec/a64`'s, with the namespace changed
- `X64/Leak.lean`, `X64/Leak/`: the proof that the code's events on note 000015's model are
  fixed by the IR trace (PLAN 13.8)

## What it does not cover

- the System V register contract. The theorem gives back `rsp` and returns to the caller, but it
  does not prove that the callee-saved registers come back; the model runs check that
  (`abiCheck`)
- the runner's starting state. The theorem assumes the code sits in the program at its encoded
  lengths and the block holds the IR state; that `place` and `start` give such a state is checked
  by the model runs, not proved
- the DOIT list. `isDoitData` is written from Intel's list and not checked against it by a
  tool. The code does not set `DOITM`, the bit that some cores need before the DOIT timing
  applies. It is bit 0 of the model-specific register IA32_UARCH_MISC_CTL, which only privilege
  level 0 can write, so the operating system sets it, on a core that has it
  (`spec/kem/rust/README.md`, "Processor modes")
- other observers. `emit_trace` is for the note's standard observer. The note's `shiftCount` and
  `highHalves` rules, which the standard observer leaves out, would show the counts of the
  shifts by `cl` and the factors of `mul` and `imul`, and the theorem says nothing under them
- the decoder. `emit_trace` is about the instructions `isaInstr` gives. That the bytes are those
  instructions is checked by running the note's decoder on every emitted instruction, which has
  no row for `ud2` and `sar` by `cl` at the pinned commit; for those two it rests on `isaInstr`
- the two models against each other. `emit_correct` is on `x86lean` and `emit_trace` on the
  note's model, and that they agree is not proved. `emit_trace` also says, on the note's model,
  that a run that returns leaves the IR's final state in the block
- whole KEM programs under the model. Each store adds to the memory's list and each load reads
  through it, so a run's time grows with the square of its stores; they run natively instead
- speed. The code keeps every variable in memory and is not tuned: about 2.9 to 3.6 times the
  Rust crate's time
- speculation, caches and power, as in `spec/kem`
