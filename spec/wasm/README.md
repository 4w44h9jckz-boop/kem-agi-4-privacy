# Verified WebAssembly from the constant-time IR

## TLDR;

In this README we describe the WebAssembly back end of `spec/kem` (PLAN 14). An emitter written
in Lean turns `spec/kem`'s constant-time programs into Wasm modules, and a proof checked by
Lean's kernel says what those modules do under a Lean semantics of the Wasm subset they use.
ML-KEM-1024 is the pilot: from FIPS 203 in Lean to the bytes of three modules, every link is a
theorem or a file a person reads, and no vendor library and no C or Rust compiler sits in
between (Lean's own compiler builds the emitter). AI agents wrote the semantics, the emitter and the proofs; the kernel checked them.

We TL;DR:
- write a semantics of the Wasm subset in Lean core (`Wasm/`), with a decoder for the binary
  format, and run the WebAssembly specification's own tests under it: of the commands whose
  module is in the subset, 2,789 pass and none fails; and run it against V8 on 7,000 modules
  that `wasm-tools smith` generates from fixed seeds: no difference on 28,612 calls
- emit every program `spec/kem` prints as C, and ML-KEM-1024's three, as Wasm modules
  (`WasmEmit/`), check them with `wasm-tools`, and run them in Node's V8 on liboqs's, NIST
  ACVP's and X-Wing draft-06's vectors, every vector passing
- prove the emitter once (`WasmProof/`): for every program it accepts, the module computes what
  the IR computes, its trace is fixed by the IR's, it is constant time when the IR program is,
  and its bytes decode back to it
- join that proof with `spec/kem`'s ML-KEM-1024 theorems: the modules return on every input of
  the right sizes, their outputs are FIPS 203's when each matrix entry samples within 1,029
  SHAKE128 blocks, and two runs that agree on the public inputs leak the same trace
- test `KemSpec.MLKEM` against a second Lean reading of FIPS 203, Axiom's (`spec/xcheck`): no
  difference on 168,669 comparisons

## The chain

For ML-KEM-1024, each step is a Lean theorem, except the first and the last two, which a person
reads:
- `KemSpec.MLKEM` is FIPS 203 in Lean, checked on vectors and against Axiom's reading
- the IR programs compute it (`mlkem_keyGen`, `mlkem_encaps`, `mlkem_decaps` in `spec/kem`) and
  are constant time (`mlkem1024_*_ct`)
- the emitted module computes what the IR computes, with a trace fixed by the IR's
  (`emit_correct`, `emit_trace`, `emit_ct`)
- the bytes decode to the module the emitter built (`decode_encode`)
- the semantics (`Wasm/`) matches the Wasm specification, which its tests check, and V8 on
  generated modules
- the engine that runs the module (V8 here) and the 71 lines of `run.mjs` that copy bytes in and
  out

libcrux, liboqs, rustc, LLVM and wasm-bindgen are not on that list. liboqs's and ACVP's vectors
are tests only.

## The semantics

`Wasm/Syntax.lean` follows Section 2 of the specification for the subset: `i32` and `i64`, one
memory, functions with locals, the control instructions but `call_indirect`, `select`, the
integer operations, the loads and stores of every width, `memory.size` and `memory.grow`. `Wasm/Num.lean` defines the integer
operations on `Nat` as Section 4.3.2 writes them and proves that they agree with `UInt64` and
`UInt32`. `Wasm/Exec.lean` is an interpreter with fuel. It returns the values, a trap or an
exhausted fuel, and a trace of branch outcomes, load and store addresses and widths, and the
operands of `div` and `rem`. `Wasm/Binary.lean` decodes the whole binary format and tells bytes
that the specification rejects from valid code outside the subset. `Wasm/Valid.lean` is the
validator.

`spectest.py` fetches `test/core` of WebAssembly/spec (Apache-2.0) at a pinned commit, checks it
against `spectest.lock.json`, converts each script with `wasm-tools json-from-wast` and runs it
(`wasm-spectest`). In the 32 files it uses, 3,622 commands: 2,789 pass, none fails, and 833 are
skipped because the module or function uses something outside the subset (floats and references,
indirect calls, blocks with parameters or several results, globals, tables, imports) or is in
the text format.

## The emitter

`WasmEmit/Emit.lean` compiles a program to one function `run(base : i32)` and one memory. The
context block of `spec/a64` and `spec/x86` lives in linear memory at `base`: one 8-byte slot per
variable, hidden slots for loops, and each array at a fixed offset with a fixed capacity.
Expressions run on the operand stack, so there is no register allocation. `/` and `%` branch on
the divisor, which `spec/kem`'s check makes public, and skip the division when it is 0, as Lean
does. A load past an array's capacity gives 0 through two `select`s with no branch; a store past
it ends at `unreachable`. `WasmEmit/Encode.lean` writes the bytes and `WasmEmit/Wat.lean` the
text format.

## The proof

`WasmProof/Main.lean` states what the emitter guarantees for every program `s` with
`compile L s = .ok M` and every IR state `σ` held in a block at `base` inside a memory of at
most `2^32` bytes:
- `emit_correct`: with enough fuel, `run(base)` returns when every store of the IR's run stays
  below its array's capacity (`fits`) and traps at `unreachable` otherwise; memory outside the
  block is unchanged; on return the block holds `run s σ`; the trace is a function of the IR's
  run (`ST`)
- `emit_trace`: two IR runs with equal traces give Wasm runs with the same result and trace
- `emit_ct`: for a program with a constant-time theorem, two states that agree on the public
  part give the same result and trace
- `decode_encode`: the bytes `encode M` decode to `M`; `encode_size_lt` bounds the size from the
  program, so that the hypothesis `size < 2^32` is checked once per program
- the `_layout` forms of each, for the layout `emit-wasm` uses

The proof is a simulation by induction on the program over one lemma per instruction form, with
the semantics' memory and sequencing lemmas. `WasmProof/MLKEM.lean` joins it with `spec/kem`'s
refinement theorems for ML-KEM-1024:
- `keyGen_wasm_total`, `encaps_wasm_total`, `decaps_wasm_total`: the bytes decode to the
  module; on every input of the right sizes, `run(base)` returns, with memory outside the block
  unchanged; and when each entry of the matrix is sampled within the programs' bound on
  SHAKE128 blocks (`MatrixWithin`), the block holds FIPS 203's outputs (`KemSpec.MLKEM.det`)
- `keyGen_wasm`, `encaps_wasm`, `decaps_wasm`: the earlier forms, which leave the return as a
  condition on the IR's run (`fits`, or `Within`)
- `keyGen_wasm_ct`, `encaps_wasm_ct`, `decaps_wasm_ct`: two runs whose blocks agree on the
  public part give the same result and trace (for key generation, unless the IR's traces differ
  at a `declassify`, as its constant-time theorem allows)

The return rests on `WasmProof/Bound.lean` (PLAN 14.7), an interval analysis `storesFit` that
`decide +kernel` runs on one program and its capacities, with `fits_of_storesFit`: when it
passes, every store of every run of the program lands below its array's capacity. It follows
the variables that reach a store index, a loop bound or a condition, narrows them under guards
such as `ltBit (v n) 256`, and unrolls, iterates to a fixed point or forgets across loops.
`WasmProof/Fits/` runs it on ML-KEM-1024's three programs with the capacities `emit-wasm` writes
to each `NAME.layout.json`, which `check.py` compares with the lists in those files. On its own
it also passes on most of the other programs `emit-wasm` emits; it fails on the sorting
networks of NTRU and sntrup761 key generation and encapsulation, whose indices relate two
variables, and on Kopis and two Classic McEliece programs.

What remains in these statements: the input sizes, and for the outputs `MatrixWithin`, that
each entry of the matrix is sampled within the programs' bound on SHAKE128 blocks, which FIPS
203's unbounded loop makes a condition on the input. Past that bound the program stops sampling
the entry and still returns, with outputs that may differ from FIPS 203's. Only an entry that
takes the rare branch after five blocks can get there, and that branch is taken with
probability about 2^-261 per entry. The matrix generation's contract is discharged
(`genOK_K`, `genOK_E`). Every theorem rests on `propext`, `Classical.choice` and `Quot.sound`
only.

## What we found

`bench/results/2026-12-19-wasm.json` (a43af1a) builds `Wasm`, `WasmEmit` and `WasmProof` cold in
36 s (253 jobs, `spec/kem` reused), prints the axioms of all 393 public theorems, emits the 46
programs and passes every check: `wasm-tools validate` (also with Wasm 1.0's features only), the
text format parses to the same bytes, print and parse give the bytes back, a `div_u` or `rem_u`
per division and an `unreachable` per store, and the specification's tests.

ML-KEM-1024's modules:

| function | bytes | sha256 (first 16 hex) |
|---|---|---|
| key generation | 46,797 | 798e3f0fc313d124 |
| encapsulation | 60,025 | 1f88a94f2ba07db7 |
| decapsulation | 69,776 | 19aae2724934c9ce |

In V8 (Node 22, `bench/results/2026-12-19-wasm-v8.json`, 240f4fe), every vector passes: 28 key
generations, 28 encapsulations and 16 decapsulations for each of ML-KEM-768 and ML-KEM-1024, and
3 per function for X-Wing. Each of the 43 programs with an interpreter run ends in V8 with the
interpreter's variables and arrays, with the block at address 0 and at 65,544, and a store past
a capacity traps. Time per call in µs, next to 11.5's rustc build of the generated crate and
libcrux's Wasm, re-run on the same machine that day (`2026-12-19-kem-ct-wasm.json`):

| ML-KEM-1024 | this emitter | rustc, the crate | rustc, no barriers | libcrux |
|---|---|---|---|---|
| key generation | 922.2 | 728.1 | 284.5 | 63.6 |
| encapsulation | 1,022.0 | 732.4 | 290.7 | 76.1 |
| decapsulation | 1,077.5 | 792.5 | 308.6 | 102.0 |

The two harnesses differ: `run.mjs` for this emitter, the crate built for `wasm32-wasip1` and
run through Node's WASI for the rest, both under the same Node.

The review list in the record: a reader reads 3,247 lines (`KemSpec/MLKEM.lean` and
`KemSpec/Keccak.lean`, `Wasm/Syntax`, `Num`, `Exec` and `Binary`, the definitions the statements
use in `WasmProof/Defs.lean`, `WasmProof/MLKEM.lean`, and `run.mjs`); the kernel checks 4,870
lines of `WasmProof`, 1,216 of `WasmEmit`, and `spec/kem`'s programs and proofs. These counts
are from before PLAN 14.7, which added `Bound.lean` and `Fits/` to what the kernel checks.

`bench/results/2026-12-19-wasm-diff.json` (034a2ce, PLAN 14.9) runs the semantics against V8 on
7,000 modules that `wasm-tools smith` 1.262.0 generates from fixed seeds, every exported function
three times on one instance with arguments drawn from the seed. Of 28,612 calls compared on the
result or the trap's cause and the memory's FNV-1a 64 hash after the call, 20,074 return values
and 8,538 trap on both sides, and none differs. Calls that reach a resource limit (Lean's fuel,
V8's stack or a 2 s time limit) are counted and not compared. `DIFF.md` describes the test, the
change it makes to smith's modules (smith adds globals, which are outside the subset), and its
gaps: no integer overflow trap was reached, and few calls leave a memory that is not all zeros.

## Running it

```
(cd spec/wasm && lake build && lake build emit-wasm wasm-spectest)
spec/wasm/.lake/build/bin/emit-wasm OUT
python3 -I spec/wasm/check.py OUT --wasm-tools=PATH
python3 -I spec/wasm/v8.py OUT VECTORS --node=PATH [--dry]
python3 -I spec/wasm/spectest.py --wasm-tools=PATH --lake=PATH
python3 -I spec/wasm/diff.py --wasm-tools=PATH --node=PATH --lake=PATH -n 7000 [--json OUT.json]
python3 -I spec/wasm/record.py LAKE WASM_TOOLS EMIT_DIR OUT.json
```

`VECTORS` is `spec/kem`'s vector root (see `spec/kem/record.py`). `v8.py` without `--dry` writes
`bench/results/<date>-wasm-v8.json` and refuses to run on uncommitted changes; run it on an idle
machine. `record.py` writes the record above.

## Files

- `Wasm/`: the semantics (`Syntax`, `Num`, `Exec`, `Binary`, `Valid`)
- `WasmEmit/`: the emitter (`Layout`, `Emit`, `Encode`, `Wat`), and `Entries`, `Tests`,
  `Harness` for `emit-wasm`
- `WasmProof/`: the proof, `Main.lean` for the statements, `MLKEM.lean` for the pilot,
  `Roundtrip.lean` and `Decode*.lean` for the bytes, `Bound.lean` and `Fits/` for the stores
  that fit
- `WasmSpectest.lean`, `spectest.py`, `spectest.lock.json`: the specification's tests
- `EmitWasm.lean`, `check.py`, `run.mjs`, `v8.py`, `record.py`: emitting, checking, running and
  recording
- `WasmDiff.lean`, `diff.mjs`, `diff.py`, `DIFF.md`: the semantics against V8

## What it does not cover

- the engine's compiler. V8 compiles the module to machine code, and a module whose trace is
  fixed can become machine code whose timing is not; CT-Wasm (Watt et al., POPL 2019) works on
  this, not re-run here. For a proof down to the instructions, the same IR goes to ARM64
  through a proved emitter in `spec/a64`
- the semantics beyond the specification's tests and the generated modules, and `run.mjs`
  beyond its tests
- the compiled emitter. The theorems are about `encode (compile …)` as Lean defines it; the file
  on disk is that value computed by `emit-wasm`, which Lean's compiler built. `wasm-tools`
  checks the file independently
- speed. Every variable lives in memory, and the modules take 10.6 to 14.5 times libcrux's time
  (PLAN 14.8 keeps the variables in locals)
