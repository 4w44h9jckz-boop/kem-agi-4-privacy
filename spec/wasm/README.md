# Verified WebAssembly from the constant-time IR

## TLDR;

In this README we describe the WebAssembly back end of `spec/kem` (PLAN 14). An emitter written
in Lean turns `spec/kem`'s constant-time programs into Wasm modules, and a proof checked by
Lean's kernel says what those modules do under a Lean semantics of the Wasm subset they use.
ML-KEM-1024 was the pilot: from FIPS 203 in Lean to the bytes of three modules, every link is a
theorem or a file a person reads, and no vendor library and no C or Rust compiler sits in
between (Lean's own compiler builds the emitter). ML-KEM-512 and ML-KEM-768, X-Wing and
FrodoKEM-640 now have the same theorems, and the other families' modules have their programs'
constant-time theorems. A second emitter keeps the variables in Wasm locals and has the same
theorems for these five KEMs; in V8 its ML-KEM-1024 modules take 0.95 to 0.99 times the first
emitter's time. AI agents wrote the semantics, both emitters and the proofs; the kernel checked
them.

We TL;DR:
- write a semantics of the Wasm subset in Lean core (`Wasm/`), with a decoder for the binary
  format, and run the WebAssembly specification's own tests under it: of the commands whose
  module is in the subset, 2,789 pass and none fails; and run it against V8 on 7,000 modules
  that `wasm-tools smith` generates from fixed seeds: no difference on 28,612 calls
- emit every program `spec/kem` prints as C, and ML-KEM-512's and ML-KEM-1024's three each, as
  Wasm modules (`WasmEmit/`), check them with `wasm-tools`, and run them in Node's V8 on liboqs's,
  NIST ACVP's and X-Wing draft-06's vectors, every vector passing; and emit the receiver's two
  programs of the prepared key for ML-KEM and X-Wing (PLAN 16.5)
- prove the emitter once (`WasmProof/`): for every program it accepts, the module computes what
  the IR computes, its trace is fixed by the IR's, it is constant time when the IR program is,
  and its bytes decode back to it
- join that proof with `spec/kem`'s theorems for ML-KEM-512, -768 and -1024, X-Wing and
  FrodoKEM-640: the modules return on every input of the right sizes, their outputs are the
  specifications' (for ML-KEM and X-Wing, when each matrix entry samples within 1,029 SHAKE128
  blocks), and two runs that agree on the public inputs leak the same trace; do the same for
  decapsulation with a prepared key; and carry the other families' constant-time theorems to
  their modules
- write a second emitter that keeps the variables in Wasm locals (`WasmEmit/EmitL.lean`), prove
  it as the first (`WasmProof/L/`) and join it with the same five KEMs: timed in V8 on
  2026-12-23, its ML-KEM-1024 modules take 0.95 to 0.99 times the first emitter's time, 2.25 to
  2.84 times that of the same programs compiled by rustc, and 15.1 to 17.4 times libcrux's
- test `KemSpec.MLKEM` against a second Lean reading of FIPS 203, Axiom's (`spec/xcheck`): no
  difference on 168,669 comparisons

## The chain

For ML-KEM-1024, each step is a Lean theorem, except the first and the last two, which a person
reads:
- `KemSpec.MLKEM` is FIPS 203 in Lean, checked on vectors and against Axiom's reading
- the IR programs compute it (`mlkem_keyGen`, `mlkem_encaps`, `mlkem_decaps` in `spec/kem`) and
  are constant time (`mlkem1024_*_ct`)
- the emitted module computes what the IR computes, with a trace fixed by the IR's
  (`emit_correct`, `emit_trace`, `emit_ct`, and `emitL_correct`, `emitL_trace`, `emitL_ct` for
  the second emitter)
- the bytes decode to the module the emitter built (`decode_encode`, `decode_encodeL`)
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

`WasmEmit/EmitL.lean` is a second emitter, `compileL` (PLAN 14.8), for the same programs and
layout. Slot `k` of the block is the `i64` local `5 + k`: a prologue loads each variable's slot
into its local and an epilogue stores it back, and in between a variable is a `local.get` or a
`local.set`, so the only memory accesses are the arrays' loads and stores. The loops' counters
are locals too and are not written back to the block. The arrays, their bounds checks, the
division guard and the exports are the first emitter's, so the harness runs both kinds of
module the same way. It refuses a program that would need more than 50,000 locals, V8's limit.
`emit-wasm --locals` writes its modules.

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
refinement theorems for ML-KEM, once for each parameter set (`MLKEM512`, `MLKEM768` and
`MLKEM1024`), through the join that `WasmProof/Kem.lean` states for any program (`wasm_run`,
`wasm_run_total`, `wasm_ct_related`):
- `keyGen_wasm_total`, `encaps_wasm_total`, `decaps_wasm_total`: the bytes decode to the
  module; on every input of the right sizes, `run(base)` returns, with memory outside the block
  unchanged; and when each entry of the matrix is sampled within the programs' bound on
  SHAKE128 blocks (`MatrixWithin`), the block holds FIPS 203's outputs (`KemSpec.MLKEM.det`)
- `keyGen_wasm`, `encaps_wasm`, `decaps_wasm`: the earlier forms, which leave the return as a
  condition on the IR's run (`fits`, or `Within`)
- `keyGen_wasm_ct`, `encaps_wasm_ct`, `decaps_wasm_ct`: two runs whose blocks agree on the
  public part give the same result and trace (for key generation, unless the IR's traces differ
  at a `declassify`, as its constant-time theorem allows)

The other KEMs (PLAN 14.5) use the same join:
- `XWing.lean`: the same three kinds of theorem for X-Wing (draft-06), whose outputs are
  `KemSpec.XWing.det` when the ML-KEM-768 matrix inside samples within the bound. Encapsulation
  is constant time with no condition, key generation and decapsulation unless the traces differ
  at a `declassify`
- `Frodo.lean`: the same for FrodoKEM-640 with SHAKE, salted, whose outputs are
  `KemSpec.Frodo.det` with no condition but the sizes, since FrodoKEM samples from a fixed number
  of SHAKE bits
- `X25519.lean`, `NTRU.lean`, `NTRUPrime.lean`, `Kopis.lean`, `CSIDH.lean`, `HQC.lean`,
  `McEliece.lean` and `BIKE.lean`: each program's constant-time theorem carried to its module,
  and the return on every input where the analysis below passes. Of these programs, `spec/kem`
  proves the outputs of X25519's only (`x25519Prog_correct`), which is not joined here yet

`WasmProof/Prepared.lean` (PLAN 16.5) joins the receiver's two programs of PLAN 16.1, for each
ML-KEM parameter set and for X-Wing: `prepareProg` runs once per key and leaves the matrix `Â`
(for X-Wing also the expanded ML-KEM-768 and X25519 key pairs) in the arrays of `preparedArrs`,
and `decapsPreparedProg` decapsulates from those arrays. `emit-wasm` writes them as
`NAME_prepare` and `NAME_decaps_prepared`. In the namespaces `MLKEM512`, `MLKEM768`, `MLKEM1024`
and `XWing`:
- `prepare_wasm_total`: the bytes decode to the module, and on every input `run(base)` returns
  with memory outside the block unchanged and the IR's final state in the block
- `decapsPrepared_wasm_total`: the same for decapsulation with a prepared key, on a block that
  holds the state from which `progMLKEMPrepared` or `progXWingPrepared` starts the second program
  (`decapsPreparedInputs`: the inputs, and the arrays of `preparedArrs` as the preparation left
  them). When the matrix is sampled within the bound, the block then holds FIPS 203's or
  draft-06's shared secret, through `mlkem_prepared_refines` and `xwing_prepared_refines`
- `decapsPair_wasm_total`: the two calls in sequence. The preparation module returns, and the
  decapsulation module, on a block that holds the other inputs and, in each array of
  `preparedArrs`, the words the first block holds after its run, returns with that shared secret.
  `enc_carryArrs` shows that such a block holds `decapsPreparedInputs`, and `prepared_caps` that
  each of those arrays has the same capacity in the two layouts `emit-wasm` writes
- `prepare_wasm_ct`, `decapsPrepared_wasm_ct`: two runs whose blocks agree on the public part of
  the prepared policies (`preparePolicy`, `decapsPreparedPolicy`) give the same result and trace;
  for X-Wing's preparation, unless the IR's traces differ at a `declassify`, as `xwing_prepare_ct`
  allows
- `prepare_wasm`, `decapsPrepared_wasm` and their `_of_fits` forms, for any capacities, in
  `WasmProof.MLKEM` for every parameter set and in `WasmProof.XWing`

Decapsulation with a prepared key returns from every state, so its module returns whatever the
prepared arrays hold; its output is proved for the arrays the preparation computes from the same
key.

The return rests on `WasmProof/Bound.lean` (PLAN 14.7), an interval analysis `storesFit` that
`decide +kernel` runs on one program and its capacities, with `fits_of_storesFit`: when it
passes, every store of every run of the program lands below its array's capacity. It follows
the variables that reach a store index, a loop bound or a condition, narrows them under guards
such as `ltBit (v n) 256`, and unrolls, iterates to a fixed point or forgets across loops.
`WasmProof/Fits/` runs it with the capacities `emit-wasm` writes to each `NAME.layout.json`,
which `check.py` compares with the lists in those files, on these programs: the three programs
of each of ML-KEM-512, -768 and -1024, X-Wing, FrodoKEM-640, HQC-1 and BIKE-L1, X25519, the
decapsulation of NTRU-HPS-2048-509 and of sntrup761, Classic McEliece's encapsulation, and the
two prepared programs of each ML-KEM parameter set and of X-Wing. X-Wing's are checked in
pieces (`WasmProof/BoundSplit.lean`), because in one piece its decapsulation needed more memory
than the machine has. The analysis does not pass on the
sorting networks of NTRU's and sntrup761's key generation and encapsulation, whose indices
relate two variables, on Kopis, where it does not narrow a guard in TurboSHAKE's squeeze, or on
Classic McEliece's key generation and decapsulation, whose networks it does not bound. On CSIDH-512 it passes when
Lean's interpreter runs it, and the kernel's check went past 11 GB.

The second emitter has the same statements in `WasmProof/L/` (PLAN 14.8): `emitL_correct`,
`emitL_trace` and `emitL_ct` in `L/Main.lean`, whose trace `STL` is the prologue's loads of the
variables' slots, then the run's branches and array accesses, then the epilogue's stores when
the run returns; `decode_encodeL` in `L/Roundtrip.lean`; the join in `L/Kem.lean` (`wasmL_run`,
`wasmL_run_total`, `wasmL_ct_related`); and the theorems of `MLKEM.lean`, `XWing.lean`,
`Frodo.lean` and `Prepared.lean` under the same names in `L/MLKEM.lean`, `L/XWing.lean`,
`L/Frodo.lean` and `L/Prepared.lean`, with the same hypotheses. What depends on the program only
comes from the first emitter's files: the
capacities that `Fits/` proves, the programs' sizes and the IR theorems. The other families'
modules from the second emitter have the general theorems and no statement per family.

What remains in these statements: the input sizes, and for the outputs `MatrixWithin`, that
each entry of the matrix is sampled within the programs' bound on SHAKE128 blocks, which FIPS
203's unbounded loop makes a condition on the input. Past that bound the program stops sampling
the entry and still returns, with outputs that may differ from FIPS 203's. Only an entry that
takes the rare branch after five blocks can get there, and that branch is taken with
probability about 2^-261 per entry. X-Wing's theorems have the same condition on the ML-KEM-768
matrix inside; FrodoKEM's have none. The matrix generation's contract is discharged
(`genOK_K`, `genOK_E`). Every theorem rests on `propext`, `Classical.choice` and `Quot.sound`
only.

## What we found

`bench/results/2026-12-23-wasm.json` (12df313) builds `Wasm`, `WasmEmit` and `WasmProof` cold
in 581 s (433 jobs, `spec/kem` reused), prints the axioms of all 837 public theorems, emits the
57 programs with each emitter and passes every check on both sets of modules: `wasm-tools
validate` (also with Wasm 1.0's features only), the text format parses to the same bytes, print
and parse give the bytes back, a `div_u` or `rem_u` per division and an `unreachable` per store,
the capacities in `WasmProof/Fits/` are the ones `emit-wasm` wrote, and the specification's
tests. The cold build needed one Lean thread (`LEAN_NUM_THREADS=1`) to fit in this machine's
memory. The earlier records are `2026-12-19-wasm.json` (the pilot, a43af1a: 393 theorems, built
in 36 s), `2026-12-19-wasm-2.json` (PLAN 14.5 and 14.7, fe10418: 588 theorems), and
`2026-12-21-wasm.json` (d9fac84) and `2026-12-22-wasm.json` (24934bc), both with 751 theorems,
49 programs and the same modules, byte for byte. The 57 programs are those 49 and the prepared
programs of PLAN 16.5, `NAME_prepare` and `NAME_decaps_prepared` for each ML-KEM parameter set
and for X-Wing.

The first emitter's modules of the KEMs whose outputs are proved, in bytes (each one's sha256 is
in the record; PLAN 16.6, and for X-Wing also PLAN 16.3, changed the ML-KEM and X-Wing modules,
so ML-KEM-1024's are no longer the pilot's):

| | key generation | encapsulation | decapsulation |
|---|---|---|---|
| ML-KEM-512 | 71,747 | 92,689 | 102,374 |
| ML-KEM-768 | 72,501 | 93,449 | 101,555 |
| ML-KEM-1024 | 71,913 | 93,028 | 103,691 |
| X-Wing | 190,779 | 318,537 | 411,965 |
| FrodoKEM-640-SHAKE | 71,541 | 94,277 | 83,487 |

The second emitter's are 18 to 27% smaller:

| | key generation | encapsulation | decapsulation |
|---|---|---|---|
| ML-KEM-512 | 54,124 | 68,671 | 77,097 |
| ML-KEM-768 | 54,586 | 69,139 | 76,541 |
| ML-KEM-1024 | 54,202 | 68,894 | 77,986 |
| X-Wing | 155,778 | 260,544 | 335,825 |
| FrodoKEM-640-SHAKE | 52,629 | 69,419 | 60,981 |

In V8 (Node 22, `bench/results/2026-12-23-wasm-v8.json` for the first emitter and
`2026-12-23-wasm-locals-v8.json` for the second, both at e49eff1), every vector passes for both
sets of modules: 28 key generations, 28 encapsulations and 16 decapsulations for each of
ML-KEM-512, ML-KEM-768 and ML-KEM-1024, and 3 per function for X-Wing. For each decapsulation
vector, `NAME_prepare` returns on its key and `NAME_decaps_prepared`, run on the arrays it left,
gives its shared secret. Each of the 54 programs with an interpreter run ends in V8 with the
interpreter's variables and arrays, with the block at address 0 and at 65,544, and a store past
a capacity traps. The two records ran one after the other on an idle machine, at 09:17 and 09:18
UTC, and `2026-12-23-kem-ct-wasm.json` (11.5's rustc build of the generated crate, and libcrux's
Wasm) ran on the same machine at 10:29 UTC on 12df313, which differs from e49eff1 only in record
scripts and `spec/kem/check.py`. Time per call in µs:

| ML-KEM-1024 | first emitter | second emitter | rustc, the crate | rustc, no barriers | libcrux |
|---|---|---|---|---|---|
| key generation | 1,338.1 | 1,288.4 | 571.9 | 241.6 | 80.9 |
| encapsulation | 1,750.1 | 1,665.3 | 606.8 | 250.3 | 95.5 |
| decapsulation | 1,899.0 | 1,874.3 | 660.0 | 284.6 | 124.1 |

The second emitter's modules take 0.95 to 0.99 times the first's time for ML-KEM-1024, 0.79 to 0.94
for ML-KEM-768 and 0.72 to 0.78 for ML-KEM-512. For ML-KEM-1024 that is 2.25 to 2.84 times the
crate's time, 5.3 to 6.7 times the crate's without barriers and 15.1 to 17.4 times libcrux's. The
crate without barriers got faster with PLAN 16.2: 231.9 to 257.8 us at 24934bc
(`2026-12-22-kem-ct-wasm-2.json`) against 287.8 to 350.8 us in `2026-12-21-kem-ct-wasm.json`.
X-Wing's times moved too much between runs to give a ratio: at 24934bc the first emitter's
encapsulation took 5,568.3 us at 10:29 UTC (`2026-12-22-wasm-v8.json`) and 3,012.4 us at 11:01,
and the crate's key generation 6,600.2 us at 09:37 (`2026-12-22-kem-ct-wasm.json`) and 3,328.9 us
at 11:00. The two harnesses differ: `run.mjs` for the emitters' modules, the crate built for
`wasm32-wasip1` and run through Node's WASI for the rest, both under the same Node. Times on this
machine move over a day (the 14.5 record's, on byte-identical ML-KEM-1024 modules, were 3 to 23%
above 14.4's, and the first emitter's ML-KEM-1024 modules took 1,120.9 to 1,253.5 us at 24934bc
(`2026-12-22-wasm-v8-2.json`) against 933.2 to 1,115.6 us on 2026-12-21), so these compare only
within this session.

The review list in the record: for the ML-KEM results a reader reads 4,100 lines
(`KemSpec/MLKEM.lean`, `KemSpec/Keccak.lean` and `KemSpec/Refine.lean`, `Wasm/Syntax`, `Num`,
`Exec` and `Binary`, the definitions the statements use in `WasmProof/Defs.lean`,
`WasmProof/MLKEM.lean`, and `run.mjs`); X-Wing's add 530 (`KemSpec/XWing.lean` and its
instance, `KemSpec/X25519.lean`, `WasmProof/XWing.lean`) and FrodoKEM's 859 (`KemSpec/Frodo.lean`
with its AES file, `KemSpec/FrodoRefine.lean`, `WasmProof/Frodo.lean`); the ML-KEM results for
the second emitter's modules add 1,023 (`WasmProof/L/Defs.lean` and `L/MLKEM.lean`). The kernel
checks 15,913 lines of `WasmProof`, 1,389 of `WasmEmit`, and `spec/kem`'s programs and proofs
(`2026-12-23-wasm.json`). The pilot's list
(3,247 lines) left out `KemSpec/Refine.lean`, which defines `MLKEM.det` and `MatrixWithin`.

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
spec/wasm/.lake/build/bin/emit-wasm OUT [--locals]
python3 -I spec/wasm/check.py OUT --wasm-tools=PATH
python3 -I spec/wasm/v8.py OUT VECTORS --node=PATH [--dry] [--locals]
python3 -I spec/wasm/spectest.py --wasm-tools=PATH --lake=PATH
python3 -I spec/wasm/diff.py --wasm-tools=PATH --node=PATH --lake=PATH -n 7000 [--json OUT.json]
python3 -I spec/wasm/record.py LAKE WASM_TOOLS EMIT_DIR EMIT_DIR_LOCALS OUT.json
```

`--locals` gives the second emitter's modules. `VECTORS` is `spec/kem`'s vector root (see
`spec/kem/record.py`). `v8.py` without `--dry` writes `bench/results/<date>-wasm-v8.json`, or
`<date>-wasm-locals-v8.json` with `--locals`, and refuses to run on uncommitted changes; run it on
an idle machine, and for both emitters one run after the other. `record.py` writes the record
above, with each emitter's modules in its own directory.

## Files

- `Wasm/`: the semantics (`Syntax`, `Num`, `Exec`, `Binary`, `Valid`)
- `WasmEmit/`: the emitter (`Layout`, `Emit`, `Encode`, `Wat`), the second emitter (`EmitL`),
  and `Entries`, `Tests`, `Harness` for `emit-wasm`
- `WasmProof/`: the proof, `Main.lean` for the statements, `Kem.lean` for the join with
  `spec/kem`, `MLKEM.lean`, `XWing.lean`, `Frodo.lean` and one file per other family for the
  KEMs, `Prepared.lean` for the prepared key, `Roundtrip.lean` and `Decode*.lean` for the
  bytes, `Bound.lean`, `BoundSplit.lean` and `Fits/` for the stores that fit, and `L/` for the
  second emitter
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
- the return of ten of the other families' modules: NTRU's and sntrup761's key generation and
  encapsulation, Kopis's three, CSIDH-512, and Classic McEliece's key generation and
  decapsulation. Their theorems say the module returns or traps at `unreachable`, and returns
  when the IR's run leaves each array within its capacity
- the outputs of the other families' modules, which `spec/kem` does not prove for their programs
  (X25519's excepted)
- the host's part of the prepared key: copying the arrays of `preparedArrs` from the
  preparation's block to the decapsulation's and keeping them with the key they came from.
  `decapsPair_wasm_total` states the block the second call needs, and `v8.py` builds it that way;
  with arrays prepared from another key the module returns, and its output is not proved. The
  sender's side of the prepared key (PLAN 16.13) is not emitted as Wasm
- speed. The second emitter's ML-KEM-1024 modules take 15.1 to 17.4 times libcrux's time. Each
  array element is still a 64-bit word, each array load is clamped by two `select`s and each
  store checked by a branch to `unreachable`; PLAN 14.8 lists the next steps
