# The semantics against V8

## TLDR;

In this note we test the WebAssembly semantics of `spec/wasm/Wasm` (the decoder, the validator
and the interpreter) against V8, the engine of Node, on modules that `wasm-tools smith`
generates from fixed seeds (PLAN 14.9). Each module runs under both, with the same calls in the
same order on one instance, and we compare every call's result and the memory after it. The
specification's test suite (`spectest.py`) checks the semantics on hand-written cases; this test
adds random programs, whose control flow, calls and memory accesses mix in ways that no
hand-written case lists.

We TL;DR:
- generate 7,000 modules with `wasm-tools smith` 1.262.0, from SHAKE256 of a fixed label and the
  seed's number, with flags that keep them in the subset as far as smith's flags reach
- remove the mutable globals smith adds to hold dropped values, which no flag turns off, by
  replacing each `global.get g; iN.xor; global.set g` with `drop`
- run every exported function three times, with arguments drawn from the seed (0, 1, -1, the
  least and greatest signed values, powers of two, small and random values), under
  `wasm-diff run` (Lean) and `node diff.mjs` (V8 12.4 in Node 22)
- compare 28,612 calls that returned values or trapped on both sides: the values or the
  trap's cause, and the size and FNV-1a 64 hash of the memory. They agree on all of them
- count the calls that hit a resource limit by kind: Lean's fuel or call depth, V8's stack
  overflow or time limit. Each such call ends its instance, and the module runs again on a fresh
  one without that export
- find no difference, and so nothing that the semantics does differently from the
  specification on these programs

## What is compared

For each module, `diff.py` asks `wasm-diff info` whether it decodes into the subset and
validates, and which functions it exports with which types. It then writes a job: the module,
the pages to grow its memory by before the first call, and the calls, which are every exported
function in export order, three rounds, with arguments chosen from the seed. Both runners read
the job and print one JSON line per call:

- the outcome, which is `values` with the results, `trap` with its cause, or a resource limit
  (`exhausted` in Lean, `stack overflow` or `timeout` in V8)
- `mem_size`, the size in bytes of the memory after the call, and `mem_hash`, its FNV-1a 64 hash
  (64-bit offset basis `0xcbf29ce484222325`, prime `0x100000001b3`, over the bytes in order).
  A module without a memory has size 0 and the offset basis as its hash

The memory carries over from call to call, as in one instance of the module, and after a trap it
keeps the writes made before the trap. A pair of lines is compared when each side returned
values or trapped. Then the outcome, the values or the trap's cause, and the memory's size and
hash must agree. V8's trap messages are mapped to the messages of `Trap.message` in
`Wasm/Exec.lean`: `divide by zero` and `remainder by zero` to `integer divide by zero`,
`divide result unrepresentable` to `integer overflow`, and `memory access out of bounds` to
`out of bounds memory access`.

A resource limit is counted by kind and is never a difference. The specification lets an engine
stop a run that exhausts its resources, such as its call stack (Section 7.2, "Implementation
Limitations"), and Lean's limits and V8's differ. Lean counts fuel and a call depth of 1,000; V8
has its stack and the time limit of the harness. After such a call the two states need not
agree, so the instance ends there. The module then runs again on a fresh instance, without the
calls of the export that hit the limit, until a run ends without a limit or no call is left. The
calls before the first call of that export run in the same state as before and are not counted
twice.

These count as differences: two comparable outcomes that disagree, Lean's `stuck` (a step that
validation should have ruled out), an exception in V8 that is neither a trap nor a stack
overflow, a crash of either runner, and a module that smith generated and one side rejects
(the Lean decoder answering `malformed`, the validator rejecting it, or V8 failing to compile or
instantiate it). A difference ends the module, since the states may part from there on.

## The generator

`wasm-tools smith` 1.262.0 (Apache-2.0 WITH LLVM-exception) turns arbitrary bytes into a valid
module. `diff.py` runs it with these flags (`SMITH_FLAGS`):

| flags | why |
|---|---|
| `--allow-floats false`, `--saturating-float-to-int-enabled false` | no floats |
| `--simd-enabled false`, `--relaxed-simd-enabled false` | no vectors |
| `--reference-types-enabled false`, `--gc-enabled false`, `--custom-descriptors-enabled false` | no references |
| `--bulk-memory-enabled false` | no bulk memory instructions, no passive segments |
| `--multi-value-enabled false` | at most one result, block types without parameters |
| `--tail-call-enabled false`, `--exceptions-enabled false` | no tail calls, no exceptions |
| `--threads-enabled false`, `--shared-everything-threads-enabled false` | no atomics, no shared memory |
| `--memory64-enabled false`, `--custom-page-sizes-enabled false` | 32-bit memories of 64 KiB pages |
| `--wide-arithmetic-enabled false`, `--extended-const-enabled false`, `--compact-imports-enabled false` | other proposals |
| `--sign-extension-ops-enabled true` | the sign-extension instructions, which the subset has |
| `--max-imports 0`, `--max-tables 0`, `--max-globals 0`, `--max-tags 0` | no imports, tables, globals or tags |
| `--max-data-segments 0`, `--max-element-segments 0` | no segments |
| `--min-memories 1`, `--max-memories 1` | one memory |
| `--max-memory32-bytes 262144`, `--memory-max-size-required true` | at most 4 pages, at instantiation and after `memory.grow` |
| `--allow-start-export false` | no start function |
| `--export-everything true` | every function and the memory are exported |
| `--min-types 1`, `--max-types 10`, `--min-funcs 1`, `--max-funcs 8` | at least one function, so that there is something to call |
| `--max-instructions 100` | at most 100 instructions per body, before the closing `end`s |
| `--max-nesting-depth 4` | the nesting of the component model; it does not bound block nesting in a core module |

For odd seeds `diff.py` adds `--disallow-traps true`, and for even ones
`--disallow-traps false`. With it true, smith guards each load and store with a bounds check and each division
with a test of its operands, so the code after them runs. With it false, more than half of the
calls end in a trap, nearly all at a memory access out of bounds, since smith's addresses are
mostly random 32-bit values and its memories mostly start with 0 pages.

smith's input for seed `i` is the first 4,096 bytes of
`SHAKE256("spec/wasm/diff.py smith input " ‖ u64le(i))`, written to a file and passed to smith.
In Python:

```
hashlib.shake_256(b"spec/wasm/diff.py smith input " + i.to_bytes(8, "little")).digest(4096)
```

On a sample of seeds, 16,384 bytes give the same modules as 4,096, so the length does not cut
the modules short. The record keeps a SHA-256 over the lines
`"{i} {sha256 of smith's output}\n"`, so a second run can check that it saw the same modules.

### The globals smith adds

When smith ends a block whose operand stack still holds values, it consumes some of them by
xoring them into mutable globals, with `global.get g; i32.xor; global.set g` (or `i64`). It adds
these globals whatever `--max-globals` says, and none of its flags turns them off. Globals are
outside the subset, so without a change nearly every module would be skipped. With
`--no-rewrite`, 199 of the first 200 seeds are skipped, all for `globals`.

So `diff.py` prints each module that has globals with `wasm-tools print`, replaces every such
three-instruction sequence by `drop`, removes the global definitions and their exports, and
parses and validates the text again with `wasm-tools parse` and `wasm-tools validate`. `drop`
has the same stack effect, `[t] -> []`, and none of the three instructions traps, so every
result and every byte of memory stays as it was; only the globals' values are lost, and they
are not compared. The rewrite is a regular expression over the printed text; if it missed a
use of a global, parsing the text would fail and the module would be counted as a failed
rewrite.

## Seeds, arguments and memory

The calls of seed `i` read `SHAKE256("spec/wasm/diff.py arguments " ‖ u64le(i))` in order. Its
first byte, if odd, says to grow the memory to its maximum before the first call. Both runners
do this as an embedder (the specification's `mem_grow`, Section 7.1): `Mem.grow` in Lean,
`WebAssembly.Memory.prototype.grow` in V8. It gives the calls memory to read and write where
the module would start with none. Then, for each argument, a byte `k` chooses its kind:

| `k mod 16` | value |
|---|---|
| 0 to 3 | 0, 1, -1, the least or the greatest signed value (the next byte mod 5) |
| 4, 5 | `2^j`, with `j` the next byte mod the width |
| 6, 7 | the next byte, 0 to 255 |
| 8, 9 | the next 32 bits mod 262,144, an address below the largest memory |
| 10 to 15 | a uniform value of the type's width |

Values travel as `i32:N` or `i64:N` with `N` unsigned. Lean parses them into `UInt32` and
`UInt64`; Node passes an `i32` as a JavaScript number and an `i64` as a `BigInt`, and turns
results back into unsigned decimals.

## The two runners

`WasmDiff.lean`, the executable `wasm-diff` (`lake build wasm-diff`), uses only `Wasm`:
`Binary.decode`, `checkModule`, `Module.inst`, `Module.initMem` and `invoke`, with fuel
1,000,000 and a call depth of 1,000. Fuel bounds the length of the longest chain of
instructions, loop iterations and calls (see `Wasm/Exec.lean`). An infinite loop ends in
`exhausted` after a million iterations, but the number of steps of nested loops can be the
product of their trip counts. The driver therefore also gives each run of `wasm-diff` a time
limit (120 s by default), counted as `timeout`. It prints each line as soon as the call ends and
stops after `exhausted` or `stuck`. It does not import `WasmSpectest.lean`, whose module defines
its own `main`; the few helpers it needs (argument parsing, the hash, JSON output) are its own.

`diff.mjs` compiles and instantiates the module in a worker thread, with no imports, and calls
the exports there; the main thread prints the records. A time limit (2,000 ms by default) runs
from the start of the worker to the first record and from each record to the next. When it
expires, the main thread terminates the worker and reports the current call as `timeout`.
smith can write infinite loops, and its `--ensure-termination` would add a global counter,
which is outside the subset; the time limit takes its place. A `RangeError` with
"Maximum call stack size exceeded" is a stack overflow (the worker has Node's default stack of
4 MB), and the run stops after it, as Lean's stops after `exhausted`. Any other exception is
reported as `error`.

## Running it

```
python3 -I spec/wasm/diff.py --wasm-tools=PATH --node=PATH [-n 200] [--start 0] [--seed I ...]
                             [--jobs J] [--work DIR] [--node-limit 2000] [--lean-limit 120]
                             [--no-rewrite] [--json FILE]
```

It builds `wasm-diff` with `lake build wasm-diff`, generates the modules in the work directory
(by default a temporary directory, deleted at the end; give one outside the repository to keep
them), runs `--jobs` modules at a time (default: the number of processors), and prints a
summary: the modules generated, rewritten, in the subset and skipped by reason, the calls
planned, compared and not compared, the outcome pairs, the trap causes, the same counts for the
two halves of the seeds, and each difference with its seed, instance, call, arguments and both
outcomes. `--seed I` runs one seed again, for example to look at a difference with
`--work DIR` and `wasm-tools print DIR/I.wasm`. With `--json FILE` it writes a record: the
commit and whether `spec/wasm` had uncommitted changes, the command, the versions and sha256 of
wasm-tools and node, the V8 version, the toolchain, the flags, the seed derivation, the limits,
all the counts and every difference. It exits with status 1 on any difference.

The time limits make the counts of `timeout` depend a little on the machine's load: a call that
V8 finishes in just under two seconds on an idle machine may be reported as a time-out on a
busy one. The other counts do not depend on it.

## What we found

The run at ad9246b, `diff.py -n 7000` (seeds 0 to 6,999) with the default limits and four
jobs, used wasm-tools 1.262.0 and Node v22.23.5 with V8 12.4.254.21-node.57. It found no
difference.

Modules:
- 7,000 generated, with no smith failure. 6,929 of them had smith's globals and were rewritten,
  with no failed rewrite
- all 7,000 decode into the subset and validate, so none was skipped and none rejected. With
  `--no-rewrite`, 199 of the first 200 seeds are skipped, all for `globals`
- 2,547 had their memory grown to its maximum before the first call
- the SHA-256 over smith's output is
  `ad73ab703abd7eb5f4b985966a5245c77033d8f73226538d552be13e63ec59f7`

Calls: 42,144 planned, run on 9,798 instances. 28,612 were compared, and both sides agree on
all of them; 965 of these leave a memory that is not all zeros. 9,033 later calls of an export
that had hit a resource limit were not compared. The outcome pairs:

| Lean | V8 | calls |
|---|---|---|
| values | values | 20,074 |
| trap | trap | 8,538 |
| exhausted | stack overflow | 2,493 |
| exhausted | timeout | 2,034 |

No other pair occurred. Lean never returned where V8 hit a limit, and V8 never returned where
Lean ran out of fuel or call depth; Lean was never `stuck` and never reached its time limit, V8
never threw anything else, and neither runner crashed. The traps agree in their causes: 8,200
out of bounds memory accesses, 199 divisions by zero and 139 `unreachable`. No call trapped on
`integer overflow`, which needs the least signed value divided by -1.

The two halves of the seeds:

| | even seeds, `--disallow-traps false` | odd seeds, `--disallow-traps true` |
|---|---|---|
| calls planned | 21,078 | 21,066 |
| instances | 4,576 | 5,222 |
| compared, values | 7,156 | 12,918 |
| compared, traps | 8,538 | 0 |
| compared, memory not all zeros | 450 | 515 |
| exhausted / stack overflow | 1,058 | 1,435 |
| exhausted / timeout | 752 | 1,282 |
| later calls not compared | 3,600 | 5,433 |

Without `--disallow-traps`, more than half of the compared calls trap, nearly all at a memory
access out of bounds. With it, no call traps, and more calls end at a limit, since a loop or a
recursion that a trap would have cut short now runs on.

So on these programs the semantics does nothing differently from the specification, as far as
V8 follows it: no result, trap, trap cause or memory differs. Timing is not part of this test,
and the record keeps no times.

## What it does not cover

- floats, vectors, references, tables, globals, imports, data segments, several memories and
  the other features outside the subset, which smith is told not to generate
- the values of the globals smith adds, which the rewrite removes
- the decoder on malformed input and the validator on invalid modules, since smith writes
  valid modules only. The specification's test suite covers both (`spectest.py`)
- memory writes in depth. smith's addresses are mostly random 32-bit values, so in bounds of a
  memory of at most 4 pages they are rare; 965 of the compared calls leave a memory that is
  not all zeros. The test suite's `address`, `load`, `store` and `memory` scripts cover the
  memory instructions case by case
- what happens after a resource limit, since the two sides stop at different points
- large memories and long runs. The memory is at most 4 pages, and Lean's fuel and both time
  limits cut long runs short

## Files

- `WasmDiff.lean`: the executable `wasm-diff` (`limits`, `info`, `run`), on `Wasm` alone
- `diff.mjs`: the same runs in V8, in a worker thread with a time limit
- `diff.py`: the generator's flags, the seeds, the rewrite, the arguments, the comparison and
  the record
