import WasmEmit.Emit
import WasmEmit.Wat
import Lean.Data.Json

/-!
# Emitting a program and writing what the checks need

`emitCase` runs a program on its inputs with the interpreter (`CT.run`), lays out the context
block with each array's capacity set to the larger of the size given and the size the run
reached (as `spec/kem`'s C printer, `spec/a64` and `spec/x86` do), compiles it, encodes it, and
writes:

- `NAME.wasm`: the module's bytes (`encode`);
- `NAME.wat`: the module as text (`wat`), which `check.py` parses with `wasm-tools` and compares
  with `NAME.wasm`;
- `NAME.layout.json`: the block's size, its slots (the variables' first, then the hidden ones)
  and each array's byte offset and capacity, for running the module outside Lean (`v8.py`);
- `NAME.init.bin` and `NAME.expect.bin`: the block that holds the inputs, and the block the
  interpreter's final state gives (zero in the hidden slots, which `v8.py` does not compare),
  as little-endian words.

The emitter's own checks: one `i64.div_u` or `i64.rem_u` for each `/` and `%` in the program,
and one `unreachable` for each store.
-/

namespace WasmEmit

open CT Wasm

structure Result where
  name : String
  /-- Empty if the program compiled and every check passed. -/
  error : String := ""
  instrs : Nat := 0
  /-- The module's size in bytes. -/
  bytes : Nat := 0
  /-- The largest height of the operand stack. -/
  maxStack : Nat := 0
  slots : Nat := 0
  blockBytes : Nat := 0
  pages : Nat := 0
  /-- `div_u` and `rem_u` in the code, and `/` and `%` in the program. -/
  divs : Nat := 0
  divMods : Nat := 0
  /-- `unreachable`s in the code, and stores in the program. -/
  traps : Nat := 0
  stores : Nat := 0
  mulhis : Nat := 0
  /-- `"emitted"`, `"refused, as it should be"`, or `"failed"`. -/
  status : String := "failed"
  interpMs : Nat := 0

def Result.ok (r : Result) : Bool :=
  r.error.isEmpty && ["emitted", "refused, as it should be"].contains r.status

def Result.line (r : Result) : String :=
  "\t".intercalate [r.name, toString r.instrs, toString r.bytes, toString r.maxStack,
    toString r.slots, toString r.blockBytes, toString r.pages, toString r.divs,
    toString r.divMods, toString r.traps, toString r.stores, toString r.mulhis, r.status,
    toString r.interpMs, if r.error.isEmpty then "-" else r.error]

def header : String :=
  "name\tinstructions\tbytes\tmax_stack\tslots\tblock_bytes\tpages\tdiv\tdiv_mod\tunreachable\tstores\tmulhi\tstatus\tinterp_ms\terror"

/-- Capacities: the size given for each input and output, raised to the size the run reached.
(The same as `spec/a64/A64/Harness.lean`.) -/
def capacities (inputs : List (Arr × Array Word)) (outs : List (Arr × Nat)) (σ : CT.State) :
    List (Arr × Nat) :=
  let given := inputs.map (fun (a, xs) => (a, xs.size)) ++ outs
  let names := EmitC.dedup (given.map (·.1) ++ (σ.mem.toList.map (·.1)).mergeSort (· ≤ ·))
  names.map fun a =>
    let g := (given.filter (·.1 == a)).foldl (fun m (_, n) => max m n) 0
    (a, max g ((σ.mem[a]?.map (·.size)).getD 0))

/-- The block's layout as JSON: its size in bytes, the number of slots, the first hidden slot
(the number of variables), the memory's pages, and each array's name, byte offset and capacity
in words. -/
def layoutJson (L : Layout) (pages : Nat) : String :=
  let arr := fun (x : Arr × Nat × Nat) =>
    Lean.Json.mkObj [("name", x.1), ("offset", x.2.1), ("cap", x.2.2)]
  (Lean.Json.mkObj [("block_bytes", L.size), ("slots", L.nslots), ("hidden", L.hidden),
    ("pages", pages), ("arrays", Lean.Json.arr (L.arrList.map arr).toArray)]).compress

/-- The block's initial words: zero slots, then each array's input padded to its capacity.
(The same as `spec/a64/A64/Run.lean`.) -/
def startBlock (L : Layout) (inputs : List (Arr × Array Word)) : Array Word :=
  L.arrList.foldl (fun blk (a, _, cap) =>
    let xs := ((inputs.find? (·.1 == a)).map (·.2)).getD #[]
    blk ++ (Array.range cap).map fun i => xs.getD i 0) (Array.replicate L.nslots 0)

/-- The block the interpreter's final state gives: each variable's value in its slot, zero in
the hidden slots, and each array's cells up to its capacity. -/
def expectBlock (L : Layout) (σ : CT.State) : Array Word :=
  let slots := L.slots.fold (fun (a : Array Word) v i => a.set! i (σ.get v))
    (Array.replicate L.nslots 0)
  L.arrList.foldl (fun blk (a, _, cap) => blk ++ σ.take a cap) slots

/-- Words as little-endian bytes. -/
def wordsBytes (ws : Array Word) : ByteArray :=
  ws.foldl (fun b w => (List.range 8).foldl (fun b k => b.push (w >>> (8 * k).toUInt64).toUInt8) b)
    (ByteArray.emptyWithCapacity (8 * ws.size))

/-- Compile `prog` with layout `L` (with `comp`, `compile` unless `emit-wasm --locals` asks for
`compileL`), encode, check the counts, and write the module's files. Returns the module if it
compiled. -/
def emitWith (dir : System.FilePath) (name : String) (prog : Stmt) (L : Layout) (r : Result)
    (comp : Layout → Stmt → M Wasm.Module := compile) : IO (Result × Option Module) := do
  match comp L prog with
  | .error e => return ({ r with error := e }, none)
  | .ok m =>
    let body := (m.funcs.map (·.body)).flatten
    let bytes := encode m
    let r := { r with
      instrs := countL body, bytes := bytes.size, maxStack := maxStack body,
      slots := L.nslots, blockBytes := L.size, pages := pagesFor L.size,
      divs := countWhereL isDiv body, divMods := divMods prog,
      traps := countWhereL isUnreachable body, stores := stores prog, mulhis := mulhis prog }
    let r :=
      if r.divs != r.divMods then
        { r with error := s!"{r.divs} div_u and rem_u for {r.divMods} divisions and remainders" }
      else if r.traps != r.stores then
        { r with error := s!"{r.traps} unreachable for {r.stores} stores" }
      else { r with status := "emitted" }
    IO.FS.writeBinFile (dir / s!"{name}.wasm") bytes
    IO.FS.writeFile (dir / s!"{name}.wat") (wat m)
    IO.FS.writeFile (dir / s!"{name}.layout.json") (layoutJson L (pagesFor L.size) ++ "\n")
    return (r, some m)

/-- With `caps`, the layout uses those capacities instead of the ones from the run. -/
def emitCase (dir : System.FilePath) (name : String) (prog : Stmt)
    (inputs : List (Arr × Array Word)) (outs : List (Arr × Nat))
    (caps : Option (List (Arr × Nat)) := none) (comp : Layout → Stmt → M Wasm.Module := compile) :
    IO (Result × CT.State) := do
  let σ0 := State.ofInputs [] inputs
  let t0 ← IO.monoMsNow
  let σ ← IO.lazyPure fun _ => run prog σ0
  let _ := σ.mem.size
  let t1 ← IO.monoMsNow
  let L := layout prog (caps.getD (capacities inputs outs σ))
  let (r, m) ← emitWith dir name prog L { name, interpMs := t1 - t0 } comp
  if m.isSome then
    IO.FS.writeBinFile (dir / s!"{name}.init.bin") (wordsBytes (startBlock L inputs))
    IO.FS.writeBinFile (dir / s!"{name}.expect.bin") (wordsBytes (expectBlock L σ))
  IO.println r.line
  (← IO.getStdout).flush
  return (r, σ)

end WasmEmit
