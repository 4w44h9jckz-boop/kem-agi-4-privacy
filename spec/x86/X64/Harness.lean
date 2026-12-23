import X64.Run
import X64.Isa
import Lean.Data.Json

/-!
# Emitting a program and checking it

`emitCase` runs a program on its inputs with the interpreter (`CT.run`), lays out the context
block with each array's capacity set to the larger of the size given and the size the run
reached (as `spec/kem`'s C printer does), compiles it, encodes every instruction, checks the
instructions it uses, and writes:

- `NAME.s`: the listing in AT&T syntax, for `llvm-mc`;
- `NAME.bin`: the code's bytes, for comparing with what `llvm-mc` assembles;
- `NAME.layout.json`: the block's size, its slots (the variables' first, then the hidden ones)
  and each array's byte offset and capacity, for running the code outside Lean (`native.py`);
- `NAME.init.bin` and `NAME.expect.bin`: the block that holds the inputs, and the block the
  interpreter's final state gives (zero in the hidden slots, which `native.py` does not
  compare), as little-endian words.

The instruction check: every instruction is a data instruction in Intel's DOIT list
(`isDoitData`), control flow (`isControl`), a `div` (one for each `/` and `%` in the program),
or a `ud2` (one for each store). The decoder check: note 000015's decoder reads every
instruction's bytes as the instruction `isaOf` gives (`decodeOk`).

With `fuel > 0` it also runs the code under the model (`runCount`, which is `X86.runP`) for at
most `fuel` steps from a block holding the inputs, and compares the final block with the
interpreter's final state and the registers with what the System V ABI asks of a return.
-/

namespace X64

open X86 CT

structure Result where
  name : String
  /-- Empty if the program compiled and every check that ran passed. -/
  error : String := ""
  instrs : Nat := 0
  bytes : Nat := 0
  regs : Nat := 0
  /-- Callee-saved registers pushed. -/
  saved : Nat := 0
  maxBranch : Nat := 0
  slots : Nat := 0
  blockBytes : Nat := 0
  /-- `div`s in the code, and `/` and `%` in the program. -/
  divs : Nat := 0
  divMods : Nat := 0
  /-- `ud2`s in the code, and stores in the program. -/
  ud2s : Nat := 0
  stores : Nat := 0
  /-- Every instruction encodes, with the length the model's instruction carries. -/
  encodeOk : Bool := false
  /-- Note 000015's decoder reads every instruction's bytes as `isaOf` gives it. -/
  decodeOk : Bool := false
  /-- `"same"`, `"not run"`, or what went wrong. -/
  model : String := "not run"
  steps : Nat := 0
  interpMs : Nat := 0
  modelMs : Nat := 0

def Result.ok (r : Result) : Bool :=
  r.error.isEmpty && r.encodeOk && r.decodeOk &&
    ["same", "not run", "refused, as it should be", "stopped at ud2"].contains r.model

def Result.line (r : Result) : String :=
  "\t".intercalate [r.name, toString r.instrs, toString r.bytes, toString r.regs,
    toString r.saved, toString r.maxBranch, toString r.slots, toString r.blockBytes,
    toString r.divs, toString r.divMods, toString r.ud2s, toString r.stores,
    toString r.encodeOk, toString r.decodeOk, r.model, toString r.steps, toString r.interpMs, toString r.modelMs,
    if r.error.isEmpty then "-" else r.error]

def header : String :=
  "name\tinstructions\tbytes\tregisters\tsaved\tmax_branch\tslots\tblock_bytes\tdiv\tdiv_mod\tud2\tstores\tencode\tdecode\tmodel\tsteps\tinterp_ms\tmodel_ms\terror"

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
(the number of variables), and each array's name, byte offset and capacity in words. -/
def layoutJson (L : Layout) : String :=
  let arr := fun (x : Arr × Nat × Nat) =>
    Lean.Json.mkObj [("name", x.1), ("offset", x.2.1), ("cap", x.2.2)]
  (Lean.Json.mkObj [("block_bytes", L.size), ("slots", L.nslots), ("hidden", L.hidden),
    ("arrays", Lean.Json.arr (L.arrList.map arr).toArray)]).compress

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

/-- Compile `prog` with layout `L`, encode, check the instructions, and write the files. -/
def emitWith (dir : System.FilePath) (name : String) (prog : Stmt) (L : Layout) (r : Result) :
    IO (Result × Array Instr) := do
  match compile L prog with
  | .error e => return ({ r with error := e }, #[])
  | .ok code =>
    let r := { r with
      instrs := code.size, bytes := bytes code, regs := maxDepthE prog,
      saved := (code.filter fun (i : Instr) => match i.op with | .push .. => true | _ => false).size,
      maxBranch := maxBranch code, slots := L.nslots, blockBytes := L.size,
      divs := (code.filter fun (i : Instr) => isDiv i.op).size, divMods := divMods prog,
      ud2s := (code.filter fun (i : Instr) => isUd2 i.op).size, stores := stores prog }
    let outside := code.filter fun (i : Instr) =>
      !isDoitData i.op && !isControl i.op && !isDiv i.op && !isUd2 i.op
    let r := match outside[0]? with
      | some i => { r with error := s!"not a DOIT data instruction or control flow: {reprStr i.op}" }
      | none =>
        if r.divs != r.divMods then
          { r with error := s!"{r.divs} div for {r.divMods} divisions and remainders" }
        else if r.ud2s != r.stores then { r with error := s!"{r.ud2s} ud2 for {r.stores} stores" }
        else r
    match code.mapM (enc ·.op) with
    | none => return ({ r with error := "no encoding" }, code)
    | some bs =>
      let bad := (code.zip bs).find? fun (i, b) => b.size != i.len
      let r := match bad with
        | some (i, _) => { r with error := s!"length of {reprStr i.op} is not its encoding's" }
        | none => { r with encodeOk := true }
      let r := { r with decodeOk := code.all (decodeOk ·.op) }
      match listing code with
      | none => return ({ r with error := "no listing" }, code)
      | some text =>
        IO.FS.writeFile (dir / s!"{name}.s") text
        IO.FS.writeBinFile (dir / s!"{name}.bin") ⟨bs.foldl (· ++ ·) #[]⟩
        IO.FS.writeFile (dir / s!"{name}.layout.json") (layoutJson L ++ "\n")
        return (r, code)

/-- Run under the model and compare with the interpreter. -/
def modelCheck (L : Layout) (inputs : List (Arr × Array Word)) (σ : CT.State)
    (code : Array Instr) (fuel : Nat) (r : Result) : IO Result := do
  let t0 ← IO.monoMsNow
  let (s, n) ← IO.lazyPure fun _ => runCount (place code) fuel (start (startBlock L inputs)) 0
  let verdict :=
    match s.ms with
    | some (.outsideProgram _) =>
      match abiCheck s with
      | some d => s!"returned, but {d}"
      | none => match compare L σ s with
        | some d => s!"differs: {d}"
        | none => "same"
    | ms => s!"{stopText ms} at {s.rip.toHex} after {n} steps"
  let t1 ← IO.monoMsNow
  return { r with model := verdict, steps := n, modelMs := t1 - t0 }

/-- With `caps`, the layout uses those capacities instead of the ones from the run. -/
def emitCase (dir : System.FilePath) (name : String) (prog : Stmt)
    (inputs : List (Arr × Array Word)) (outs : List (Arr × Nat)) (fuel : Nat := 0)
    (caps : Option (List (Arr × Nat)) := none) : IO (Result × CT.State) := do
  let σ0 := State.ofInputs [] inputs
  let t0 ← IO.monoMsNow
  let σ ← IO.lazyPure fun _ => run prog σ0
  let _ := σ.mem.size
  let t1 ← IO.monoMsNow
  let L := layout prog (caps.getD (capacities inputs outs σ))
  let (r, code) ← emitWith dir name prog L { name, interpMs := t1 - t0 }
  if r.error.isEmpty then
    IO.FS.writeBinFile (dir / s!"{name}.init.bin") (wordsBytes (startBlock L inputs))
    IO.FS.writeBinFile (dir / s!"{name}.expect.bin") (wordsBytes (expectBlock L σ))
  let r ← if fuel > 0 && r.error.isEmpty then modelCheck L inputs σ code fuel r else pure r
  IO.println r.line
  (← IO.getStdout).flush
  return (r, σ)

end X64
