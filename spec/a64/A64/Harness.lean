import A64.Run
import Arm64.Trusted.Linux.Effects
import Lean.Data.Json

/-!
# Emitting a program and checking it

`emitCase` runs a program on its inputs with the interpreter (`CT.run`), lays out the context
block with each array's capacity set to the larger of the size given and the size the run
reached (as `spec/kem`'s C printer does), compiles it, encodes every instruction, checks that
the model's decoder gives each instruction back, and writes:

- `NAME.s`: the listing in GNU syntax, for `llvm-mc`;
- `NAME.bin`: the code as little-endian words, for comparing with what `llvm-mc` assembles;
- `NAME.layout.json`: the block's size and each array's byte offset and capacity, for running
  the code outside Lean (`qemu.py`).

With `fuel > 0` it also runs the code under the model for at most `fuel` steps, from a block
holding the inputs, and compares the final block with the interpreter's final state.
-/

namespace A64

open Arm64 AsmCore CT

structure Result where
  name : String
  /-- Empty if the program compiled and every check that ran passed. -/
  error : String := ""
  instrs : Nat := 0
  regs : Nat := 0
  maxBranch : Nat := 0
  slots : Nat := 0
  blockBytes : Nat := 0
  /-- `udiv`s in the code, and `/` and `%` in the program. -/
  udivs : Nat := 0
  divMods : Nat := 0
  decodeOk : Bool := false
  /-- `"same"`, `"not run"`, or what went wrong. -/
  model : String := "not run"
  steps : Nat := 0
  interpMs : Nat := 0
  modelMs : Nat := 0

def Result.ok (r : Result) : Bool :=
  r.error.isEmpty && r.decodeOk &&
    ["same", "not run", "refused, as it should be", "stopped at brk #1"].contains r.model

def Result.line (r : Result) : String :=
  "\t".intercalate [r.name, toString r.instrs, toString (4 * r.instrs), toString r.regs,
    toString r.maxBranch, toString r.slots, toString r.blockBytes, toString r.udivs,
    toString r.divMods, toString r.decodeOk, r.model,
    toString r.steps, toString r.interpMs, toString r.modelMs, if r.error.isEmpty then "-" else r.error]

def header : String :=
  "name\tinstructions\tbytes\tregisters\tmax_branch\tslots\tblock_bytes\tudiv\tdiv_mod\tdecode\tmodel\tsteps\tinterp_ms\tmodel_ms\terror"

/-- Capacities: the size given for each input and output, raised to the size the run reached. -/
def capacities (inputs : List (Arr × Array Word)) (outs : List (Arr × Nat)) (σ : CT.State) :
    List (Arr × Nat) :=
  let given := inputs.map (fun (a, xs) => (a, xs.size)) ++ outs
  let names := EmitC.dedup (given.map (·.1) ++ (σ.mem.toList.map (·.1)).mergeSort (· ≤ ·))
  names.map fun a =>
    let g := (given.filter (·.1 == a)).foldl (fun m (_, n) => max m n) 0
    (a, max g ((σ.mem[a]?.map (·.size)).getD 0))

def wordsBytes (ws : Array (BitVec 32)) : ByteArray :=
  ws.foldl (fun b w =>
    let n := w.toNat
    ((b.push (n % 256).toUInt8).push ((n >>> 8) % 256).toUInt8 |>.push ((n >>> 16) % 256).toUInt8
      |>.push ((n >>> 24) % 256).toUInt8)) ByteArray.empty

/-- The block's layout as JSON: its size in bytes, the number of slots, and each array's name,
byte offset and capacity in words. -/
def layoutJson (L : Layout) : String :=
  let arr := fun (x : Arr × Nat × Nat) =>
    Lean.Json.mkObj [("name", x.1), ("offset", x.2.1), ("cap", x.2.2)]
  (Lean.Json.mkObj [("block_bytes", L.size), ("slots", L.nslots),
    ("arrays", Lean.Json.arr (L.arrList.map arr).toArray)]).compress

def listing (code : Array Instr) : Option String :=
  code.foldlM (fun acc i => (asm i).map fun t => acc ++ "  " ++ t ++ "\n") ".text\n"

/-- Compile `prog` with layout `L`, encode, check the decoder, and write the files. -/
def emitWith (dir : System.FilePath) (name : String) (prog : Stmt) (L : Layout) (r : Result) :
    IO (Result × Array (BitVec 32)) := do
  match compile L prog with
  | .error e => return ({ r with error := e }, #[])
  | .ok code =>
    let r := { r with
      instrs := code.size, regs := maxDepthE prog, maxBranch := maxBranch code,
      slots := L.nslots, blockBytes := L.size, udivs := (code.filter isUdiv).size,
      divMods := divMods prog }
    let outside := code.filter fun i => !isDitCovered i && !allowedNonDit i
    let r := match outside[0]? with
      | some i => { r with error := s!"outside FEAT_DIT: {reprStr i}" }
      | none =>
        if r.udivs != r.divMods then
          { r with error := s!"{r.udivs} udiv for {r.divMods} divisions and remainders" }
        else r
    match code.mapM enc with
    | none =>
      let bad := (code.find? fun i => (enc i).isNone).map (fun i => reprStr i) |>.getD "?"
      return ({ r with error := s!"no encoding for {bad}" }, #[])
    | some words =>
      let mismatch := (code.zip words).find? fun (i, w) => decode w != some i
      let r := match mismatch with
        | some (i, w) => { r with error := s!"decode {w.toHex} is not {reprStr i}" }
        | none => { r with decodeOk := true }
      match listing code with
      | none => return ({ r with error := "no listing" }, words)
      | some text =>
        IO.FS.writeFile (dir / s!"{name}.s") text
        IO.FS.writeBinFile (dir / s!"{name}.bin") (wordsBytes words)
        IO.FS.writeFile (dir / s!"{name}.layout.json") (layoutJson L ++ "\n")
        return (r, words)

/-- Run under the model and compare with the interpreter's final state. -/
def modelCheck (L : Layout) (inputs : List (Arr × Array Word)) (σ : CT.State)
    (words : Array (BitVec 32)) (fuel : Nat) (r : Result) : IO Result := do
  let t0 ← IO.monoMsNow
  let (s, n) ← IO.lazyPure fun _ => runSteps fuel (start words (startBlock L inputs))
  let verdict :=
    if s.status != .Halted then s!"stopped with status {reprStr s.status} after {n} steps"
    else if s.pc != BitVec.ofNat 64 retAddr then s!"halted at pc {s.pc.toHex} after {n} steps"
    else match compare L σ s with
      | some d => s!"differs: {d}"
      | none => "same"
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
  let (r, words) ← emitWith dir name prog L { name, interpMs := t1 - t0 }
  let r ← if fuel > 0 && r.error.isEmpty then modelCheck L inputs σ words fuel r else pure r
  IO.println r.line
  (← IO.getStdout).flush
  return (r, σ)

end A64
