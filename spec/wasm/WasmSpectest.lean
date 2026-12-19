import Wasm
import Lean.Data.Json

/-!
# Running the specification's test suite (`wasm-spectest`)

`wasm-spectest FILE.json` reads a test script converted by `wasm-tools json-from-wast` (the
JSON file and the `.wasm` files next to it) and runs its commands in order against
`Wasm/Binary.lean`, `Wasm/Valid.lean` and `Wasm/Exec.lean`. It prints one line per command,
tab-separated: `line`, command, `pass`, `fail` or `skip`, the reason, details. Then a summary.

- `module`: decoded with `Binary.decodeModule`. A module with imports, a start function, more
  than one memory or a 64-bit memory is skipped, and so are the commands that use it. In the
  others, a function is run only if it is in the subset, its type and the types of the
  functions it calls are, it validates (`checkFunc`; a valid module's function that does not
  validate is a failure), and the functions it calls are run too. Tables, globals and element
  segments are ignored, since no function of the subset can reach them; data segments with
  constant offsets are written into the memory at instantiation.
- `assert_return`, `action`: invoke the export with `i32`/`i64` arguments and compare the
  results. Commands with floating-point or reference arguments or results are skipped.
- `assert_trap`: the invocation must trap, with the cause the message names.
- `assert_exhaustion`: the invocation must run out of call depth or fuel.
- `assert_invalid`: the module must be in the subset (`Binary.decode`), else the command is
  skipped; then `checkModule` must reject it. A decoder that calls it malformed fails.
- `assert_malformed` with a binary module: `Binary.decodeModule` must reject it as malformed.
  Text-format modules are skipped.
- `register`, `module_instance` and the like: skipped.
-/

open Wasm Lean

namespace Spectest

/-- Call depth and fuel for every invocation. -/
def maxDepth : Nat := 1000
def fuel : Nat := 100000000
/-- The largest memory instantiated or grown to here, in pages (64 MiB); the specification
lets an engine refuse to grow a memory, and a module asking for more at instantiation is
skipped. -/
def memLimit : Nat := 1024

inductive Status where
  | pass | fail | skip
  deriving BEq

def Status.str : Status → String
  | .pass => "pass" | .fail => "fail" | .skip => "skip"

/-- A module ready to run. -/
structure Instance where
  inst : Inst
  mem : Mem
  /-- For each function, `none` if it can run here, else why not. -/
  runnable : Array (Option String)
  exports : List (String × Option Nat)

/-- The current module: an instance, or why there is none. -/
abbrev Current := Except String Instance

/-- The functions called directly in a body. -/
partial def calls (is : List Instr) : List Nat :=
  is.flatMap fun
    | .call f => [f]
    | .block _ b | .loop _ b => calls b
    | .if_ _ t e => calls t ++ calls e
    | _ => []

def readModule (dir : System.FilePath) (file : String) : IO ByteArray :=
  IO.FS.readBinFile (dir / file)

/-- Instantiate the part of a decoded module that is in the subset. `error` gives the reason
for a skip; `fail` in the second component a failure (a valid function rejected). -/
def instantiate (d : Binary.Decoded) : Except String (Instance ⊕ String) := do
  if let some w := d.blockers[0]? then throw s!"module outside the subset: {w}"
  let n := d.funcs.size
  let ftOf (ty : Nat) : Option FuncType := (d.types[ty]?).bind id
  let fts : Array (Option FuncType) := d.funcs.map ftOf
  let dummy : FuncType := ⟨[], []⟩
  let typesList : List FuncType := d.types.toList.map (·.getD dummy)
  let funcTypes : Array FuncType := fts.map (·.getD dummy)
  let hasMem := !d.mems.isEmpty
  -- why each function cannot be checked, if it cannot
  let mut why : Array (Option String) := Array.replicate n none
  for i in [0:n] do
    match fts[i]!, d.codes[i]! with
    | none, _ => why := why.set! i (some "function type outside the subset")
    | some _, .error w => why := why.set! i (some w)
    | some _, .ok (_, body) =>
      if (calls body).any (fun f => f ≥ n || (fts[f]!).isNone) then
        why := why.set! i (some "calls a function outside the subset")
  -- validate the functions that can be checked
  for i in [0:n] do
    if why[i]!.isNone then
      match d.codes[i]! with
      | .ok (locals, body) =>
        match checkFunc typesList funcTypes hasMem ⟨d.funcs[i]!, locals, body⟩ with
        | .ok () => pure ()
        | .error e => return .inr s!"function {i} of a valid module does not validate: {e}"
      | .error _ => pure ()
  -- a function runs if it and every function it calls can
  let mut changed := true
  while changed do
    changed := false
    for i in [0:n] do
      if why[i]!.isNone then
        match d.codes[i]! with
        | .ok (_, body) =>
          if (calls body).any (fun f => (why[f]!).isSome) then
            why := why.set! i (some "calls a function outside the subset")
            changed := true
        | .error _ => pure ()
  let funcs : Array FuncInst := (Array.range n).map fun i =>
    match fts[i]!, d.codes[i]! with
    | some ft, .ok (locals, body) => { type := ft, locals, body }
    | _, _ => { type := dummy, locals := [], body := [.unreachable] }
  let (memMax, mem) ← match d.mems[0]? with
    | none => pure (0, Mem.new 0)
    | some lim =>
      if lim.min > memLimit then throw "memory larger than this harness allocates"
      else pure (min (lim.max.getD 65536) memLimit, Mem.new lim.min)
  let mut mem := mem
  for seg in d.datas do
    if seg.active then
      match seg.offset with
      | some off =>
        if off + seg.init.size > mem.size then throw "data segment out of bounds"
        for j in [0:seg.init.size] do
          mem := mem.setByte (off + j) seg.init[j]!
      | none => throw "data segment without a constant offset"
  let exports := d.exports.toList.map fun (nm, e) => match e with
    | some (.func i) => (nm, some i)
    | _ => (nm, none)
  return .inl { inst := ⟨funcs, memMax⟩, mem, runnable := why, exports }

def parseInt (s : String) : Option Int :=
  if s.startsWith "-" then (s.drop 1).toNat?.map fun n => -(n : Int) else s.toNat?.map (·)

/-- An argument or expected value: `none` if it is not an `i32` or `i64`. -/
def parseVal (j : Json) : Except String (Option Val) := do
  let ty ← j.getObjValAs? String "type"
  match ty with
  | "i32" | "i64" =>
    let v ← j.getObjValAs? String "value"
    let some z := parseInt v | throw s!"bad value {v}"
    return some (if ty == "i32" then .i32 (UInt32.ofBitVec (BitVec.ofInt 32 z))
      else .i64 (UInt64.ofBitVec (BitVec.ofInt 64 z)))
  | _ => return none

def showVal : Val → String
  | .i32 v => s!"i32:{v}"
  | .i64 v => s!"i64:{v}"

def showVals (vs : List Val) : String := " ".intercalate (vs.map showVal)

structure Report where
  status : Status
  reason : String
  detail : String := ""

def pass (detail : String := "") : Report := ⟨.pass, "", detail⟩
def fail (reason : String) (detail : String := "") : Report := ⟨.fail, reason, detail⟩
def skip (reason : String) (detail : String := "") : Report := ⟨.skip, reason, detail⟩

structure St where
  cur : Current := .error "no module yet"
  named : List (String × Current) := []

/-- The module an action refers to. -/
def target (st : St) (action : Json) : Current :=
  match action.getObjValAs? String "module" with
  | .ok nm => (st.named.lookup nm).getD (.error s!"no module {nm}")
  | .error _ => st.cur

/-- Run an `invoke` action; `error` is a skip reason. -/
def invokeAction (inst : Instance) (action : Json) :
    Except String (Result × Instance) := do
  let ty ← action.getObjValAs? String "type"
  unless ty == "invoke" do throw s!"{ty} action"
  let field ← action.getObjValAs? String "field"
  let args ← (← action.getObjValAs? (Array Json) "args").mapM parseVal
  unless args.all Option.isSome do throw "floating-point or reference argument"
  let some e := inst.exports.lookup field | throw s!"no export {field}"
  let some f := e | throw "export is not a function"
  if let some w := inst.runnable[f]?.join then throw s!"function outside the subset: {w}"
  let (r, mem, ()) := invoke inst.inst (fun () _ => ()) fuel maxDepth f
    (args.toList.filterMap id) inst.mem ()
  return (r, { inst with mem })

def strictModule (dir : System.FilePath) (cmd : Json) :
    IO (Except Report Wasm.Module) := do
  let mt := (cmd.getObjValAs? String "module_type").toOption.getD ""
  let file ← match mt, cmd.getObjValAs? String "binary_filename" with
    | "binary", _ => pure ((cmd.getObjValAs? String "filename").toOption.getD "")
    | _, .ok b => pure b
    | _, .error _ => return .error (skip "text-format module")
  let bytes ← readModule dir file
  match Binary.decode bytes with
  | .ok m => return .ok m
  | .error (.unsupported w) => return .error (skip s!"module outside the subset: {w}")
  | .error (.malformed w) => return .error (fail "decoder rejects a well-formed module" w)

/-- Run one command. -/
def runCmd (dir : System.FilePath) (st : St) (cmd : Json) : IO (Report × St) := do
  let ty := (cmd.getObjValAs? String "type").toOption.getD ""
  match ty with
  | "module" | "module_definition" =>
    let file := (cmd.getObjValAs? String "filename").toOption.getD ""
    let bytes ← readModule dir file
    let (rep, cur) : Report × Current := match Binary.decodeModule bytes with
      | .error (.malformed w) => (fail "decoder rejects a valid module" w, .error "module failed")
      | .error (.unsupported w) =>
        (skip s!"module outside the subset: {w}", .error s!"module outside the subset: {w}")
      | .ok d => match instantiate d with
        | .error w => (skip w, .error w)
        | .ok (.inr w) => (fail "validator rejects a valid module" w, .error "module failed")
        | .ok (.inl i) =>
          let nrun := (i.runnable.filter Option.isNone).size
          (pass s!"{nrun} of {i.runnable.size} functions in the subset", .ok i)
    if ty == "module_definition" then return (rep, st)
    let named := match cmd.getObjValAs? String "name" with
      | .ok nm => (nm, cur) :: st.named
      | .error _ => st.named
    return (rep, { cur, named })
  | "assert_return" | "action" =>
    let action := (cmd.getObjVal? "action").toOption.getD Json.null
    match target st action with
    | .error w => return (skip w, st)
    | .ok inst =>
      let expected ← match cmd.getObjValAs? (Array Json) "expected" with
        | .ok es => pure es
        | .error _ => pure #[]
      let exp := expected.mapM parseVal
      match exp with
      | .error w => return (fail "bad command" w, st)
      | .ok exp =>
      if !exp.all Option.isSome then return (skip "floating-point or reference result", st)
      let exp := exp.toList.filterMap id
      match invokeAction inst action with
      | .error w => return (skip w, st)
      | .ok (r, inst') =>
        let cur : Current :=
          if (action.getObjValAs? String "module").isOk then st.cur else .ok inst'
        let st := { st with cur }
        match r with
        | .values vs =>
          if ty == "action" || vs == exp then return (pass, st)
          else return (fail "wrong result" s!"got {showVals vs}, expected {showVals exp}", st)
        | .trap t => return (fail "unexpected trap" t.message, st)
        | .exhausted => return (fail "exhausted", st)
        | .stuck w => return (fail "stuck" w, st)
  | "assert_trap" | "assert_exhaustion" =>
    let action := (cmd.getObjVal? "action").toOption.getD Json.null
    let text := (cmd.getObjValAs? String "text").toOption.getD ""
    match target st action with
    | .error w => return (skip w, st)
    | .ok inst =>
      match invokeAction inst action with
      | .error w => return (skip w, st)
      | .ok (r, inst') =>
        let cur : Current :=
          if (action.getObjValAs? String "module").isOk then st.cur else .ok inst'
        let st := { st with cur }
        match r, ty with
        | .trap t, "assert_trap" =>
          if text.startsWith t.message then return (pass, st)
          else return (fail "wrong trap" s!"got {t.message}, expected {text}", st)
        | .exhausted, "assert_exhaustion" => return (pass, st)
        | .values vs, _ => return (fail "no trap" s!"got {showVals vs}, expected {text}", st)
        | .trap t, _ => return (fail "trap instead of exhaustion" t.message, st)
        | .exhausted, _ => return (fail "exhausted instead of trap" text, st)
        | .stuck w, _ => return (fail "stuck" w, st)
  | "assert_invalid" =>
    match ← strictModule dir cmd with
    | .error r => return (r, st)
    | .ok m =>
      match checkModule m with
      | .error e => return (pass e, st)
      | .ok () => return (fail "validator accepts an invalid module"
          ((cmd.getObjValAs? String "text").toOption.getD ""), st)
  | "assert_malformed" =>
    let mt := (cmd.getObjValAs? String "module_type").toOption.getD ""
    if mt != "binary" then return (skip "text-format module", st)
    let file := (cmd.getObjValAs? String "filename").toOption.getD ""
    let bytes ← readModule dir file
    match Binary.decodeModule bytes with
    | .error (.malformed w) => return (pass w, st)
    | .error (.unsupported w) => return (skip s!"decoder stopped outside the subset: {w}", st)
    | .ok d =>
      let stopped := d.codes.toList.filterMap fun c => match c with
        | .error w => if w.startsWith "unknown instruction" || w.startsWith "atomic" then some w
          else none
        | .ok _ => none
      match stopped with
      | w :: _ => return (skip s!"decoder stopped outside the subset: {w}", st)
      | [] => return (fail "decoder accepts a malformed module"
          ((cmd.getObjValAs? String "text").toOption.getD ""), st)
  | "register" => return (skip "register (imports are outside the subset)", st)
  | ty => return (skip s!"{ty} command", st)

end Spectest

open Spectest in
def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "usage: wasm-spectest FILE.json"
    return 2
  let path : System.FilePath := path
  let dir := path.parent.getD "."
  let j ← match Json.parse (← IO.FS.readFile path) with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"{path}: {e}")
  let cmds ← match j.getObjValAs? (Array Json) "commands" with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"{path}: {e}")
  let mut st : St := {}
  let mut counts : Array Nat := #[0, 0, 0]
  for cmd in cmds do
    let line := (cmd.getObjValAs? Nat "line").toOption.getD 0
    let ty := (cmd.getObjValAs? String "type").toOption.getD ""
    let (r, st') ← runCmd dir st cmd
    st := st'
    let k := match r.status with | .pass => 0 | .fail => 1 | .skip => 2
    counts := counts.modify k (· + 1)
    IO.println s!"{line}\t{ty}\t{r.status.str}\t{r.reason}\t{r.detail}"
  IO.println s!"summary\t{cmds.size} commands\t{counts[0]!} passed\t{counts[1]!} failed\t{counts[2]!} skipped"
  return if counts[1]! == 0 then 0 else 1
