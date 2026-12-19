import Wasm
import Lean.Data.Json

/-!
# Differential runs against V8 (`wasm-diff`, PLAN 14.9)

`diff.py` generates modules with `wasm-tools smith` and runs each one here and in V8
(`diff.mjs`), on the same invocations in the same order, and compares what they print. This
executable is the side of the semantics: it decodes a module with `Binary.decode`, validates it
with `checkModule`, instantiates it with `Module.inst` and `Module.initMem`, and runs `invoke`
(all from `Wasm`). It does not import `WasmSpectest.lean`, whose module defines its own `main`;
the helpers below are the few it needs on top of `Wasm`.

- `wasm-diff limits` prints the fuel, the call depth and the largest initial memory, as JSON.
- `wasm-diff info FILE.wasm...` prints one JSON line per module: `status` is `ok`,
  `unsupported` (outside the subset), `malformed` or `invalid` (rejected by the decoder or the
  validator), with the reason; for `ok`, the exports with the parameter and result types of the
  functions, and the memory's limits.
- `wasm-diff run JOB.json` reads a job, `{"module": PATH, "grow": PAGES, "invocations":
  [{"export": NAME, "args": ["i32:N", "i64:N", ...]}, ...]}` (values as unsigned decimals),
  instantiates the module, grows its memory by `grow` pages (0 if absent) as an embedder does
  with `mem_grow` (Section 7.1), and prints a line `{"module": "ok"}` (or the rejection, or
  `error` if the memory cannot grow so), then one JSON line per invocation, flushed as it ends:
  `n`, the invocation's index; `outcome`, one of `values` (with `values`), `trap` (with `trap`,
  the cause as `Trap.message` names it), `exhausted` (out of fuel or call depth) or `stuck`
  (with `why`); and `mem_size` and `mem_hash`, the size in bytes of the memory after the call
  and its FNV-1a 64 hash (16 hexadecimal digits; 0 bytes and the offset basis without a
  memory). The memory carries over from one invocation to the next, as in one instance of the
  module; after a trap it keeps the writes made before the trap. The run stops after
  `exhausted` or `stuck`, since an engine's state at that point need not be the interpreter's.
-/

open Wasm Lean

namespace Diff

/-- Fuel and call depth of every invocation. Fuel bounds the length of the longest chain of
instructions, loop iterations and calls (see `Wasm/Exec.lean`); the number of steps can be
larger. -/
def fuel : Nat := 1000000
def maxDepth : Nat := 1000
/-- The largest initial memory instantiated here, in pages; a module asking for more is
skipped. -/
def memLimit : Nat := 1024

/-- FNV-1a with 64 bits over the bytes. -/
def fnv1a64 (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- 16 lowercase hexadecimal digits. -/
def hex64 (x : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 x.toNat)
  "".pushn '0' (16 - s.length) ++ s

def typeStr : ValType → String
  | .i32 => "i32"
  | .i64 => "i64"

def showVal : Val → String
  | .i32 v => s!"i32:{v}"
  | .i64 v => s!"i64:{v}"

/-- `i32:N` or `i64:N`, with `N` an unsigned decimal below `2 ^ 32` or `2 ^ 64`. -/
def parseVal (s : String) : Except String Val :=
  match s.splitOn ":" with
  | ["i32", n] => match n.toNat? with
    | some k => if k < 2 ^ 32 then .ok (.i32 (UInt32.ofNat k)) else .error s!"out of range: {s}"
    | none => .error s!"bad value: {s}"
  | ["i64", n] => match n.toNat? with
    | some k => if k < 2 ^ 64 then .ok (.i64 (UInt64.ofNat k)) else .error s!"out of range: {s}"
    | none => .error s!"bad value: {s}"
  | _ => .error s!"bad value: {s}"

/-- Decode and validate: the module, or the kind of rejection (`malformed`, `unsupported`,
`invalid`) and why. -/
def load (b : ByteArray) : Except (String × String) Wasm.Module := do
  let m ← match Binary.decode b with
    | .ok m => pure m
    | .error (.malformed w) => throw ("malformed", w)
    | .error (.unsupported w) => throw ("unsupported", w)
  match checkModule m with
  | .error e => throw ("invalid", e)
  | .ok () => pure ()
  if let lim :: _ := m.mems then
    if lim.min > memLimit then throw ("unsupported", "memory larger than this harness allocates")
  return m

def obj (fields : List (String × Json)) : Json := Json.mkObj fields

def memFields (mem : Mem) : List (String × Json) :=
  [("mem_size", toJson mem.size), ("mem_hash", toJson (hex64 (fnv1a64 mem.bytes)))]

def exportJson (M : Wasm.Module) (e : Export) : Json :=
  match e.desc with
  | .func i =>
    let ft := match M.funcs[i]? with
      | some f => M.types.getD f.type ⟨[], []⟩
      | none => ⟨[], []⟩
    obj [("name", toJson e.name), ("kind", toJson "func"),
      ("params", toJson (ft.params.map typeStr)), ("results", toJson (ft.results.map typeStr))]
  | .mem _ => obj [("name", toJson e.name), ("kind", toJson "memory")]

def emit (j : Json) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn j.compress
  out.flush

def info (path : String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  emit <| match load b with
    | .error (k, w) => obj [("file", toJson path), ("status", toJson k), ("reason", toJson w)]
    | .ok M =>
      let mem := match M.mems with
        | lim :: _ => obj [("min", toJson lim.min), ("max", toJson lim.max)]
        | [] => Json.null
      obj [("file", toJson path), ("status", toJson "ok"), ("funcs", toJson M.funcs.length),
        ("memory", mem), ("exports", Json.arr (M.exports.map (exportJson M)).toArray)]

def run (jobPath : String) : IO Unit := do
  let job ← IO.ofExcept (Json.parse (← IO.FS.readFile jobPath))
  let modPath ← IO.ofExcept (job.getObjValAs? String "module")
  let invs ← IO.ofExcept (job.getObjValAs? (Array Json) "invocations")
  match load (← IO.FS.readBinFile modPath) with
  | .error (k, w) => emit (obj [("module", toJson k), ("reason", toJson w)])
  | .ok M =>
    let I := M.inst
    let grow := (job.getObjValAs? Nat "grow").toOption.getD 0
    let mut mem := M.initMem
    if grow > 0 then
      if M.mems.isEmpty || mem.pages + grow > I.memMax then
        emit (obj [("module", toJson "error"), ("reason", toJson "cannot grow the memory")])
        return
      mem := mem.grow grow
    emit (obj [("module", toJson "ok")])
    for k in [0:invs.size] do
      let inv := invs[k]!
      let name ← IO.ofExcept (inv.getObjValAs? String "export")
      let strs ← IO.ofExcept (inv.getObjValAs? (Array String) "args")
      let args ← IO.ofExcept (strs.mapM parseVal)
      let some e := M.exports.find? (·.name == name)
        | throw (IO.userError s!"no export {name}")
      let .func f := e.desc
        | throw (IO.userError s!"export {name} is not a function")
      let (r, mem', ()) := invoke I (fun () _ => ()) fuel maxDepth f args.toList mem ()
      mem := mem'
      let fields : List (String × Json) := match r with
        | .values vs => [("outcome", toJson "values"), ("values", toJson (vs.map showVal))]
        | .trap t => [("outcome", toJson "trap"), ("trap", toJson t.message)]
        | .exhausted => [("outcome", toJson "exhausted")]
        | .stuck w => [("outcome", toJson "stuck"), ("why", toJson w)]
      emit (obj ([("n", toJson k)] ++ fields ++ memFields mem))
      match r with
      | .exhausted | .stuck _ => break
      | _ => pure ()

end Diff

def main (args : List String) : IO UInt32 := do
  match args with
  | ["limits"] =>
    Diff.emit (Diff.obj [("fuel", toJson Diff.fuel), ("depth", toJson Diff.maxDepth),
      ("mem_limit_pages", toJson Diff.memLimit)])
    return 0
  | "info" :: files =>
    for f in files do Diff.info f
    return 0
  | ["run", job] =>
    Diff.run job
    return 0
  | _ =>
    IO.eprintln "usage: wasm-diff limits | wasm-diff info FILE.wasm... | wasm-diff run JOB.json"
    return 2
