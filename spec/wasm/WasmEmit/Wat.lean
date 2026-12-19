import WasmEmit.Encode

/-!
# The text format of a module (Section 6 of the WebAssembly specification)

`wat : Wasm.Module → String` prints a module in the text format, with plain (not folded)
instructions, one per line, and numeric indices only (no `$` names, so that `wasm-tools parse`
writes no name section). `check.py` checks that `wasm-tools parse` of the text gives the bytes
`encode` writes. The printer follows the encoder's choices: an `if` whose `else` branch is empty
is printed without `else`, every alignment and offset is printed, and a constant is printed as
the signed value its LEB128 encodes.
-/

namespace WasmEmit

open Wasm

def valTypeName : ValType → String
  | .i32 => "i32"
  | .i64 => "i64"

def unName : IUnOp → String
  | .clz => "clz" | .ctz => "ctz" | .popcnt => "popcnt"

def binName : IBinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div_u => "div_u" | .div_s => "div_s"
  | .rem_u => "rem_u" | .rem_s => "rem_s" | .and => "and" | .or => "or" | .xor => "xor"
  | .shl => "shl" | .shr_u => "shr_u" | .shr_s => "shr_s" | .rotl => "rotl" | .rotr => "rotr"

def relName : IRelOp → String
  | .eq => "eq" | .ne => "ne" | .lt_u => "lt_u" | .lt_s => "lt_s" | .gt_u => "gt_u"
  | .gt_s => "gt_s" | .le_u => "le_u" | .le_s => "le_s" | .ge_u => "ge_u" | .ge_s => "ge_s"

def blockTypeText : BlockType → String
  | .none => ""
  | .val t => s!" (result {valTypeName t})"

/-- `offset=` and `align=` (in bytes, the binary format's exponent as a power of 2). -/
def memArgText (m : MemArg) : String := s!" offset={m.offset} align={2 ^ m.align}"

/-- An instruction with no body, as text. -/
def plain : Instr → String
  | .unreachable => "unreachable"
  | .nop => "nop"
  | .drop => "drop"
  | .select => "select"
  | .select_t ts => "select (result" ++ String.join (ts.map (" " ++ valTypeName ·)) ++ ")"
  | .br l => s!"br {l}"
  | .br_if l => s!"br_if {l}"
  | .return_ => "return"
  | .call f => s!"call {f}"
  | .br_table ls l => "br_table" ++ String.join (ls.map (s!" {·}")) ++ s!" {l}"
  | .local_get i => s!"local.get {i}"
  | .local_set i => s!"local.set {i}"
  | .local_tee i => s!"local.tee {i}"
  | .i32_load m => "i32.load" ++ memArgText m
  | .i64_load m => "i64.load" ++ memArgText m
  | .i64_load8_u m => "i64.load8_u" ++ memArgText m
  | .i64_load32_u m => "i64.load32_u" ++ memArgText m
  | .i32_store m => "i32.store" ++ memArgText m
  | .i64_store m => "i64.store" ++ memArgText m
  | .i64_store8 m => "i64.store8" ++ memArgText m
  | .i64_store32 m => "i64.store32" ++ memArgText m
  | .memory_size => "memory.size"
  | .i32_load8_s m => "i32.load8_s" ++ memArgText m
  | .i32_load8_u m => "i32.load8_u" ++ memArgText m
  | .i32_load16_s m => "i32.load16_s" ++ memArgText m
  | .i32_load16_u m => "i32.load16_u" ++ memArgText m
  | .i64_load8_s m => "i64.load8_s" ++ memArgText m
  | .i64_load16_s m => "i64.load16_s" ++ memArgText m
  | .i64_load16_u m => "i64.load16_u" ++ memArgText m
  | .i64_load32_s m => "i64.load32_s" ++ memArgText m
  | .i32_store8 m => "i32.store8" ++ memArgText m
  | .i32_store16 m => "i32.store16" ++ memArgText m
  | .i64_store16 m => "i64.store16" ++ memArgText m
  | .memory_grow => "memory.grow"
  | .i32_const v => s!"i32.const {signed 32 v.toNat}"
  | .i64_const v => s!"i64.const {signed 64 v.toNat}"
  | .iun t op => s!"{valTypeName t}.{unName op}"
  | .ibin t op => s!"{valTypeName t}.{binName op}"
  | .ieqz t => s!"{valTypeName t}.eqz"
  | .irel t op => s!"{valTypeName t}.{relName op}"
  | .i32_wrap_i64 => "i32.wrap_i64"
  | .i64_extend_i32_u => "i64.extend_i32_u"
  | .i64_extend_i32_s => "i64.extend_i32_s"
  | .i32_extend8_s => "i32.extend8_s"
  | .i32_extend16_s => "i32.extend16_s"
  | .i64_extend8_s => "i64.extend8_s"
  | .i64_extend16_s => "i64.extend16_s"
  | .i64_extend32_s => "i64.extend32_s"
  | .block .. | .loop .. | .if_ .. => ""

def indent (n : Nat) : String := "".pushn ' ' (2 * n)

mutual
/-- An instruction's lines at nesting `n`, appended to `out`. -/
def watInstr (n : Nat) (out : String) : Instr → String
  | .block bt body =>
    let out := watInstrs (n + 1) (out ++ indent n ++ "block" ++ blockTypeText bt ++ "\n") body
    out ++ indent n ++ "end\n"
  | .loop bt body =>
    let out := watInstrs (n + 1) (out ++ indent n ++ "loop" ++ blockTypeText bt ++ "\n") body
    out ++ indent n ++ "end\n"
  | .if_ bt thn els =>
    let out := watInstrs (n + 1) (out ++ indent n ++ "if" ++ blockTypeText bt ++ "\n") thn
    let out := match els with
      | [] => out
      | _ => watInstrs (n + 1) (out ++ indent n ++ "else\n") els
    out ++ indent n ++ "end\n"
  | i => out ++ indent n ++ plain i ++ "\n"

def watInstrs (n : Nat) (out : String) : List Instr → String
  | [] => out
  | i :: is => watInstrs n (watInstr n out i) is
end

def typesText (ts : List ValType) : String := " ".intercalate (ts.map valTypeName)

def funcTypeText (ft : FuncType) : String :=
  "(func" ++ (if ft.params.isEmpty then "" else s!" (param {typesText ft.params})") ++
    (if ft.results.isEmpty then "" else s!" (result {typesText ft.results})") ++ ")"

/-- A string literal: printable ASCII as it is, other bytes as `\hh`. -/
def strText (s : String) : String :=
  let hex (n : Nat) : String := String.singleton (Nat.digitChar (n / 16)) ++
    String.singleton (Nat.digitChar (n % 16))
  "\"" ++ s.toUTF8.foldl (fun acc c =>
    let n := c.toNat
    if 0x20 ≤ n ∧ n < 0x7F ∧ n ≠ 0x22 ∧ n ≠ 0x5C then acc.push (Char.ofNat n)
    else acc ++ "\\" ++ hex n) "" ++ "\""

def limitsText (l : Limits) : String :=
  match l.max with
  | none => s!"{l.min}"
  | some m => s!"{l.min} {m}"

/-- The module as text: types, functions, memories, exports, in index order. -/
def wat (m : Module) : String := Id.run do
  let mut out := "(module\n"
  for (t, k) in m.types.zip (List.range m.types.length) do
    out := out ++ s!"  (type (;{k};) {funcTypeText t})\n"
  for (f, k) in m.funcs.zip (List.range m.funcs.length) do
    let ft := m.types[f.type]?.getD ⟨[], []⟩
    let sig := (if ft.params.isEmpty then "" else s!" (param {typesText ft.params})") ++
      (if ft.results.isEmpty then "" else s!" (result {typesText ft.results})")
    let locals := if f.locals.isEmpty then "" else s!" (local {typesText f.locals})"
    out := out ++ s!"  (func (;{k};) (type {f.type}){sig}{locals}\n"
    out := watInstrs 2 out f.body
    out := out ++ "  )\n"
  for (l, k) in m.mems.zip (List.range m.mems.length) do
    out := out ++ s!"  (memory (;{k};) {limitsText l})\n"
  for e in m.exports do
    let d := match e.desc with
      | .func i => s!"(func {i})"
      | .mem i => s!"(memory {i})"
    out := out ++ s!"  (export {strText e.name} {d})\n"
  return out ++ ")\n"

end WasmEmit
