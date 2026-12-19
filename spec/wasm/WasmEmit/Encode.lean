import Wasm.Syntax

/-!
# The binary format of a module (Section 5 of the WebAssembly specification)

`encode : Wasm.Module → ByteArray` writes the magic number and version, then the type,
function, memory, export and code sections, in that order, leaving out a section with no
entries (as `wasm-tools parse` does). Indices, sizes, counts, alignments and offsets are
unsigned LEB128 (Section 5.2.2); the immediates of `i32.const` and `i64.const` are signed
LEB128 of the two's-complement value, in the fewest bytes (`sleb`). A function body is its
locals, with each run of locals of one type as one entry (as `wasm-tools parse` groups them),
then its instructions and `end` (0x0B). An `if` whose `else` branch is empty is written without
`else` (0x05).

The encoder does not check that an index fits `u32`: `compile` keeps every offset below `2^32`,
and `check.py` validates every module with `wasm-tools validate`.
-/

namespace WasmEmit

open Wasm

/-- Unsigned LEB128 of `n`, appended to `b`. -/
def uleb (b : ByteArray) (n : Nat) : ByteArray :=
  if h : n < 128 then b.push n.toUInt8
  else uleb (b.push (n % 128 + 128).toUInt8) (n / 128)
termination_by n
decreasing_by omega

/-- Signed LEB128 of `v`, appended to `b`, for `-2^63 ≤ v < 2^63` (at most 10 bytes; `fuel`
bounds the bytes). Each byte holds the low 7 bits; the last is the first after which the rest
is the sign extension of bit 6. -/
def slebAux : Nat → ByteArray → Int → ByteArray
  | 0, b, _ => b
  | fuel + 1, b, v =>
    let low := (v % 128).toNat
    let rest := v / 128
    if (rest = 0 ∧ low < 64) ∨ (rest = -1 ∧ 64 ≤ low) then b.push low.toUInt8
    else slebAux fuel (b.push (low + 128).toUInt8) rest

def sleb (b : ByteArray) (v : Int) : ByteArray := slebAux 10 b v

/-- A word read as a signed integer of `bits` bits. -/
def signed (bits n : Nat) : Int := if n < 2 ^ (bits - 1) then n else (n : Int) - 2 ^ bits

def valType : ValType → UInt8
  | .i32 => 0x7F
  | .i64 => 0x7E

def blockType (b : ByteArray) : BlockType → ByteArray
  | .none => b.push 0x40
  | .val t => b.push (valType t)

def memArg (b : ByteArray) (m : MemArg) : ByteArray := uleb (uleb b m.align) m.offset

/-- Opcodes of the comparisons, from `eq`; `i32.eq` is 0x46 and `i64.eq` 0x51. -/
def relIndex : IRelOp → UInt8
  | .eq => 0 | .ne => 1 | .lt_s => 2 | .lt_u => 3 | .gt_s => 4 | .gt_u => 5
  | .le_s => 6 | .le_u => 7 | .ge_s => 8 | .ge_u => 9

/-- Opcodes of the unary and binary operators, from `clz`; `i32.clz` is 0x67 and `i64.clz`
0x79. -/
def unIndex : IUnOp → UInt8
  | .clz => 0 | .ctz => 1 | .popcnt => 2

def binIndex : IBinOp → UInt8
  | .add => 3 | .sub => 4 | .mul => 5 | .div_s => 6 | .div_u => 7 | .rem_s => 8 | .rem_u => 9
  | .and => 10 | .or => 11 | .xor => 12 | .shl => 13 | .shr_s => 14 | .shr_u => 15
  | .rotl => 16 | .rotr => 17

def eqzOp : ValType → UInt8
  | .i32 => 0x45
  | .i64 => 0x50

def relBase : ValType → UInt8
  | .i32 => 0x46
  | .i64 => 0x51

def arithBase : ValType → UInt8
  | .i32 => 0x67
  | .i64 => 0x79

mutual
/-- An instruction's bytes, appended to `b` (Section 5.4). -/
def encInstr (b : ByteArray) : Instr → ByteArray
  | .unreachable => b.push 0x00
  | .nop => b.push 0x01
  | .drop => b.push 0x1A
  | .select => b.push 0x1B
  | .select_t ts => ts.foldl (fun b t => b.push (valType t)) (uleb (b.push 0x1C) ts.length)
  | .block bt body => (encInstrs (blockType (b.push 0x02) bt) body).push 0x0B
  | .loop bt body => (encInstrs (blockType (b.push 0x03) bt) body).push 0x0B
  | .if_ bt thn els =>
    let b := encInstrs (blockType (b.push 0x04) bt) thn
    match els with
    | [] => b.push 0x0B
    | _ => (encInstrs (b.push 0x05) els).push 0x0B
  | .br l => uleb (b.push 0x0C) l
  | .br_if l => uleb (b.push 0x0D) l
  | .return_ => b.push 0x0F
  | .call f => uleb (b.push 0x10) f
  | .br_table ls l => uleb (ls.foldl uleb (uleb (b.push 0x0E) ls.length)) l
  | .local_get i => uleb (b.push 0x20) i
  | .local_set i => uleb (b.push 0x21) i
  | .local_tee i => uleb (b.push 0x22) i
  | .i32_load m => memArg (b.push 0x28) m
  | .i64_load m => memArg (b.push 0x29) m
  | .i64_load8_u m => memArg (b.push 0x31) m
  | .i64_load32_u m => memArg (b.push 0x35) m
  | .i32_store m => memArg (b.push 0x36) m
  | .i64_store m => memArg (b.push 0x37) m
  | .i64_store8 m => memArg (b.push 0x3C) m
  | .i64_store32 m => memArg (b.push 0x3E) m
  | .memory_size => (b.push 0x3F).push 0x00
  | .i32_load8_s m => memArg (b.push 0x2C) m
  | .i32_load8_u m => memArg (b.push 0x2D) m
  | .i32_load16_s m => memArg (b.push 0x2E) m
  | .i32_load16_u m => memArg (b.push 0x2F) m
  | .i64_load8_s m => memArg (b.push 0x30) m
  | .i64_load16_s m => memArg (b.push 0x32) m
  | .i64_load16_u m => memArg (b.push 0x33) m
  | .i64_load32_s m => memArg (b.push 0x34) m
  | .i32_store8 m => memArg (b.push 0x3A) m
  | .i32_store16 m => memArg (b.push 0x3B) m
  | .i64_store16 m => memArg (b.push 0x3D) m
  | .memory_grow => (b.push 0x40).push 0x00
  | .i32_const v => sleb (b.push 0x41) (signed 32 v.toNat)
  | .i64_const v => sleb (b.push 0x42) (signed 64 v.toNat)
  | .iun t op => b.push (arithBase t + unIndex op)
  | .ibin t op => b.push (arithBase t + binIndex op)
  | .ieqz t => b.push (eqzOp t)
  | .irel t op => b.push (relBase t + relIndex op)
  | .i32_wrap_i64 => b.push 0xA7
  | .i64_extend_i32_s => b.push 0xAC
  | .i64_extend_i32_u => b.push 0xAD
  | .i32_extend8_s => b.push 0xC0
  | .i32_extend16_s => b.push 0xC1
  | .i64_extend8_s => b.push 0xC2
  | .i64_extend16_s => b.push 0xC3
  | .i64_extend32_s => b.push 0xC4

def encInstrs (b : ByteArray) : List Instr → ByteArray
  | [] => b
  | i :: is => encInstrs (encInstr b i) is
end

/-- Runs of equal types, as (count, type). -/
def groupLocals : List ValType → List (Nat × ValType)
  | [] => []
  | t :: ts =>
    match groupLocals ts with
    | (n, t') :: rest => if t = t' then (n + 1, t) :: rest else (1, t) :: (n, t') :: rest
    | [] => [(1, t)]

/-- A vector: its length, then its entries. -/
def vec {α : Type} (f : ByteArray → α → ByteArray) (b : ByteArray) (xs : List α) : ByteArray :=
  xs.foldl f (uleb b xs.length)

def encName (b : ByteArray) (s : String) : ByteArray :=
  let u := s.toUTF8
  uleb b u.size ++ u

def funcType (b : ByteArray) (ft : FuncType) : ByteArray :=
  vec (fun b t => b.push (valType t)) (vec (fun b t => b.push (valType t)) (b.push 0x60) ft.params)
    ft.results

def limits (b : ByteArray) (l : Limits) : ByteArray :=
  match l.max with
  | none => uleb (b.push 0x00) l.min
  | some m => uleb (uleb (b.push 0x01) l.min) m

def export_ (b : ByteArray) (e : Export) : ByteArray :=
  match e.desc with
  | .func i => uleb ((encName b e.name).push 0x00) i
  | .mem i => uleb ((encName b e.name).push 0x02) i

/-- A function's code entry: its size, then its locals and its body with `end`. -/
def code (b : ByteArray) (f : Func) : ByteArray :=
  let body := (encInstrs (vec (fun b (n, t) => (uleb b n).push (valType t)) .empty
    (groupLocals f.locals)) f.body).push 0x0B
  uleb b body.size ++ body

/-- A section with id `id` and contents `c`, or nothing if it has no entries. -/
def sect (b : ByteArray) (id : UInt8) (entries : Nat) (c : ByteArray) : ByteArray :=
  if entries = 0 then b else uleb (b.push id) c.size ++ c

def magicVersion : ByteArray := ⟨#[0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]⟩

/-- The module's bytes. -/
def encode (m : Module) : ByteArray :=
  let b := sect magicVersion 1 m.types.length (vec funcType .empty m.types)
  let b := sect b 3 m.funcs.length (vec (fun b f => uleb b f.type) .empty m.funcs)
  let b := sect b 5 m.mems.length (vec limits .empty m.mems)
  let b := sect b 7 m.exports.length (vec export_ .empty m.exports)
  sect b 10 m.funcs.length (vec code .empty m.funcs)

end WasmEmit
