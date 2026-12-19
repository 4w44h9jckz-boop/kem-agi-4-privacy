/-!
# The abstract syntax of the WebAssembly subset (PLAN 14)

The subset of WebAssembly 2.0 (W3C Recommendation, and the living standard at
https://webassembly.github.io/spec/core/) that `WasmEmit` emits for `spec/kem`'s programs:
integer instructions on `i32` and `i64`, locals, one linear memory, structured control flow and
direct calls. No floats, globals, tables, vectors, references, multiple memories or imports.

Names and grouping follow the specification's abstract syntax (Section 2, "Structure"), so that
each constructor can be read against it. Indices are `Nat`; the binary format bounds them by
`u32`, which the decoder and validator check. `Wasm/Exec.lean` gives the semantics,
`Wasm/Binary.lean` the binary format.
-/

namespace Wasm

/-- Value types (Section 2.3.1), integers only. -/
inductive ValType where
  | i32 | i64
  deriving DecidableEq, Repr, Inhabited

/-- Integer values. -/
inductive Val where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Integer unary operators (Section 2.4.1). -/
inductive IUnOp where
  | clz | ctz | popcnt
  deriving DecidableEq, Repr, Inhabited

/-- Integer binary operators (Section 2.4.1). `div` and `rem` trap on a zero divisor, and the
signed `div` on overflow. -/
inductive IBinOp where
  | add | sub | mul | div_u | div_s | rem_u | rem_s
  | and | or | xor | shl | shr_u | shr_s | rotl | rotr
  deriving DecidableEq, Repr, Inhabited

/-- Integer comparisons (Section 2.4.1); `eqz` is the one test operator. -/
inductive IRelOp where
  | eq | ne | lt_u | lt_s | gt_u | gt_s | le_u | le_s | ge_u | ge_s
  deriving DecidableEq, Repr, Inhabited

/-- The static offset and the alignment hint of a load or store (Section 2.4.7). The alignment
is the exponent, as in the binary format; it does not change the semantics. -/
structure MemArg where
  align : Nat
  offset : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Block types (Section 2.4.8), without type indices: no result, or one value. -/
inductive BlockType where
  | none
  | val (t : ValType)
  deriving DecidableEq, Repr, Inhabited

/-- Instructions (Section 2.4). Numeric instructions carry their type: `ibin .i64 .add` is
`i64.add`. Loads and stores of `i64` with a width below 64 bits are the `load8_u`,
`load32_u`, `store8` and `store32` forms. The constructors after `memory_size` and after
`i64_extend_i32_s`, and `select_t` and `br_table`, are not emitted by `WasmEmit`; they are
here so that more of the specification's test suite runs against the semantics. -/
inductive Instr where
  -- parametric
  | unreachable
  | nop
  | drop
  | select
  /-- `select t*`, the typed form (Section 2.4.4); valid only with one value type. -/
  | select_t (ts : List ValType)
  -- control
  | block (bt : BlockType) (body : List Instr)
  | loop (bt : BlockType) (body : List Instr)
  | if_ (bt : BlockType) (thn els : List Instr)
  | br (l : Nat)
  | br_if (l : Nat)
  | return_
  | call (f : Nat)
  /-- `br_table l* l_N`: branch to `l*[i]`, or to `l_N` if `i` is past the end. -/
  | br_table (ls : List Nat) (l : Nat)
  -- variables
  | local_get (i : Nat)
  | local_set (i : Nat)
  | local_tee (i : Nat)
  -- memory
  | i32_load (m : MemArg)
  | i64_load (m : MemArg)
  | i64_load8_u (m : MemArg)
  | i64_load32_u (m : MemArg)
  | i32_store (m : MemArg)
  | i64_store (m : MemArg)
  | i64_store8 (m : MemArg)
  | i64_store32 (m : MemArg)
  | memory_size
  -- memory, beyond what the emitter uses (for the specification's tests)
  | i32_load8_s (m : MemArg)
  | i32_load8_u (m : MemArg)
  | i32_load16_s (m : MemArg)
  | i32_load16_u (m : MemArg)
  | i64_load8_s (m : MemArg)
  | i64_load16_s (m : MemArg)
  | i64_load16_u (m : MemArg)
  | i64_load32_s (m : MemArg)
  | i32_store8 (m : MemArg)
  | i32_store16 (m : MemArg)
  | i64_store16 (m : MemArg)
  | memory_grow
  -- numeric
  | i32_const (v : UInt32)
  | i64_const (v : UInt64)
  | iun (t : ValType) (op : IUnOp)
  | ibin (t : ValType) (op : IBinOp)
  | ieqz (t : ValType)
  | irel (t : ValType) (op : IRelOp)
  | i32_wrap_i64
  | i64_extend_i32_u
  | i64_extend_i32_s
  -- sign extension (Section 2.4.1), for the specification's tests
  | i32_extend8_s
  | i32_extend16_s
  | i64_extend8_s
  | i64_extend16_s
  | i64_extend32_s
  deriving Repr, Inhabited

/-- Function types (Section 2.3.5). -/
structure FuncType where
  params : List ValType
  results : List ValType
  deriving DecidableEq, Repr, Inhabited

/-- A function (Section 2.5.3): its type index, the types of its locals beyond the parameters,
and its body. -/
structure Func where
  type : Nat
  locals : List ValType
  body : List Instr
  deriving Repr, Inhabited

/-- What an export names (Section 2.5.10). -/
inductive ExportDesc where
  | func (i : Nat)
  | mem (i : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Export where
  name : String
  desc : ExportDesc
  deriving DecidableEq, Repr, Inhabited

/-- A memory type in pages of 64 KiB (Section 2.3.8). -/
structure Limits where
  min : Nat
  max : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- A module (Section 2.5): types, functions, at most one memory, and exports. -/
structure Module where
  types : List FuncType
  funcs : List Func
  mems : List Limits
  exports : List Export
  deriving Repr, Inhabited

/-- The size of a page of linear memory, in bytes. -/
def pageSize : Nat := 65536

end Wasm
