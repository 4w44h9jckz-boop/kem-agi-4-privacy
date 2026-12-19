import Wasm.Syntax

/-!
# The binary format (Section 5)

A decoder for the binary format of WebAssembly modules that tells apart three answers:

- `malformed`: the bytes are not a module in the binary format of the specification (the
  living standard, 3.0, whose test suite is run against this decoder); the specification
  rejects them;
- `unsupported`: the bytes are a well-formed module, or might be, but use something outside the
  subset of `Wasm/Syntax.lean` (imports, tables, globals, floats, references, vectors,
  multi-value blocks, more than one memory, 64-bit memories, data segments, ...);
- a `Module` of the subset.

`decodeModule` reads the whole binary format, also outside the subset, as far as it needs to
know where each section, function and instruction ends: it reads every section in the order
of Section 5.5.16, the type, import, table, memory, global, export, element, data count, tag
and data sections entry by entry, and every instruction of the core instruction set with its
immediates (Section 5.4), so that the specification's malformed cases are found there too. What
is outside the subset is recorded in a `Decoded` (as `none` types, functions with a reason,
`blockers` and `extras`); `Decoded.toModule` accepts only a module wholly inside the subset.
A test harness can use a `Decoded` to run the functions that are in the subset in a module that
is not (`WasmSpectest.lean` does). Where this decoder cannot tell the immediates of an
instruction (an unknown sub-opcode after the prefix bytes `0xFB`, `0xFC`, `0xFD` or `0xFE`) it
stops with `unsupported`, never `malformed`.

LEB128 integers follow Section 5.2.2: at most `⌈N / 7⌉` bytes for `uN` and `sN`, and the unused
bits of the last byte must be 0 (or, for a negative `sN`, 1). Names must be UTF-8
(Section 5.2.4).
-/

namespace Wasm.Binary

inductive Error where
  | malformed (msg : String)
  | unsupported (msg : String)
  deriving Repr, Inhabited

/-- The decoder's state: the position, the end of the current section or function, the first
reason (if any) why the function being decoded is outside the subset, whether the module
has a data count section, and the module's types (for block types given by a type index). -/
structure DState where
  pos : Nat
  lim : Nat
  outside : Option String
  dataCount : Bool
  types : Array (Option FuncType)

abbrev Dec := ReaderT ByteArray (EStateM Error DState)

def malformed {α : Type} (msg : String) : Dec α := throw (.malformed msg)

/-- Note that the current function or expression is outside the subset (keeping the first
reason). -/
def out (why : String) : Dec Unit :=
  modify fun s => if s.outside.isNone then { s with outside := some why } else s

def byte : Dec UInt8 := do
  let s ← get
  if s.pos < s.lim then
    let b := (← read).get! s.pos
    set { s with pos := s.pos + 1 }
    return b
  else malformed "unexpected end"

def peek : Dec UInt8 := do
  let s ← get
  if s.pos < s.lim then return (← read).get! s.pos else malformed "unexpected end"

def bytes (n : Nat) : Dec ByteArray := do
  let s ← get
  if s.pos + n ≤ s.lim then
    set { s with pos := s.pos + n }
    return (← read).extract s.pos (s.pos + n)
  else malformed "unexpected end"

/-- Unsigned LEB128 with `bits` bits left (Section 5.2.2). -/
def lebU : Nat → Nat → Nat → Nat → Dec Nat
  | 0, _, _, _ => malformed "integer representation too long"
  | fuel + 1, bits, acc, mult => do
    let n := (← byte).toNat
    if n < 128 then
      if n < 2 ^ bits then return acc + n * mult else malformed "integer too large"
    else if bits > 7 then lebU fuel (bits - 7) (acc + (n - 128) * mult) (mult * 128)
    else malformed "integer representation too long"

/-- Signed LEB128 with `bits` bits left (Section 5.2.2). -/
def lebS : Nat → Nat → Int → Nat → Dec Int
  | 0, _, _, _ => malformed "integer representation too long"
  | fuel + 1, bits, acc, mult => do
    let n := (← byte).toNat
    if n < 64 then
      if n < 2 ^ (bits - 1) then return acc + n * mult else malformed "integer too large"
    else if n < 128 then
      if 128 ≤ n + 2 ^ (bits - 1) then return acc + ((n : Int) - 128) * mult
      else malformed "integer too large"
    else if bits > 7 then lebS fuel (bits - 7) (acc + (n - 128 : Nat) * mult) (mult * 128)
    else malformed "integer representation too long"

def u32 : Dec Nat := lebU 32 32 0 1
def u64 : Dec Nat := lebU 64 64 0 1
def s32 : Dec Int := lebS 32 32 0 1
def s33 : Dec Int := lebS 33 33 0 1
def s64 : Dec Int := lebS 64 64 0 1

/-- Whether a byte sequence is the UTF-8 encoding of a sequence of Unicode scalar values
(Section 5.2.4): no overlong forms, no surrogates, nothing above `U+10FFFF`. -/
def utf8Valid : List UInt8 → Bool
  | [] => true
  | b :: bs =>
    let cont (c : UInt8) : Bool := 0x80 ≤ c && c < 0xC0
    if b < 0x80 then utf8Valid bs
    else if 0xC2 ≤ b && b < 0xE0 then
      match bs with
      | c :: rest => cont c && utf8Valid rest
      | [] => false
    else if 0xE0 ≤ b && b < 0xF0 then
      match bs with
      | c₁ :: c₂ :: rest =>
        let cp := (b.toNat - 0xE0) * 4096 + (c₁.toNat - 0x80) * 64 + (c₂.toNat - 0x80)
        cont c₁ && cont c₂ && 0x800 ≤ cp && !(0xD800 ≤ cp && cp < 0xE000) && utf8Valid rest
      | _ => false
    else if 0xF0 ≤ b && b < 0xF5 then
      match bs with
      | c₁ :: c₂ :: c₃ :: rest =>
        let cp := (b.toNat - 0xF0) * 262144 + (c₁.toNat - 0x80) * 4096 + (c₂.toNat - 0x80) * 64
          + (c₃.toNat - 0x80)
        cont c₁ && cont c₂ && cont c₃ && 0x10000 ≤ cp && cp < 0x110000 && utf8Valid rest
      | _ => false
    else false

def name : Dec String := do
  let n ← u32
  let b ← bytes n
  unless utf8Valid b.toList do malformed "malformed UTF-8 encoding"
  return (String.fromUTF8? b).getD ""

/-- A vector: its length, then its elements (Section 5.1.3). -/
def vec {α : Type} (p : Dec α) : Dec (Array α) := do
  let n ← u32
  let mut acc := #[]
  for _ in [0:n] do acc := acc.push (← p)
  return acc

/-! ## Types (Section 5.3) -/

def isAbsHeapType (b : UInt8) : Bool := 0x69 ≤ b && b ≤ 0x74

def heapType : Dec Unit := do
  if isAbsHeapType (← peek) then let _ ← byte
  else
    let x ← s33
    unless 0 ≤ x do malformed "malformed heap type"

/-- A value type: `some` for `i32` and `i64`, `none` for the others (floats, `v128`,
references). -/
def valType : Dec (Option ValType) := do
  let b ← byte
  match b with
  | 0x7F => return some .i32
  | 0x7E => return some .i64
  | 0x7D | 0x7C | 0x7B => return none
  | 0x63 | 0x64 => do heapType; return none
  | b => if isAbsHeapType b then return none else malformed "malformed value type"

def refType : Dec Unit := do
  let b ← byte
  match b with
  | 0x63 | 0x64 => heapType
  | b => unless isAbsHeapType b do malformed "malformed reference type"

def mutability : Dec Unit := do
  let b ← byte
  unless b == 0 || b == 1 do malformed "malformed mutability"

def storageType : Dec Unit := do
  let b ← peek
  if b == 0x77 || b == 0x78 then let _ ← byte else let _ ← valType

def fieldType : Dec Unit := do storageType; mutability

/-- A function type of the subset, or `none`. -/
def funcType : Dec (Option FuncType) := do
  let ps ← vec valType
  let rs ← vec valType
  if ps.all Option.isSome && rs.all Option.isSome then
    return some ⟨ps.toList.filterMap id, rs.toList.filterMap id⟩
  else return none

/-- A composite type (after its first byte `b`). -/
def compType (b : UInt8) : Dec (Option FuncType) := do
  match b with
  | 0x60 => funcType
  | 0x5F => do let _ ← vec fieldType; return none
  | 0x5E => do fieldType; return none
  | _ => malformed "malformed type"

def subType (b : UInt8) : Dec Unit := do
  match b with
  | 0x50 | 0x4F => do let _ ← vec u32; let _ ← compType (← byte)
  | b => do let _ ← compType b

/-- A recursive type (Section 5.3.8): the function types of the subset it defines, `none` for
the others. A type of the subset is a single function type outside a `rec` group and without
`sub`. -/
def recType : Dec (Array (Option FuncType)) := do
  let b ← byte
  match b with
  | 0x4E => do
    let n ← u32
    for _ in [0:n] do subType (← byte)
    return Array.replicate n none
  | 0x50 | 0x4F => do subType b; return #[none]
  | 0x60 => return #[← funcType]
  | b => do let _ ← compType b; return #[none]

/-- Limits (Section 5.3.7): the address type is 64-bit for flags 4 and 5. -/
def limits : Dec (Bool × Limits) := do
  let b ← byte
  match b with
  | 0x00 => return (false, ⟨← u64, none⟩)
  | 0x01 => do let n ← u64; let m ← u64; return (false, ⟨n, some m⟩)
  | 0x04 => return (true, ⟨← u64, none⟩)
  | 0x05 => do let n ← u64; let m ← u64; return (true, ⟨n, some m⟩)
  | _ => malformed "malformed limits flags"

def tableType : Dec Unit := do refType; let _ ← limits

def globalType : Dec Unit := do let _ ← valType; mutability

/-! ## Instructions (Section 5.4) -/

/-- A memory argument: alignment exponent, memory index (`out` unless 0) and offset. Flags of
`2 ^ 7` or more are malformed. -/
def memArg : Dec MemArg := do
  let n ← u32
  if n < 64 then return ⟨n, ← u64⟩
  else if n < 128 then
    let x ← u32
    if x != 0 then out "multiple memories"
    return ⟨n - 64, ← u64⟩
  else malformed "malformed memop flags"

def blockType : Dec BlockType := do
  let b ← peek
  if b == 0x40 then let _ ← byte; return .none
  else if b == 0x7F || b == 0x7E || b == 0x7D || b == 0x7C || b == 0x7B || b == 0x63
      || b == 0x64 || isAbsHeapType b then
    match ← valType with
    | some t => return .val t
    | none => do out "block type outside the subset"; return .none
  else
    let x ← s33
    unless 0 ≤ x do malformed "malformed block type"
    -- A type index for `[] → []` or `[] → [t]` is the same block type as `none` or `t`.
    match (← get).types[x.toNat]? with
    | some (some ⟨[], []⟩) => return .none
    | some (some ⟨[], [t]⟩) => return .val t
    | some (some _) => do out "block type with parameters or several results"; return .none
    | _ => do out "block type with a type index outside the subset"; return .none

def iRelOp : Nat → IRelOp
  | 0 => .eq | 1 => .ne | 2 => .lt_s | 3 => .lt_u | 4 => .gt_s | 5 => .gt_u
  | 6 => .le_s | 7 => .le_u | 8 => .ge_s | _ => .ge_u

def iUnOp : Nat → IUnOp
  | 0 => .clz | 1 => .ctz | _ => .popcnt

def iBinOp : Nat → IBinOp
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .div_s | 4 => .div_u | 5 => .rem_s
  | 6 => .rem_u | 7 => .and | 8 => .or | 9 => .xor | 10 => .shl | 11 => .shr_s
  | 12 => .shr_u | 13 => .rotl | _ => .rotr

/-- The loads and stores, opcodes `0x28` to `0x3E`; `none` for the floating-point ones. -/
def memInstr (op : UInt8) (m : MemArg) : Option Instr :=
  match op with
  | 0x28 => some (.i32_load m) | 0x29 => some (.i64_load m)
  | 0x2C => some (.i32_load8_s m) | 0x2D => some (.i32_load8_u m)
  | 0x2E => some (.i32_load16_s m) | 0x2F => some (.i32_load16_u m)
  | 0x30 => some (.i64_load8_s m) | 0x31 => some (.i64_load8_u m)
  | 0x32 => some (.i64_load16_s m) | 0x33 => some (.i64_load16_u m)
  | 0x34 => some (.i64_load32_s m) | 0x35 => some (.i64_load32_u m)
  | 0x36 => some (.i32_store m) | 0x37 => some (.i64_store m)
  | 0x3A => some (.i32_store8 m) | 0x3B => some (.i32_store16 m)
  | 0x3C => some (.i64_store8 m) | 0x3D => some (.i64_store16 m)
  | 0x3E => some (.i64_store32 m)
  | _ => none

/-- The numeric instructions without immediates, opcodes `0x45` to `0xC4`: `some` for the
integer ones of the subset, `none` for the floating-point ones and the conversions to or from
floats. -/
def numInstr (op : UInt8) : Option Instr :=
  let n := op.toNat
  if n == 0x45 then some (.ieqz .i32)
  else if 0x46 ≤ n && n ≤ 0x4F then some (.irel .i32 (iRelOp (n - 0x46)))
  else if n == 0x50 then some (.ieqz .i64)
  else if 0x51 ≤ n && n ≤ 0x5A then some (.irel .i64 (iRelOp (n - 0x51)))
  else if 0x67 ≤ n && n ≤ 0x69 then some (.iun .i32 (iUnOp (n - 0x67)))
  else if 0x6A ≤ n && n ≤ 0x78 then some (.ibin .i32 (iBinOp (n - 0x6A)))
  else if 0x79 ≤ n && n ≤ 0x7B then some (.iun .i64 (iUnOp (n - 0x79)))
  else if 0x7C ≤ n && n ≤ 0x8A then some (.ibin .i64 (iBinOp (n - 0x7C)))
  else if n == 0xA7 then some .i32_wrap_i64
  else if n == 0xAC then some .i64_extend_i32_s
  else if n == 0xAD then some .i64_extend_i32_u
  else if n == 0xC0 then some .i32_extend8_s
  else if n == 0xC1 then some .i32_extend16_s
  else if n == 0xC2 then some .i64_extend8_s
  else if n == 0xC3 then some .i64_extend16_s
  else if n == 0xC4 then some .i64_extend32_s
  else none

/-- How a sequence of instructions ended. -/
inductive Term where
  | end_
  | else_
  deriving DecidableEq

/-- The instructions with the prefix `0xFB` (garbage collection, Section 5.4.6): their
immediates are read and the instruction is outside the subset. -/
def gcInstr (sub : Nat) : Dec Unit := do
  out "garbage collection instruction"
  match sub with
  | 0 | 1 | 6 | 7 | 11 | 12 | 13 | 14 | 16 => let _ ← u32
  | 2 | 3 | 4 | 5 | 8 | 9 | 10 | 17 | 18 | 19 => do let _ ← u32; let _ ← u32
  | 15 | 26 | 27 | 28 | 29 | 30 => pure ()
  | 20 | 21 | 22 | 23 => heapType
  | 24 | 25 => do
    let c ← byte
    unless c.toNat < 4 do malformed "malformed cast flags"
    let _ ← u32; heapType; heapType
  | _ => throw (.unsupported s!"unknown instruction 0xFB {sub}")

/-- The instructions with the prefix `0xFC` (Section 5.4): saturating truncations, bulk memory
and table instructions; all outside the subset. -/
def miscInstr (sub : Nat) : Dec Unit := do
  match sub with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => out "floating-point instruction"
  | 8 => do
    out "bulk memory instruction"
    unless (← get).dataCount do malformed "data count section required"
    let _ ← u32; let _ ← u32
  | 9 => do
    out "bulk memory instruction"
    unless (← get).dataCount do malformed "data count section required"
    let _ ← u32
  | 10 | 12 | 14 => do out "bulk memory or table instruction"; let _ ← u32; let _ ← u32
  | 11 | 13 | 15 | 16 | 17 => do out "bulk memory or table instruction"; let _ ← u32
  | _ => throw (.unsupported s!"unknown instruction 0xFC {sub}")

/-- The vector instructions, prefix `0xFD` (Section 5.4.8). -/
def vecInstr (sub : Nat) : Dec Unit := do
  out "vector instruction"
  if sub ≤ 11 || sub == 92 || sub == 93 then let _ ← memArg
  else if 84 ≤ sub && sub ≤ 91 then do let _ ← memArg; let _ ← byte
  else if sub == 12 || sub == 13 then let _ ← bytes 16
  else if 21 ≤ sub && sub ≤ 34 then let _ ← byte
  else if sub ≤ 275 then pure ()
  else throw (.unsupported s!"unknown instruction 0xFD {sub}")

def catchClause : Dec Unit := do
  let b ← byte
  match b with
  | 0 | 1 => do let _ ← u32; let _ ← u32
  | 2 | 3 => do let _ ← u32
  | _ => malformed "malformed catch clause"

/-- Instructions up to an `end` or an `else` (Section 5.4), appended to `acc`. `fuel` bounds
the recursion; every instruction takes at least one byte. An instruction outside the subset
is recorded with `out` and stands as `nop` in the result. -/
def instrs : Nat → Array Instr → Dec (List Instr × Term)
  | 0, _ => throw (.unsupported "decoder fuel")
  | fuel + 1, acc => do
    let op ← byte
    let next (i : Instr) := instrs fuel (acc.push i)
    let skip := instrs fuel acc
    match op with
    | 0x0B => return (acc.toList, .end_)
    | 0x05 => return (acc.toList, .else_)
    | 0x00 => next .unreachable
    | 0x01 => next .nop
    | 0x02 | 0x03 => do
      let bt ← blockType
      let (body, t) ← instrs fuel #[]
      unless t == .end_ do malformed "else without if"
      next (if op == 0x02 then .block bt body else .loop bt body)
    | 0x04 => do
      let bt ← blockType
      let (thn, t) ← instrs fuel #[]
      if t == .else_ then
        let (els, t') ← instrs fuel #[]
        unless t' == .end_ do malformed "else without if"
        next (.if_ bt thn els)
      else next (.if_ bt thn [])
    | 0x08 => do out "exception handling"; let _ ← u32; skip
    | 0x0A => do out "exception handling"; skip
    | 0x0C => next (.br (← u32))
    | 0x0D => next (.br_if (← u32))
    | 0x0E => do let ls ← vec u32; let ln ← u32; next (.br_table ls.toList ln)
    | 0x0F => next .return_
    | 0x10 => next (.call (← u32))
    | 0x11 | 0x13 => do out "indirect call"; let _ ← u32; let _ ← u32; skip
    | 0x12 | 0x14 | 0x15 => do out "tail or reference call"; let _ ← u32; skip
    | 0x1A => next .drop
    | 0x1B => next .select
    | 0x1C => do
      let ts ← vec valType
      if ts.all Option.isSome then next (.select_t (ts.toList.filterMap id))
      else do out "select with a type outside the subset"; skip
    | 0x1F => do
      out "exception handling"
      let _ ← blockType
      let _ ← vec catchClause
      let (_, t) ← instrs fuel #[]
      unless t == .end_ do malformed "else without if"
      skip
    | 0x20 => next (.local_get (← u32))
    | 0x21 => next (.local_set (← u32))
    | 0x22 => next (.local_tee (← u32))
    | 0x23 | 0x24 => do out "global variable"; let _ ← u32; skip
    | 0x25 | 0x26 => do out "table instruction"; let _ ← u32; skip
    | 0x3F | 0x40 => do
      let x ← u32
      if x != 0 then do out "multiple memories"; skip
      else next (if op == 0x3F then .memory_size else .memory_grow)
    | 0x41 => next (.i32_const (UInt32.ofBitVec (BitVec.ofInt 32 (← s32))))
    | 0x42 => next (.i64_const (UInt64.ofBitVec (BitVec.ofInt 64 (← s64))))
    | 0x43 => do out "floating-point instruction"; let _ ← bytes 4; skip
    | 0x44 => do out "floating-point instruction"; let _ ← bytes 8; skip
    | 0xD0 => do out "reference instruction"; heapType; skip
    | 0xD1 | 0xD3 | 0xD4 => do out "reference instruction"; skip
    | 0xD2 | 0xD5 | 0xD6 => do out "reference instruction"; let _ ← u32; skip
    | 0xFB => do gcInstr (← u32); skip
    | 0xFC => do miscInstr (← u32); skip
    | 0xFD => do vecInstr (← u32); skip
    | 0xFE => throw (.unsupported "atomic instruction")
    | op =>
      if 0x28 ≤ op && op ≤ 0x3E then do
        let m ← memArg
        match memInstr op m with
        | some i => next i
        | none => do out "floating-point instruction"; skip
      else if 0x45 ≤ op && op ≤ 0xC4 then
        match numInstr op with
        | some i => next i
        | none => do out "floating-point instruction"; skip
      else malformed s!"illegal opcode {op}"

/-- An expression: instructions up to `end` (Section 5.4.9). -/
def expr : Dec (List Instr) := do
  let s ← get
  let (is, t) ← instrs (s.lim - s.pos + 1) #[]
  unless t == .end_ do malformed "else without if"
  return is

/-! ## Modules (Section 5.5) -/

/-- A data segment: its bytes, and for an active segment of memory 0 its offset if it is a
constant (`i32.const`); `active = false` for a passive segment. -/
structure Data where
  active : Bool
  offset : Option Nat
  init : ByteArray

/-- A decoded module, with what lies outside the subset marked:
`types[i] = none` for a type outside the subset; `codes[i]` is the function's locals and body,
or why it is outside the subset; `exports` with `none` for exports of tables, globals and tags;
`blockers`: what makes the module impossible to run here (imports, a start function, more than
one memory, a 64-bit memory, data segments whose offset is not a constant); `extras`: what is
outside the subset but does not change what the functions of the subset do (tables, element
segments, globals, tags, the data count section, data segments with constant offsets). -/
structure Decoded where
  types : Array (Option FuncType) := #[]
  funcs : Array Nat := #[]
  codes : Array (Except String (List ValType × List Instr)) := #[]
  mems : Array Limits := #[]
  exports : Array (String × Option ExportDesc) := #[]
  datas : Array Data := #[]
  dataCount : Option Nat := none
  blockers : Array String := #[]
  extras : Array String := #[]

/-- Decode a section's contents up to its end `lim`, then check it was all read. -/
def section_ {α : Type} (size : Nat) (p : Dec α) : Dec α := do
  let s ← get
  let total := s.lim
  set { s with lim := s.pos + size }
  let a ← p
  let s ← get
  unless s.pos == s.lim do malformed "section size mismatch"
  set { s with lim := total }
  return a

/-- Read an expression with the `outside` marks of its own; return it and whether it is in the
subset. -/
def exprOutside : Dec (List Instr × Option String) := do
  let saved := (← get).outside
  modify fun s => { s with outside := none }
  let e ← expr
  let o := (← get).outside
  modify fun s => { s with outside := saved }
  return (e, o)

/-- A function's code (Section 5.5.13): size, locals and body. -/
def code : Dec (Except String (List ValType × List Instr)) := do
  let size ← u32
  let s ← get
  unless s.pos + size ≤ s.lim do malformed "unexpected end of section or function"
  let outer := s.lim
  set { s with lim := s.pos + size, outside := none }
  let r ← tryCatch (do
      let decls ← vec (do let n ← u32; let t ← valType; return (n, t))
      let total := decls.foldl (fun a (n, _) => a + n) 0
      unless total < 2 ^ 32 do malformed "too many locals"
      unless decls.all (·.2.isSome) do out "local of a type outside the subset"
      if total > 100000 then out "more than 100000 locals (implementation limit)"
      let locals : List ValType :=
        if total ≤ 100000 then
          decls.toList.flatMap fun (n, t) => List.replicate n (t.getD .i32)
        else []
      let s ← get
      let (body, t) ← instrs (s.lim - s.pos + 1) #[]
      unless t == .end_ do malformed "else without if"
      let s ← get
      unless s.pos == s.lim do malformed "section size mismatch"
      match s.outside with
      | some why => return Except.error why
      | none => return Except.ok (locals, body))
    (fun e => match e with
      | .unsupported why => do
        modify fun s => { s with pos := s.lim }
        return Except.error why
      | e => throw e)
  modify fun s => { s with lim := outer, outside := none }
  return r

def import_ : Dec Unit := do
  let _ ← name
  let _ ← name
  let b ← byte
  match b with
  | 0x00 => let _ ← u32
  | 0x01 => tableType
  | 0x02 => let _ ← limits
  | 0x03 => globalType
  | 0x04 => do
    unless (← byte) == 0 do malformed "malformed tag attribute"
    let _ ← u32
  | _ => malformed "malformed import kind"

def table : Dec Unit := do
  if (← peek) == 0x40 then
    let _ ← byte
    unless (← byte) == 0 do malformed "malformed table"
    tableType
    let _ ← expr
  else tableType

def elemKind : Dec Unit := do
  unless (← byte) == 0 do malformed "malformed element kind"

def elem : Dec Unit := do
  let k ← u32
  match k with
  | 0 => do let _ ← expr; let _ ← vec u32
  | 1 | 3 => do elemKind; let _ ← vec u32
  | 2 => do let _ ← u32; let _ ← expr; elemKind; let _ ← vec u32
  | 4 => do let _ ← expr; let _ ← vec expr
  | 5 | 7 => do refType; let _ ← vec expr
  | 6 => do let _ ← u32; let _ ← expr; refType; let _ ← vec expr
  | _ => malformed "malformed elements segment kind"

def constOffset : List Instr × Option String → Option Nat
  | ([.i32_const c], none) => some c.toNat
  | _ => none

def data : Dec Data := do
  let k ← u32
  match k with
  | 0 => do
    let e ← exprOutside
    let n ← u32
    return ⟨true, constOffset e, ← bytes n⟩
  | 1 => do let n ← u32; return ⟨false, none, ← bytes n⟩
  | 2 => do
    let x ← u32
    let e ← exprOutside
    let n ← u32
    let b ← bytes n
    return ⟨true, if x == 0 then constOffset e else none, b⟩
  | _ => malformed "malformed data segment kind"

/-- The order of the sections (Section 5.5.16): the rank of each id. -/
def rank : Nat → Nat
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 13 => 6 | 6 => 7 | 7 => 8 | 8 => 9 | 9 => 10
  | 12 => 11 | 10 => 12 | 11 => 13 | _ => 0

/-- One section's contents. -/
def sectionBody (id : Nat) (d : Decoded) : Dec Decoded := do
  match id with
  | 0 => do
    let _ ← name
    modify fun s => { s with pos := s.lim }
    return d
  | 1 => do
    let ts ← vec recType
    let types := ts.foldl (· ++ ·) #[]
    modify fun s => { s with types }
    return { d with types }
  | 2 => do
    let is ← vec import_
    return if is.isEmpty then d else { d with blockers := d.blockers.push "imports" }
  | 3 => return { d with funcs := ← vec u32 }
  | 4 => do
    let ts ← vec table
    return if ts.isEmpty then d else { d with extras := d.extras.push "tables" }
  | 5 => do
    let ms ← vec limits
    let d := if ms.size > 1 then { d with blockers := d.blockers.push "multiple memories" } else d
    let d := if ms.any (·.1) then { d with blockers := d.blockers.push "64-bit memory" } else d
    return { d with mems := ms.map (·.2) }
  | 13 => do
    let ts ← vec (do unless (← byte) == 0 do malformed "malformed tag attribute"; let _ ← u32)
    return if ts.isEmpty then d else { d with extras := d.extras.push "tags" }
  | 6 => do
    let gs ← vec (do globalType; let _ ← expr)
    return if gs.isEmpty then d else { d with extras := d.extras.push "globals" }
  | 7 => do
    let es ← vec (do
      let n ← name
      let k ← byte
      let x ← u32
      match k with
      | 0 => return (n, some (ExportDesc.func x))
      | 2 => return (n, some (ExportDesc.mem x))
      | 1 | 3 | 4 => return (n, none)
      | _ => malformed "malformed export kind")
    return { d with exports := es }
  | 8 => do
    let _ ← u32
    return { d with blockers := d.blockers.push "start function" }
  | 9 => do
    let es ← vec elem
    return if es.isEmpty then d else { d with extras := d.extras.push "element segments" }
  | 12 => do
    let n ← u32
    modify fun s => { s with dataCount := true }
    return { d with dataCount := some n, extras := d.extras.push "data count section" }
  | 10 => return { d with codes := ← vec code }
  | 11 => do
    let ds ← vec data
    let d := if ds.isEmpty then d else { d with extras := d.extras.push "data segments" }
    let d := if ds.any (fun x => x.active && x.offset.isNone) then
      { d with blockers := d.blockers.push "data segment without a constant offset" } else d
    return { d with datas := ds }
  | _ => malformed "malformed section id"

/-- The sections, in order, each at most once (custom sections anywhere). -/
def sections : Nat → Nat → Decoded → Dec Decoded
  | 0, _, _ => throw (.unsupported "decoder fuel")
  | fuel + 1, last, d => do
    let s ← get
    if s.pos ≥ s.lim then return d
    let id := (← byte).toNat
    let size ← u32
    let s ← get
    unless s.pos + size ≤ s.lim do malformed "length out of bounds"
    if id > 13 then malformed "malformed section id"
    if id != 0 && rank id ≤ last then malformed "unexpected content after last section"
    let d ← section_ size (sectionBody id d)
    sections fuel (if id == 0 then last else rank id) d

/-- Decode a module (Section 5.5.16). -/
def decodeModule (b : ByteArray) : Except Error Decoded :=
  let p : Dec Decoded := do
    let magic ← bytes 4
    unless magic.toList == [0x00, 0x61, 0x73, 0x6D] do malformed "magic header not detected"
    let version ← bytes 4
    unless version.toList == [0x01, 0x00, 0x00, 0x00] do malformed "unknown binary version"
    let d ← sections (b.size + 1) 0 {}
    unless d.funcs.size == d.codes.size do
      malformed "function and code section have inconsistent lengths"
    if let some n := d.dataCount then
      unless n == d.datas.size do
        malformed "data count and data section have inconsistent lengths"
    return d
  match (p.run b).run ⟨0, b.size, none, false, #[]⟩ with
  | .ok d _ => .ok d
  | .error e _ => .error e

/-- The module of the subset, or why the decoded module is outside it. -/
def Decoded.toModule (d : Decoded) : Except String Module := do
  if let some w := d.blockers[0]? then throw w
  if let some w := d.extras[0]? then throw w
  let types ← d.types.toList.mapM fun t => match t with
    | some ft => pure ft
    | none => throw "type outside the subset"
  let funcs ← (d.funcs.toList.zip d.codes.toList).mapM fun (ty, c) => match c with
    | .ok (locals, body) => pure { type := ty, locals, body : Func }
    | .error w => throw w
  let exports ← d.exports.toList.mapM fun (n, e) => match e with
    | some desc => pure { name := n, desc : Export }
    | none => throw "export of a table, global or tag"
  return { types, funcs, mems := d.mems.toList, exports }

/-- Decode a module of the subset: `malformed` if the specification rejects the bytes,
`unsupported` if they are a module outside the subset. -/
def decode (b : ByteArray) : Except Error Module :=
  match decodeModule b with
  | .error e => .error e
  | .ok d => match d.toModule with
    | .ok m => .ok m
    | .error w => .error (.unsupported w)

end Wasm.Binary
