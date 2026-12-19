import Wasm.Num

/-!
# Execution (Section 4.4)

A definitional interpreter for the subset: `exec` runs a sequence of instructions on a state
(operand stack, locals, memory, trace) and returns the final state and an `Outcome`. It follows
the reduction rules of Section 4.4 ("Instructions"), with the administrative instructions
(`label`, `frame`, `br` unwinding) replaced by the recursion of the interpreter:

- Structured control. A block body runs on an empty operand stack of its own (block types have
  no parameters in the subset) and ends with an outcome: `normal` (it fell off its end),
  `br l` (it branched to the `l`-th label around the point of the branch, counting from 0), or
  `ret`. A block that gets `normal` or `br 0` keeps the top `arity` values of the body's stack
  and continues after itself; `br (l + 1)` leaves the block as `br l`. A `loop`'s label is its
  start: `br 0` runs the loop again. `if` takes its condition and becomes a `block` of the arm
  it chose, as the specification's reduction rule says. The state carried with `br` is the stack
  at the branch, whose top holds the label's values.
- Calls. The callee runs on an empty stack, with its parameters taken from the caller's stack
  and its other locals zero; `ret` or `br 0` (a branch to the function's own label) or falling
  off the end returns the top values, as many as the function's results.
- Traps (`Trap`) stop the run and keep the memory and the trace as they were at the trap, as a
  trap does in the specification (the memory's earlier writes stay).
- Fuel. `exec fuel depth` is structurally recursive in `fuel`: every recursive call, for the
  next instruction, a block body or the next iteration of a loop, gets `fuel - 1`, and the run
  stops with `exhausted` when it reaches 0 on a non-empty sequence. So `fuel` bounds the depth
  of the interpreter's recursion, which is the length of the longest chain of instructions,
  iterations and calls, not the total number of steps; nested loops need the sum, not the
  product, of their trip counts. `depth` bounds the nesting of calls (also `exhausted`), as an
  engine's call stack does; it keeps the native stack of the compiled interpreter bounded.
- `stuck` is for code that validation rejects (a missing operand, a wrong type, an unknown
  index). It does not happen for a validated module; that is not proved here.

The leakage trace. `exec` takes a sink `emit : τ → Event → τ` and adds an `Event` to the trace
for each `br_if` and `if` (whether the condition was nonzero), each load and store (the
effective address and the width in bytes, recorded before the bounds check, so also when the
access traps), each `div_*` and `rem_*` (both operands, also when it traps), and, for the two
instructions outside what the emitter uses whose effect depends on an operand, each
`br_table` (its operand) and `memory.grow` (the number of pages asked for). `select` adds
nothing: it is a data instruction at the WebAssembly level, which engines compile to a
conditional move, and the leakage model treats it as one. The sink makes the same definitions serve for proofs (`τ := List Event`,
`emit := fun t e => t ++ [e]`, `Trace.snoc`) and for long runs that must not keep the trace
(`τ := Unit`) or that keep a digest of it.

Memory is a `ByteArray` (`Mem`): loads and stores are little-endian (`Mem.read`, `Mem.write`)
and the effective address is the `u32` operand plus the static offset, as a natural number, so
it never wraps. The state is taken apart before each recursive call, so that the memory and the
locals are not shared and the compiled code updates them in place.
-/

namespace Wasm

/-! ## Linear memory -/

/-- A linear memory instance (Section 4.2.8): its bytes. Its size is a multiple of the page
size. -/
structure Mem where
  bytes : ByteArray

instance : Inhabited Mem := ⟨⟨ByteArray.empty⟩⟩

namespace Mem

/-- The size in bytes. -/
def size (m : Mem) : Nat := m.bytes.size

/-- The size in pages (`memory.size`). -/
def pages (m : Mem) : Nat := m.size / pageSize

/-- The byte at address `i`; 0 past the end (a run never reads there: it checks the bounds
first). -/
def byte (m : Mem) (i : Nat) : UInt8 := if h : i < m.bytes.size then m.bytes[i] else 0

/-- Write the byte at address `i`; nothing past the end. -/
def setByte (m : Mem) (i : Nat) (b : UInt8) : Mem := ⟨m.bytes.set! i b⟩

/-- The `n` bytes from address `a`, little-endian (`bytes_iN⁻¹`, Section 4.3.1). -/
def read (m : Mem) (a : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => (m.byte a).toUInt64 + 256 * m.read (a + 1) n

/-- Write the low `n` bytes of `v` from address `a`, little-endian (`bytes_iN`). -/
def write (m : Mem) (a : Nat) : Nat → UInt64 → Mem
  | 0, _ => m
  | n + 1, v => (m.setByte a v.toUInt8).write (a + 1) n (v >>> 8)

/-- `n` zero bytes. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- A memory of `pages` pages of zeros. -/
def new (pages : Nat) : Mem := ⟨zeros (pages * pageSize)⟩

/-- `growmem`: `n` pages of zeros more. -/
def grow (m : Mem) (n : Nat) : Mem := ⟨m.bytes ++ zeros (n * pageSize)⟩

end Mem

/-! ### Lemmas on memory -/

namespace Mem

@[simp] theorem size_setByte (m : Mem) (i : Nat) (b : UInt8) : (m.setByte i b).size = m.size := by
  rcases m with ⟨⟨d⟩⟩
  simp [setByte, size, ByteArray.set!, ByteArray.size]

theorem byte_setByte (m : Mem) (i j : Nat) (b : UInt8) :
    (m.setByte i b).byte j = if i = j ∧ i < m.size then b else m.byte j := by
  rcases m with ⟨⟨d⟩⟩
  simp only [byte, setByte, size, ByteArray.set!, ByteArray.size]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < d.size
    · simp [hi, ByteArray.getElem_eq_getElem_data]
    · simp [hi]
  · simp only [hij, false_and, ite_false]
    by_cases hj : j < d.size
    · simp [hj, ByteArray.getElem_eq_getElem_data, hij]
    · simp [hj]

@[simp] theorem size_write (m : Mem) (a n : Nat) (v : UInt64) : (m.write a n v).size = m.size := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih => simp [write, ih]

theorem byte_write_of_lt (m : Mem) (a n j : Nat) (v : UInt64) (h : j < a) :
    (m.write a n v).byte j = m.byte j := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    simp only [write]
    rw [ih _ _ _ (by omega), byte_setByte]
    simp; omega

theorem byte_write_of_ge (m : Mem) (a n j : Nat) (v : UInt64) (h : a + n ≤ j) :
    (m.write a n v).byte j = m.byte j := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    simp only [write]
    rw [ih _ _ _ (by omega), byte_setByte]
    simp; omega

theorem read_congr (m m' : Mem) (a n : Nat) (h : ∀ j, a ≤ j → j < a + n → m.byte j = m'.byte j) :
    m.read a n = m'.read a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [read]
    rw [h a (Nat.le_refl _) (by omega), ih (a + 1) (fun j h1 h2 => h j (by omega) (by omega))]

/-- A write does not change what a read of a disjoint range sees. -/
theorem read_write_of_disjoint (m : Mem) (a n b k : Nat) (v : UInt64)
    (h : a + n ≤ b ∨ b + k ≤ a) : (m.write a n v).read b k = m.read b k := by
  apply read_congr
  intro j h1 h2
  rcases h with h | h
  · exact byte_write_of_ge _ _ _ _ _ (by omega)
  · exact byte_write_of_lt _ _ _ _ _ (by omega)

theorem toNat_read_lt (m : Mem) (a n : Nat) (hn : n ≤ 8) : (m.read a n).toNat < 256 ^ n := by
  induction n generalizing a with
  | zero => simp [read]
  | succ n ih =>
    simp only [read]
    have h1 := ih (a + 1) (by omega)
    have hb := (m.byte a).toNat_lt_size
    have hp : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h7 : (256 : Nat) ^ 7 = 72057594037927936 := by decide
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.toNat_ofNat,
      UInt8.size] at *
    rw [Nat.pow_succ]
    have : (256 * (m.read (a + 1) n).toNat) % 2 ^ 64 = 256 * (m.read (a + 1) n).toNat := by
      apply Nat.mod_eq_of_lt; omega
    rw [show (256 : Nat) % 2 ^ 64 = 256 from rfl, this]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Reading the bytes just written gives the value back, modulo `256 ^ n`. -/
theorem toNat_read_write (m : Mem) (a n : Nat) (v : UInt64) (hn : n ≤ 8) (ha : a + n ≤ m.size) :
    ((m.write a n v).read a n).toNat = v.toNat % 256 ^ n := by
  induction n generalizing m a v with
  | zero => simp [read, Nat.mod_one]
  | succ n ih =>
    simp only [write, read]
    rw [byte_write_of_lt _ _ _ _ _ (by omega), byte_setByte]
    simp only [true_and, show a < m.size by omega, ite_true]
    have h1 := ih (m.setByte a v.toUInt8) (a + 1) (v >>> 8) (by omega) (by simp; omega)
    have h2 := toNat_read_lt ((m.setByte a v.toUInt8).write (a + 1) n (v >>> 8)) (a + 1) n (by omega)
    have hp : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h7 : (256 : Nat) ^ 7 = 72057594037927936 := by decide
    have hs : (v >>> 8).toNat = v.toNat / 256 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [hs] at h1
    generalize ((m.setByte a v.toUInt8).write (a + 1) n (v >>> 8)).read (a + 1) n = r at h1 h2
    have hr : r.toNat = v.toNat / 256 % 256 ^ n := h1
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, hr]
    rw [show (256 : UInt64).toNat = 256 from rfl]
    have hlt : v.toNat / 256 % 256 ^ n < 256 ^ n := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [Nat.mod_eq_of_lt (a := 256 * _) (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    rw [show (2 : Nat) ^ 8 = 256 from rfl,
      show (256 : Nat) ^ (n + 1) = 256 * 256 ^ n by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul]

/-- Reading eight bytes right after writing eight bytes at the same address gives the value. -/
theorem read_write_eight (m : Mem) (a : Nat) (v : UInt64) (ha : a + 8 ≤ m.size) :
    (m.write a 8 v).read a 8 = v := by
  apply UInt64.toNat_inj.mp
  rw [toNat_read_write m a 8 v (Nat.le_refl _) ha]
  exact Nat.mod_eq_of_lt v.toNat_lt_size

@[simp] theorem size_grow (m : Mem) (n : Nat) : (m.grow n).size = m.size + n * pageSize := by
  rcases m with ⟨⟨d⟩⟩
  simp [grow, size, zeros, ByteArray.size]

end Mem

/-! ## Values, events, outcomes -/

/-- The default value of a local of type `t` (Section 4.2.1): zero. -/
def ValType.default : ValType → Val
  | .i32 => .i32 0
  | .i64 => .i64 0

def Val.type : Val → ValType
  | .i32 _ => .i32
  | .i64 _ => .i64

/-- The number of values a block leaves. -/
def BlockType.arity : BlockType → Nat
  | .none => 0
  | .val _ => 1

/-- Whether the time of an operation can depend on its operands, so that the operands are on the
trace: the divisions and remainders. -/
def IBinOp.leaks : IBinOp → Bool
  | .div_u | .div_s | .rem_u | .rem_s => true
  | _ => false

/-- An event of the leakage trace. -/
inductive Event where
  /-- `br_if` or `if`: whether the condition was nonzero. -/
  | branch (taken : Bool)
  /-- A load or a store: the effective address and the number of bytes. -/
  | mem (addr : Nat) (width : Nat)
  /-- `div_*` or `rem_*`: the operator and both operands. -/
  | divrem (op : IBinOp) (a b : Val)
  /-- `memory.grow`: the number of pages asked for. -/
  | grow (pages : Nat)
  /-- `br_table`: its operand, which chooses the label. -/
  | table (index : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The sink that keeps the trace as a list, in order: the one for proofs. -/
def Trace.snoc (t : List Event) (e : Event) : List Event := t ++ [e]

/-- A trap (Section 4.4), by its cause. -/
inductive Trap where
  | unreachable
  | divByZero
  | overflow
  | outOfBounds
  deriving DecidableEq, Repr, Inhabited

/-- The message the specification's reference interpreter gives, which the test suite's
`assert_trap` commands name. -/
def Trap.message : Trap → String
  | .unreachable => "unreachable"
  | .divByZero => "integer divide by zero"
  | .overflow => "integer overflow"
  | .outOfBounds => "out of bounds memory access"

/-- How a sequence of instructions ended. -/
inductive Outcome where
  | normal
  | br (l : Nat)
  | ret
  | trap (t : Trap)
  | exhausted
  | stuck (why : String)
  deriving DecidableEq, Repr, Inhabited

/-- A function of an instance (Section 4.2.6): its type, the types of its locals beyond the
parameters, and its body. -/
structure FuncInst where
  type : FuncType
  locals : List ValType
  body : List Instr
  deriving Repr, Inhabited

/-- What a run reads and does not change: the functions and the memory's maximum size in pages
(the declared maximum, or `2 ^ 16`). -/
structure Inst where
  funcs : Array FuncInst
  memMax : Nat
  deriving Inhabited

/-- The state of a run: the operand stack of the current block (top first), the locals of the
current function, the memory and the trace. -/
structure State (τ : Type) where
  stack : List Val
  locals : Array Val
  mem : Mem
  trace : τ

/-- The result of a data instruction: go on, or stop with an outcome. -/
inductive Step (τ : Type) where
  | cont (st : State τ)
  | stop (st : State τ) (o : Outcome)

/-! ## Data instructions -/

section
variable {τ : Type} (I : Inst) (emit : τ → Event → τ)

/-- A load of `w` bytes (Section 4.4.7): the effective address is `a + offset`. -/
@[inline] def load (ma : MemArg) (w : Nat) (mk : UInt64 → Val) (a : UInt32) (s : List Val)
    (l : Array Val) (m : Mem) (t : τ) : Step τ :=
  let ea := a.toNat + ma.offset
  let t := emit t (.mem ea w)
  if ea + w ≤ m.size then .cont ⟨mk (m.read ea w) :: s, l, m, t⟩
  else .stop ⟨s, l, m, t⟩ (.trap .outOfBounds)

/-- A store of the low `w` bytes of `v` (Section 4.4.7). -/
@[inline] def store (ma : MemArg) (w : Nat) (v : UInt64) (a : UInt32) (s : List Val)
    (l : Array Val) (m : Mem) (t : τ) : Step τ :=
  let ea := a.toNat + ma.offset
  let t := emit t (.mem ea w)
  if ea + w ≤ m.size then .cont ⟨s, l, m.write ea w v, t⟩
  else .stop ⟨s, l, m, t⟩ (.trap .outOfBounds)

/-- The instructions without control flow: parametric (except `unreachable`), variable,
memory and numeric instructions (Sections 4.4.1 to 4.4.4 and 4.4.7). -/
def stepData : Instr → State τ → Step τ
  | .nop, st => .cont st
  | .drop, ⟨_ :: s, l, m, t⟩ => .cont ⟨s, l, m, t⟩
  | .select, ⟨.i32 c :: v₂ :: v₁ :: s, l, m, t⟩ =>
    .cont ⟨(if c != 0 then v₁ else v₂) :: s, l, m, t⟩
  | .select_t _, ⟨.i32 c :: v₂ :: v₁ :: s, l, m, t⟩ =>
    .cont ⟨(if c != 0 then v₁ else v₂) :: s, l, m, t⟩
  | .local_get i, ⟨s, l, m, t⟩ =>
    match l[i]? with
    | some v => .cont ⟨v :: s, l, m, t⟩
    | none => .stop ⟨s, l, m, t⟩ (.stuck "local.get: unknown local")
  | .local_set i, ⟨v :: s, l, m, t⟩ =>
    if i < l.size then .cont ⟨s, l.set! i v, m, t⟩
    else .stop ⟨s, l, m, t⟩ (.stuck "local.set: unknown local")
  | .local_tee i, ⟨v :: s, l, m, t⟩ =>
    if i < l.size then .cont ⟨v :: s, l.set! i v, m, t⟩
    else .stop ⟨s, l, m, t⟩ (.stuck "local.tee: unknown local")
  -- loads
  | .i32_load ma, ⟨.i32 a :: s, l, m, t⟩ => load emit ma 4 (fun v => .i32 v.toUInt32) a s l m t
  | .i64_load ma, ⟨.i32 a :: s, l, m, t⟩ => load emit ma 8 .i64 a s l m t
  | .i32_load8_s ma, ⟨.i32 a :: s, l, m, t⟩ =>
    load emit ma 1 (fun v => .i32 (Num.I32.extendS 8 v.toUInt32)) a s l m t
  | .i32_load8_u ma, ⟨.i32 a :: s, l, m, t⟩ => load emit ma 1 (fun v => .i32 v.toUInt32) a s l m t
  | .i32_load16_s ma, ⟨.i32 a :: s, l, m, t⟩ =>
    load emit ma 2 (fun v => .i32 (Num.I32.extendS 16 v.toUInt32)) a s l m t
  | .i32_load16_u ma, ⟨.i32 a :: s, l, m, t⟩ => load emit ma 2 (fun v => .i32 v.toUInt32) a s l m t
  | .i64_load8_s ma, ⟨.i32 a :: s, l, m, t⟩ =>
    load emit ma 1 (fun v => .i64 (Num.I64.extendS 8 v)) a s l m t
  | .i64_load8_u ma, ⟨.i32 a :: s, l, m, t⟩ => load emit ma 1 .i64 a s l m t
  | .i64_load16_s ma, ⟨.i32 a :: s, l, m, t⟩ =>
    load emit ma 2 (fun v => .i64 (Num.I64.extendS 16 v)) a s l m t
  | .i64_load16_u ma, ⟨.i32 a :: s, l, m, t⟩ => load emit ma 2 .i64 a s l m t
  | .i64_load32_s ma, ⟨.i32 a :: s, l, m, t⟩ =>
    load emit ma 4 (fun v => .i64 (Num.I64.extendS 32 v)) a s l m t
  | .i64_load32_u ma, ⟨.i32 a :: s, l, m, t⟩ => load emit ma 4 .i64 a s l m t
  -- stores
  | .i32_store ma, ⟨.i32 v :: .i32 a :: s, l, m, t⟩ => store emit ma 4 v.toUInt64 a s l m t
  | .i64_store ma, ⟨.i64 v :: .i32 a :: s, l, m, t⟩ => store emit ma 8 v a s l m t
  | .i32_store8 ma, ⟨.i32 v :: .i32 a :: s, l, m, t⟩ => store emit ma 1 v.toUInt64 a s l m t
  | .i32_store16 ma, ⟨.i32 v :: .i32 a :: s, l, m, t⟩ => store emit ma 2 v.toUInt64 a s l m t
  | .i64_store8 ma, ⟨.i64 v :: .i32 a :: s, l, m, t⟩ => store emit ma 1 v a s l m t
  | .i64_store16 ma, ⟨.i64 v :: .i32 a :: s, l, m, t⟩ => store emit ma 2 v a s l m t
  | .i64_store32 ma, ⟨.i64 v :: .i32 a :: s, l, m, t⟩ => store emit ma 4 v a s l m t
  | .memory_size, ⟨s, l, m, t⟩ => .cont ⟨.i32 (UInt32.ofNat m.pages) :: s, l, m, t⟩
  | .memory_grow, ⟨.i32 n :: s, l, m, t⟩ =>
    let t := emit t (.grow n.toNat)
    if m.pages + n.toNat ≤ I.memMax then
      .cont ⟨.i32 (UInt32.ofNat m.pages) :: s, l, m.grow n.toNat, t⟩
    else .cont ⟨.i32 0xFFFFFFFF :: s, l, m, t⟩
  -- numeric
  | .i32_const c, ⟨s, l, m, t⟩ => .cont ⟨.i32 c :: s, l, m, t⟩
  | .i64_const c, ⟨s, l, m, t⟩ => .cont ⟨.i64 c :: s, l, m, t⟩
  | .iun .i32 op, ⟨.i32 a :: s, l, m, t⟩ => .cont ⟨.i32 (Num.I32.unop op a) :: s, l, m, t⟩
  | .iun .i64 op, ⟨.i64 a :: s, l, m, t⟩ => .cont ⟨.i64 (Num.I64.unop op a) :: s, l, m, t⟩
  | .ibin .i32 op, ⟨.i32 b :: .i32 a :: s, l, m, t⟩ =>
    let t := if op.leaks then emit t (.divrem op (.i32 a) (.i32 b)) else t
    match Num.I32.binop op a b with
    | some r => .cont ⟨.i32 r :: s, l, m, t⟩
    | none => .stop ⟨s, l, m, t⟩ (.trap (if b = 0 then .divByZero else .overflow))
  | .ibin .i64 op, ⟨.i64 b :: .i64 a :: s, l, m, t⟩ =>
    let t := if op.leaks then emit t (.divrem op (.i64 a) (.i64 b)) else t
    match Num.I64.binop op a b with
    | some r => .cont ⟨.i64 r :: s, l, m, t⟩
    | none => .stop ⟨s, l, m, t⟩ (.trap (if b = 0 then .divByZero else .overflow))
  | .ieqz .i32, ⟨.i32 a :: s, l, m, t⟩ => .cont ⟨.i32 (Num.I32.eqz a) :: s, l, m, t⟩
  | .ieqz .i64, ⟨.i64 a :: s, l, m, t⟩ => .cont ⟨.i32 (Num.I64.eqz a) :: s, l, m, t⟩
  | .irel .i32 op, ⟨.i32 b :: .i32 a :: s, l, m, t⟩ =>
    .cont ⟨.i32 (Num.I32.relop op a b) :: s, l, m, t⟩
  | .irel .i64 op, ⟨.i64 b :: .i64 a :: s, l, m, t⟩ =>
    .cont ⟨.i32 (Num.I64.relop op a b) :: s, l, m, t⟩
  | .i32_wrap_i64, ⟨.i64 a :: s, l, m, t⟩ => .cont ⟨.i32 (Num.I64.wrap a) :: s, l, m, t⟩
  | .i64_extend_i32_u, ⟨.i32 a :: s, l, m, t⟩ => .cont ⟨.i64 (Num.I32.extendU a) :: s, l, m, t⟩
  | .i64_extend_i32_s, ⟨.i32 a :: s, l, m, t⟩ =>
    .cont ⟨.i64 (Num.I32.extendS64 a) :: s, l, m, t⟩
  | .i32_extend8_s, ⟨.i32 a :: s, l, m, t⟩ => .cont ⟨.i32 (Num.I32.extendS 8 a) :: s, l, m, t⟩
  | .i32_extend16_s, ⟨.i32 a :: s, l, m, t⟩ => .cont ⟨.i32 (Num.I32.extendS 16 a) :: s, l, m, t⟩
  | .i64_extend8_s, ⟨.i64 a :: s, l, m, t⟩ => .cont ⟨.i64 (Num.I64.extendS 8 a) :: s, l, m, t⟩
  | .i64_extend16_s, ⟨.i64 a :: s, l, m, t⟩ => .cont ⟨.i64 (Num.I64.extendS 16 a) :: s, l, m, t⟩
  | .i64_extend32_s, ⟨.i64 a :: s, l, m, t⟩ => .cont ⟨.i64 (Num.I64.extendS 32 a) :: s, l, m, t⟩
  | _, st => .stop st (.stuck "operands do not match the instruction")

/-! ## Control and the run -/

/-- Run a sequence of instructions (Section 4.4.5 for control, 4.4.8 for blocks and calls).
See the module documentation for the shape of the recursion, the fuel and the depth. -/
def exec : Nat → Nat → List Instr → State τ → State τ × Outcome
  | _, _, [], st => (st, .normal)
  | 0, _, _ :: _, st => (st, .exhausted)
  | fuel + 1, d, i :: is, st =>
    match i with
    | .unreachable => (st, .trap .unreachable)
    | .block bt body =>
      match st with
      | ⟨stk, l, m, t⟩ =>
        match exec fuel d body ⟨[], l, m, t⟩ with
        | (⟨s', l', m', t'⟩, .normal) => exec fuel d is ⟨s'.take bt.arity ++ stk, l', m', t'⟩
        | (⟨s', l', m', t'⟩, .br 0) => exec fuel d is ⟨s'.take bt.arity ++ stk, l', m', t'⟩
        | (st', .br (n + 1)) => (st', .br n)
        | r => r
    | .loop bt body =>
      match st with
      | ⟨stk, l, m, t⟩ =>
        match exec fuel d body ⟨[], l, m, t⟩ with
        | (⟨s', l', m', t'⟩, .normal) => exec fuel d is ⟨s'.take bt.arity ++ stk, l', m', t'⟩
        | (⟨_, l', m', t'⟩, .br 0) => exec fuel d (.loop bt body :: is) ⟨stk, l', m', t'⟩
        | (st', .br (n + 1)) => (st', .br n)
        | r => r
    | .if_ bt thn els =>
      match st with
      | ⟨.i32 c :: s, l, m, t⟩ =>
        exec fuel d (.block bt (if c != 0 then thn else els) :: is)
          ⟨s, l, m, emit t (.branch (c != 0))⟩
      | st => (st, .stuck "if: no i32 condition")
    | .br n => (st, .br n)
    | .br_if n =>
      match st with
      | ⟨.i32 c :: s, l, m, t⟩ =>
        if c != 0 then (⟨s, l, m, emit t (.branch true)⟩, .br n)
        else exec fuel d is ⟨s, l, m, emit t (.branch false)⟩
      | st => (st, .stuck "br_if: no i32 condition")
    | .br_table ls ln =>
      match st with
      | ⟨.i32 c :: s, l, m, t⟩ => (⟨s, l, m, emit t (.table c.toNat)⟩, .br (ls.getD c.toNat ln))
      | st => (st, .stuck "br_table: no i32 operand")
    | .return_ => (st, .ret)
    | .call f =>
      match I.funcs[f]?, d with
      | none, _ => (st, .stuck "call: unknown function")
      | some _, 0 => (st, .exhausted)
      | some fi, d' + 1 =>
        match st with
        | ⟨stk, l, m, t⟩ =>
          let n := fi.type.params.length
          if n ≤ stk.length then
            let locals := ((stk.take n).reverse ++ fi.locals.map ValType.default).toArray
            match exec fuel d' fi.body ⟨[], locals, m, t⟩ with
            | (⟨s', _, m', t'⟩, .normal) =>
              exec fuel d is ⟨s'.take fi.type.results.length ++ stk.drop n, l, m', t'⟩
            | (⟨s', _, m', t'⟩, .ret) =>
              exec fuel d is ⟨s'.take fi.type.results.length ++ stk.drop n, l, m', t'⟩
            | (⟨s', _, m', t'⟩, .br 0) =>
              exec fuel d is ⟨s'.take fi.type.results.length ++ stk.drop n, l, m', t'⟩
            | (⟨_, _, m', t'⟩, .br (_ + 1)) => (⟨stk, l, m', t'⟩, .stuck "branch out of a function")
            | (⟨_, _, m', t'⟩, o) => (⟨stk, l, m', t'⟩, o)
          else (⟨stk, l, m, t⟩, .stuck "call: too few operands")
    | i =>
      match stepData I emit i st with
      | .cont st' => exec fuel d is st'
      | .stop st' o => (st', o)

/-- The result of invoking a function. -/
inductive Result where
  | values (vs : List Val)
  | trap (t : Trap)
  | exhausted
  | stuck (why : String)
  deriving DecidableEq, Repr, Inhabited

/-- Invoke function `f` with arguments `args` (Section 4.5.5, "Invocation"): run `call f` on a
stack holding the arguments. Returns the result, the memory after the run and the trace. -/
def invoke (fuel depth : Nat) (f : Nat) (args : List Val) (m : Mem) (t : τ) :
    Result × Mem × τ :=
  match I.funcs[f]? with
  | none => (.stuck "invoke: unknown function", m, t)
  | some fi =>
    if args.map Val.type ≠ fi.type.params then (.stuck "invoke: argument types", m, t)
    else
      match exec I emit (fuel + 1) depth [.call f] ⟨args.reverse, #[], m, t⟩ with
      | (⟨s, _, m', t'⟩, .normal) => (.values s.reverse, m', t')
      | (⟨_, _, m', t'⟩, .trap tr) => (.trap tr, m', t')
      | (⟨_, _, m', t'⟩, .exhausted) => (.exhausted, m', t')
      | (⟨_, _, m', t'⟩, .stuck w) => (.stuck w, m', t')
      | (⟨_, _, m', t'⟩, _) => (.stuck "branch out of the invocation", m', t')

end

/-! ## Lemmas about runs

Fuel monotonicity and sequencing, the facts a proof about compiled code composes runs with,
and that stores keep the memory's size. -/

section
variable {τ : Type} (I : Inst) (emit : τ → Event → τ)

/-- The empty sequence ends normally, with any fuel. -/
theorem exec_nil (fuel d : Nat) (st : State τ) : exec I emit fuel d [] st = (st, .normal) := by
  cases fuel <;> rfl

/-- A non-empty sequence with no fuel is `exhausted`. -/
theorem exec_zero (d : Nat) (i : Instr) (is : List Instr) (st : State τ) :
    exec I emit 0 d (i :: is) st = (st, .exhausted) := rfl

/-- More fuel does not change a run that did not run out of it (or out of call depth). -/
theorem exec_fuel_mono : ∀ (fuel fuel' d : Nat) (is : List Instr) (st : State τ),
    fuel ≤ fuel' → (exec I emit fuel d is st).2 ≠ .exhausted →
    exec I emit fuel' d is st = exec I emit fuel d is st
  | _, _, _, [], _, _, _ => by simp [exec_nil]
  | 0, _, _, _ :: _, _, _, h => by simp [exec] at h
  | fuel + 1, 0, _, _ :: _, _, hle, _ => by omega
  | fuel + 1, fuel' + 1, d, i :: is, st, hle, h => by
    have ih := exec_fuel_mono fuel fuel'
    have hle' : fuel ≤ fuel' := by omega
    cases i with
    | block bt body =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [exec] at h ⊢
      rcases hb : exec I emit fuel d body ⟨[], l, m, t⟩ with ⟨⟨s', l', m', t'⟩, o⟩
      rw [hb] at h
      have hb' := ih d body ⟨[], l, m, t⟩ hle' (by rw [hb]; intro hx; subst hx; exact h rfl)
      rw [hb', hb]
      rcases o with _ | (_ | n) | _ | _ | _ | _ <;> simp only at h ⊢
      · exact ih _ _ _ hle' h
      · exact ih _ _ _ hle' h
    | loop bt body =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [exec] at h ⊢
      rcases hb : exec I emit fuel d body ⟨[], l, m, t⟩ with ⟨⟨s', l', m', t'⟩, o⟩
      rw [hb] at h
      have hb' := ih d body ⟨[], l, m, t⟩ hle' (by rw [hb]; intro hx; subst hx; exact h rfl)
      rw [hb', hb]
      rcases o with _ | (_ | n) | _ | _ | _ | _ <;> simp only at h ⊢
      · exact ih _ _ _ hle' h
      · exact ih _ _ _ hle' h
    | if_ bt thn els =>
      obtain ⟨stk, l, m, t⟩ := st
      rcases stk with _ | ⟨_ | _, s⟩ <;> simp only [exec] at h ⊢
      exact ih _ _ _ hle' h
    | br_if n =>
      obtain ⟨stk, l, m, t⟩ := st
      rcases stk with _ | ⟨_ | _, s⟩ <;> simp only [exec] at h ⊢
      split at h
      · simp only [*, ite_true]
      · simp only [*, ite_false, Bool.false_eq_true]
        exact ih _ _ _ hle' h
    | call f =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [exec] at h ⊢
      rcases hf : I.funcs[f]? with _ | fi
      · simp
      rcases d with _ | d
      · simp
      simp only [hf] at h ⊢
      split at h
      · rename_i hn
        simp only [hn, ite_true] at h ⊢
        rcases hb : exec I emit fuel d fi.body
            ⟨[], ((stk.take fi.type.params.length).reverse ++
              fi.locals.map ValType.default).toArray, m, t⟩ with ⟨⟨s', l', m', t'⟩, o⟩
        rw [hb] at h
        have hb' := ih d fi.body _ hle' (by rw [hb]; intro hx; subst hx; exact h rfl)
        rw [hb', hb]
        rcases o with _ | (_ | n) | _ | _ | _ | _ <;> simp only at h ⊢
        · exact ih _ _ _ hle' h
        · exact ih _ _ _ hle' h
        · exact ih _ _ _ hle' h
      · rename_i hn
        simp [hn]
    | _ =>
      simp only [exec] at h ⊢
      all_goals
        rcases hs : stepData I emit _ st with st' | ⟨st', o⟩ <;> simp only [hs] at h ⊢
        exact ih _ _ _ hle' h

/-- A data instruction stops only with a trap or `stuck`, never `normal`. -/
theorem stepData_stop_ne_normal {i : Instr} {st st' : State τ} {o : Outcome}
    (h : stepData I emit i st = .stop st' o) : o ≠ .normal := by
  intro ho; subst ho
  unfold stepData at h
  split at h <;> (try simp only [load, store] at h) <;> (repeat' split at h) <;> simp_all

/-- Sequencing: if `is₁` ends normally with fuel `F` and `is₂` does not run out of fuel `G`
from there, then `is₁ ++ is₂` with fuel `F + G` is `is₂`'s run. -/
theorem exec_append_normal : ∀ (F G d : Nat) (is₁ is₂ : List Instr) (st st₁ : State τ),
    exec I emit F d is₁ st = (st₁, .normal) →
    (exec I emit G d is₂ st₁).2 ≠ .exhausted →
    exec I emit (F + G) d (is₁ ++ is₂) st = exec I emit G d is₂ st₁
  | F, G, d, [], is₂, st, st₁, h, h₂ => by
    rw [exec_nil] at h; cases h
    simp only [List.nil_append]
    exact exec_fuel_mono I emit G (F + G) d is₂ st (by omega) h₂
  | 0, _, _, _ :: _, _, _, _, h, _ => by simp [exec] at h
  | F + 1, G, d, i :: is₁, is₂, st, st₁, h, h₂ => by
    have ih := exec_append_normal F G d
    rw [show F + 1 + G = (F + G) + 1 by omega, List.cons_append]
    cases i with
    | block bt body =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [exec] at h ⊢
      rcases hb : exec I emit F d body ⟨[], l, m, t⟩ with ⟨⟨s', l', m', t'⟩, o⟩
      rw [hb] at h
      rcases o with _ | (_ | n) | _ | _ | _ | _ <;>
        simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
      all_goals
        rw [exec_fuel_mono I emit F (F + G) d body _ (by omega) (by rw [hb]; simp), hb]
        exact ih _ _ _ _ h h₂
    | loop bt body =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [exec] at h ⊢
      rcases hb : exec I emit F d body ⟨[], l, m, t⟩ with ⟨⟨s', l', m', t'⟩, o⟩
      rw [hb] at h
      rcases o with _ | (_ | n) | _ | _ | _ | _ <;>
        simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
      all_goals
        rw [exec_fuel_mono I emit F (F + G) d body _ (by omega) (by rw [hb]; simp), hb]
        exact ih _ _ _ _ h h₂
    | if_ bt thn els =>
      obtain ⟨stk, l, m, t⟩ := st
      rcases stk with _ | ⟨_ | _, s⟩ <;>
        simp only [exec, Prod.mk.injEq, reduceCtorEq, and_false] at h ⊢
      exact ih _ _ _ _ h h₂
    | br_if n =>
      obtain ⟨stk, l, m, t⟩ := st
      rcases stk with _ | ⟨_ | _, s⟩ <;>
        simp only [exec, Prod.mk.injEq, reduceCtorEq, and_false] at h ⊢
      split at h
      · simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
      · simp only [*, ite_false, Bool.false_eq_true]
        exact ih _ _ _ _ h h₂
    | call f =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [exec] at h ⊢
      rcases hf : I.funcs[f]? with _ | fi
      · simp [hf] at h
      rcases d with _ | d
      · simp [hf] at h
      simp only [hf] at h ⊢
      split at h
      · rename_i hn
        simp only [hn, ite_true] at h ⊢
        rcases hb : exec I emit F d fi.body
            ⟨[], ((stk.take fi.type.params.length).reverse ++
              fi.locals.map ValType.default).toArray, m, t⟩ with ⟨⟨s', l', m', t'⟩, o⟩
        rw [hb] at h
        rcases o with _ | (_ | n) | _ | _ | _ | _ <;>
          simp only [Prod.mk.injEq, reduceCtorEq, and_false] at h
        all_goals
          rw [exec_fuel_mono I emit F (F + G) d fi.body _ (by omega) (by rw [hb]; simp), hb]
          exact ih _ _ _ _ h h₂
      · simp at h
    | br_table ls ln =>
      obtain ⟨stk, l, m, t⟩ := st
      rcases stk with _ | ⟨_ | _, s⟩ <;> simp [exec] at h
    | _ =>
      simp only [exec, Prod.mk.injEq, reduceCtorEq, and_false] at h ⊢
      all_goals
        rcases hs : stepData I emit _ st with st' | ⟨st', o⟩ <;> simp only [hs] at h ⊢
        · exact ih _ _ _ _ h h₂
        · cases h; exact absurd rfl (stepData_stop_ne_normal I emit hs)

/-- Sequencing: if `is₁` ends with a branch, `return`, a trap or `stuck` (not `normal`, not
`exhausted`), then so does `is₁ ++ is₂`, with the same state, given any more fuel. -/
theorem exec_append_abrupt : ∀ (F G d : Nat) (is₁ is₂ : List Instr) (st st₁ : State τ)
    (o : Outcome), exec I emit F d is₁ st = (st₁, o) → o ≠ .normal → o ≠ .exhausted →
    exec I emit (F + G) d (is₁ ++ is₂) st = (st₁, o)
  | _, _, _, [], _, _, _, _, h, hn, _ => by rw [exec_nil] at h; cases h; exact absurd rfl hn
  | 0, _, _, _ :: _, _, _, _, _, h, _, hx => by
    simp only [exec_zero, Prod.mk.injEq] at h; exact absurd h.2.symm hx
  | F + 1, G, d, i :: is₁, is₂, st, st₁, o, h, hn, hx => by
    have ih := exec_append_abrupt F G d
    rw [show F + 1 + G = (F + G) + 1 by omega, List.cons_append]
    cases i with
    | block bt body =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [exec] at h ⊢
      rcases hb : exec I emit F d body ⟨[], l, m, t⟩ with ⟨⟨s', l', m', t'⟩, o'⟩
      rw [hb] at h
      have hne : o' ≠ .exhausted := by
        rintro rfl; simp only [Prod.mk.injEq] at h; exact hx h.2.symm
      rw [exec_fuel_mono I emit F (F + G) d body _ (by omega) (by rw [hb]; exact hne), hb]
      rcases o' with _ | (_ | n) | _ | _ | _ | _ <;> simp only at h ⊢
      all_goals first | exact h | exact ih _ _ _ _ _ h hn hx
    | loop bt body =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [exec] at h ⊢
      rcases hb : exec I emit F d body ⟨[], l, m, t⟩ with ⟨⟨s', l', m', t'⟩, o'⟩
      rw [hb] at h
      have hne : o' ≠ .exhausted := by
        rintro rfl; simp only [Prod.mk.injEq] at h; exact hx h.2.symm
      rw [exec_fuel_mono I emit F (F + G) d body _ (by omega) (by rw [hb]; exact hne), hb]
      rcases o' with _ | (_ | n) | _ | _ | _ | _ <;> simp only at h ⊢
      all_goals first | exact h | exact ih _ _ _ _ _ h hn hx
    | if_ bt thn els =>
      obtain ⟨stk, l, m, t⟩ := st
      rcases stk with _ | ⟨_ | _, s⟩ <;> simp only [exec] at h ⊢
      all_goals first | exact h | exact ih _ _ _ _ _ h hn hx
    | br_if n =>
      obtain ⟨stk, l, m, t⟩ := st
      rcases stk with _ | ⟨_ | _, s⟩ <;> simp only [exec] at h ⊢
      all_goals first | exact h | skip
      split at h
      · simp only [*, ite_true]
      · simp only [*, ite_false, Bool.false_eq_true]
        exact ih _ _ _ _ _ h hn hx
    | call f =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [exec] at h ⊢
      rcases hf : I.funcs[f]? with _ | fi
      · simp only [hf] at h ⊢; exact h
      rcases d with _ | d
      · simp only [hf] at h ⊢; exact h
      simp only [hf] at h ⊢
      split at h
      · rename_i hn'
        simp only [hn', ite_true] at h ⊢
        rcases hb : exec I emit F d fi.body
            ⟨[], ((stk.take fi.type.params.length).reverse ++
              fi.locals.map ValType.default).toArray, m, t⟩ with ⟨⟨s', l', m', t'⟩, o'⟩
        rw [hb] at h
        have hne : o' ≠ .exhausted := by
          rintro rfl; simp only [Prod.mk.injEq] at h; exact hx h.2.symm
        rw [exec_fuel_mono I emit F (F + G) d fi.body _ (by omega) (by rw [hb]; exact hne), hb]
        rcases o' with _ | (_ | n) | _ | _ | _ | _ <;> simp only at h ⊢
        all_goals first | exact h | exact ih _ _ _ _ _ h hn hx
      · rename_i hn'
        simp only [hn', ite_false] at h ⊢; exact h
    | br_table ls ln =>
      obtain ⟨stk, l, m, t⟩ := st
      rcases stk with _ | ⟨_ | _, s⟩ <;> simp only [exec] at h ⊢ <;> exact h
    | _ =>
      simp only [exec] at h ⊢
      all_goals first
        | exact h
        | (rcases hs : stepData I emit _ st with st' | ⟨st', o'⟩ <;> simp only [hs] at h ⊢
           · exact ih _ _ _ _ _ h hn hx
           · exact h)

/-- A store does not change the size of the memory. -/
theorem store_size {ma : MemArg} {w : Nat} {v : UInt64} {a : UInt32} {s : List Val}
    {l : Array Val} {m : Mem} {t : τ} {st' : State τ}
    (h : store emit ma w v a s l m t = .cont st') : st'.mem.size = m.size := by
  simp only [store] at h
  split at h
  · cases h; exact Mem.size_write ..
  · cases h

/-- No data instruction but `memory.grow` changes the size of the memory. -/
theorem stepData_size {i : Instr} {st st' : State τ} (hi : i ≠ .memory_grow)
    (h : stepData I emit i st = .cont st') : st'.mem.size = st.mem.size := by
  unfold stepData at h
  split at h <;> (try simp only [load, store] at h) <;> (repeat' split at h) <;>
    (try cases h) <;> simp_all

end

/-! ## Instantiation -/

/-- The instance of a module (Section 4.5.4, without imports, globals, tables or data): its
functions with their types looked up, and its memory of `min` pages. A type index out of range
(which validation rejects) gives the empty type. -/
def Module.inst (M : Module) : Inst where
  funcs := (M.funcs.map fun f =>
    { type := M.types.getD f.type ⟨[], []⟩, locals := f.locals, body := f.body : FuncInst }).toArray
  memMax := match M.mems with
    | lim :: _ => lim.max.getD 65536
    | [] => 0

/-- The memory a module starts with. -/
def Module.initMem (M : Module) : Mem :=
  match M.mems with
  | lim :: _ => Mem.new lim.min
  | [] => Mem.new 0

end Wasm
