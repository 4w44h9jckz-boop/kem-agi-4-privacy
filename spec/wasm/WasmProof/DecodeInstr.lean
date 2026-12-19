import WasmProof.Bytes

/-!
# Reading instructions back

- `eI`, `eL`: the bytes `encInstr` and `encInstrs` append (`lst_encInstr`, `lst_encInstrs`).
- `okI`, `okL`: the instructions the decoder reads back: every instruction but `select_t` and
  `br_table`, with indices below `2 ^ 32`, alignments below 64 and offsets below `2 ^ 64`.
- `reads_instrs`: with enough fuel, `instrs` reads the bytes of such instructions, then `end`
  or `else`, and returns them.
-/

namespace WasmProof

open Wasm Wasm.Binary WasmEmit

/-! ## The bytes of the encoder -/

/-- The bytes of a block type. -/
def btL : BlockType → List UInt8
  | .none => [0x40]
  | .val t => [WasmEmit.valType t]

/-- The bytes of a memory argument. -/
def memL (m : MemArg) : List UInt8 := ulebL m.align ++ ulebL m.offset

mutual
/-- The bytes of an instruction. -/
def eI : Instr → List UInt8
  | .unreachable => [0x00]
  | .nop => [0x01]
  | .drop => [0x1A]
  | .select => [0x1B]
  | .select_t ts => 0x1C :: ulebL ts.length ++ ts.flatMap fun t => [WasmEmit.valType t]
  | .block bt body => 0x02 :: btL bt ++ eL body ++ [0x0B]
  | .loop bt body => 0x03 :: btL bt ++ eL body ++ [0x0B]
  | .if_ bt thn els =>
    0x04 :: btL bt ++ eL thn ++
      (match els with
        | [] => [0x0B]
        | _ => 0x05 :: eL els ++ [0x0B])
  | .br l => 0x0C :: ulebL l
  | .br_if l => 0x0D :: ulebL l
  | .return_ => [0x0F]
  | .call f => 0x10 :: ulebL f
  | .br_table ls l => 0x0E :: ulebL ls.length ++ ls.flatMap ulebL ++ ulebL l
  | .local_get i => 0x20 :: ulebL i
  | .local_set i => 0x21 :: ulebL i
  | .local_tee i => 0x22 :: ulebL i
  | .i32_load m => 0x28 :: memL m
  | .i64_load m => 0x29 :: memL m
  | .i64_load8_u m => 0x31 :: memL m
  | .i64_load32_u m => 0x35 :: memL m
  | .i32_store m => 0x36 :: memL m
  | .i64_store m => 0x37 :: memL m
  | .i64_store8 m => 0x3C :: memL m
  | .i64_store32 m => 0x3E :: memL m
  | .memory_size => [0x3F, 0x00]
  | .i32_load8_s m => 0x2C :: memL m
  | .i32_load8_u m => 0x2D :: memL m
  | .i32_load16_s m => 0x2E :: memL m
  | .i32_load16_u m => 0x2F :: memL m
  | .i64_load8_s m => 0x30 :: memL m
  | .i64_load16_s m => 0x32 :: memL m
  | .i64_load16_u m => 0x33 :: memL m
  | .i64_load32_s m => 0x34 :: memL m
  | .i32_store8 m => 0x3A :: memL m
  | .i32_store16 m => 0x3B :: memL m
  | .i64_store16 m => 0x3D :: memL m
  | .memory_grow => [0x40, 0x00]
  | .i32_const v => 0x41 :: slebL 10 (signed 32 v.toNat)
  | .i64_const v => 0x42 :: slebL 10 (signed 64 v.toNat)
  | .iun t op => [arithBase t + unIndex op]
  | .ibin t op => [arithBase t + binIndex op]
  | .ieqz t => [eqzOp t]
  | .irel t op => [relBase t + relIndex op]
  | .i32_wrap_i64 => [0xA7]
  | .i64_extend_i32_s => [0xAC]
  | .i64_extend_i32_u => [0xAD]
  | .i32_extend8_s => [0xC0]
  | .i32_extend16_s => [0xC1]
  | .i64_extend8_s => [0xC2]
  | .i64_extend16_s => [0xC3]
  | .i64_extend32_s => [0xC4]

/-- The bytes of a list of instructions. -/
def eL : List Instr → List UInt8
  | [] => []
  | i :: is => eI i ++ eL is
end

theorem lst_foldl {α : Type} (g : ByteArray → α → ByteArray) (e : α → List UInt8)
    (hg : ∀ b x, Lst (g b x) = Lst b ++ e x) : ∀ (xs : List α) (b : ByteArray),
    Lst (xs.foldl g b) = Lst b ++ xs.flatMap e
  | [], b => by simp
  | x :: xs, b => by simp [List.foldl, lst_foldl g e hg xs, hg]

@[simp] theorem lst_blockType (b : ByteArray) (bt : BlockType) :
    Lst (WasmEmit.blockType b bt) = Lst b ++ btL bt := by
  cases bt <;> simp [WasmEmit.blockType, btL]

@[simp] theorem lst_memArg (b : ByteArray) (m : MemArg) :
    Lst (WasmEmit.memArg b m) = Lst b ++ memL m := by
  simp [WasmEmit.memArg, memL]

@[simp] theorem lst_sleb (b : ByteArray) (v : Int) : Lst (sleb b v) = Lst b ++ slebL 10 v := by
  simp [sleb]

mutual
theorem lst_encInstr (b : ByteArray) (i : Instr) : Lst (encInstr b i) = Lst b ++ eI i := by
  cases i with
  | block bt body =>
    have := lst_encInstrs (WasmEmit.blockType (b.push 0x02) bt) body
    simp [encInstr, eI, this]
  | loop bt body =>
    have := lst_encInstrs (WasmEmit.blockType (b.push 0x03) bt) body
    simp [encInstr, eI, this]
  | if_ bt thn els =>
    have h1 := lst_encInstrs (WasmEmit.blockType (b.push 0x04) bt) thn
    have h2 := lst_encInstrs ((encInstrs (WasmEmit.blockType (b.push 0x04) bt) thn).push 0x05) els
    cases els <;> simp [encInstr, eI, h1, h2]
  | select_t ts =>
    simp [encInstr, eI, lst_foldl (fun b t => b.push (WasmEmit.valType t)) (fun t => [WasmEmit.valType t])
      (fun b t => by simp)]
  | br_table ls l =>
    simp [encInstr, eI, lst_foldl uleb ulebL (fun b n => by simp)]
  | _ => simp [encInstr, eI]

theorem lst_encInstrs (b : ByteArray) (is : List Instr) : Lst (encInstrs b is) = Lst b ++ eL is := by
  cases is with
  | nil => simp [encInstrs, eL]
  | cons i is =>
    rw [encInstrs, lst_encInstrs _ is, lst_encInstr b i, eL, List.append_assoc]
end

/-! ## The subset the decoder reads back -/

/-- A memory argument the decoder reads back. -/
def okM (m : MemArg) : Bool := m.align < 64 && m.offset < 2 ^ 64

mutual
/-- An instruction the decoder reads back. -/
def okI : Instr → Bool
  | .select_t _ | .br_table _ _ => false
  | .block _ body | .loop _ body => okL body
  | .if_ _ thn els => okL thn && okL els
  | .br l | .br_if l | .call l | .local_get l | .local_set l | .local_tee l => l < 2 ^ 32
  | .i32_load m | .i64_load m | .i64_load8_u m | .i64_load32_u m | .i32_store m | .i64_store m
  | .i64_store8 m | .i64_store32 m | .i32_load8_s m | .i32_load8_u m | .i32_load16_s m
  | .i32_load16_u m | .i64_load8_s m | .i64_load16_s m | .i64_load16_u m | .i64_load32_s m
  | .i32_store8 m | .i32_store16 m | .i64_store16 m => okM m
  | _ => true

/-- Instructions the decoder reads back. -/
def okL : List Instr → Bool
  | [] => true
  | i :: is => okI i && okL is
end

theorem eI_length_pos (i : Instr) : 0 < (eI i).length := by
  cases i with
  | if_ bt thn els => cases els <;> simp [eI]
  | _ => simp [eI]

/-! ## Reading them back -/

theorem Reads.byte_bind {β : Type} {f : UInt8 → Dec β} {x : UInt8} {L : List UInt8} {y : β}
    (h : Reads (f x) L y) : Reads (Binary.byte >>= f) (x :: L) y :=
  Reads.bind (L₁ := [x]) (Reads.byte x) h

theorem reads_memArg {m : MemArg} (h : okM m = true) : Reads Binary.memArg (memL m) m := by
  obtain ⟨a, o⟩ := m
  simp only [okM, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Binary.memArg memL
  refine Reads.cast (L := ulebL a ++ (ulebL o ++ [])) ?_ (by simp)
  refine Reads.bind (reads_u32 (by omega)) ?_
  simp only [h.1, ite_true]
  exact Reads.bind (reads_u64 h.2) (Reads.pure _)

theorem reads_valType (t : ValType) : Reads Binary.valType [WasmEmit.valType t] (some t) := by
  cases t <;>
  · unfold Binary.valType
    refine Reads.byte_bind ?_
    exact Reads.pure _

theorem reads_blockType (bt : BlockType) : Reads Binary.blockType (btL bt) bt := by
  cases bt with
  | none =>
    unfold Binary.blockType btL
    refine Reads.peek ?_
    simp only [beq_self_eq_true, ite_true]
    exact Reads.byte_bind (Reads.pure _)
  | val t =>
    unfold Binary.blockType btL
    refine Reads.peek ?_
    cases t <;>
    · simp [WasmEmit.valType]
      exact Reads.cast (L := [_] ++ []) (Reads.bind (reads_valType _) (Reads.pure _)) rfl

/-- Reading `i` and then the bytes `rest` is reading `rest` after `i`. -/
def Step (i : Instr) : Prop :=
  ∀ (fuel : Nat) (acc : Array Instr) (rest : List UInt8) (r : List Instr × Term),
    Reads (instrs fuel (acc.push i)) rest r → Reads (instrs (fuel + 1) acc) (eI i ++ rest) r

theorem step_br {l : Nat} (h : l < 2 ^ 32) : Step (.br l) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_; simp only []
  exact Reads.bind (reads_u32 h) IHn

theorem step_br_if {l : Nat} (h : l < 2 ^ 32) : Step (.br_if l) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_; simp only []
  exact Reads.bind (reads_u32 h) IHn

theorem step_call {l : Nat} (h : l < 2 ^ 32) : Step (.call l) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_; simp only []
  exact Reads.bind (reads_u32 h) IHn

theorem step_local_get {l : Nat} (h : l < 2 ^ 32) : Step (.local_get l) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_; simp only []
  exact Reads.bind (reads_u32 h) IHn

theorem step_local_set {l : Nat} (h : l < 2 ^ 32) : Step (.local_set l) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_; simp only []
  exact Reads.bind (reads_u32 h) IHn

theorem step_local_tee {l : Nat} (h : l < 2 ^ 32) : Step (.local_tee l) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_; simp only []
  exact Reads.bind (reads_u32 h) IHn

theorem step_i32_load {m : MemArg} (h : okM m = true) : Step (.i32_load m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_load {m : MemArg} (h : okM m = true) : Step (.i64_load m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_load8_u {m : MemArg} (h : okM m = true) : Step (.i64_load8_u m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_load32_u {m : MemArg} (h : okM m = true) : Step (.i64_load32_u m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i32_store {m : MemArg} (h : okM m = true) : Step (.i32_store m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_store {m : MemArg} (h : okM m = true) : Step (.i64_store m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_store8 {m : MemArg} (h : okM m = true) : Step (.i64_store8 m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_store32 {m : MemArg} (h : okM m = true) : Step (.i64_store32 m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i32_load8_s {m : MemArg} (h : okM m = true) : Step (.i32_load8_s m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i32_load8_u {m : MemArg} (h : okM m = true) : Step (.i32_load8_u m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i32_load16_s {m : MemArg} (h : okM m = true) : Step (.i32_load16_s m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i32_load16_u {m : MemArg} (h : okM m = true) : Step (.i32_load16_u m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_load8_s {m : MemArg} (h : okM m = true) : Step (.i64_load8_s m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_load16_s {m : MemArg} (h : okM m = true) : Step (.i64_load16_s m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_load16_u {m : MemArg} (h : okM m = true) : Step (.i64_load16_u m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_load32_s {m : MemArg} (h : okM m = true) : Step (.i64_load32_s m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i32_store8 {m : MemArg} (h : okM m = true) : Step (.i32_store8 m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i32_store16 {m : MemArg} (h : okM m = true) : Step (.i32_store16 m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_i64_store16 {m : MemArg} (h : okM m = true) : Step (.i64_store16 m) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simp [memInstr]
  exact Reads.bind (reads_memArg h) IHn

theorem step_unreachable : Step .unreachable := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_nop : Step .nop := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_drop : Step .drop := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_select : Step .select := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_return_ : Step .return_ := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_i32_wrap_i64 : Step .i32_wrap_i64 := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_i64_extend_i32_s : Step .i64_extend_i32_s := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_i64_extend_i32_u : Step .i64_extend_i32_u := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_i32_extend8_s : Step .i32_extend8_s := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_i32_extend16_s : Step .i32_extend16_s := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_i64_extend8_s : Step .i64_extend8_s := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_i64_extend16_s : Step .i64_extend16_s := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_i64_extend32_s : Step .i64_extend32_s := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_
  simpa [numInstr] using IHn

theorem step_memory_size : Step .memory_size := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_; simp only []
  rw [show (0x00 : UInt8) :: rest = ulebL 0 ++ rest by rw [ulebL]; rfl]
  refine Reads.bind (reads_u32 (by decide)) ?_
  simpa using IHn

theorem step_memory_grow : Step .memory_grow := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append, List.nil_append]
  rw [instrs]; refine Reads.byte_bind ?_; simp only []
  rw [show (0x00 : UInt8) :: rest = ulebL 0 ++ rest by rw [ulebL]; rfl]
  refine Reads.bind (reads_u32 (by decide)) ?_
  simpa using IHn

theorem step_i32_const (v : UInt32) : Step (.i32_const v) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_; simp only []
  refine Reads.bind (reads_s32 v.toNat_lt) ?_
  simpa [i32_roundtrip] using IHn

theorem step_i64_const (v : UInt64) : Step (.i64_const v) := by
  intro fuel acc rest r IHn
  simp only [eI, List.cons_append]
  rw [instrs]; refine Reads.byte_bind ?_; simp only []
  refine Reads.bind (reads_s64 v.toNat_lt) ?_
  simpa [i64_roundtrip] using IHn

set_option maxHeartbeats 1000000 in
theorem step_iun (t : ValType) (op : IUnOp) : Step (.iun t op) := by
  intro fuel acc rest r IHn
  cases t <;> cases op <;>
  · simp only [eI, arithBase, unIndex, List.cons_append, List.nil_append]
    rw [instrs]; refine Reads.byte_bind ?_
    simpa [numInstr, iUnOp] using IHn

set_option maxHeartbeats 4000000 in
theorem step_ibin (t : ValType) (op : IBinOp) : Step (.ibin t op) := by
  intro fuel acc rest r IHn
  cases t <;> cases op <;>
  · simp only [eI, arithBase, binIndex, List.cons_append, List.nil_append]
    rw [instrs]; refine Reads.byte_bind ?_
    simpa [numInstr, iBinOp] using IHn

set_option maxHeartbeats 4000000 in
theorem step_irel (t : ValType) (op : IRelOp) : Step (.irel t op) := by
  intro fuel acc rest r IHn
  cases t <;> cases op <;>
  · simp only [eI, relBase, relIndex, List.cons_append, List.nil_append]
    rw [instrs]; refine Reads.byte_bind ?_
    simpa [numInstr, iRelOp] using IHn

theorem step_ieqz (t : ValType) : Step (.ieqz t) := by
  intro fuel acc rest r IHn
  cases t <;>
  · simp only [eI, eqzOp, List.cons_append, List.nil_append]
    rw [instrs]; refine Reads.byte_bind ?_
    simpa [numInstr] using IHn

theorem reads_instrs : ∀ (fuel : Nat) (is : List Instr) (acc : Array Instr) (tb : UInt8) (tm : Term),
    ((tb = 0x0B ∧ tm = .end_) ∨ (tb = 0x05 ∧ tm = .else_)) →
    okL is = true → (eL is).length + 1 ≤ fuel →
    Reads (instrs fuel acc) (eL is ++ [tb]) (acc.toList ++ is, tm) := by
  intro fuel
  induction fuel with
  | zero => intro is acc tb tm _ _ h; omega
  | succ fuel ih =>
    intro is acc tb tm ht hok hlen
    cases is with
    | nil =>
      rw [instrs]
      refine Reads.byte_bind ?_
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using Reads.pure (acc.toList, _)
    | cons i is =>
      simp only [okL, Bool.and_eq_true] at hok
      obtain ⟨hi, hok⟩ := hok
      have hl : (eL (i :: is)).length = (eI i).length + (eL is).length := by simp [eL]
      have IHn := ih is (acc.push i) tb tm ht hok (by have := eI_length_pos i; omega)
      rw [show eL (i :: is) ++ [tb] = eI i ++ (eL is ++ [tb]) by simp [eL]]
      rw [show acc.toList ++ i :: is = (acc.push i).toList ++ is by simp]
      generalize eL is ++ [tb] = rest at IHn ⊢
      generalize (acc.push i).toList ++ is = res at IHn ⊢
      cases i with
      | select_t ts => simp [okI] at hi
      | br_table ls l => simp [okI] at hi
      | block bt body =>
        simp only [okI] at hi
        simp only [eI, List.length_cons, List.length_append] at hl
        simp only [eI, List.cons_append, List.append_assoc, List.nil_append]
        rw [instrs]
        refine Reads.byte_bind ?_
        simp only []
        refine Reads.bind (reads_blockType bt) ?_
        rw [show eL body ++ 0x0B :: rest = (eL body ++ [0x0B]) ++ rest by simp]
        refine Reads.bind (ih body #[] 0x0B .end_ (Or.inl ⟨rfl, rfl⟩) hi (by omega)) ?_
        simpa using IHn
      | loop bt body =>
        simp only [okI] at hi
        simp only [eI, List.length_cons, List.length_append] at hl
        simp only [eI, List.cons_append, List.append_assoc, List.nil_append]
        rw [instrs]
        refine Reads.byte_bind ?_
        simp only []
        refine Reads.bind (reads_blockType bt) ?_
        rw [show eL body ++ 0x0B :: rest = (eL body ++ [0x0B]) ++ rest by simp]
        refine Reads.bind (ih body #[] 0x0B .end_ (Or.inl ⟨rfl, rfl⟩) hi (by omega)) ?_
        simpa using IHn
      | if_ bt thn els =>
        simp only [okI, Bool.and_eq_true] at hi
        cases els with
        | nil =>
          simp only [eI, List.length_cons, List.length_append] at hl
          simp only [eI, List.cons_append, List.append_assoc, List.nil_append]
          rw [instrs]
          refine Reads.byte_bind ?_
          simp only []
          refine Reads.bind (reads_blockType bt) ?_
          rw [show eL thn ++ 0x0B :: rest = (eL thn ++ [0x0B]) ++ rest by simp]
          refine Reads.bind (ih thn #[] 0x0B .end_ (Or.inl ⟨rfl, rfl⟩) hi.1 (by omega)) ?_
          simpa using IHn
        | cons e es =>
          simp only [eI, List.length_cons, List.length_append] at hl
          simp only [eI, List.cons_append, List.append_assoc, List.nil_append]
          rw [instrs]
          refine Reads.byte_bind ?_
          simp only []
          refine Reads.bind (reads_blockType bt) ?_
          rw [show eL thn ++ 0x05 :: (eL (e :: es) ++ 0x0B :: rest) =
            (eL thn ++ [0x05]) ++ ((eL (e :: es) ++ [0x0B]) ++ rest) by simp]
          refine Reads.bind (ih thn #[] 0x05 .else_ (Or.inr ⟨rfl, rfl⟩) hi.1 (by omega)) ?_
          simp only [List.nil_append, beq_self_eq_true, ite_true]
          refine Reads.bind (ih (e :: es) #[] 0x0B .end_ (Or.inl ⟨rfl, rfl⟩) hi.2 (by omega)) ?_
          simpa using IHn

      | br l => exact step_br (by simpa [okI] using hi) fuel acc rest _ IHn
      | br_if l => exact step_br_if (by simpa [okI] using hi) fuel acc rest _ IHn
      | call l => exact step_call (by simpa [okI] using hi) fuel acc rest _ IHn
      | local_get l => exact step_local_get (by simpa [okI] using hi) fuel acc rest _ IHn
      | local_set l => exact step_local_set (by simpa [okI] using hi) fuel acc rest _ IHn
      | local_tee l => exact step_local_tee (by simpa [okI] using hi) fuel acc rest _ IHn
      | i32_load m => exact step_i32_load (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_load m => exact step_i64_load (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_load8_u m => exact step_i64_load8_u (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_load32_u m => exact step_i64_load32_u (by simpa [okI] using hi) fuel acc rest _ IHn
      | i32_store m => exact step_i32_store (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_store m => exact step_i64_store (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_store8 m => exact step_i64_store8 (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_store32 m => exact step_i64_store32 (by simpa [okI] using hi) fuel acc rest _ IHn
      | i32_load8_s m => exact step_i32_load8_s (by simpa [okI] using hi) fuel acc rest _ IHn
      | i32_load8_u m => exact step_i32_load8_u (by simpa [okI] using hi) fuel acc rest _ IHn
      | i32_load16_s m => exact step_i32_load16_s (by simpa [okI] using hi) fuel acc rest _ IHn
      | i32_load16_u m => exact step_i32_load16_u (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_load8_s m => exact step_i64_load8_s (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_load16_s m => exact step_i64_load16_s (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_load16_u m => exact step_i64_load16_u (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_load32_s m => exact step_i64_load32_s (by simpa [okI] using hi) fuel acc rest _ IHn
      | i32_store8 m => exact step_i32_store8 (by simpa [okI] using hi) fuel acc rest _ IHn
      | i32_store16 m => exact step_i32_store16 (by simpa [okI] using hi) fuel acc rest _ IHn
      | i64_store16 m => exact step_i64_store16 (by simpa [okI] using hi) fuel acc rest _ IHn
      | unreachable => exact step_unreachable fuel acc rest _ IHn
      | nop => exact step_nop fuel acc rest _ IHn
      | drop => exact step_drop fuel acc rest _ IHn
      | select => exact step_select fuel acc rest _ IHn
      | return_ => exact step_return_ fuel acc rest _ IHn
      | i32_wrap_i64 => exact step_i32_wrap_i64 fuel acc rest _ IHn
      | i64_extend_i32_s => exact step_i64_extend_i32_s fuel acc rest _ IHn
      | i64_extend_i32_u => exact step_i64_extend_i32_u fuel acc rest _ IHn
      | i32_extend8_s => exact step_i32_extend8_s fuel acc rest _ IHn
      | i32_extend16_s => exact step_i32_extend16_s fuel acc rest _ IHn
      | i64_extend8_s => exact step_i64_extend8_s fuel acc rest _ IHn
      | i64_extend16_s => exact step_i64_extend16_s fuel acc rest _ IHn
      | i64_extend32_s => exact step_i64_extend32_s fuel acc rest _ IHn
      | memory_size => exact step_memory_size fuel acc rest _ IHn
      | memory_grow => exact step_memory_grow fuel acc rest _ IHn
      | i32_const v => exact step_i32_const v fuel acc rest _ IHn
      | i64_const v => exact step_i64_const v fuel acc rest _ IHn
      | iun t op => exact step_iun t op fuel acc rest _ IHn
      | ibin t op => exact step_ibin t op fuel acc rest _ IHn
      | irel t op => exact step_irel t op fuel acc rest _ IHn
      | ieqz t => exact step_ieqz t fuel acc rest _ IHn

end WasmProof
