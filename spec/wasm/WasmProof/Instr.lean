import WasmProof.Run

/-!
# One lemma per instruction form

What one instruction does to the state, as a `Runs` rule: the run of `i :: is` from a state is
the run of `is` from the state after `i`. Data instructions first (one form each, for the forms
the emitter uses), then `block`, `loop`, `if`, `br`, `br_if` and `unreachable`.
-/

namespace WasmProof

open Wasm

section
variable {I : Inst} {d : Nat}

/-! ## Data instructions -/

theorem Runs.local_get {k : Nat} {v : Val} {is : List Instr} {s : List Val} {l : Array Val}
    {m : Mem} {t : List Event} {st' : WState} {o : Outcome} (hk : l[k]? = some v)
    (h : Runs I d is ⟨v :: s, l, m, t⟩ st' o) : Runs I d (.local_get k :: is) ⟨s, l, m, t⟩ st' o :=
  Runs.step (fun _ => by simp only [exec, stepData, hk]) h

theorem Runs.local_set {k : Nat} {v : Val} {is : List Instr} {s : List Val} {l : Array Val}
    {m : Mem} {t : List Event} {st' : WState} {o : Outcome} (hk : k < l.size)
    (h : Runs I d is ⟨s, l.set! k v, m, t⟩ st' o) :
    Runs I d (.local_set k :: is) ⟨v :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => by simp only [exec, stepData, hk, ite_true]) h

theorem Runs.i64_const {c : UInt64} {is : List Instr} {s : List Val} {l : Array Val}
    {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (h : Runs I d is ⟨.i64 c :: s, l, m, t⟩ st' o) :
    Runs I d (.i64_const c :: is) ⟨s, l, m, t⟩ st' o :=
  Runs.step (fun _ => rfl) h

theorem Runs.i32_const {c : UInt32} {is : List Instr} {s : List Val} {l : Array Val}
    {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (h : Runs I d is ⟨.i32 c :: s, l, m, t⟩ st' o) :
    Runs I d (.i32_const c :: is) ⟨s, l, m, t⟩ st' o :=
  Runs.step (fun _ => rfl) h

theorem Runs.i64_load {ma : MemArg} {a : UInt32} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (hb : a.toNat + ma.offset + 8 ≤ m.size)
    (h : Runs I d is ⟨.i64 (m.read (a.toNat + ma.offset) 8) :: s, l, m,
      t ++ [.mem (a.toNat + ma.offset) 8]⟩ st' o) :
    Runs I d (.i64_load ma :: is) ⟨.i32 a :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => by simp only [exec, stepData, load, hb, ite_true, Trace.snoc]) h

theorem Runs.i64_store {ma : MemArg} {a : UInt32} {v : UInt64} {is : List Instr}
    {s : List Val} {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (hb : a.toNat + ma.offset + 8 ≤ m.size)
    (h : Runs I d is ⟨s, l, m.write (a.toNat + ma.offset) 8 v,
      t ++ [.mem (a.toNat + ma.offset) 8]⟩ st' o) :
    Runs I d (.i64_store ma :: is) ⟨.i64 v :: .i32 a :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => by simp only [exec, stepData, store, hb, ite_true, Trace.snoc]) h

theorem Runs.ibin64 {op : Wasm.IBinOp} {a b r : UInt64} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (hl : op.leaks = false) (hr : Num.I64.binop op a b = some r)
    (h : Runs I d is ⟨.i64 r :: s, l, m, t⟩ st' o) :
    Runs I d (.ibin .i64 op :: is) ⟨.i64 b :: .i64 a :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => by simp only [exec, stepData, hl, hr, Bool.false_eq_true, ite_false]) h

theorem Runs.divrem64 {op : Wasm.IBinOp} {a b r : UInt64} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (hl : op.leaks = true) (hr : Num.I64.binop op a b = some r)
    (h : Runs I d is ⟨.i64 r :: s, l, m, t ++ [.divrem op (.i64 a) (.i64 b)]⟩ st' o) :
    Runs I d (.ibin .i64 op :: is) ⟨.i64 b :: .i64 a :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => by simp only [exec, stepData, hl, hr, ite_true, Trace.snoc]) h

theorem Runs.ibin32 {op : Wasm.IBinOp} {a b r : UInt32} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (hl : op.leaks = false) (hr : Num.I32.binop op a b = some r)
    (h : Runs I d is ⟨.i32 r :: s, l, m, t⟩ st' o) :
    Runs I d (.ibin .i32 op :: is) ⟨.i32 b :: .i32 a :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => by simp only [exec, stepData, hl, hr, Bool.false_eq_true, ite_false]) h

theorem Runs.irel64 {op : Wasm.IRelOp} {a b : UInt64} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (h : Runs I d is ⟨.i32 (Num.I64.relop op a b) :: s, l, m, t⟩ st' o) :
    Runs I d (.irel .i64 op :: is) ⟨.i64 b :: .i64 a :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => rfl) h

theorem Runs.ieqz64 {a : UInt64} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (h : Runs I d is ⟨.i32 (Num.I64.eqz a) :: s, l, m, t⟩ st' o) :
    Runs I d (.ieqz .i64 :: is) ⟨.i64 a :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => rfl) h

theorem Runs.wrap {a : UInt64} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (h : Runs I d is ⟨.i32 (Num.I64.wrap a) :: s, l, m, t⟩ st' o) :
    Runs I d (.i32_wrap_i64 :: is) ⟨.i64 a :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => rfl) h

theorem Runs.select {c : UInt32} {v₁ v₂ : Val} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (h : Runs I d is ⟨(if c != 0 then v₁ else v₂) :: s, l, m, t⟩ st' o) :
    Runs I d (.select :: is) ⟨.i32 c :: v₂ :: v₁ :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => rfl) h

/-- `select`, with its result named. -/
theorem Runs.select' {c : UInt32} {v₁ v₂ v : Val} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (hv : (if c != 0 then v₁ else v₂) = v) (h : Runs I d is ⟨v :: s, l, m, t⟩ st' o) :
    Runs I d (.select :: is) ⟨.i32 c :: v₂ :: v₁ :: s, l, m, t⟩ st' o :=
  Runs.select (hv ▸ h)

/-! ## Control -/

theorem Runs.unreachable {is : List Instr} {st : WState} :
    Runs I d (.unreachable :: is) st st (.trap .unreachable) :=
  ⟨nofun, 1, rfl⟩

theorem Runs.br {n : Nat} {is : List Instr} {st : WState} :
    Runs I d (.br n :: is) st st (.br n) :=
  ⟨nofun, 1, rfl⟩

theorem Runs.br_if_taken {n : Nat} {c : UInt32} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} (hc : c ≠ 0) :
    Runs I d (.br_if n :: is) ⟨.i32 c :: s, l, m, t⟩ ⟨s, l, m, t ++ [.branch true]⟩ (.br n) :=
  ⟨nofun, 1, by simp [exec, hc, Trace.snoc]⟩

theorem Runs.br_if_not {n : Nat} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (h : Runs I d is ⟨s, l, m, t ++ [.branch false]⟩ st' o) :
    Runs I d (.br_if n :: is) ⟨.i32 0 :: s, l, m, t⟩ st' o :=
  Runs.step (fun _ => by simp [exec, Trace.snoc]) h

theorem Runs.br_if_not' {n : Nat} {c : UInt32} {is : List Instr} {s : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome} (hc : c = 0)
    (h : Runs I d is ⟨s, l, m, t ++ [.branch false]⟩ st' o) :
    Runs I d (.br_if n :: is) ⟨.i32 c :: s, l, m, t⟩ st' o :=
  hc ▸ Runs.br_if_not h

theorem Runs.if_ {bt : BlockType} {thn els : List Instr} {c : UInt32} {is : List Instr}
    {s : List Val} {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (h : Runs I d (.block bt (if c != 0 then thn else els) :: is)
      ⟨s, l, m, t ++ [.branch (c != 0)]⟩ st' o) :
    Runs I d (.if_ bt thn els :: is) ⟨.i32 c :: s, l, m, t⟩ st' o := by
  obtain ⟨ho, F, hF⟩ := h
  exact ⟨ho, F + 1, hF⟩

theorem Runs.if_true {bt : BlockType} {thn els : List Instr} {c : UInt32} {is : List Instr}
    {s : List Val} {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (hc : c ≠ 0) (h : Runs I d (.block bt thn :: is) ⟨s, l, m, t ++ [.branch true]⟩ st' o) :
    Runs I d (.if_ bt thn els :: is) ⟨.i32 c :: s, l, m, t⟩ st' o := by
  have e : (c != 0) = true := by simp [bne, hc]
  exact Runs.if_ (by rw [e]; exact h)

theorem Runs.if_false {bt : BlockType} {thn els : List Instr} {c : UInt32} {is : List Instr}
    {s : List Val} {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {o : Outcome}
    (hc : c = 0) (h : Runs I d (.block bt els :: is) ⟨s, l, m, t ++ [.branch false]⟩ st' o) :
    Runs I d (.if_ bt thn els :: is) ⟨.i32 c :: s, l, m, t⟩ st' o := by
  subst hc
  exact Runs.if_ h

/-- A block whose body ends normally, or branches to the block's own label. -/
theorem Runs.block {bt : BlockType} {body is : List Instr} {stk s' : List Val}
    {l l' : Array Val} {m m' : Mem} {t t' : List Event} {st'' : WState} {o o' : Outcome}
    (ho : o = .normal ∨ o = .br 0)
    (hb : Runs I d body ⟨[], l, m, t⟩ ⟨s', l', m', t'⟩ o)
    (h : Runs I d is ⟨s'.take bt.arity ++ stk, l', m', t'⟩ st'' o') :
    Runs I d (.block bt body :: is) ⟨stk, l, m, t⟩ st'' o' := by
  obtain ⟨F₁, h₁⟩ := hb.fuel
  obtain ⟨F₂, h₂⟩ := h.fuel
  refine ⟨h.1, max F₁ F₂ + 1, ?_⟩
  simp only [exec]
  rw [h₁ _ (Nat.le_max_left _ _)]
  rcases ho with rfl | rfl
  · exact h₂ _ (Nat.le_max_right _ _)
  · exact h₂ _ (Nat.le_max_right _ _)

/-- A block whose body traps. -/
theorem Runs.block_trap {bt : BlockType} {body is : List Instr} {stk : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {tr : Trap}
    (hb : Runs I d body ⟨[], l, m, t⟩ st' (.trap tr)) :
    Runs I d (.block bt body :: is) ⟨stk, l, m, t⟩ st' (.trap tr) := by
  obtain ⟨F₁, h₁⟩ := hb.fuel
  refine ⟨nofun, F₁ + 1, ?_⟩
  simp only [exec]
  rw [h₁ _ (Nat.le_refl _)]

/-- A block whose body branches to a label outside it. -/
theorem Runs.block_br {bt : BlockType} {body is : List Instr} {stk : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {n : Nat}
    (hb : Runs I d body ⟨[], l, m, t⟩ st' (.br (n + 1))) :
    Runs I d (.block bt body :: is) ⟨stk, l, m, t⟩ st' (.br n) := by
  obtain ⟨F₁, h₁⟩ := hb.fuel
  refine ⟨nofun, F₁ + 1, ?_⟩
  simp only [exec]
  rw [h₁ _ (Nat.le_refl _)]

/-- A loop whose body branches back to its start: the loop runs again. -/
theorem Runs.loop_again {bt : BlockType} {body is : List Instr} {stk s' : List Val}
    {l l' : Array Val} {m m' : Mem} {t t' : List Event} {st'' : WState} {o : Outcome}
    (hb : Runs I d body ⟨[], l, m, t⟩ ⟨s', l', m', t'⟩ (.br 0))
    (h : Runs I d (.loop bt body :: is) ⟨stk, l', m', t'⟩ st'' o) :
    Runs I d (.loop bt body :: is) ⟨stk, l, m, t⟩ st'' o := by
  obtain ⟨F₁, h₁⟩ := hb.fuel
  obtain ⟨F₂, h₂⟩ := h.fuel
  refine ⟨h.1, max F₁ F₂ + 1, ?_⟩
  simp only [exec]
  rw [h₁ _ (Nat.le_max_left _ _)]
  exact h₂ _ (Nat.le_max_right _ _)

/-- A loop whose body branches out of it. -/
theorem Runs.loop_br {bt : BlockType} {body is : List Instr} {stk : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {n : Nat}
    (hb : Runs I d body ⟨[], l, m, t⟩ st' (.br (n + 1))) :
    Runs I d (.loop bt body :: is) ⟨stk, l, m, t⟩ st' (.br n) := by
  obtain ⟨F₁, h₁⟩ := hb.fuel
  refine ⟨nofun, F₁ + 1, ?_⟩
  simp only [exec]
  rw [h₁ _ (Nat.le_refl _)]

/-- A loop whose body traps. -/
theorem Runs.loop_trap {bt : BlockType} {body is : List Instr} {stk : List Val}
    {l : Array Val} {m : Mem} {t : List Event} {st' : WState} {tr : Trap}
    (hb : Runs I d body ⟨[], l, m, t⟩ st' (.trap tr)) :
    Runs I d (.loop bt body :: is) ⟨stk, l, m, t⟩ st' (.trap tr) := by
  obtain ⟨F₁, h₁⟩ := hb.fuel
  refine ⟨nofun, F₁ + 1, ?_⟩
  simp only [exec]
  rw [h₁ _ (Nat.le_refl _)]

end

end WasmProof
