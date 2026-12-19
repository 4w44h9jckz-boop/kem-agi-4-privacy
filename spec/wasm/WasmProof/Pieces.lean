import WasmProof.Instr
import WasmProof.Block
import WasmProof.Compile

/-!
# The pieces of straight-line code the emitter uses

Reading and writing a slot (`getSlot`, `setSlot`), the `/` and `%` guard (`divGuard`), the
other binary operators, an array word's address (`elemAddr`) and a load that gives 0 past the
capacity (`loadAt`): what each computes and what it adds to the trace.
-/

namespace WasmProof

open Wasm WasmEmit CT

/-! ## Locals -/

theorem LocOK.get0 {base : UInt32} {l : Array Val} (h : LocOK base l) :
    l[0]? = some (.i32 base) := h.2.1

theorem LocOK.lt {base : UInt32} {l : Array Val} (h : LocOK base l) {k : Nat} (hk : k < 5) :
    k < l.size := by rw [h.1]; exact hk

theorem LocOK.set {base : UInt32} {l : Array Val} (h : LocOK base l) {k : Nat} (h1 : 1 ≤ k)
    (h2 : k < 5) (w : UInt64) : LocOK base (l.set! k (.i64 w)) := by
  obtain ⟨hs, h0, hk⟩ := h
  refine ⟨by simp [hs], ?_, fun j hj1 hj2 => ?_⟩
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_eq_right (by omega)]
    exact h0
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hjk : k = j
    · subst hjk; simp [hs, h2]
    · rw [ite_eq_right hjk]; exact hk j hj1 hj2

theorem getElem?_set!_ne {l : Array Val} {k j : Nat} (v : Val) (h : k ≠ j) :
    (l.set! k v)[j]? = l[j]? := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_eq_right h]

theorem getElem?_set!_self {l : Array Val} {k : Nat} (v : Val) (h : k < l.size) :
    (l.set! k v)[k]? = some v := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [h]

section
variable {I : Inst} {d : Nat}

theorem Runs.trace_eq {code : List Instr} {st : WState} {s : List Val} {l : Array Val}
    {m : Mem} {t t' : List Event} {o : Outcome} (h : Runs I d code st ⟨s, l, m, t⟩ o)
    (he : t = t') : Runs I d code st ⟨s, l, m, t'⟩ o := he ▸ h

/-! ## Slots -/

variable {L : Layout} {base : UInt32}

theorem run_getSlot {off : Nat} {stk : List Val} {l : Array Val} {m : Mem} {t : List Event}
    (hl : LocOK base l) (hb : base.toNat + off + 8 ≤ m.size) :
    Runs I d (getSlot off) ⟨stk, l, m, t⟩
      ⟨.i64 (m.read (base.toNat + off) 8) :: stk, l, m, t ++ [slotE base off]⟩ .normal :=
  Runs.local_get hl.get0 (Runs.i64_load hb (Runs.nil _))

theorem run_setSlot {off : Nat} {v : List Instr} {stk : List Val} {l l' : Array Val}
    {m m' : Mem} {t t' : List Event} {w : UInt64} (hl : LocOK base l)
    (hv : Runs I d v ⟨.i32 base :: stk, l, m, t⟩ ⟨.i64 w :: .i32 base :: stk, l', m', t'⟩ .normal)
    (hb : base.toNat + off + 8 ≤ m'.size) :
    Runs I d (setSlot off v) ⟨stk, l, m, t⟩
      ⟨stk, l', m'.write (base.toNat + off) 8 w, t' ++ [slotE base off]⟩ .normal :=
  Runs.local_get hl.get0 (Runs.append hv (Runs.i64_store hb (Runs.nil _)))

/-! ## Binary operators -/

theorem bne_eqz (a : UInt64) : (Num.I64.eqz a != 0) = decide (a = 0) := by
  rw [Num.I64.eqz_eq]
  by_cases h : a = 0 <;> simp [h]

/-- `divGuard`: the branch on the divisor, then the division when it is not 0. -/
theorem run_divGuard {zero : List Instr} {op : Wasm.IBinOp} {a b r : UInt64}
    {stk : List Val} {l : Array Val} {m : Mem} {t : List Event} (hl : LocOK base l)
    (hop : op.leaks = true) (hr : b ≠ 0 → Num.I64.binop op a b = some r)
    (hz : b = 0 → ∀ (l' : Array Val), l'[2]? = some (.i64 a) → ∀ t',
      Runs I d zero ⟨[], l', m, t'⟩ ⟨[.i64 r], l', m, t'⟩ .normal) :
    ∃ l', LocOK base l' ∧ l'[1]? = l[1]? ∧
      Runs I d (divGuard zero op) ⟨.i64 b :: .i64 a :: stk, l, m, t⟩
        ⟨.i64 r :: stk, l', m, t ++ divE op a b⟩ .normal := by
  have hl3 := hl.set (k := 3) (by omega) (by omega) b
  have hl2 := hl3.set (k := 2) (by omega) (by omega) a
  refine ⟨_, hl2, by rw [getElem?_set!_ne _ (by omega), getElem?_set!_ne _ (by omega)], ?_⟩
  have g3 : ((l.set! 3 (.i64 b)).set! 2 (.i64 a))[3]? = some (.i64 b) := by
    rw [getElem?_set!_ne _ (by omega), getElem?_set!_self _ (hl.lt (by omega))]
  have g2 : ((l.set! 3 (.i64 b)).set! 2 (.i64 a))[2]? = some (.i64 a) :=
    getElem?_set!_self _ (hl3.lt (by omega))
  show Runs I d [.local_set 3, .local_set 2, .local_get 3, .ieqz .i64,
    .if_ (.val .i64) zero [.local_get 2, .local_get 3, i64op op]] _ _ _
  refine Runs.local_set (hl.lt (by omega)) (Runs.local_set (hl3.lt (by omega))
    (Runs.local_get g3 (Runs.ieqz64 (Runs.if_ ?_))))
  rw [bne_eqz]
  by_cases hb : b = 0
  · subst hb
    simp only [decide_true, ite_true]
    refine Runs.block (Or.inl rfl) (hz rfl _ g2 _) ?_
    simp only [divE, ite_true, decide_true]
    exact Runs.nil _
  · simp only [hb, decide_false, Bool.false_eq_true, ite_false]
    refine Runs.block (Or.inl rfl) (Runs.local_get g2 (Runs.local_get g3
      (Runs.divrem64 hop (hr hb) (Runs.nil _)))) ?_
    simp only [divE, hb, decide_false, ite_false, List.cons_append, List.nil_append,
      List.append_assoc]
    exact Runs.nil _

end

end WasmProof
