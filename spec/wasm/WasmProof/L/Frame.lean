import WasmProof.Run

/-!
# More locals do not change a run that does not name them

`exec_ext`: code whose local indices are all below `l.size` (`locL`), run from a state with the
locals `l ++ r`, does what it does from `l`, with `r` carried along unchanged, when the run ends
normally, with a branch or with `return` (`cleanO`). `Runs.ext` is the same for `Runs`.

The second emitter keeps the variables in locals after the five of the first emitter
(`WasmEmit/EmitL.lean`), so its locals are `ls ++ lv`, with `ls` the five locals the first
proof's lemmas talk about. `Runs.ext` lets those lemmas (the `/` and `%` guard, `mulhi`, the
array loads) serve the second emitter as they are.
-/

namespace WasmProof

open Wasm

mutual
/-- The local indices of an instruction, and of the instructions in its bodies, are below `n`. -/
def locI (n : Nat) : Instr → Bool
  | .local_get i | .local_set i | .local_tee i => decide (i < n)
  | .block _ b | .loop _ b => locL n b
  | .if_ _ t e => locL n t && locL n e
  | _ => true

/-- The local indices of a sequence of instructions are below `n`. -/
def locL (n : Nat) : List Instr → Bool
  | [] => true
  | i :: is => locI n i && locL n is
end

theorem locL_append (n : Nat) (a b : List Instr) : locL n (a ++ b) = (locL n a && locL n b) := by
  induction a with
  | nil => simp [locL]
  | cons i a ih => simp [locL, ih, Bool.and_assoc]

/-- A run that ended normally, with a branch, or with `return`: no trap, no exhausted fuel,
nothing stuck. -/
def cleanO : Outcome → Bool
  | .normal | .br _ | .ret => true
  | _ => false

/-- The state with `r` after its locals. -/
def withLocals {τ : Type} (r : Array Val) (st : State τ) : State τ :=
  ⟨st.stack, st.locals ++ r, st.mem, st.trace⟩

section
variable {τ : Type} (I : Inst) (emit : τ → Event → τ)

/-- A data instruction that goes on does the same with more locals. -/
theorem stepData_ext (r : Array Val) {i : Instr} {st st' : State τ}
    (hi : ∀ k, (i = .local_get k ∨ i = .local_set k ∨ i = .local_tee k) → k < st.locals.size)
    (h : stepData I emit i st = .cont st') :
    stepData I emit i (withLocals r st) = .cont (withLocals r st') ∧
      st'.locals.size = st.locals.size := by
  unfold stepData at h
  split at h <;> (try simp only [load, store] at h) <;> (repeat' split at h) <;> (try cases h)
  all_goals (try exact ⟨rfl, rfl⟩)
  all_goals try
    (refine ⟨?_, rfl⟩
     simp only [withLocals]
     simp only [stepData, load, store]
     simp_all
     done)
  all_goals try
    (refine ⟨?_, rfl⟩
     simp only [withLocals]
     simp only [stepData]
     rw [ite_eq_right ‹_›]
     done)
  case h_1.refl =>
    have hk := hi _ (Or.inl rfl)
    simp only at hk
    rename_i heq
    refine ⟨?_, rfl⟩
    simp only [withLocals]
    simp only [stepData, Array.getElem?_append_left hk, heq]
  case h_6.isTrue.refl =>
    have hk := hi _ (Or.inr (Or.inl rfl))
    simp only at hk
    refine ⟨?_, by simp⟩
    simp only [withLocals]
    simp only [stepData, Array.size_append,
      show _ < _ + r.size from Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _), ite_true,
      Array.set!_eq_setIfInBounds, Array.setIfInBounds_append_left hk]
  case h_7.isTrue.refl =>
    have hk := hi _ (Or.inr (Or.inr rfl))
    simp only at hk
    refine ⟨?_, by simp⟩
    simp only [withLocals]
    simp only [stepData, Array.size_append,
      show _ < _ + r.size from Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _), ite_true,
      Array.set!_eq_setIfInBounds, Array.setIfInBounds_append_left hk]

theorem locI_data {n : Nat} {i : Instr} (h : locI n i = true) :
    ∀ k, (i = .local_get k ∨ i = .local_set k ∨ i = .local_tee k) → k < n := by
  intro k hk
  rcases hk with rfl | rfl | rfl <;> simpa [locI] using h

/-- A stop of a data instruction is a trap or `stuck`. -/
theorem stepData_stop_clean {i : Instr} {st st' : State τ} {o : Outcome}
    (h : stepData I emit i st = .stop st' o) : cleanO o = false := by
  unfold stepData at h
  split at h <;> (try simp only [load, store] at h) <;> (repeat' split at h) <;>
    (try cases h) <;> simp_all [cleanO]

theorem locI_block {bt : BlockType} {b : List Instr} {n : Nat} :
    locI n (.block bt b) = locL n b := by simp [locI]

/-- **More locals.** A run of code whose local indices are below `st.locals.size`, which ends
cleanly, is the same run from `withLocals r st`, ending in `withLocals r st'`; and the locals keep their
number. -/
theorem exec_ext (r : Array Val) : ∀ (fuel d : Nat) (is : List Instr) (st st' : State τ)
    (o : Outcome), locL st.locals.size is = true → exec I emit fuel d is st = (st', o) →
    cleanO o = true →
    exec I emit fuel d is (withLocals r st) = (withLocals r st', o) ∧ st'.locals.size = st.locals.size
  | _, _, [], st, st', o, _, h, _ => by
    rw [exec_nil] at h; cases h
    exact ⟨exec_nil .., rfl⟩
  | 0, _, _ :: _, _, _, _, _, h, hc => by
    simp only [exec, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [cleanO] at hc
  | fuel + 1, d, i :: is, st, st', o, hl, h, hc => by
    have ih := exec_ext r fuel d
    simp only [locL, Bool.and_eq_true] at hl
    obtain ⟨hi, his⟩ := hl
    cases i with
    | block bt body =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [locI] at hi
      simp only [exec, withLocals] at h ⊢
      rcases hb : exec I emit fuel d body ⟨[], l, m, t⟩ with ⟨⟨s₁, l₁, m₁, t₁⟩, o₁⟩
      rw [hb] at h
      rcases o₁ with _ | (_ | n) | _ | _ | _ | _
      · obtain ⟨e1, e2⟩ := ih body _ _ _ hi hb rfl
        simp only [withLocals] at e1 e2
        rw [e1]
        obtain ⟨e3, e4⟩ := ih is _ _ _ (by simpa [e2] using his) h hc
        exact ⟨e3, by simpa [e2] using e4⟩
      · obtain ⟨e1, e2⟩ := ih body _ _ _ hi hb rfl
        simp only [withLocals] at e1 e2
        rw [e1]
        obtain ⟨e3, e4⟩ := ih is _ _ _ (by simpa [e2] using his) h hc
        exact ⟨e3, by simpa [e2] using e4⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e1, e2⟩ := ih body _ _ _ hi hb rfl
        simp only [withLocals] at e1 e2
        rw [e1]
        exact ⟨rfl, e2⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e1, e2⟩ := ih body _ _ _ hi hb rfl
        simp only [withLocals] at e1 e2
        rw [e1]
        exact ⟨rfl, e2⟩
      all_goals
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
    | loop bt body =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [locI] at hi
      simp only [exec, withLocals] at h ⊢
      rcases hb : exec I emit fuel d body ⟨[], l, m, t⟩ with ⟨⟨s₁, l₁, m₁, t₁⟩, o₁⟩
      rw [hb] at h
      rcases o₁ with _ | (_ | n) | _ | _ | _ | _
      · obtain ⟨e1, e2⟩ := ih body _ _ _ hi hb rfl
        simp only [withLocals] at e1 e2
        rw [e1]
        obtain ⟨e3, e4⟩ := ih is _ _ _ (by simpa [e2] using his) h hc
        exact ⟨e3, by simpa [e2] using e4⟩
      · obtain ⟨e1, e2⟩ := ih body _ _ _ hi hb rfl
        simp only [withLocals] at e1 e2
        rw [e1]
        obtain ⟨e3, e4⟩ := ih (.loop bt body :: is) _ _ _
          (by simp only [locL, locI, Bool.and_eq_true]; simpa [e2] using And.intro hi his) h hc
        exact ⟨e3, by simpa [e2] using e4⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e1, e2⟩ := ih body _ _ _ hi hb rfl
        simp only [withLocals] at e1 e2
        rw [e1]
        exact ⟨rfl, e2⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e1, e2⟩ := ih body _ _ _ hi hb rfl
        simp only [withLocals] at e1 e2
        rw [e1]
        exact ⟨rfl, e2⟩
      all_goals
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
    | if_ bt thn els =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [locI, Bool.and_eq_true] at hi
      rcases stk with _ | ⟨_ | _, s⟩
      · simp only [exec, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
      · rename_i c
        simp only [exec, withLocals] at h ⊢
        have hb : locL l.size (.block bt (if c != 0 then thn else els) :: is) = true := by
          simp only [locL, locI, Bool.and_eq_true]
          refine ⟨?_, his⟩
          split
          · exact hi.1
          · exact hi.2
        exact ih _ ⟨s, l, m, emit t (.branch (c != 0))⟩ _ _ hb h hc
      · simp only [exec, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
    | br n =>
      simp only [exec, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | br_if n =>
      obtain ⟨stk, l, m, t⟩ := st
      rcases stk with _ | ⟨_ | _, s⟩
      · simp only [exec, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
      · rename_i c
        simp only [exec, withLocals] at h ⊢
        split at h
        · rename_i hc0
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [hc0]
        · rename_i hc0
          simp only [hc0, Bool.false_eq_true, ite_false]
          exact ih is ⟨s, l, m, emit t (.branch false)⟩ _ _ his h hc
      · simp only [exec, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
    | br_table ls ln =>
      obtain ⟨stk, l, m, t⟩ := st
      rcases stk with _ | ⟨_ | _, s⟩
      · simp only [exec, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
      · simp only [exec, withLocals, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨rfl, rfl⟩, rfl⟩
      · simp only [exec, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
    | return_ =>
      simp only [exec, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | unreachable =>
      simp only [exec, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp [cleanO] at hc
    | call f =>
      obtain ⟨stk, l, m, t⟩ := st
      simp only [exec, withLocals] at h ⊢
      rcases hf : I.funcs[f]? with _ | fi
      · simp only [hf, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
      rcases d with _ | d
      · simp only [hf, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
      simp only [hf] at h ⊢
      split at h
      · rename_i hn
        simp only [hn, ite_true] at h ⊢
        rcases hb : exec I emit fuel d fi.body
            ⟨[], ((stk.take fi.type.params.length).reverse ++
              fi.locals.map ValType.default).toArray, m, t⟩ with ⟨⟨s', l', m', t'⟩, o'⟩
        rw [hb] at h
        rcases o' with _ | (_ | n) | _ | _ | _ | _ <;> simp only at h ⊢
        · exact ih is ⟨_, l, m', t'⟩ _ _ his h hc
        · exact ih is ⟨_, l, m', t'⟩ _ _ his h hc
        · simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          simp [cleanO] at hc
        · exact ih is ⟨_, l, m', t'⟩ _ _ his h hc
        all_goals
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          simp [cleanO] at hc
      · simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp [cleanO] at hc
    | _ =>
      simp only [exec] at h ⊢
      all_goals
        split at h
        · rename_i st₁ hs
          obtain ⟨e1, e2⟩ := stepData_ext I emit r (locI_data hi) hs
          rw [e1]
          obtain ⟨e3, e4⟩ := ih is st₁ _ _ (by rw [e2]; exact his) h hc
          exact ⟨e3, by rw [e4, e2]⟩
        · rename_i st₁ o₁ hs
          simp only [Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [stepData_stop_clean I emit hs] at hc
          exact absurd hc (by simp)

end

section
variable {I : Inst} {d : Nat}

/-- **More locals**, for `Runs`. -/
theorem Runs.ext (r : Array Val) {code : List Instr} {s s' : List Val} {l l' : Array Val}
    {m m' : Mem} {t t' : List Event} {o : Outcome}
    (h : Runs I d code ⟨s, l, m, t⟩ ⟨s', l', m', t'⟩ o) (hc : cleanO o = true)
    (hl : locL l.size code = true) :
    Runs I d code ⟨s, l ++ r, m, t⟩ ⟨s', l' ++ r, m', t'⟩ o := by
  obtain ⟨ho, F, hF⟩ := h
  exact ⟨ho, F, (exec_ext I Trace.snoc r F d code _ _ o hl hF hc).1⟩

end

end WasmProof
