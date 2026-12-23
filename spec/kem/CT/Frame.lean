import CT.Logic

/-!
# Frames: what a statement leaves as it was

`CT/Logic.lean` computes, by recursion on the syntax, the variables and arrays a statement may
write (`Stmt.wv`, `Stmt.wa`), and proves that `run` leaves every other name as it was
(`run_get_of_not_mem`, `run_arr_of_not_mem`). This module states the same for `exec`, the
semantics of the constant-time theorems, and adds that a run depends on its starting state only
through the values of its variables and the contents of its arrays (`run_agree`): two states
that agree on every name give runs that agree on every name.

The language has no faulting run: a store past the end of an array grows it
(`State.setGrow`), a load past the end reads 0, and every loop is bounded, so `run` and `exec`
are total and these theorems cover every run.

The Rust printer (`CT/EmitRust.lean`) takes a parameter array that is not in `Stmt.wa` of the
function's body by shared reference, so rustc rejects the printed function if its body writes
that array.
-/

namespace CT

/-! ## `exec` -/

/-- An array not in `s.wa` keeps its contents through `exec`, whatever the leakage model. -/
theorem exec_arr_of_not_mem (lk : LeakModel) (s : Stmt) (a : Arr) (ha : a ∉ s.wa) (σ : State) :
    (exec lk s σ).1.arr a = σ.arr a := by
  rw [run_eq]; exact run_arr_of_not_mem s a ha σ

/-- A variable not in `s.wv` keeps its value through `exec`. -/
theorem exec_get_of_not_mem (lk : LeakModel) (s : Stmt) (x : Var) (hx : x ∉ s.wv) (σ : State) :
    (exec lk s σ).1.get x = σ.get x := by
  rw [run_eq]; exact run_get_of_not_mem s x hx σ

/-! ## Runs from states that agree on every name -/

/-- `σ` and `τ` hold the same value in every variable and the same contents in every array.
`State` keeps both in hash maps, so two such states need not be equal as values. -/
def State.Agree (σ τ : State) : Prop := (∀ x, σ.get x = τ.get x) ∧ ∀ a, σ.arr a = τ.arr a

namespace State.Agree

variable {σ τ : State}

theorem refl (σ : State) : σ.Agree σ := ⟨fun _ => rfl, fun _ => rfl⟩

theorem symm (h : σ.Agree τ) : τ.Agree σ := ⟨fun x => (h.1 x).symm, fun a => (h.2 a).symm⟩

theorem eval (h : σ.Agree τ) (e : Exp) : CT.eval σ e = CT.eval τ e :=
  eval_congr τ σ e (fun x _ => h.1 x)

theorem set (h : σ.Agree τ) (x : Var) (w : Word) : (σ.set x w).Agree (τ.set x w) :=
  ⟨fun y => by rw [State.get_set, State.get_set, h.1 y], fun a => h.2 a⟩

theorem store (h : σ.Agree τ) (a : Arr) (i w : Word) : (σ.store a i w).Agree (τ.store a i w) :=
  ⟨fun y => h.1 y, fun b => by rw [State.arr_store, State.arr_store, h.2 a, h.2 b]⟩

theorem load (h : σ.Agree τ) (a : Arr) (i : Word) : σ.load a i = τ.load a i := by
  unfold State.load; rw [h.2 a]

end State.Agree

theorem runLoop_agree (f : State → State) (hf : ∀ σ τ, σ.Agree τ → (f σ).Agree (f τ)) (i : Var)
    (lo : Word) : ∀ n k σ τ, σ.Agree τ → (runLoop f i lo n k σ).Agree (runLoop f i lo n k τ) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; exact h
  | succ n ih => intro k σ τ h; exact ih _ _ _ (hf _ _ (h.set _ _))

theorem runWhile_agree (c : Exp) (f : State → State) (hf : ∀ σ τ, σ.Agree τ → (f σ).Agree (f τ)) :
    ∀ n σ τ, σ.Agree τ → (runWhile c f n σ).Agree (runWhile c f n τ) := by
  intro n
  induction n with
  | zero => intro _ _ h; exact h
  | succ n ih =>
    intro σ τ h
    simp only [runWhile, h.eval c]
    split
    · exact ih _ _ (hf _ _ h)
    · exact h

/-- A run depends on its starting state only through the values of its variables and the
contents of its arrays. -/
theorem run_agree (s : Stmt) : ∀ σ τ, σ.Agree τ → (run s σ).Agree (run s τ) := by
  induction s with
  | skip => intro _ _ h; exact h
  | assign x e => intro σ τ h; simp only [run]; rw [h.eval e]; exact h.set _ _
  | load x a i => intro σ τ h; simp only [run]; rw [h.eval i, h.load]; exact h.set _ _
  | store a i e => intro σ τ h; simp only [run]; rw [h.eval i, h.eval e]; exact h.store _ _ _
  | seq s t ihs iht => intro σ τ h; exact iht _ _ (ihs _ _ h)
  | ite c s t ihs iht =>
    intro σ τ h
    simp only [run, h.eval c]
    split
    · exact ihs _ _ h
    · exact iht _ _ h
  | loop i lo hi b ih =>
    intro σ τ h
    simp only [run, h.eval lo, h.eval hi]
    exact runLoop_agree _ ih _ _ _ _ _ _ h
  | whl c n b ih => intro σ τ h; exact runWhile_agree c _ ih n _ _ h
  | declassify x e => intro σ τ h; simp only [run]; rw [h.eval e]; exact h.set _ _

/-- The final states of `exec` from states that agree on every name agree on every name. -/
theorem exec_agree (lk : LeakModel) (s : Stmt) (σ τ : State) (h : σ.Agree τ) :
    (exec lk s σ).1.Agree (exec lk s τ).1 := by
  rw [run_eq, run_eq]; exact run_agree s σ τ h

end CT
