import CT.Lang

/-!
# Traces of the IR: equal traces split into equal pieces

The two-run simulation walks two IR runs with equal traces. These lemmas take an equality of
whole traces apart: the trace of an expression has a length that does not depend on the state,
and no trace of a statement is a strict prefix of another trace of the same statement
(`exec_prefix`). (Copied from `spec/a64/A64/Proof/IR.lean`, which cannot be imported here
without the ARM64 model.)
-/

namespace X64.Leak

open CT

theorem evalE_obs_length (lk : LeakModel) (σ1 σ2 : CT.State) (e : Exp) :
    (evalE lk σ1 e).2.length = (evalE lk σ2 e).2.length := by
  induction e with
  | const => rfl
  | var => rfl
  | bin op a b iha ihb =>
    simp only [evalE, List.length_append, iha, ihb]
    cases lk.leaks op <;> simp
  | un op a ih => simp only [evalE, ih]

/-- `f` has no trace that is a strict prefix of another of its traces. -/
def PrefixFree (f : CT.State → CT.State × List Obs) : Prop :=
  ∀ σ1 σ2 (r1 r2 : List Obs), (f σ1).2 ++ r1 = (f σ2).2 ++ r2 → (f σ1).2 = (f σ2).2

theorem execLoop_prefix {f : CT.State → CT.State × List Obs} (hf : PrefixFree f) (i : Var)
    (lo : Word) : ∀ n k, PrefixFree (execLoop f i lo n k) := by
  intro n
  induction n with
  | zero => intro k σ1 σ2 r1 r2 _; rfl
  | succ n ih =>
    intro k σ1 σ2 r1 r2 h
    simp only [execLoop, List.append_assoc] at h ⊢
    have h1 := hf _ _ _ _ h
    rw [h1] at h ⊢
    rw [ih _ _ _ _ _ (List.append_cancel_left h)]

theorem execWhile_prefix (lk : LeakModel) (c : Exp) {f : CT.State → CT.State × List Obs}
    (hf : PrefixFree f) : ∀ n, PrefixFree (execWhile lk c f n) := by
  intro n
  induction n with
  | zero => intro σ1 σ2 r1 r2 _; rfl
  | succ n ih =>
    intro σ1 σ2 r1 r2 h
    simp only [execWhile] at h ⊢
    have hl := evalE_obs_length lk σ1 σ2 c
    by_cases h1 : (evalE lk σ1 c).1 = 0 <;> by_cases h2 : (evalE lk σ2 c).1 = 0 <;>
      simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        List.append_assoc, List.cons_append, List.nil_append] at h ⊢
    · obtain ⟨he, _⟩ := List.append_inj h hl
      rw [he]
    · obtain ⟨_, h'⟩ := List.append_inj h hl
      simp at h'
    · obtain ⟨_, h'⟩ := List.append_inj h hl
      simp at h'
    · obtain ⟨he, h'⟩ := List.append_inj h hl
      simp only [List.cons.injEq, true_and] at h'
      have hb := hf _ _ _ _ h'
      rw [hb] at h' ⊢
      rw [he, ih _ _ _ _ (List.append_cancel_left h')]

theorem exec_prefix_free (lk : LeakModel) (s : Stmt) : PrefixFree (exec lk s) := by
  induction s with
  | skip => intro σ1 σ2 r1 r2 _; rfl
  | assign x e =>
    intro σ1 σ2 r1 r2 h
    exact List.append_inj_left h (evalE_obs_length lk σ1 σ2 e)
  | load x a i =>
    intro σ1 σ2 r1 r2 h
    exact List.append_inj_left h (by simp [exec, evalE_obs_length lk σ1 σ2 i])
  | store a i e =>
    intro σ1 σ2 r1 r2 h
    exact List.append_inj_left h
      (by simp [exec, evalE_obs_length lk σ1 σ2 i, evalE_obs_length lk σ1 σ2 e])
  | declassify x e =>
    intro σ1 σ2 r1 r2 h
    exact List.append_inj_left h (by simp [exec, evalE_obs_length lk σ1 σ2 e])
  | seq s t ihs iht =>
    intro σ1 σ2 r1 r2 h
    simp only [exec, List.append_assoc] at h ⊢
    have h1 := ihs _ _ _ _ h
    rw [h1] at h ⊢
    rw [iht _ _ _ _ (List.append_cancel_left h)]
  | ite c s t ihs iht =>
    intro σ1 σ2 r1 r2 h
    simp only [exec] at h ⊢
    have hl := evalE_obs_length lk σ1 σ2 c
    by_cases h1 : (evalE lk σ1 c).1 = 0 <;> by_cases h2 : (evalE lk σ2 c).1 = 0 <;>
      simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        List.append_assoc, List.cons_append] at h ⊢
    · obtain ⟨he, h'⟩ := List.append_inj h hl
      simp only [List.cons.injEq, true_and] at h'
      rw [he, iht _ _ _ _ h']
    · obtain ⟨_, h'⟩ := List.append_inj h hl
      simp at h'
    · obtain ⟨_, h'⟩ := List.append_inj h hl
      simp at h'
    · obtain ⟨he, h'⟩ := List.append_inj h hl
      simp only [List.cons.injEq, true_and] at h'
      rw [he, ihs _ _ _ _ h']
  | loop i lo hi b ih =>
    intro σ1 σ2 r1 r2 h
    simp only [exec, List.append_assoc, List.cons_append] at h ⊢
    obtain ⟨hlo, h⟩ := List.append_inj h (evalE_obs_length lk σ1 σ2 lo)
    obtain ⟨hhi, h⟩ := List.append_inj h (evalE_obs_length lk σ1 σ2 hi)
    simp only [List.cons.injEq, Obs.bounds.injEq] at h
    obtain ⟨⟨el, eh⟩, h⟩ := h
    rw [el, eh] at h
    rw [hlo, hhi, el, eh, execLoop_prefix ih _ _ _ _ _ _ _ _ h]
  | whl c fuel b ih =>
    exact execWhile_prefix lk c ih fuel

theorem exec_prefix (lk : LeakModel) (s : Stmt) (σ1 σ2 : CT.State) (r1 r2 : List Obs)
    (h : (exec lk s σ1).2 ++ r1 = (exec lk s σ2).2 ++ r2) :
    (exec lk s σ1).2 = (exec lk s σ2).2 :=
  exec_prefix_free lk s σ1 σ2 r1 r2 h

theorem evalE_obs_bin {lk : LeakModel} {σ1 σ2 : CT.State} {op : BinOp} {a b : Exp}
    (h : (evalE lk σ1 (.bin op a b)).2 = (evalE lk σ2 (.bin op a b)).2) :
    (evalE lk σ1 a).2 = (evalE lk σ2 a).2 ∧ (evalE lk σ1 b).2 = (evalE lk σ2 b).2 ∧
      (lk.leaks op = true → eval σ1 a = eval σ2 a ∧ eval σ1 b = eval σ2 b) := by
  simp only [evalE, List.append_assoc] at h
  obtain ⟨ha, h⟩ := List.append_inj h (evalE_obs_length lk σ1 σ2 a)
  obtain ⟨hb, h⟩ := List.append_inj h (evalE_obs_length lk σ1 σ2 b)
  refine ⟨ha, hb, fun hop => ?_⟩
  simp only [hop, ↓reduceIte, List.cons.injEq, Obs.op.injEq, true_and, and_true,
    evalE_fst] at h
  exact h

theorem exec_obs_seq {lk : LeakModel} {σ1 σ2 : CT.State} {s t : Stmt}
    (h : (exec lk (.seq s t) σ1).2 = (exec lk (.seq s t) σ2).2) :
    (exec lk s σ1).2 = (exec lk s σ2).2 ∧ (exec lk t (run s σ1)).2 = (exec lk t (run s σ2)).2 := by
  simp only [exec] at h
  have h1 := exec_prefix lk s σ1 σ2 _ _ h
  rw [h1] at h
  have h2 := List.append_cancel_left h
  rw [run_eq, run_eq] at h2
  exact ⟨h1, h2⟩

theorem exec_obs_ite {lk : LeakModel} {σ1 σ2 : CT.State} {c : Exp} {s t : Stmt}
    (h : (exec lk (.ite c s t) σ1).2 = (exec lk (.ite c s t) σ2).2) :
    (evalE lk σ1 c).2 = (evalE lk σ2 c).2 ∧ (eval σ1 c ≠ 0 ↔ eval σ2 c ≠ 0) ∧
      (eval σ1 c ≠ 0 → (exec lk s σ1).2 = (exec lk s σ2).2) ∧
      (eval σ1 c = 0 → (exec lk t σ1).2 = (exec lk t σ2).2) := by
  simp only [exec] at h
  have hl := evalE_obs_length lk σ1 σ2 c
  rw [evalE_fst, evalE_fst] at h
  by_cases h1 : eval σ1 c = 0 <;> by_cases h2 : eval σ2 c = 0 <;>
    simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at h ⊢
  · obtain ⟨he, h'⟩ := List.append_inj h hl
    simp only [List.cons.injEq, true_and] at h'
    simp [he, h']
  · obtain ⟨_, h'⟩ := List.append_inj h hl
    simp at h'
  · obtain ⟨_, h'⟩ := List.append_inj h hl
    simp at h'
  · obtain ⟨he, h'⟩ := List.append_inj h hl
    simp only [List.cons.injEq, true_and] at h'
    simp [he, h']

theorem exec_obs_assign {lk : LeakModel} {σ1 σ2 : CT.State} {v : Var} {e : Exp}
    (h : (exec lk (.assign v e) σ1).2 = (exec lk (.assign v e) σ2).2) :
    (evalE lk σ1 e).2 = (evalE lk σ2 e).2 := h

theorem exec_obs_declassify {lk : LeakModel} {σ1 σ2 : CT.State} {v : Var} {e : Exp}
    (h : (exec lk (.declassify v e) σ1).2 = (exec lk (.declassify v e) σ2).2) :
    (evalE lk σ1 e).2 = (evalE lk σ2 e).2 :=
  List.append_inj_left h (evalE_obs_length lk σ1 σ2 e)

theorem exec_obs_load {lk : LeakModel} {σ1 σ2 : CT.State} {v : Var} {a : Arr} {i : Exp}
    (h : (exec lk (.load v a i) σ1).2 = (exec lk (.load v a i) σ2).2) :
    (evalE lk σ1 i).2 = (evalE lk σ2 i).2 ∧ eval σ1 i = eval σ2 i := by
  simp only [exec] at h
  obtain ⟨he, h⟩ := List.append_inj h (evalE_obs_length lk σ1 σ2 i)
  simp only [List.cons.injEq, Obs.addr.injEq, true_and, and_true, evalE_fst] at h
  exact ⟨he, h⟩

theorem exec_obs_store {lk : LeakModel} {σ1 σ2 : CT.State} {a : Arr} {i e : Exp}
    (h : (exec lk (.store a i e) σ1).2 = (exec lk (.store a i e) σ2).2) :
    (evalE lk σ1 i).2 = (evalE lk σ2 i).2 ∧ (evalE lk σ1 e).2 = (evalE lk σ2 e).2 ∧
      eval σ1 i = eval σ2 i := by
  simp only [exec, List.append_assoc] at h
  obtain ⟨hi, h⟩ := List.append_inj h (evalE_obs_length lk σ1 σ2 i)
  obtain ⟨he, h⟩ := List.append_inj h (evalE_obs_length lk σ1 σ2 e)
  simp only [List.cons.injEq, Obs.addr.injEq, true_and, and_true, evalE_fst] at h
  exact ⟨hi, he, h⟩

theorem exec_obs_loop {lk : LeakModel} {σ1 σ2 : CT.State} {i : Var} {lo hi : Exp} {b : Stmt}
    (h : (exec lk (.loop i lo hi b) σ1).2 = (exec lk (.loop i lo hi b) σ2).2) :
    (evalE lk σ1 lo).2 = (evalE lk σ2 lo).2 ∧ (evalE lk σ1 hi).2 = (evalE lk σ2 hi).2 ∧
      eval σ1 lo = eval σ2 lo ∧ eval σ1 hi = eval σ2 hi ∧
      (execLoop (exec lk b) i (eval σ1 lo) (iters (eval σ1 lo) (eval σ1 hi)) 0 σ1).2 =
        (execLoop (exec lk b) i (eval σ1 lo) (iters (eval σ1 lo) (eval σ1 hi)) 0 σ2).2 := by
  simp only [exec, List.append_assoc, evalE_fst] at h
  obtain ⟨hlo, h⟩ := List.append_inj h (evalE_obs_length lk σ1 σ2 lo)
  obtain ⟨hhi, h⟩ := List.append_inj h (evalE_obs_length lk σ1 σ2 hi)
  simp only [List.cons.injEq, Obs.bounds.injEq] at h
  obtain ⟨⟨el, eh⟩, h⟩ := h
  rw [← el, ← eh] at h
  exact ⟨hlo, hhi, el, eh, h⟩

theorem execLoop_obs_succ {lk : LeakModel} {σ1 σ2 : CT.State} {i : Var} {lo : Word}
    {b : Stmt} {n k : Nat}
    (h : (execLoop (exec lk b) i lo (n + 1) k σ1).2 = (execLoop (exec lk b) i lo (n + 1) k σ2).2) :
    (exec lk b (σ1.set i (lo + k.toUInt64))).2 = (exec lk b (σ2.set i (lo + k.toUInt64))).2 ∧
      (execLoop (exec lk b) i lo n (k + 1) (run b (σ1.set i (lo + k.toUInt64)))).2 =
        (execLoop (exec lk b) i lo n (k + 1) (run b (σ2.set i (lo + k.toUInt64)))).2 := by
  simp only [execLoop] at h
  have h1 := exec_prefix lk b _ _ _ _ h
  rw [h1] at h
  have h2 := List.append_cancel_left h
  rw [run_eq, run_eq] at h2
  exact ⟨h1, h2⟩

theorem execWhile_obs_succ {lk : LeakModel} {σ1 σ2 : CT.State} {c : Exp} {b : Stmt} {n : Nat}
    (h : (execWhile lk c (exec lk b) (n + 1) σ1).2 = (execWhile lk c (exec lk b) (n + 1) σ2).2) :
    (evalE lk σ1 c).2 = (evalE lk σ2 c).2 ∧ (eval σ1 c ≠ 0 ↔ eval σ2 c ≠ 0) ∧
      (eval σ1 c ≠ 0 → (exec lk b σ1).2 = (exec lk b σ2).2 ∧
        (execWhile lk c (exec lk b) n (run b σ1)).2 =
          (execWhile lk c (exec lk b) n (run b σ2)).2) := by
  simp only [execWhile] at h
  have hl := evalE_obs_length lk σ1 σ2 c
  rw [evalE_fst, evalE_fst] at h
  by_cases h1 : eval σ1 c = 0 <;> by_cases h2 : eval σ2 c = 0 <;>
    simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at h ⊢
  · simp [(List.append_inj h hl).1]
  · obtain ⟨_, h'⟩ := List.append_inj h hl
    simp at h'
  · obtain ⟨_, h'⟩ := List.append_inj h hl
    simp at h'
  · obtain ⟨he, h'⟩ := List.append_inj h hl
    simp only [List.cons.injEq, true_and] at h'
    have hb := exec_prefix lk b _ _ _ _ h'
    rw [hb] at h'
    have hw := List.append_cancel_left h'
    rw [run_eq, run_eq] at hw
    simp [he, hb, hw]

end X64.Leak
