import CT.Lang

/-!
# Reasoning about `run`

Lemmas for proving what a program computes, used by the correctness proofs under
`KemImpl/Correct/`:

- arrays as functions: `State.cell σ a j` is what `load` reads at index `j` (0 past the end),
  and a store changes one cell (`cell_store`), whatever the array's length;
- write sets: `Stmt.wv` and `Stmt.wa` list the variables and arrays a statement may write, and
  `run` leaves every other name as it was (`run_get_of_not_mem`, `run_cell_of_not_mem`);
- loops: `runLoop_inv`, an invariant rule for `for` loops;
- blocks of assignments to distinct variables (`run_assigns`), with a side condition,
  `AssignsOK`, that `decide` settles once the names are concrete strings.
-/

namespace CT

/-! ## Arrays as functions -/

namespace State

/-- Cell `j` of array `a`: what `load` reads, 0 past the end. -/
def cell (σ : State) (a : Arr) (j : Nat) : Word := (σ.arr a).getD j 0

theorem getD_setGrow (xs : Array Word) (i : Nat) (w : Word) (j : Nat) :
    (setGrow xs i w).getD j 0 = if j = i then w else xs.getD j 0 := by
  unfold setGrow
  simp only [Array.getD_eq_getD_getElem?]
  split
  · rename_i h
    rw [Array.getElem?_set]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · rename_i h
    rw [Array.getElem?_push]
    simp only [Array.size_append, Array.size_replicate]
    by_cases hj : j = i
    · subst hj; simp only [ite_true]; rw [ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right hj, Array.getElem?_append]
      split
      · rfl
      · rw [Array.getElem?_replicate]
        split
        · simp; rw [Array.getElem?_eq_none (by omega)]; rfl
        · rw [Array.getElem?_eq_none (by omega)]

theorem load_eq_cell (σ : State) (a : Arr) (i : Word) : σ.load a i = σ.cell a i.toNat := rfl

@[simp] theorem cell_set (σ : State) (x : Var) (w : Word) (a : Arr) (j : Nat) :
    (σ.set x w).cell a j = σ.cell a j := rfl

theorem cell_store (σ : State) (a : Arr) (i w : Word) (b : Arr) (j : Nat) :
    (σ.store a i w).cell b j = if a = b ∧ j = i.toNat then w else σ.cell b j := by
  unfold cell
  rw [arr_store]
  by_cases hab : a = b
  · subst hab; rw [ite_eq_left rfl, getD_setGrow]; simp
  · simp [hab]

theorem cell_store_ne (σ : State) (a : Arr) (i w : Word) (b : Arr) (j : Nat) (h : a ≠ b) :
    (σ.store a i w).cell b j = σ.cell b j := by
  rw [cell_store, ite_eq_right (fun h' => h h'.1)]

theorem cell_store_self (σ : State) (a : Arr) (i w : Word) (j : Nat) :
    (σ.store a i w).cell a j = if j = i.toNat then w else σ.cell a j := by
  rw [cell_store]; simp

theorem take_eq (σ : State) (a : Arr) (n : Nat) : σ.take a n = (Array.range n).map (σ.cell a) :=
  rfl

theorem get_set_self (σ : State) (x : Var) (w : Word) : (σ.set x w).get x = w := by
  rw [get_set, ite_eq_left rfl]

theorem get_set_ne (σ : State) (x y : Var) (w : Word) (h : x ≠ y) : (σ.set x w).get y = σ.get y := by
  rw [get_set, ite_eq_right h]

end State

/-! ## Expressions -/

/-- The variables an expression reads. -/
def Exp.vars : Exp → List Var
  | .const _ => []
  | .var x => [x]
  | .bin _ a b => a.vars ++ b.vars
  | .un _ a => a.vars

theorem eval_congr (σ τ : State) (e : Exp) (h : ∀ x ∈ e.vars, τ.get x = σ.get x) :
    eval τ e = eval σ e := by
  induction e with
  | const => rfl
  | var x => exact h x (by simp [Exp.vars])
  | bin op a b iha ihb =>
    simp only [eval]
    rw [iha (fun x hx => h x (by simp [Exp.vars, hx])),
      ihb (fun x hx => h x (by simp [Exp.vars, hx]))]
  | un op a ih =>
    simp only [eval]
    rw [ih (fun x hx => h x (by simpa [Exp.vars] using hx))]

theorem eval_set_of_not_mem (σ : State) (x : Var) (w : Word) (e : Exp) (h : x ∉ e.vars) :
    eval (σ.set x w) e = eval σ e :=
  eval_congr _ _ e (fun y hy => State.get_set_ne σ x y w (fun hxy => h (hxy ▸ hy)))

theorem eval_store (σ : State) (a : Arr) (i w : Word) (e : Exp) :
    eval (σ.store a i w) e = eval σ e :=
  eval_congr _ _ e (fun _ _ => rfl)

theorem eval_setArr (σ : State) (a : Arr) (xs : Array Word) (e : Exp) :
    eval (σ.setArr a xs) e = eval σ e :=
  eval_congr _ _ e (fun _ _ => rfl)

/-! ## Write sets -/

/-- The variables a statement may write: assignment and load targets, loop counters and
declassified variables. -/
def Stmt.wv : Stmt → List Var
  | .skip => []
  | .assign x _ => [x]
  | .load x _ _ => [x]
  | .store _ _ _ => []
  | .seq s t => s.wv ++ t.wv
  | .ite _ s t => s.wv ++ t.wv
  | .loop i _ _ b => i :: b.wv
  | .whl _ _ b => b.wv
  | .declassify x _ => [x]

/-- The arrays a statement may write. -/
def Stmt.wa : Stmt → List Arr
  | .store a _ _ => [a]
  | .seq s t => s.wa ++ t.wa
  | .ite _ s t => s.wa ++ t.wa
  | .loop _ _ _ b => b.wa
  | .whl _ _ b => b.wa
  | _ => []

theorem runLoop_induct (f : State → State) (i : Var) (lo : Word) (P : State → Prop)
    (h : ∀ τ w, P τ → P (f (τ.set i w))) : ∀ n k σ, P σ → P (runLoop f i lo n k σ) := by
  intro n
  induction n with
  | zero => intro _ _ hσ; exact hσ
  | succ n ih => intro k σ hσ; exact ih _ _ (h _ _ hσ)

theorem runWhile_induct (c : Exp) (f : State → State) (P : State → Prop)
    (h : ∀ τ, P τ → P (f τ)) : ∀ n σ, P σ → P (runWhile c f n σ) := by
  intro n
  induction n with
  | zero => intro _ hσ; exact hσ
  | succ n ih =>
    intro σ hσ
    simp only [runWhile]
    split
    · exact ih _ (h _ hσ)
    · exact hσ

/-- A variable no statement of `s` writes keeps its value. -/
theorem run_get_of_not_mem (s : Stmt) (x : Var) (hx : x ∉ s.wv) :
    ∀ σ, (run s σ).get x = σ.get x := by
  induction s with
  | skip => intro σ; rfl
  | assign y e =>
    intro σ
    simp only [Stmt.wv, List.mem_singleton] at hx
    exact State.get_set_ne _ _ _ _ (Ne.symm hx)
  | load y a i =>
    intro σ
    simp only [Stmt.wv, List.mem_singleton] at hx
    exact State.get_set_ne _ _ _ _ (Ne.symm hx)
  | store => intro σ; rfl
  | seq s t ihs iht =>
    intro σ
    simp only [Stmt.wv, List.mem_append, not_or] at hx
    simp only [run]; rw [iht hx.2, ihs hx.1]
  | ite c s t ihs iht =>
    intro σ
    simp only [Stmt.wv, List.mem_append, not_or] at hx
    simp only [run]; split
    · exact ihs hx.1 σ
    · exact iht hx.2 σ
  | loop i lo hi b ih =>
    intro σ
    simp only [Stmt.wv, List.mem_cons, not_or] at hx
    exact runLoop_induct (run b) i _ (fun τ => τ.get x = σ.get x)
      (fun τ w hτ => by rw [ih hx.2, State.get_set_ne _ _ _ _ (Ne.symm hx.1), hτ]) _ _ _ rfl
  | whl c n b ih =>
    intro σ
    simp only [Stmt.wv] at hx
    exact runWhile_induct c (run b) (fun τ => τ.get x = σ.get x)
      (fun τ hτ => by rw [ih hx, hτ]) _ _ rfl
  | declassify y e =>
    intro σ
    simp only [Stmt.wv, List.mem_singleton] at hx
    exact State.get_set_ne _ _ _ _ (Ne.symm hx)

/-- An array no statement of `s` writes keeps its contents. -/
theorem run_arr_of_not_mem (s : Stmt) (a : Arr) (ha : a ∉ s.wa) :
    ∀ σ, (run s σ).arr a = σ.arr a := by
  induction s with
  | skip => intro σ; rfl
  | assign => intro σ; rfl
  | load => intro σ; rfl
  | store b i e =>
    intro σ
    simp only [Stmt.wa, List.mem_singleton] at ha
    simp only [run]; rw [State.arr_store, ite_eq_right (Ne.symm ha)]
  | seq s t ihs iht =>
    intro σ
    simp only [Stmt.wa, List.mem_append, not_or] at ha
    simp only [run]; rw [iht ha.2, ihs ha.1]
  | ite c s t ihs iht =>
    intro σ
    simp only [Stmt.wa, List.mem_append, not_or] at ha
    simp only [run]; split
    · exact ihs ha.1 σ
    · exact iht ha.2 σ
  | loop i lo hi b ih =>
    intro σ
    simp only [Stmt.wa] at ha
    exact runLoop_induct (run b) i _ (fun τ => τ.arr a = σ.arr a)
      (fun τ w hτ => by rw [ih ha, State.arr_set, hτ]) _ _ _ rfl
  | whl c n b ih =>
    intro σ
    simp only [Stmt.wa] at ha
    exact runWhile_induct c (run b) (fun τ => τ.arr a = σ.arr a)
      (fun τ hτ => by rw [ih ha, hτ]) _ _ rfl
  | declassify => intro σ; rfl

theorem run_cell_of_not_mem (s : Stmt) (a : Arr) (ha : a ∉ s.wa) (σ : State) (j : Nat) :
    (run s σ).cell a j = σ.cell a j := by
  unfold State.cell; rw [run_arr_of_not_mem s a ha]

/-! ## Blocks -/

theorem run_block_nil (σ : State) : run (block []) σ = σ := rfl

theorem run_block_cons (s : Stmt) (ss : List Stmt) (σ : State) :
    run (block (s :: ss)) σ = run (block ss) (run s σ) := by
  cases ss <;> rfl

theorem run_block_append (l₁ l₂ : List Stmt) (σ : State) :
    run (block (l₁ ++ l₂)) σ = run (block l₂) (run (block l₁) σ) := by
  induction l₁ generalizing σ with
  | nil => rfl
  | cons s ss ih => rw [List.cons_append, run_block_cons, run_block_cons, ih]

theorem run_block_map_succ (f : Nat → Stmt) (n : Nat) (σ : State) :
    run (block ((List.range (n + 1)).map f)) σ = run (f n) (run (block ((List.range n).map f)) σ) := by
  rw [List.range_succ, List.map_append, run_block_append]
  rfl

theorem Stmt.wv_block (l : List Stmt) : (block l).wv = l.flatMap Stmt.wv := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    cases ss with
    | nil => simp [block]
    | cons t ts => simp only [block] at ih ⊢; simp [Stmt.wv, ih]

theorem Stmt.wa_block (l : List Stmt) : (block l).wa = l.flatMap Stmt.wa := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    cases ss with
    | nil => simp [block]
    | cons t ts => simp only [block] at ih ⊢; simp [Stmt.wa, ih]

/-! ## Loops -/

theorem run_loop (i : Var) (lo hi : Exp) (b : Stmt) (σ : State) :
    run (.loop i lo hi b) σ = runLoop (run b) i (eval σ lo) (iters (eval σ lo) (eval σ hi)) 0 σ :=
  rfl

/-- The invariant rule: if `P k σ` holds and each iteration (counter set to `lo + k + m`, then
the body) takes `P (k + m)` to `P (k + m + 1)`, then `P (k + n)` holds after `n` iterations. -/
theorem runLoop_inv (f : State → State) (i : Var) (lo : Word) (P : Nat → State → Prop) :
    ∀ n k σ, P k σ →
      (∀ m < n, ∀ τ, P (k + m) τ → P (k + m + 1) (f (τ.set i (lo + (k + m).toUInt64)))) →
      P (k + n) (runLoop f i lo n k σ) := by
  intro n
  induction n with
  | zero => intro k σ h _; exact h
  | succ n ih =>
    intro k σ h hs
    simp only [runLoop]
    have h1 := hs 0 (by omega) σ h
    have := ih (k + 1) _ h1 (fun m hm τ hτ => by
      have e : k + (m + 1) = k + 1 + m := by omega
      have := hs (m + 1) (by omega) τ (e ▸ hτ)
      rw [e] at this
      exact this)
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact this

/-- `runLoop_inv` from zero: `P 0 σ` and steps give `P n` after `n` iterations. -/
theorem runLoop_inv0 (f : State → State) (i : Var) (lo : Word) (P : Nat → State → Prop)
    (n : Nat) (σ : State) (h0 : P 0 σ)
    (hs : ∀ m < n, ∀ τ, P m τ → P (m + 1) (f (τ.set i (lo + m.toUInt64)))) :
    P n (runLoop f i lo n 0 σ) := by
  have := runLoop_inv f i lo P n 0 σ h0 (fun m hm τ hτ => by
    simpa using hs m hm τ (by simpa using hτ))
  simpa using this

theorem iters_const (n : Nat) (h : n < 2 ^ 64) : iters 0 n.toUInt64 = n := by
  simp only [iters]
  rw [UInt64.toNat_ofNat_of_lt' h]
  rfl

/-! ## Blocks of assignments -/

/-- `X k := E k` for `k < n`, in order. -/
def assigns (X : Nat → Var) (E : Nat → Exp) (n : Nat) : Stmt :=
  block ((List.range n).map fun k => X k ::= E k)

/-- The targets are distinct, and no right-hand side reads a target assigned before it. With
concrete names, `decide` settles it. -/
def AssignsOK (X : Nat → Var) (E : Nat → Exp) (n : Nat) : Prop :=
  (∀ i < n, ∀ j < n, i ≠ j → X i ≠ X j) ∧ (∀ k < n, ∀ j < k, X j ∉ (E k).vars)

instance (X : Nat → Var) (E : Nat → Exp) (n : Nat) : Decidable (AssignsOK X E n) :=
  let _ : Decidable (∀ i < n, ∀ j < n, i ≠ j → X i ≠ X j) := inferInstance
  let _ : Decidable (∀ k < n, ∀ j < k, X j ∉ (E k).vars) := inferInstance
  inferInstanceAs (Decidable (_ ∧ _))

/-- A block of assignments to distinct targets, none read after it is written, sets each target
to its right-hand side evaluated in the starting state and changes nothing else. -/
theorem run_assigns (X : Nat → Var) (E : Nat → Exp) (n : Nat) (h : AssignsOK X E n) (σ : State) :
    (∀ j < n, (run (assigns X E n) σ).get (X j) = eval σ (E j)) ∧
    (∀ y, (∀ j < n, X j ≠ y) → (run (assigns X E n) σ).get y = σ.get y) ∧
    (∀ a, (run (assigns X E n) σ).arr a = σ.arr a) := by
  have key : ∀ m ≤ n,
      (∀ j < m, (run (assigns X E m) σ).get (X j) = eval σ (E j)) ∧
      (∀ y, (∀ j < m, X j ≠ y) → (run (assigns X E m) σ).get y = σ.get y) ∧
      (∀ a, (run (assigns X E m) σ).arr a = σ.arr a) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => rfl, fun _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
      have hrun : run (assigns X E (m + 1)) σ =
          (run (assigns X E m) σ).set (X m) (eval (run (assigns X E m) σ) (E m)) :=
        run_block_map_succ (fun k => X k ::= E k) m σ
      have hE : eval (run (assigns X E m) σ) (E m) = eval σ (E m) :=
        eval_congr _ _ _ (fun x hx => ih2 x (fun j hj hjx => h.2 m (by omega) j hj (hjx ▸ hx)))
      rw [hrun, hE]
      refine ⟨fun j hj => ?_, fun y hy => ?_, fun a => ?_⟩
      · by_cases hjm : j = m
        · subst hjm; exact State.get_set_self _ _ _
        · rw [State.get_set_ne _ _ _ _ (h.1 m (by omega) j (by omega) (Ne.symm hjm))]
          exact ih1 j (by omega)
      · rw [State.get_set_ne _ _ _ _ (hy m (by omega))]
        exact ih2 y (fun j hj => hy j (by omega))
      · rw [State.arr_set]; exact ih3 a
  exact key n (Nat.le_refl n)

/-! ## Blocks of loads and stores -/

/-- `X k := A[I k]` for `k < n`, in order. -/
def loads (X : Nat → Var) (A : Arr) (I : Nat → Exp) (n : Nat) : Stmt :=
  block ((List.range n).map fun k => ld (X k) A (I k))

/-- The targets are distinct, and no index reads a target loaded before it. -/
def LoadsOK (X : Nat → Var) (I : Nat → Exp) (n : Nat) : Prop :=
  (∀ i < n, ∀ j < n, i ≠ j → X i ≠ X j) ∧ (∀ k < n, ∀ j < k, X j ∉ (I k).vars)

instance (X : Nat → Var) (I : Nat → Exp) (n : Nat) : Decidable (LoadsOK X I n) :=
  let _ : Decidable (∀ i < n, ∀ j < n, i ≠ j → X i ≠ X j) := inferInstance
  let _ : Decidable (∀ k < n, ∀ j < k, X j ∉ (I k).vars) := inferInstance
  inferInstanceAs (Decidable (_ ∧ _))

theorem run_loads (X : Nat → Var) (A : Arr) (I : Nat → Exp) (n : Nat) (h : LoadsOK X I n)
    (σ : State) :
    (∀ j < n, (run (loads X A I n) σ).get (X j) = σ.cell A (eval σ (I j)).toNat) ∧
    (∀ y, (∀ j < n, X j ≠ y) → (run (loads X A I n) σ).get y = σ.get y) ∧
    (∀ a, (run (loads X A I n) σ).arr a = σ.arr a) := by
  have key : ∀ m ≤ n,
      (∀ j < m, (run (loads X A I m) σ).get (X j) = σ.cell A (eval σ (I j)).toNat) ∧
      (∀ y, (∀ j < m, X j ≠ y) → (run (loads X A I m) σ).get y = σ.get y) ∧
      (∀ a, (run (loads X A I m) σ).arr a = σ.arr a) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => rfl, fun _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
      have hrun : run (loads X A I (m + 1)) σ =
          (run (loads X A I m) σ).set (X m)
            ((run (loads X A I m) σ).load A (eval (run (loads X A I m) σ) (I m))) :=
        run_block_map_succ (fun k => ld (X k) A (I k)) m σ
      have hI : eval (run (loads X A I m) σ) (I m) = eval σ (I m) :=
        eval_congr _ _ _ (fun x hx => ih2 x (fun j hj hjx => h.2 m (by omega) j hj (hjx ▸ hx)))
      have hA : (run (loads X A I m) σ).load A (eval σ (I m)) = σ.cell A (eval σ (I m)).toNat := by
        rw [State.load_eq_cell]; unfold State.cell; rw [ih3 A]
      rw [hrun, hI, hA]
      refine ⟨fun j hj => ?_, fun y hy => ?_, fun a => ?_⟩
      · by_cases hjm : j = m
        · subst hjm; exact State.get_set_self _ _ _
        · rw [State.get_set_ne _ _ _ _ (h.1 m (by omega) j (by omega) (Ne.symm hjm))]
          exact ih1 j (by omega)
      · rw [State.get_set_ne _ _ _ _ (hy m (by omega))]
        exact ih2 y (fun j hj => hy j (by omega))
      · rw [State.arr_set]; exact ih3 a
  exact key n (Nat.le_refl n)

/-- `A[I k] := V k` for `k < n`, in order. -/
def stores (A : Arr) (I V : Nat → Exp) (n : Nat) : Stmt :=
  block ((List.range n).map fun k => st A (I k) (V k))

/-- Stores to distinct cells: each cell gets its value, every other cell, array and variable is
unchanged. Stores change no variable, so every index and value is the one in the starting
state. -/
theorem run_stores (A : Arr) (I V : Nat → Exp) (n : Nat) (σ : State)
    (hI : ∀ i < n, ∀ j < n, i ≠ j → (eval σ (I i)).toNat ≠ (eval σ (I j)).toNat) :
    (∀ k < n, (run (stores A I V n) σ).cell A (eval σ (I k)).toNat = eval σ (V k)) ∧
    (∀ j, (∀ k < n, (eval σ (I k)).toNat ≠ j) → (run (stores A I V n) σ).cell A j = σ.cell A j) ∧
    (∀ b, b ≠ A → (run (stores A I V n) σ).arr b = σ.arr b) ∧
    (∀ y, (run (stores A I V n) σ).get y = σ.get y) := by
  have key : ∀ m ≤ n,
      (∀ k < m, (run (stores A I V m) σ).cell A (eval σ (I k)).toNat = eval σ (V k)) ∧
      (∀ j, (∀ k < m, (eval σ (I k)).toNat ≠ j) → (run (stores A I V m) σ).cell A j = σ.cell A j) ∧
      (∀ b, b ≠ A → (run (stores A I V m) σ).arr b = σ.arr b) ∧
      (∀ y, (run (stores A I V m) σ).get y = σ.get y) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (by omega)
      have hrun : run (stores A I V (m + 1)) σ =
          (run (stores A I V m) σ).store A (eval (run (stores A I V m) σ) (I m))
            (eval (run (stores A I V m) σ) (V m)) :=
        run_block_map_succ (fun k => st A (I k) (V k)) m σ
      have he : ∀ e, eval (run (stores A I V m) σ) e = eval σ e :=
        fun e => eval_congr _ _ _ (fun x _ => ih4 x)
      rw [hrun, he, he]
      refine ⟨fun k hk => ?_, fun j hj => ?_, fun b hb => ?_, fun y => ?_⟩
      · rw [State.cell_store_self]
        by_cases hkm : k = m
        · subst hkm; simp
        · rw [ite_eq_right (hI k (by omega) m (by omega) hkm)]
          exact ih1 k (by omega)
      · rw [State.cell_store_self, ite_eq_right (fun h => hj m (by omega) h.symm)]
        exact ih2 j (fun k hk => hj k (by omega))
      · rw [State.arr_store, ite_eq_right (Ne.symm hb)]; exact ih3 b hb
      · exact ih4 y
  exact key n (Nat.le_refl n)

theorem Stmt.wa_assigns (X : Nat → Var) (E : Nat → Exp) (n : Nat) : (assigns X E n).wa = [] := by
  simp [assigns, Stmt.wa_block, Stmt.wa]

theorem Stmt.wa_loads (X : Nat → Var) (A : Arr) (I : Nat → Exp) (n : Nat) :
    (loads X A I n).wa = [] := by
  simp [loads, ld, Stmt.wa_block, Stmt.wa]

/-- Assignments change no array, whatever the names. -/
theorem arr_run_assigns (X : Nat → Var) (E : Nat → Exp) (n : Nat) (σ : State) (a : Arr) :
    (run (assigns X E n) σ).arr a = σ.arr a :=
  run_arr_of_not_mem _ _ (by simp [Stmt.wa_assigns]) σ

theorem cell_assigns (X : Nat → Var) (E : Nat → Exp) (n : Nat) (h : AssignsOK X E n) (σ : State)
    (a : Arr) (j : Nat) : (run (assigns X E n) σ).cell a j = σ.cell a j := by
  unfold State.cell; rw [(run_assigns X E n h σ).2.2 a]

end CT

/-- Proves a structure of decidable conditions on concrete names, field by field, by
evaluating each in the kernel. -/
macro "names_ok" : tactic => `(tactic| ((repeat' constructor) <;> decide +kernel))
