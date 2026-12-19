import WasmProof.Bound

/-!
# The interval analysis in pieces

`storesFit s caps` runs the analysis of `Bound.lean` on the whole program in one kernel
evaluation, and the kernel keeps what it computes until the declaration is checked. For X-Wing's
programs that takes more memory than the machine has. Here the same analysis runs through
consecutive pieces of the program, each piece in a declaration of its own that starts from the
environment the previous piece ends in, written out as a literal, so that the kernel frees its
cache between pieces.

- `flat s` lists the statements of `s` with its `seq`s taken apart, and `Ctx.chain` runs the
  analysis through a list of statements. `Ctx.step_eq_chain`: the analysis of `s` is
  `chain` through `flat s`.
- `part l i j` is the statements `i` to `j - 1` of `l`; `Ctx.chain_part` joins the analyses of
  two consecutive pieces, and `Ctx.chain_full` takes a piece that reaches the end for the whole
  list.
- `fits_of_chain`: every store of every run fits, from the analysis through `flat s`. The
  variables to follow are given as a literal list `tv`, which the analysis is sound for whatever
  it holds. The kernel does not compute `relevant s`, which for X-Wing's decapsulation takes
  longer than the analysis itself; the lists in `Fits/` are what `relevant` gives (by `#eval`).
-/

namespace WasmProof.Bound

open CT WasmEmit

/-- The statements of `s` with its `seq`s taken apart, in order. -/
def flat : Stmt → List Stmt
  | .seq s t => flat s ++ flat t
  | s => [s]

/-- The statements `i` to `j - 1` of `l`. -/
def part (l : List Stmt) (i j : Nat) : List Stmt := (l.drop i).take (j - i)

namespace Ctx
variable (C : Ctx)

/-- One statement of `chain`: the analysis of `x` from the environment so far, and whether every
store so far fits. -/
def chainStep (r : Env × Bool) (x : Stmt) : Env × Bool :=
  let r' := C.step x r.1
  (r'.1, r.2 && r'.2)

/-- The analysis through the statements of `l`, from `E`. -/
def chain (l : List Stmt) (E : Env) : Env × Bool := l.foldl C.chainStep (E, true)

theorem foldl_chainStep (l : List Stmt) (E : Env) (b : Bool) :
    l.foldl C.chainStep (E, b) = ((C.chain l E).1, b && (C.chain l E).2) := by
  induction l generalizing E b with
  | nil => simp [chain]
  | cons x xs ih =>
    simp only [chain, List.foldl_cons, chainStep, Bool.true_and]
    rw [ih, ih (C.step x E).1 (C.step x E).2, Bool.and_assoc]

theorem chain_append' (l₁ l₂ : List Stmt) (E : Env) :
    C.chain (l₁ ++ l₂) E =
      ((C.chain l₂ (C.chain l₁ E).1).1, (C.chain l₁ E).2 && (C.chain l₂ (C.chain l₁ E).1).2) := by
  unfold chain
  rw [List.foldl_append]
  exact C.foldl_chainStep l₂ _ _

/-- The analysis of `s` is the analysis through `flat s`. -/
theorem step_eq_chain : ∀ (s : Stmt) (E : Env), C.step s E = C.chain (flat s) E
  | .seq s t, E => by
    rw [flat, chain_append', ← step_eq_chain s E, ← step_eq_chain t]
    rfl
  | .skip, E | .assign _ _, E | .declassify _ _, E | .load _ _ _, E | .store _ _ _, E
  | .ite _ _ _, E | .loop _ _ _ _, E | .whl _ _ _, E => by
    simp [flat, chain, chainStep]

theorem chain_append {l₁ l₂ : List Stmt} {E E₁ E₂ : Env} (h₁ : C.chain l₁ E = (E₁, true))
    (h₂ : C.chain l₂ E₁ = (E₂, true)) : C.chain (l₁ ++ l₂) E = (E₂, true) := by
  rw [chain_append', h₁]
  simp [h₂]

/-- The analyses of two consecutive pieces join. -/
theorem chain_part {l : List Stmt} {i j k : Nat} {E E₁ E₂ : Env} (hij : i ≤ j) (hjk : j ≤ k)
    (h₁ : C.chain (part l i j) E = (E₁, true)) (h₂ : C.chain (part l j k) E₁ = (E₂, true)) :
    C.chain (part l i k) E = (E₂, true) := by
  have e : part l i k = part l i j ++ part l j k := by
    unfold part
    have hk : k - i = (j - i) + (k - j) := by omega
    have hd : l.drop j = (l.drop i).drop (j - i) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hk, List.take_add, hd]
  rw [e]
  exact C.chain_append h₁ h₂

/-- A piece that starts at the first statement and reaches the end is the whole list. -/
theorem chain_full {l : List Stmt} {n : Nat} {E E' : Env} (hn : l.length ≤ n)
    (h : C.chain (part l 0 n) E = (E', true)) : C.chain l E = (E', true) := by
  have e : part l 0 n = l := by
    unfold part
    rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le hn]
  rw [← e]
  exact h

end Ctx

/-- If the analysis through `flat s`, following the variables of any list `tv`, passes, then
every store of every run of `s` lands below its array's capacity in `layout s caps`. The list
need not be `relevant s`: the analysis is sound for any list of variables to follow, and only
its precision depends on the list. -/
theorem fits_of_chain {s : Stmt} {caps : List (Arr × Nat)} {tv : List Nat} {E : Env}
    (hd : tv.length ≤ 2 ^ depthFor tv.length 0 64)
    (hc : (Ctx.mk' tv (capOf caps)).chain (flat s) (.leaf .top) = (E, true)) (σ : State) :
    fits (layout s caps) s σ = true := by
  have hv : (Ctx.mk' tv (capOf caps)).Valid := ⟨Nat.le_refl _, hd⟩
  have hs : ((Ctx.mk' tv (capOf caps)).step s (.leaf .top)).2 = true := by
    rw [Ctx.step_eq_chain, hc]
  exact (Ctx.step_sound hv (layout s caps)
    (fun a o c hc => Nat.le_of_eq (layout_cap s caps a o c hc)) s _ σ (Ctx.holds_top σ) hs).1

end WasmProof.Bound
