import WasmProof.Defs

/-!
# The layout `compile`'s caller uses satisfies `LayoutWF`

Neither part needs `dedup`: a slot's index names the variable at that position of the list,
and the arrays sit one after another in `arrList`, so two entries for different names are
apart.
-/

namespace WasmProof

open WasmEmit CT

/-- A key found in a map built by inserting the pairs of `l` comes from `l` or from the start. -/
theorem foldl_insert_getElem? {K V : Type} [BEq K] [Hashable K] [LawfulBEq K]
    [LawfulHashable K] (f : Std.HashMap K V → K × V → Std.HashMap K V)
    (hf : ∀ m x, f m x = m.insert x.1 x.2) :
    ∀ (l : List (K × V)) (m0 : Std.HashMap K V) (k : K) (v : V),
      (l.foldl f m0)[k]? = some v → (k, v) ∈ l ∨ m0[k]? = some v
  | [], _, _, _, h => Or.inr h
  | x :: l, m0, k, v, h => by
    rcases foldl_insert_getElem? f hf l _ k v h with h' | h'
    · exact Or.inl (List.mem_cons_of_mem _ h')
    · rw [hf, Std.HashMap.getElem?_insert] at h'
      split at h'
      · rename_i hk
        simp only [beq_iff_eq, Option.some.injEq] at hk h'
        subst hk h'
        exact Or.inl List.mem_cons_self
      · exact Or.inr h'

theorem mem_zip_range {vs : List Var} {v : Var} {k : Nat}
    (h : (v, k) ∈ vs.zip (List.range vs.length)) : vs[k]? = some v := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_zip_eq_some] at hi
  obtain ⟨h1, h2⟩ := hi
  obtain ⟨hlt, h2⟩ := List.getElem?_eq_some_iff.1 h2
  simp only [List.getElem_range] at h2
  subst h2
  exact h1

theorem pairwise_or {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → R x y ∨ R y x
  | _ :: _, .cons h1 h2, _, _, hx, hy, hne => by
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd rfl hne
    · exact Or.inl (h1 _ hy')
    · exact Or.inr (h1 _ hx')
    · exact pairwise_or h2 hx' hy' hne

/-- What the fold that places the arrays keeps: the next offset, each entry inside the
part placed so far, and the entries in increasing order. -/
def ArrInv (base : Nat) (acc : List (Arr × Nat × Nat) × Nat) : Prop :=
  base ≤ acc.2 ∧ acc.2 % 8 = 0 ∧
    (∀ x ∈ acc.1, base ≤ x.2.1 ∧ x.2.1 % 8 = 0 ∧ 1 ≤ x.2.2 ∧ x.2.1 + 8 * x.2.2 ≤ acc.2) ∧
    acc.1.Pairwise (fun x y => x.2.1 + 8 * x.2.2 ≤ y.2.1)

theorem arrInv_foldl (base : Nat) (cap : Arr → Nat) (hcap : ∀ a, 1 ≤ cap a) :
    ∀ (ns : List Arr) (acc : List (Arr × Nat × Nat) × Nat), ArrInv base acc →
      ArrInv base (ns.foldl (fun (acc : List (Arr × Nat × Nat) × Nat) a =>
        (acc.1 ++ [(a, acc.2, cap a)], acc.2 + 8 * cap a)) acc)
  | [], _, h => h
  | a :: ns, acc, ⟨h1, h2, h3, h4⟩ => by
    apply arrInv_foldl base cap hcap ns
    show ArrInv base (acc.1 ++ [(a, acc.2, cap a)], acc.2 + 8 * cap a)
    have ha := hcap a
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · have := h3 x hx
        omega
      · simp only
        omega
    · rw [List.pairwise_append]
      refine ⟨h4, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      exact (h3 x hx).2.2.2

theorem wf_of (vs : List Var) (d : Nat) (ns : List Arr) (cap : Arr → Nat)
    (hcap : ∀ a, 1 ≤ cap a) :
    let acc := ns.foldl (fun (acc : List (Arr × Nat × Nat) × Nat) a =>
      (acc.1 ++ [(a, acc.2, cap a)], acc.2 + 8 * cap a)) ([], 8 * (vs.length + 3 * d))
    LayoutWF (Layout.mk ((vs.zip (List.range vs.length)).foldl (fun m x => m.insert x.1 x.2) ∅)
      vs.length (vs.length + 3 * d) (acc.1.foldl (fun m x => m.insert x.1 (x.2.1, x.2.2)) ∅)
      acc.1 acc.2) := by
  intro acc
  have hinv : ArrInv (8 * (vs.length + 3 * d)) acc :=
    arrInv_foldl _ cap hcap ns _ ⟨Nat.le_refl _, by omega, by simp, List.Pairwise.nil⟩
  obtain ⟨i1, _, i3, i4⟩ := hinv
  have hslot : ∀ (v : Var) (k : Nat), ((vs.zip (List.range vs.length)).foldl
      (fun m x => m.insert x.1 x.2) (∅ : Std.HashMap Var Nat))[v]? = some k → vs[k]? = some v := by
    intro v k h
    rcases foldl_insert_getElem? _ (fun _ _ => rfl) _ _ _ _ h with h | h
    · exact mem_zip_range h
    · simp at h
  have harr : ∀ (a : Arr) (o c : Nat), (acc.1.foldl (fun m x => m.insert x.1 (x.2.1, x.2.2))
      (∅ : Std.HashMap Arr (Nat × Nat)))[a]? = some (o, c) → (a, o, c) ∈ acc.1 := by
    intro a o c h
    rcases foldl_insert_getElem? _ (fun _ _ => rfl) _ _ _ _ h with h | h
    · exact h
    · simp at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v k h
    exact (List.getElem?_eq_some_iff.1 (hslot v k h)).1
  · intro v w k hv hw
    have := (hslot v k hv).symm.trans (hslot w k hw)
    simpa using this
  · exact Nat.le_add_right _ _
  · exact i1
  · intro a o c h
    exact i3 _ (harr a o c h)
  · intro a b oa ca ob cb ha hb hne
    have hx := harr a oa ca ha
    have hy := harr b ob cb hb
    have : (a, oa, ca) ≠ (b, ob, cb) := fun h => hne (Prod.mk.inj h).1
    exact pairwise_or i4 hx hy this

theorem layout_wf (s : Stmt) (caps : List (Arr × Nat)) : LayoutWF (layout s caps) := by
  unfold layout
  simp only
  exact wf_of _ _ _ _ (fun _ => Nat.le_max_left _ _)

theorem layout_nslots (s : Stmt) (caps : List (Arr × Nat)) :
    (layout s caps).nslots = (layout s caps).hidden + 3 * loopDepth s := rfl

end WasmProof
