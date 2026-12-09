import KemImpl.X25519.MulProof

/-!
# Field squaring against the specification

`fsq_correct`: run with `CT.run`, the fragment `fsq pfx dst a` maps an element whose limbs are
below `2^18` in magnitude to an element whose value is the square of its value modulo `p`,
with the limb bounds of `fmul_correct`. `fsq` computes each cross product `a_i a_j` (`i < j`)
once and doubles the sum with a left shift; the proof follows `fmul_correct`, with the
identity `sq_identity` in place of `mul_identity`.
-/

namespace KemImpl.X25519.Proofs
open CT KemImpl.X25519

theorem shl1_eq_add (x : Word) : x <<< 1 = x + x := by
  apply UInt64.toNat_inj.1
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_add, Nat.shiftLeft_eq]
  have : (1 : UInt64).toNat % 64 = 1 := rfl
  rw [this]
  omega

theorem sv_shl1 (x : Word) (h1 : -2^62 ≤ sv x) (h2 : sv x < 2^62) : sv (x <<< 1) = 2 * sv x := by
  rw [shl1_eq_add, sv_add _ _ (by omega) (by omega)]
  omega

theorem eval_shl (σ : State) (a b : Exp) : eval σ (a <<< b) = eval σ a <<< eval σ b := rfl

/-! ## The terms of a square -/

/-- The cross products `a_i a_{k-i}` with `i < k - i`, as `sqTerms` lists them. -/
def crossList (pfx a : String) (k : Nat) : List Exp :=
  limbs.filterMap fun i =>
    if i < k - i ∧ k - i < nLimbs then some (v (L pfx a i) * v (L pfx a (k - i))) else none

/-- The square `a_{k/2}²`, when `k` is even. -/
def diagList (pfx a : String) (k : Nat) : List Exp :=
  if k % 2 = 0 ∧ k / 2 < nLimbs then [v (L pfx a (k / 2)) * v (L pfx a (k / 2))] else []

theorem sqTerms_eq (pfx a : String) (k : Nat) :
    sqTerms pfx a k = match crossList pfx a k with
      | [] => sumE (diagList pfx a k)
      | _ => sumE ((sumE (crossList pfx a k) <<< 1) :: diagList pfx a k) := rfl

def crossI (A : Nat → Int) (k : Nat) : Int :=
  (limbs.filterMap fun i => if i < k - i ∧ k - i < nLimbs then some (A i * A (k - i)) else none).sum

def diagI (A : Nat → Int) (k : Nat) : Int :=
  if k % 2 = 0 ∧ k / 2 < nLimbs then A (k / 2) * A (k / 2) else 0

/-- `Σ_{i+j=k} A i · A j`, as `sqTerms` computes it. -/
def sqTI (A : Nat → Int) (k : Nat) : Int := 2 * crossI A k + diagI A k

/-- Limb `k` of the folded square, as `sqLimb` computes it. -/
def sqI (A : Nat → Int) (k : Nat) : Int :=
  if k + 1 < nLimbs then sqTI A k + 38 * sqTI A (k + nLimbs) else sqTI A k

theorem mem_cross (pfx a : String) (k : Nat) (e : Exp) (h : e ∈ crossList pfx a k) :
    ∃ i < 16, ∃ j < 16, e = v (L pfx a i) * v (L pfx a j) := by
  simp only [crossList, List.mem_filterMap, limbs, List.mem_range] at h
  obtain ⟨i, hi, he⟩ := h
  by_cases hc : i < k - i ∧ k - i < nLimbs
  · rw [ite_eq_left hc] at he
    exact ⟨i, hi, k - i, hc.2, (Option.some.inj he).symm⟩
  · rw [ite_eq_right hc] at he
    exact absurd he (by simp)

theorem mem_diag (pfx a : String) (k : Nat) (e : Exp) (h : e ∈ diagList pfx a k) :
    ∃ i < 16, e = v (L pfx a i) * v (L pfx a i) := by
  unfold diagList at h
  split at h
  · rename_i hc
    exact ⟨k / 2, hc.2, List.mem_singleton.1 h⟩
  · exact absurd h (List.not_mem_nil)

theorem sv_cross (σ : State) (pfx a : String) (k : Nat)
    (ha : ∀ j < 16, -2^18 < limbsI σ pfx a j ∧ limbsI σ pfx a j < 2^18) :
    sv (eval σ (sumE (crossList pfx a k))) = crossI (limbsI σ pfx a) k ∧
      -2^40 ≤ sv (eval σ (sumE (crossList pfx a k))) ∧
      sv (eval σ (sumE (crossList pfx a k))) ≤ 2^40 := by
  have hterm : ∀ e ∈ crossList pfx a k, -2^36 < sv (eval σ e) ∧ sv (eval σ e) < 2^36 := by
    intro e he
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_cross pfx a k e he
    rw [eval_mul, eval_v, eval_v, sv_mul18 _ _ (ha i hi) (ha j hj)]
    exact mul_bound _ _ (ha i hi) (ha j hj)
  have hlen : (crossList pfx a k).length ≤ 16 := by
    have := List.length_filterMap_le (fun i => if i < k - i ∧ k - i < nLimbs then
      some (v (L pfx a i) * v (L pfx a (k - i))) else none) limbs
    simp only [limbs, nLimbs, List.length_range] at this
    exact this
  obtain ⟨r1, r2, r3⟩ := sv_sumE σ _ hlen hterm
  refine ⟨?_, r2, r3⟩
  rw [r1, crossI, crossList, List.map_filterMap]
  congr 1
  apply filterMap_congr'
  intro i hi
  simp only [limbs, nLimbs, List.mem_range] at hi
  split
  · rename_i hc
    have hc' : k - i < 16 := hc.2
    simp only [Option.map_some, eval_mul]
    show some (sv (σ.get (L pfx a i) * σ.get (L pfx a (k - i)))) = _
    rw [sv_mul18 _ _ (ha i hi) (ha (k - i) hc')]
    rfl
  · rfl

theorem sv_diag (σ : State) (pfx a : String) (k : Nat)
    (ha : ∀ j < 16, -2^18 < limbsI σ pfx a j ∧ limbsI σ pfx a j < 2^18) :
    sv (eval σ (sumE (diagList pfx a k))) = diagI (limbsI σ pfx a) k ∧
      -2^36 < sv (eval σ (sumE (diagList pfx a k))) ∧
      sv (eval σ (sumE (diagList pfx a k))) < 2^36 := by
  unfold diagList diagI
  split
  · rename_i hc
    have hi : k / 2 < 16 := hc.2
    have e : eval σ (sumE [v (L pfx a (k / 2)) * v (L pfx a (k / 2))]) =
        σ.get (L pfx a (k / 2)) * σ.get (L pfx a (k / 2)) := rfl
    rw [e, sv_mul18 _ _ (ha _ hi) (ha _ hi)]
    exact ⟨rfl, mul_bound _ _ (ha _ hi) (ha _ hi)⟩
  · show sv 0 = 0 ∧ -2^36 < sv 0 ∧ sv 0 < 2^36
    decide

theorem sv_sqTerms (σ : State) (pfx a : String) (k : Nat)
    (ha : ∀ j < 16, -2^18 < limbsI σ pfx a j ∧ limbsI σ pfx a j < 2^18) :
    sv (eval σ (sqTerms pfx a k)) = sqTI (limbsI σ pfx a) k ∧
      -2^42 < sv (eval σ (sqTerms pfx a k)) ∧ sv (eval σ (sqTerms pfx a k)) < 2^42 := by
  obtain ⟨c1, c2, c3⟩ := sv_cross σ pfx a k ha
  obtain ⟨d1, d2, d3⟩ := sv_diag σ pfx a k ha
  rw [sqTerms_eq]
  unfold sqTI
  generalize hcl : crossList pfx a k = cl at c1 c2 c3
  generalize hdl : diagList pfx a k = dl at d1 d2 d3
  cases cl with
  | nil =>
    have h0 : crossI (limbsI σ pfx a) k = 0 := by
      rw [← c1]; show sv 0 = 0; decide
    simp only []
    rw [d1, h0]
    refine ⟨by omega, by omega, by omega⟩
  | cons c cs =>
    simp only []
    have hs : sv (eval σ (sumE (c :: cs) <<< 1)) = 2 * crossI (limbsI σ pfx a) k := by
      rw [eval_shl, show eval σ (1 : Exp) = 1 from rfl, sv_shl1 _ (by omega) (by omega), c1]
    -- `diagList` has at most one element
    have hd : dl = [] ∨ ∃ d, dl = [d] := by
      rw [← hdl]; unfold diagList; split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
    rcases hd with rfl | ⟨d, rfl⟩
    · have hd0 : diagI (limbsI σ pfx a) k = 0 := by rw [← d1]; show sv 0 = 0; decide
      have e : eval σ (sumE [sumE (c :: cs) <<< 1]) = eval σ (sumE (c :: cs) <<< 1) := rfl
      rw [e, hs, hd0]
      refine ⟨by omega, by omega, by omega⟩
    · have hd' : sv (eval σ d) = diagI (limbsI σ pfx a) k := d1
      have e : eval σ (sumE [sumE (c :: cs) <<< 1, d]) =
          eval σ (sumE (c :: cs) <<< 1) + eval σ d := rfl
      rw [e, sv_add _ _ (by omega) (by omega), hs, hd']
      refine ⟨rfl, by omega, by omega⟩

theorem sv_sqLimb (σ : State) (pfx a : String) (k : Nat)
    (ha : ∀ j < 16, -2^18 < limbsI σ pfx a j ∧ limbsI σ pfx a j < 2^18) :
    sv (eval σ (sqLimb pfx a k)) = sqI (limbsI σ pfx a) k ∧
      -2^48 < sv (eval σ (sqLimb pfx a k)) ∧ sv (eval σ (sqLimb pfx a k)) < 2^48 := by
  obtain ⟨p1, p2, p3⟩ := sv_sqTerms σ pfx a k ha
  obtain ⟨q1, q2, q3⟩ := sv_sqTerms σ pfx a (k + nLimbs) ha
  unfold sqLimb sqI
  split
  · have h38 : sv (eval σ (38 * sqTerms pfx a (k + nLimbs))) =
        38 * sv (eval σ (sqTerms pfx a (k + nLimbs))) := by
      rw [eval_mul]; exact sv_mul38 _ (by omega) (by omega)
    rw [eval_add, sv_add _ _ (by omega) (by omega), h38, p1, q1]
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  · rw [p1]; exact ⟨rfl, by omega, by omega⟩

/-- `eval` of a limb of the square reads only limbs of `a`. -/
theorem eval_sqTerms_congr (σ σ' : State) (pfx a : String) (k : Nat)
    (h : ∀ i < 16, σ'.get (L pfx a i) = σ.get (L pfx a i)) :
    eval σ' (sqTerms pfx a k) = eval σ (sqTerms pfx a k) := by
  have hc : ∀ e ∈ crossList pfx a k, eval σ' e = eval σ e := by
    intro e he
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_cross pfx a k e he
    show σ'.get (L pfx a i) * σ'.get (L pfx a j) = σ.get (L pfx a i) * σ.get (L pfx a j)
    rw [h i hi, h j hj]
  have hd : ∀ e ∈ diagList pfx a k, eval σ' e = eval σ e := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := mem_diag pfx a k e he
    show σ'.get (L pfx a i) * σ'.get (L pfx a i) = σ.get (L pfx a i) * σ.get (L pfx a i)
    rw [h i hi]
  rw [sqTerms_eq]
  split
  · exact eval_sumE_congr σ σ' _ hd
  · apply eval_sumE_congr σ σ'
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · rw [eval_shl, eval_shl, eval_sumE_congr σ σ' _ hc]; rfl
    · exact hd e he

/-! ## The algebra -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The folded square is the square minus a multiple of `2^256 - 38`. -/
theorem sq_identity (A : Nat → Int) :
    wsum (sqI A) 16 = wsum A 16 * wsum A 16 -
      (2 ^ 256 - 38) * wsum (fun k => sqTI A (k + 16)) 15 := by
  simp [wsum, sqI, sqTI, crossI, diagI, limbs, nLimbs, range16]
  grind

/-! ## `fsq` -/

/-- The names `fsq pfx dst a` needs apart. -/
structure SqNames (dst a : String) : Prop where
  ta : ∀ i < 16, ∀ j < 16, "t" ++ toString i ≠ a ++ toString j
  dt : ∀ i < 16, ∀ j < 16, dst ++ toString i ≠ "t" ++ toString j

theorem fsq_correct (pfx dst a : String) (hn : SqNames dst a) (σ : State)
    (ha : ∀ j < 16, -2^18 < sv (σ.get (L pfx a j)) ∧ sv (σ.get (L pfx a j)) < 2^18) :
    (fval (run (fsq pfx dst a) σ) pfx dst - fval σ pfx a * fval σ pfx a) % pInt = 0 ∧
    (∀ j, 1 ≤ j → j < 16 → 0 ≤ sv ((run (fsq pfx dst a) σ).get (L pfx dst j)) ∧
      sv ((run (fsq pfx dst a) σ).get (L pfx dst j)) < 65536) ∧
    -38 ≤ sv ((run (fsq pfx dst a) σ).get (L pfx dst 0)) ∧
    sv ((run (fsq pfx dst a) σ).get (L pfx dst 0)) < 65536 + 38 := by
  have hprod := run_assigns (L pfx "t") (sqLimb pfx a) σ
    (fun i hi j hj hij => L_ne pfx "t" i j hi hj hij)
    (by
      intro k _ σ' hσ'
      have hr : ∀ i < 16, σ'.get (L pfx a i) = σ.get (L pfx a i) := fun i hi =>
        hσ' (L pfx a i) (fun j' hj' h => hn.ta j' hj' i hi ((L_eq_L ..).1 h.symm))
      unfold sqLimb
      split
      · rw [eval_add, eval_add, eval_mul, eval_mul, eval_sqTerms_congr σ σ' pfx a k hr,
          eval_sqTerms_congr σ σ' pfx a (k + nLimbs) hr]
        rfl
      · exact eval_sqTerms_congr σ σ' pfx a k hr)
    16 (Nat.le_refl _)
  have hrun : run (fsq pfx dst a) σ =
      run (fcopy pfx dst "t") (run (carry pfx "t" "t") (run (carry pfx "t" "t")
        (run (block (limbs.map fun k => L pfx "t" k ::= sqLimb pfx a k)) σ))) := by
    rw [fsq, run_block_cons, run_block_cons, run_block_cons, run_block_single]
  rw [hrun]
  have hσ1 : run (block (limbs.map fun k => L pfx "t" k ::= sqLimb pfx a k)) σ =
      run (block ((List.range 16).map fun k => L pfx "t" k ::= sqLimb pfx a k)) σ := rfl
  rw [hσ1]
  generalize run (block ((List.range 16).map fun k => L pfx "t" k ::= sqLimb pfx a k)) σ = σ1
    at hprod
  obtain ⟨_, ht⟩ := hprod
  have hlimb : ∀ k < 16, sv (σ1.get (L pfx "t" k)) = sqI (limbsI σ pfx a) k ∧
      -2^48 < sv (σ1.get (L pfx "t" k)) ∧ sv (σ1.get (L pfx "t" k)) < 2^48 := by
    intro k hk
    rw [ht k hk]
    exact sv_sqLimb σ pfx a k ha
  have hv1 : fval σ1 pfx "t" = fval σ pfx a * fval σ pfx a -
      (2 ^ 256 - 38) * wsum (fun k => sqTI (limbsI σ pfx a) (k + 16)) 15 := by
    unfold fval
    rw [wsum_congr _ (sqI (limbsI σ pfx a)) 16 (fun k hk => (hlimb k hk).1)]
    exact sq_identity _
  obtain ⟨c1, c2, c3, c4⟩ := carry2_correct pfx "t" σ1
    (fun j hj => by have := hlimb j hj; omega)
  generalize run (carry pfx "t" "t") (run (carry pfx "t" "t") σ1) = σ3 at c1 c2 c3 c4
  obtain ⟨_, hcopy⟩ := run_assigns (L pfx dst) (fun i => v (L pfx "t" i)) σ3
    (fun i hi j hj hij => L_ne pfx dst i j hi hj hij)
    (fun k hk σ' hσ' => hσ' (L pfx "t" k)
      (fun j hj h => hn.dt j hj k hk ((L_eq_L ..).1 h.symm)))
    16 (Nat.le_refl _)
  have hσ4 : run (fcopy pfx dst "t") σ3 =
      run (block ((List.range 16).map fun k => L pfx dst k ::= v (L pfx "t" k))) σ3 := rfl
  rw [hσ4]
  generalize run (block ((List.range 16).map fun k => L pfx dst k ::= v (L pfx "t" k))) σ3 = σ4
    at hcopy
  have hget : ∀ k < 16, σ4.get (L pfx dst k) = σ3.get (L pfx "t" k) := fun k hk => hcopy k hk
  have hv4 : fval σ4 pfx dst = fval σ3 pfx "t" := by
    unfold fval
    exact wsum_congr _ _ 16 (fun k hk => by rw [hget k hk])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv4]
    generalize wsum (fun k => sqTI (limbsI σ pfx a) (k + 16)) 15 = D at hv1
    generalize fval σ pfx a * fval σ pfx a = P at hv1
    simp only [pInt] at c1 ⊢
    omega
  · intro j hj1 hj; rw [hget j hj]; exact c2 j hj1 hj
  · rw [hget 0 (by omega)]; exact c3
  · rw [hget 0 (by omega)]; exact c4

/-- The ladder's `AA = A²` satisfies the name conditions. -/
example : SqNames "AA" "A" := ⟨by decide, by decide⟩

end KemImpl.X25519.Proofs
