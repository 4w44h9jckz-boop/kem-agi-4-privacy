import KemImpl.X25519.Proofs

/-!
# Field multiplication against the specification

`fmul_correct`: run with `CT.run`, the fragment `fmul pfx dst a b` maps elements whose limbs are
below `2^53` (every operand the ladder passes has limbs below `2^53`) to an element with
reduced limbs whose value differs from the product of theirs by a multiple of `p`.
`fmulSmall_correct` does the same for `fmulSmall pfx dst a n`, the product with a constant
`n < 2^18`.

The proof has four parts: the operand shifts (`prepMul_get`); the products of the pairs of
`mulPairs`, each `a_i b_j` or `19 a_i b_j` (`SN_mul`); the identity
`A B = Σ S_k 2^(51 k) + p Q` (`mul_identity`, a polynomial identity in the ten limbs, checked
by `grind`); and the product limbs with their carry pass (`prodCarry_correct`).
-/

namespace KemImpl.X25519.Proofs
open CT KemImpl.X25519

/-- The temporaries of `fmul`, `fsq` and `fmulSmall`. -/
def tmps : List String := ["t", "u", "w", "z", "y"]

theorem nd_tmps : ∀ x ∈ tmps, ND x := by decide

theorem pr_shift (σ : State) (x y : Exp) (X Y : Nat) (hx : (eval σ x).toNat = X * 2 ^ 7)
    (hy : (eval σ y).toNat = Y * 2 ^ 6) :
    pr σ (x, y) = X * Y ∧ 2 ^ 13 ∣ (eval σ x).toNat * (eval σ y).toNat := by
  have e : X * 2 ^ 7 * (Y * 2 ^ 6) = X * Y * 2 ^ 13 := by
    rw [Nat.mul_mul_mul_comm]
  unfold pr
  simp only []
  rw [hx, hy, e]
  exact ⟨Nat.mul_div_cancel _ (by decide), ⟨X * Y, Nat.mul_comm _ _⟩⟩

theorem prod_lt (x y : Nat) (hx : x < 2 ^ 53) (hy : y < 2 ^ 53) : x * y < 2 ^ 106 := by
  have := Nat.mul_lt_mul'' hx hy
  simpa [← Nat.pow_add] using this

theorem toNat_shl_const (w k : Word) (n : Nat) (hk : k.toNat = n) (hn : n < 64) (X : Nat)
    (hX : w.toNat = X) (h : X * 2 ^ n < 2 ^ 64) : (w <<< k).toNat = X * 2 ^ n := by
  rw [toNat_shl _ _ (by omega) (by rw [hX, hk]; exact h), hX, hk]

/-! ## The operands -/

theorem zblock_eq (pfx : String) :
    block ([1, 2, 3, 4].map fun j => L pfx "z" j ::= 19 * v (L pfx "w" j)) =
      assigns (fun j => L pfx "z" (j + 1)) (fun j => 19 * v (L pfx "w" (j + 1))) 4 := rfl

theorem ne_tmp {x y : String} (hx : ND x) (hy : ND y) (h : x ≠ y) (pfx : String) (i j : Nat) :
    L pfx x i ≠ L pfx y j := L_ne_L hx hy h pfx i j

/-- What `prepMul` computes. -/
theorem prepMul_get (pfx a b : String) (ha : ND a) (hb : ND b) (hau : a ≠ "u") (hbu : b ≠ "u")
    (hbw : b ≠ "w") (σ : State) :
    (∀ i < 5, (run (prepMul pfx a b) σ).get (L pfx "u" i) = σ.get (L pfx a i) <<< 7) ∧
    (∀ j < 5, (run (prepMul pfx a b) σ).get (L pfx "w" j) = σ.get (L pfx b j) <<< 6) ∧
    (∀ j < 4, (run (prepMul pfx a b) σ).get (L pfx "z" (j + 1)) =
      (19 : Word) * (σ.get (L pfx b (j + 1)) <<< 6)) := by
  have nu : ND "u" := by decide
  have nw : ND "w" := by decide
  have nz : ND "z" := by decide
  rw [prepMul, CT.run_block_cons, CT.run_block_cons, run_block_single, limbs_assigns,
    limbs_assigns, zblock_eq]
  have hU := run_assigns (L pfx "u") (fun i => v (L pfx a i) <<< 7) 5
    ⟨fun i _ j _ hij e => hij ((L_inj ..).1 e), fun k _ j _ hm => by
      simp only [v_def, Exp.shl_def, Exp.ofNat_def, Exp.vars, List.append_nil,
        List.mem_singleton] at hm
      exact ne_tmp nu ha (Ne.symm hau) pfx j k hm⟩ σ
  generalize run (assigns (L pfx "u") (fun i => v (L pfx a i) <<< 7) 5) σ = σ1 at hU
  have hW := run_assigns (L pfx "w") (fun i => v (L pfx b i) <<< 6) 5
    ⟨fun i _ j _ hij e => hij ((L_inj ..).1 e), fun k _ j _ hm => by
      simp only [v_def, Exp.shl_def, Exp.ofNat_def, Exp.vars, List.append_nil,
        List.mem_singleton] at hm
      exact ne_tmp nw hb (Ne.symm hbw) pfx j k hm⟩ σ1
  generalize run (assigns (L pfx "w") (fun i => v (L pfx b i) <<< 6) 5) σ1 = σ2 at hW
  have hZ := run_assigns (fun j => L pfx "z" (j + 1)) (fun j => 19 * v (L pfx "w" (j + 1))) 4
    ⟨fun i _ j _ hij e => hij (by have := (L_inj ..).1 e; omega), fun k _ j _ hm => by
      simp only [v_def, Exp.vars, List.nil_append, List.mem_singleton] at hm
      exact ne_tmp nz nw (by decide) pfx _ _ hm⟩ σ2
  generalize run (assigns (fun j => L pfx "z" (j + 1)) (fun j => 19 * v (L pfx "w" (j + 1))) 4)
    σ2 = σ3 at hZ
  have bU : ∀ j < 5, σ1.get (L pfx b j) = σ.get (L pfx b j) := fun j _ =>
    hU.2.1 _ (fun i _ => ne_tmp nu hb (Ne.symm hbu) pfx i j)
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hZ.2.1 _ (fun i _ => ne_tmp nz nu (by decide) pfx _ _),
      hW.2.1 _ (fun i _ => ne_tmp nw nu (by decide) pfx _ _), hU.1 i hi]
    rfl
  · rw [hZ.2.1 _ (fun i _ => ne_tmp nz nw (by decide) pfx _ _), hW.1 j hj]
    show σ1.get (L pfx b j) <<< 6 = _
    rw [bU j hj]
  · rw [hZ.1 j hj]
    show (19 : Word) * σ2.get (L pfx "w" (j + 1)) = _
    rw [hW.1 (j + 1) (by omega)]
    show (19 : Word) * (σ1.get (L pfx b (j + 1)) <<< 6) = _
    rw [bU (j + 1) (by omega)]

/-! ## The algebra -/

/-- `S_k` of `a · b` from the limbs `A`, `B`. -/
def mulS (A B : Nat → Nat) (k : Nat) : Nat :=
  (limbs.map fun i => if i ≤ k then A i * B (k - i) else 19 * (A i * B (k + 5 - i))).sum

theorem mulS_eq (A B : Nat → Nat) :
    mulS A B 0 = A 0 * B 0 + 19 * (A 1 * B 4) + 19 * (A 2 * B 3) + 19 * (A 3 * B 2) +
      19 * (A 4 * B 1) ∧
    mulS A B 1 = A 0 * B 1 + A 1 * B 0 + 19 * (A 2 * B 4) + 19 * (A 3 * B 3) + 19 * (A 4 * B 2) ∧
    mulS A B 2 = A 0 * B 2 + A 1 * B 1 + A 2 * B 0 + 19 * (A 3 * B 4) + 19 * (A 4 * B 3) ∧
    mulS A B 3 = A 0 * B 3 + A 1 * B 2 + A 2 * B 1 + A 3 * B 0 + 19 * (A 4 * B 4) ∧
    mulS A B 4 = A 0 * B 4 + A 1 * B 3 + A 2 * B 2 + A 3 * B 1 + A 4 * B 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [mulS, limbs, nLimbs, List.range_succ] <;> omega

/-- `A B = Σ S_k 2^(51 k) + p Q`: the products `a_i b_j` with `i + j = k + 5` have weight
`2^255 · 2^(51 k)`, and `S_k` counts them with `19 = 2^255 - p`. -/
theorem mul_identity (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    (a0 + 2^51*a1 + 2^102*a2 + 2^153*a3 + 2^204*a4) * (b0 + 2^51*b1 + 2^102*b2 + 2^153*b3 + 2^204*b4) =
    (a0*b0 + 19*(a1*b4) + 19*(a2*b3) + 19*(a3*b2) + 19*(a4*b1)) +
    2^51 * (a0*b1 + a1*b0 + 19*(a2*b4) + 19*(a3*b3) + 19*(a4*b2)) +
    2^102 * (a0*b2 + a1*b1 + a2*b0 + 19*(a3*b4) + 19*(a4*b3)) +
    2^153 * (a0*b3 + a1*b2 + a2*b1 + a3*b0 + 19*(a4*b4)) +
    2^204 * (a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0) +
    (2^255 - 19) * ((a1*b4 + a2*b3 + a3*b2 + a4*b1) + 2^51 * (a2*b4 + a3*b3 + a4*b2) +
      2^102 * (a3*b4 + a4*b3) + 2^153 * (a4*b4)) := by
  grind

/-! ## `fmul` -/

theorem ite_pair_vars (c : Prop) [Decidable c] (x y : Var) (z : Var) :
    z ∈ (if c then v x else v y).vars → z = x ∨ z = y := by
  split <;> simp only [v_def, Exp.vars, List.mem_singleton] <;> intro h <;> simp [h]

/-- Run with `CT.run`, `fmul pfx dst a b` multiplies modulo `p`: from limbs below `2^53` it
leaves reduced limbs whose value differs from the product by a multiple of `p`. -/
theorem fmul_correct (pfx dst a b : String)
    (hn : ND dst ∧ ND a ∧ ND b ∧ a ∉ tmps ∧ b ∉ tmps ∧ dst ∉ tmps) (σ : State)
    (ha : ∀ j < 5, lv σ pfx a j < 2 ^ 53) (hb : ∀ j < 5, lv σ pfx b j < 2 ^ 53) :
    ∃ Q, fval (run (fmul pfx dst a b) σ) pfx dst + KemSpec.X25519.p * Q =
      fval σ pfx a * fval σ pfx b ∧
    (∀ j, 1 ≤ j → j < 5 → lv (run (fmul pfx dst a b) σ) pfx dst j < 2 ^ 51) ∧
    lv (run (fmul pfx dst a b) σ) pfx dst 0 < 2 ^ 51 + 2 ^ 17 := by
  obtain ⟨hd, ha', hb', hat, hbt, hdt⟩ := hn
  simp only [tmps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hat hbt hdt
  have nt : ND "t" := by decide
  have nu : ND "u" := by decide
  have nw : ND "w" := by decide
  have nz : ND "z" := by decide
  have hrun : run (fmul pfx dst a b) σ = run (fcopy pfx dst "t")
      (run (prodCarry pfx (mulPairs pfx)) (run (prepMul pfx a b) σ)) := by
    rw [fmul, CT.run_block_cons, CT.run_block_cons, run_block_single]
  rw [hrun]
  obtain ⟨hu, hw, hz⟩ := prepMul_get pfx a b ha' hb' hat.2.1 hbt.2.1 hbt.2.2.1 σ
  generalize run (prepMul pfx a b) σ = σ1 at hu hw hz
  have hu' : ∀ i < 5, lv σ1 pfx "u" i = lv σ pfx a i * 2 ^ 7 := by
    intro i hi; unfold lv; rw [hu i hi]
    exact toNat_shl_const _ _ 7 rfl (by decide) (lv σ pfx a i) rfl (by have := ha i hi; omega)
  have hw' : ∀ j < 5, lv σ1 pfx "w" j = lv σ pfx b j * 2 ^ 6 := by
    intro j hj; unfold lv; rw [hw j hj]
    exact toNat_shl_const _ _ 6 rfl (by decide) (lv σ pfx b j) rfl (by have := hb j hj; omega)
  have hz' : ∀ j < 4, lv σ1 pfx "z" (j + 1) = (19 * lv σ pfx b (j + 1)) * 2 ^ 6 := by
    intro j hj; unfold lv; rw [hz j hj]
    have hb1 := hb (j + 1) (by omega)
    have e := toNat_shl_const (σ.get (L pfx b (j + 1))) 6 6 rfl (by decide) (lv σ pfx b (j + 1))
      rfl (by omega)
    rw [toNat_mul_of_lt _ _ (by rw [e]; show 19 * _ < _; omega), e]
    show 19 * (lv σ pfx b (j + 1) * 2 ^ 6) = _
    rw [Nat.mul_assoc]; rfl
  have hsec : ∀ k < 5, ∀ i < 5,
      (eval σ1 (if i ≤ k then v (L pfx "w" (k - i)) else v (L pfx "z" (k + 5 - i)))).toNat =
        (if i ≤ k then lv σ pfx b (k - i) else 19 * lv σ pfx b (k + 5 - i)) * 2 ^ 6 := by
    intro k hk i hi
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceIte]; exact hw' (k - i) (by omega)
    · simp only [hik, ↓reduceIte]
      have e : k + 5 - i = (k + 4 - i) + 1 := by omega
      rw [e]; exact hz' (k + 4 - i) (by omega)
  have hpair : ∀ k < 5, ∀ i < 5,
      pr σ1 (v (L pfx "u" i), if i ≤ k then v (L pfx "w" (k - i)) else v (L pfx "z" (k + 5 - i))) =
        lv σ pfx a i * (if i ≤ k then lv σ pfx b (k - i) else 19 * lv σ pfx b (k + 5 - i)) ∧
      2 ^ 13 ∣ (eval σ1 (v (L pfx "u" i))).toNat *
        (eval σ1 (if i ≤ k then v (L pfx "w" (k - i)) else v (L pfx "z" (k + 5 - i)))).toNat :=
    fun k hk i hi => pr_shift σ1 _ _ _ _ (hu' i hi) (hsec k hk i hi)
  have hS : ∀ k < 5, SN σ1 (mulPairs pfx) k = mulS (lv σ pfx a) (lv σ pfx b) k := by
    intro k hk
    unfold SN mulPairs mulS
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi5 : i < 5 := List.mem_range.1 hi
    rw [Function.comp_apply, (hpair k hk i hi5).1]
    by_cases hik : i ≤ k <;> simp only [hik, ↓reduceIte, Nat.mul_left_comm]
  have hp : ∀ i < 5, ∀ j < 5, lv σ pfx a i * lv σ pfx b j < 2 ^ 106 :=
    fun i hi j hj => prod_lt _ _ (ha i hi) (hb j hj)
  obtain ⟨m0, m1, m2, m3, m4⟩ := mulS_eq (lv σ pfx a) (lv σ pfx b)
  have hok : ProdOK pfx σ1 (mulPairs pfx) := by
    refine ⟨fun k _ => by simp [mulPairs, limbs, nLimbs], fun k hk t ht => ?_, fun k hk => ?_, ?_,
      fun k _ t ht y hy j => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      exact (hpair k hk i (List.mem_range.1 hi)).2
    · rw [hS k (by omega)]
      have := hp 0 (by omega) 0 (by omega); have := hp 0 (by omega) 1 (by omega)
      have := hp 0 (by omega) 2 (by omega); have := hp 0 (by omega) 3 (by omega)
      have := hp 1 (by omega) 0 (by omega); have := hp 1 (by omega) 1 (by omega)
      have := hp 1 (by omega) 2 (by omega); have := hp 1 (by omega) 3 (by omega)
      have := hp 1 (by omega) 4 (by omega); have := hp 2 (by omega) 0 (by omega)
      have := hp 2 (by omega) 1 (by omega); have := hp 2 (by omega) 2 (by omega)
      have := hp 2 (by omega) 3 (by omega); have := hp 2 (by omega) 4 (by omega)
      have := hp 3 (by omega) 0 (by omega); have := hp 3 (by omega) 2 (by omega)
      have := hp 3 (by omega) 3 (by omega); have := hp 3 (by omega) 4 (by omega)
      have := hp 4 (by omega) 1 (by omega); have := hp 4 (by omega) 2 (by omega)
      have := hp 4 (by omega) 3 (by omega); have := hp 4 (by omega) 4 (by omega)
      have := hp 3 (by omega) 1 (by omega); have := hp 4 (by omega) 0 (by omega)
      have := hp 0 (by omega) 4 (by omega)
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> omega
    · rw [hS 4 (by omega), m4]
      have := hp 0 (by omega) 4 (by omega); have := hp 1 (by omega) 3 (by omega)
      have := hp 2 (by omega) 2 (by omega); have := hp 3 (by omega) 1 (by omega)
      have := hp 4 (by omega) 0 (by omega)
      omega
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 ht
      simp only [List.mem_append, v_def, Exp.vars, List.mem_singleton] at hy
      rcases hy with rfl | hy
      · exact ne_tmp nu nt (by decide) pfx _ _
      · rcases ite_pair_vars _ _ _ _ hy with rfl | rfl
        · exact ne_tmp nw nt (by decide) pfx _ _
        · exact ne_tmp nz nt (by decide) pfx _ _
  obtain ⟨Q, hQ, hr, hr0⟩ := prodCarry_correct pfx (mulPairs pfx) σ1 hok
  generalize run (prodCarry pfx (mulPairs pfx)) σ1 = σ2 at hQ hr hr0
  have hc := fcopy_get pfx dst "t" hd nt σ2
  have hv : fval (run (fcopy pfx dst "t") σ2) pfx dst = fval σ2 pfx "t" :=
    fval_congr σ2 _ pfx "t" dst hc
  have hid := mul_identity (lv σ pfx a 0) (lv σ pfx a 1) (lv σ pfx a 2) (lv σ pfx a 3)
    (lv σ pfx a 4) (lv σ pfx b 0) (lv σ pfx b 1) (lv σ pfx b 2) (lv σ pfx b 3) (lv σ pfx b 4)
  change fval σ pfx a * fval σ pfx b = _ at hid
  rw [hS 0 (by omega), hS 1 (by omega), hS 2 (by omega), hS 3 (by omega), hS 4 (by omega),
    m0, m1, m2, m3, m4] at hQ
  refine ⟨Q + ((lv σ pfx a 1 * lv σ pfx b 4 + lv σ pfx a 2 * lv σ pfx b 3 +
      lv σ pfx a 3 * lv σ pfx b 2 + lv σ pfx a 4 * lv σ pfx b 1) +
      2 ^ 51 * (lv σ pfx a 2 * lv σ pfx b 4 + lv σ pfx a 3 * lv σ pfx b 3 +
        lv σ pfx a 4 * lv σ pfx b 2) +
      2 ^ 102 * (lv σ pfx a 3 * lv σ pfx b 4 + lv σ pfx a 4 * lv σ pfx b 3) +
      2 ^ 153 * (lv σ pfx a 4 * lv σ pfx b 4)), ?_, fun j h1 h2 => ?_, ?_⟩
  · rw [hv, hid, p_eq, Nat.mul_add]
    rw [p_eq] at hQ
    omega
  · unfold lv; rw [hc j h2]; exact hr j h1 h2
  · unfold lv; rw [hc 0 (by omega)]; exact hr0

/-! ## `fmulSmall` -/

theorem small_identity (a0 a1 a2 a3 a4 n : Nat) :
    n * (a0 + 2^51*a1 + 2^102*a2 + 2^153*a3 + 2^204*a4) =
      a0 * n + 2^51 * (a1 * n) + 2^102 * (a2 * n) + 2^153 * (a3 * n) + 2^204 * (a4 * n) := by
  grind

/-- Run with `CT.run`, `fmulSmall pfx dst a n` multiplies by the constant `n < 2^18` modulo
`p`: from limbs below `2^53` it leaves reduced limbs whose value differs from `n` times the value
of `a` by a multiple of `p`. -/
theorem fmulSmall_correct (pfx dst a : String) (hn : ND dst ∧ ND a ∧ a ∉ tmps ∧ dst ∉ tmps)
    (n : Word) (hn18 : n.toNat < 2 ^ 18) (σ : State) (ha : ∀ j < 5, lv σ pfx a j < 2 ^ 53) :
    ∃ Q, fval (run (fmulSmall pfx dst a n) σ) pfx dst + KemSpec.X25519.p * Q =
      n.toNat * fval σ pfx a ∧
    (∀ j, 1 ≤ j → j < 5 → lv (run (fmulSmall pfx dst a n) σ) pfx dst j < 2 ^ 51) ∧
    lv (run (fmulSmall pfx dst a n) σ) pfx dst 0 < 2 ^ 51 + 2 ^ 17 := by
  obtain ⟨hd, ha', hat, hdt⟩ := hn
  simp only [tmps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hat hdt
  have nt : ND "t" := by decide
  have nu : ND "u" := by decide
  have hrun : run (fmulSmall pfx dst a n) σ = run (fcopy pfx dst "t")
      (run (prodCarry pfx (smallPairs pfx n))
        (run (assigns (L pfx "u") (fun i => v (L pfx a i) <<< 7) 5) σ)) := by
    rw [fmulSmall, CT.run_block_cons, CT.run_block_cons, run_block_single, limbs_assigns]
  rw [hrun]
  have hU := run_assigns (L pfx "u") (fun i => v (L pfx a i) <<< 7) 5
    ⟨fun i _ j _ hij e => hij ((L_inj ..).1 e), fun k _ j _ hm => by
      simp only [v_def, Exp.shl_def, Exp.ofNat_def, Exp.vars, List.append_nil,
        List.mem_singleton] at hm
      exact ne_tmp nu ha' (Ne.symm hat.2.1) pfx j k hm⟩ σ
  generalize run (assigns (L pfx "u") (fun i => v (L pfx a i) <<< 7) 5) σ = σ1 at hU
  have hu' : ∀ i < 5, lv σ1 pfx "u" i = lv σ pfx a i * 2 ^ 7 := by
    intro i hi; unfold lv; rw [hU.1 i hi]
    exact toNat_shl_const _ _ 7 rfl (by decide) (lv σ pfx a i) rfl (by have := ha i hi; omega)
  have hc6 : (eval σ1 (.const (n <<< 6))).toNat = n.toNat * 2 ^ 6 :=
    toNat_shl_const n 6 6 rfl (by decide) n.toNat rfl (by omega)
  have hS : ∀ k < 5, SN σ1 (smallPairs pfx n) k = lv σ pfx a k * n.toNat := by
    intro k hk
    unfold SN smallPairs
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact (pr_shift σ1 (v (L pfx "u" k)) _ _ _ (hu' k hk) hc6).1
  have hp : ∀ k < 5, lv σ pfx a k * n.toNat < 2 ^ 71 := by
    intro k hk
    have := Nat.mul_lt_mul'' (ha k hk) hn18
    simpa [← Nat.pow_add] using this
  have hok : ProdOK pfx σ1 (smallPairs pfx n) := by
    refine ⟨fun k _ => by simp [smallPairs], fun k hk t ht => ?_, fun k hk => ?_, ?_,
      fun k _ t ht y hy j => ?_⟩
    · simp only [smallPairs, List.mem_singleton] at ht
      subst ht
      exact (pr_shift σ1 (v (L pfx "u" k)) _ _ _ (hu' k hk) hc6).2
    · rw [hS k (by omega)]; have := hp k (by omega); omega
    · rw [hS 4 (by omega)]; have := hp 4 (by omega); omega
    · simp only [smallPairs, List.mem_singleton] at ht
      subst ht
      simp only [List.mem_append, v_def, Exp.vars, List.mem_singleton, List.not_mem_nil,
        or_false] at hy
      subst hy
      exact ne_tmp nu nt (by decide) pfx _ _
  obtain ⟨Q, hQ, hr, hr0⟩ := prodCarry_correct pfx (smallPairs pfx n) σ1 hok
  generalize run (prodCarry pfx (smallPairs pfx n)) σ1 = σ2 at hQ hr hr0
  have hc := fcopy_get pfx dst "t" hd nt σ2
  have hv : fval (run (fcopy pfx dst "t") σ2) pfx dst = fval σ2 pfx "t" :=
    fval_congr σ2 _ pfx "t" dst hc
  have hid := small_identity (lv σ pfx a 0) (lv σ pfx a 1) (lv σ pfx a 2) (lv σ pfx a 3)
    (lv σ pfx a 4) n.toNat
  change n.toNat * fval σ pfx a = _ at hid
  rw [hS 0 (by omega), hS 1 (by omega), hS 2 (by omega), hS 3 (by omega), hS 4 (by omega)] at hQ
  refine ⟨Q, ?_, fun j h1 h2 => ?_, ?_⟩
  · rw [hv, hid]; exact hQ
  · unfold lv; rw [hc j h2]; exact hr j h1 h2
  · unfold lv; rw [hc 0 (by omega)]; exact hr0

end KemImpl.X25519.Proofs
