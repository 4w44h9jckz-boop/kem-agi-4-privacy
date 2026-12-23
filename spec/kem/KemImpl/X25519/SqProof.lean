import KemImpl.X25519.MulProof

/-!
# Field squaring against the specification

`fsq_correct`: run with `CT.run`, the fragment `fsq pfx dst a` maps an element whose limbs are
below `2^53` to an element with reduced limbs whose value differs from the square of its value
by a multiple of `p`. `fsq` takes each cross product `a_i a_j` (`i < j`) once, with the doubled
operand `y_i = 2 a_i · 2^7`; the proof follows `fmul_correct`, with `sq_identity` in place of
`mul_identity`.
-/

namespace KemImpl.X25519.Proofs
open CT KemImpl.X25519

theorem pr_shift2 (σ : State) (x y : Exp) (X Y c d : Nat) (hx : (eval σ x).toNat = c * X * 2 ^ 7)
    (hy : (eval σ y).toNat = d * Y * 2 ^ 6) :
    pr σ (x, y) = c * d * (X * Y) ∧ 2 ^ 13 ∣ (eval σ x).toNat * (eval σ y).toNat := by
  obtain ⟨h1, h2⟩ := pr_shift σ x y (c * X) (d * Y) hx hy
  exact ⟨by rw [h1, Nat.mul_mul_mul_comm], h2⟩

/-- The operand pairs of each `S_k` of a square. -/
theorem sqPairs_eq (pfx : String) :
    sqPairs pfx 0 = [(v (L pfx "u" 0), v (L pfx "w" 0)), (v (L pfx "y" 1), v (L pfx "z" 4)),
      (v (L pfx "y" 2), v (L pfx "z" 3))] ∧
    sqPairs pfx 1 = [(v (L pfx "y" 0), v (L pfx "w" 1)), (v (L pfx "y" 2), v (L pfx "z" 4)),
      (v (L pfx "u" 3), v (L pfx "z" 3))] ∧
    sqPairs pfx 2 = [(v (L pfx "y" 0), v (L pfx "w" 2)), (v (L pfx "u" 1), v (L pfx "w" 1)),
      (v (L pfx "y" 3), v (L pfx "z" 4))] ∧
    sqPairs pfx 3 = [(v (L pfx "y" 0), v (L pfx "w" 3)), (v (L pfx "y" 1), v (L pfx "w" 2)),
      (v (L pfx "u" 4), v (L pfx "z" 4))] ∧
    sqPairs pfx 4 = [(v (L pfx "y" 0), v (L pfx "w" 4)), (v (L pfx "y" 1), v (L pfx "w" 3)),
      (v (L pfx "u" 2), v (L pfx "w" 2))] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem yblock_eq (pfx a : String) :
    block ([0, 1, 2, 3].map fun i => L pfx "y" i ::= v (L pfx a i) <<< 8) =
      assigns (L pfx "y") (fun i => v (L pfx a i) <<< 8) 4 := rfl

theorem z34block_eq (pfx : String) :
    block ([3, 4].map fun j => L pfx "z" j ::= 19 * v (L pfx "w" j)) =
      assigns (fun j => L pfx "z" (j + 3)) (fun j => 19 * v (L pfx "w" (j + 3))) 2 := rfl

/-- What `prepSq` computes. -/
theorem prepSq_get (pfx a : String) (ha : ND a) (hau : a ≠ "u") (hay : a ≠ "y") (haw : a ≠ "w")
    (σ : State) :
    (∀ i < 5, (run (prepSq pfx a) σ).get (L pfx "u" i) = σ.get (L pfx a i) <<< 7) ∧
    (∀ i < 4, (run (prepSq pfx a) σ).get (L pfx "y" i) = σ.get (L pfx a i) <<< 8) ∧
    (∀ j < 5, (run (prepSq pfx a) σ).get (L pfx "w" j) = σ.get (L pfx a j) <<< 6) ∧
    (∀ j < 2, (run (prepSq pfx a) σ).get (L pfx "z" (j + 3)) =
      (19 : Word) * (σ.get (L pfx a (j + 3)) <<< 6)) := by
  have nu : ND "u" := by decide
  have ny : ND "y" := by decide
  have nw : ND "w" := by decide
  have nz : ND "z" := by decide
  rw [prepSq, CT.run_block_cons, CT.run_block_cons, CT.run_block_cons, run_block_single,
    limbs_assigns, yblock_eq, limbs_assigns, z34block_eq]
  have hU := run_assigns (L pfx "u") (fun i => v (L pfx a i) <<< 7) 5
    ⟨fun i _ j _ hij e => hij ((L_inj ..).1 e), fun k _ j _ hm => by
      simp only [v_def, Exp.shl_def, Exp.ofNat_def, Exp.vars, List.append_nil,
        List.mem_singleton] at hm
      exact ne_tmp nu ha (Ne.symm hau) pfx j k hm⟩ σ
  generalize run (assigns (L pfx "u") (fun i => v (L pfx a i) <<< 7) 5) σ = σ1 at hU
  have hY := run_assigns (L pfx "y") (fun i => v (L pfx a i) <<< 8) 4
    ⟨fun i _ j _ hij e => hij ((L_inj ..).1 e), fun k _ j _ hm => by
      simp only [v_def, Exp.shl_def, Exp.ofNat_def, Exp.vars, List.append_nil,
        List.mem_singleton] at hm
      exact ne_tmp ny ha (Ne.symm hay) pfx j k hm⟩ σ1
  generalize run (assigns (L pfx "y") (fun i => v (L pfx a i) <<< 8) 4) σ1 = σ2 at hY
  have hW := run_assigns (L pfx "w") (fun i => v (L pfx a i) <<< 6) 5
    ⟨fun i _ j _ hij e => hij ((L_inj ..).1 e), fun k _ j _ hm => by
      simp only [v_def, Exp.shl_def, Exp.ofNat_def, Exp.vars, List.append_nil,
        List.mem_singleton] at hm
      exact ne_tmp nw ha (Ne.symm haw) pfx j k hm⟩ σ2
  generalize run (assigns (L pfx "w") (fun i => v (L pfx a i) <<< 6) 5) σ2 = σ3 at hW
  have hZ := run_assigns (fun j => L pfx "z" (j + 3)) (fun j => 19 * v (L pfx "w" (j + 3))) 2
    ⟨fun i _ j _ hij e => hij (by have := (L_inj ..).1 e; omega), fun k _ j _ hm => by
      simp only [v_def, Exp.vars, List.nil_append, List.mem_singleton] at hm
      exact ne_tmp nz nw (by decide) pfx _ _ hm⟩ σ3
  generalize run (assigns (fun j => L pfx "z" (j + 3)) (fun j => 19 * v (L pfx "w" (j + 3))) 2)
    σ3 = σ4 at hZ
  have a1 : ∀ j, σ1.get (L pfx a j) = σ.get (L pfx a j) := fun j =>
    hU.2.1 _ (fun i _ => ne_tmp nu ha (Ne.symm hau) pfx i j)
  have a2 : ∀ j, σ2.get (L pfx a j) = σ.get (L pfx a j) := fun j => by
    rw [hY.2.1 _ (fun i _ => ne_tmp ny ha (Ne.symm hay) pfx i j), a1]
  have a3 : ∀ j, σ3.get (L pfx a j) = σ.get (L pfx a j) := fun j => by
    rw [hW.2.1 _ (fun i _ => ne_tmp nw ha (Ne.symm haw) pfx i j), a2]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hZ.2.1 _ (fun i _ => ne_tmp nz nu (by decide) pfx _ _),
      hW.2.1 _ (fun i _ => ne_tmp nw nu (by decide) pfx _ _),
      hY.2.1 _ (fun i _ => ne_tmp ny nu (by decide) pfx _ _), hU.1 i hi]
    rfl
  · rw [hZ.2.1 _ (fun i _ => ne_tmp nz ny (by decide) pfx _ _),
      hW.2.1 _ (fun i _ => ne_tmp nw ny (by decide) pfx _ _), hY.1 i hi]
    show σ1.get (L pfx a i) <<< 8 = _
    rw [a1]
  · rw [hZ.2.1 _ (fun i _ => ne_tmp nz nw (by decide) pfx _ _), hW.1 j hj]
    show σ2.get (L pfx a j) <<< 6 = _
    rw [a2]
  · rw [hZ.1 j hj]
    show (19 : Word) * σ3.get (L pfx "w" (j + 3)) = _
    rw [hW.1 (j + 3) (by omega)]
    show (19 : Word) * (σ2.get (L pfx a (j + 3)) <<< 6) = _
    rw [a2]

/-- `A² = Σ S_k 2^(51 k) + p Q` for the sums `S_k` of `sqPairs`. -/
theorem sq_identity (a0 a1 a2 a3 a4 : Nat) :
    (a0 + 2^51*a1 + 2^102*a2 + 2^153*a3 + 2^204*a4) * (a0 + 2^51*a1 + 2^102*a2 + 2^153*a3 + 2^204*a4) =
    (a0*a0 + 38*(a1*a4) + 38*(a2*a3)) +
    2^51 * (2*(a0*a1) + 38*(a2*a4) + 19*(a3*a3)) +
    2^102 * (2*(a0*a2) + a1*a1 + 38*(a3*a4)) +
    2^153 * (2*(a0*a3) + 2*(a1*a2) + 19*(a4*a4)) +
    2^204 * (2*(a0*a4) + 2*(a1*a3) + a2*a2) +
    (2^255 - 19) * ((2*(a1*a4) + 2*(a2*a3)) + 2^51 * (2*(a2*a4) + a3*a3) +
      2^102 * (2*(a3*a4)) + 2^153 * (a4*a4)) := by
  grind

/-- Run with `CT.run`, `fsq pfx dst a` squares modulo `p`: from limbs below `2^53` it leaves
reduced limbs whose value differs from the square by a multiple of `p`. -/
theorem fsq_correct (pfx dst a : String) (hn : ND dst ∧ ND a ∧ a ∉ tmps ∧ dst ∉ tmps)
    (σ : State) (ha : ∀ j < 5, lv σ pfx a j < 2 ^ 53) :
    ∃ Q, fval (run (fsq pfx dst a) σ) pfx dst + KemSpec.X25519.p * Q =
      fval σ pfx a * fval σ pfx a ∧
    (∀ j, 1 ≤ j → j < 5 → lv (run (fsq pfx dst a) σ) pfx dst j < 2 ^ 51) ∧
    lv (run (fsq pfx dst a) σ) pfx dst 0 < 2 ^ 51 + 2 ^ 17 := by
  obtain ⟨hd, ha', hat, hdt⟩ := hn
  simp only [tmps, List.mem_cons, List.not_mem_nil, or_false, not_or] at hat hdt
  have nt : ND "t" := by decide
  have nu : ND "u" := by decide
  have ny : ND "y" := by decide
  have nw : ND "w" := by decide
  have nz : ND "z" := by decide
  have hrun : run (fsq pfx dst a) σ = run (fcopy pfx dst "t")
      (run (prodCarry pfx (sqPairs pfx)) (run (prepSq pfx a) σ)) := by
    rw [fsq, CT.run_block_cons, CT.run_block_cons, run_block_single]
  rw [hrun]
  obtain ⟨hu, hy, hw, hz⟩ := prepSq_get pfx a ha' hat.2.1 hat.2.2.2.2 hat.2.2.1 σ
  generalize run (prepSq pfx a) σ = σ1 at hu hy hw hz
  -- the operands as numbers
  have hu' : ∀ i < 5, (eval σ1 (v (L pfx "u" i))).toNat = 1 * lv σ pfx a i * 2 ^ 7 := by
    intro i hi; rw [eval_v, hu i hi, Nat.one_mul]
    exact toNat_shl_const _ _ 7 rfl (by decide) (lv σ pfx a i) rfl (by have := ha i hi; omega)
  have hy' : ∀ i < 4, (eval σ1 (v (L pfx "y" i))).toNat = 2 * lv σ pfx a i * 2 ^ 7 := by
    intro i hi; rw [eval_v, hy i hi]
    rw [toNat_shl_const _ _ 8 rfl (by decide) (lv σ pfx a i) rfl
      (by have := ha i (by omega); omega)]
    omega
  have hw' : ∀ j < 5, (eval σ1 (v (L pfx "w" j))).toNat = 1 * lv σ pfx a j * 2 ^ 6 := by
    intro j hj; rw [eval_v, hw j hj, Nat.one_mul]
    exact toNat_shl_const _ _ 6 rfl (by decide) (lv σ pfx a j) rfl (by have := ha j hj; omega)
  have hz' : ∀ j < 2, (eval σ1 (v (L pfx "z" (j + 3)))).toNat =
      19 * lv σ pfx a (j + 3) * 2 ^ 6 := by
    intro j hj; rw [eval_v, hz j hj]
    have hb1 := ha (j + 3) (by omega)
    have e := toNat_shl_const (σ.get (L pfx a (j + 3))) 6 6 rfl (by decide) (lv σ pfx a (j + 3))
      rfl (by omega)
    rw [toNat_mul_of_lt _ _ (by rw [e]; show 19 * _ < _; omega), e]
    show 19 * (lv σ pfx a (j + 3) * 2 ^ 6) = _
    rw [Nat.mul_assoc]
  have hz3 := hz' 0 (by omega)
  have hz4 := hz' 1 (by omega)
  simp only [Nat.zero_add, show 1 + 3 = 4 from rfl] at hz3 hz4
  obtain ⟨q0, q1, q2, q3, q4⟩ := sqPairs_eq pfx
  -- the sums
  have p00 := pr_shift2 σ1 _ _ _ _ _ _ (hu' 0 (by omega)) (hw' 0 (by omega))
  have p14 := pr_shift2 σ1 _ _ _ _ _ _ (hy' 1 (by omega)) hz4
  have p23 := pr_shift2 σ1 _ _ _ _ _ _ (hy' 2 (by omega)) hz3
  have p01 := pr_shift2 σ1 _ _ _ _ _ _ (hy' 0 (by omega)) (hw' 1 (by omega))
  have p24 := pr_shift2 σ1 _ _ _ _ _ _ (hy' 2 (by omega)) hz4
  have p33 := pr_shift2 σ1 _ _ _ _ _ _ (hu' 3 (by omega)) hz3
  have p02 := pr_shift2 σ1 _ _ _ _ _ _ (hy' 0 (by omega)) (hw' 2 (by omega))
  have p11 := pr_shift2 σ1 _ _ _ _ _ _ (hu' 1 (by omega)) (hw' 1 (by omega))
  have p34 := pr_shift2 σ1 _ _ _ _ _ _ (hy' 3 (by omega)) hz4
  have p03 := pr_shift2 σ1 _ _ _ _ _ _ (hy' 0 (by omega)) (hw' 3 (by omega))
  have p12 := pr_shift2 σ1 _ _ _ _ _ _ (hy' 1 (by omega)) (hw' 2 (by omega))
  have p44 := pr_shift2 σ1 _ _ _ _ _ _ (hu' 4 (by omega)) hz4
  have p04 := pr_shift2 σ1 _ _ _ _ _ _ (hy' 0 (by omega)) (hw' 4 (by omega))
  have p13 := pr_shift2 σ1 _ _ _ _ _ _ (hy' 1 (by omega)) (hw' 3 (by omega))
  have p22 := pr_shift2 σ1 _ _ _ _ _ _ (hu' 2 (by omega)) (hw' 2 (by omega))
  have s0 : SN σ1 (sqPairs pfx) 0 = 1 * 1 * (lv σ pfx a 0 * lv σ pfx a 0) +
      (2 * 19 * (lv σ pfx a 1 * lv σ pfx a 4) + 2 * 19 * (lv σ pfx a 2 * lv σ pfx a 3)) := by
    rw [SN, q0]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [p00.1, p14.1, p23.1, Nat.add_zero]
  have s1 : SN σ1 (sqPairs pfx) 1 = 2 * 1 * (lv σ pfx a 0 * lv σ pfx a 1) +
      (2 * 19 * (lv σ pfx a 2 * lv σ pfx a 4) + 1 * 19 * (lv σ pfx a 3 * lv σ pfx a 3)) := by
    rw [SN, q1]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [p01.1, p24.1, p33.1, Nat.add_zero]
  have s2 : SN σ1 (sqPairs pfx) 2 = 2 * 1 * (lv σ pfx a 0 * lv σ pfx a 2) +
      (1 * 1 * (lv σ pfx a 1 * lv σ pfx a 1) + 2 * 19 * (lv σ pfx a 3 * lv σ pfx a 4)) := by
    rw [SN, q2]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [p02.1, p11.1, p34.1, Nat.add_zero]
  have s3 : SN σ1 (sqPairs pfx) 3 = 2 * 1 * (lv σ pfx a 0 * lv σ pfx a 3) +
      (2 * 1 * (lv σ pfx a 1 * lv σ pfx a 2) + 1 * 19 * (lv σ pfx a 4 * lv σ pfx a 4)) := by
    rw [SN, q3]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [p03.1, p12.1, p44.1, Nat.add_zero]
  have s4 : SN σ1 (sqPairs pfx) 4 = 2 * 1 * (lv σ pfx a 0 * lv σ pfx a 4) +
      (2 * 1 * (lv σ pfx a 1 * lv σ pfx a 3) + 1 * 1 * (lv σ pfx a 2 * lv σ pfx a 2)) := by
    rw [SN, q4]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [p04.1, p13.1, p22.1, Nat.add_zero]
  have hp : ∀ i < 5, ∀ j < 5, lv σ pfx a i * lv σ pfx a j < 2 ^ 106 :=
    fun i hi j hj => prod_lt _ _ (ha i hi) (ha j hj)
  have b00 := hp 0 (by omega) 0 (by omega); have b14 := hp 1 (by omega) 4 (by omega)
  have b23 := hp 2 (by omega) 3 (by omega); have b01 := hp 0 (by omega) 1 (by omega)
  have b24 := hp 2 (by omega) 4 (by omega); have b33 := hp 3 (by omega) 3 (by omega)
  have b02 := hp 0 (by omega) 2 (by omega); have b11 := hp 1 (by omega) 1 (by omega)
  have b34 := hp 3 (by omega) 4 (by omega); have b03 := hp 0 (by omega) 3 (by omega)
  have b12 := hp 1 (by omega) 2 (by omega); have b44 := hp 4 (by omega) 4 (by omega)
  have b04 := hp 0 (by omega) 4 (by omega); have b13 := hp 1 (by omega) 3 (by omega)
  have b22 := hp 2 (by omega) 2 (by omega)
  have hok : ProdOK pfx σ1 (sqPairs pfx) := by
    refine ⟨fun k hk => ?_, fun k hk t ht => ?_, fun k hk => ?_, by rw [s4]; omega,
      fun k hk t ht y hy j => ?_⟩
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp [q0, q1, q2, q3, q4]
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
      · rw [q0] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact p00.2
        · exact p14.2
        · exact p23.2
      · rw [q1] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact p01.2
        · exact p24.2
        · exact p33.2
      · rw [q2] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact p02.2
        · exact p11.2
        · exact p34.2
      · rw [q3] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact p03.2
        · exact p12.2
        · exact p44.2
      · rw [q4] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact p04.2
        · exact p13.2
        · exact p22.2
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · rw [s0]; omega
      · rw [s1]; omega
      · rw [s2]; omega
      · rw [s3]; omega
    · have key : ∀ g ∈ ["u", "y", "w", "z"], ∀ i, y = L pfx g i → y ≠ L pfx "t" j := by
        intro g hg i e
        rw [e]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact ne_tmp nu nt (by decide) pfx _ _
        · exact ne_tmp ny nt (by decide) pfx _ _
        · exact ne_tmp nw nt (by decide) pfx _ _
        · exact ne_tmp nz nt (by decide) pfx _ _
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [q0, q1, q2, q3, q4, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;>
        · simp only [List.mem_append, v_def, Exp.vars, List.mem_singleton] at hy
          rcases hy with hy | hy <;> exact key _ (by simp) _ hy
  obtain ⟨Q, hQ, hr, hr0⟩ := prodCarry_correct pfx (sqPairs pfx) σ1 hok
  generalize run (prodCarry pfx (sqPairs pfx)) σ1 = σ2 at hQ hr hr0
  have hc := fcopy_get pfx dst "t" hd nt σ2
  have hv : fval (run (fcopy pfx dst "t") σ2) pfx dst = fval σ2 pfx "t" :=
    fval_congr σ2 _ pfx "t" dst hc
  have hid := sq_identity (lv σ pfx a 0) (lv σ pfx a 1) (lv σ pfx a 2) (lv σ pfx a 3)
    (lv σ pfx a 4)
  change fval σ pfx a * fval σ pfx a = _ at hid
  rw [s0, s1, s2, s3, s4] at hQ
  refine ⟨Q + ((2 * (lv σ pfx a 1 * lv σ pfx a 4) + 2 * (lv σ pfx a 2 * lv σ pfx a 3)) +
      2 ^ 51 * (2 * (lv σ pfx a 2 * lv σ pfx a 4) + lv σ pfx a 3 * lv σ pfx a 3) +
      2 ^ 102 * (2 * (lv σ pfx a 3 * lv σ pfx a 4)) + 2 ^ 153 * (lv σ pfx a 4 * lv σ pfx a 4)),
      ?_, fun j h1 h2 => ?_, ?_⟩
  · rw [hv, hid, p_eq, Nat.mul_add]
    rw [p_eq] at hQ
    omega
  · unfold lv; rw [hc j h2]; exact hr j h1 h2
  · unfold lv; rw [hc 0 (by omega)]; exact hr0

end KemImpl.X25519.Proofs
