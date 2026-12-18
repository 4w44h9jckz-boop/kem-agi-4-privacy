import A64.Proof.SimLemmas

/-!
# Two runs of the emitted code against two runs of the IR

`simE` and `simS` run the code of an expression and of a statement twice, from two machine
states that hold two IR states whose IR traces are equal, and give the two machine runs one
trace. Each also says what the code computes: an expression's value in its register, a
statement's final IR state in the block. A statement either reaches the end of its code with
`Inv` intact, or, if a store of the run goes past its array's capacity, stops at `brk #1`; with
equal IR traces both runs do the same.
-/

namespace A64.Proof

open Arm64 AsmCore CT

theorem simE {F : Frame} (hF : F.WF) (prog : Program) {e : Exp} {d p : Nat}
    {code : Array Instr} (hc : compileE F.L d e = .ok code) (hsub : Sub F.C p code)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State} (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.pcAt p) (hpc2 : s2.pc = F.pcAt p)
    (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem)
    (hobs : (evalE .std σ1 e).2 = (evalE .std σ2 e).2) :
    ∃ s1' s2' tr, Run prog s1 s1' tr ∧ Run prog s2 s2' tr ∧ NoVarTime tr ∧
      Inv F s1' ∧ Inv F s2' ∧ s1'.pc = F.pcAt (p + code.size) ∧
      s2'.pc = F.pcAt (p + code.size) ∧ s1'.mem = s1.mem ∧ s2'.mem = s2.mem ∧
      R s1' (d + 1) = (eval σ1 e).toBitVec ∧ R s2' (d + 1) = (eval σ2 e).toBitVec ∧
      ∀ j, 1 ≤ j → j ≤ d → R s1' j = R s1 j ∧ R s2' j = R s2 j := by
  induction e generalizing d p code s1 s2 with
  | const w =>
    obtain ⟨hd, rfl⟩ := compileE_const hc
    obtain ⟨t1, r1, I1, pc1, m1, -, v1, o1⟩ :=
      w_movImm hF prog hI1 hpc1 (by omega) (by omega) hsub
    obtain ⟨t2, r2, I2, pc2, m2, -, v2, o2⟩ :=
      w_movImm hF prog hI2 hpc2 (by omega) (by omega) hsub
    refine ⟨t1, t2, _, r1, r2, NoVarTime.pcs _ _ _, I1, I2, pc1, pc2, m1, m2, ?_, ?_,
      fun j h1 h2 => ⟨o1 j (by omega) (by omega), o2 j (by omega) (by omega)⟩⟩
    · rw [v1]; simp [eval]
    · rw [v2]; simp [eval]
  | var v =>
    obtain ⟨hd, j, hj, rfl⟩ := compileE_var hc
    have hjn : j < F.L.nslots :=
      Nat.lt_of_lt_of_le (hF.layout.slot_lt v j hj) hF.layout.hidden_le
    obtain ⟨t1, r1, I1, pc1, m1, -, v1, o1⟩ :=
      w_ldr hF prog hI1 hpc1 (Sub.one.mp hsub) hjn (by omega) (by omega)
    obtain ⟨t2, r2, I2, pc2, m2, -, v2, o2⟩ :=
      w_ldr hF prog hI2 hpc2 (Sub.one.mp hsub) hjn (by omega) (by omega)
    refine ⟨t1, t2, _, r1, r2, by simp [NoVarTime], I1, I2, pc1, pc2, m1, m2, ?_, ?_,
      fun j h1 h2 => ⟨o1 j (by omega) (by omega), o2 j (by omega) (by omega)⟩⟩
    · rw [v1, hE1.1 v j hj]; rfl
    · rw [v2, hE2.1 v j hj]; rfl
  | bin op a b iha ihb =>
    obtain ⟨ca, cb, hca, hcb, hd, rfl⟩ := compileE_bin hc
    obtain ⟨ho1, ho2, ho3⟩ := evalE_obs_bin hobs
    obtain ⟨t1, t2, tra, r1, r2, nva, I1, I2, pc1, pc2, m1, m2, v1, v2, o⟩ :=
      iha hca hsub.app_l.app_l hI1 hI2 hpc1 hpc2 hE1 hE2 ho1
    obtain ⟨u1, u2, trb, q1, q2, nvb, J1, J2, qc1, qc2, n1, n2, w1, w2, o'⟩ :=
      ihb hcb hsub.app_l.app_r I1 I2 pc1 pc2 (m1 ▸ hE1) (m2 ▸ hE2) ho2
    have hs3 := hsub.app_r
    rw [Array.size_append, ← Nat.add_assoc] at hs3
    obtain ⟨z1, x1, K1, zc1, k1, y1, p1⟩ := w_binOp hF prog J1 qc1 hd hs3
      ((o' (d + 1) (by omega) (by omega)).1.trans v1) w1
    obtain ⟨z2, x2, K2, zc2, k2, y2, p2⟩ := w_binOp hF prog J2 qc2 hd hs3
      ((o' (d + 1) (by omega) (by omega)).2.trans v2) w2
    rw [← binTr_eq ho3] at x2
    have hsz : p + (ca ++ cb ++ binOp op (x (d + 1)) (x (d + 1)) (x (d + 2))).size =
        p + ca.size + cb.size + (binOp op (x (d + 1)) (x (d + 1)) (x (d + 2))).size := by
      simp [Array.size_append, Nat.add_assoc]
    refine ⟨z1, z2, _, (r1.trans q1).trans x1, (r2.trans q2).trans x2,
      (nva.append nvb).append (NoVarTime.binTr _ _ _ _ _), K1, K2, by rw [zc1, hsz],
      by rw [zc2, hsz], k1.trans (n1.trans m1), k2.trans (n2.trans m2), y1, y2,
      fun j h1 h2 => ⟨?_, ?_⟩⟩
    · rw [p1 j h1 h2, (o' j h1 (by omega)).1, (o j h1 h2).1]
    · rw [p2 j h1 h2, (o' j h1 (by omega)).2, (o j h1 h2).2]
  | un op a ih =>
    obtain ⟨ca, hca, hd, rfl⟩ := compileE_un hc
    obtain ⟨t1, t2, tra, r1, r2, nva, I1, I2, pc1, pc2, m1, m2, v1, v2, o⟩ :=
      ih hca hsub.push_l hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
    have hC := hsub.push_r
    have hsz : p + (ca.push (unOp op (x (d + 1)) (x (d + 1)))).size = p + ca.size + 1 := by
      simp [Nat.add_assoc]
    cases op
    all_goals
      obtain ⟨z1, x1, K1, zc1, k1, -, y1, p1⟩ :=
        w_alu hF prog I1 pc1 hC (by constructor) rfl (by omega) (by omega)
      obtain ⟨z2, x2, K2, zc2, k2, -, y2, p2⟩ :=
        w_alu hF prog I2 pc2 hC (by constructor) rfl (by omega) (by omega)
      refine ⟨z1, z2, _, r1.trans x1, r2.trans x2, nva.append (by simp [NoVarTime]), K1, K2,
        by rw [zc1, hsz], by rw [zc2, hsz], k1.trans m1, k2.trans m2, ?_, ?_,
        fun j h1 h2 => ⟨?_, ?_⟩⟩
      · rw [y1]; simp [v1, eval, UnOp.apply]
      · rw [y2]; simp [v2, eval, UnOp.apply]
      · rw [p1 j (by omega) (by omega), (o j h1 h2).1]
      · rw [p2 j (by omega) (by omega), (o j h1 h2).2]

theorem simS {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt} {depth p : Nat}
    {code : Array Instr} (hc : compileS F.L depth s = .ok code) (hsub : Sub F.C p code)
    (hdepth : F.L.hidden + 3 * (depth + loopDepth s) ≤ F.L.nslots)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State} (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.pcAt p) (hpc2 : s2.pc = F.pcAt p)
    (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem)
    (hobs : (exec .std s σ1).2 = (exec .std s σ2).2) :
    ∃ s1' s2' tr, Run prog s1 s1' tr ∧ Run prog s2 s2' tr ∧
      ((Fits F.L s σ1 ∧ Fits F.L s σ2 ∧ NoVarTime tr ∧ Inv F s1' ∧ Inv F s2' ∧
        s1'.pc = F.pcAt (p + code.size) ∧ s2'.pc = F.pcAt (p + code.size) ∧
        Enc F (run s σ1) s1'.mem ∧ Enc F (run s σ2) s2'.mem ∧
        ∀ k, F.L.hidden ≤ k → k < F.L.hidden + 3 * depth →
          s1'.mem.read64 (F.slot k) = s1.mem.read64 (F.slot k) ∧
          s2'.mem.read64 (F.slot k) = s2.mem.read64 (F.slot k)) ∨
       (¬ Fits F.L s σ1 ∧ ¬ Fits F.L s σ2 ∧
        s1'.status = .Exited 101#64 ∧ s2'.status = .Exited 101#64)) := by
  sorry

end A64.Proof
