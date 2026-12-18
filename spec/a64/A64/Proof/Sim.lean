import A64.Proof.SimLemmas

/-!
# Two runs of the emitted code against two runs of the IR

`simE` and `simS` run the code of an expression and of a statement twice, from two machine
states that hold two IR states whose IR traces are equal, and give the two machine runs one
trace. Each also says what the code computes: an expression's value in its register, a
statement's final IR state in the block. A statement either reaches the end of its code with
`Inv` intact, or, if a store of the run goes past its array's capacity, stops at `brk #1`; with
equal IR traces both runs do the same.

`simE` is by induction on the expression. `simS` goes through `simS_sim`, by induction on the
statement, with one lemma per construct (`simS_assign` to `simS_whl`); a `while` loop's
iterations are `whl_iter`, by induction on the fuel left. The helpers are in `SimLemmas.lean`.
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

theorem beq_zero (w : Word) : (w.toBitVec == 0#64) = decide (w = 0) := by
  by_cases h : w = 0
  · simp [h]
  · have : w.toBitVec ≠ 0#64 := fun h' => h (UInt64.toBitVec_inj.mp (by simpa using h'))
    simp [h, this]

section Cases

variable {F : Frame} (hF : F.WF) (prog : Program)
include hF

theorem simS_assign {v : Var} {e : Exp} {depth p : Nat} {code : Array Instr}
    (hc : compileS F.L depth (.assign v e) = .ok code) (hsub : Sub F.C p code)
    (hd : F.L.hidden + 3 * depth ≤ F.L.nslots) : SimS prog F (.assign v e) depth p code := by
  intro s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
  obtain ⟨ce, j, hce, hj, rfl⟩ := compileS_assign hc
  obtain ⟨t1, t2, tr, r1, r2, nv, I1, I2, pc1, pc2, m1, m2, v1, v2, -⟩ :=
    simE hF prog hce hsub.push_l hI1 hI2 hpc1 hpc2 hE1 hE2 (exec_obs_assign hobs)
  have hjn := slot_lt_n hF hj
  have hjh := hF.layout.slot_lt v j hj
  obtain ⟨u1, q1, J1, qc1, n1, -, -⟩ := w_str hF prog I1 pc1 hsub.push_r hjn
  obtain ⟨u2, q2, J2, qc2, n2, -, -⟩ := w_str hF prog I2 pc2 hsub.push_r hjn
  refine Sim.pre (r1.trans q1) (r2.trans q2) (nv.append (by nvt)) ?_ ?_
    (Sim.done trivial trivial J1 J2 (by rw [qc1]; simp [Nat.add_assoc]) (by rw [qc2]; simp [Nat.add_assoc]) ?_ ?_)
  · rw [n1, m1]; exact Keep.write_slot hF hd hjn (Or.inl hjh) _ _
  · rw [n2, m2]; exact Keep.write_slot hF hd hjn (Or.inl hjh) _ _
  · rw [n1, m1, readReg64_x, v1]; exact Enc.set hF hE1 hj _
  · rw [n2, m2, readReg64_x, v2]; exact Enc.set hF hE2 hj _

theorem simS_declassify {v : Var} {e : Exp} {depth p : Nat} {code : Array Instr}
    (hc : compileS F.L depth (.declassify v e) = .ok code) (hsub : Sub F.C p code)
    (hd : F.L.hidden + 3 * depth ≤ F.L.nslots) : SimS prog F (.declassify v e) depth p code := by
  intro s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
  obtain ⟨ce, j, hce, hj, rfl⟩ := compileS_declassify hc
  obtain ⟨t1, t2, tr, r1, r2, nv, I1, I2, pc1, pc2, m1, m2, v1, v2, -⟩ :=
    simE hF prog hce hsub.push_l hI1 hI2 hpc1 hpc2 hE1 hE2 (exec_obs_declassify hobs)
  have hjn := slot_lt_n hF hj
  have hjh := hF.layout.slot_lt v j hj
  obtain ⟨u1, q1, J1, qc1, n1, -, -⟩ := w_str hF prog I1 pc1 hsub.push_r hjn
  obtain ⟨u2, q2, J2, qc2, n2, -, -⟩ := w_str hF prog I2 pc2 hsub.push_r hjn
  refine Sim.pre (r1.trans q1) (r2.trans q2) (nv.append (by nvt)) ?_ ?_
    (Sim.done trivial trivial J1 J2 (by rw [qc1]; simp [Nat.add_assoc]) (by rw [qc2]; simp [Nat.add_assoc]) ?_ ?_)
  · rw [n1, m1]; exact Keep.write_slot hF hd hjn (Or.inl hjh) _ _
  · rw [n2, m2]; exact Keep.write_slot hF hd hjn (Or.inl hjh) _ _
  · rw [n1, m1, readReg64_x, v1]; exact Enc.set hF hE1 hj _
  · rw [n2, m2, readReg64_x, v2]; exact Enc.set hF hE2 hj _

theorem simS_load {v : Var} {a : Arr} {i : Exp} {depth p : Nat} {code : Array Instr}
    (hc : compileS F.L depth (.load v a i) = .ok code) (hsub : Sub F.C p code)
    (hd : F.L.hidden + 3 * depth ≤ F.L.nslots) : SimS prog F (.load v a i) depth p code := by
  intro s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
  obtain ⟨o, cap, ci, j, ha, hci, hj, rfl⟩ := compileS_load hc
  obtain ⟨hoi, heq⟩ := exec_obs_load hobs
  obtain ⟨t1, t2, tr, r1, r2, nv, I1, I2, pc1, pc2, m1, m2, v1, v2, -⟩ :=
    simE hF prog hci hsub.app_l.app_l.app_l.app_l hI1 hI2 hpc1 hpc2 hE1 hE2 hoi
  rw [← heq] at v2
  have h := tail_load hF prog (depth := depth) ha hj hd hsub.app_l.app_l.app_l.app_r
    (Sub.one.mp (hsub.app_l.app_l.app_r.at_eq (by simp [Nat.add_assoc])))
    (hsub.app_l.app_r.at_eq (by simp [Nat.add_assoc]))
    (hsub.app_r.at_eq (by simp [Nat.add_assoc])) I1 I2 pc1 pc2 (m1 ▸ hE1) (m2 ▸ hE2) v1 v2
  refine Sim.pre r1 r2 nv (Keep.of_eq m1) (Keep.of_eq m2)
    (Sim.congr Iff.rfl Iff.rfl rfl (by simp only [run, heq]) ?_ h)
  simp [Nat.add_assoc]

theorem simS_store {a : Arr} {i e : Exp} {depth p : Nat} {code : Array Instr}
    (hc : compileS F.L depth (.store a i e) = .ok code) (hsub : Sub F.C p code)
    (hd : F.L.hidden + 3 * depth ≤ F.L.nslots) : SimS prog F (.store a i e) depth p code := by
  intro s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
  obtain ⟨o, cap, ci, ce, ha, hci, hce, rfl⟩ := compileS_store hc
  obtain ⟨hoi, hoe, heq⟩ := exec_obs_store hobs
  obtain ⟨t1, t2, tr, r1, r2, nv, I1, I2, pc1, pc2, m1, m2, v1, v2, -⟩ :=
    simE hF prog hci hsub.app_l.app_l.app_l.app_l.app_l hI1 hI2 hpc1 hpc2 hE1 hE2 hoi
  obtain ⟨u1, u2, tr', q1, q2, nv', J1, J2, qc1, qc2, n1, n2, w1, w2, oo⟩ :=
    simE hF prog hce hsub.app_l.app_l.app_l.app_l.app_r I1 I2 pc1 pc2 (m1 ▸ hE1) (m2 ▸ hE2) hoe
  rw [← heq] at v2
  have h := tail_store hF prog (depth := depth) (iv := eval σ1 i) ha hd
    (hsub.app_l.app_l.app_l.app_r.at_eq (by simp [Nat.add_assoc]))
    (hsub.app_l.app_l.app_r.at_eq (by simp [Nat.add_assoc]))
    (hsub.app_l.app_r.at_eq (by simp [Nat.add_assoc]))
    (by simpa [Nat.add_assoc] using hsub.push_r) J1 J2 qc1 qc2
    (by rw [n1, m1]; exact hE1) (by rw [n2, m2]; exact hE2)
    ((oo 1 (by omega) (by omega)).1.trans v1) ((oo 1 (by omega) (by omega)).2.trans v2) w1 w2
  refine Sim.pre (r1.trans q1) (r2.trans q2) (nv.append nv') (Keep.of_eq (n1.trans m1))
    (Keep.of_eq (n2.trans m2)) (Sim.congr ?_ ?_ rfl (by simp only [run, heq]) ?_ h)
  · exact ⟨fun h o' c' h' => by rw [ha] at h'; cases h'; exact h, fun h => h o cap ha⟩
  · rw [heq]; exact ⟨fun h o' c' h' => by rw [ha] at h'; cases h'; exact h, fun h => h o cap ha⟩
  · simp [Nat.add_assoc]

omit hF in
theorem simS_seq {s t : Stmt} {depth p : Nat} {cs ct : Array Instr}
    (hs : SimS prog F s depth p cs) (ht : SimS prog F t depth (p + cs.size) ct) :
    SimS prog F (.seq s t) depth p (cs ++ ct) := by
  intro s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
  obtain ⟨ho1, ho2⟩ := exec_obs_seq hobs
  exact Sim.congr Iff.rfl Iff.rfl rfl rfl (by simp [Nat.add_assoc])
    (Sim.seq (Nat.le_refl _) (hs s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 ho1)
      (fun t1 t2 I1 I2 p1 p2 E1 E2 _ _ => ht t1 t2 _ _ I1 I2 p1 p2 E1 E2 ho2))

theorem simS_ite {c : Exp} {s t : Stmt} {depth p : Nat} {cc cs ct : Array Instr}
    (hcc : compileE F.L 0 c = .ok cc)
    (hsub : Sub F.C p (cc ++ #[.cbz .W64 false (x 1) (BitVec.ofInt 64 (4 * ((cs.size : Int) + 2)))] ++
      cs ++ #[.b (BitVec.ofInt 64 (4 * ((ct.size : Int) + 1)))] ++ ct))
    (hs : SimS prog F s depth (p + cc.size + 1) cs)
    (ht : SimS prog F t depth (p + cc.size + 1 + cs.size + 1) ct) :
    SimS prog F (.ite c s t) depth p (cc ++
      #[.cbz .W64 false (x 1) (BitVec.ofInt 64 (4 * ((cs.size : Int) + 2)))] ++
      cs ++ #[.b (BitVec.ofInt 64 (4 * ((ct.size : Int) + 1)))] ++ ct) := by
  intro s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
  obtain ⟨hoc, hiff, hos, hot⟩ := exec_obs_ite hobs
  obtain ⟨t1, t2, tr, r1, r2, nv, I1, I2, pc1, pc2, m1, m2, v1, v2, -⟩ :=
    simE hF prog hcc hsub.app_l.app_l.app_l.app_l hI1 hI2 hpc1 hpc2 hE1 hE2 hoc
  have hC := Sub.one.mp hsub.app_l.app_l.app_l.app_r
  have hdec : decide (eval σ2 c = 0) = decide (eval σ1 c = 0) := by
    by_cases h : eval σ1 c = 0
    · have : eval σ2 c = 0 := Classical.byContradiction fun h' => (hiff.mpr h') h
      simp [h, this]
    · simp [h, hiff.mp h]
  have c1 : (t1.readReg64 (x 1) == 0#64) = decide (eval σ1 c = 0) := by
    rw [readReg64_x, v1, beq_zero]
  have c2 : (t2.readReg64 (x 1) == 0#64) = decide (eval σ1 c = 0) := by
    rw [readReg64_x, v2, beq_zero, hdec]
  have hend : p + cc.size + 1 + cs.size + 1 + ct.size = p + (cc ++
      #[Instr.cbz .W64 false (x 1) (BitVec.ofInt 64 (4 * ((cs.size : Int) + 2)))] ++
      cs ++ #[Instr.b (BitVec.ofInt 64 (4 * ((ct.size : Int) + 1)))] ++ ct).size := by
    simp; omega
  obtain ⟨z1, q1, K1, qc1, n1, -, -⟩ := w_cbz hF prog I1 pc1 hC rfl
    (k' := p + cc.size + 1 + cs.size + 1) (by omega) c1
  obtain ⟨z2, q2, K2, qc2, n2, -, -⟩ := w_cbz hF prog I2 pc2 hC rfl
    (k' := p + cc.size + 1 + cs.size + 1) (by omega) c2
  have F1 : Enc F σ1 z1.mem := by rw [n1, m1]; exact hE1
  have F2 : Enc F σ2 z2.mem := by rw [n2, m2]; exact hE2
  refine Sim.pre (r1.trans q1) (r2.trans q2) (nv.append (by nvt)) (Keep.of_eq (n1.trans m1))
    (Keep.of_eq (n2.trans m2)) ?_
  by_cases h0 : eval σ1 c = 0
  · have h0' : eval σ2 c = 0 := Classical.byContradiction fun h' => (hiff.mpr h') h0
    simp only [h0, decide_true, ite_true] at qc1 qc2
    exact Sim.congr (by simp [Fits, h0]) (by simp [Fits, h0']) (by simp [run, h0])
      (by simp [run, h0']) hend (ht z1 z2 σ1 σ2 K1 K2 qc1 qc2 F1 F2 (hot h0))
  · have h0' : eval σ2 c ≠ 0 := hiff.mp h0
    simp only [h0, decide_false, Bool.false_eq_true, ite_false] at qc1 qc2
    have hb := Sub.one.mp (hsub.app_l.app_r.at_eq (q := p + cc.size + 1 + cs.size)
      (by simp; omega))
    have cont : ∀ u1 u2, Inv F u1 → Inv F u2 → u1.pc = F.pcAt (p + cc.size + 1 + cs.size) →
        u2.pc = F.pcAt (p + cc.size + 1 + cs.size) → Enc F (run s σ1) u1.mem →
        Enc F (run s σ2) u2.mem → Keep F depth z1.mem u1.mem → Keep F depth z2.mem u2.mem →
        Sim prog F depth (p + cc.size + 1 + cs.size + 1 + ct.size) True True
          (run s σ1) (run s σ2) u1 u2 := by
      intro u1 u2 U1 U2 up1 up2 UE1 UE2 _ _
      obtain ⟨y1, x1, L1, yc1, l1, -, -⟩ := w_b hF prog U1 up1 hb rfl
        (k' := p + cc.size + 1 + cs.size + 1 + ct.size) (by omega)
      obtain ⟨y2, x2, L2, yc2, l2, -, -⟩ := w_b hF prog U2 up2 hb rfl
        (k' := p + cc.size + 1 + cs.size + 1 + ct.size) (by omega)
      exact Sim.pre x1 x2 (by nvt) (Keep.of_eq l1) (Keep.of_eq l2)
        (Sim.done trivial trivial L1 L2 yc1 yc2 (l1 ▸ UE1) (l2 ▸ UE2))
    exact Sim.congr (by simp [Fits, h0]) (by simp [Fits, h0']) (by simp [run, h0])
      (by simp [run, h0']) hend
      (Sim.seq (Nat.le_refl _) (hs z1 z2 σ1 σ2 K1 K2 qc1 qc2 F1 F2 (hos h0)) cont)

theorem simS_loop {i : Var} {lo hi : Exp} {body : Stmt} {depth p si : Nat}
    {clo chi cb : Array Instr} (hlo : compileE F.L 0 lo = .ok clo)
    (hhi : compileE F.L 1 hi = .ok chi) (hsi : F.L.slots[i]? = some si)
    (hsub : Sub F.C p (clo ++ chi ++ loopInit (F.L.hidden + 3 * depth) ++
      loopTop (F.L.hidden + 3 * depth) si cb.size ++ cb ++
      loopNext (F.L.hidden + 3 * depth) cb.size))
    (hd : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots)
    (hbody : SimS prog F body (depth + 1) (p + clo.size + chi.size + 5 + 7) cb) :
    SimS prog F (.loop i lo hi body) depth p (clo ++ chi ++ loopInit (F.L.hidden + 3 * depth) ++
      loopTop (F.L.hidden + 3 * depth) si cb.size ++ cb ++
      loopNext (F.L.hidden + 3 * depth) cb.size) := by
  intro s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
  obtain ⟨hol, hoh, el, eh, hrest⟩ := exec_obs_loop hobs
  have hh : F.L.hidden + 3 * depth + 2 < F.L.nslots := by omega
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  obtain ⟨t1, t2, tr, r1, r2, nv, I1, I2, pc1, pc2, m1, m2, v1, v2, -⟩ :=
    simE hF prog hlo hsub.app_l.app_l.app_l.app_l.app_l hI1 hI2 hpc1 hpc2 hE1 hE2 hol
  obtain ⟨u1, u2, tr', q1, q2, nv', J1, J2, qc1, qc2, n1, n2, w1, w2, oo⟩ :=
    simE hF prog hhi hsub.app_l.app_l.app_l.app_l.app_r I1 I2 pc1 pc2 (m1 ▸ hE1) (m2 ▸ hE2) hoh
  rw [← el] at v2
  rw [← eh] at w2
  have hinit := hsub.app_l.app_l.app_l.app_r.at_eq (q := p + clo.size + chi.size)
    (by simp [Nat.add_assoc])
  obtain ⟨y1, x1, L1, yc1, l1⟩ := loop_init hF prog J1 qc1 hh hinit
    ((oo 1 (by omega) (by omega)).1.trans v1) w1
  obtain ⟨y2, x2, L2, yc2, l2⟩ := loop_init hF prog J2 qc2 hh hinit
    ((oo 1 (by omega) (by omega)).2.trans v2) w2
  have htop := hsub.app_l.app_l.app_r.at_eq (q := p + clo.size + chi.size + 5)
    (by simp [loopInit, Nat.add_assoc])
  have hnext := hsub.app_r.at_eq (q := p + clo.size + chi.size + 5 + 7 + cb.size)
    (by simp [loopInit, loopTop, Nat.add_assoc])
  have hE : ∀ (σ : CT.State) (m : Mem LinuxVmMeta), Enc F σ m → Enc F σ
      (((m.write64 (F.slot (F.L.hidden + 3 * depth)) (eval σ1 lo).toBitVec).write64
        (F.slot (F.L.hidden + 3 * depth + 1))
        (BitVec.ofNat 64 (iters (eval σ1 lo) (eval σ1 hi)))).write64
        (F.slot (F.L.hidden + 3 * depth + 2)) 0) := by
    intro σ m hm
    exact Enc.hidden hF (Enc.hidden hF (Enc.hidden hF hm (by omega) (by omega) _)
      (by omega) (by omega) _) (by omega) (by omega) _
  have hK : ∀ (m : Mem LinuxVmMeta), Keep F depth m
      (((m.write64 (F.slot (F.L.hidden + 3 * depth)) (eval σ1 lo).toBitVec).write64
        (F.slot (F.L.hidden + 3 * depth + 1))
        (BitVec.ofNat 64 (iters (eval σ1 lo) (eval σ1 hi)))).write64
        (F.slot (F.L.hidden + 3 * depth + 2)) 0) := by
    intro m
    exact ((Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _ _).trans
      (Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _ _)).trans
      (Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _ _)
  have hS : ∀ (m : Mem LinuxVmMeta), LoopSlots F (F.L.hidden + 3 * depth) (eval σ1 lo)
      (iters (eval σ1 lo) (eval σ1 hi)) 0
      (((m.write64 (F.slot (F.L.hidden + 3 * depth)) (eval σ1 lo).toBitVec).write64
        (F.slot (F.L.hidden + 3 * depth + 1))
        (BitVec.ofNat 64 (iters (eval σ1 lo) (eval σ1 hi)))).write64
        (F.slot (F.L.hidden + 3 * depth + 2)) 0) := by
    intro m
    refine ⟨?_, ?_, ?_⟩
    · rw [read64_write64_apart _ (slot_apart hF hh (by omega) (by omega)),
        read64_write64_apart _ (slot_apart hF (by omega) (by omega) (by omega)),
        read64_write64_same]
    · rw [read64_write64_apart _ (slot_apart hF hh (by omega) (by omega)),
        read64_write64_same]
    · rw [read64_write64_same]; rfl
  have hiter := loop_iter hF prog (lo := eval σ1 lo) hsi hd htop hnext hbody
    (iters_lt (eval σ1 lo) (eval σ1 hi)) (iters (eval σ1 lo) (eval σ1 hi)) 0 y1 y2 σ1 σ2 (by omega) L1 L2 yc1 yc2
    (by rw [l1, n1, m1]; exact hE _ _ hE1) (by rw [l2, n2, m2]; exact hE _ _ hE2)
    (by rw [l1]; exact hS _) (by rw [l2]; exact hS _) hrest
  refine Sim.pre ((r1.trans q1).trans x1) ((r2.trans q2).trans x2)
    ((nv.append nv').append (by nvt)) (by rw [l1, n1, m1]; exact hK _)
    (by rw [l2, n2, m2]; exact hK _) (Sim.congr Iff.rfl ?_ rfl ?_ ?_ hiter)
  · simp only [Fits, el, eh]
  · simp only [run, el, eh]
  · simp [loopInit, loopTop, loopNext, Nat.add_assoc]

/-- The iterations of a `while` loop from the top of its loop, with fuel `f` left. -/
theorem whl_iter {c : Exp} {body : Stmt} {depth T : Nat} {cc cb : Array Instr}
    (hcc : compileE F.L 0 c = .ok cc) (hd : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots)
    (htop : Sub F.C T (whlTop (F.L.hidden + 3 * depth) cc.size cb.size))
    (hcsub : Sub F.C (T + 4) cc)
    (hx : F.C[T + 4 + cc.size]? =
      some (.cbz .W64 false (x 1) (BitVec.ofInt 64 (4 * ((cb.size : Int) + 2)))))
    (hbody : SimS prog F body (depth + 1) (T + 4 + cc.size + 1) cb)
    (hback : F.C[T + 4 + cc.size + 1 + cb.size]? =
      some (.b (BitVec.ofInt 64 (4 * (-(4 + (cc.size : Int) + 1 + cb.size)))))) :
    ∀ f (t1 t2 : Arm64.State) (σ1 σ2 : CT.State), f < 2 ^ 64 → Inv F t1 → Inv F t2 →
      t1.pc = F.pcAt T → t2.pc = F.pcAt T → Enc F σ1 t1.mem → Enc F σ2 t2.mem →
      t1.mem.read64 (F.slot (F.L.hidden + 3 * depth)) = BitVec.ofNat 64 f →
      t2.mem.read64 (F.slot (F.L.hidden + 3 * depth)) = BitVec.ofNat 64 f →
      (execWhile .std c (exec .std body) f σ1).2 = (execWhile .std c (exec .std body) f σ2).2 →
      Sim prog F depth (T + 4 + cc.size + 1 + cb.size + 1)
        (whileAll c (Fits F.L body) (run body) f σ1) (whileAll c (Fits F.L body) (run body) f σ2)
        (runWhile c (run body) f σ1) (runWhile c (run body) f σ2) t1 t2 := by
  have hh : F.L.hidden + 3 * depth < F.L.nslots := by omega
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  intro f
  induction f with
  | zero =>
    intro t1 t2 σ1 σ2 _ I1 I2 pc1 pc2 E1 E2 S1 S2 _
    obtain ⟨u1, r1, J1, qc1, m1, -⟩ := whl_check hF prog I1 pc1 hh htop (by omega) S1
    obtain ⟨u2, r2, J2, qc2, m2, -⟩ := whl_check hF prog I2 pc2 hh htop (by omega) S2
    simp only [ite_true] at qc1 qc2
    exact Sim.pre r1 r2 (by nvt) (Keep.of_eq m1) (Keep.of_eq m2)
      (Sim.done trivial trivial J1 J2 qc1 qc2 (m1 ▸ E1) (m2 ▸ E2))
  | succ f ih =>
    intro t1 t2 σ1 σ2 hf I1 I2 pc1 pc2 E1 E2 S1 S2 hobs
    obtain ⟨hoc, hiff, hrest⟩ := execWhile_obs_succ hobs
    obtain ⟨u1, r1, J1, qc1, m1, R1⟩ := whl_check hF prog I1 pc1 hh htop hf S1
    obtain ⟨u2, r2, J2, qc2, m2, R2⟩ := whl_check hF prog I2 pc2 hh htop hf S2
    simp only [Nat.add_one_ne_zero, ite_false] at qc1 qc2
    obtain ⟨v1, q1, K1, vc1, n1⟩ := whl_dec hF prog J1 qc1 hh htop R1
    obtain ⟨v2, q2, K2, vc2, n2⟩ := whl_dec hF prog J2 qc2 hh htop R2
    have EV1 : Enc F σ1 v1.mem := by rw [n1, m1]; exact Enc.hidden hF E1 (by omega) hh _
    have EV2 : Enc F σ2 v2.mem := by rw [n2, m2]; exact Enc.hidden hF E2 (by omega) hh _
    obtain ⟨z1, z2, tr, x1, x2, nv, L1, L2, zc1, zc2, l1, l2, e1, e2, -⟩ :=
      simE hF prog hcc hcsub K1 K2 vc1 vc2 EV1 EV2 hoc
    have hdec : decide (eval σ2 c = 0) = decide (eval σ1 c = 0) := by
      by_cases h : eval σ1 c = 0
      · have : eval σ2 c = 0 := Classical.byContradiction fun h' => (hiff.mpr h') h
        simp [h, this]
      · simp [h, hiff.mp h]
    have c1 : (z1.readReg64 (x 1) == 0#64) = decide (eval σ1 c = 0) := by
      rw [readReg64_x, e1, beq_zero]
    have c2 : (z2.readReg64 (x 1) == 0#64) = decide (eval σ1 c = 0) := by
      rw [readReg64_x, e2, beq_zero, hdec]
    obtain ⟨y1, w1, M1, yc1, k1, -, -⟩ := w_cbz hF prog L1 zc1 hx rfl
      (k' := T + 4 + cc.size + 1 + cb.size + 1) (by omega) c1
    obtain ⟨y2, w2, M2, yc2, k2, -, -⟩ := w_cbz hF prog L2 zc2 hx rfl
      (k' := T + 4 + cc.size + 1 + cb.size + 1) (by omega) c2
    have FY1 : Enc F σ1 y1.mem := by rw [k1, l1]; exact EV1
    have FY2 : Enc F σ2 y2.mem := by rw [k2, l2]; exact EV2
    have SY1 : y1.mem.read64 (F.slot (F.L.hidden + 3 * depth)) = BitVec.ofNat 64 f := by
      rw [k1, l1, n1, read64_write64_same]
    have SY2 : y2.mem.read64 (F.slot (F.L.hidden + 3 * depth)) = BitVec.ofNat 64 f := by
      rw [k2, l2, n2, read64_write64_same]
    refine Sim.pre (((r1.trans q1).trans x1).trans w1) (((r2.trans q2).trans x2).trans w2)
      (by nvt; exact nv) (by rw [k1, l1, n1, m1]; exact Keep.write_slot hF hd0 hh (Or.inr (by omega)) _ _)
      (by rw [k2, l2, n2, m2]; exact Keep.write_slot hF hd0 hh (Or.inr (by omega)) _ _) ?_
    by_cases h0 : eval σ1 c = 0
    · have h0' : eval σ2 c = 0 := Classical.byContradiction fun h' => (hiff.mpr h') h0
      simp only [h0, decide_true, ite_true] at yc1 yc2
      exact Sim.congr (by simp [whileAll, h0]) (by simp [whileAll, h0']) (by simp [runWhile, h0])
        (by simp [runWhile, h0']) rfl (Sim.done trivial trivial M1 M2 yc1 yc2 FY1 FY2)
    · have h0' : eval σ2 c ≠ 0 := hiff.mp h0
      simp only [h0, decide_false, Bool.false_eq_true, ite_false] at yc1 yc2
      obtain ⟨hob, hrest'⟩ := hrest h0
      have cont : ∀ u1 u2, Inv F u1 → Inv F u2 → u1.pc = F.pcAt (T + 4 + cc.size + 1 + cb.size) →
          u2.pc = F.pcAt (T + 4 + cc.size + 1 + cb.size) → Enc F (run body σ1) u1.mem →
          Enc F (run body σ2) u2.mem → Keep F (depth + 1) y1.mem u1.mem →
          Keep F (depth + 1) y2.mem u2.mem →
          Sim prog F depth (T + 4 + cc.size + 1 + cb.size + 1)
            (whileAll c (Fits F.L body) (run body) f (run body σ1))
            (whileAll c (Fits F.L body) (run body) f (run body σ2))
            (runWhile c (run body) f (run body σ1)) (runWhile c (run body) f (run body σ2))
            u1 u2 := by
        intro u1 u2 U1 U2 up1 up2 UE1 UE2 UK1 UK2
        obtain ⟨g1, h1, G1, gc1, g1m, -, -⟩ := w_b hF prog U1 up1 hback rfl (k' := T) (by omega)
        obtain ⟨g2, h2, G2, gc2, g2m, -, -⟩ := w_b hF prog U2 up2 hback rfl (k' := T) (by omega)
        exact Sim.pre h1 h2 (by nvt) (Keep.of_eq g1m) (Keep.of_eq g2m)
          (ih g1 g2 _ _ (by omega) G1 G2 gc1 gc2 (g1m ▸ UE1) (g2m ▸ UE2)
            (by rw [g1m, UK1 _ (by omega) (by omega), SY1])
            (by rw [g2m, UK2 _ (by omega) (by omega), SY2]) hrest')
      exact Sim.congr (by simp [whileAll, h0]) (by simp [whileAll, h0']) (by simp [runWhile, h0])
        (by simp [runWhile, h0']) rfl
        (Sim.seq (Nat.le_succ depth) (hbody y1 y2 σ1 σ2 M1 M2 yc1 yc2 FY1 FY2 hob) cont)

theorem simS_whl {c : Exp} {fuel : Nat} {body : Stmt} {depth p : Nat} {cc cb : Array Instr}
    (hcc : compileE F.L 0 c = .ok cc) (hfuel : fuel < 2 ^ 64)
    (hsub : Sub F.C p (whlInit (F.L.hidden + 3 * depth) fuel ++
      whlTop (F.L.hidden + 3 * depth) cc.size cb.size ++ cc ++
      #[Instr.cbz .W64 false (x 1) (BitVec.ofInt 64 (4 * ((cb.size : Int) + 2)))] ++ cb ++
      #[Instr.b (BitVec.ofInt 64 (4 * (-(4 + (cc.size : Int) + 1 + cb.size))))]))
    (hd : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots)
    (hbody : SimS prog F body (depth + 1) (p + (movImm (x 1) fuel).size + 1 + 4 + cc.size + 1) cb) :
    SimS prog F (.whl c fuel body) depth p (whlInit (F.L.hidden + 3 * depth) fuel ++
      whlTop (F.L.hidden + 3 * depth) cc.size cb.size ++ cc ++
      #[Instr.cbz .W64 false (x 1) (BitVec.ofInt 64 (4 * ((cb.size : Int) + 2)))] ++ cb ++
      #[Instr.b (BitVec.ofInt 64 (4 * (-(4 + (cc.size : Int) + 1 + cb.size))))]) := by
  intro s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
  have hh : F.L.hidden + 3 * depth < F.L.nslots := by omega
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  obtain ⟨y1, x1, L1, yc1, l1⟩ :=
    whl_init hF prog hI1 hpc1 hh hsub.app_l.app_l.app_l.app_l.app_l
  obtain ⟨y2, x2, L2, yc2, l2⟩ :=
    whl_init hF prog hI2 hpc2 hh hsub.app_l.app_l.app_l.app_l.app_l
  have hiter := whl_iter hF prog hcc hd
    (hsub.app_l.app_l.app_l.app_l.app_r.at_eq (by simp [whlInit, Nat.add_assoc]))
    (hsub.app_l.app_l.app_l.app_r.at_eq (by simp [whlInit, whlTop, Nat.add_assoc]))
    (Sub.one.mp (hsub.app_l.app_l.app_r.at_eq (by simp [whlInit, whlTop, Nat.add_assoc])))
    hbody (Sub.one.mp (hsub.app_r.at_eq (by simp [whlInit, whlTop, Nat.add_assoc])))
    fuel y1 y2 σ1 σ2 hfuel L1 L2 yc1 yc2
    (by rw [l1]; exact Enc.hidden hF hE1 (by omega) hh _)
    (by rw [l2]; exact Enc.hidden hF hE2 (by omega) hh _)
    (by rw [l1, read64_write64_same]) (by rw [l2, read64_write64_same]) hobs
  refine Sim.pre x1 x2 (by nvt)
    (by rw [l1]; exact Keep.write_slot hF hd0 hh (Or.inr (by omega)) _ _)
    (by rw [l2]; exact Keep.write_slot hF hd0 hh (Or.inr (by omega)) _ _)
    (Sim.congr Iff.rfl Iff.rfl rfl rfl ?_ hiter)
  simp [whlInit, whlTop, Nat.add_assoc]

end Cases

/-- `simS` as a `Sim`, by induction on the statement. -/
theorem simS_sim {F : Frame} (hF : F.WF) (prog : Program) (s : Stmt) :
    ∀ {depth p : Nat} {code : Array Instr}, compileS F.L depth s = .ok code → Sub F.C p code →
      F.L.hidden + 3 * (depth + loopDepth s) ≤ F.L.nslots → SimS prog F s depth p code := by
  induction s with
  | skip =>
    intro depth p code hc hsub hd
    obtain rfl := compileS_skip hc
    intro s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 _
    exact Sim.done trivial trivial hI1 hI2 (by simpa using hpc1) (by simpa using hpc2) hE1 hE2
  | assign v e =>
    intro depth p code hc hsub hd
    exact simS_assign hF prog hc hsub (by simp [loopDepth] at hd; omega)
  | declassify v e =>
    intro depth p code hc hsub hd
    exact simS_declassify hF prog hc hsub (by simp [loopDepth] at hd; omega)
  | load v a i =>
    intro depth p code hc hsub hd
    exact simS_load hF prog hc hsub (by simp [loopDepth] at hd; omega)
  | store a i e =>
    intro depth p code hc hsub hd
    exact simS_store hF prog hc hsub (by simp [loopDepth] at hd; omega)
  | seq s t ihs iht =>
    intro depth p code hc hsub hd
    obtain ⟨cs, ct, hs, ht, rfl⟩ := compileS_seq hc
    simp only [loopDepth] at hd
    exact simS_seq prog (ihs hs hsub.app_l (by omega)) (iht ht hsub.app_r (by omega))
  | ite c s t ihs iht =>
    intro depth p code hc hsub hd
    obtain ⟨cc, cs, ct, hcc, hs, ht, rfl⟩ := compileS_ite hc
    simp only [loopDepth] at hd
    exact simS_ite hF prog hcc hsub
      (ihs hs (hsub.app_l.app_l.app_r.at_eq (by simp [Nat.add_assoc])) (by omega))
      (iht ht (hsub.app_r.at_eq (by simp; omega)) (by omega))
  | loop i lo hi b ih =>
    intro depth p code hc hsub hd
    obtain ⟨clo, chi, cb, si, hlo, hhi, hb, hsi, rfl⟩ := compileS_loop hc
    simp only [loopDepth] at hd
    exact simS_loop hF prog hlo hhi hsi hsub (by omega)
      (ih hb (hsub.app_l.app_r.at_eq (by simp [loopInit, loopTop]; omega)) (by omega))
  | whl c fuel b ih =>
    intro depth p code hc hsub hd
    obtain ⟨hfuel, cc, cb, hcc, hb, rfl⟩ := compileS_whl hc
    simp only [loopDepth] at hd
    exact simS_whl hF prog hcc hfuel hsub (by omega)
      (ih hb (hsub.app_l.app_r.at_eq (by simp [whlInit, whlTop]; omega)) (by omega))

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
  obtain ⟨s1', s2', tr, r1, r2, h⟩ :=
    simS_sim hF prog s hc hsub hdepth s1 s2 σ1 σ2 hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
  refine ⟨s1', s2', tr, r1, r2, ?_⟩
  rcases h with ⟨a1, a2, nv, I1, I2, p1, p2, E1, E2, k1, k2⟩ | h
  · exact Or.inl ⟨a1, a2, nv, I1, I2, p1, p2, E1, E2, fun k h1 h2 => ⟨k1 k h1 h2, k2 k h1 h2⟩⟩
  · exact Or.inr h

end A64.Proof
