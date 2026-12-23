import X64.Proof.Exec

/-!
# Expressions

`sim_binOp` runs the code of one operation and `simE` the code of an expression. From a running
state at the start of the code, the code runs to its end, leaves the memory as it was, and writes
no register outside `Clob d`; `binOp` leaves `op.apply x y` in the register of depth `d` when
that register held `x` and the next one `y`, and the code of `e` leaves `eval σ e` there when
`rdi` points at a block that holds `σ`.

The division's code skips the `div` when the divisor is zero, leaving the zero it put in `rax`
first; the remainder's code skips it leaving the dividend. Lean's `UInt64` gives the same.
-/

namespace X64.Proof

open X86 CT

variable {p : Program} {a : BitVec 64} {rest : List Instr} {s : Cpu}

theorem word_zero (x : Word) : x.toBitVec = 0 ↔ x = 0 :=
  ⟨fun h => UInt64.toBitVec_inj.1 (h.trans UInt64.toBitVec_zero.symm), fun h => by simp [h]⟩

theorem addr_eq {a : BitVec 64} {n m : Nat} (h : n = m) :
    a + BitVec.ofNat 64 n = a + BitVec.ofNat 64 m := by rw [h]

/-- The address after a run of instructions, as `a + ofNat (bytes)`. -/
macro "addr" : tactic => `(tactic| (
  try simp only [lenL_cons, lenL_nil, lenL_append, ofNat_add_assoc, Array.toList_append,
    List.cons_append, List.nil_append]
  all_goals first | rfl | (apply addr_eq; omega)))

theorem nclob {d : Nat} {r : GPR} (h : ¬ Clob d r) :
    GPR.rax ≠ r ∧ GPR.rcx ≠ r ∧ GPR.rdx ≠ r :=
  ⟨fun e => h (e ▸ clob_rax), fun e => h (e ▸ clob_rcx), fun e => h (e ▸ clob_rdx)⟩

theorem nclob_stk {d j : Nat} {r r' : GPR} (h : ¬ Clob d r) (hj : stkRegs[j]? = some r')
    (hd : d ≤ j) : r' ≠ r := fun e => h (e ▸ clob_stk hj hd)

/-- The code of `rd := rd op rm`. -/
theorem sim_binOp {op : BinOp} {d : Nat} {rd rm : GPR} {c : Array Instr} {x y : Word}
    (hd : stkRegs[d]? = some rd) (hm : stkRegs[d + 1]? = some rm)
    (h : binOp op rd rm = .ok c) (hc : CodeAt p a (c.toList ++ rest))
    (hpc : s.rip = a) (hl : s.ms = none)
    (hx : s.regs.get rd = x.toBitVec) (hy : s.regs.get rm = y.toBitVec) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 (lenL c.toList) ∧
      t.mem = s.mem ∧ t.regs.get rd = (op.apply x y).toBitVec ∧ RegsKeep d s t := by
  have hdm : rd ≠ rm := fun e => by have := stk_inj hd (e ▸ hm); omega
  obtain ⟨hd1, hd2, hd3, -, -⟩ := stk_ne hd
  obtain ⟨hm1, hm2, hm3, -, -⟩ := stk_ne hm
  have keep : ∀ r, ¬ Clob d r → GPR.rax ≠ r ∧ GPR.rcx ≠ r ∧ GPR.rdx ≠ r ∧ rd ≠ r :=
    fun r hr => ⟨(nclob hr).1, (nclob hr).2.1, (nclob hr).2.2, nclob_stk hr hd (Nat.le_refl d)⟩
  cases op with
  | add =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    obtain ⟨t, h0, h1, h2, h3, h4⟩ := r_add hc hpc hl
    refine ⟨t, h0, h1, by rw [h2]; addr, h4, by simp [h3, hx, hy, BinOp.apply], fun r hr => ?_⟩
    rw [h3, Regs.get_set_ne _ _ _ _ (keep r hr).2.2.2]
  | sub =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    obtain ⟨t, h0, h1, h2, h3, h4, -⟩ := r_sub hc hpc hl
    refine ⟨t, h0, h1, by rw [h2]; addr, h4, by simp [h3, hx, hy, BinOp.apply], fun r hr => ?_⟩
    rw [h3, Regs.get_set_ne _ _ _ _ (keep r hr).2.2.2]
  | and =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    obtain ⟨t, h0, h1, h2, h3, h4⟩ := r_and hc hpc hl
    refine ⟨t, h0, h1, by rw [h2]; addr, h4, by simp [h3, hx, hy, BinOp.apply], fun r hr => ?_⟩
    rw [h3, Regs.get_set_ne _ _ _ _ (keep r hr).2.2.2]
  | or =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    obtain ⟨t, h0, h1, h2, h3, h4⟩ := r_or hc hpc hl
    refine ⟨t, h0, h1, by rw [h2]; addr, h4, by simp [h3, hx, hy, BinOp.apply], fun r hr => ?_⟩
    rw [h3, Regs.get_set_ne _ _ _ _ (keep r hr).2.2.2]
  | xor =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    obtain ⟨t, h0, h1, h2, h3, h4⟩ := r_xor hc hpc hl
    refine ⟨t, h0, h1, by rw [h2]; addr, h4, by simp [h3, hx, hy, BinOp.apply], fun r hr => ?_⟩
    rw [h3, Regs.get_set_ne _ _ _ _ (keep r hr).2.2.2]
  | mul =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    obtain ⟨t, h0, h1, h2, h3, h4⟩ := r_imul hc hpc hl
    refine ⟨t, h0, h1, by rw [h2]; addr, h4, by simp [h3, hx, hy, BinOp.apply], fun r hr => ?_⟩
    rw [h3, Regs.get_set_ne _ _ _ _ (keep r hr).2.2.2]
  | mulhi =>
    obtain ⟨l1, l2, l3, hc1⟩ := inss3 h
    rw [hc1] at hc ⊢
    simp only [List.cons_append, List.nil_append] at hc
    obtain ⟨t1, s1, m1, p1, g1, e1, -⟩ := r_movRR hc hpc hl
    obtain ⟨t2, s2, m2, p2, g2, e2⟩ := r_mul hc.tail p1 m1
    obtain ⟨t3, s3, m3, p3, g3, e3, -⟩ := r_movRR hc.tail.tail p2 m2
    refine ⟨t3, s1.trans (s2.trans s3), m3, by rw [p3]; addr, by rw [e3, e2, e1], ?_,
      fun r hr => ?_⟩
    · rw [g3, g2, g1]
      simp [Ne.symm hm1, hx, hy, BinOp.apply]
      rfl
    · obtain ⟨k1, k2, k3, k4⟩ := keep r hr
      rw [g3, g2, g1]
      simp [k1, k3, k4]
  | shl =>
    obtain ⟨l1, l2, hc1⟩ := inss2 h
    rw [hc1] at hc ⊢
    simp only [List.cons_append, List.nil_append] at hc
    obtain ⟨t1, s1, m1, p1, g1, e1, -⟩ := r_movRR hc hpc hl
    obtain ⟨t2, s2, m2, p2, g2, e2⟩ := r_shift hc.tail p1 m1
    refine ⟨t2, s1.trans s2, m2, by rw [p2]; addr, by rw [e2, e1], ?_, fun r hr => ?_⟩
    · rw [g2, g1]
      simp [Ne.symm hd2, hx, hy, BinOp.apply, shiftRes]
    · obtain ⟨k1, k2, k3, k4⟩ := keep r hr
      rw [g2, g1]
      simp [k2, k4]
  | shr =>
    obtain ⟨l1, l2, hc1⟩ := inss2 h
    rw [hc1] at hc ⊢
    simp only [List.cons_append, List.nil_append] at hc
    obtain ⟨t1, s1, m1, p1, g1, e1, -⟩ := r_movRR hc hpc hl
    obtain ⟨t2, s2, m2, p2, g2, e2⟩ := r_shift hc.tail p1 m1
    refine ⟨t2, s1.trans s2, m2, by rw [p2]; addr, by rw [e2, e1], ?_, fun r hr => ?_⟩
    · rw [g2, g1]
      simp [Ne.symm hd2, hx, hy, BinOp.apply, shiftRes]
    · obtain ⟨k1, k2, k3, k4⟩ := keep r hr
      rw [g2, g1]
      simp [k2, k4]
  | sar =>
    obtain ⟨l1, l2, hc1⟩ := inss2 h
    rw [hc1] at hc ⊢
    simp only [List.cons_append, List.nil_append] at hc
    obtain ⟨t1, s1, m1, p1, g1, e1, -⟩ := r_movRR hc hpc hl
    obtain ⟨t2, s2, m2, p2, g2, e2⟩ := r_shift hc.tail p1 m1
    refine ⟨t2, s1.trans s2, m2, by rw [p2]; addr, by rw [e2, e1], ?_, fun r hr => ?_⟩
    · rw [g2, g1]
      simp [Ne.symm hd2, hx, hy, BinOp.apply, shiftRes, sarW]
    · obtain ⟨k1, k2, k3, k4⟩ := keep r hr
      rw [g2, g1]
      simp [k2, k4]
  | div =>
    simp only [binOp, bind_ok, pure_ok] at h
    obtain ⟨dv, hdv, c1, hc1, c2, hc2, rfl⟩ := h
    obtain ⟨y1, y2, y3, hy'⟩ := inss3 hdv
    obtain ⟨l1, l2, l3, hx'⟩ := inss3 hc1
    obtain ⟨l4, hz'⟩ := inss1 hc2
    have hrel : rel (bytes dv : Int) = BitVec.ofNat 64 (lenL dv.toList) := by
      rw [rel_nat, bytes_eq]
    rw [hy'] at hrel
    simp only [Array.toList_append, hx', hy', hz', List.cons_append, List.nil_append] at hc ⊢
    obtain ⟨t1, s1, m1, p1, g1, e1⟩ := r_zero hc hpc hl
    obtain ⟨t2, s2, m2, p2, g2, e2, f2⟩ := r_test hc.tail p1 m1
    obtain ⟨t3, s3, m3, p3, g3, e3, -⟩ := r_jcc (skip := [_, _, _]) (rest := _ :: rest) hrel
      hc.tail.tail p2 m2
    have hrm : t1.regs.get rm = y.toBitVec := by rw [g1, Regs.get_set_ne _ _ _ _ (Ne.symm hm1), hy]
    rw [f2, hrm] at p3
    by_cases hy0 : y = 0
    · have hjmp : decide (y.toBitVec = 0) = true := by simp [hy0]
      simp only [hjmp, ↓reduceIte] at p3
      have hc4 := (CodeAt.right (l1 := [_, _, _]) hc.tail.tail.tail)
      obtain ⟨t4, s4, m4, p4, g4, e4, -⟩ := r_movRR hc4 p3 m3
      refine ⟨t4, s1.trans (s2.trans (s3.trans s4)), m4, by rw [p4]; addr,
        by rw [e4, e3, e2, e1], ?_, fun r hr => ?_⟩
      · rw [g4, g3, g2, g1]
        simp [hy0, BinOp.apply]
      · obtain ⟨k1, k2, k3, k4⟩ := keep r hr
        rw [g4, g3, g2, g1]
        simp [k1, k4]
    · have hjmp : decide (y.toBitVec = 0) = false := by
        rw [decide_eq_false_iff_not, word_zero]; exact hy0
      rw [hjmp] at p3
      simp only [Bool.false_eq_true, ↓reduceIte] at p3
      have hc' := hc.tail.tail.tail
      obtain ⟨t4, s4, m4, p4, g4, e4, -⟩ := r_movRR hc' p3 m3
      obtain ⟨t5, s5, m5, p5, g5, e5⟩ := r_zero hc'.tail p4 m4
      have h5rdx : t5.regs.get .rdx = 0 := by rw [g5]; simp
      have h5rm : t5.regs.get rm = y.toBitVec := by
        rw [g5, g4, g3, g2]; simp [Ne.symm hm1, Ne.symm hm3, hrm]
      have h5rax : t5.regs.get .rax = x.toBitVec := by
        rw [g5, g4, g3, g2, g1]; simp [Ne.symm hd1, hx]
      obtain ⟨t6, s6, m6, p6, g6, e6⟩ := r_div hc'.tail.tail p5 m5 h5rdx
        (by rw [h5rm]; exact fun e => hy0 ((word_zero y).1 e))
      obtain ⟨t7, s7, m7, p7, g7, e7, -⟩ := r_movRR hc'.tail.tail.tail p6 m6
      refine ⟨t7, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7))))), m7,
        by rw [p7]; addr, by rw [e7, e6, e5, e4, e3, e2, e1], ?_, fun r hr => ?_⟩
      · rw [g7, g6]
        simp [h5rax, h5rm, BinOp.apply]
      · obtain ⟨k1, k2, k3, k4⟩ := keep r hr
        rw [g7, g6, g5, g4, g3, g2, g1]
        simp [k1, k3, k4]
  | mod =>
    simp only [binOp, bind_ok, pure_ok] at h
    obtain ⟨dv, hdv, c1, hc1, rfl⟩ := h
    obtain ⟨y1, y2, y3, y4, hy'⟩ := inss4 hdv
    obtain ⟨l1, l2, hx'⟩ := inss2 hc1
    have hrel : rel (bytes dv : Int) = BitVec.ofNat 64 (lenL dv.toList) := by
      rw [rel_nat, bytes_eq]
    rw [hy'] at hrel
    simp only [Array.toList_append, hx', hy', List.cons_append, List.nil_append] at hc ⊢
    obtain ⟨t2, s2, m2, p2, g2, e2, f2⟩ := r_test hc hpc hl
    obtain ⟨t3, s3, m3, p3, g3, e3, -⟩ := r_jcc (skip := [_, _, _, _]) (rest := rest) hrel
      hc.tail p2 m2
    rw [f2, hy] at p3
    by_cases hy0 : y = 0
    · have hjmp : decide (y.toBitVec = 0) = true := by simp [hy0]
      simp only [hjmp, ↓reduceIte] at p3
      refine ⟨t3, s2.trans s3, m3, by rw [p3]; addr, by rw [e3, e2], ?_, fun r hr => ?_⟩
      · rw [g3, g2, hx]
        simp [hy0, BinOp.apply]
      · rw [g3, g2]
    · have hjmp : decide (y.toBitVec = 0) = false := by
        rw [decide_eq_false_iff_not, word_zero]; exact hy0
      rw [hjmp] at p3
      simp only [Bool.false_eq_true, ↓reduceIte] at p3
      have hc' := hc.tail.tail
      obtain ⟨t4, s4, m4, p4, g4, e4, -⟩ := r_movRR hc' p3 m3
      obtain ⟨t5, s5, m5, p5, g5, e5⟩ := r_zero hc'.tail p4 m4
      have h5rdx : t5.regs.get .rdx = 0 := by rw [g5]; simp
      have h5rm : t5.regs.get rm = y.toBitVec := by
        rw [g5, g4, g3, g2]; simp [Ne.symm hm1, Ne.symm hm3, hy]
      have h5rax : t5.regs.get .rax = x.toBitVec := by
        rw [g5, g4, g3, g2]; simp [hx]
      obtain ⟨t6, s6, m6, p6, g6, e6⟩ := r_div hc'.tail.tail p5 m5 h5rdx
        (by rw [h5rm]; exact fun e => hy0 ((word_zero y).1 e))
      obtain ⟨t7, s7, m7, p7, g7, e7, -⟩ := r_movRR hc'.tail.tail.tail p6 m6
      refine ⟨t7, s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))), m7,
        by rw [p7]; addr, by rw [e7, e6, e5, e4, e3, e2], ?_, fun r hr => ?_⟩
      · rw [g7, g6]
        simp [h5rax, h5rm, BinOp.apply]
      · obtain ⟨k1, k2, k3, k4⟩ := keep r hr
        rw [g7, g6, g5, g4, g3, g2]
        simp [k1, k3, k4]

/-- The code of an expression. -/
theorem simE {F : Frame} {σ : CT.State} (e : Exp) :
    ∀ {d : Nat} {code : Array Instr} {a : BitVec 64} {rest : List Instr} {s : Cpu},
    compileE F.L d e = .ok code → CodeAt p a (code.toList ++ rest) → s.rip = a →
    s.ms = none → s.regs.get .rdi = F.bb → Enc F σ s.mem →
    ∃ r t, stkRegs[d]? = some r ∧ Steps p s t ∧ t.ms = none ∧
      t.rip = a + BitVec.ofNat 64 (lenL code.toList) ∧ t.mem = s.mem ∧
      t.regs.get r = (eval σ e).toBitVec ∧ RegsKeep d s t := by
  induction e with
  | const w =>
    intro d code a rest s h hc hpc hl _ _
    obtain ⟨r, l, hr, hcode⟩ := compileE_const h
    rw [hcode] at hc ⊢
    obtain ⟨t, h0, h1, h2, h3, h4⟩ := r_movRI hc hpc hl
    refine ⟨r, t, hr, h0, h1, by rw [h2]; addr, h4, by simp [h3, eval], fun r' hr' => ?_⟩
    rw [h3, Regs.get_set_ne _ _ _ _ (nclob_stk hr' hr (Nat.le_refl d))]
  | var v =>
    intro d code a rest s h hc hpc hl hdi henc
    obtain ⟨r, k, l, hr, hk, hcode⟩ := compileE_var h
    rw [hcode] at hc ⊢
    obtain ⟨t, h0, h1, h2, h3, h4, -⟩ := r_movRM hc hpc hl rfl
    refine ⟨r, t, hr, h0, h1, by rw [h2]; addr, h4, ?_, fun r' hr' => ?_⟩
    · rw [h3, Regs.get_set_same, addr_blockAt, hdi]
      exact henc.1 v k hk
    · rw [h3, Regs.get_set_ne _ _ _ _ (nclob_stk hr' hr (Nat.le_refl d))]
  | bin op x y ihx ihy =>
    intro d code a rest s h hc hpc hl hdi henc
    obtain ⟨ca, cb, rd, rm, cop, ha, hb, hd, hm, hop, hcode⟩ := compileE_bin h
    rw [hcode] at hc ⊢
    simp only [List.append_assoc] at hc
    obtain ⟨r1, t1, hr1, s1, m1, p1, e1, v1, k1⟩ := ihx ha hc hpc hl hdi henc
    have e1' : r1 = rd := Option.some.inj (hr1.symm.trans hd)
    subst e1'
    have hdi1 : t1.regs.get .rdi = F.bb := (k1 _ not_clob_rdi).trans hdi
    obtain ⟨r2, t2, hr2, s2, m2, p2, e2, v2, k2⟩ :=
      ihy hb (CodeAt.right hc) p1 m1 hdi1 (e1 ▸ henc)
    have e2' : r2 = rm := Option.some.inj (hr2.symm.trans hm)
    subst e2'
    have hx2 : t2.regs.get r1 = (eval σ x).toBitVec :=
      (k2 _ (not_clob_stk hd (Nat.lt_succ_self d))).trans v1
    obtain ⟨t3, s3, m3, p3, e3, v3, k3⟩ :=
      sim_binOp hd hm hop (CodeAt.right (CodeAt.right hc)) p2 m2 hx2 v2
    refine ⟨r1, t3, hd, s1.trans (s2.trans s3), m3, by rw [p3]; addr,
      by rw [e3, e2, e1], v3, k1.trans ((k2.mono (Nat.le_succ d)).trans k3)⟩
  | un op x ihx =>
    intro d code a rest s h hc hpc hl hdi henc
    obtain ⟨ca, rd, i, ha, hd, hi, hcode⟩ := compileE_un h
    rw [hcode] at hc ⊢
    simp only [List.append_assoc] at hc
    obtain ⟨r1, t1, hr1, s1, m1, p1, e1, v1, k1⟩ := ihx ha hc hpc hl hdi henc
    have e1' : r1 = rd := Option.some.inj (hr1.symm.trans hd)
    subst e1'
    have hc2 := CodeAt.right hc
    simp only [unOp] at hi
    cases op with
    | not =>
      obtain ⟨l, rfl⟩ := ins1 hi
      obtain ⟨t2, s2, m2, p2, g2, e2⟩ := r_not hc2 p1 m1
      refine ⟨r1, t2, hd, s1.trans s2, m2, by rw [p2]; addr, by rw [e2, e1], ?_,
        k1.trans fun r' hr' => ?_⟩
      · rw [g2, Regs.get_set_same, v1]; simp [eval, UnOp.apply]
      · rw [g2, Regs.get_set_ne _ _ _ _ (nclob_stk hr' hd (Nat.le_refl d))]
    | neg =>
      obtain ⟨l, rfl⟩ := ins1 hi
      obtain ⟨t2, s2, m2, p2, g2, e2⟩ := r_neg hc2 p1 m1
      refine ⟨r1, t2, hd, s1.trans s2, m2, by rw [p2]; addr, by rw [e2, e1], ?_,
        k1.trans fun r' hr' => ?_⟩
      · rw [g2, Regs.get_set_same, v1]; simp [eval, UnOp.apply]
      · rw [g2, Regs.get_set_ne _ _ _ _ (nclob_stk hr' hd (Nat.le_refl d))]

end X64.Proof
