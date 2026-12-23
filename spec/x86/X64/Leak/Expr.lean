import X64.Leak.Step
import X64.Leak.IR
import X64.Proof.StmtCode

/-!
# Expressions, two runs at a time

`Run1 env s evs Q`: whatever unspecified values it takes, the run from `s` yields the events
`evs`, one per step, and ends in a state with `Q`. The lemmas for straight-line code
(`run_binOp`) give the events as a term in what the two runs share: the addresses of the
instructions, the block's address and, for a division, its operands. `Run1.both` then puts two
such runs together into `Both`.

`simE` runs the code of an expression from two states at its start, with `rdi` pointing at
blocks that hold two IR states whose IR traces for the expression are equal. Both runs reach the
end of the code with the same events, leave memory as it was, leave the expression's value in
the register of depth `d` and write no register outside `Clob d`. The only events that carry a
value are the divisions': the standard observer is shown the dividend and the divisor, and the
IR trace under `LeakModel.std` records the same two words, so the two runs show the same.
-/

namespace X64.Leak

open X86 CT
open X64.Proof (Frame Clob Clob.mono stk_ne stk_inj inss1 inss2 inss3 inss4 ins1 compileE_const
  compileE_var compileE_bin compileE_un clob_rax clob_rcx clob_rdx clob_stk not_clob_stk
  not_clob_rdi not_clob_rsp lenL lenL_cons lenL_nil lenL_append ofNat_add_assoc bytes_eq rel_nat
  addr_eq word_zero bind_ok pure_ok)

variable {env : Env}

/-! ## Runs with given events -/

/-- Whatever the unspecified values, the run from `s` yields `evs` and ends in a state with `Q`. -/
def Run1 (env : Env) (s : MState) (evs : List Ev) (Q : MState → Prop) : Prop :=
  ∀ u : Nat → Isa.Core.Loc → W, ∃ t, Isa.Core.run env evs.length u s = some (t, evs) ∧ Q t

theorem Run1.nil {s : MState} {Q : MState → Prop} (h : Q s) : Run1 env s [] Q :=
  fun _ => ⟨s, rfl, h⟩

theorem Run1.cons {s : MState} {e : Ev} {evs : List Ev} {Q Q' : MState → Prop}
    (h : Step1 env s e Q) (k : ∀ t, Q t → Run1 env t evs Q') : Run1 env s (e :: evs) Q' := by
  intro u
  obtain ⟨t, ht, q⟩ := h (u 0)
  obtain ⟨t', ht', q'⟩ := k t q (fun i => u (i + 1))
  exact ⟨t', by simp [List.length_cons, run_succ, ht, ht'], q'⟩

theorem Run1.append {s : MState} {evs1 evs2 : List Ev} {Q Q' : MState → Prop}
    (h : Run1 env s evs1 Q) (k : ∀ t, Q t → Run1 env t evs2 Q') :
    Run1 env s (evs1 ++ evs2) Q' := by
  intro u
  obtain ⟨t, ht, q⟩ := h u
  obtain ⟨t', ht', q'⟩ := k t q (fun i => u (i + evs1.length))
  refine ⟨t', ?_, q'⟩
  rw [List.length_append, run_add, ht]
  simp [ht']

theorem Run1.mono {s : MState} {evs : List Ev} {Q Q' : MState → Prop} (h : Run1 env s evs Q)
    (k : ∀ t, Q t → Q' t) : Run1 env s evs Q' := fun u =>
  let ⟨t, ht, q⟩ := h u
  ⟨t, ht, k t q⟩

theorem Run1.both {s1 s2 : MState} {evs : List Ev} {Q1 Q2 : MState → Prop}
    (h1 : Run1 env s1 evs Q1) (h2 : Run1 env s2 evs Q2) :
    Both env s1 s2 fun t1 t2 => Q1 t1 ∧ Q2 t2 := fun u1 u2 =>
  let ⟨t1, r1, q1⟩ := h1 u1
  let ⟨t2, r2, q2⟩ := h2 u2
  ⟨_, t1, t2, evs, r1, r2, q1, q2⟩

theorem Step1.ev {s : MState} {e e' : Ev} {Q : MState → Prop} (h : Step1 env s e Q)
    (he : e = e') : Step1 env s e' Q := he ▸ h

/-! ## Registers -/

/-- Every register the code at depth `d` does not write is the same. -/
def RegsKeep (d : Nat) (s t : MState) : Prop := ∀ r, ¬ Clob d r → R t r = R s r

theorem RegsKeep.refl (d : Nat) (s : MState) : RegsKeep d s s := fun _ _ => rfl

theorem RegsKeep.trans {d : Nat} {s t u : MState} (h1 : RegsKeep d s t) (h2 : RegsKeep d t u) :
    RegsKeep d s u := fun r hr => (h2 r hr).trans (h1 r hr)

theorem RegsKeep.mono {d d' : Nat} {s t : MState} (h : RegsKeep d' s t) (hd : d ≤ d') :
    RegsKeep d s t := fun r hr => h r fun h' => hr (Clob.mono h' hd)

theorem RegsKeep.upd {d : Nat} {A : GPR} {V : W} {s t : MState} (hA : Clob d A)
    (g : ∀ x, R t x = if x = A then V else R s x) : RegsKeep d s t := fun r hr => by
  rw [g r, if_neg fun e => hr (by rw [e]; exact hA)]

theorem RegsKeep.upd2 {d : Nat} {A B : GPR} {V1 V2 : W} {s t : MState} (hA : Clob d A)
    (hB : Clob d B) (g : ∀ x, R t x = if x = A then V1 else if x = B then V2 else R s x) :
    RegsKeep d s t := fun r hr => by
  rw [g r, if_neg fun e => hr (by rw [e]; exact hA), if_neg fun e => hr (by rw [e]; exact hB)]

theorem RegsKeep.same {d : Nat} {s t : MState} (g : ∀ x, R t x = R s x) : RegsKeep d s t :=
  fun r _ => g r

theorem RegsKeep.reg {d : Nat} {s t : MState} (g : t.reg = s.reg) : RegsKeep d s t :=
  fun r _ => by simp only [R, g]

theorem R_of_reg {s t : MState} (g : t.reg = s.reg) (x : GPR) : R t x = R s x := by
  simp only [R, g]

theorem upd_same {s t : MState} {A : GPR} {V : W} (g : ∀ x, R t x = if x = A then V else R s x) :
    R t A = V := by rw [g, if_pos rfl]

theorem upd_ne {s t : MState} {A x : GPR} {V : W} (g : ∀ x, R t x = if x = A then V else R s x)
    (h : x ≠ A) : R t x = R s x := by rw [g, if_neg h]

theorem ofBool_eq_zero (p : Prop) [Decidable p] : Isa.W.ofBool (decide p) = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [Isa.W.ofBool, h]

/-! ## One operation -/

/-- What the code of an expression at depth `d` does in one run from `s` to `t`: it ends at `e`,
leaves memory as it was and `v` in `r`, and writes no register outside `Clob d`. -/
def EOut (d : Nat) (r : GPR) (v e : W) (s t : MState) : Prop :=
  t.rip = e ∧ t.mem = s.mem ∧ R t r = v ∧ RegsKeep d s t

theorem eout1 {d : Nat} {rd : GPR} (hd : stkRegs[d]? = some rd) {s t : MState} {V v e : W}
    (hp : t.rip = e) (hm : t.mem = s.mem) (g : ∀ x, R t x = if x = rd then V else R s x)
    (hv : V = v) : EOut d rd v e s t :=
  ⟨hp, hm, by rw [upd_same g, hv], RegsKeep.upd (clob_stk hd (Nat.le_refl d)) g⟩

variable {a : W} {rest : List Instr}

/-- The code of `rd := rd op rm`, in one run. The events depend on the operands only for a
division or a remainder, the operations `LeakModel.std` says leak, and then only on the operands
`x0`, `y0` the IR trace records. -/
theorem run_binOp {op : BinOp} {d : Nat} {rd rm : GPR} {c : Array Instr}
    (hd : stkRegs[d]? = some rd) (hm : stkRegs[d + 1]? = some rm)
    (h : binOp op rd rm = .ok c) (hc : CodeAt env a (c.toList ++ rest)) (x0 y0 : Word) :
    ∃ evs, ∀ (s : MState) (x y : Word), (LeakModel.std.leaks op = true → x = x0 ∧ y = y0) →
      s.rip = a → R s rd = x.toBitVec → R s rm = y.toBitVec →
      Run1 env s evs (EOut d rd (op.apply x y).toBitVec (a + BitVec.ofNat 64 (lenL c.toList)) s) := by
  have hdm : rd ≠ rm := fun e => by have := stk_inj hd (e ▸ hm); omega
  obtain ⟨hd1, hd2, hd3, -, -⟩ := stk_ne hd
  obtain ⟨hm1, hm2, hm3, -, -⟩ := stk_ne hm
  have hcl : Clob d rd := clob_stk hd (Nat.le_refl d)
  cases op with
  | add =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    exact ⟨[ev0 a], fun s x y _ hpc hx hy => Run1.cons (r_add hc hpc) fun t ⟨p, g, m⟩ =>
      Run1.nil (eout1 hd (by rw [p]; addr) m g (by simp [hx, hy, BinOp.apply]))⟩
  | sub =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    exact ⟨[ev0 a], fun s x y _ hpc hx hy => Run1.cons (r_sub hc hpc) fun t ⟨p, g, m, _⟩ =>
      Run1.nil (eout1 hd (by rw [p]; addr) m g (by simp [hx, hy, BinOp.apply]))⟩
  | and =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    exact ⟨[ev0 a], fun s x y _ hpc hx hy => Run1.cons (r_and hc hpc) fun t ⟨p, g, m⟩ =>
      Run1.nil (eout1 hd (by rw [p]; addr) m g (by simp [hx, hy, BinOp.apply]))⟩
  | or =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    exact ⟨[ev0 a], fun s x y _ hpc hx hy => Run1.cons (r_or hc hpc) fun t ⟨p, g, m⟩ =>
      Run1.nil (eout1 hd (by rw [p]; addr) m g (by simp [hx, hy, BinOp.apply]))⟩
  | xor =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    exact ⟨[ev0 a], fun s x y _ hpc hx hy => Run1.cons (r_xor hc hpc) fun t ⟨p, g, m⟩ =>
      Run1.nil (eout1 hd (by rw [p]; addr) m g (by simp [hx, hy, BinOp.apply]))⟩
  | mul =>
    obtain ⟨l1, hc1⟩ := inss1 h
    rw [hc1] at hc ⊢
    exact ⟨[ev0 a], fun s x y _ hpc hx hy => Run1.cons (r_imul hc hpc) fun t ⟨p, g, m⟩ =>
      Run1.nil (eout1 hd (by rw [p]; addr) m g (by simp [hx, hy, BinOp.apply]))⟩
  | mulhi =>
    obtain ⟨l1, l2, l3, hc1⟩ := inss3 h
    rw [hc1] at hc ⊢
    simp only [List.cons_append, List.nil_append] at hc
    refine ⟨[ev0 a, ev0 (a + BitVec.ofNat 64 l1), ev0 (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2)],
      fun s x y _ hpc hx hy => ?_⟩
    refine Run1.cons (r_movRR hc hpc) fun t1 ⟨p1, g1, m1, _⟩ => ?_
    refine Run1.cons (r_mul hc.tail p1) fun t2 ⟨p2, g2, m2⟩ => ?_
    refine Run1.cons (r_movRR hc.tail.tail p2) fun t3 ⟨p3, g3, m3, _⟩ => Run1.nil
      ⟨by rw [p3]; addr, by rw [m3, m2, m1], ?_, ?_⟩
    · simp [g3, g2, g1, hm1, hx, hy, BinOp.apply, Nat.shiftRight_eq_div_pow, UInt64.toBitVec_ofNat] <;> rfl
    · exact (RegsKeep.upd clob_rax g1).trans ((RegsKeep.upd2 clob_rdx clob_rax g2).trans
        (RegsKeep.upd hcl g3))
  | shl =>
    obtain ⟨l1, l2, hc1⟩ := inss2 h
    rw [hc1] at hc ⊢
    simp only [List.cons_append, List.nil_append] at hc
    refine ⟨[ev0 a, ev0 (a + BitVec.ofNat 64 l1)], fun s x y _ hpc hx hy => ?_⟩
    refine Run1.cons (r_movRR hc hpc) fun t1 ⟨p1, g1, m1, _⟩ => ?_
    refine Run1.cons (r_shift hc.tail p1) fun t2 ⟨p2, g2, m2⟩ => Run1.nil
      ⟨by rw [p2]; addr, by rw [m2, m1], ?_, ?_⟩
    · simp [g2, g1, hd2, hx, hy, BinOp.apply, shiftV]
    · exact (RegsKeep.upd clob_rcx g1).trans (RegsKeep.upd hcl g2)
  | shr =>
    obtain ⟨l1, l2, hc1⟩ := inss2 h
    rw [hc1] at hc ⊢
    simp only [List.cons_append, List.nil_append] at hc
    refine ⟨[ev0 a, ev0 (a + BitVec.ofNat 64 l1)], fun s x y _ hpc hx hy => ?_⟩
    refine Run1.cons (r_movRR hc hpc) fun t1 ⟨p1, g1, m1, _⟩ => ?_
    refine Run1.cons (r_shift hc.tail p1) fun t2 ⟨p2, g2, m2⟩ => Run1.nil
      ⟨by rw [p2]; addr, by rw [m2, m1], ?_, ?_⟩
    · simp [g2, g1, hd2, hx, hy, BinOp.apply, shiftV]
    · exact (RegsKeep.upd clob_rcx g1).trans (RegsKeep.upd hcl g2)
  | sar =>
    obtain ⟨l1, l2, hc1⟩ := inss2 h
    rw [hc1] at hc ⊢
    simp only [List.cons_append, List.nil_append] at hc
    refine ⟨[ev0 a, ev0 (a + BitVec.ofNat 64 l1)], fun s x y _ hpc hx hy => ?_⟩
    refine Run1.cons (r_movRR hc hpc) fun t1 ⟨p1, g1, m1, _⟩ => ?_
    refine Run1.cons (r_shift hc.tail p1) fun t2 ⟨p2, g2, m2⟩ => Run1.nil
      ⟨by rw [p2]; addr, by rw [m2, m1], ?_, ?_⟩
    · simp [g2, g1, hd2, hx, hy, BinOp.apply, shiftV, sarW]
    · exact (RegsKeep.upd clob_rcx g1).trans (RegsKeep.upd hcl g2)
  | div =>
    simp only [binOp, bind_ok, pure_ok] at h
    obtain ⟨dv, hdv, c1, hc1, c2, hc2, rfl⟩ := h
    obtain ⟨k1, k2, k3, hy'⟩ := inss3 hdv
    obtain ⟨l1, l2, l3, hx'⟩ := inss3 hc1
    obtain ⟨l4, hz'⟩ := inss1 hc2
    have hrel : rel (bytes dv : Int) = BitVec.ofNat 64 (lenL dv.toList) := by
      rw [rel_nat, bytes_eq]
    rw [hy'] at hrel
    simp only [Array.toList_append, hx', hy', hz', List.cons_append, List.nil_append] at hc ⊢
    by_cases hy0 : y0 = 0
    · refine ⟨[ev0 a, ev0 (a + BitVec.ofNat 64 l1),
        ev0 (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2),
        ev0 (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 +
          BitVec.ofNat 64 (lenL [⟨.mov .q (reg .rax) (reg rd), k1⟩,
            ⟨.bin .xor .q (reg .rdx) (reg .rdx), k2⟩, ⟨.muldiv .div .q (reg rm), k3⟩]))],
        fun s x y hl hpc hx hy => ?_⟩
      obtain ⟨rfl, rfl⟩ := hl rfl
      refine Run1.cons (r_zero hc hpc) fun t1 ⟨p1, g1, m1⟩ => ?_
      refine Run1.cons (r_test hc.tail p1) fun t2 ⟨p2, g2, m2, f2⟩ => ?_
      refine Run1.cons (r_je hc.tail.tail p2) fun t3 ⟨p3, g3, m3⟩ => ?_
      have hrm : R t1 rm = y.toBitVec := by rw [upd_ne g1 hm1, hy]
      rw [f2, hrm, hy0, hrel] at p3
      simp [Isa.W.ofBool] at p3
      have hc4 := CodeAt.right (l1 := [_, _, _]) hc.tail.tail.tail
      refine Run1.cons (r_movRR hc4 p3) fun t4 ⟨p4, g4, m4, _⟩ =>
        Run1.nil ⟨by rw [p4]; addr, by rw [m4, m3, m2, m1], ?_, ?_⟩
      · simp [g4, R_of_reg g3, g2, g1, hy0, BinOp.apply]
      · exact (RegsKeep.upd clob_rax g1).trans ((RegsKeep.same g2).trans
          ((RegsKeep.reg g3).trans (RegsKeep.upd hcl g4)))
    · refine ⟨[ev0 a, ev0 (a + BitVec.ofNat 64 l1),
        ev0 (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2),
        ev0 (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3),
        ev0 (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 +
          BitVec.ofNat 64 k1),
        ⟨a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 + BitVec.ofNat 64 k1 +
          BitVec.ofNat 64 k2, 0, 0, false, [0, x0.toBitVec, y0.toBitVec]⟩,
        ev0 (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 +
          BitVec.ofNat 64 k1 + BitVec.ofNat 64 k2 + BitVec.ofNat 64 k3)],
        fun s x y hl hpc hx hy => ?_⟩
      obtain ⟨rfl, rfl⟩ := hl rfl
      refine Run1.cons (r_zero hc hpc) fun t1 ⟨p1, g1, m1⟩ => ?_
      refine Run1.cons (r_test hc.tail p1) fun t2 ⟨p2, g2, m2, f2⟩ => ?_
      refine Run1.cons (r_je hc.tail.tail p2) fun t3 ⟨p3, g3, m3⟩ => ?_
      have hrm : R t1 rm = y.toBitVec := by rw [upd_ne g1 hm1, hy]
      have hz : Isa.W.ofBool (decide (y.toBitVec = 0)) = 0 :=
        (ofBool_eq_zero _).2 fun e => hy0 ((word_zero y).1 e)
      rw [f2, hrm, if_pos hz] at p3
      have hc4 := hc.tail.tail.tail
      refine Run1.cons (r_movRR hc4 p3) fun t4 ⟨p4, g4, m4, _⟩ => ?_
      refine Run1.cons (r_zero hc4.tail p4) fun t5 ⟨p5, g5, m5⟩ => ?_
      have e5 : R t5 .rdx = 0 ∧ R t5 .rax = x.toBitVec ∧ R t5 rm = y.toBitVec := by
        simp [g5, g4, R_of_reg g3, g2, g1, hd1, hm1, hm3, hx, hy]
      have hne : R t5 rm ≠ 0 := by rw [e5.2.2]; exact fun e => hy0 ((word_zero y).1 e)
      refine Run1.cons ((r_div hc4.tail.tail p5 e5.1 hne).ev
        (by rw [e5.1, e5.2.1, e5.2.2]))
        fun t6 ⟨p6, g6, m6⟩ => ?_
      refine Run1.cons (r_movRR hc4.tail.tail.tail p6) fun t7 ⟨p7, g7, m7, _⟩ =>
        Run1.nil ⟨by rw [p7]; addr, by rw [m7, m6, m5, m4, m3, m2, m1], ?_, ?_⟩
      · simp [g7, g6, e5.2.1, e5.2.2, BinOp.apply]
      · exact (RegsKeep.upd clob_rax g1).trans ((RegsKeep.same g2).trans
          ((RegsKeep.reg g3).trans ((RegsKeep.upd clob_rax g4).trans
          ((RegsKeep.upd clob_rdx g5).trans ((RegsKeep.upd2 clob_rdx clob_rax g6).trans
          (RegsKeep.upd hcl g7))))))
  | mod =>
    simp only [binOp, bind_ok, pure_ok] at h
    obtain ⟨dv, hdv, c1, hc1, rfl⟩ := h
    obtain ⟨k1, k2, k3, k4, hy'⟩ := inss4 hdv
    obtain ⟨l1, l2, hx'⟩ := inss2 hc1
    have hrel : rel (bytes dv : Int) = BitVec.ofNat 64 (lenL dv.toList) := by
      rw [rel_nat, bytes_eq]
    rw [hy'] at hrel
    simp only [Array.toList_append, hx', hy', List.cons_append, List.nil_append] at hc ⊢
    by_cases hy0 : y0 = 0
    · refine ⟨[ev0 a, ev0 (a + BitVec.ofNat 64 l1)], fun s x y hl hpc hx hy => ?_⟩
      obtain ⟨rfl, rfl⟩ := hl rfl
      refine Run1.cons (r_test hc hpc) fun t1 ⟨p1, g1, m1, f1⟩ => ?_
      refine Run1.cons (r_je hc.tail p1) fun t2 ⟨p2, g2, m2⟩ => ?_
      rw [f1, hy, hy0] at p2
      simp [Isa.W.ofBool] at p2
      refine Run1.nil ⟨?_, by rw [m2, m1], ?_, (RegsKeep.same g1).trans (RegsKeep.reg g2)⟩
      · rw [p2, hrel]; addr
      · simp [R_of_reg g2, g1, hx, hy0, BinOp.apply]
    · refine ⟨[ev0 a, ev0 (a + BitVec.ofNat 64 l1),
        ev0 (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2),
        ev0 (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 k1),
        ⟨a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 k1 + BitVec.ofNat 64 k2,
          0, 0, false, [0, x0.toBitVec, y0.toBitVec]⟩,
        ev0 (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 k1 +
          BitVec.ofNat 64 k2 + BitVec.ofNat 64 k3)],
        fun s x y hl hpc hx hy => ?_⟩
      obtain ⟨rfl, rfl⟩ := hl rfl
      refine Run1.cons (r_test hc hpc) fun t1 ⟨p1, g1, m1, f1⟩ => ?_
      refine Run1.cons (r_je hc.tail p1) fun t2 ⟨p2, g2, m2⟩ => ?_
      have hz : Isa.W.ofBool (decide (y.toBitVec = 0)) = 0 :=
        (ofBool_eq_zero _).2 fun e => hy0 ((word_zero y).1 e)
      rw [f1, hy, if_pos hz] at p2
      have hc4 := hc.tail.tail
      refine Run1.cons (r_movRR hc4 p2) fun t3 ⟨p3, g3, m3, _⟩ => ?_
      refine Run1.cons (r_zero hc4.tail p3) fun t4 ⟨p4, g4, m4⟩ => ?_
      have e4 : R t4 .rdx = 0 ∧ R t4 .rax = x.toBitVec ∧ R t4 rm = y.toBitVec := by
        simp [g4, g3, R_of_reg g2, g1, hd1, hm1, hm3, hx, hy]
      have hne : R t4 rm ≠ 0 := by rw [e4.2.2]; exact fun e => hy0 ((word_zero y).1 e)
      refine Run1.cons ((r_div hc4.tail.tail p4 e4.1 hne).ev
        (by rw [e4.1, e4.2.1, e4.2.2]))
        fun t5 ⟨p5, g5, m5⟩ => ?_
      refine Run1.cons (r_movRR hc4.tail.tail.tail p5) fun t6 ⟨p6, g6, m6, _⟩ =>
        Run1.nil ⟨by rw [p6]; addr, by rw [m6, m5, m4, m3, m2, m1], ?_, ?_⟩
      · simp [g6, g5, e4.2.1, e4.2.2, BinOp.apply]
      · exact (RegsKeep.same g1).trans ((RegsKeep.reg g2).trans
          ((RegsKeep.upd clob_rax g3).trans ((RegsKeep.upd clob_rdx g4).trans
          ((RegsKeep.upd2 clob_rdx clob_rax g5).trans (RegsKeep.upd hcl g6)))))

/-! ## Expressions -/

/-- The code of an expression, in two runs from states that hold `σ1` and `σ2`, whose IR traces
for the expression are equal. -/
theorem simE {F : Frame} {σ1 σ2 : CT.State} (e : Exp) :
    ∀ {d : Nat} {code : Array Instr} {a : W} {rest : List Instr} {s1 s2 : MState},
    compileE F.L d e = .ok code → CodeAt env a (code.toList ++ rest) →
    s1.rip = a → s2.rip = a → R s1 .rdi = F.bb → R s2 .rdi = F.bb →
    Enc F σ1 s1.mem → Enc F σ2 s2.mem → (evalE .std σ1 e).2 = (evalE .std σ2 e).2 →
    ∃ r, stkRegs[d]? = some r ∧ Both env s1 s2 fun t1 t2 =>
      EOut d r (eval σ1 e).toBitVec (a + BitVec.ofNat 64 (lenL code.toList)) s1 t1 ∧
      EOut d r (eval σ2 e).toBitVec (a + BitVec.ofNat 64 (lenL code.toList)) s2 t2 := by
  induction e with
  | const w =>
    intro d code a rest s1 s2 h hc hp1 hp2 _ _ _ _ _
    obtain ⟨r, l, hr, hcode⟩ := compileE_const h
    rw [hcode] at hc ⊢
    have one : ∀ (s : MState) (σ : CT.State), s.rip = a → Run1 env s [ev0 a]
        (EOut d r (eval σ (.const w)).toBitVec (a + BitVec.ofNat 64 (lenL [⟨.mov .q (.reg r)
          (.imm (BitVec.ofNat 64 w.toNat)), l⟩])) s) := fun s σ hp =>
      Run1.cons (r_movRI hc hp) fun t ⟨p, g, m⟩ =>
        Run1.nil (eout1 hr (by rw [p]; addr) m g (by simp [eval]))
    exact ⟨r, hr, Run1.both (one s1 σ1 hp1) (one s2 σ2 hp2)⟩
  | var v =>
    intro d code a rest s1 s2 h hc hp1 hp2 hdi1 hdi2 he1 he2 _
    obtain ⟨r, k, l, hr, hk, hcode⟩ := compileE_var h
    rw [hcode] at hc ⊢
    have one : ∀ (s : MState) (σ : CT.State), s.rip = a → R s .rdi = F.bb → Enc F σ s.mem →
        Run1 env s [⟨a, F.bb + BitVec.ofNat 64 (8 * k), 8, false, []⟩]
          (EOut d r (eval σ (.var v)).toBitVec (a + BitVec.ofNat 64 (lenL [⟨.mov .q (.reg r)
            (.mem (loadAt (blockAt (8 * k)))), l⟩])) s) := fun s σ hp hdi he =>
      Run1.cons ((r_load hc hp).ev (by rw [hdi])) fun t ⟨p, g, m, _⟩ =>
        Run1.nil (eout1 hr (by rw [p]; addr) m g (by rw [hdi]; exact he.1 v k hk))
    exact ⟨r, hr, Run1.both (one s1 σ1 hp1 hdi1 he1) (one s2 σ2 hp2 hdi2 he2)⟩
  | bin op x y ihx ihy =>
    intro d code a rest s1 s2 h hc hp1 hp2 hdi1 hdi2 he1 he2 hobs
    obtain ⟨ca, cb, rd, rm, cop, ha, hb, hd, hm, hop, hcode⟩ := compileE_bin h
    obtain ⟨ho1, ho2, ho3⟩ := evalE_obs_bin hobs
    rw [hcode] at hc ⊢
    simp only [List.append_assoc] at hc
    obtain ⟨r1, hr1, hx⟩ := ihx ha hc hp1 hp2 hdi1 hdi2 he1 he2 ho1
    obtain rfl : r1 = rd := Option.some.inj (hr1.symm.trans hd)
    refine ⟨r1, hd, hx.trans fun t1 t2 ⟨⟨p1, m1, v1, k1⟩, ⟨p2, m2, v2, k2⟩⟩ => ?_⟩
    obtain ⟨r2, hr2, hy⟩ := ihy hb (CodeAt.right hc) p1 p2
      (by rw [k1 _ not_clob_rdi, hdi1]) (by rw [k2 _ not_clob_rdi, hdi2])
      (m1 ▸ he1) (m2 ▸ he2) ho2
    obtain rfl : r2 = rm := Option.some.inj (hr2.symm.trans hm)
    refine hy.trans fun u1 u2 ⟨⟨q1, n1, w1, j1⟩, ⟨q2, n2, w2, j2⟩⟩ => ?_
    obtain ⟨evs, hev⟩ := run_binOp hd hm hop (CodeAt.right (CodeAt.right hc))
      (eval σ1 x) (eval σ1 y)
    have fin : ∀ (s t u z : MState) (σ : CT.State),
        EOut d r1 (eval σ x).toBitVec (a + BitVec.ofNat 64 (lenL ca.toList)) s t →
        EOut (d + 1) r2 (eval σ y).toBitVec
          (a + BitVec.ofNat 64 (lenL ca.toList) + BitVec.ofNat 64 (lenL cb.toList)) t u →
        EOut d r1 (op.apply (eval σ x) (eval σ y)).toBitVec
          (a + BitVec.ofNat 64 (lenL ca.toList) + BitVec.ofNat 64 (lenL cb.toList) +
            BitVec.ofNat 64 (lenL cop.toList)) u z →
        EOut d r1 (eval σ (.bin op x y)).toBitVec
          (a + BitVec.ofNat 64 (lenL (ca.toList ++ cb.toList ++ cop.toList))) s z :=
      fun s t u z σ ⟨_, m1, _, k1⟩ ⟨_, m2, _, k2⟩ ⟨p3, m3, v3, k3⟩ =>
        ⟨by rw [p3]; addr, by rw [m3, m2, m1], v3, k1.trans ((k2.mono (Nat.le_succ d)).trans k3)⟩
    have hx1 : R u1 r1 = (eval σ1 x).toBitVec :=
      (j1 _ (not_clob_stk hd (Nat.lt_succ_self d))).trans v1
    have hx2 : R u2 r1 = (eval σ2 x).toBitVec :=
      (j2 _ (not_clob_stk hd (Nat.lt_succ_self d))).trans v2
    exact (Run1.both (hev u1 _ _ (fun _ => ⟨rfl, rfl⟩) q1 hx1 w1)
      (hev u2 _ _ (fun h => ⟨(ho3 h).1.symm, (ho3 h).2.symm⟩) q2 hx2 w2)).mono
      fun z1 z2 ⟨o1, o2⟩ => ⟨fin _ _ _ _ _ ⟨p1, m1, v1, k1⟩ ⟨q1, n1, w1, j1⟩ o1,
        fin _ _ _ _ _ ⟨p2, m2, v2, k2⟩ ⟨q2, n2, w2, j2⟩ o2⟩
  | un op x ihx =>
    intro d code a rest s1 s2 h hc hp1 hp2 hdi1 hdi2 he1 he2 hobs
    obtain ⟨ca, rd, i, ha, hd, hi, hcode⟩ := compileE_un h
    rw [hcode] at hc ⊢
    simp only [List.append_assoc] at hc
    obtain ⟨r1, hr1, hx⟩ := ihx ha hc hp1 hp2 hdi1 hdi2 he1 he2 hobs
    obtain rfl : r1 = rd := Option.some.inj (hr1.symm.trans hd)
    have hc2 := CodeAt.right hc
    simp only [unOp] at hi
    refine ⟨r1, hd, hx.trans fun t1 t2 ⟨o1, o2⟩ => ?_⟩
    have hcl : Clob d r1 := clob_stk hd (Nat.le_refl d)
    cases op with
    | not =>
      obtain ⟨l, rfl⟩ := ins1 hi
      have one : ∀ (s t : MState) (σ : CT.State),
          EOut d r1 (eval σ x).toBitVec (a + BitVec.ofNat 64 (lenL ca.toList)) s t →
          Run1 env t [ev0 (a + BitVec.ofNat 64 (lenL ca.toList))] (EOut d r1
            (eval σ (.un .not x)).toBitVec (a + BitVec.ofNat 64 (lenL (ca.toList ++
              [⟨.un .not .q (reg r1), l⟩]))) s) := fun s t σ ⟨p1, m1, v1, k1⟩ =>
        Run1.cons (r_not hc2 p1) fun z ⟨p, g, m⟩ => Run1.nil ⟨by rw [p]; addr, by rw [m, m1],
          by rw [upd_same g, v1, BitVec.xor_allOnes]; simp [eval, UnOp.apply], k1.trans (RegsKeep.upd hcl g)⟩
      exact Run1.both (one _ _ _ o1) (one _ _ _ o2)
    | neg =>
      obtain ⟨l, rfl⟩ := ins1 hi
      have one : ∀ (s t : MState) (σ : CT.State),
          EOut d r1 (eval σ x).toBitVec (a + BitVec.ofNat 64 (lenL ca.toList)) s t →
          Run1 env t [ev0 (a + BitVec.ofNat 64 (lenL ca.toList))] (EOut d r1
            (eval σ (.un .neg x)).toBitVec (a + BitVec.ofNat 64 (lenL (ca.toList ++
              [⟨.un .neg .q (reg r1), l⟩]))) s) := fun s t σ ⟨p1, m1, v1, k1⟩ =>
        Run1.cons (r_neg hc2 p1) fun z ⟨p, g, m⟩ => Run1.nil ⟨by rw [p]; addr, by rw [m, m1],
          by rw [upd_same g, v1]; simp [eval, UnOp.apply], k1.trans (RegsKeep.upd hcl g)⟩
      exact Run1.both (one _ _ _ o1) (one _ _ _ o2)

end X64.Leak
