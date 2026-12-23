import X64.Proof.Stmt

/-!
# Loops

`SimR` is `SimS` with the condition on the stores and the final IR state given directly, which
is what one iteration of a loop needs: the stores of the remaining iterations and the state they
leave are `loopAll` and `runLoop` (or `whileAll` and `runWhile`) of the iterations left.

A `for` loop keeps its lower bound, its count and the number of the next iteration in the three
hidden slots of its depth. `loop_iter` runs the loop from its head with `n` iterations left, by
induction on `n`: the head loads the iteration number and the count and leaves the loop when the
first is not below the second; otherwise it sets the index variable, runs the body (which keeps
the hidden slots of depth `depth` because it runs at depth `depth + 1`), stores the next
iteration number and jumps back to the head. `simS_loop` runs the code before the head, which
evaluates the bounds and stores the three slots, then `loop_iter`.

A `while` loop keeps its remaining fuel in the first hidden slot of its depth. `whl_iter` runs it
from its head by induction on the fuel left, and `simS_whl` adds the code that stores the fuel.
-/

namespace X64.Proof

open X86 CT

def SimR (F : Frame) (p : Program) (depth : Nat) (fits : Prop) (σ' : CT.State) (s : Cpu)
    (e : BitVec 64) : Prop :=
  ∃ t, Steps p s t ∧ Outside F s.mem t.mem ∧
    ((fits ∧ t.ms = none ∧ t.rip = e ∧ RegsKeep 0 s t ∧ Enc F σ' t.mem ∧
        Keep F depth s.mem t.mem) ∨
      (¬ fits ∧ t.ms = ud2Stop))

variable {F : Frame} {p : Program}

theorem SimR.pre {depth : Nat} {fits : Prop} {σ' : CT.State} {s s' : Cpu} {e : BitVec 64}
    (h1 : Steps p s s') (h2 : Outside F s.mem s'.mem) (h3 : Keep F depth s.mem s'.mem)
    (h4 : RegsKeep 0 s s') (h : SimR F p depth fits σ' s' e) : SimR F p depth fits σ' s e := by
  obtain ⟨t, ht, ho, hr⟩ := h
  refine ⟨t, h1.trans ht, h2.trans ho, ?_⟩
  rcases hr with ⟨f, m, r, k, en, kp⟩ | hr
  · exact Or.inl ⟨f, m, r, h4.trans k, en, h3.trans kp⟩
  · exact Or.inr hr

theorem SimR.congr {depth : Nat} {fits fits' : Prop} {σ' σ'' : CT.State} {s : Cpu}
    {e : BitVec 64} (h : SimR F p depth fits σ' s e) (hf : fits ↔ fits') (hr : σ' = σ'') :
    SimR F p depth fits' σ'' s e := by
  obtain ⟨t, ht, ho, hr'⟩ := h
  refine ⟨t, ht, ho, ?_⟩
  rcases hr' with ⟨f, m, r, k, en, kp⟩ | ⟨nf, m⟩
  · exact Or.inl ⟨hf.1 f, m, r, k, hr ▸ en, kp⟩
  · exact Or.inr ⟨fun h => nf (hf.2 h), m⟩

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem iters_bv (lo hi : Word) :
    (if hi.toBitVec.toNat < lo.toBitVec.toNat then 0 else hi.toBitVec - lo.toBitVec) =
      BitVec.ofNat 64 (iters lo hi) := by
  unfold iters
  have h1 := lo.toBitVec.isLt
  have h2 := hi.toBitVec.isLt
  simp only [UInt64.toNat_toBitVec] at h1 h2
  split
  · rename_i h; simp at h; apply BitVec.eq_of_toNat_eq; simp; omega
  · rename_i h; simp at h; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem iters_lt (lo hi : Word) : iters lo hi < 2 ^ 64 := by
  unfold iters
  have h2 := hi.toBitVec.isLt
  simp only [UInt64.toNat_toBitVec] at h2
  omega

theorem lo_add (lo : Word) (k : Nat) :
    (lo + k.toUInt64).toBitVec = lo.toBitVec + BitVec.ofNat 64 k := by
  simp; rfl

theorem hid_addr {s : Cpu} (hdi : s.regs.get .rdi = F.bb) (depth j : Nat) (nr : BitVec 64) :
    (hid F.L depth j).addr s nr = F.slot (F.L.hidden + 3 * depth + j) :=
  slot_addr hdi _ nr

theorem hidL_addr {s : Cpu} (hdi : s.regs.get .rdi = F.bb) (depth j : Nat) (nr : BitVec 64) :
    (hidL F.L depth j).addr s nr = F.slot (F.L.hidden + 3 * depth + j) := by
  rw [hidL, hid, addr_loadAt, hdi]; rfl

variable (hF : F.WF)
include hF

/-- Iterations of a `for` loop from its head, with `n` iterations left. -/
theorem loop_iter {depth : Nat} {i : Var} {b : Stmt} {cb : Array Instr} {ki : Nat}
    (hki : F.L.slots[i]? = some ki) (hd : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots)
    {top : BitVec 64} {m1 m2 m3 le n1 n2 n3 q1 q2 q3 lb : Nat} {rest : List Instr}
    (hc : CodeAt p top (
      ⟨.mov .q (.reg .rsi) (.mem (hidL F.L depth 2)), m1⟩ ::
      ⟨.mov .q (.reg .r8) (.mem (hidL F.L depth 1)), m2⟩ ::
      ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), m3⟩ ::
      ⟨.jcc .ae (BitVec.ofNat 64 (n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 + lb)), le⟩ ::
      ⟨.mov .q (.reg .r8) (.mem (hidL F.L depth 0)), n1⟩ ::
      ⟨.bin .add .q (.reg .r8) (.reg .rsi), n2⟩ ::
      ⟨.mov .q (.mem (blockAt (8 * ki))) (.reg .r8), n3⟩ :: (cb.toList ++
      ⟨.mov .q (.reg .rsi) (.mem (hidL F.L depth 2)), q1⟩ ::
      ⟨.bin .add .q (.reg .rsi) (.imm 1), q2⟩ ::
      ⟨.mov .q (.mem (hid F.L depth 2)) (.reg .rsi), q3⟩ ::
      ⟨.jmp (.rel (rel (-((m1 + m2 + m3 + le + n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 +
          lb : Nat) : Int)))), lb⟩ :: rest)))
    (hbody : SimOK F p (depth + 1) b cb
      (top + BitVec.ofNat 64 (m1 + m2 + m3 + le + n1 + n2 + n3)))
    (lo : Word) (N : Nat) (hN : N < 2 ^ 64) :
    ∀ n k σ s, k + n = N → s.rip = top → s.ms = none → s.regs.get .rdi = F.bb →
      Enc F σ s.mem →
      rd64 s.mem (F.slot (F.L.hidden + 3 * depth + 0)) = lo.toBitVec →
      rd64 s.mem (F.slot (F.L.hidden + 3 * depth + 1)) = BitVec.ofNat 64 N →
      rd64 s.mem (F.slot (F.L.hidden + 3 * depth + 2)) = BitVec.ofNat 64 k →
      SimR F p depth (loopAll (Fits F.L b) (run b) i lo n k σ) (runLoop (run b) i lo n k σ) s
        (top + BitVec.ofNat 64 (m1 + m2 + m3 + le + n1 + n2 + n3 + lenL cb.toList + q1 + q2 +
          q3 + lb)) := by
  have hkih := hF.layout.slot_lt i ki hki
  have hkin := slot_lt_nslots hF hki
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  have ap : ∀ j j', j < 3 → j' < 3 → j ≠ j' →
      Apart (F.slot (F.L.hidden + 3 * depth + j)) (F.slot (F.L.hidden + 3 * depth + j')) :=
    fun j j' hj hj' hne => slot_apart hF (by omega) (by omega) (by omega)
  have api : ∀ j, j < 3 → Apart (F.slot ki) (F.slot (F.L.hidden + 3 * depth + j)) :=
    fun j hj => slot_apart hF hkin (by omega) (by omega)
  have hc4 : CodeAt p (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 m3)
      (⟨.jcc .ae (BitVec.ofNat 64 (n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 + lb)), le⟩ ::
        ([⟨.mov .q (.reg .r8) (.mem (hidL F.L depth 0)), n1⟩,
          ⟨.bin .add .q (.reg .r8) (.reg .rsi), n2⟩,
          ⟨.mov .q (.mem (blockAt (8 * ki))) (.reg .r8), n3⟩] ++ cb.toList ++
        [⟨.mov .q (.reg .rsi) (.mem (hidL F.L depth 2)), q1⟩,
          ⟨.bin .add .q (.reg .rsi) (.imm 1), q2⟩,
          ⟨.mov .q (.mem (hid F.L depth 2)) (.reg .rsi), q3⟩,
          ⟨.jmp (.rel (rel (-((m1 + m2 + m3 + le + n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 +
            lb : Nat) : Int)))), lb⟩]) ++ rest) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc.tail.tail.tail
  have hdisp : BitVec.ofNat 64 (n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 + lb) =
      BitVec.ofNat 64 (lenL ([⟨.mov .q (.reg .r8) (.mem (hidL F.L depth 0)), n1⟩,
          ⟨.bin .add .q (.reg .r8) (.reg .rsi), n2⟩,
          ⟨.mov .q (.mem (blockAt (8 * ki))) (.reg .r8), n3⟩] ++ cb.toList ++
        [⟨.mov .q (.reg .rsi) (.mem (hidL F.L depth 2)), q1⟩,
          ⟨.bin .add .q (.reg .rsi) (.imm 1), q2⟩,
          ⟨.mov .q (.mem (hid F.L depth 2)) (.reg .rsi), q3⟩,
          ⟨.jmp (.rel (rel (-((m1 + m2 + m3 + le + n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 +
            lb : Nat) : Int)))), lb⟩])) := by
    simp only [lenL_append, lenL_cons, lenL_nil]; congr 1; omega
  intro n
  induction n with
  | zero =>
    intro k σ s hkN hpc hl hdi henc hlo hNs hks
    obtain ⟨u1, s1, l1, p1, g1, e1, -⟩ := r_movRM hc hpc hl rfl
    obtain ⟨u2, s2, l2, p2, g2, e2, -⟩ := r_movRM hc.tail p1 l1 rfl
    obtain ⟨u3, s3, l3, p3, g3, e3, f3⟩ := r_cmp hc.tail.tail p2 l2
    obtain ⟨u4, s4, l4, p4, g4, e4, -⟩ := r_jcc hdisp hc4 p3 l3
    have hdi1 : u1.regs.get .rdi = F.bb := by rw [g1, Regs.get_set_ne _ _ _ _ (by decide), hdi]
    have hcond : Cc.eval .ae u3.flags = true := by
      rw [f3, cc_ae_q, g2, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide), g1,
        Regs.get_set_same, hidL_addr hdi1, hidL_addr hdi, e1, hNs, hks, toNat_ofNat_lt hN,
        toNat_ofNat_lt (by omega)]
      simp; omega
    simp only [hcond, ↓reduceIte] at p4
    have hm4 : u4.mem = s.mem := by rw [e4, e3, e2, e1]
    refine ⟨u4, s1.trans (s2.trans (s3.trans s4)), by rw [hm4]; exact Outside.refl F _,
      Or.inl ⟨trivial, l4, by rw [p4]; addr, fun r hr => ?_, by rw [hm4]; exact henc,
        by rw [hm4]; exact Keep.refl F depth _⟩⟩
    have n1' : GPR.rsi ≠ r := nclob_stk hr stk0 (Nat.le_refl 0)
    have n2' : GPR.r8 ≠ r := nclob_stk hr stk1 (Nat.zero_le 1)
    rw [g4, g3, g2, Regs.get_set_ne _ _ _ _ n2', g1, Regs.get_set_ne _ _ _ _ n1']
  | succ n ih =>
    intro k σ s hkN hpc hl hdi henc hlo hNs hks
    obtain ⟨u1, s1, l1, p1, g1, e1, -⟩ := r_movRM hc hpc hl rfl
    obtain ⟨u2, s2, l2, p2, g2, e2, -⟩ := r_movRM hc.tail p1 l1 rfl
    obtain ⟨u3, s3, l3, p3, g3, e3, f3⟩ := r_cmp hc.tail.tail p2 l2
    obtain ⟨u4, s4, l4, p4, g4, e4, -⟩ := r_jcc hdisp hc4 p3 l3
    have hdi1 : u1.regs.get .rdi = F.bb := by rw [g1, Regs.get_set_ne _ _ _ _ (by decide), hdi]
    have hrsi1 : u1.regs.get .rsi = BitVec.ofNat 64 k := by
      rw [g1, Regs.get_set_same, hidL_addr hdi, hks]
    have hcond : Cc.eval .ae u3.flags = false := by
      rw [f3, cc_ae_q, g2, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide), hrsi1,
        hidL_addr hdi1, e1, hNs, toNat_ofNat_lt hN, toNat_ofNat_lt (by omega)]
      simp; omega
    rw [hcond] at p4
    simp only [Bool.false_eq_true, ↓reduceIte] at p4
    have hc5 := hc.tail.tail.tail.tail
    obtain ⟨u5, s5, l5, p5, g5, e5, -⟩ := r_movRM hc5 p4 l4 rfl
    obtain ⟨u6, s6, l6, p6, g6, e6⟩ := r_add hc5.tail p5 l5
    obtain ⟨u7, s7, l7, p7, g7, e7⟩ := r_movMR hc5.tail.tail p6 l6 rfl
    have hm4 : u4.mem = s.mem := by rw [e4, e3, e2, e1]
    have hdi4 : u4.regs.get .rdi = F.bb := by rw [g4, g3, g2, Regs.get_set_ne _ _ _ _ (by decide), hdi1]
    have hdi6 : u6.regs.get .rdi = F.bb := by
      rw [g6, Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_ne _ _ _ _ (by decide), hdi4]
    have hr86 : u6.regs.get .r8 = (lo + k.toUInt64).toBitVec := by
      rw [g6, Regs.get_set_same, g5, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide),
        hidL_addr hdi4, hm4, hlo, g4, g3, g2, Regs.get_set_ne _ _ _ _ (by decide), hrsi1, lo_add]
    have hm7 : u7.mem = s.mem.writeSize .q (F.slot ki) (lo + k.toUInt64).toBitVec := by
      rw [e7, slot_addr hdi6, hr86, e6, e5, hm4]
    have hk7 : RegsKeep 0 s u7 := by
      intro r hr
      have n1' : GPR.rsi ≠ r := nclob_stk hr stk0 (Nat.le_refl 0)
      have n2' : GPR.r8 ≠ r := nclob_stk hr stk1 (Nat.zero_le 1)
      rw [g7, g6, Regs.get_set_ne _ _ _ _ n2', g5, Regs.get_set_ne _ _ _ _ n2', g4, g3, g2,
        Regs.get_set_ne _ _ _ _ n2', g1, Regs.get_set_ne _ _ _ _ n1']
    have hdi7 : u7.regs.get .rdi = F.bb := (regs_rdi hk7).trans hdi
    have henc7 : Enc F (σ.set i (lo + k.toUInt64)) u7.mem := by
      rw [hm7]; exact Enc.set hF henc hki _
    have hslots7 : ∀ j, j < 3 → rd64 u7.mem (F.slot (F.L.hidden + 3 * depth + j)) =
        rd64 s.mem (F.slot (F.L.hidden + 3 * depth + j)) := fun j hj => by
      rw [hm7, rd64_write64_apart _ (api j hj)]
    obtain ⟨t, st, ot, hr⟩ := hbody _ u7 (by rw [p7]; addr) l7 hdi7 henc7
    rcases hr with ⟨f, mt, rt, kt, ent, kpt⟩ | ⟨nf, mt⟩
    rotate_left
    · exact ⟨t, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans st)))))),
        (hm7 ▸ Outside.write_slot hF hkin _).trans ot, Or.inr ⟨fun hf => nf hf.1, mt⟩⟩
    have hc8 := CodeAt.right hc5.tail.tail.tail
    obtain ⟨u8, s8, l8, p8, g8, e8, -⟩ := r_movRM hc8 (by rw [rt]; addr) mt rfl
    obtain ⟨u9, s9, l9, p9, g9, e9⟩ := r_addI hc8.tail p8 l8
    obtain ⟨u10, s10, l10, p10, g10, e10⟩ := r_movMR hc8.tail.tail p9 l9 rfl
    have hdit : t.regs.get .rdi = F.bb := (regs_rdi kt).trans hdi7
    have hslotst : ∀ j, j < 3 → rd64 t.mem (F.slot (F.L.hidden + 3 * depth + j)) =
        rd64 s.mem (F.slot (F.L.hidden + 3 * depth + j)) := fun j hj => by
      rw [kpt _ (by omega) (by omega), hslots7 j hj]
    have hrsi9 : u9.regs.get .rsi = BitVec.ofNat 64 (k + 1) := by
      rw [g9, Regs.get_set_same, g8, Regs.get_set_same, hidL_addr hdit, hslotst 2 (by omega), hks]
      simp [BitVec.ofNat_add]
    have hdi9 : u9.regs.get .rdi = F.bb := by
      rw [g9, Regs.get_set_ne _ _ _ _ (by decide), g8, Regs.get_set_ne _ _ _ _ (by decide), hdit]
    have hm10 : u10.mem = t.mem.writeSize .q (F.slot (F.L.hidden + 3 * depth + 2))
        (BitVec.ofNat 64 (k + 1)) := by
      rw [e10, hid_addr hdi9, hrsi9, e9, e8]
    have hk10 : RegsKeep 0 t u10 := by
      intro r hr
      have n1' : GPR.rsi ≠ r := nclob_stk hr stk0 (Nat.le_refl 0)
      rw [g10, g9, Regs.get_set_ne _ _ _ _ n1', g8, Regs.get_set_ne _ _ _ _ n1']
    obtain ⟨u11, s11, l11, p11, g11, e11⟩ := r_back (b := top) (by addr) hc.canon
      hc8.tail.tail.tail p10 l10
    have hm11 : u11.mem = t.mem.writeSize .q (F.slot (F.L.hidden + 3 * depth + 2))
        (BitVec.ofNat 64 (k + 1)) := by rw [e11, hm10]
    have hk11 : RegsKeep 0 s u11 :=
      hk7.trans (kt.trans (hk10.trans fun r _ => by rw [g11]))
    have hih := ih (k + 1) (run b (σ.set i (lo + k.toUInt64))) u11 (by omega) p11 l11
      ((regs_rdi hk11).trans hdi) (by rw [hm11]; exact Enc.hidden hF ent (by omega) (by omega) _)
      (by rw [hm11, rd64_write64_apart _ (ap 2 0 (by omega) (by omega) (by omega)),
        hslotst 0 (by omega), hlo])
      (by rw [hm11, rd64_write64_apart _ (ap 2 1 (by omega) (by omega) (by omega)),
        hslotst 1 (by omega), hNs])
      (by rw [hm11, rd64_write64_same])
    refine SimR.congr (SimR.pre ?_ ?_ ?_ hk11 hih) ⟨fun h => ⟨f, h⟩, fun h => h.2⟩ rfl
    · exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans
        (st.trans (s8.trans (s9.trans (s10.trans s11))))))))))
    · rw [hm11]
      exact ((hm7 ▸ Outside.write_slot hF hkin _).trans ot).trans
        (Outside.write_slot hF (by omega) _)
    · rw [hm11]
      exact ((hm7 ▸ Keep.write_slot hF hd0 hkin (Or.inl hkih) _).trans
        (kpt.mono (by omega))).trans (Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _)

theorem simS_loop {i : Var} {lo hi : Exp} {b : Stmt} (hb : Correct F p b) :
    Correct F p (.loop i lo hi b) := by
  intro depth code a rest h hc hd σ s hpc hl hdi henc
  obtain ⟨clo, chi, cb, ki, hclo, hchi, hcb, hki, l1, l2, l3, l4, l5, l6, m1, m2, m3, le, n1, n2,
    n3, q1, q2, q3, lb, hlb, hcode⟩ := compileS_loop h
  have hd1 : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hdb : F.L.hidden + 3 * (depth + 1 + loopDepth b) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  rw [hcode] at hc ⊢
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hc
  obtain ⟨r, t1, hr, s1, e1', p1, e1, v1, k1⟩ := simE lo hclo hc hpc hl hdi henc
  rw [stk0, Option.some.injEq] at hr
  subst hr
  have hdi1 : t1.regs.get .rdi = F.bb := (regs_rdi k1.zero).trans hdi
  obtain ⟨r', t2, hr', s2, e2', p2, e2, v2, k2⟩ :=
    simE hi hchi (CodeAt.right hc) p1 e1' hdi1 (e1 ▸ henc)
  rw [stk1, Option.some.injEq] at hr'
  subst hr'
  have hdi2 : t2.regs.get .rdi = F.bb := (regs_rdi k2.zero).trans hdi1
  have hrsi2 : t2.regs.get .rsi = (eval σ lo).toBitVec :=
    (k2 _ (not_clob_stk stk0 (Nat.zero_lt_one))).trans v1
  have hc3 := CodeAt.right (CodeAt.right hc)
  obtain ⟨t3, s3, e3', p3, g3, e3⟩ := r_zero hc3 p2 e2'
  obtain ⟨t4, s4, e4', p4, g4, e4, f4⟩ := r_sub hc3.tail p3 e3'
  obtain ⟨t5, s5, e5', p5, g5, e5, -⟩ := r_cmov hc3.tail.tail p4 e4'
  obtain ⟨t6, s6, e6', p6, g6, e6⟩ := r_movMR hc3.tail.tail.tail p5 e5' rfl
  obtain ⟨t7, s7, e7', p7, g7, e7⟩ := r_movMR hc3.tail.tail.tail.tail p6 e6' rfl
  obtain ⟨t8, s8, e8', p8, g8, e8⟩ := r_movMR hc3.tail.tail.tail.tail.tail p7 e7' rfl
  have hdi5 : t5.regs.get .rdi = F.bb := by
    rw [g5, Regs.get_set_ne _ _ _ _ (by decide), g4, Regs.get_set_ne _ _ _ _ (by decide), g3,
      Regs.get_set_ne _ _ _ _ (by decide), hdi2]
  have hdi6 : t6.regs.get .rdi = F.bb := by rw [g6, hdi5]
  have hdi7 : t7.regs.get .rdi = F.bb := by rw [g7, hdi6]
  have hrsi5 : t5.regs.get .rsi = (eval σ lo).toBitVec := by
    rw [g5, Regs.get_set_ne _ _ _ _ (by decide), g4, Regs.get_set_ne _ _ _ _ (by decide), g3,
      Regs.get_set_ne _ _ _ _ (by decide), hrsi2]
  have hrax5 : t5.regs.get .rax = 0 := by
    rw [g5, Regs.get_set_ne _ _ _ _ (by decide), g4, Regs.get_set_ne _ _ _ _ (by decide), g3,
      Regs.get_set_same]
  have hr85 : t5.regs.get .r8 = BitVec.ofNat 64 (iters (eval σ lo) (eval σ hi)) := by
    rw [g5, Regs.get_set_same, f4, cc_b_q, g4, g3, ← iters_bv]
    simp [v2, hrsi2]
  have hm5 : t5.mem = s.mem := by rw [e5, e4, e3, e2, e1]
  have hm8 : t8.mem = ((s.mem.writeSize .q (F.slot (F.L.hidden + 3 * depth + 0))
      (eval σ lo).toBitVec).writeSize .q (F.slot (F.L.hidden + 3 * depth + 1))
        (BitVec.ofNat 64 (iters (eval σ lo) (eval σ hi)))).writeSize .q
          (F.slot (F.L.hidden + 3 * depth + 2)) (BitVec.ofNat 64 0) := by
    rw [e8, hid_addr hdi7, g7, g6, hrax5, e7, hid_addr hdi6, g6, hr85, e6, hid_addr hdi5, hrsi5,
      hm5]
    rfl
  have ap : ∀ j j', j < 3 → j' < 3 → j ≠ j' →
      Apart (F.slot (F.L.hidden + 3 * depth + j)) (F.slot (F.L.hidden + 3 * depth + j')) :=
    fun j j' hj hj' hne => slot_apart hF (by omega) (by omega) (by omega)
  have hk8 : RegsKeep 0 s t8 := by
    refine k1.zero.trans (k2.zero.trans fun r hr => ?_)
    obtain ⟨n1', -, -⟩ := nclob hr
    have n2' : GPR.r8 ≠ r := nclob_stk hr stk1 (Nat.zero_le 1)
    rw [g8, g7, g6, g5, Regs.get_set_ne _ _ _ _ n2', g4, Regs.get_set_ne _ _ _ _ n2', g3,
      Regs.get_set_ne _ _ _ _ n1']
  have hcl := hc3.tail.tail.tail.tail.tail.tail
  have hbody : SimOK F p (depth + 1) b cb
      (a + BitVec.ofNat 64 (lenL clo.toList) + BitVec.ofNat 64 (lenL chi.toList) +
        BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 + BitVec.ofNat 64 l4 +
        BitVec.ofNat 64 l5 + BitVec.ofNat 64 l6 +
        BitVec.ofNat 64 (m1 + m2 + m3 + le + n1 + n2 + n3)) := by
    have := hb hcb hcl.tail.tail.tail.tail.tail.tail.tail hdb
    have he : a + BitVec.ofNat 64 (lenL clo.toList) + BitVec.ofNat 64 (lenL chi.toList) +
        BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 + BitVec.ofNat 64 l4 +
        BitVec.ofNat 64 l5 + BitVec.ofNat 64 l6 +
        BitVec.ofNat 64 (m1 + m2 + m3 + le + n1 + n2 + n3) =
      a + BitVec.ofNat 64 (lenL clo.toList) + BitVec.ofNat 64 (lenL chi.toList) +
        BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 + BitVec.ofNat 64 l4 +
        BitVec.ofNat 64 l5 + BitVec.ofNat 64 l6 + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 +
        BitVec.ofNat 64 m3 + BitVec.ofNat 64 le + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 +
        BitVec.ofNat 64 n3 := by addr
    rw [he]
    exact this
  have hit := loop_iter hF hki hd1 hcl hbody (eval σ lo) (iters (eval σ lo) (eval σ hi))
    (iters_lt _ _) (iters (eval σ lo) (eval σ hi)) 0 σ t8 (by omega) p8 e8'
    ((regs_rdi hk8).trans hdi)
    (by rw [hm8]; exact Enc.hidden hF (Enc.hidden hF (Enc.hidden hF henc (by omega) (by omega) _)
      (by omega) (by omega) _) (by omega) (by omega) _)
    (by rw [hm8, rd64_write64_apart _ (ap 2 0 (by omega) (by omega) (by omega)),
      rd64_write64_apart _ (ap 1 0 (by omega) (by omega) (by omega)), rd64_write64_same])
    (by rw [hm8, rd64_write64_apart _ (ap 2 1 (by omega) (by omega) (by omega)),
      rd64_write64_same])
    (by rw [hm8, rd64_write64_same])
  have hpre := SimR.pre (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans
    s8))))))) (by
      rw [hm8]
      exact ((Outside.write_slot hF (by omega) _).trans (Outside.write_slot hF (by omega) _)).trans
        (Outside.write_slot hF (by omega) _))
    (by
      rw [hm8]
      exact ((Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _).trans
        (Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _)).trans
        (Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _)) hk8 hit
  have he : a + BitVec.ofNat 64 (lenL clo.toList) + BitVec.ofNat 64 (lenL chi.toList) +
        BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 + BitVec.ofNat 64 l4 +
        BitVec.ofNat 64 l5 + BitVec.ofNat 64 l6 +
        BitVec.ofNat 64 (m1 + m2 + m3 + le + n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 + lb) =
      a + BitVec.ofNat 64 (lenL (clo.toList ++ chi.toList ++
        [⟨.bin .xor .q (.reg .rax) (.reg .rax), l1⟩, ⟨.bin .sub .q (.reg .r8) (.reg .rsi), l2⟩,
          ⟨.cmov .b .q .r8 (.reg .rax), l3⟩, ⟨.mov .q (.mem (hid F.L depth 0)) (.reg .rsi), l4⟩,
          ⟨.mov .q (.mem (hid F.L depth 1)) (.reg .r8), l5⟩,
          ⟨.mov .q (.mem (hid F.L depth 2)) (.reg .rax), l6⟩] ++
        [⟨.mov .q (.reg .rsi) (.mem (hidL F.L depth 2)), m1⟩,
          ⟨.mov .q (.reg .r8) (.mem (hidL F.L depth 1)), m2⟩,
          ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), m3⟩] ++
        [⟨.jcc .ae (BitVec.ofNat 64 (n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 + lb)), le⟩] ++
        [⟨.mov .q (.reg .r8) (.mem (hidL F.L depth 0)), n1⟩,
          ⟨.bin .add .q (.reg .r8) (.reg .rsi), n2⟩,
          ⟨.mov .q (.mem (blockAt (8 * ki))) (.reg .r8), n3⟩] ++ cb.toList ++
        [⟨.mov .q (.reg .rsi) (.mem (hidL F.L depth 2)), q1⟩,
          ⟨.bin .add .q (.reg .rsi) (.imm 1), q2⟩,
          ⟨.mov .q (.mem (hid F.L depth 2)) (.reg .rsi), q3⟩] ++
        [⟨.jmp (.rel (rel (-((m1 + m2 + m3 + le + n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 +
          lb : Nat) : Int)))), lb⟩])) := by addr
  rw [he] at hpre
  exact hpre

/-- Iterations of a `while` loop from its head, with fuel `f` left. -/
theorem whl_iter {depth : Nat} {c : Exp} {b : Stmt} {cc cb : Array Instr}
    (hcc : compileE F.L 0 c = .ok cc) (hd : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots)
    {top : BitVec 64} {m1 m2 le n1 n2 lt lc lb : Nat} {rest : List Instr}
    (hc : CodeAt p top (
      ⟨.mov .q (.reg .rsi) (.mem (hidL F.L depth 0)), m1⟩ ::
      ⟨.bin .test .q (.reg .rsi) (.reg .rsi), m2⟩ ::
      ⟨.jcc .e (BitVec.ofNat 64 (n1 + n2 + lenL cc.toList + lt + lc + lenL cb.toList + lb)),
        le⟩ ::
      ⟨.bin .sub .q (.reg .rsi) (.imm 1), n1⟩ ::
      ⟨.mov .q (.mem (hid F.L depth 0)) (.reg .rsi), n2⟩ :: (cc.toList ++
      ⟨.bin .test .q (.reg .rsi) (.reg .rsi), lt⟩ ::
      ⟨.jcc .e (BitVec.ofNat 64 (lenL cb.toList + lb)), lc⟩ :: (cb.toList ++
      ⟨.jmp (.rel (rel (-((m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc + lenL cb.toList +
        lb : Nat) : Int)))), lb⟩ :: rest))))
    (hbody : SimOK F p (depth + 1) b cb
      (top + BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc))) :
    ∀ f σ s, f < 2 ^ 64 → s.rip = top → s.ms = none → s.regs.get .rdi = F.bb →
      Enc F σ s.mem → rd64 s.mem (F.slot (F.L.hidden + 3 * depth + 0)) = BitVec.ofNat 64 f →
      SimR F p depth (whileAll c (Fits F.L b) (run b) f σ) (runWhile c (run b) f σ) s
        (top + BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc +
          lenL cb.toList + lb)) := by
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  have hc3 : CodeAt p (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2)
      (⟨.jcc .e (BitVec.ofNat 64 (n1 + n2 + lenL cc.toList + lt + lc + lenL cb.toList + lb)),
        le⟩ ::
        ([⟨.bin .sub .q (.reg .rsi) (.imm 1), n1⟩,
          ⟨.mov .q (.mem (hid F.L depth 0)) (.reg .rsi), n2⟩] ++ cc.toList ++
        [⟨.bin .test .q (.reg .rsi) (.reg .rsi), lt⟩,
          ⟨.jcc .e (BitVec.ofNat 64 (lenL cb.toList + lb)), lc⟩] ++ cb.toList ++
        [⟨.jmp (.rel (rel (-((m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc +
          lenL cb.toList + lb : Nat) : Int)))), lb⟩]) ++ rest) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc.tail.tail
  intro f
  induction f with
  | zero =>
    intro σ s hf hpc hl hdi henc hfs
    obtain ⟨u1, s1, l1, p1, g1, e1, -⟩ := r_movRM hc hpc hl rfl
    obtain ⟨u2, s2, l2, p2, g2, e2, f2⟩ := r_test hc.tail p1 l1
    obtain ⟨u3, s3, l3, p3, g3, e3, -⟩ := r_jcc (by simp only [lenL_append, lenL_cons, lenL_nil]; congr 1; omega) hc3 p2 l2
    have hcond : Cc.eval .e u2.flags = true := by
      rw [f2, g1, Regs.get_set_same, hidL_addr hdi, hfs]; rfl
    simp only [hcond, ↓reduceIte] at p3
    have hm3 : u3.mem = s.mem := by rw [e3, e2, e1]
    refine ⟨u3, s1.trans (s2.trans s3), by rw [hm3]; exact Outside.refl F _,
      Or.inl ⟨trivial, l3, by rw [p3]; addr, fun r hr => ?_, by rw [hm3]; exact henc,
        by rw [hm3]; exact Keep.refl F depth _⟩⟩
    have n1' : GPR.rsi ≠ r := nclob_stk hr stk0 (Nat.le_refl 0)
    rw [g3, g2, g1, Regs.get_set_ne _ _ _ _ n1']
  | succ f ih =>
    intro σ s hf hpc hl hdi henc hfs
    obtain ⟨u1, s1, l1, p1, g1, e1, -⟩ := r_movRM hc hpc hl rfl
    obtain ⟨u2, s2, l2, p2, g2, e2, f2⟩ := r_test hc.tail p1 l1
    obtain ⟨u3, s3, l3, p3, g3, e3, -⟩ := r_jcc (by simp only [lenL_append, lenL_cons, lenL_nil]; congr 1; omega) hc3 p2 l2
    have hrsi1 : u1.regs.get .rsi = BitVec.ofNat 64 (f + 1) := by
      rw [g1, Regs.get_set_same, hidL_addr hdi, hfs]
    have hcond : Cc.eval .e u2.flags = false := by
      rw [f2, hrsi1, decide_eq_false_iff_not]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [toNat_ofNat_lt hf] at this
      simp at this
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at p3
    have hc4 := hc.tail.tail.tail
    obtain ⟨u4, s4, l4, p4, g4, e4⟩ := r_subI hc4 p3 l3
    obtain ⟨u5, s5, l5, p5, g5, e5⟩ := r_movMR hc4.tail p4 l4 rfl
    have hdi4 : u4.regs.get .rdi = F.bb := by
      rw [g4, Regs.get_set_ne _ _ _ _ (by decide), g3, g2, g1,
        Regs.get_set_ne _ _ _ _ (by decide), hdi]
    have hrsi4 : u4.regs.get .rsi = BitVec.ofNat 64 f := by
      rw [g4, Regs.get_set_same, g3, g2, hrsi1]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub]
      omega
    have hm5 : u5.mem = s.mem.writeSize .q (F.slot (F.L.hidden + 3 * depth + 0))
        (BitVec.ofNat 64 f) := by
      rw [e5, hid_addr hdi4, hrsi4, e4, e3, e2, e1]
    have hk5 : RegsKeep 0 s u5 := by
      intro r hr
      have n1' : GPR.rsi ≠ r := nclob_stk hr stk0 (Nat.le_refl 0)
      rw [g5, g4, Regs.get_set_ne _ _ _ _ n1', g3, g2, g1, Regs.get_set_ne _ _ _ _ n1']
    have hdi5 : u5.regs.get .rdi = F.bb := (regs_rdi hk5).trans hdi
    have henc5 : Enc F σ u5.mem := by
      rw [hm5]; exact Enc.hidden hF henc (by omega) (by omega) _
    have hout5 : Outside F s.mem u5.mem := by rw [hm5]; exact Outside.write_slot hF (by omega) _
    have hkeep5 : Keep F depth s.mem u5.mem := by
      rw [hm5]; exact Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _
    have hc6 := hc4.tail.tail
    obtain ⟨r, u6, hr, s6, l6, p6, e6, v6, k6⟩ := simE c hcc hc6 p5 l5 hdi5 henc5
    rw [stk0, Option.some.injEq] at hr
    subst hr
    have hc7 := CodeAt.right hc6
    obtain ⟨u7, s7, l7, p7, g7, e7, f7⟩ := r_test hc7 p6 l6
    have hc8 : CodeAt p (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 le +
        BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 + BitVec.ofNat 64 (lenL cc.toList) +
        BitVec.ofNat 64 lt)
        (⟨.jcc .e (BitVec.ofNat 64 (lenL cb.toList + lb)), lc⟩ ::
          (cb.toList ++ [⟨.jmp (.rel (rel (-((m1 + m2 + le + n1 + n2 + lenL cc.toList + lt +
            lc + lenL cb.toList + lb : Nat) : Int)))), lb⟩]) ++ rest) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc7.tail
    obtain ⟨u8, s8, l8, p8, g8, e8, -⟩ := r_jcc (by simp) hc8 p7 l7
    rw [f7, v6] at p8
    have hm8 : u8.mem = u5.mem := by rw [e8, e7, e6]
    have hk8 : RegsKeep 0 s u8 := hk5.trans (k6.zero.trans fun r _ => by rw [g8, g7])
    by_cases hc0 : eval σ c = 0
    · have hz : decide ((eval σ c).toBitVec = 0) = true := by simp [hc0]
      simp only [hz, ↓reduceIte] at p8
      refine ⟨u8, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8)))))),
        hm8 ▸ hout5, Or.inl ⟨fun h => absurd hc0 h, l8, by rw [p8]; addr, hk8, ?_, hm8 ▸ hkeep5⟩⟩
      simp only [runWhile, hc0, ne_eq, not_true_eq_false, ↓reduceIte]
      exact hm8 ▸ henc5
    · have hz : decide ((eval σ c).toBitVec = 0) = false := by
        rw [decide_eq_false_iff_not, word_zero]; exact hc0
      simp only [hz, Bool.false_eq_true, ↓reduceIte] at p8
      have hdi8 : u8.regs.get .rdi = F.bb := (regs_rdi hk8).trans hdi
      obtain ⟨t, st, ot, hr⟩ := hbody σ u8 (by rw [p8]; addr) l8 hdi8 (hm8 ▸ henc5)
      have hpre := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans
        (s8.trans st)))))))
      rcases hr with ⟨fb, mt, rt, kt, ent, kpt⟩ | ⟨nf, mt⟩
      rotate_left
      · exact ⟨t, hpre, (hm8 ▸ hout5).trans ot, Or.inr ⟨fun h => nf (h hc0).1, mt⟩⟩
      have hc9 := CodeAt.right hc7.tail.tail
      obtain ⟨u9, s9, l9, p9, g9, e9⟩ := r_back (b := top) (by addr) hc.canon hc9
        (by rw [rt]; addr) mt
      have hk9 : RegsKeep 0 s u9 := hk8.trans (kt.trans fun r _ => by rw [g9])
      have hih := ih (run b σ) u9 (by omega) p9 l9 ((regs_rdi hk9).trans hdi)
        (by rw [e9]; exact ent)
        (by rw [e9, kpt _ (by omega) (by omega), hm8, hm5, rd64_write64_same])
      refine SimR.congr (SimR.pre (hpre.trans s9) (by rw [e9]; exact (hm8 ▸ hout5).trans ot)
        (by rw [e9]; exact (hm8 ▸ hkeep5).trans (kpt.mono (by omega))) hk9 hih)
        ⟨fun h _ => ⟨fb, h⟩, fun h => (h hc0).2⟩ (by simp [runWhile, hc0])

theorem simS_whl {c : Exp} {fuel : Nat} {b : Stmt} (hb : Correct F p b) :
    Correct F p (.whl c fuel b) := by
  intro depth code a rest h hc hd σ s hpc hl hdi henc
  obtain ⟨hfuel, cc, cb, hcc, hcb, l1, l2, m1, m2, le, n1, n2, lt, lc, lb, hlb, hcode⟩ :=
    compileS_whl h
  have hd1 : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hdb : F.L.hidden + 3 * (depth + 1 + loopDepth b) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  rw [hcode] at hc ⊢
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hc
  obtain ⟨u1, s1, l1', p1, g1, e1⟩ := r_movRI hc hpc hl
  obtain ⟨u2, s2, l2', p2, g2, e2⟩ := r_movMR hc.tail p1 l1' rfl
  have hdi1 : u1.regs.get .rdi = F.bb := by rw [g1, Regs.get_set_ne _ _ _ _ (by decide), hdi]
  have hm2 : u2.mem = s.mem.writeSize .q (F.slot (F.L.hidden + 3 * depth + 0))
      (BitVec.ofNat 64 fuel) := by
    rw [e2, hid_addr hdi1, g1, Regs.get_set_same, e1]
  have hk2 : RegsKeep 0 s u2 := by
    intro r hr
    have n1' : GPR.rsi ≠ r := nclob_stk hr stk0 (Nat.le_refl 0)
    rw [g2, g1, Regs.get_set_ne _ _ _ _ n1']
  have hcw := hc.tail.tail
  have hbody : SimOK F p (depth + 1) b cb
      (a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 +
        BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc)) := by
    have := hb hcb (CodeAt.right hcw.tail.tail.tail.tail.tail).tail.tail hdb
    have he : a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 +
        BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc) =
      a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 +
        BitVec.ofNat 64 le + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 +
        BitVec.ofNat 64 (lenL cc.toList) + BitVec.ofNat 64 lt + BitVec.ofNat 64 lc := by addr
    rw [he]
    exact this
  have hit := whl_iter hF hcc hd1 hcw hbody fuel σ u2 hfuel p2 l2' ((regs_rdi hk2).trans hdi)
    (by rw [hm2]; exact Enc.hidden hF henc (by omega) (by omega) _)
    (by rw [hm2, rd64_write64_same])
  have hpre := SimR.pre (s1.trans s2)
    (by rw [hm2]; exact Outside.write_slot hF (by omega) _)
    (by rw [hm2]; exact Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _) hk2 hit
  have he : a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 +
        BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc + lenL cb.toList +
          lb) =
      a + BitVec.ofNat 64 (lenL (
        [⟨.mov .q (.reg .rsi) (.imm (BitVec.ofNat 64 fuel)), l1⟩,
          ⟨.mov .q (.mem (hid F.L depth 0)) (.reg .rsi), l2⟩] ++
        [⟨.mov .q (.reg .rsi) (.mem (hidL F.L depth 0)), m1⟩,
          ⟨.bin .test .q (.reg .rsi) (.reg .rsi), m2⟩] ++
        [⟨.jcc .e (BitVec.ofNat 64 (n1 + n2 + lenL cc.toList + lt + lc + lenL cb.toList + lb)),
          le⟩] ++
        [⟨.bin .sub .q (.reg .rsi) (.imm 1), n1⟩, ⟨.mov .q (.mem (hid F.L depth 0)) (.reg .rsi), n2⟩] ++
        cc.toList ++
        [⟨.bin .test .q (.reg .rsi) (.reg .rsi), lt⟩,
          ⟨.jcc .e (BitVec.ofNat 64 (lenL cb.toList + lb)), lc⟩] ++ cb.toList ++
        [⟨.jmp (.rel (rel (-((m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc + lenL cb.toList +
          lb : Nat) : Int)))), lb⟩])) := by addr
  rw [he] at hpre
  exact hpre

end X64.Proof
