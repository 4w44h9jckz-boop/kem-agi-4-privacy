import X64.Leak.Stmt
import X64.Proof.Loop

/-!
# Loops, two runs at a time

`RPost` is `SPost` with the condition on the stores and the final IR states given directly,
which is what the iterations of a loop need, as `SimR` is in `X64/Proof/Loop.lean`.

`loop_iter` runs a `for` loop from its head with `n` iterations left in both runs, by induction
on `n`. Both runs hold the same lower bound, count and iteration number in the loop's hidden
slots: the bounds are equal because the IR trace records them. The head loads two of the slots
and compares them; the events are the slots' addresses, which the runs share. An iteration then
stores the index variable, runs the body (whose IR traces are equal by `execLoop_obs_succ`),
stores the next iteration number and jumps back. `simS_loop` adds the code before the head.

`whl_iter` runs a `while` loop from its head by induction on the fuel left, which both runs
hold in the first hidden slot; the condition's value is zero in both runs or in neither, since
the IR trace records the branch. `simS_whl` adds the code that stores the fuel.
-/

namespace X64.Leak

open X86 CT
open X64.Proof (Frame Clob Fits loopAll whileAll stk0 stk1 clob_stk clob_rax not_clob_stk not_clob_rdi
  lenL lenL_cons lenL_nil lenL_append ofNat_add_assoc compileS_loop compileS_whl slot_lt_nslots
  slot_apart Apart addr_eq word_zero hid hidL iters_bv iters_lt lo_add toNat_ofNat_lt)

variable {F : Frame} {env : Env}

/-- One run ended normally at `e` with the stores fitting (`fits`) and the block holding `σ'`. -/
def RNorm (F : Frame) (depth : Nat) (fits : Prop) (σ' : CT.State) (e : W) (s t : MState) :
    Prop :=
  fits ∧ t.rip = e ∧ RegsKeep 0 s t ∧ Enc F σ' t.mem ∧ Keep F depth s.mem t.mem

def RPost (F : Frame) (env : Env) (depth : Nat) (f1 f2 : Prop) (σ1' σ2' : CT.State) (e : W)
    (s1 s2 t1 t2 : MState) : Prop :=
  Outside F s1.mem t1.mem ∧ Outside F s2.mem t2.mem ∧
    ((RNorm F depth f1 σ1' e s1 t1 ∧ RNorm F depth f2 σ2' e s2 t2) ∨
      ((¬ f1 ∧ Stopped env t1) ∧ (¬ f2 ∧ Stopped env t2)))

theorem RPost.pre {depth : Nat} {f1 f2 f1' f2' : Prop} {σ1' σ2' : CT.State} {e : W}
    {s1 s2 x1 x2 t1 t2 : MState} (p1 : Pre F depth s1 x1) (p2 : Pre F depth s2 x2)
    (hf1 : f1 ↔ f1') (hf2 : f2 ↔ f2') (h : RPost F env depth f1 f2 σ1' σ2' e x1 x2 t1 t2) :
    RPost F env depth f1' f2' σ1' σ2' e s1 s2 t1 t2 := by
  obtain ⟨o1, o2, r⟩ := h
  refine ⟨p1.1.trans o1, p2.1.trans o2, ?_⟩
  rcases r with ⟨⟨f1, r1, k1, en1, kp1⟩, ⟨f2, r2, k2, en2, kp2⟩⟩ | ⟨⟨n1, s1⟩, ⟨n2, s2⟩⟩
  · exact Or.inl ⟨⟨hf1.1 f1, r1, p1.2.2.trans k1, en1, p1.2.1.trans kp1⟩,
      ⟨hf2.1 f2, r2, p2.2.2.trans k2, en2, p2.2.1.trans kp2⟩⟩
  · exact Or.inr ⟨⟨fun h => n1 (hf1.2 h), s1⟩, ⟨fun h => n2 (hf2.2 h), s2⟩⟩

theorem SPost.of_RPost {depth : Nat} {st : Stmt} {σ1 σ2 σ1' σ2' : CT.State} {f1 f2 : Prop}
    {e e' : W} {s1 s2 t1 t2 : MState} (h : RPost F env depth f1 f2 σ1' σ2' e s1 s2 t1 t2)
    (hf1 : f1 ↔ Fits F.L st σ1) (hf2 : f2 ↔ Fits F.L st σ2) (hr1 : σ1' = CT.run st σ1)
    (hr2 : σ2' = CT.run st σ2) (he : e = e') : SPost F env depth st σ1 σ2 e' s1 s2 t1 t2 := by
  subst hr1 hr2 he
  obtain ⟨o1, o2, r⟩ := h
  refine ⟨o1, o2, ?_⟩
  rcases r with ⟨⟨f1, r1, k1, en1, kp1⟩, ⟨f2, r2, k2, en2, kp2⟩⟩ | ⟨⟨n1, s1⟩, ⟨n2, s2⟩⟩
  · exact Or.inl ⟨⟨hf1.1 f1, r1, k1, en1, kp1⟩, ⟨hf2.1 f2, r2, k2, en2, kp2⟩⟩
  · exact Or.inr ⟨⟨fun h => n1 (hf1.2 h), s1⟩, ⟨fun h => n2 (hf2.2 h), s2⟩⟩

theorem RPost.state {depth : Nat} {f1 f2 : Prop} {σ1' σ2' τ1 τ2 : CT.State} {e : W}
    {s1 s2 t1 t2 : MState} (h : RPost F env depth f1 f2 σ1' σ2' e s1 s2 t1 t2) (h1 : σ1' = τ1)
    (h2 : σ2' = τ2) : RPost F env depth f1 f2 τ1 τ2 e s1 s2 t1 t2 := by
  subst h1 h2; exact h

theorem Pre.trans {depth : Nat} {s t u : MState} (h1 : Pre F depth s t) (h2 : Pre F depth t u) :
    Pre F depth s u := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

/-- The loop's three hidden slots hold the lower bound, the count and the iteration number. -/
def Slots (F : Frame) (depth : Nat) (lo : Word) (N k : Nat) (m : Mem) : Prop :=
  rd m (F.slot (F.L.hidden + 3 * depth + 0)) = lo.toBitVec ∧
    rd m (F.slot (F.L.hidden + 3 * depth + 1)) = BitVec.ofNat 64 N ∧
    rd m (F.slot (F.L.hidden + 3 * depth + 2)) = BitVec.ofNat 64 k

theorem back_eq {b x : W} {n : Nat} (h : x = b + BitVec.ofNat 64 n) :
    x + rel (-(n : Int)) = b := by
  rw [h, rel, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  bv_omega

variable (hF : F.WF)
include hF

/-- Iterations of a `for` loop from its head, with `n` iterations left, in two runs. -/
theorem loop_iter {depth : Nat} {i : Var} {b : Stmt} {cb : Array Instr} {ki : Nat}
    (hki : F.L.slots[i]? = some ki) (hd : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots)
    {top : W} {m1 m2 m3 le n1 n2 n3 q1 q2 q3 lb : Nat} {rest : List Instr}
    (hc : CodeAt env top (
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
    (hbody : SimOK F env (depth + 1) b cb
      (top + BitVec.ofNat 64 (m1 + m2 + m3 + le + n1 + n2 + n3)))
    (lo : Word) (N : Nat) (hN : N < 2 ^ 64) :
    ∀ n k σ1 σ2 s1 s2, k + n = N →
      (execLoop (exec .std b) i lo n k σ1).2 = (execLoop (exec .std b) i lo n k σ2).2 →
      s1.rip = top → s2.rip = top → R s1 .rdi = F.bb → R s2 .rdi = F.bb →
      Enc F σ1 s1.mem → Enc F σ2 s2.mem → Slots F depth lo N k s1.mem →
      Slots F depth lo N k s2.mem →
      Both env s1 s2 (RPost F env depth (loopAll (Fits F.L b) (CT.run b) i lo n k σ1)
        (loopAll (Fits F.L b) (CT.run b) i lo n k σ2) (runLoop (CT.run b) i lo n k σ1)
        (runLoop (CT.run b) i lo n k σ2)
        (top + BitVec.ofNat 64 (m1 + m2 + m3 + le + n1 + n2 + n3 + lenL cb.toList + q1 + q2 +
          q3 + lb)) s1 s2) := by
  have hkih := hF.layout.slot_lt i ki hki
  have hkin := slot_lt_nslots hF hki
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  have ap : ∀ j j', j < 3 → j' < 3 → j ≠ j' →
      Apart (F.slot (F.L.hidden + 3 * depth + j)) (F.slot (F.L.hidden + 3 * depth + j')) :=
    fun j j' hj hj' hne => slot_apart hF (by omega) (by omega) (by omega)
  have api : ∀ j, j < 3 → Apart (F.slot ki) (F.slot (F.L.hidden + 3 * depth + j)) :=
    fun j hj => slot_apart hF hkin (by omega) (by omega)
  -- the head: load the iteration number and the count, compare, leave or go on
  have head : ∀ (s : MState) (k : Nat), k ≤ N → s.rip = top → R s .rdi = F.bb →
      Slots F depth lo N k s.mem →
      Run1 env s [⟨top, F.slot (F.L.hidden + 3 * depth + 2), 8, false, []⟩,
        ⟨top + BitVec.ofNat 64 m1, F.slot (F.L.hidden + 3 * depth + 1), 8, false, []⟩,
        ev0 (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2),
        ev0 (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 m3)]
        (fun z => (k < N → z.rip = top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 +
            BitVec.ofNat 64 m3 + BitVec.ofNat 64 le) ∧
          (¬ k < N → z.rip = top + BitVec.ofNat 64 (m1 + m2 + m3 + le + n1 + n2 + n3 +
            lenL cb.toList + q1 + q2 + q3 + lb)) ∧
          z.mem = s.mem ∧ RegsKeep 0 s z ∧ R z .rsi = BitVec.ofNat 64 k ∧ R z .rdi = F.bb) := by
    intro s k hk hp hdi ⟨_, hN', hk'⟩
    refine Run1.cons ((r_load hc hp).ev (by rw [hdi]; rfl)) fun z1 ⟨p1, g1, m1', _⟩ => ?_
    refine Run1.cons ((r_load hc.tail p1).ev (by rw [upd_ne g1 (by decide), hdi]; rfl))
      fun z2 ⟨p2, g2, m2', _⟩ => ?_
    refine Run1.cons (r_cmp hc.tail.tail p2) fun z3 ⟨p3, g3, m3', f3⟩ => ?_
    refine Run1.cons (r_jae hc.tail.tail.tail p3) fun z4 ⟨p4, g4, m4'⟩ => Run1.nil ?_
    have hrsi : R z2 .rsi = BitVec.ofNat 64 k := by
      rw [upd_ne g2 (by decide), upd_same g1, hdi, ← hk']; rfl
    have hr8 : R z2 .r8 = BitVec.ofNat 64 N := by
      rw [upd_same g2, m1', upd_ne g1 (by decide), hdi, ← hN']; rfl
    have hcf : z3.reg Isa.Core.Loc.cf = 0 ↔ ¬ k < N := by
      rw [f3, hrsi, hr8, toNat_ofNat_lt hN, toNat_ofNat_lt (by omega), ofBool_eq_zero]
    refine ⟨fun hl => ?_, fun hl => ?_, by rw [m4', m3', m2', m1'],
      (RegsKeep.upd (clob_rsi rfl) g1).trans ((RegsKeep.upd (clob_stk stk1 (Nat.zero_le 1)) g2).trans
        ((RegsKeep.same g3).trans (RegsKeep.reg g4))),
      by rw [R_of_reg g4, g3, hrsi], by rw [R_of_reg g4, g3, upd_ne g2 (by decide),
        upd_ne g1 (by decide), hdi]⟩
    · rw [p4, if_neg (fun h => hcf.1 h hl)]
    · rw [p4, if_pos (hcf.2 hl)]
      addr
  -- the index variable: `i := lo + k`
  have hc5 := hc.tail.tail.tail.tail
  have setI : ∀ (z : MState) (k : Nat), z.rip = top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 +
      BitVec.ofNat 64 m3 + BitVec.ofNat 64 le → R z .rsi = BitVec.ofNat 64 k → R z .rdi = F.bb →
      rd z.mem (F.slot (F.L.hidden + 3 * depth + 0)) = lo.toBitVec →
      Run1 env z [⟨top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 m3 +
          BitVec.ofNat 64 le, F.slot (F.L.hidden + 3 * depth + 0), 8, false, []⟩,
        ev0 (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 m3 +
          BitVec.ofNat 64 le + BitVec.ofNat 64 n1),
        ⟨top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 m3 +
          BitVec.ofNat 64 le + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2, F.slot ki, 8, true, []⟩]
        (fun w => w.rip = top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 m3 +
          BitVec.ofNat 64 le + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 + BitVec.ofNat 64 n3 ∧
          w.mem = wr z.mem (F.slot ki) (lo + k.toUInt64).toBitVec ∧ RegsKeep 0 z w) := by
    intro z k hp hrsi hdi hlo
    refine Run1.cons ((r_load hc5 hp).ev (by rw [hdi]; rfl)) fun w1 ⟨p1, g1, m1', _⟩ => ?_
    refine Run1.cons (r_add hc5.tail p1) fun w2 ⟨p2, g2, m2'⟩ => ?_
    have hdi2 : R w2 .rdi = F.bb := by rw [upd_ne g2 (by decide), upd_ne g1 (by decide), hdi]
    refine Run1.cons ((r_store hc5.tail.tail p2).ev (by rw [hdi2]; rfl)) fun w ⟨p, g, m⟩ =>
      Run1.nil ⟨p, ?_, (RegsKeep.upd (clob_stk stk1 (Nat.zero_le 1)) g1).trans
        ((RegsKeep.upd (clob_stk stk1 (Nat.zero_le 1)) g2).trans (RegsKeep.same g))⟩
    rw [m, m2', m1', hdi2, upd_same g2, upd_same g1, upd_ne g1 (by decide), hdi, hrsi, lo_add]
    show wr z.mem (F.slot ki) (rd z.mem (F.slot (F.L.hidden + 3 * depth + 0)) + _) = _
    rw [hlo]
  -- the next iteration number, and the jump back
  have hcq := CodeAt.right hc.tail.tail.tail.tail.tail.tail.tail
  have next : ∀ (t : MState) (k : Nat), t.rip = top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 +
      BitVec.ofNat 64 m3 + BitVec.ofNat 64 le + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 +
      BitVec.ofNat 64 n3 + BitVec.ofNat 64 (lenL cb.toList) → R t .rdi = F.bb →
      rd t.mem (F.slot (F.L.hidden + 3 * depth + 2)) = BitVec.ofNat 64 k →
      Run1 env t [⟨top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 m3 +
          BitVec.ofNat 64 le + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 + BitVec.ofNat 64 n3 +
          BitVec.ofNat 64 (lenL cb.toList), F.slot (F.L.hidden + 3 * depth + 2), 8, false, []⟩,
        ev0 (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 m3 +
          BitVec.ofNat 64 le + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 + BitVec.ofNat 64 n3 +
          BitVec.ofNat 64 (lenL cb.toList) + BitVec.ofNat 64 q1),
        ⟨top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 m3 +
          BitVec.ofNat 64 le + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 + BitVec.ofNat 64 n3 +
          BitVec.ofNat 64 (lenL cb.toList) + BitVec.ofNat 64 q1 + BitVec.ofNat 64 q2,
          F.slot (F.L.hidden + 3 * depth + 2), 8, true, []⟩,
        ev0 (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 m3 +
          BitVec.ofNat 64 le + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 + BitVec.ofNat 64 n3 +
          BitVec.ofNat 64 (lenL cb.toList) + BitVec.ofNat 64 q1 + BitVec.ofNat 64 q2 +
          BitVec.ofNat 64 q3)]
        (fun x => x.rip = top ∧
          x.mem = wr t.mem (F.slot (F.L.hidden + 3 * depth + 2)) (BitVec.ofNat 64 (k + 1)) ∧
          RegsKeep 0 t x) := by
    intro t k hp hdi hk
    refine Run1.cons ((r_load hcq hp).ev (by rw [hdi]; rfl)) fun x1 ⟨p1, g1, m1', _⟩ => ?_
    refine Run1.cons (r_addI hcq.tail p1) fun x2 ⟨p2, g2, m2'⟩ => ?_
    have hdi2 : R x2 .rdi = F.bb := by rw [upd_ne g2 (by decide), upd_ne g1 (by decide), hdi]
    refine Run1.cons ((r_store hcq.tail.tail p2).ev (by rw [hdi2]; rfl)) fun x3 ⟨p3, g3, m3'⟩ => ?_
    refine Run1.cons (r_jmp hcq.tail.tail.tail p3) fun x ⟨p, g, m⟩ =>
      Run1.nil ⟨?_, ?_, (RegsKeep.upd (clob_rsi rfl) g1).trans ((RegsKeep.upd (clob_rsi rfl) g2).trans
        ((RegsKeep.same g3).trans (RegsKeep.reg g)))⟩
    · rw [p]
      exact back_eq (by addr)
    · rw [m, m3', m2', m1', hdi2, upd_same g2, upd_same g1, hdi]
      show wr t.mem (F.slot (F.L.hidden + 3 * depth + 2))
        (rd t.mem (F.slot (F.L.hidden + 3 * depth + 2)) + 1) = _
      rw [hk]
      simp [BitVec.ofNat_add]
  intro n
  induction n with
  | zero =>
    intro k σ1 σ2 s1 s2 hkN _ hp1 hp2 hdi1 hdi2 he1 he2 hs1 hs2
    have hk : ¬ k < N := by omega
    exact (Run1.both (head s1 k (by omega) hp1 hdi1 hs1) (head s2 k (by omega) hp2 hdi2 hs2)).mono
      fun z1 z2 ⟨⟨_, r1, m1', k1, _, _⟩, ⟨_, r2, m2', k2, _, _⟩⟩ =>
        ⟨by rw [m1']; exact Outside.refl F _, by rw [m2']; exact Outside.refl F _,
          Or.inl ⟨⟨trivial, r1 hk, k1, m1' ▸ he1, by rw [m1']; exact Keep.refl F _ _⟩,
            ⟨trivial, r2 hk, k2, m2' ▸ he2, by rw [m2']; exact Keep.refl F _ _⟩⟩⟩
  | succ n ih =>
    intro k σ1 σ2 s1 s2 hkN hobs hp1 hp2 hdi1 hdi2 he1 he2 hs1 hs2
    obtain ⟨hob, hrest⟩ := execLoop_obs_succ hobs
    have hk : k < N := by omega
    -- what one run keeps through the head, the index and the body
    have mid : ∀ (s z w t : MState), z.mem = s.mem → R z .rdi = F.bb →
        w.mem = wr z.mem (F.slot ki) (lo + k.toUInt64).toBitVec → RegsKeep 0 z w →
        RegsKeep 0 w t → Keep F (depth + 1) w.mem t.mem →
        R t .rdi = F.bb ∧ ∀ j, j < 3 → rd t.mem (F.slot (F.L.hidden + 3 * depth + j)) =
          rd s.mem (F.slot (F.L.hidden + 3 * depth + j)) :=
      fun s z w t mz hdz mw kw kt kpt => ⟨by rw [regs_rdi kt, regs_rdi kw, hdz],
        fun j hj => by rw [kpt _ (by omega) (by omega), mw, rd_wr_apart _ (api j hj), mz]⟩
    have fin : ∀ (s z w t x : MState) (σ' : CT.State), Slots F depth lo N k s.mem →
        z.mem = s.mem → RegsKeep 0 s z → R z .rdi = F.bb →
        w.mem = wr z.mem (F.slot ki) (lo + k.toUInt64).toBitVec → RegsKeep 0 z w →
        Outside F w.mem t.mem → RegsKeep 0 w t → Keep F (depth + 1) w.mem t.mem →
        Enc F σ' t.mem →
        x.mem = wr t.mem (F.slot (F.L.hidden + 3 * depth + 2)) (BitVec.ofNat 64 (k + 1)) →
        RegsKeep 0 t x →
        Pre F depth s x ∧ Enc F σ' x.mem ∧ Slots F depth lo N (k + 1) x.mem := by
      intro s z w t x σ' hs mz kz hdz mw kw ot kt kpt ent mx kx
      obtain ⟨-, hsl⟩ := mid s z w t mz hdz mw kw kt kpt
      refine ⟨⟨?_, ?_, kz.trans (kw.trans (kt.trans kx))⟩, ?_, ?_, ?_, ?_⟩
      · have hsw : Outside F s.mem w.mem := by
          rw [mw, mz]; exact Outside.write_slot hF hkin _
        rw [mx]
        exact (hsw.trans ot).trans (Outside.write_slot hF (by omega) _)
      · have hsw : Keep F depth s.mem w.mem := by
          rw [mw, mz]; exact Keep.write_slot hF hd0 hkin (Or.inl hkih) _
        rw [mx]
        exact (hsw.trans (kpt.mono (Nat.le_succ depth))).trans
          (Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _)
      · rw [mx]; exact Enc.hidden hF ent (by omega) (by omega) _
      · rw [mx, rd_wr_apart _ (ap 2 0 (by omega) (by omega) (by omega)), hsl 0 (by omega), hs.1]
      · rw [mx, rd_wr_apart _ (ap 2 1 (by omega) (by omega) (by omega)), hsl 1 (by omega), hs.2.1]
      · rw [mx, rd_wr_same]
    refine (Run1.both (head s1 k (by omega) hp1 hdi1 hs1) (head s2 k (by omega) hp2 hdi2 hs2)).trans
      fun z1 z2 ⟨⟨r1, _, mz1, kz1, rsi1, rdi1⟩, ⟨r2, _, mz2, kz2, rsi2, rdi2⟩⟩ => ?_
    refine (Run1.both (setI z1 k (r1 hk) rsi1 rdi1 (by rw [mz1]; exact hs1.1))
      (setI z2 k (r2 hk) rsi2 rdi2 (by rw [mz2]; exact hs2.1))).trans
      fun w1 w2 ⟨⟨rw1, mw1, kw1⟩, ⟨rw2, mw2, kw2⟩⟩ => ?_
    refine (hbody (σ1.set i (lo + k.toUInt64)) (σ2.set i (lo + k.toUInt64)) w1 w2 hob
      (by rw [rw1]; addr) (by rw [rw2]; addr) (by rw [regs_rdi kw1, rdi1])
      (by rw [regs_rdi kw2, rdi2]) (by rw [mw1, mz1]; exact Enc.set hF he1 hki _)
      (by rw [mw2, mz2]; exact Enc.set hF he2 hki _)).trans fun t1 t2 ⟨o1, o2, r⟩ => ?_
    rcases r with ⟨⟨f1, rt1, kt1, ent1, kpt1⟩, ⟨f2, rt2, kt2, ent2, kpt2⟩⟩ |
      ⟨⟨nf1, st1⟩, ⟨nf2, st2⟩⟩
    · obtain ⟨hdt1, hsl1⟩ := mid s1 z1 w1 t1 mz1 rdi1 mw1 kw1 kt1 kpt1
      obtain ⟨hdt2, hsl2⟩ := mid s2 z2 w2 t2 mz2 rdi2 mw2 kw2 kt2 kpt2
      refine (Run1.both (next t1 k (by rw [rt1]; addr) hdt1 (by rw [hsl1 2 (by omega), hs1.2.2]))
        (next t2 k (by rw [rt2]; addr) hdt2 (by rw [hsl2 2 (by omega), hs2.2.2]))).trans
        fun x1 x2 ⟨⟨rx1, mx1, kx1⟩, ⟨rx2, mx2, kx2⟩⟩ => ?_
      obtain ⟨pre1, enc1, sl1⟩ := fin s1 z1 w1 t1 x1 _ hs1 mz1 kz1 rdi1 mw1 kw1 o1 kt1 kpt1 ent1
        mx1 kx1
      obtain ⟨pre2, enc2, sl2⟩ := fin s2 z2 w2 t2 x2 _ hs2 mz2 kz2 rdi2 mw2 kw2 o2 kt2 kpt2 ent2
        mx2 kx2
      exact (ih (k + 1) _ _ x1 x2 (by omega) hrest rx1 rx2 (by rw [regs_rdi pre1.2.2, hdi1])
        (by rw [regs_rdi pre2.2.2, hdi2]) enc1 enc2 sl1 sl2).mono fun v1 v2 hp =>
          RPost.pre pre1 pre2 ⟨fun h => ⟨f1, h⟩, fun h => h.2⟩ ⟨fun h => ⟨f2, h⟩, fun h => h.2⟩ hp
    · refine Both.refl ⟨?_, ?_, Or.inr ⟨⟨fun hf => nf1 hf.1, st1⟩, ⟨fun hf => nf2 hf.1, st2⟩⟩⟩
      · refine Outside.trans ?_ o1
        rw [mw1, mz1]; exact Outside.write_slot hF hkin _
      · refine Outside.trans ?_ o2
        rw [mw2, mz2]; exact Outside.write_slot hF hkin _

theorem simS_loop {i : Var} {lo hi : Exp} {b : Stmt} (hb : Correct F env b) :
    Correct F env (.loop i lo hi b) := by
  intro depth code a rest h hc hd σ1 σ2 s1 s2 hobs hp1 hp2 hdi1 hdi2 he1 he2
  obtain ⟨clo, chi, cb, ki, hclo, hchi, hcb, hki, l1, l2, l3, l4, l5, l6, m1, m2, m3, le, n1, n2,
    n3, q1, q2, q3, lb, hlb, hcode⟩ := compileS_loop h
  obtain ⟨hol, hoh, hlo, hhi, hit⟩ := exec_obs_loop hobs
  have hd1 : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hdb : F.L.hidden + 3 * (depth + 1 + loopDepth b) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  have ap : ∀ j j', j < 3 → j' < 3 → j ≠ j' →
      Apart (F.slot (F.L.hidden + 3 * depth + j)) (F.slot (F.L.hidden + 3 * depth + j')) :=
    fun j j' hj hj' hne => slot_apart hF (by omega) (by omega) (by omega)
  rw [hcode] at hc
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hc
  obtain ⟨r, hr, hE⟩ := simE lo hclo hc hp1 hp2 hdi1 hdi2 he1 he2 hol
  rw [stk0, Option.some.injEq] at hr
  subst hr
  refine hE.trans fun t1 t2 ⟨⟨p1, m1', v1, k1⟩, ⟨p2, m2', v2, k2⟩⟩ => ?_
  obtain ⟨r', hr', hE'⟩ := simE hi hchi (CodeAt.right hc) p1 p2
    (by rw [regs_rdi k1.zero, hdi1]) (by rw [regs_rdi k2.zero, hdi2]) (m1' ▸ he1) (m2' ▸ he2) hoh
  rw [stk1, Option.some.injEq] at hr'
  subst hr'
  have hc3 := CodeAt.right (CodeAt.right hc)
  -- the code before the head: the three hidden slots
  have pro : ∀ (s t u : MState) (σ : CT.State), R s .rdi = F.bb → Enc F σ s.mem →
      eval σ lo = eval σ1 lo → eval σ hi = eval σ1 hi →
      EOut 0 .rsi (eval σ lo).toBitVec (a + BitVec.ofNat 64 (lenL clo.toList)) s t →
      EOut 1 .r8 (eval σ hi).toBitVec (a + BitVec.ofNat 64 (lenL clo.toList) +
        BitVec.ofNat 64 (lenL chi.toList)) t u →
      Run1 env u [ev0 (a + BitVec.ofNat 64 (lenL clo.toList) + BitVec.ofNat 64 (lenL chi.toList)),
        ev0 (a + BitVec.ofNat 64 (lenL clo.toList) + BitVec.ofNat 64 (lenL chi.toList) +
          BitVec.ofNat 64 l1),
        ev0 (a + BitVec.ofNat 64 (lenL clo.toList) + BitVec.ofNat 64 (lenL chi.toList) +
          BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2),
        ⟨a + BitVec.ofNat 64 (lenL clo.toList) + BitVec.ofNat 64 (lenL chi.toList) +
          BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3,
          F.slot (F.L.hidden + 3 * depth + 0), 8, true, []⟩,
        ⟨a + BitVec.ofNat 64 (lenL clo.toList) + BitVec.ofNat 64 (lenL chi.toList) +
          BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 + BitVec.ofNat 64 l4,
          F.slot (F.L.hidden + 3 * depth + 1), 8, true, []⟩,
        ⟨a + BitVec.ofNat 64 (lenL clo.toList) + BitVec.ofNat 64 (lenL chi.toList) +
          BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 + BitVec.ofNat 64 l4 +
          BitVec.ofNat 64 l5, F.slot (F.L.hidden + 3 * depth + 2), 8, true, []⟩]
        (fun x => x.rip = a + BitVec.ofNat 64 (lenL clo.toList) +
          BitVec.ofNat 64 (lenL chi.toList) + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 +
          BitVec.ofNat 64 l3 + BitVec.ofNat 64 l4 + BitVec.ofNat 64 l5 + BitVec.ofNat 64 l6 ∧
          Pre F depth s x ∧ R x .rdi = F.bb ∧ Enc F σ x.mem ∧
          Slots F depth (eval σ1 lo) (iters (eval σ1 lo) (eval σ1 hi)) 0 x.mem) := by
    intro s t u σ hdi he hl hh ⟨_, mt, vt, kt⟩ ⟨pu, mu, vu, ku⟩
    have hrsi : R u .rsi = (eval σ1 lo).toBitVec := by
      rw [ku _ (not_clob_stk stk0 Nat.zero_lt_one), vt, hl]
    have hr8 : R u .r8 = (eval σ1 hi).toBitVec := by rw [vu, hh]
    have hdiu : R u .rdi = F.bb := by rw [regs_rdi ku.zero, regs_rdi kt.zero, hdi]
    refine Run1.cons (r_zero hc3 pu) fun x1 ⟨p1, g1, m1⟩ => ?_
    refine Run1.cons (r_sub hc3.tail p1) fun x2 ⟨p2, g2, m2, f2⟩ => ?_
    refine Run1.cons (r_cmovB hc3.tail.tail p2) fun x3 ⟨p3, g3, m3⟩ => ?_
    have hdi3 : R x3 .rdi = F.bb := by
      rw [upd_ne g3 (by decide), upd_ne g2 (by decide), upd_ne g1 (by decide), hdiu]
    have hrsi3 : R x3 .rsi = (eval σ1 lo).toBitVec := by
      rw [upd_ne g3 (by decide), upd_ne g2 (by decide), upd_ne g1 (by decide), hrsi]
    have hrax3 : R x3 .rax = 0 := by
      rw [upd_ne g3 (by decide), upd_ne g2 (by decide), upd_same g1]
    have h2rax : R x2 .rax = 0 := by rw [upd_ne g2 (by decide), upd_same g1]
    have h2r8 : R x2 .r8 = (eval σ1 hi).toBitVec - (eval σ1 lo).toBitVec := by
      rw [upd_same g2, upd_ne g1 (by decide), upd_ne g1 (by decide), hr8, hrsi]
    have hr83 : R x3 .r8 = BitVec.ofNat 64 (iters (eval σ1 lo) (eval σ1 hi)) := by
      rw [upd_same g3, f2, upd_ne g1 (by decide), upd_ne g1 (by decide), hr8, hrsi, h2r8, h2rax,
        ← iters_bv]
      by_cases hlt : (eval σ1 hi).toBitVec.toNat < (eval σ1 lo).toBitVec.toNat
      · rw [if_neg (by rw [ofBool_eq_zero]; simpa using hlt), if_pos hlt]
      · rw [if_pos (by rw [ofBool_eq_zero]; simpa using hlt), if_neg hlt]
    refine Run1.cons ((r_store hc3.tail.tail.tail p3).ev (by rw [hdi3]; rfl))
      fun x4 ⟨p4, g4, m4⟩ => ?_
    refine Run1.cons ((r_store hc3.tail.tail.tail.tail p4).ev (by rw [g4, hdi3]; rfl))
      fun x5 ⟨p5, g5, m5⟩ => ?_
    refine Run1.cons ((r_store hc3.tail.tail.tail.tail.tail p5).ev (by rw [g5, g4, hdi3]; rfl))
      fun x ⟨p, g, m⟩ => Run1.nil ?_
    have hm : x.mem = wr (wr (wr s.mem (F.slot (F.L.hidden + 3 * depth + 0))
        (eval σ1 lo).toBitVec) (F.slot (F.L.hidden + 3 * depth + 1))
        (BitVec.ofNat 64 (iters (eval σ1 lo) (eval σ1 hi))))
        (F.slot (F.L.hidden + 3 * depth + 2)) (BitVec.ofNat 64 0) := by
      rw [m, m5, m4, m3, m2, m1, mu, mt]
      simp only [g5, g4, hdi3, hrax3, hr83, hrsi3]
      rfl
    refine ⟨p, ⟨?_, ?_, ?_⟩, by rw [g, g5, g4, hdi3], ?_, ?_, ?_, ?_⟩
    · rw [hm]
      exact ((Outside.write_slot hF (by omega) _).trans (Outside.write_slot hF (by omega) _)).trans
        (Outside.write_slot hF (by omega) _)
    · rw [hm]
      exact ((Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _).trans
        (Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _)).trans
        (Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _)
    · exact kt.zero.trans (ku.zero.trans ((RegsKeep.upd clob_rax g1).trans
        ((RegsKeep.upd (clob_stk stk1 (Nat.zero_le 1)) g2).trans
        ((RegsKeep.upd (clob_stk stk1 (Nat.zero_le 1)) g3).trans ((RegsKeep.same g4).trans
        ((RegsKeep.same g5).trans (RegsKeep.same g)))))))
    · rw [hm]
      exact Enc.hidden hF (Enc.hidden hF (Enc.hidden hF he (by omega) (by omega) _)
        (by omega) (by omega) _) (by omega) (by omega) _
    · rw [hm, rd_wr_apart _ (ap 2 0 (by omega) (by omega) (by omega)),
        rd_wr_apart _ (ap 1 0 (by omega) (by omega) (by omega)), rd_wr_same]
    · rw [hm, rd_wr_apart _ (ap 2 1 (by omega) (by omega) (by omega)), rd_wr_same]
    · rw [hm, rd_wr_same]
  have hcl := hc3.tail.tail.tail.tail.tail.tail
  have hbody : SimOK F env (depth + 1) b cb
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
  refine hE'.trans fun u1 u2 ⟨q1, q2⟩ =>
    (Run1.both (pro _ _ _ _ hdi1 he1 rfl rfl ⟨p1, m1', v1, k1⟩ q1)
      (pro _ _ _ _ hdi2 he2 hlo.symm hhi.symm ⟨p2, m2', v2, k2⟩ q2)).trans
      fun x1 x2 ⟨⟨rx1, pre1, d1, en1, sl1⟩, ⟨rx2, pre2, d2, en2, sl2⟩⟩ => ?_
  exact (loop_iter hF hki hd1 hcl hbody (eval σ1 lo) (iters (eval σ1 lo) (eval σ1 hi))
    (iters_lt _ _) (iters (eval σ1 lo) (eval σ1 hi)) 0 σ1 σ2 x1 x2 (by omega) hit rx1 rx2 d1 d2
    en1 en2 sl1 sl2).mono fun v1 v2 hp =>
      SPost.of_RPost (RPost.pre pre1 pre2 Iff.rfl Iff.rfl hp) Iff.rfl
        (by simp only [Fits, hlo, hhi]) rfl (by simp only [CT.run, hlo, hhi])
        (by rw [hcode]; addr)

/-- Iterations of a `while` loop from its head, with fuel `f` left, in two runs. -/
theorem whl_iter {depth : Nat} {c : Exp} {b : Stmt} {cc cb : Array Instr}
    (hcc : compileE F.L 0 c = .ok cc) (hd : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots)
    {top : W} {m1 m2 le n1 n2 lt lc lb : Nat} {rest : List Instr}
    (hc : CodeAt env top (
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
    (hbody : SimOK F env (depth + 1) b cb
      (top + BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc))) :
    ∀ f σ1 σ2 s1 s2, f < 2 ^ 64 →
      (execWhile .std c (exec .std b) f σ1).2 = (execWhile .std c (exec .std b) f σ2).2 →
      s1.rip = top → s2.rip = top → R s1 .rdi = F.bb → R s2 .rdi = F.bb →
      Enc F σ1 s1.mem → Enc F σ2 s2.mem →
      rd s1.mem (F.slot (F.L.hidden + 3 * depth + 0)) = BitVec.ofNat 64 f →
      rd s2.mem (F.slot (F.L.hidden + 3 * depth + 0)) = BitVec.ofNat 64 f →
      Both env s1 s2 (RPost F env depth (whileAll c (Fits F.L b) (CT.run b) f σ1)
        (whileAll c (Fits F.L b) (CT.run b) f σ2) (runWhile c (CT.run b) f σ1)
        (runWhile c (CT.run b) f σ2)
        (top + BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc +
          lenL cb.toList + lb)) s1 s2) := by
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  -- the head: load the fuel, leave when it is zero
  have head : ∀ (s : MState) (f : Nat), f < 2 ^ 64 → s.rip = top → R s .rdi = F.bb →
      rd s.mem (F.slot (F.L.hidden + 3 * depth + 0)) = BitVec.ofNat 64 f →
      Run1 env s [⟨top, F.slot (F.L.hidden + 3 * depth + 0), 8, false, []⟩,
        ev0 (top + BitVec.ofNat 64 m1), ev0 (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2)]
        (fun z => (f = 0 → z.rip = top + BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 +
            lenL cc.toList + lt + lc + lenL cb.toList + lb)) ∧
          (f ≠ 0 → z.rip = top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 le) ∧
          z.mem = s.mem ∧ RegsKeep 0 s z ∧ R z .rsi = BitVec.ofNat 64 f ∧ R z .rdi = F.bb) := by
    intro s f hf hp hdi hfs
    refine Run1.cons ((r_load hc hp).ev (by rw [hdi]; rfl)) fun z1 ⟨p1, g1, m1', _⟩ => ?_
    refine Run1.cons (r_test hc.tail p1) fun z2 ⟨p2, g2, m2', f2⟩ => ?_
    refine Run1.cons (r_je hc.tail.tail p2) fun z3 ⟨p3, g3, m3'⟩ => Run1.nil ?_
    have hrsi : R z1 .rsi = BitVec.ofNat 64 f := by rw [upd_same g1, hdi, ← hfs]; rfl
    have hzf : z2.reg Isa.Core.Loc.zf = 0 ↔ f ≠ 0 := by
      rw [f2, hrsi, ofBool_eq_zero]
      constructor
      · intro h h0; exact h (by rw [h0]; rfl)
      · intro h h0
        have := congrArg BitVec.toNat h0
        rw [toNat_ofNat_lt hf] at this
        exact h (by simpa using this)
    refine ⟨fun h0 => ?_, fun h0 => ?_, by rw [m3', m2', m1'],
      (RegsKeep.upd (clob_rsi rfl) g1).trans ((RegsKeep.same g2).trans (RegsKeep.reg g3)),
      by rw [R_of_reg g3, g2, hrsi], by rw [R_of_reg g3, g2, upd_ne g1 (by decide), hdi]⟩
    · rw [p3, if_neg (fun h => hzf.1 h h0)]
      addr
    · rw [p3, if_pos (hzf.2 h0)]
  -- one unit of fuel less
  have hc4 := hc.tail.tail.tail
  have dec : ∀ (z : MState) (f : Nat), f + 1 < 2 ^ 64 → z.rip = top + BitVec.ofNat 64 m1 +
      BitVec.ofNat 64 m2 + BitVec.ofNat 64 le → R z .rsi = BitVec.ofNat 64 (f + 1) →
      R z .rdi = F.bb →
      Run1 env z [ev0 (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 le),
        ⟨top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 le + BitVec.ofNat 64 n1,
          F.slot (F.L.hidden + 3 * depth + 0), 8, true, []⟩]
        (fun w => w.rip = top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 le +
          BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 ∧
          w.mem = wr z.mem (F.slot (F.L.hidden + 3 * depth + 0)) (BitVec.ofNat 64 f) ∧
          RegsKeep 0 z w) := by
    intro z f hf hp hrsi hdi
    refine Run1.cons (r_subI hc4 hp) fun w1 ⟨p1, g1, m1'⟩ => ?_
    have hdi1 : R w1 .rdi = F.bb := by rw [upd_ne g1 (by decide), hdi]
    refine Run1.cons ((r_store hc4.tail p1).ev (by rw [hdi1]; rfl)) fun w ⟨p, g, m⟩ =>
      Run1.nil ⟨p, ?_, (RegsKeep.upd (clob_rsi rfl) g1).trans (RegsKeep.same g)⟩
    rw [m, m1', hdi1, upd_same g1, hrsi]
    have e : BitVec.ofNat 64 (f + 1) - 1 = BitVec.ofNat 64 f := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub]
      omega
    rw [e]; rfl
  have hc6 := hc4.tail.tail
  have hc7 := CodeAt.right hc6
  -- the condition's test and branch
  have tj : ∀ (w u : MState) (σ : CT.State),
      EOut 0 .rsi (eval σ c).toBitVec (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 +
        BitVec.ofNat 64 le + BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 +
        BitVec.ofNat 64 (lenL cc.toList)) w u →
      Run1 env u [ev0 (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 le +
          BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 + BitVec.ofNat 64 (lenL cc.toList)),
        ev0 (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 le +
          BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 + BitVec.ofNat 64 (lenL cc.toList) +
          BitVec.ofNat 64 lt)]
        (fun v => (eval σ c = 0 → v.rip = top + BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 +
            lenL cc.toList + lt + lc + lenL cb.toList + lb)) ∧
          (eval σ c ≠ 0 → v.rip = top + BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 +
            lenL cc.toList + lt + lc)) ∧ v.mem = w.mem ∧ RegsKeep 0 w v) := by
    intro w u σ ⟨pu, mu, vu, ku⟩
    refine Run1.cons (r_test hc7 pu) fun v1 ⟨p1, g1, m1', f1⟩ => ?_
    refine Run1.cons (r_je hc7.tail p1) fun v ⟨p, g, m⟩ => Run1.nil ?_
    refine ⟨fun hz => ?_, fun hz => ?_, by rw [m, m1', mu],
      ku.zero.trans ((RegsKeep.same g1).trans (RegsKeep.reg g))⟩
    · rw [p, f1, vu, if_neg (by rw [ofBool_eq_zero]; simp [hz])]
      addr
    · rw [p, f1, vu, if_pos (by rw [ofBool_eq_zero]; exact fun e => hz ((word_zero _).1 e))]
      addr
  -- the jump back
  have hcj := CodeAt.right hc7.tail.tail
  have back : ∀ t : MState, t.rip = top + BitVec.ofNat 64 (m1 + m2 + le + n1 + n2 +
      lenL cc.toList + lt + lc) + BitVec.ofNat 64 (lenL cb.toList) →
      Run1 env t [ev0 (top + BitVec.ofNat 64 m1 + BitVec.ofNat 64 m2 + BitVec.ofNat 64 le +
          BitVec.ofNat 64 n1 + BitVec.ofNat 64 n2 + BitVec.ofNat 64 (lenL cc.toList) +
          BitVec.ofNat 64 lt + BitVec.ofNat 64 lc + BitVec.ofNat 64 (lenL cb.toList))]
        (fun x => x.rip = top ∧ x.mem = t.mem ∧ RegsKeep 0 t x) := by
    intro t hp
    refine Run1.cons (r_jmp hcj (by rw [hp]; addr)) fun x ⟨px, gx, mx⟩ =>
      Run1.nil ⟨?_, mx, RegsKeep.reg gx⟩
    rw [px]
    exact back_eq (by addr)
  intro f
  induction f with
  | zero =>
    intro σ1 σ2 s1 s2 hf _ hp1 hp2 hdi1 hdi2 he1 he2 hs1 hs2
    exact (Run1.both (head s1 0 hf hp1 hdi1 hs1) (head s2 0 hf hp2 hdi2 hs2)).mono
      fun z1 z2 ⟨⟨r1, _, m1', k1, _, _⟩, ⟨r2, _, m2', k2, _, _⟩⟩ =>
        ⟨by rw [m1']; exact Outside.refl F _, by rw [m2']; exact Outside.refl F _,
          Or.inl ⟨⟨trivial, r1 rfl, k1, m1' ▸ he1, by rw [m1']; exact Keep.refl F _ _⟩,
            ⟨trivial, r2 rfl, k2, m2' ▸ he2, by rw [m2']; exact Keep.refl F _ _⟩⟩⟩
  | succ f ih =>
    intro σ1 σ2 s1 s2 hf hobs hp1 hp2 hdi1 hdi2 he1 he2 hs1 hs2
    obtain ⟨hoc, hiff, hob⟩ := execWhile_obs_succ hobs
    refine (Run1.both (head s1 (f + 1) hf hp1 hdi1 hs1)
      (head s2 (f + 1) hf hp2 hdi2 hs2)).trans
      fun z1 z2 ⟨⟨_, r1, mz1, kz1, rsi1, rdi1⟩, ⟨_, r2, mz2, kz2, rsi2, rdi2⟩⟩ => ?_
    refine (Run1.both (dec z1 f hf (r1 (by omega)) rsi1 rdi1)
      (dec z2 f hf (r2 (by omega)) rsi2 rdi2)).trans
      fun w1 w2 ⟨⟨rw1, mw1, kw1⟩, ⟨rw2, mw2, kw2⟩⟩ => ?_
    -- what one run keeps from its start to the code of the condition
    have pw : ∀ (s z w : MState) (σ : CT.State), z.mem = s.mem → RegsKeep 0 s z →
        w.mem = wr z.mem (F.slot (F.L.hidden + 3 * depth + 0)) (BitVec.ofNat 64 f) →
        RegsKeep 0 z w → Enc F σ s.mem → R s .rdi = F.bb →
        Pre F depth s w ∧ Enc F σ w.mem ∧ R w .rdi = F.bb :=
      fun s z w σ mz kz mw kw he hdi => ⟨⟨by rw [mw, mz]; exact Outside.write_slot hF (by omega) _,
        by rw [mw, mz]; exact Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _,
        kz.trans kw⟩, by rw [mw, mz]; exact Enc.hidden hF he (by omega) (by omega) _,
        by rw [regs_rdi kw, regs_rdi kz, hdi]⟩
    obtain ⟨pw1, ew1, dw1⟩ := pw s1 z1 w1 σ1 mz1 kz1 mw1 kw1 he1 hdi1
    obtain ⟨pw2, ew2, dw2⟩ := pw s2 z2 w2 σ2 mz2 kz2 mw2 kw2 he2 hdi2
    obtain ⟨r, hr, hE⟩ := simE c hcc hc6 rw1 rw2 dw1 dw2 ew1 ew2 hoc
    rw [stk0, Option.some.injEq] at hr
    subst hr
    refine hE.trans fun u1 u2 ⟨o1, o2⟩ =>
      (Run1.both (tj _ _ _ o1) (tj _ _ _ o2)).trans
        fun v1 v2 ⟨⟨rv1, rv1', mv1, kv1⟩, ⟨rv2, rv2', mv2, kv2⟩⟩ => ?_
    have pv1 : Pre F depth s1 v1 := pw1.trans (Pre.of_mem mv1 kv1)
    have pv2 : Pre F depth s2 v2 := pw2.trans (Pre.of_mem mv2 kv2)
    by_cases hz : eval σ1 c = 0
    · -- the condition is false: leave
      have hz2 : eval σ2 c = 0 := Decidable.byContradiction fun h' => hiff.2 h' hz
      refine Both.refl ⟨pv1.1, pv2.1, Or.inl ⟨⟨fun h => absurd hz h, rv1 hz, pv1.2.2,
        ?_, pv1.2.1⟩, ⟨fun h => absurd hz2 h, rv2 hz2, pv2.2.2, ?_, pv2.2.1⟩⟩⟩
      · simp only [runWhile, hz, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [mv1]; exact ew1
      · simp only [runWhile, hz2, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [mv2]; exact ew2
    · -- the body, the jump back, the next iterations
      have hz2 : eval σ2 c ≠ 0 := hiff.1 hz
      obtain ⟨hb, hrest⟩ := hob hz
      refine (hbody σ1 σ2 v1 v2 hb (rv1' hz) (rv2' hz2)
        (by rw [regs_rdi pv1.2.2, hdi1]) (by rw [regs_rdi pv2.2.2, hdi2])
        (by rw [mv1]; exact ew1) (by rw [mv2]; exact ew2)).trans fun t1 t2 ⟨o1, o2, r⟩ => ?_
      rcases r with ⟨⟨f1, rt1, kt1, ent1, kpt1⟩, ⟨f2, rt2, kt2, ent2, kpt2⟩⟩ |
        ⟨⟨nf1, st1⟩, ⟨nf2, st2⟩⟩
      · refine (Run1.both (back t1 rt1) (back t2 rt2)).trans
          fun x1 x2 ⟨⟨rx1, mx1, kx1⟩, ⟨rx2, mx2, kx2⟩⟩ => ?_
        have px1 : Pre F depth s1 x1 := pv1.trans ⟨by rw [mx1]; exact o1,
          by rw [mx1]; exact kpt1.mono (Nat.le_succ depth), kt1.trans kx1⟩
        have px2 : Pre F depth s2 x2 := pv2.trans ⟨by rw [mx2]; exact o2,
          by rw [mx2]; exact kpt2.mono (Nat.le_succ depth), kt2.trans kx2⟩
        have sl : ∀ (z w v t x : MState), w.mem = wr z.mem (F.slot (F.L.hidden + 3 * depth + 0))
            (BitVec.ofNat 64 f) → v.mem = w.mem → Keep F (depth + 1) v.mem t.mem →
            x.mem = t.mem →
            rd x.mem (F.slot (F.L.hidden + 3 * depth + 0)) = BitVec.ofNat 64 f :=
          fun z w v t x mw mv kpt mx => by
            rw [mx, kpt _ (by omega) (by omega), mv, mw, rd_wr_same]
        exact (ih _ _ x1 x2 (by omega) hrest rx1 rx2 (by rw [regs_rdi px1.2.2, hdi1])
          (by rw [regs_rdi px2.2.2, hdi2]) (by rw [mx1]; exact ent1) (by rw [mx2]; exact ent2)
          (sl z1 w1 v1 t1 x1 mw1 mv1 kpt1 mx1) (sl z2 w2 v2 t2 x2 mw2 mv2 kpt2 mx2)).mono
          fun y1 y2 hp => (RPost.pre px1 px2 ⟨fun h _ => ⟨f1, h⟩, fun h => (h hz).2⟩
            ⟨fun h _ => ⟨f2, h⟩, fun h => (h hz2).2⟩ hp).state
              (by simp [runWhile, hz]) (by simp [runWhile, hz2])
      · exact Both.refl ⟨pv1.1.trans o1, pv2.1.trans o2,
          Or.inr ⟨⟨fun h => nf1 (h hz).1, st1⟩, ⟨fun h => nf2 (h hz2).1, st2⟩⟩⟩

theorem simS_whl {c : Exp} {fuel : Nat} {b : Stmt} (hb : Correct F env b) :
    Correct F env (.whl c fuel b) := by
  intro depth code a rest h hc hd σ1 σ2 s1 s2 hobs hp1 hp2 hdi1 hdi2 he1 he2
  obtain ⟨hfuel, cc, cb, hcc, hcb, l1, l2, m1, m2, le, n1, n2, lt, lc, lb, hlb, hcode⟩ :=
    compileS_whl h
  have hd1 : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hdb : F.L.hidden + 3 * (depth + 1 + loopDepth b) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  rw [hcode] at hc
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hc
  have pro : ∀ (s : MState) (σ : CT.State), s.rip = a → R s .rdi = F.bb → Enc F σ s.mem →
      Run1 env s [ev0 a, ⟨a + BitVec.ofNat 64 l1, F.slot (F.L.hidden + 3 * depth + 0), 8, true,
        []⟩] (fun x => x.rip = a + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 ∧ Pre F depth s x ∧
          R x .rdi = F.bb ∧ Enc F σ x.mem ∧
          rd x.mem (F.slot (F.L.hidden + 3 * depth + 0)) = BitVec.ofNat 64 fuel) := by
    intro s σ hp hdi he
    refine Run1.cons (r_movRI hc hp) fun x1 ⟨p1, g1, m1'⟩ => ?_
    have hdi1 : R x1 .rdi = F.bb := by rw [upd_ne g1 (by decide), hdi]
    refine Run1.cons ((r_store hc.tail p1).ev (by rw [hdi1]; rfl)) fun x ⟨p, g, m⟩ =>
      Run1.nil ?_
    have hm : x.mem = wr s.mem (F.slot (F.L.hidden + 3 * depth + 0)) (BitVec.ofNat 64 fuel) := by
      rw [m, m1', hdi1, upd_same g1]; rfl
    refine ⟨p, ⟨?_, ?_, (RegsKeep.upd (clob_rsi rfl) g1).trans (RegsKeep.same g)⟩,
      by rw [g, hdi1], ?_, by rw [hm, rd_wr_same]⟩
    · rw [hm]; exact Outside.write_slot hF (by omega) _
    · rw [hm]; exact Keep.write_slot hF hd0 (by omega) (Or.inr (by omega)) _
    · rw [hm]; exact Enc.hidden hF he (by omega) (by omega) _
  have hcw := hc.tail.tail
  have hbody : SimOK F env (depth + 1) b cb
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
  exact (Run1.both (pro s1 σ1 hp1 hdi1 he1) (pro s2 σ2 hp2 hdi2 he2)).trans
    fun x1 x2 ⟨⟨rx1, pre1, d1, en1, sl1⟩, ⟨rx2, pre2, d2, en2, sl2⟩⟩ =>
      (whl_iter hF hcc hd1 hcw hbody fuel σ1 σ2 x1 x2 hfuel hobs rx1 rx2 d1 d2 en1 en2 sl1
        sl2).mono fun v1 v2 hp =>
        SPost.of_RPost (RPost.pre pre1 pre2 Iff.rfl Iff.rfl hp) Iff.rfl Iff.rfl rfl rfl
          (by rw [hcode]; addr)

end X64.Leak
