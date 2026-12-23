import X64.Leak.Expr

/-!
# Statements without loops, two runs at a time

`SimS F env depth st σ1 σ2 s1 s2 e` says what the code of `st` does from two states `s1`, `s2`
that hold `σ1` and `σ2`: whatever unspecified values the runs take, they yield the same events
and either both reach `e` with what `X64/Proof/Stmt.lean`'s `SimS` says of one run (the stores
fit, the block holds `run st σ`, `rdi` and `rsp` are kept, the hidden slots of the loops around
depth `depth` are kept), or both stop at `ud2` because a store does not fit. Memory outside the
block is the same in both cases. `SimOK` says this for every two IR states whose IR traces for
`st` are equal, and `Correct` for the code `compileS` gives `st` at any depth and address.

The straight-line pieces (`run_set`, `run_load`, `run_store`, `run_testJe`) are one-run lemmas
whose events are written out in what the two runs share; `Run1.both` puts the two runs together.
-/

namespace X64.Leak

open X86 CT
open X64.Proof (Frame Clob Fits stk0 stk1 clob_stk not_clob_stk not_clob_rdi not_clob_rsp
  clob_rax lenL lenL_cons lenL_nil lenL_append ofNat_add_assoc compileS_skip compileS_assign
  compileS_declassify compileS_load compileS_store compileS_seq compileS_ite slot_lt_nslots
  addr_eq word_zero)

variable {F : Frame} {env : Env}

/-- One run of the code of `st` from `s`, holding `σ`, ended normally at `e` in `t`. -/
def SNorm (F : Frame) (depth : Nat) (st : Stmt) (σ : CT.State) (e : W) (s t : MState) : Prop :=
  Fits F.L st σ ∧ t.rip = e ∧ RegsKeep 0 s t ∧ Enc F (CT.run st σ) t.mem ∧
    Keep F depth s.mem t.mem

/-- One run of the code of `st` stopped at `ud2` in `t`, because a store did not fit. -/
def SStop (F : Frame) (env : Env) (st : Stmt) (σ : CT.State) (t : MState) : Prop :=
  ¬ Fits F.L st σ ∧ Stopped env t

def SPost (F : Frame) (env : Env) (depth : Nat) (st : Stmt) (σ1 σ2 : CT.State) (e : W)
    (s1 s2 t1 t2 : MState) : Prop :=
  Outside F s1.mem t1.mem ∧ Outside F s2.mem t2.mem ∧
    ((SNorm F depth st σ1 e s1 t1 ∧ SNorm F depth st σ2 e s2 t2) ∨
      (SStop F env st σ1 t1 ∧ SStop F env st σ2 t2))

def SimS (F : Frame) (env : Env) (depth : Nat) (st : Stmt) (σ1 σ2 : CT.State) (s1 s2 : MState)
    (e : W) : Prop :=
  Both env s1 s2 (SPost F env depth st σ1 σ2 e s1 s2)

def SimOK (F : Frame) (env : Env) (depth : Nat) (st : Stmt) (code : Array Instr) (a : W) :
    Prop :=
  ∀ (σ1 σ2 : CT.State) (s1 s2 : MState), (exec .std st σ1).2 = (exec .std st σ2).2 →
    s1.rip = a → s2.rip = a → R s1 .rdi = F.bb → R s2 .rdi = F.bb →
    Enc F σ1 s1.mem → Enc F σ2 s2.mem →
    SimS F env depth st σ1 σ2 s1 s2 (a + BitVec.ofNat 64 (lenL code.toList))

def Correct (F : Frame) (env : Env) (st : Stmt) : Prop :=
  ∀ {depth : Nat} {code : Array Instr} {a : W} {rest : List Instr},
    compileS F.L depth st = .ok code → CodeAt env a (code.toList ++ rest) →
    F.L.hidden + 3 * (depth + loopDepth st) ≤ F.L.nslots → SimOK F env depth st code a

/-- Steps that change nothing the code of a statement reads or keeps. -/
def Pre (F : Frame) (depth : Nat) (s t : MState) : Prop :=
  Outside F s.mem t.mem ∧ Keep F depth s.mem t.mem ∧ RegsKeep 0 s t

theorem Pre.of_mem {depth : Nat} {s t : MState} (hm : t.mem = s.mem) (hk : RegsKeep 0 s t) :
    Pre F depth s t := ⟨by rw [hm]; exact Outside.refl F _, by rw [hm]; exact Keep.refl F depth _, hk⟩

theorem SPost.pre {depth : Nat} {st : Stmt} {σ1 σ2 : CT.State} {e : W} {s1 s2 z1 z2 t1 t2 : MState}
    (p1 : Pre F depth s1 z1) (p2 : Pre F depth s2 z2)
    (h : SPost F env depth st σ1 σ2 e z1 z2 t1 t2) : SPost F env depth st σ1 σ2 e s1 s2 t1 t2 := by
  obtain ⟨o1, o2, r⟩ := h
  refine ⟨p1.1.trans o1, p2.1.trans o2, r.imp (fun ⟨n1, n2⟩ => ⟨?_, ?_⟩) id⟩
  · obtain ⟨f, r, k, en, kp⟩ := n1
    exact ⟨f, r, p1.2.2.trans k, en, p1.2.1.trans kp⟩
  · obtain ⟨f, r, k, en, kp⟩ := n2
    exact ⟨f, r, p2.2.2.trans k, en, p2.2.1.trans kp⟩

/-- The code of `st` after steps that change nothing it reads or keeps. -/
theorem SimS.pre {depth : Nat} {st : Stmt} {σ1 σ2 : CT.State} {e : W} {s1 s2 z1 z2 : MState}
    (p1 : Pre F depth s1 z1) (p2 : Pre F depth s2 z2) (h : SimS F env depth st σ1 σ2 z1 z2 e) :
    Both env z1 z2 (SPost F env depth st σ1 σ2 e s1 s2) :=
  h.mono fun _ _ => SPost.pre p1 p2

/-- Steps after the code of `st` that change no memory. -/
theorem SimS.post {depth : Nat} {st : Stmt} {σ1 σ2 : CT.State} {e e' : W} {s1 s2 : MState}
    (h : SimS F env depth st σ1 σ2 s1 s2 e)
    (hn : ∀ t1 t2 : MState, t1.rip = e → t2.rip = e → Both env t1 t2 fun v1 v2 =>
      (v1.rip = e' ∧ v1.mem = t1.mem ∧ RegsKeep 0 t1 v1) ∧
      (v2.rip = e' ∧ v2.mem = t2.mem ∧ RegsKeep 0 t2 v2)) :
    SimS F env depth st σ1 σ2 s1 s2 e' := by
  refine h.trans fun t1 t2 ⟨o1, o2, r⟩ => ?_
  rcases r with ⟨⟨f1, r1, k1, en1, kp1⟩, ⟨f2, r2, k2, en2, kp2⟩⟩ | hs
  · refine (hn t1 t2 r1 r2).mono fun v1 v2 ⟨⟨q1, m1, j1⟩, ⟨q2, m2, j2⟩⟩ => ⟨m1 ▸ o1, m2 ▸ o2,
      Or.inl ⟨⟨f1, q1, k1.trans j1, m1 ▸ en1, m1 ▸ kp1⟩, ⟨f2, q2, k2.trans j2, m2 ▸ en2, m2 ▸ kp2⟩⟩⟩
  · exact Both.refl ⟨o1, o2, Or.inr hs⟩

/-- A statement that runs as `st'` from both IR states, with its end at `e'`. -/
theorem SPost.congr {depth : Nat} {st st' : Stmt} {σ1 σ2 : CT.State} {e e' : W}
    {s1 s2 t1 t2 : MState} (h : SPost F env depth st' σ1 σ2 e s1 s2 t1 t2)
    (hf1 : Fits F.L st σ1 ↔ Fits F.L st' σ1) (hf2 : Fits F.L st σ2 ↔ Fits F.L st' σ2)
    (hr1 : CT.run st σ1 = CT.run st' σ1) (hr2 : CT.run st σ2 = CT.run st' σ2) (he : e = e') :
    SPost F env depth st σ1 σ2 e' s1 s2 t1 t2 := by
  obtain ⟨o1, o2, r⟩ := h
  refine ⟨o1, o2, ?_⟩
  rcases r with ⟨⟨f1, r1, k1, en1, kp1⟩, ⟨f2, r2, k2, en2, kp2⟩⟩ | ⟨⟨n1, s1⟩, ⟨n2, s2⟩⟩
  · exact Or.inl ⟨⟨hf1.2 f1, he ▸ r1, k1, hr1 ▸ en1, kp1⟩,
      ⟨hf2.2 f2, he ▸ r2, k2, hr2 ▸ en2, kp2⟩⟩
  · exact Or.inr ⟨⟨fun h => n1 (hf1.1 h), s1⟩, ⟨fun h => n2 (hf2.1 h), s2⟩⟩

theorem RegsKeep.zero {d : Nat} {s t : MState} (h : RegsKeep d s t) : RegsKeep 0 s t :=
  h.mono (Nat.zero_le d)

theorem regs_rdi {s t : MState} (h : RegsKeep 0 s t) : R t .rdi = R s .rdi := h _ not_clob_rdi

theorem clob_rsi {d : Nat} (hd : d = 0) : Clob d .rsi := clob_stk stk0 (by omega)

theorem toNat_cap {cap : Nat} (h : cap < 2 ^ 31) : (BitVec.ofNat 64 cap).toNat = cap := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem elem_eq (o : Nat) (w : Word) :
    w.toBitVec * 8 + (F.bb + BitVec.ofNat 64 o) = F.elem o w.toNat := by
  have h : w.toBitVec = BitVec.ofNat 64 w.toNat := by simp
  unfold Frame.elem
  rw [h]
  bv_omega

variable (hF : F.WF)
include hF

omit hF in
theorem simS_skip : Correct F env .skip := by
  intro depth code a rest h hc hd σ1 σ2 s1 s2 _ hp1 hp2 _ _ he1 he2
  rw [compileS_skip h]
  exact Both.refl ⟨Outside.refl F _, Outside.refl F _,
    Or.inl ⟨⟨trivial, by rw [hp1]; simp, RegsKeep.refl 0 _, he1, Keep.refl F _ _⟩,
      ⟨trivial, by rw [hp2]; simp, RegsKeep.refl 0 _, he2, Keep.refl F _ _⟩⟩⟩

/-- `x := e` and `declassify x e` have the same code and the same run. -/
theorem simS_set {st : Stmt} {v : Var} {e : Exp} (hrun : ∀ σ, CT.run st σ = σ.set v (eval σ e))
    (hfits : ∀ σ, Fits F.L st σ)
    (hobs : ∀ σ1 σ2, (exec .std st σ1).2 = (exec .std st σ2).2 →
      (evalE .std σ1 e).2 = (evalE .std σ2 e).2)
    {depth : Nat} {code : Array Instr} {a : W} {rest : List Instr} {ce : Array Instr} {k l : Nat}
    (hce : compileE F.L 0 e = .ok ce) (hk : F.L.slots[v]? = some k)
    (hcode : code.toList = ce.toList ++ [⟨.mov .q (.mem (blockAt (8 * k))) (.reg .rsi), l⟩])
    (hc : CodeAt env a (code.toList ++ rest)) (hd : F.L.hidden + 3 * depth ≤ F.L.nslots) :
    SimOK F env depth st code a := by
  intro σ1 σ2 s1 s2 ho hp1 hp2 hdi1 hdi2 he1 he2
  rw [hcode] at hc ⊢
  rw [List.append_assoc] at hc
  obtain ⟨r, hr, hE⟩ := simE e hce hc hp1 hp2 hdi1 hdi2 he1 he2 (hobs _ _ ho)
  rw [stk0, Option.some.injEq] at hr
  subst hr
  have hc2 := CodeAt.right hc
  have hkn := slot_lt_nslots hF hk
  have one : ∀ (s t : MState) (σ : CT.State), R s .rdi = F.bb → Enc F σ s.mem →
      EOut 0 .rsi (eval σ e).toBitVec (a + BitVec.ofNat 64 (lenL ce.toList)) s t →
      Run1 env t [⟨a + BitVec.ofNat 64 (lenL ce.toList), F.bb + BitVec.ofNat 64 (8 * k), 8, true,
        []⟩] (fun z => Outside F s.mem z.mem ∧ SNorm F depth st σ (a + BitVec.ofNat 64
          (lenL (ce.toList ++ [⟨.mov .q (.mem (blockAt (8 * k))) (.reg .rsi), l⟩]))) s z) :=
    fun s t σ hdi he ⟨p1, m1, v1, k1⟩ => by
      have hdi' : R t .rdi = F.bb := (regs_rdi k1.zero).trans hdi
      refine Run1.cons ((r_store hc2 p1).ev (by rw [hdi'])) fun z ⟨p, g, m⟩ => Run1.nil ?_
      have hm : z.mem = wr s.mem (F.slot k) (eval σ e).toBitVec := by rw [m, hdi', v1, m1]; rfl
      exact ⟨hm ▸ Outside.write_slot hF hkn _, hfits σ, by rw [p]; addr,
        k1.zero.trans (RegsKeep.same g), by rw [hm, hrun]; exact Enc.set hF he hk _,
        hm ▸ Keep.write_slot hF hd hkn (Or.inl (hF.layout.slot_lt v k hk)) _⟩
  exact hE.trans fun t1 t2 ⟨o1, o2⟩ =>
    (Run1.both (one _ _ _ hdi1 he1 o1) (one _ _ _ hdi2 he2 o2)).mono
      fun z1 z2 ⟨⟨x1, n1⟩, ⟨x2, n2⟩⟩ => ⟨x1, x2, Or.inl ⟨n1, n2⟩⟩

theorem simS_assign {v : Var} {e : Exp} : Correct F env (.assign v e) := by
  intro depth code a rest h hc hd
  obtain ⟨ce, k, l, hce, hk, hcode⟩ := compileS_assign h
  exact simS_set hF (st := .assign v e) (fun _ => rfl) (fun _ => trivial)
    (fun _ _ h => exec_obs_assign h) hce hk hcode hc (by simpa [loopDepth] using hd)

theorem simS_declassify {v : Var} {e : Exp} : Correct F env (.declassify v e) := by
  intro depth code a rest h hc hd
  obtain ⟨ce, k, l, hce, hk, hcode⟩ := compileS_declassify h
  exact simS_set hF (st := .declassify v e) (fun _ => rfl) (fun _ => trivial)
    (fun _ _ h => exec_obs_declassify h) hce hk hcode hc (by simpa [loopDepth] using hd)

theorem simS_load {v : Var} {ar : Arr} {i : Exp} : Correct F env (.load v ar i) := by
  intro depth code a rest h hc hd σ1 σ2 s1 s2 hobs hp1 hp2 hdi1 hdi2 he1 he2
  obtain ⟨o, cap, ci, k, l1, l2, l3, l4, l5, l6, hoc, hcap, hci, hk, hcode⟩ := compileS_load h
  have hd' : F.L.hidden + 3 * depth ≤ F.L.nslots := by simpa [loopDepth] using hd
  obtain ⟨hoi, hiv⟩ := exec_obs_load hobs
  rw [hcode] at hc ⊢
  rw [List.append_assoc] at hc
  obtain ⟨r, hr, hE⟩ := simE i hci hc hp1 hp2 hdi1 hdi2 he1 he2 hoi
  rw [stk0, Option.some.injEq] at hr
  subst hr
  have hc2 := CodeAt.right hc
  simp only [List.cons_append, List.nil_append] at hc2
  have hkn := slot_lt_nslots hF hk
  have hcap' := toNat_cap hcap
  have one : ∀ (s t : MState) (σ : CT.State), R s .rdi = F.bb → Enc F σ s.mem →
      eval σ i = eval σ1 i →
      EOut 0 .rsi (eval σ i).toBitVec (a + BitVec.ofNat 64 (lenL ci.toList)) s t →
      Run1 env t [ev0 (a + BitVec.ofNat 64 (lenL ci.toList)),
        ev0 (a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 l1),
        ev0 (a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2),
        ⟨a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 +
          BitVec.ofNat 64 l3, (if cap ≤ (eval σ1 i).toNat then 0 else (eval σ1 i).toBitVec) * 8 +
          (F.bb + BitVec.ofNat 64 o), 8, false, []⟩,
        ev0 (a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 +
          BitVec.ofNat 64 l3 + BitVec.ofNat 64 l4),
        ⟨a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 +
          BitVec.ofNat 64 l3 + BitVec.ofNat 64 l4 + BitVec.ofNat 64 l5,
          F.bb + BitVec.ofNat 64 (8 * k), 8, true, []⟩]
        (fun z => Outside F s.mem z.mem ∧ SNorm F depth (.load v ar i) σ
          (a + BitVec.ofNat 64 (lenL (ci.toList ++ [⟨.bin .xor .q (.reg .rax) (.reg .rax), l1⟩,
            ⟨.bin .cmp .q (.reg .rsi) (.imm (BitVec.ofNat 64 cap)), l2⟩,
            ⟨.cmov .ae .q .rsi (.reg .rax), l3⟩, ⟨.mov .q (.reg .rsi) (.mem (arrayAt o .rsi)), l4⟩,
            ⟨.cmov .ae .q .rsi (.reg .rax), l5⟩,
            ⟨.mov .q (.mem (blockAt (8 * k))) (.reg .rsi), l6⟩]))) s z) := by
    intro s t σ hdi he hiv' ⟨p1, m1, v1, k1⟩
    have hdi1 : R t .rdi = F.bb := (regs_rdi k1.zero).trans hdi
    rw [hiv'] at v1
    refine Run1.cons (r_zero hc2 p1) fun t2 ⟨p2, g2, m2⟩ => ?_
    refine Run1.cons (r_cmpI hc2.tail p2) fun t3 ⟨p3, g3, m3, f3⟩ => ?_
    refine Run1.cons (r_cmovAE hc2.tail.tail p3) fun t4 ⟨p4, g4, m4, f4⟩ => ?_
    have hcf : t3.reg Isa.Core.Loc.cf = 0 ↔ cap ≤ (eval σ1 i).toNat := by
      rw [f3, upd_ne g2 (by decide), v1, hcap', ofBool_eq_zero]
      simp
    have hrax3 : R t3 .rax = 0 := by rw [g3, upd_same g2]
    have hrsi4 : R t4 .rsi = if cap ≤ (eval σ1 i).toNat then 0 else (eval σ1 i).toBitVec := by
      rw [upd_same g4, hrax3, g3, upd_ne g2 (by decide), v1]
      by_cases hl : cap ≤ (eval σ1 i).toNat
      · rw [if_pos (hcf.2 hl), if_pos hl]
      · rw [if_neg (fun h => hl (hcf.1 h)), if_neg hl]
    have hdi4 : R t4 .rdi = F.bb := by
      rw [upd_ne g4 (by decide), g3, upd_ne g2 (by decide), hdi1]
    refine Run1.cons ((r_loadArr hc2.tail.tail.tail p4).ev (by rw [hrsi4, hdi4]))
      fun t5 ⟨p5, g5, m5, f5⟩ => ?_
    refine Run1.cons (r_cmovAE hc2.tail.tail.tail.tail p5) fun t6 ⟨p6, g6, m6, _⟩ => ?_
    have hval : R t6 .rsi = (σ.load ar (eval σ1 i)).toBitVec := by
      rw [← Enc.load he hoc, upd_same g6, f5, f4, upd_same g5, upd_ne g5 (by decide),
        upd_ne g4 (by decide), hrax3, hrsi4, hdi4, m4, m3, m2, m1]
      by_cases hl : cap ≤ (eval σ1 i).toNat
      · rw [if_pos (hcf.2 hl), if_neg (by omega)]
      · rw [if_neg (fun h => hl (hcf.1 h)), if_neg hl, if_pos (by omega), elem_eq]
    have hdi6 : R t6 .rdi = F.bb := by
      rw [upd_ne g6 (by decide), upd_ne g5 (by decide), hdi4]
    refine Run1.cons ((r_store hc2.tail.tail.tail.tail.tail p6).ev (by rw [hdi6]))
      fun z ⟨p, g, m⟩ => Run1.nil ?_
    have hm : z.mem = wr s.mem (F.slot k) (σ.load ar (eval σ1 i)).toBitVec := by
      rw [m, hdi6, hval, m6, m5, m4, m3, m2, m1]; rfl
    have hrun : CT.run (.load v ar i) σ = σ.set v (σ.load ar (eval σ1 i)) := by
      simp [CT.run, hiv']
    exact ⟨hm ▸ Outside.write_slot hF hkn _, trivial, by rw [p]; addr,
      k1.zero.trans ((RegsKeep.upd clob_rax g2).trans ((RegsKeep.same g3).trans
        ((RegsKeep.upd (clob_rsi rfl) g4).trans ((RegsKeep.upd (clob_rsi rfl) g5).trans
        ((RegsKeep.upd (clob_rsi rfl) g6).trans (RegsKeep.same g)))))),
      by rw [hm, hrun]; exact Enc.set hF he hk _,
      hm ▸ Keep.write_slot hF hd' hkn (Or.inl (hF.layout.slot_lt v k hk)) _⟩
  exact hE.trans fun t1 t2 ⟨o1, o2⟩ =>
    (Run1.both (one _ _ _ hdi1 he1 rfl o1) (one _ _ _ hdi2 he2 hiv.symm o2)).mono
      fun z1 z2 ⟨⟨x1, n1⟩, ⟨x2, n2⟩⟩ => ⟨x1, x2, Or.inl ⟨n1, n2⟩⟩

theorem simS_store {ar : Arr} {i e : Exp} : Correct F env (.store ar i e) := by
  intro depth code a rest h hc hd σ1 σ2 s1 s2 hobs hp1 hp2 hdi1 hdi2 he1 he2
  obtain ⟨o, cap, ci, ce, l1, l2, l3, l4, hoc, hcap, hci, hce, hcode⟩ := compileS_store h
  have hd' : F.L.hidden + 3 * depth ≤ F.L.nslots := by simpa [loopDepth] using hd
  obtain ⟨hoi, hoe, hiv⟩ := exec_obs_store hobs
  rw [hcode] at hc ⊢
  simp only [List.append_assoc] at hc
  obtain ⟨r, hr, hE⟩ := simE i hci hc hp1 hp2 hdi1 hdi2 he1 he2 hoi
  rw [stk0, Option.some.injEq] at hr
  subst hr
  refine hE.trans fun t1 t2 ⟨⟨p1, m1, v1, k1⟩, ⟨p2, m2, v2, k2⟩⟩ => ?_
  obtain ⟨r', hr', hE'⟩ := simE e hce (CodeAt.right hc) p1 p2
    (by rw [regs_rdi k1.zero, hdi1]) (by rw [regs_rdi k2.zero, hdi2]) (m1 ▸ he1) (m2 ▸ he2) hoe
  rw [stk1, Option.some.injEq] at hr'
  subst hr'
  have hc3 := CodeAt.right (CodeAt.right hc)
  simp only [List.cons_append, List.nil_append] at hc3
  have hcap' := toNat_cap hcap
  -- what the code of `i` and `e` leave, in one run
  have pre : ∀ (s t u : MState) (σ : CT.State), R s .rdi = F.bb → eval σ i = eval σ1 i →
      EOut 0 .rsi (eval σ i).toBitVec (a + BitVec.ofNat 64 (lenL ci.toList)) s t →
      EOut 1 .r8 (eval σ e).toBitVec (a + BitVec.ofNat 64 (lenL ci.toList) +
        BitVec.ofNat 64 (lenL ce.toList)) t u →
      R u .rsi = (eval σ1 i).toBitVec ∧ R u .rdi = F.bb ∧ R u .r8 = (eval σ e).toBitVec ∧
        u.mem = s.mem ∧ RegsKeep 0 s u :=
    fun s t u σ hdi hiv' ⟨_, m1, v1, k1⟩ ⟨_, m2, v2, k2⟩ =>
      ⟨by rw [k2 _ (not_clob_stk stk0 Nat.zero_lt_one), v1, hiv'],
        by rw [regs_rdi k2.zero, regs_rdi k1.zero, hdi], v2, by rw [m2, m1], k1.zero.trans k2.zero⟩
  by_cases hlt : (eval σ1 i).toNat < cap
  · have one : ∀ (s t u : MState) (σ : CT.State), R s .rdi = F.bb → Enc F σ s.mem →
        eval σ i = eval σ1 i →
        EOut 0 .rsi (eval σ i).toBitVec (a + BitVec.ofNat 64 (lenL ci.toList)) s t →
        EOut 1 .r8 (eval σ e).toBitVec (a + BitVec.ofNat 64 (lenL ci.toList) +
          BitVec.ofNat 64 (lenL ce.toList)) t u →
        Run1 env u [ev0 (a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 (lenL ce.toList)),
          ev0 (a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 (lenL ce.toList) +
            BitVec.ofNat 64 l1),
          ⟨a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 (lenL ce.toList) +
            BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3,
            (eval σ1 i).toBitVec * 8 + (F.bb + BitVec.ofNat 64 o), 8, true, []⟩]
          (fun z => Outside F s.mem z.mem ∧ SNorm F depth (.store ar i e) σ
            (a + BitVec.ofNat 64 (lenL (ci.toList ++ ce.toList ++
              [⟨.bin .cmp .q (.reg .rsi) (.imm (BitVec.ofNat 64 cap)), l1⟩,
                ⟨.jcc .b (BitVec.ofNat 64 l3), l2⟩, ⟨.ud2, l3⟩,
                ⟨.mov .q (.mem (arrayAt o .rsi)) (.reg .r8), l4⟩]))) s z) := by
      intro s t u σ hdi he hiv' ot ou
      obtain ⟨hrsi, hrdi, hr8, hmu, hku⟩ := pre s t u σ hdi hiv' ot ou
      refine Run1.cons (r_cmpI hc3 ou.1) fun t3 ⟨p3, g3, m3, f3⟩ => ?_
      refine Run1.cons (r_jb hc3.tail p3) fun t4 ⟨p4, g4, m4⟩ => ?_
      have hcf : t3.reg Isa.Core.Loc.cf ≠ 0 := by
        rw [f3, hrsi, hcap', Ne, ofBool_eq_zero]
        simpa using hlt
      rw [if_neg hcf] at p4
      have h4 : ∀ x, R t4 x = R u x := fun x => by rw [R_of_reg g4, g3]
      refine Run1.cons ((r_storeArr hc3.tail.tail.tail p4).ev (by rw [h4, h4, hrsi, hrdi]))
        fun z ⟨p, g, m⟩ => Run1.nil ?_
      have hm : z.mem = wr s.mem (F.elem o (eval σ1 i).toNat) (eval σ e).toBitVec := by
        rw [m, h4, h4, h4, hrsi, hrdi, hr8, m4, m3, hmu, elem_eq]
      have hrun : CT.run (.store ar i e) σ = σ.store ar (eval σ1 i) (eval σ e) := by
        simp [CT.run, hiv']
      refine ⟨hm ▸ Outside.write_elem hF hoc hlt _, fun o' c' h' => ?_, by rw [p]; addr,
        hku.trans ((RegsKeep.same g3).trans ((RegsKeep.reg g4).trans (RegsKeep.same g))),
        by rw [hm, hrun]; exact Enc.store hF he hoc hlt _,
        hm ▸ Keep.write_elem hF hd' hoc hlt _⟩
      rw [hoc, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨-, rfl⟩ := h'
      rw [hiv']
      exact hlt
    exact hE'.trans fun u1 u2 ⟨q1, q2⟩ =>
      (Run1.both (one _ _ _ _ hdi1 he1 rfl ⟨p1, m1, v1, k1⟩ q1)
        (one _ _ _ _ hdi2 he2 hiv.symm ⟨p2, m2, v2, k2⟩ q2)).mono
        fun z1 z2 ⟨⟨x1, n1⟩, ⟨x2, n2⟩⟩ => ⟨x1, x2, Or.inl ⟨n1, n2⟩⟩
  · have one : ∀ (s t u : MState) (σ : CT.State), R s .rdi = F.bb → eval σ i = eval σ1 i →
        EOut 0 .rsi (eval σ i).toBitVec (a + BitVec.ofNat 64 (lenL ci.toList)) s t →
        EOut 1 .r8 (eval σ e).toBitVec (a + BitVec.ofNat 64 (lenL ci.toList) +
          BitVec.ofNat 64 (lenL ce.toList)) t u →
        Run1 env u [ev0 (a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 (lenL ce.toList)),
          ev0 (a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 (lenL ce.toList) +
            BitVec.ofNat 64 l1)]
          (fun z => Outside F s.mem z.mem ∧ SStop F env (.store ar i e) σ z) := by
      intro s t u σ hdi hiv' ot ou
      obtain ⟨hrsi, -, -, hmu, -⟩ := pre s t u σ hdi hiv' ot ou
      refine Run1.cons (r_cmpI hc3 ou.1) fun t3 ⟨p3, g3, m3, f3⟩ => ?_
      refine Run1.cons (r_jb hc3.tail p3) fun t4 ⟨p4, g4, m4⟩ => Run1.nil ?_
      have hcf : t3.reg Isa.Core.Loc.cf = 0 := by
        rw [f3, hrsi, hcap', ofBool_eq_zero]
        exact hlt
      rw [if_pos hcf] at p4
      exact ⟨by rw [m4, m3, hmu]; exact Outside.refl F _,
        fun hf => hlt (hiv' ▸ hf o cap hoc), stopped_ud2 hc3.tail.tail p4⟩
    exact hE'.trans fun u1 u2 ⟨q1, q2⟩ =>
      (Run1.both (one _ _ _ _ hdi1 rfl ⟨p1, m1, v1, k1⟩ q1)
        (one _ _ _ _ hdi2 hiv.symm ⟨p2, m2, v2, k2⟩ q2)).mono
        fun z1 z2 ⟨⟨x1, n1⟩, ⟨x2, n2⟩⟩ => ⟨x1, x2, Or.inr ⟨n1, n2⟩⟩

omit hF in
theorem simS_seq {p q : Stmt} (h1 : Correct F env p) (h2 : Correct F env q) :
    Correct F env (.seq p q) := by
  intro depth code a rest h hc hd σ1 σ2 s1 s2 hobs hp1 hp2 hdi1 hdi2 he1 he2
  obtain ⟨cs, ct, hcs, hct, hcode⟩ := compileS_seq h
  obtain ⟨ho1, ho2⟩ := exec_obs_seq hobs
  rw [hcode] at hc ⊢
  rw [List.append_assoc] at hc
  have hd1 : F.L.hidden + 3 * (depth + loopDepth p) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hd2 : F.L.hidden + 3 * (depth + loopDepth q) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  refine (h1 hcs hc hd1 σ1 σ2 s1 s2 ho1 hp1 hp2 hdi1 hdi2 he1 he2).trans
    fun t1 t2 ⟨o1, o2, r⟩ => ?_
  rcases r with ⟨⟨f1, r1, k1, en1, kp1⟩, ⟨f2, r2, k2, en2, kp2⟩⟩ | ⟨⟨nf1, st1⟩, ⟨nf2, st2⟩⟩
  · refine (h2 hct (CodeAt.right hc) hd2 _ _ t1 t2 ho2 r1 r2 (by rw [regs_rdi k1, hdi1])
      (by rw [regs_rdi k2, hdi2]) en1 en2).mono fun u1 u2 ⟨o1', o2', r'⟩ =>
        ⟨o1.trans o1', o2.trans o2', ?_⟩
    rcases r' with ⟨⟨f1', r1', k1', en1', kp1'⟩, ⟨f2', r2', k2', en2', kp2'⟩⟩ |
      ⟨⟨nf1', st1'⟩, ⟨nf2', st2'⟩⟩
    · exact Or.inl ⟨⟨⟨f1, f1'⟩, by rw [r1']; addr, k1.trans k1', en1', kp1.trans kp1'⟩,
        ⟨⟨f2, f2'⟩, by rw [r2']; addr, k2.trans k2', en2', kp2.trans kp2'⟩⟩
    · exact Or.inr ⟨⟨fun hf => nf1' hf.2, st1'⟩, ⟨fun hf => nf2' hf.2, st2'⟩⟩
  · exact Both.refl ⟨o1, o2, Or.inr ⟨⟨fun hf => nf1 hf.1, st1⟩, ⟨fun hf => nf2 hf.1, st2⟩⟩⟩

omit hF in
theorem simS_ite {c : Exp} {p q : Stmt} (h1 : Correct F env p) (h2 : Correct F env q) :
    Correct F env (.ite c p q) := by
  intro depth code a rest h hc hd σ1 σ2 s1 s2 hobs hp1 hp2 hdi1 hdi2 he1 he2
  obtain ⟨cc, cs, ct, l1, l2, l3, hcc, hcs, hct, hcode⟩ := compileS_ite h
  obtain ⟨hoc, hiff, hos, hot⟩ := exec_obs_ite hobs
  have hd1 : F.L.hidden + 3 * (depth + loopDepth p) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hd2 : F.L.hidden + 3 * (depth + loopDepth q) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  rw [hcode] at hc ⊢
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hc
  obtain ⟨r, hr, hE⟩ := simE c hcc hc hp1 hp2 hdi1 hdi2 he1 he2 hoc
  rw [stk0, Option.some.injEq] at hr
  subst hr
  have hc2 := CodeAt.right hc
  -- the test and the branch, in one run
  have tj : ∀ (s t : MState) (σ : CT.State),
      EOut 0 .rsi (eval σ c).toBitVec (a + BitVec.ofNat 64 (lenL cc.toList)) s t →
      Run1 env t [ev0 (a + BitVec.ofNat 64 (lenL cc.toList)),
        ev0 (a + BitVec.ofNat 64 (lenL cc.toList) + BitVec.ofNat 64 l1)]
        (fun z => z.rip = (if eval σ c = 0 then a + BitVec.ofNat 64 (lenL cc.toList) +
          BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 (lenL cs.toList + l3)
          else a + BitVec.ofNat 64 (lenL cc.toList) + BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2) ∧
          z.mem = s.mem ∧ RegsKeep 0 s z) := by
    intro s t σ ⟨p1, m1, v1, k1⟩
    refine Run1.cons (r_test hc2 p1) fun t2 ⟨p2, g2, m2, f2⟩ => ?_
    refine Run1.cons (r_je hc2.tail p2) fun t3 ⟨p3, g3, m3⟩ => Run1.nil ⟨?_, by rw [m3, m2, m1],
      k1.zero.trans ((RegsKeep.same g2).trans (RegsKeep.reg g3))⟩
    · rw [p3, f2, v1]
      by_cases hz : eval σ c = 0
      · rw [if_neg (by rw [ofBool_eq_zero]; simp [hz]), if_pos hz]
      · rw [if_pos (by rw [ofBool_eq_zero]; exact fun e => hz ((word_zero _).1 e)), if_neg hz]
  refine hE.trans fun t1 t2 ⟨o1, o2⟩ =>
    (Run1.both (tj _ _ _ o1) (tj _ _ _ o2)).trans fun z1 z2 ⟨⟨r1, mz1, kz1⟩, ⟨r2, mz2, kz2⟩⟩ => ?_
  have q1 : Pre F depth s1 z1 := Pre.of_mem mz1 kz1
  have q2 : Pre F depth s2 z2 := Pre.of_mem mz2 kz2
  have d1 : R z1 .rdi = F.bb := (regs_rdi kz1).trans hdi1
  have d2 : R z2 .rdi = F.bb := (regs_rdi kz2).trans hdi2
  by_cases hz : eval σ1 c = 0
  · have hz2 : eval σ2 c = 0 := Decidable.byContradiction fun h' => hiff.2 h' hz
    rw [if_pos hz] at r1
    rw [if_pos hz2] at r2
    have hc4 : CodeAt env (a + BitVec.ofNat 64 (lenL cc.toList) + BitVec.ofNat 64 l1 +
        BitVec.ofNat 64 l2 + BitVec.ofNat 64 (lenL cs.toList + l3)) (ct.toList ++ rest) := by
      have := CodeAt.right (l1 := cs.toList ++ [⟨.jmp (.rel (BitVec.ofNat 64 (lenL ct.toList))), l3⟩])
        (by simpa using hc2.tail.tail)
      simpa [lenL_append, lenL_cons, lenL_nil] using this
    exact ((h2 hct hc4 hd2 σ1 σ2 z1 z2 (hot hz) r1 r2 d1 d2
      (mz1 ▸ he1) (mz2 ▸ he2)).pre q1 q2).mono fun _ _ hp =>
        hp.congr (by simp [Fits, hz]) (by simp [Fits, hz2]) (by simp [CT.run, hz])
          (by simp [CT.run, hz2]) (by addr)
  · have hz2 : eval σ2 c ≠ 0 := hiff.1 hz
    rw [if_neg hz] at r1
    rw [if_neg hz2] at r2
    have hc4 := hc2.tail.tail
    have hj : ∀ t : MState, t.rip = a + BitVec.ofNat 64 (lenL cc.toList) + BitVec.ofNat 64 l1 +
        BitVec.ofNat 64 l2 + BitVec.ofNat 64 (lenL cs.toList) →
        Run1 env t [ev0 (a + BitVec.ofNat 64 (lenL cc.toList) + BitVec.ofNat 64 l1 +
          BitVec.ofNat 64 l2 + BitVec.ofNat 64 (lenL cs.toList))] fun v =>
          v.rip = a + BitVec.ofNat 64 (lenL (cc.toList ++
            [⟨.bin .test .q (.reg .rsi) (.reg .rsi), l1⟩,
              ⟨.jcc .e (BitVec.ofNat 64 (lenL cs.toList + l3)), l2⟩] ++ cs.toList ++
            [⟨.jmp (.rel (BitVec.ofNat 64 (lenL ct.toList))), l3⟩] ++ ct.toList)) ∧
          v.mem = t.mem ∧ RegsKeep 0 t v := fun t hpt =>
      Run1.cons (r_jmp (CodeAt.right hc4) hpt) fun v ⟨pv, gv, mv⟩ =>
        Run1.nil ⟨by rw [pv]; addr, mv, RegsKeep.reg gv⟩
    exact (((h1 hcs hc4 hd1 σ1 σ2 z1 z2 (hos hz) r1 r2 d1 d2
      (mz1 ▸ he1) (mz2 ▸ he2)).post fun t1 t2 h1 h2 =>
        Run1.both (hj t1 h1) (hj t2 h2)).pre q1 q2).mono fun _ _ hp =>
        hp.congr (by simp [Fits, hz]) (by simp [Fits, hz2]) (by simp [CT.run, hz])
          (by simp [CT.run, hz2]) rfl

end X64.Leak
