import X64.Proof.StmtCode

/-!
# Statements without loops

`SimS F p depth st σ s e` says what the code of `st` does from `s`, a state that holds `σ`:
either every store of `st`'s run from `σ` lands below its array's capacity, and the code reaches
`e` with the block holding `run st σ`, `rdi` and `rsp` as they were and the hidden slots of the
loops around depth `depth` kept; or a store does not, and the code stops at `ud2`. Memory outside
the block is the same in both cases. `SimOK` says this for every IR state and every state at the
start of the code, with `e` the end of the code, and `Correct` says it for the code `compileS`
gives a statement at any depth and address.

Then one lemma per statement form without a loop; `Loop.lean` has the two loops.
-/

namespace X64.Proof

open X86 CT

/-- How the model stops at `ud2`. -/
abbrev ud2Stop : Option MsErr := some (.byDesign "ud2: #UD is the instruction's meaning")

def SimS (F : Frame) (p : Program) (depth : Nat) (st : Stmt) (σ : CT.State) (s : Cpu)
    (e : BitVec 64) : Prop :=
  ∃ t, Steps p s t ∧ Outside F s.mem t.mem ∧
    ((Fits F.L st σ ∧ t.ms = none ∧ t.rip = e ∧ RegsKeep 0 s t ∧ Enc F (run st σ) t.mem ∧
        Keep F depth s.mem t.mem) ∨
      (¬ Fits F.L st σ ∧ t.ms = ud2Stop))

def SimOK (F : Frame) (p : Program) (depth : Nat) (st : Stmt) (code : Array Instr)
    (a : BitVec 64) : Prop :=
  ∀ (σ : CT.State) (s : Cpu), s.rip = a → s.ms = none → s.regs.get .rdi = F.bb →
    Enc F σ s.mem → SimS F p depth st σ s (a + BitVec.ofNat 64 (lenL code.toList))

def Correct (F : Frame) (p : Program) (st : Stmt) : Prop :=
  ∀ {depth : Nat} {code : Array Instr} {a : BitVec 64} {rest : List Instr},
    compileS F.L depth st = .ok code → CodeAt p a (code.toList ++ rest) →
    F.L.hidden + 3 * (depth + loopDepth st) ≤ F.L.nslots → SimOK F p depth st code a

variable {F : Frame} {p : Program}

/-- Code that ends normally after doing what `st` does. -/
theorem SimS.done {depth : Nat} {st : Stmt} {σ : CT.State} {s t : Cpu} {e : BitVec 64}
    (h1 : Steps p s t) (h2 : Outside F s.mem t.mem) (h3 : Fits F.L st σ) (h4 : t.ms = none)
    (h5 : t.rip = e) (h6 : RegsKeep 0 s t) (h7 : Enc F (run st σ) t.mem)
    (h8 : Keep F depth s.mem t.mem) : SimS F p depth st σ s e :=
  ⟨t, h1, h2, Or.inl ⟨h3, h4, h5, h6, h7, h8⟩⟩

/-- Steps before the code of `st` that change nothing it reads. -/
theorem SimS.pre {depth : Nat} {st : Stmt} {σ : CT.State} {s s' : Cpu} {e : BitVec 64}
    (h1 : Steps p s s') (h2 : Outside F s.mem s'.mem) (h3 : Keep F depth s.mem s'.mem)
    (h4 : RegsKeep 0 s s') (h : SimS F p depth st σ s' e) : SimS F p depth st σ s e := by
  obtain ⟨t, ht, ho, hr⟩ := h
  refine ⟨t, h1.trans ht, h2.trans ho, ?_⟩
  rcases hr with ⟨f, m, r, k, en, kp⟩ | hr
  · exact Or.inl ⟨f, m, r, h4.trans k, en, h3.trans kp⟩
  · exact Or.inr hr

/-- Steps after the code of `st` that change no memory. -/
theorem SimS.post {depth : Nat} {st : Stmt} {σ : CT.State} {s : Cpu} {e e' : BitVec 64}
    (h : SimS F p depth st σ s e)
    (hn : ∀ t : Cpu, t.ms = none → t.rip = e →
      ∃ t', Steps p t t' ∧ t'.ms = none ∧ t'.rip = e' ∧ t'.mem = t.mem ∧ RegsKeep 0 t t') :
    SimS F p depth st σ s e' := by
  obtain ⟨t, ht, ho, hr⟩ := h
  rcases hr with ⟨f, m, r, k, en, kp⟩ | hr
  · obtain ⟨t', h1, h2, h3, h4, h5⟩ := hn t m r
    exact ⟨t', ht.trans h1, h4 ▸ ho, Or.inl ⟨f, h2, h3, k.trans h5, h4 ▸ en, h4 ▸ kp⟩⟩
  · exact ⟨t, ht, ho, Or.inr hr⟩

/-- A statement that runs as `st'` from `σ`. -/
theorem SimS.congr {depth : Nat} {st st' : Stmt} {σ : CT.State} {s : Cpu} {e : BitVec 64}
    (h : SimS F p depth st' σ s e) (hf : Fits F.L st σ ↔ Fits F.L st' σ)
    (hr : run st σ = run st' σ) : SimS F p depth st σ s e := by
  obtain ⟨t, ht, ho, hr'⟩ := h
  refine ⟨t, ht, ho, ?_⟩
  rcases hr' with ⟨f, m, r, k, en, kp⟩ | ⟨nf, m⟩
  · exact Or.inl ⟨hf.2 f, m, r, k, hr ▸ en, kp⟩
  · exact Or.inr ⟨fun h => nf (hf.1 h), m⟩

/-- The registers a run of an expression's code keeps at depth 1 it also keeps at depth 0. -/
theorem RegsKeep.zero {d : Nat} {s t : Cpu} (h : RegsKeep d s t) : RegsKeep 0 s t :=
  h.mono (Nat.zero_le d)

theorem regs_rdi {s t : Cpu} (h : RegsKeep 0 s t) : t.regs.get .rdi = s.regs.get .rdi :=
  h _ not_clob_rdi

theorem keep_set0 {d : Nat} {r : GPR} {v : BitVec 64} (hr : Clob d r) (s t : Cpu)
    (h : t.regs = s.regs.set r v) : RegsKeep d s t := by
  intro r' hr'
  rw [h, Regs.get_set_ne _ _ _ _ (fun e => hr' (by rw [← e]; exact hr))]

theorem clob_rsi {d : Nat} (hd : d = 0) : Clob d .rsi := clob_stk stk0 (by omega)
theorem clob_r8 {d : Nat} (hd : d ≤ 1) : Clob d .r8 := clob_stk stk1 hd

theorem slot_addr {s : Cpu} (hdi : s.regs.get .rdi = F.bb) (k : Nat) (nr : BitVec 64) :
    (blockAt (8 * k)).addr s nr = F.slot k := by
  rw [addr_blockAt, hdi]; rfl

theorem word_ofNat (w : Word) : BitVec.ofNat 64 w.toNat = w.toBitVec := by simp

variable (hF : F.WF)
include hF

omit hF in
theorem simS_skip : Correct F p .skip := by
  intro depth code a rest h hc hd σ s hpc hl hdi henc
  rw [compileS_skip h]
  exact SimS.done (Steps.refl p s) (Outside.refl F _) trivial hl (by rw [hpc]; simp)
    (RegsKeep.refl 0 s) henc (Keep.refl F depth _)

/-- `x := e` and `declassify x e` have the same code and the same run. -/
theorem simS_set {st : Stmt} {v : Var} {e : Exp} (hrun : ∀ σ, run st σ = σ.set v (eval σ e))
    (hfits : ∀ σ, Fits F.L st σ) {depth : Nat} {code : Array Instr} {a : BitVec 64}
    {rest : List Instr} {ce : Array Instr} {k l : Nat} (hce : compileE F.L 0 e = .ok ce)
    (hk : F.L.slots[v]? = some k)
    (hcode : code.toList = ce.toList ++ [⟨.mov .q (.mem (blockAt (8 * k))) (.reg .rsi), l⟩])
    (hc : CodeAt p a (code.toList ++ rest)) (hd : F.L.hidden + 3 * depth ≤ F.L.nslots) :
    SimOK F p depth st code a := by
  intro σ s hpc hl hdi henc
  rw [hcode] at hc ⊢
  rw [List.append_assoc] at hc
  obtain ⟨r, t1, hr, s1, m1, p1, e1, v1, k1⟩ := simE e hce hc hpc hl hdi henc
  rw [stk0, Option.some.injEq] at hr
  subst hr
  have hc2 := CodeAt.right hc
  obtain ⟨t2, s2, m2, p2, g2, e2⟩ := r_movMR hc2 p1 m1 rfl
  have hkn := slot_lt_nslots hF hk
  rw [slot_addr ((regs_rdi k1.zero).trans hdi), v1, e1] at e2
  have hen : Enc F (run st σ) t2.mem := by rw [e2, hrun]; exact Enc.set hF henc hk _
  refine SimS.done (s1.trans s2) (e2 ▸ Outside.write_slot hF hkn _) (hfits σ) m2
    (by rw [p2]; addr) (k1.zero.trans fun r _ => by rw [g2]) hen
    (e2 ▸ Keep.write_slot hF hd hkn (Or.inl (hF.layout.slot_lt v k hk)) _)

theorem simS_assign {v : Var} {e : Exp} : Correct F p (.assign v e) := by
  intro depth code a rest h hc hd
  obtain ⟨ce, k, l, hce, hk, hcode⟩ := compileS_assign h
  exact simS_set hF (st := .assign v e) (fun _ => rfl) (fun _ => trivial) hce hk hcode hc
    (by simpa [loopDepth] using hd)

theorem simS_declassify {v : Var} {e : Exp} : Correct F p (.declassify v e) := by
  intro depth code a rest h hc hd
  obtain ⟨ce, k, l, hce, hk, hcode⟩ := compileS_declassify h
  exact simS_set hF (st := .declassify v e) (fun _ => rfl) (fun _ => trivial) hce hk hcode hc
    (by simpa [loopDepth] using hd)

theorem simS_load {v : Var} {ar : Arr} {i : Exp} : Correct F p (.load v ar i) := by
  intro depth code a rest h hc hd σ s hpc hl hdi henc
  obtain ⟨o, cap, ci, k, l1, l2, l3, l4, l5, l6, hoc, hcap, hci, hk, hcode⟩ := compileS_load h
  have hd' : F.L.hidden + 3 * depth ≤ F.L.nslots := by simpa [loopDepth] using hd
  rw [hcode] at hc ⊢
  rw [List.append_assoc] at hc
  obtain ⟨r, t1, hr, s1, m1, p1, e1, v1, k1⟩ := simE i hci hc hpc hl hdi henc
  rw [stk0, Option.some.injEq] at hr
  subst hr
  have hc2 := CodeAt.right hc
  simp only [List.cons_append, List.nil_append] at hc2
  obtain ⟨t2, s2, m2, p2, g2, e2⟩ := r_zero hc2 p1 m1
  obtain ⟨t3, s3, m3, p3, g3, e3, f3⟩ := r_cmpI hc2.tail p2 m2
  obtain ⟨t4, s4, m4, p4, g4, e4, f4⟩ := r_cmov hc2.tail.tail p3 m3
  obtain ⟨t5, s5, m5, p5, g5, e5, f5⟩ := r_movRM hc2.tail.tail.tail p4 m4 rfl
  obtain ⟨t6, s6, m6, p6, g6, e6, f6⟩ := r_cmov hc2.tail.tail.tail.tail p5 m5
  obtain ⟨t7, s7, m7, p7, g7, e7⟩ := r_movMR hc2.tail.tail.tail.tail.tail p6 m6 rfl
  have hdi1 : t1.regs.get .rdi = F.bb := (regs_rdi k1.zero).trans hdi
  have hcap' : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcond : Cc.eval .ae t3.flags = decide (cap ≤ (eval σ i).toNat) := by
    rw [f3, cc_ae_q, hcap', g2, Regs.get_set_ne _ _ _ _ (by decide), v1]; rfl
  have hrsi4 : t4.regs.get .rsi = if cap ≤ (eval σ i).toNat then 0 else (eval σ i).toBitVec := by
    rw [g4, Regs.get_set_same, hcond, g3, g2]
    simp [v1]
  have hval : t6.regs.get .rsi = (σ.load ar (eval σ i)).toBitVec := by
    rw [← Enc.load henc hoc, g6, Regs.get_set_same, f5, f4, hcond]
    by_cases hlt : (eval σ i).toNat < cap
    · have hn : ¬ cap ≤ (eval σ i).toNat := by omega
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, hlt]
      have hdi4 : t4.regs.get .rdi = F.bb := by
        rw [g4, Regs.get_set_ne _ _ _ _ (by decide), g3, g2, Regs.get_set_ne _ _ _ _ (by decide),
          hdi1]
      rw [g5, Regs.get_set_same, addr_arrayAt, hrsi4, hdi4, e4, e3, e2, e1]
      simp only [hn, ↓reduceIte]
      rw [← word_ofNat, elem_addr]
      rfl
    · have hn : cap ≤ (eval σ i).toNat := by omega
      simp only [hn, decide_true, ↓reduceIte, hlt]
      rw [g5, Regs.get_set_ne _ _ _ _ (by decide), g4, Regs.get_set_ne _ _ _ _ (by decide), g3, g2]
      simp
  have hkn := slot_lt_nslots hF hk
  have hdi6 : t6.regs.get .rdi = F.bb := by
    rw [g6, Regs.get_set_ne _ _ _ _ (by decide), g5, Regs.get_set_ne _ _ _ _ (by decide),
      g4, Regs.get_set_ne _ _ _ _ (by decide), g3, g2, Regs.get_set_ne _ _ _ _ (by decide), hdi1]
  have hm7 : t7.mem = s.mem.writeSize .q (F.slot k) (σ.load ar (eval σ i)).toBitVec := by
    rw [e7, slot_addr hdi6, hval, e6, e5, e4, e3, e2, e1]
  have hk7 : RegsKeep 0 s t7 := by
    refine k1.zero.trans (fun r hr => ?_)
    obtain ⟨n1, -, -⟩ := nclob hr
    have n2 : GPR.rsi ≠ r := nclob_stk hr stk0 (Nat.le_refl 0)
    rw [g7, g6, Regs.get_set_ne _ _ _ _ n2, g5, Regs.get_set_ne _ _ _ _ n2, g4,
      Regs.get_set_ne _ _ _ _ n2, g3, g2, Regs.get_set_ne _ _ _ _ n1]
  refine SimS.done (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7))))))
    (hm7 ▸ Outside.write_slot hF hkn _) trivial m7 (by rw [p7]; addr) hk7
    (hm7 ▸ Enc.set hF henc hk _)
    (hm7 ▸ Keep.write_slot hF hd' hkn (Or.inl (hF.layout.slot_lt v k hk)) _)

theorem simS_store {ar : Arr} {i e : Exp} : Correct F p (.store ar i e) := by
  intro depth code a rest h hc hd σ s hpc hl hdi henc
  obtain ⟨o, cap, ci, ce, l1, l2, l3, l4, hoc, hcap, hci, hce, hcode⟩ := compileS_store h
  have hd' : F.L.hidden + 3 * depth ≤ F.L.nslots := by simpa [loopDepth] using hd
  rw [hcode] at hc ⊢
  simp only [List.append_assoc] at hc
  obtain ⟨r, t1, hr, s1, m1, p1, e1, v1, k1⟩ := simE i hci hc hpc hl hdi henc
  rw [stk0, Option.some.injEq] at hr
  subst hr
  have hdi1 : t1.regs.get .rdi = F.bb := (regs_rdi k1.zero).trans hdi
  obtain ⟨r', t2, hr', s2, m2, p2, e2, v2, k2⟩ :=
    simE e hce (CodeAt.right hc) p1 m1 hdi1 (e1 ▸ henc)
  rw [stk1, Option.some.injEq] at hr'
  subst hr'
  have hdi2 : t2.regs.get .rdi = F.bb := (regs_rdi k2.zero).trans hdi1
  have hrsi2 : t2.regs.get .rsi = (eval σ i).toBitVec :=
    (k2 _ (not_clob_stk stk0 (Nat.zero_lt_one))).trans v1
  have hc3 := CodeAt.right (CodeAt.right hc)
  simp only [List.cons_append, List.nil_append] at hc3
  obtain ⟨t3, s3, m3, p3, g3, e3, f3⟩ := r_cmpI hc3 p2 m2
  obtain ⟨t4, s4, m4, p4, g4, e4, -⟩ := r_jcc (skip := [⟨.ud2, l3⟩]) (rest := _ :: rest)
    (by simp) hc3.tail p3 m3
  have hcap' : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hcond : Cc.eval .b t3.flags = decide ((eval σ i).toNat < cap) := by
    rw [f3, cc_b_q, hcap', hrsi2]; rfl
  have hm4 : t4.mem = s.mem := by rw [e4, e3, e2, e1]
  have hk4 : RegsKeep 0 s t4 := k1.zero.trans (k2.zero.trans fun r _ => by rw [g4, g3])
  by_cases hlt : (eval σ i).toNat < cap
  · simp only [hcond, decide_eq_true hlt, ↓reduceIte] at p4
    have hp4 : t4.rip = a + BitVec.ofNat 64 (lenL ci.toList) + BitVec.ofNat 64 (lenL ce.toList) +
        BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 + BitVec.ofNat 64 l3 := by rw [p4]; simp
    obtain ⟨t5, s5, m5, p5, g5, e5⟩ := r_movMR hc3.tail.tail.tail hp4 m4 rfl
    have hm5 : t5.mem = s.mem.writeSize .q (F.elem o (eval σ i).toNat) (eval σ e).toBitVec := by
      rw [e5, addr_arrayAt, g4, g3, hdi2, hrsi2, v2, hm4, ← word_ofNat, elem_addr]
      rfl
    refine SimS.done (s1.trans (s2.trans (s3.trans (s4.trans s5))))
      (hm5 ▸ Outside.write_elem hF hoc hlt _) (fun o' c' h' => ?_) m5 (by rw [p5]; addr)
      (hk4.trans fun r _ => by rw [g5]) (hm5 ▸ Enc.store hF henc hoc hlt _)
      (hm5 ▸ Keep.write_elem hF hd' hoc hlt _)
    rw [hoc, Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    exact hlt
  · rw [hcond, decide_eq_false hlt] at p4
    simp only [Bool.false_eq_true, ↓reduceIte] at p4
    obtain ⟨t5, s5, m5, e5⟩ := r_ud2 hc3.tail.tail p4 m4
    exact ⟨t5, s1.trans (s2.trans (s3.trans (s4.trans s5))),
      (by rw [e5, hm4]; exact Outside.refl F _), Or.inr ⟨fun hf => hlt (hf o cap hoc), m5⟩⟩

omit hF in
theorem simS_seq {s1 s2 : Stmt} (h1 : Correct F p s1) (h2 : Correct F p s2) :
    Correct F p (.seq s1 s2) := by
  intro depth code a rest h hc hd σ s hpc hl hdi henc
  obtain ⟨cs, ct, hcs, hct, hcode⟩ := compileS_seq h
  rw [hcode] at hc ⊢
  rw [List.append_assoc] at hc
  have hd1 : F.L.hidden + 3 * (depth + loopDepth s1) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hd2 : F.L.hidden + 3 * (depth + loopDepth s2) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  obtain ⟨t, st, ot, hr⟩ := h1 hcs hc hd1 σ s hpc hl hdi henc
  rcases hr with ⟨f, m, r, k, en, kp⟩ | ⟨nf, m⟩
  · obtain ⟨u, su, ou, hr'⟩ :=
      h2 hct (CodeAt.right hc) hd2 (run s1 σ) t r m (by rw [regs_rdi k, hdi]) en
    rcases hr' with ⟨f', m', r', k', en', kp'⟩ | ⟨nf', m'⟩
    · exact SimS.done (st.trans su) (ot.trans ou) ⟨f, f'⟩ m' (by rw [r']; addr) (k.trans k')
        en' (kp.trans kp')
    · exact ⟨u, st.trans su, ot.trans ou, Or.inr ⟨fun hf => nf' hf.2, m'⟩⟩
  · exact ⟨t, st, ot, Or.inr ⟨fun hf => nf hf.1, m⟩⟩

omit hF in
theorem simS_ite {c : Exp} {s1 s2 : Stmt} (h1 : Correct F p s1) (h2 : Correct F p s2) :
    Correct F p (.ite c s1 s2) := by
  intro depth code a rest h hc hd σ s hpc hl hdi henc
  obtain ⟨cc, cs, ct, l1, l2, l3, hcc, hcs, hct, hcode⟩ := compileS_ite h
  have hd1 : F.L.hidden + 3 * (depth + loopDepth s1) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  have hd2 : F.L.hidden + 3 * (depth + loopDepth s2) ≤ F.L.nslots := by
    simp only [loopDepth] at hd; omega
  rw [hcode] at hc ⊢
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hc
  obtain ⟨r, t1, hr, s1', m1, p1, e1, v1, k1⟩ := simE c hcc hc hpc hl hdi henc
  rw [stk0, Option.some.injEq] at hr
  subst hr
  have hc2 := CodeAt.right hc
  obtain ⟨t2, s2', m2, p2, g2, e2, f2⟩ := r_test hc2 p1 m1
  have hc3 : CodeAt p (a + BitVec.ofNat 64 (lenL cc.toList) + BitVec.ofNat 64 l1)
      (⟨.jcc .e (BitVec.ofNat 64 (lenL cs.toList + l3)), l2⟩ ::
        (cs.toList ++ [⟨.jmp (.rel (BitVec.ofNat 64 (lenL ct.toList))), l3⟩]) ++
        (ct.toList ++ rest)) := by
    simpa using hc2.tail
  obtain ⟨t3, s3, m3, p3, g3, e3, -⟩ := r_jcc (by simp) hc3 p2 m2
  have hm3 : t3.mem = s.mem := by rw [e3, e2, e1]
  have hk3 : RegsKeep 0 s t3 := k1.zero.trans fun r _ => by rw [g3, g2]
  have hdi3 : t3.regs.get .rdi = F.bb := (regs_rdi hk3).trans hdi
  have hpre := SimS.pre (st := .ite c s1 s2) (σ := σ) (depth := depth)
    (e := a + BitVec.ofNat 64 (lenL (cc.toList ++
      [⟨.bin .test .q (.reg .rsi) (.reg .rsi), l1⟩,
        ⟨.jcc .e (BitVec.ofNat 64 (lenL cs.toList + l3)), l2⟩] ++ cs.toList ++
      [⟨.jmp (.rel (BitVec.ofNat 64 (lenL ct.toList))), l3⟩] ++ ct.toList)))
    (s1'.trans (s2'.trans s3)) (by rw [hm3]; exact Outside.refl F _)
    (by rw [hm3]; exact Keep.refl F depth _) hk3
  apply hpre
  rw [f2, v1] at p3
  by_cases hc0 : eval σ c = 0
  · have hz : decide ((eval σ c).toBitVec = 0) = true := by simp [hc0]
    simp only [hz, ↓reduceIte] at p3
    have hc4 := CodeAt.right hc3.tail
    have := h2 hct hc4 hd2 σ t3 p3 m3 hdi3 (hm3 ▸ henc)
    refine SimS.congr (this.post fun t ht hpt => ⟨t, Steps.refl p t, ht, by rw [hpt]; addr, rfl,
      RegsKeep.refl 0 t⟩) ?_ ?_
    · simp [Fits, hc0]
    · simp [CT.run, hc0]
  · have hz : decide ((eval σ c).toBitVec = 0) = false := by
      rw [decide_eq_false_iff_not, word_zero]; exact hc0
    rw [hz] at p3
    simp only [Bool.false_eq_true, ↓reduceIte] at p3
    have hc4 : CodeAt p (a + BitVec.ofNat 64 (lenL cc.toList) + BitVec.ofNat 64 l1 +
        BitVec.ofNat 64 l2) (cs.toList ++
          (⟨.jmp (.rel (BitVec.ofNat 64 (lenL ct.toList))), l3⟩ :: (ct.toList ++ rest))) := by
      simpa using hc3.tail
    have := h1 hcs hc4 hd1 σ t3 p3 m3 hdi3 (hm3 ▸ henc)
    refine SimS.congr (this.post fun t ht hpt => ?_) ?_ ?_
    · obtain ⟨t', st', mt', pt', gt', et'⟩ := r_jmp (skip := ct.toList) (rest := rest) rfl
        (CodeAt.right hc4) hpt ht
      exact ⟨t', st', mt', by rw [pt']; addr, et', fun r _ => by rw [gt']⟩
    · simp [Fits, hc0]
    · simp [CT.run, hc0]

end X64.Proof
