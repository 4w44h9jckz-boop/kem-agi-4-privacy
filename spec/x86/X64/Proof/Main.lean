import X64.Proof.Loop
import X64.Proof.Layout
import X64.Run

/-!
# The emitter is correct (PLAN 13.7)

`simS_all`: the code `compileS` gives any statement, at any depth and address, does what
`SimS` says, by induction on the statement.

`emit_correct`: the code `compile F.L s` returned, at address `a` of a program `p`, run from a
state at `a` with `rdi` pointing at a block that holds `σ`, `rsp = sp` and the return address
`ret` at `sp`, stops. When the stores of `run s σ` fit, it stops after returning to `ret`
(where `p` has no instruction), with `rsp = sp + 8` and the block holding `run s σ`; when one
does not, it stops at `ud2`. In both cases the memory outside the block is as it was, except
the 48 bytes below `sp`, where the code pushes the callee-saved registers it uses. The caller
provides that the block does not wrap the address space (`Frame.WF`), that the 56 bytes from
`sp - 48` are outside the block, and that `ret` is canonical and has no instruction in `p`.

`emit_correct_layout` is the same for a frame whose layout is `layout s caps`, and
`emit_correct_stub` for that layout at the addresses `X64/Run.lean` uses (`blockBase`,
`stackTop`, `retAddr`), when the block ends 48 bytes below `stackTop`.

Not proved here: that the callee-saved registers come back (the model runs check it with
`abiCheck`), and that `place` and `start` satisfy `CodeAt` and `Enc`.
-/

namespace X64.Proof

open X86 CT

variable {F : Frame} {p : Program}

theorem simS_all (hF : F.WF) : ∀ st : Stmt, Correct F p st
  | .skip => simS_skip
  | .assign _ _ => simS_assign hF
  | .declassify _ _ => simS_declassify hF
  | .load _ _ _ => simS_load hF
  | .store _ _ _ => simS_store hF
  | .seq s t => simS_seq (simS_all hF s) (simS_all hF t)
  | .ite _ s t => simS_ite (simS_all hF s) (simS_all hF t)
  | .loop _ _ _ b => simS_loop hF (simS_all hF b)
  | .whl _ _ b => simS_whl hF (simS_all hF b)

/-! ## The block alone holds the IR state -/

theorem inBlock_off {x : Nat} (hx : x < F.L.size) (hs : F.L.size ≤ 2 ^ 64) :
    F.InBlock (F.bb + BitVec.ofNat 64 x) := by
  unfold Frame.InBlock
  have h : (F.bb + BitVec.ofNat 64 x - F.bb).toNat = x := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `Enc` reads the block only. -/
theorem Enc.congr (hF : F.WF) {σ : CT.State} {m m' : Mem} (hE : Enc F σ m)
    (h : ∀ c, F.InBlock c → m'.read c = m.read c) : Enc F σ m' := by
  have hs : F.L.size ≤ 2 ^ 64 := by have := hF.block_nowrap; omega
  obtain ⟨hv, ha⟩ := hE
  refine ⟨fun v k hk => ?_, fun a o c hoc => ?_⟩
  · have hkn := slot_lt_nslots hF hk
    have := hF.layout.size_ge
    rw [← hv v k hk]
    apply rd64_congr
    intro i hi
    apply h
    unfold Frame.slot
    rw [ofNat_add_assoc]
    exact inBlock_off (by omega) hs
  · obtain ⟨hsz, hr⟩ := ha a o c hoc
    have := hF.layout.arr_in a o c hoc
    refine ⟨hsz, fun j hj => ?_⟩
    rw [← hr j hj]
    apply rd64_congr
    intro i hi
    apply h
    unfold Frame.elem
    rw [ofNat_add_assoc]
    exact inBlock_off (by omega) hs

/-! ## What `compile` returns -/

theorem zipWith_map_mk {f : GPR → Op} : ∀ (rs : List GPR) (ls : List Nat),
    List.zipWith Instr.mk (rs.map f) ls = List.zipWith (fun r l => ⟨f r, l⟩) rs ls
  | [], _ => rfl
  | _ :: _, [] => rfl
  | r :: rs, l :: ls => by simp [zipWith_map_mk rs ls]

theorem compile_ok {L : Layout} {s : Stmt} {code : Array Instr} (h : compile L s = .ok code) :
    ∃ body lp le lr, compileS L 0 s = .ok body ∧ lp.length = (savedRegs body).length ∧
      le.length = (epilogue (savedRegs body)).length ∧
      code.toList = List.zipWith (fun r l => (⟨.push .q (.reg r), l⟩ : Instr)) (savedRegs body) lp ++
        body.toList ++ List.zipWith Instr.mk (epilogue (savedRegs body)) le ++
        [⟨.ret, lr⟩] := by
  unfold compile at h
  split at h
  · simp only [bind_ok, throw_ok, false_and, exists_false] at h
  simp only [bind_ok, pure_ok] at h
  obtain ⟨body, hb, pro, hpro, epi, hepi, r, hr, rfl⟩ := h
  obtain ⟨lp, hlp, hp⟩ := inss_ok hpro
  obtain ⟨le, hle, he⟩ := inss_ok hepi
  obtain ⟨lr, rfl⟩ := ins1 hr
  refine ⟨body, lp, le, lr, hb, by simpa using hlp, hle, ?_⟩
  simp only [Array.toList_append, hp, he, zipWith_map_mk, reg, List.append_assoc]

theorem savedRegs_sub (body : Array Instr) : (savedRegs body).Sublist calleeSaved :=
  List.filter_sublist

theorem savedRegs_len (body : Array Instr) : (savedRegs body).length ≤ 6 :=
  (savedRegs_sub body).length_le

theorem savedRegs_ne {body : Array Instr} {r : GPR} (h : r ∈ savedRegs body) :
    r ≠ .rsp ∧ r ≠ .rdi ∧ r ≠ .rax := by
  have := (savedRegs_sub body).subset h
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

/-! ## The prologue and the epilogue -/

theorem run_pushes (sp : BitVec 64) (rs : List GPR) : ∀ (ls : List Nat) (j : Nat)
    {a : BitVec 64} {s : Cpu} {rest : List Instr}, ls.length = rs.length → j + rs.length ≤ 6 →
    CodeAt p a (List.zipWith (fun r l => (⟨.push .q (.reg r), l⟩ : Instr)) rs ls ++ rest) →
    s.rip = a → s.ms = none → s.regs.get .rsp = sp - BitVec.ofNat 64 (8 * j) →
    ∃ t, Steps p s t ∧ t.ms = none ∧
      t.rip = a + BitVec.ofNat 64 (lenL (List.zipWith
        (fun r l => (⟨.push .q (.reg r), l⟩ : Instr)) rs ls)) ∧
      t.regs.get .rsp = sp - BitVec.ofNat 64 (8 * (j + rs.length)) ∧
      (∀ r, r ≠ .rsp → t.regs.get r = s.regs.get r) ∧
      (∀ c, 48 ≤ (c - (sp - 48)).toNat → t.mem.read c = s.mem.read c) := by
  induction rs with
  | nil =>
    intro ls j a s rest _ _ _ hpc hl hsp
    exact ⟨s, Steps.refl p s, hl, by rw [hpc]; simp, by simpa using hsp, fun _ _ => rfl,
      fun _ _ => rfl⟩
  | cons r rs ih =>
    intro ls j a s rest hlen hj hc hpc hl hsp
    obtain _ | ⟨l, ls⟩ := ls
    · simp at hlen
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zipWith_cons_cons, List.cons_append] at hc
    obtain ⟨h1, h2, h3, h4⟩ := e_push (len := l) hl r
    have s1 := Steps.one hc hpc hl
    simp only [List.length_cons] at hj
    have hsp' : (step ⟨.push .q (.reg r), l⟩ s).regs.get .rsp =
        sp - BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [h3, Regs.get_set_same, hsp]
      bv_omega
    obtain ⟨t, st, mt, pt, rt, kt, ot⟩ := ih ls (j + 1) hlen (by omega) hc.tail
      (by rw [h2, hpc]) h1 hsp'
    have e : j + 1 + rs.length = j + (rs.length + 1) := by omega
    refine ⟨t, s1.trans st, mt, by rw [pt]; addr, by rw [rt, e, List.length_cons],
      fun r' hr' => by rw [kt r' hr', h3, Regs.get_set_ne _ _ _ _ (Ne.symm hr')], ?_⟩
    intro c hc'
    rw [ot c hc', h4, read_write64_out]
    rw [hsp]
    bv_omega

/-- The loads of the saved registers from `[rax*1 + 8 k]`, then `rsp += 8 n`. -/
theorem run_restore (sp : BitVec 64) (n : Nat) (rs : List GPR) : ∀ (ls : List Nat) (k : Nat)
    {a : BitVec 64} {s : Cpu} {rest : List Instr}, (∀ r ∈ rs, r ≠ .rsp) →
    ls.length = (restoreOps n k rs).length →
    CodeAt p a (List.zipWith Instr.mk (restoreOps n k rs) ls ++ rest) →
    s.rip = a → s.ms = none → s.regs.get .rsp = sp - BitVec.ofNat 64 (8 * n) →
    ∃ t, Steps p s t ∧ t.ms = none ∧
      t.rip = a + BitVec.ofNat 64 (lenL (List.zipWith Instr.mk (restoreOps n k rs) ls)) ∧
      t.regs.get .rsp = sp ∧ t.mem = s.mem := by
  induction rs with
  | nil =>
    intro ls k a s rest _ hlen hc hpc hl hsp
    obtain _ | ⟨l, _ | ⟨l', ls⟩⟩ := ls
    · simp [restoreOps] at hlen
    · simp only [restoreOps, reg, List.zipWith_cons_cons, List.zipWith_nil_right, List.cons_append,
        List.nil_append] at hc ⊢
      obtain ⟨h1, h2, h3, h4⟩ := e_addI (len := l) hl .rsp (BitVec.ofNat 64 (8 * n))
      refine ⟨_, Steps.one hc hpc hl, h1, by rw [h2, hpc]; simp, ?_, h4⟩
      rw [h3, Regs.get_set_same, hsp]
      bv_omega
    · simp [restoreOps] at hlen
  | cons r rs ih =>
    intro ls k a s rest hrs hlen hc hpc hl hsp
    obtain _ | ⟨l, ls⟩ := ls
    · simp [restoreOps] at hlen
    simp only [restoreOps, List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [restoreOps, reg, List.zipWith_cons_cons, List.cons_append] at hc ⊢
    have hr := hrs r List.mem_cons_self
    obtain ⟨h1, h2, h3, h4, -⟩ := e_movRM (len := l) hl r (loadAt (savedAt k)) rfl
    have s1 := Steps.one hc hpc hl
    obtain ⟨t, st, mt, pt, rt, et⟩ := ih ls (k + 1) (fun r' h' => hrs r' (List.mem_cons_of_mem _ h'))
      hlen hc.tail (by rw [h2, hpc]) h1 (by rw [h3, Regs.get_set_ne _ _ _ _ hr, hsp])
    exact ⟨t, s1.trans st, mt, by rw [pt]; addr, rt, by rw [et, h4]⟩

/-- The epilogue, from `rsp = sp - 8 n` after `n` pushes: it ends with `rsp = sp`. -/
theorem run_epilogue (sp : BitVec 64) (rs : List GPR) (ls : List Nat) {a : BitVec 64} {s : Cpu}
    {rest : List Instr} (hrs : ∀ r ∈ rs, r ≠ .rsp) (hlen : ls.length = (epilogue rs).length)
    (hc : CodeAt p a (List.zipWith Instr.mk (epilogue rs) ls ++ rest))
    (hpc : s.rip = a) (hl : s.ms = none)
    (hsp : s.regs.get .rsp = sp - BitVec.ofNat 64 (8 * rs.length)) :
    ∃ t, Steps p s t ∧ t.ms = none ∧
      t.rip = a + BitVec.ofNat 64 (lenL (List.zipWith Instr.mk (epilogue rs) ls)) ∧
      t.regs.get .rsp = sp ∧ t.mem = s.mem := by
  cases rs with
  | nil =>
    exact ⟨s, Steps.refl p s, hl, by rw [hpc]; simp [epilogue], by simpa using hsp, rfl⟩
  | cons r rs =>
    obtain _ | ⟨l, ls⟩ := ls
    · simp [epilogue] at hlen
    simp only [epilogue, List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [epilogue, reg, List.zipWith_cons_cons, List.cons_append] at hc ⊢
    obtain ⟨h1, h2, h3, h4, -⟩ := e_movRR (len := l) hl .rax .rsp
    have s1 := Steps.one hc hpc hl
    obtain ⟨t, st, mt, pt, rt, et⟩ := run_restore sp (rs.length + 1) (r :: rs).reverse ls 0
      (fun r' h' => hrs r' (List.mem_reverse.1 h')) hlen hc.tail (by rw [h2, hpc]) h1
      (by rw [h3, Regs.get_set_ne _ _ _ _ (by decide), hsp, List.length_cons])
    exact ⟨t, s1.trans st, mt, by rw [pt]; addr, rt, by rw [et, h4]⟩

/-! ## Runs that stop -/

theorem stopped_unique {s : Cpu} {m n : Nat} (hm : (runP p m s).stopped = true)
    (hn : (runP p n s).stopped = true) : runP p m s = runP p n s := by
  rcases Nat.le_total m n with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [runP_add, runP_stopped p k _ hm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [runP_add, runP_stopped p k _ hn]

/-! ## The function -/

theorem emit_correct (hF : F.WF) {s : Stmt} {code : Array Instr}
    (hc : compile F.L s = .ok code) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {a : BitVec 64} (hcode : CodeAt p a code.toList)
    {sp ret : BitVec 64} (hret : p.at? ret = none) (hretc : canonical ret = true)
    (hstack : ∀ c, (c - (sp - 48)).toNat < 56 → ¬ F.InBlock c)
    {s0 : Cpu} {σ : CT.State} (hl : s0.ms = none) (hpc : s0.rip = a)
    (hdi : s0.regs.get .rdi = F.bb) (hsp : s0.regs.get .rsp = sp) (hra : rd64 s0.mem sp = ret)
    (hE : Enc F σ s0.mem) :
    ∃ n s', runP p n s0 = s' ∧ s'.stopped = true ∧
      (∀ m, (runP p m s0).stopped = true → runP p m s0 = s') ∧
      (∀ c, ¬ F.InBlock c → 48 ≤ (c - (sp - 48)).toNat → s'.mem.read c = s0.mem.read c) ∧
      ((Fits F.L s σ ∧ s'.ms = some (.outsideProgram "no instruction at RIP") ∧ s'.rip = ret ∧
          s'.regs.get .rsp = sp + 8 ∧ Enc F (run s σ) s'.mem) ∨
        (¬ Fits F.L s σ ∧ s'.ms = ud2Stop)) := by
  obtain ⟨body, lp, le, lr, hb, hlp, hle, hcl⟩ := compile_ok hc
  have hn6 := savedRegs_len body
  rw [hcl] at hcode
  simp only [List.append_assoc] at hcode
  -- the prologue
  obtain ⟨t1, s1, m1, p1, r1, k1, o1⟩ := run_pushes sp (savedRegs body) lp 0 hlp (by omega)
    hcode hpc hl (by rw [hsp]; simp)
  have hdi1 : t1.regs.get .rdi = F.bb := (k1 _ (by decide)).trans hdi
  have hstk : ∀ c, F.InBlock c → 48 ≤ (c - (sp - 48)).toNat := fun c hc' =>
    Nat.le_of_not_lt fun h' => hstack c (by omega) hc'
  have hE1 : Enc F σ t1.mem := Enc.congr hF hE fun c hc' => o1 c (hstk c hc')
  -- the body
  have hbody := simS_all hF s hb (CodeAt.right hcode) (by simpa using hd) σ t1 p1 m1 hdi1 hE1
  obtain ⟨t2, s2, o2, hr2⟩ := hbody
  have hout : ∀ c, ¬ F.InBlock c → 48 ≤ (c - (sp - 48)).toNat → t2.mem.read c = s0.mem.read c :=
    fun c h1 h2 => (o2 c h1).trans (o1 c h2)
  rcases hr2 with ⟨hfit, m2, p2, k2, hE2, -⟩ | ⟨hnf, m2⟩
  rotate_left
  · -- a store past its capacity: the code stopped at `ud2`
    obtain ⟨n, hn⟩ := s1.trans s2
    have hst : t2.stopped = true := by simp [Cpu.stopped, m2]
    exact ⟨n, t2, hn, hst, fun m hm => (stopped_unique hm (hn ▸ hst)).trans hn, hout,
      Or.inr ⟨hnf, m2⟩⟩
  -- the epilogue
  have hc3 := CodeAt.right (CodeAt.right hcode)
  have hsp2 : t2.regs.get .rsp = sp - BitVec.ofNat 64 (8 * (savedRegs body).length) := by
    rw [k2 _ not_clob_rsp, r1, Nat.zero_add]
  obtain ⟨t3, s3, m3, p3, hsp3, e3⟩ := run_epilogue sp (savedRegs body) le
    (fun r h' => (savedRegs_ne h').1) hle hc3 p2 m2 hsp2
  -- the return
  have hc4 := CodeAt.right hc3
  have hra3 : rd64 t3.mem (t3.regs.get .rsp) = ret := by
    rw [hsp3, e3, ← hra]
    apply rd64_congr
    intro i hi
    have h1 : 48 ≤ (sp + BitVec.ofNat 64 i - (sp - 48)).toNat := by bv_omega
    have h2 : (sp + BitVec.ofNat 64 i - (sp - 48)).toNat < 56 := by bv_omega
    exact hout _ (hstack _ h2) h1
  obtain ⟨h41, h42, h43, h44⟩ := e_ret (len := lr) m3 (by rw [hra3]; exact hretc)
  have s4 := Steps.one hc4 p3 m3
  have hst4 : ¬ (step ⟨.ret, lr⟩ t3).stopped = true := by simp [Cpu.stopped, h41]
  have s5 := Steps.stepP p (step ⟨.ret, lr⟩ t3)
  rw [stepP_off hst4 (by rw [h42, hra3]; exact hret)] at s5
  obtain ⟨n, hn⟩ := s1.trans (s2.trans (s3.trans (s4.trans s5)))
  have hms : ((step ⟨.ret, lr⟩ t3).halt (.outsideProgram "no instruction at RIP")).ms =
      some (.outsideProgram "no instruction at RIP") := by simp [Cpu.halt, h41]
  have hst : ((step ⟨.ret, lr⟩ t3).halt (.outsideProgram "no instruction at RIP")).stopped =
      true := by simp [Cpu.stopped, hms]
  refine ⟨n, _, hn, hst, fun m hm => (stopped_unique hm (hn ▸ hst)).trans hn, ?_, Or.inl
    ⟨hfit, hms, ?_, ?_, ?_⟩⟩
  · intro c h1 h2
    simp only [Cpu.halt, h41]
    rw [h44, e3]
    exact hout c h1 h2
  · simp only [Cpu.halt, h41]; rw [h42, hra3]
  · simp only [Cpu.halt, h41]; rw [h43, Regs.get_set_same, hsp3]
  · simp only [Cpu.halt, h41]; rw [h44, e3]; exact hE2

/-- With `layout`, the layout conditions of `Frame.WF` and the hidden slots hold. -/
theorem emit_correct_layout {s : Stmt} {caps : List (Arr × Nat)} (hL : F.L = layout s caps)
    (hwrap : F.bb.toNat + F.L.size ≤ 2 ^ 64) {code : Array Instr}
    (hc : compile F.L s = .ok code) {a : BitVec 64} (hcode : CodeAt p a code.toList)
    {sp ret : BitVec 64} (hret : p.at? ret = none) (hretc : canonical ret = true)
    (hstack : ∀ c, (c - (sp - 48)).toNat < 56 → ¬ F.InBlock c)
    {s0 : Cpu} {σ : CT.State} (hl : s0.ms = none) (hpc : s0.rip = a)
    (hdi : s0.regs.get .rdi = F.bb) (hsp : s0.regs.get .rsp = sp) (hra : rd64 s0.mem sp = ret)
    (hE : Enc F σ s0.mem) :
    ∃ n s', runP p n s0 = s' ∧ s'.stopped = true ∧
      (∀ m, (runP p m s0).stopped = true → runP p m s0 = s') ∧
      (∀ c, ¬ F.InBlock c → 48 ≤ (c - (sp - 48)).toNat → s'.mem.read c = s0.mem.read c) ∧
      ((Fits F.L s σ ∧ s'.ms = some (.outsideProgram "no instruction at RIP") ∧ s'.rip = ret ∧
          s'.regs.get .rsp = sp + 8 ∧ Enc F (run s σ) s'.mem) ∨
        (¬ Fits F.L s σ ∧ s'.ms = ud2Stop)) :=
  emit_correct ⟨hL ▸ layout_wf s caps, hwrap⟩ hc
    (by rw [hL, layout_nslots]; exact Nat.le_refl _) hcode hret hretc hstack hl hpc hdi hsp hra hE

/-- The addresses the runner (`X64/Run.lean`) uses: the block at `blockBase`, `rsp = stackTop`
holding `retAddr`. The block must end 48 bytes below `stackTop`, where the pushes go. -/
theorem emit_correct_stub {s : Stmt} {caps : List (Arr × Nat)} (hL : F.L = layout s caps)
    (hbb : F.bb = BitVec.ofNat 64 blockBase) (hsize : blockBase + F.L.size + 48 ≤ stackTop)
    {code : Array Instr} (hc : compile F.L s = .ok code) {a : BitVec 64}
    (hcode : CodeAt p a code.toList) (hret : p.at? (BitVec.ofNat 64 retAddr) = none)
    {s0 : Cpu} {σ : CT.State} (hl : s0.ms = none) (hpc : s0.rip = a)
    (hdi : s0.regs.get .rdi = F.bb) (hsp : s0.regs.get .rsp = BitVec.ofNat 64 stackTop)
    (hra : rd64 s0.mem (BitVec.ofNat 64 stackTop) = BitVec.ofNat 64 retAddr)
    (hE : Enc F σ s0.mem) :
    ∃ n s', runP p n s0 = s' ∧ s'.stopped = true ∧
      (∀ m, (runP p m s0).stopped = true → runP p m s0 = s') ∧
      (∀ c, ¬ F.InBlock c → 48 ≤ (c - (BitVec.ofNat 64 stackTop - 48)).toNat →
        s'.mem.read c = s0.mem.read c) ∧
      ((Fits F.L s σ ∧ s'.ms = some (.outsideProgram "no instruction at RIP") ∧
          s'.rip = BitVec.ofNat 64 retAddr ∧
          s'.regs.get .rsp = BitVec.ofNat 64 stackTop + 8 ∧ Enc F (run s σ) s'.mem) ∨
        (¬ Fits F.L s σ ∧ s'.ms = ud2Stop)) := by
  unfold blockBase stackTop at hsize
  refine emit_correct_layout hL ?_ hc hcode hret (by decide) ?_ hl hpc hdi hsp hra hE
  · rw [hbb]; unfold blockBase; simp; omega
  · intro c hc' hin
    unfold Frame.InBlock at hin
    rw [hbb] at hin
    unfold blockBase at hin
    unfold stackTop at hc'
    bv_omega

end X64.Proof
