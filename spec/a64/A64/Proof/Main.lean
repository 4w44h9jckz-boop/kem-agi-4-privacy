import A64.Proof.Sim
import A64.Proof.Layout
import A64.Proof.Decode
import CT.Check

/-!
# The emitter is correct and keeps constant time (PLAN 13.3)

Fix a frame `F`: the code `compile F.L s` returned, at `F.cb`; the context block at `F.bb`; the
return address `F.ret`; the memory at the call `F.m0`; and what the caller provides
(`Frame.WF`). Start the machine at the first instruction with `PSTATE.DIT` set, `x0 = F.bb`,
`x30 = F.ret` and the block holding an IR state `σ` (`Inv`, `Enc`).

- `emit_correct`: some run stops, and every run that stops either returns to `F.ret` with the
  block holding `run s σ`, memory outside the block unchanged and no `.varTime` effect, or, if
  a store of the IR run goes past its array's capacity, stops at `brk #1`.
- `emit_trace`: two starting states holding IR states with equal IR traces (under
  `LeakModel.std`) give runs with equal machine traces.
- `emit_ct`: for a program `spec/kem`'s check accepts (`ConstantTime .std`), two inputs that
  agree on the public part give runs whose traces the model calls constant-time equivalent
  (`ctTraceEquiv`): the same `pc`s, branch outcomes, memory addresses and division operands,
  and no `.varTime`.
- `fetch_of_enc`: the bytes of `enc` of each instruction, at an aligned executable address,
  fetch back as the instructions (`Frame.WF.fetch`).
- `emit_correct_layout`, `emit_ct_layout`: the same for a frame whose layout is `layout s caps`,
  which needs no bound on the hidden slots.
-/

namespace A64.Proof

open Arm64 AsmCore CT

/-! ## Helpers

In their own namespace, so that their names do not clash with lemmas of the other files. -/

namespace Main

/-- What `compile` checks and returns: the statement's code, then `ret`. -/
theorem compile_ok {L : Layout} {s : Stmt} {C : Array Instr} (hc : compile L s = .ok C) :
    L.nslots ≤ 4096 ∧ ∃ code, compileS L 0 s = .ok code ∧ C = code.push (.ret (x 30)) := by
  unfold compile at hc
  by_cases hn : L.nslots > 4096
  · simp [hn] at hc
    cases hc
  · cases h : compileS L 0 s with
    | error e => simp [hn, h] at hc; cases hc
    | ok code =>
      simp [hn, h] at hc
      cases hc
      exact ⟨by omega, code, rfl, rfl⟩

theorem sub_push (code : Array Instr) (i : Instr) : Sub (code.push i) 0 code := by
  intro k hk
  simp [Array.getElem?_push, Nat.ne_of_lt hk, hk]

theorem pcAt_zero (F : Frame) : F.pcAt 0 = F.cb := by
  simp [Frame.pcAt]

theorem ctEffect?_of_ne {e : Effect} (h : e ≠ .varTime) : ∃ e', ctEffect? e = some e' := by
  unfold ctEffect?
  split
  · exact absurd rfl h
  all_goals exact ⟨_, rfl⟩

theorem ctTrace?_of_noVarTime : ∀ {tr : List Effect}, NoVarTime tr → ∃ t, ctTrace? tr = some t
  | [], _ => ⟨[], rfl⟩
  | e :: tr, h => by
    obtain ⟨t, ht⟩ := ctTrace?_of_noVarTime (tr := tr) (fun e' he' => h e' (by simp [he']))
    obtain ⟨e', he⟩ := ctEffect?_of_ne (h e (by simp))
    simp only [ctTrace?] at ht ⊢
    exact ⟨e' :: t, by simp [List.mapM_cons, ht, he]⟩

/-- A trace with no `.varTime` is constant-time equivalent to itself. -/
theorem ctTraceEquiv_self {tr : List Effect} (h : NoVarTime tr) : ctTraceEquiv tr tr := by
  obtain ⟨t, ht⟩ := ctTrace?_of_noVarTime h
  exact ⟨t, ht, ht⟩

/-- The final states of `machine_run`'s runs are not running. -/
theorem machine_run_stops {F : Frame} {s : Stmt} {σ1 σ2 : CT.State} {s1' s2' : Arm64.State}
    {tr : List Effect}
    (h : (Fits F.L s σ1 ∧ Fits F.L s σ2 ∧ NoVarTime tr ∧
        s1'.status = .Halted ∧ s2'.status = .Halted ∧ s1'.pc = F.ret ∧ s2'.pc = F.ret ∧
        Enc F (run s σ1) s1'.mem ∧ Enc F (run s σ2) s2'.mem ∧
        MemOK F s1'.mem ∧ MemOK F s2'.mem) ∨
       (¬ Fits F.L s σ1 ∧ ¬ Fits F.L s σ2 ∧
        s1'.status = .Exited 101#64 ∧ s2'.status = .Exited 101#64)) :
    s1'.status ≠ .Running ∧ s2'.status ≠ .Running := by
  rcases h with ⟨-, -, -, h1, h2, -⟩ | ⟨-, -, h1, h2⟩ <;> rw [h1, h2] <;> exact ⟨nofun, nofun⟩

end Main

/-! ## The theorems -/

theorem machine_run {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt}
    (hc : compile F.L s = .ok F.C) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State} (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.cb) (hpc2 : s2.pc = F.cb) (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem)
    (hobs : (exec .std s σ1).2 = (exec .std s σ2).2) :
    ∃ s1' s2' tr, Run prog s1 s1' tr ∧ Run prog s2 s2' tr ∧
      ((Fits F.L s σ1 ∧ Fits F.L s σ2 ∧ NoVarTime tr ∧
        s1'.status = .Halted ∧ s2'.status = .Halted ∧ s1'.pc = F.ret ∧ s2'.pc = F.ret ∧
        Enc F (run s σ1) s1'.mem ∧ Enc F (run s σ2) s2'.mem ∧
        MemOK F s1'.mem ∧ MemOK F s2'.mem) ∨
       (¬ Fits F.L s σ1 ∧ ¬ Fits F.L s σ2 ∧
        s1'.status = .Exited 101#64 ∧ s2'.status = .Exited 101#64)) := by
  obtain ⟨-, code, hcs, hC⟩ := Main.compile_ok hc
  have hsub : Sub F.C 0 code := hC ▸ Main.sub_push code _
  have hdepth : F.L.hidden + 3 * (0 + loopDepth s) ≤ F.L.nslots := by simpa using hd
  obtain ⟨s1', s2', tr, hr1, hr2, h | h⟩ :=
    simS hF prog hcs hsub hdepth hI1 hI2 (hpc1.trans (Main.pcAt_zero F).symm)
      (hpc2.trans (Main.pcAt_zero F).symm) hE1 hE2 hobs
  · obtain ⟨hf1, hf2, hnv, hI1', hI2', hpc1', hpc2', hE1', hE2', -⟩ := h
    have hk : code.size < F.C.size := by rw [hC]; simp
    have hret : F.C[code.size] = .ret (x 30) := by simp [hC]
    rw [Nat.zero_add] at hpc1' hpc2'
    obtain ⟨t1, hr1', hh1, hp1, hm1⟩ := step_ret_halt hF prog hI1' hk hpc1' hret
    obtain ⟨t2, hr2', hh2, hp2, hm2⟩ := step_ret_halt hF prog hI2' hk hpc2' hret
    refine ⟨t1, t2, tr ++ [.pc (F.pcAt code.size), .pc F.ret], ?_, ?_,
      Or.inl ⟨hf1, hf2, ?_, hh1, hh2, hp1, hp2, ?_, ?_, ?_, ?_⟩⟩
    · rw [← hpc1']; exact hr1.trans hr1'
    · rw [← hpc2']; exact hr2.trans hr2'
    · intro e he
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he | rfl | rfl
      · exact hnv e he
      · nofun
      · nofun
    · rw [hm1]; exact hE1'
    · rw [hm2]; exact hE2'
    · rw [hm1]; exact hI1'.2.2.2.2
    · rw [hm2]; exact hI2'.2.2.2.2
  · exact ⟨s1', s2', tr, hr1, hr2, Or.inr h⟩

theorem emit_correct {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt}
    (hc : compile F.L s = .ok F.C) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {s0 : Arm64.State} {σ : CT.State} (hI : Inv F s0) (hpc : s0.pc = F.cb)
    (hE : Enc F σ s0.mem) :
    (∃ s' tr, StepsTrace prog s0 s' tr ∧ s'.status ≠ .Running) ∧
    ∀ s' tr, StepsTrace prog s0 s' tr → s'.status ≠ .Running →
      (Fits F.L s σ ∧ s'.status = .Halted ∧ s'.pc = F.ret ∧ Enc F (run s σ) s'.mem ∧
        MemOK F s'.mem ∧ NoVarTime tr) ∨
      (¬ Fits F.L s σ ∧ s'.status = .Exited 101#64) := by
  obtain ⟨s1, s2, tr, hr, -, h⟩ := machine_run hF prog hc hd hI hI hpc hpc hE hE rfl
  have hstop := (Main.machine_run_stops h).1
  refine ⟨⟨s1, tr, hr.toStepsTrace, hstop⟩, ?_⟩
  intro s' tr' hs' hst'
  obtain ⟨rfl, rfl⟩ := Run.unique hr hstop hs' hst'
  rcases h with ⟨hf, -, hnv, hh, -, hp, -, hEn, -, hm, -⟩ | ⟨hf, -, hx, -⟩
  · exact Or.inl ⟨hf, hh, hp, hEn, hm, hnv⟩
  · exact Or.inr ⟨hf, hx⟩

theorem emit_trace {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt}
    (hc : compile F.L s = .ok F.C) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State} (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.cb) (hpc2 : s2.pc = F.cb) (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem)
    (hobs : (exec .std s σ1).2 = (exec .std s σ2).2) :
    ∀ s1' s2' t1 t2, StepsTrace prog s1 s1' t1 → s1'.status ≠ .Running →
      StepsTrace prog s2 s2' t2 → s2'.status ≠ .Running → t1 = t2 := by
  intro s1' s2' t1 t2 h1 hs1 h2 hs2
  obtain ⟨u1, u2, tr, hr1, hr2, h⟩ := machine_run hF prog hc hd hI1 hI2 hpc1 hpc2 hE1 hE2 hobs
  have hst := Main.machine_run_stops h
  rw [(Run.unique hr1 hst.1 h1 hs1).2, (Run.unique hr2 hst.2 h2 hs2).2]

theorem emit_ct {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt} {P : Policy}
    (hct : ConstantTime .std P s)
    (hc : compile F.L s = .ok F.C) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State} (hlow : LowEq P σ1 σ2) (hfits : Fits F.L s σ1)
    (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.cb) (hpc2 : s2.pc = F.cb) (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem) :
    ∀ s1' s2' t1 t2, StepsTrace prog s1 s1' t1 → s1'.status ≠ .Running →
      StepsTrace prog s2 s2' t2 → s2'.status ≠ .Running → ctTraceEquiv t1 t2 := by
  intro s1' s2' t1 t2 h1 hs1 h2 hs2
  obtain ⟨u1, u2, tr, hr1, hr2, h⟩ :=
    machine_run hF prog hc hd hI1 hI2 hpc1 hpc2 hE1 hE2 (hct σ1 σ2 hlow)
  have hst := Main.machine_run_stops h
  rw [(Run.unique hr1 hst.1 h1 hs1).2, (Run.unique hr2 hst.2 h2 hs2).2]
  rcases h with ⟨-, -, hnv, -⟩ | ⟨hf, -⟩
  · exact Main.ctTraceEquiv_self hnv
  · exact absurd hfits hf

/-- The caller's side of `Frame.WF.fetch`: each instruction's word, as `enc` gives it, sits
little-endian at its address, which is aligned and executable. -/
theorem fetch_of_enc {F : Frame} (halign : F.cb.toNat % 4 = 0)
    (henc : ∀ k (h : k < F.C.size), ∃ w, enc F.C[k] = some w ∧
      ∀ j, j < 4 → F.m0.read8 (F.pcAt k + BitVec.ofNat 64 j) = w.extractLsb' (8 * j) 8)
    (hx : ∀ k, k < F.C.size → ∀ j, j < 4 → (F.m0.perm (F.pcAt k + BitVec.ofNat 64 j)).x = true) :
    ∀ k (h : k < F.C.size),
      CpuProgram.fetchMem (default : Program) F.m0 (F.pcAt k) = some F.C[k] := by
  intro k hk
  obtain ⟨w, hw, hb⟩ := henc k hk
  refine fetch_of_bytes _ ?_ hb (hx k hk) (decode_enc hw)
  simp only [Frame.pcAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## With the layout `compile`'s callers use -/

/-- With `layout`, the hidden slots of every nesting depth fit. -/
theorem hd_of_layout {L : Layout} {s : Stmt} {caps : List (Arr × Nat)}
    (hL : L = layout s caps) : L.hidden + 3 * loopDepth s ≤ L.nslots := by
  subst hL
  rw [layout_nslots]
  exact Nat.le_refl _

/-- The `layout` field of `Frame.WF`, for a frame that uses `layout`. -/
theorem layoutWF_of_layout {L : Layout} {s : Stmt} {caps : List (Arr × Nat)}
    (hL : L = layout s caps) : L.WF :=
  hL ▸ layout_wf s caps

theorem emit_correct_layout {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt}
    {caps : List (Arr × Nat)} (hL : F.L = layout s caps) (hc : compile F.L s = .ok F.C)
    {s0 : Arm64.State} {σ : CT.State} (hI : Inv F s0) (hpc : s0.pc = F.cb)
    (hE : Enc F σ s0.mem) :
    (∃ s' tr, StepsTrace prog s0 s' tr ∧ s'.status ≠ .Running) ∧
    ∀ s' tr, StepsTrace prog s0 s' tr → s'.status ≠ .Running →
      (Fits F.L s σ ∧ s'.status = .Halted ∧ s'.pc = F.ret ∧ Enc F (run s σ) s'.mem ∧
        MemOK F s'.mem ∧ NoVarTime tr) ∨
      (¬ Fits F.L s σ ∧ s'.status = .Exited 101#64) :=
  emit_correct hF prog hc (hd_of_layout hL) hI hpc hE

theorem emit_ct_layout {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt} {P : Policy}
    {caps : List (Arr × Nat)} (hct : ConstantTime .std P s) (hL : F.L = layout s caps)
    (hc : compile F.L s = .ok F.C)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State} (hlow : LowEq P σ1 σ2) (hfits : Fits F.L s σ1)
    (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.cb) (hpc2 : s2.pc = F.cb) (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem) :
    ∀ s1' s2' t1 t2, StepsTrace prog s1 s1' t1 → s1'.status ≠ .Running →
      StepsTrace prog s2 s2' t2 → s2'.status ≠ .Running → ctTraceEquiv t1 t2 :=
  emit_ct hF prog hct hc (hd_of_layout hL) hlow hfits hI1 hI2 hpc1 hpc2 hE1 hE2

end A64.Proof
