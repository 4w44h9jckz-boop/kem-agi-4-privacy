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
- `Frame.WF.of_bytes`: the bytes of `enc` of each instruction, at an aligned executable
  address, fetch back as the instructions.
-/

namespace A64.Proof

open Arm64 AsmCore CT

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
  sorry

theorem emit_correct {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt}
    (hc : compile F.L s = .ok F.C) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {s0 : Arm64.State} {σ : CT.State} (hI : Inv F s0) (hpc : s0.pc = F.cb)
    (hE : Enc F σ s0.mem) :
    (∃ s' tr, StepsTrace prog s0 s' tr ∧ s'.status ≠ .Running) ∧
    ∀ s' tr, StepsTrace prog s0 s' tr → s'.status ≠ .Running →
      (Fits F.L s σ ∧ s'.status = .Halted ∧ s'.pc = F.ret ∧ Enc F (run s σ) s'.mem ∧
        MemOK F s'.mem ∧ NoVarTime tr) ∨
      (¬ Fits F.L s σ ∧ s'.status = .Exited 101#64) := by
  sorry

theorem emit_trace {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt}
    (hc : compile F.L s = .ok F.C) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State} (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.cb) (hpc2 : s2.pc = F.cb) (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem)
    (hobs : (exec .std s σ1).2 = (exec .std s σ2).2) :
    ∀ s1' s2' t1 t2, StepsTrace prog s1 s1' t1 → s1'.status ≠ .Running →
      StepsTrace prog s2 s2' t2 → s2'.status ≠ .Running → t1 = t2 := by
  sorry

theorem emit_ct {F : Frame} (hF : F.WF) (prog : Program) {s : Stmt} {P : Policy}
    (hct : ConstantTime .std P s)
    (hc : compile F.L s = .ok F.C) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {s1 s2 : Arm64.State} {σ1 σ2 : CT.State} (hlow : LowEq P σ1 σ2) (hfits : Fits F.L s σ1)
    (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.cb) (hpc2 : s2.pc = F.cb) (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem) :
    ∀ s1' s2' t1 t2, StepsTrace prog s1 s1' t1 → s1'.status ≠ .Running →
      StepsTrace prog s2 s2' t2 → s2'.status ≠ .Running → ctTraceEquiv t1 t2 := by
  sorry

/-- The caller's side of `Frame.WF.fetch`: each instruction's word, as `enc` gives it, sits
little-endian at its address, which is aligned and executable. -/
theorem fetch_of_enc {F : Frame} (halign : F.cb.toNat % 4 = 0)
    (henc : ∀ k (h : k < F.C.size), ∃ w, enc F.C[k] = some w ∧
      ∀ j, j < 4 → F.m0.read8 (F.pcAt k + BitVec.ofNat 64 j) = w.extractLsb' (8 * j) 8)
    (hx : ∀ k, k < F.C.size → ∀ j, j < 4 → (F.m0.perm (F.pcAt k + BitVec.ofNat 64 j)).x = true) :
    ∀ k (h : k < F.C.size),
      CpuProgram.fetchMem (default : Program) F.m0 (F.pcAt k) = some F.C[k] := by
  sorry

end A64.Proof
