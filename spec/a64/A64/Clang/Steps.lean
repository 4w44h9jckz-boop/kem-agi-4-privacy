import A64.Proof.Machine

/-!
# The instruction forms of clang's `cmov32`, one at a time

What each form of `A64.Clang.insts` does on the model, whatever the state: the next state
(`execInstPure`) and the effects with `PSTATE.DIT` set (`instEffects`). `A64.Clang.Proof` runs
them in order. The forms `A64.Proof` already has (`Alu`, `exec_ldr_offset`) are not repeated;
clang's register-offset loads and stores take the index unshifted (`[x1, x10]`), where the
emitter's shift it by 3.
-/

namespace A64.Clang

open Arm64 AsmCore A64.Proof

/-- A fetched instruction other than `svc #0` is the only step the model allows. -/
theorem run_one {prog : Program} {s : Arm64.State} {i : Instr} (hrun : s.status = .Running)
    (hf : CpuProgram.fetchMem prog s.mem s.pc = some i) (hsvc : i ≠ .system false 0#16) :
    Run prog s (execInstPure i s) (.pc s.pc :: instEffects s (execInstPure i s) i) := by
  refine Run.single (Step.exec hrun hf hsvc) (fun s' h => ?_) ?_
  · cases h with
    | exec _ hf' _ => rw [hf] at hf'; cases hf'; rfl
    | exec_svc _ hf' _ => rw [hf] at hf'; exact absurd (Option.some.inj hf') hsvc
    | halt_unmapped _ hf' => rw [hf] at hf'; cases hf'
  · simp only [stepEffects, hf]

/-- Nothing to fetch: the only step halts. -/
theorem run_halt {prog : Program} {s : Arm64.State} (hrun : s.status = .Running)
    (hf : CpuProgram.fetchMem prog s.mem s.pc = none) :
    Run prog s { s with status := .Halted } [.pc s.pc] := by
  refine Run.single (Step.halt_unmapped hrun hf) (fun s' h => ?_) ?_
  · cases h with
    | exec _ hf' _ => rw [hf] at hf'; cases hf'
    | exec_svc _ hf' _ => rw [hf] at hf'; cases hf'
    | halt_unmapped _ _ => rfl
  · simp only [stepEffects, hf]

theorem R_write_adv (s : Arm64.State) {n j : Nat} (hn : n < 31) (hj : j < 31) (v : BitVec 64) :
    R (s.writeReg64 (x n) v).advancePC j = if j = n then v else R s j := by
  rw [R_advancePC, R_writeReg64 _ hn hj]

/-! ## `ldr xn, [xb, xm]` and `str xt, [xb, xm]` -/

theorem exec_ldr_reg0 (s : Arm64.State) (n b m : Nat)
    (h : s.mem.canRead (R s b + R s m) 8 = true) :
    execInstPure (.ldr .W64 .X64 false (x n) (.RegOffset (x b) (x m) .UXTX 0)) s =
      (s.writeReg64 (x n) (s.mem.read64 (R s b + R s m))).advancePC := by
  delta execInstPure; dsimp only
  simp [checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, h, Mem.readSized,
    CpuState.writeReg, BitVec.shiftLeft_zero]

theorem eff_ldr_reg0 (s s' : Arm64.State) (n b m : Nat) (hd : s.dit = true)
    (h : s.mem.canRead (R s b + R s m) 8 = true) :
    instEffects s s' (.ldr .W64 .X64 false (x n) (.RegOffset (x b) (x m) .UXTX 0)) =
      [.memRead (R s b + R s m) 8] := by
  delta instEffects instEffectsBase isDitCovered; dsimp only
  simp [hd, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, h,
    BitVec.shiftLeft_zero]

theorem exec_str_reg0 (s : Arm64.State) (rt : Reg) (b m : Nat)
    (h : s.mem.canWrite (R s b + R s m) 8 = true) :
    execInstPure (.str .X64 rt (.RegOffset (x b) (x m) .UXTX 0)) s =
      (s.setMem (s.mem.write64 (R s b + R s m) (s.readReg64 rt))).advancePC := by
  delta execInstPure; dsimp only
  simp [checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, h, Mem.writeSized,
    BitVec.shiftLeft_zero]

theorem eff_str_reg0 (s s' : Arm64.State) (rt : Reg) (b m : Nat) (hd : s.dit = true)
    (h : s.mem.canWrite (R s b + R s m) 8 = true) :
    instEffects s s' (.str .X64 rt (.RegOffset (x b) (x m) .UXTX 0)) =
      [.memWrite (R s b + R s m) 8] := by
  delta instEffects instEffectsBase isDitCovered; dsimp only
  simp [hd, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, h,
    BitVec.shiftLeft_zero]

/-! ## `lsl xn, xm, #3`, `cmp xm, #imm`, `b.<cond>`, `ret` -/

/-- `ubfm xn, xm, #61, #60` is `lsl xn, xm, #3`. -/
theorem exec_lsl3 (s : Arm64.State) (n m : Nat) :
    execInstPure (.bitfield .W64 .UBFM (x n) (x m) 61 60) s =
      (s.writeReg64 (x n) (R s m <<< 3)).advancePC := by
  delta execInstPure; dsimp only
  simp [evalBitfield, CpuState.readReg, CpuState.writeReg,
    show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]

theorem eff_lsl3 (s s' : Arm64.State) (n m : Nat) (hd : s.dit = true) :
    instEffects s s' (.bitfield .W64 .UBFM (x n) (x m) 61 60) = [] := by
  rw [instEffects_dit hd rfl]; rfl

theorem exec_cmp_imm (s : Arm64.State) (m : Nat) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (x m) imm false) s =
      ((s.writeReg64 .xzr (R s m - imm.zeroExtend 64)).setPState
        (AddWithCarry64 (R s m) (~~~(imm.zeroExtend 64)) true).2).advancePC := by
  delta execInstPure; dsimp only
  simp [CpuState.readReg, CpuState.writeReg, evalAddSub, awc_sub]

theorem eff_cmp_imm (s s' : Arm64.State) (m : Nat) (imm : BitVec 12) (hd : s.dit = true) :
    instEffects s s' (.addSubImm .W64 .SUBS .xzr (x m) imm false) = [] := by
  rw [instEffects_dit hd rfl]; rfl

/-- After `a - b`, `ne` holds when `a ≠ b`. -/
theorem ne_awc (a b : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 a (~~~b) true).2 = !(a == b) := by
  have hz : (AddWithCarry64 a (~~~b) true).2.z = ((AddWithCarry64 a (~~~b) true).1 == 0#64) :=
    rfl
  show (!(AddWithCarry64 a (~~~b) true).2.z) = _
  rw [hz, awc_sub]
  by_cases h : a = b
  · subst h; simp
  · have h' : a - b ≠ 0#64 := by
      intro he
      apply h
      have := congrArg (· + b) he
      simp only [BitVec.sub_add_cancel, BitVec.zero_add] at this
      exact this
    rw [beq_eq_false_iff_ne.mpr h', beq_eq_false_iff_ne.mpr h]

theorem exec_bcond (s : Arm64.State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s =
      if ConditionHolds c s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl

theorem eff_bcond (s s' : Arm64.State) (c : CondCode) (off : BitVec 64) (hd : s.dit = true) :
    instEffects s s' (.bCond c off) = [.branch (ConditionHolds c s.pstate)] := by
  rw [instEffects_dit hd rfl]; rfl

theorem exec_ret (s : Arm64.State) (n : Nat) :
    execInstPure (.ret (x n)) s = s.setPC (s.readReg64 (x n)) := rfl

theorem eff_ret (s s' : Arm64.State) (n : Nat) (hd : s.dit = true) :
    instEffects s s' (.ret (x n)) = [] := by
  rw [instEffects_dit hd rfl]; rfl

end A64.Clang
