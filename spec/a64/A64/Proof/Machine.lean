import A64.Proof.Mem

/-!
# One instruction at a time

Each lemma runs one instruction of the forms the emitter writes, from a state where `Inv`
holds and `pc` points at instruction `k` of the function, and says what changed: the trace of
the step (`.pc` and the instruction's effects with `PSTATE.DIT` set), the next `pc`, memory,
flags and registers `x0` to `x30`. Each step is a `Run`: the model allows no other step from
that state, since the code holds no `svc`.
-/

namespace A64.Proof

open Arm64 AsmCore CT

theorem Step.running {prog : Program} {s s' : Arm64.State} (h : Step prog s s') :
    s.status = .Running := by
  cases h <;> assumption

theorem Run.trans {prog : Program} {s1 s2 s3 : Arm64.State} {t1 t2 : List Effect}
    (h1 : Run prog s1 s2 t1) (h2 : Run prog s2 s3 t2) : Run prog s1 s3 (t1 ++ t2) := by
  induction h1 with
  | refl => exact h2
  | step h hu _ ih => rw [List.append_assoc]; exact Run.step h hu (ih h2)

theorem Run.toStepsTrace {prog : Program} {s1 s2 : Arm64.State} {t : List Effect}
    (h : Run prog s1 s2 t) : StepsTrace prog s1 s2 t := by
  induction h with
  | refl s => exact .refl s
  | step h _ _ ih => exact .step h ih

/-- A run that stops is the only run from its first state that stops. -/
theorem Run.unique {prog : Program} {s s1 s2 : Arm64.State} {t1 t2 : List Effect}
    (h : Run prog s s1 t1) (hs1 : s1.status ≠ .Running) (h' : StepsTrace prog s s2 t2)
    (hs2 : s2.status ≠ .Running) : s2 = s1 ∧ t2 = t1 := by
  induction h generalizing s2 t2 with
  | refl s =>
    cases h' with
    | refl => exact ⟨rfl, rfl⟩
    | step h1 _ => exact absurd (Step.running h1) hs1
  | step hst hu _ ih =>
    cases h' with
    | refl => exact absurd (Step.running hst) hs2
    | step h1 h2 =>
      obtain rfl := hu _ h1
      obtain ⟨e1, e2⟩ := ih hs1 h2 hs2
      exact ⟨e1, by rw [e2]⟩

@[simp] theorem readReg64_x (s : Arm64.State) (n : Nat) : s.readReg64 (x n) = R s n := rfl

@[simp] theorem readReg64_xzr (s : Arm64.State) : s.readReg64 .xzr = 0 := rfl

/-- `i` writes `v` to `x n` and changes nothing else but `pc`. -/
inductive Alu (s : Arm64.State) : Instr → Nat → BitVec 64 → Prop
  | add (n : Nat) (rn rm : Reg) :
    Alu s (.addSubShift .W64 .ADD (x n) rn rm .LSL 0) n (s.readReg64 rn + s.readReg64 rm)
  | sub (n : Nat) (rn rm : Reg) :
    Alu s (.addSubShift .W64 .SUB (x n) rn rm .LSL 0) n (s.readReg64 rn - s.readReg64 rm)
  | mul (n : Nat) (rn rm : Reg) :
    Alu s (.dataProc3 .W64 .MADD (x n) rn rm .xzr) n (s.readReg64 rn * s.readReg64 rm)
  | umulh (n : Nat) (rn rm : Reg) :
    Alu s (.dataProc3 .W64 .UMULH (x n) rn rm .xzr) n
      ((((s.readReg64 rn).zeroExtend 128 * (s.readReg64 rm).zeroExtend 128) >>> 64).truncate 64)
  | msub (n : Nat) (rn rm ra : Reg) :
    Alu s (.dataProc3 .W64 .MSUB (x n) rn rm ra) n
      (s.readReg64 ra - s.readReg64 rn * s.readReg64 rm)
  | and (n : Nat) (rn rm : Reg) :
    Alu s (.logicalShift .W64 .AND (x n) rn rm .LSL 0) n (s.readReg64 rn &&& s.readReg64 rm)
  | orr (n : Nat) (rn rm : Reg) :
    Alu s (.logicalShift .W64 .ORR (x n) rn rm .LSL 0) n (s.readReg64 rn ||| s.readReg64 rm)
  | eor (n : Nat) (rn rm : Reg) :
    Alu s (.logicalShift .W64 .EOR (x n) rn rm .LSL 0) n (s.readReg64 rn ^^^ s.readReg64 rm)
  | orn (n : Nat) (rn rm : Reg) :
    Alu s (.logicalShift .W64 .ORN (x n) rn rm .LSL 0) n (s.readReg64 rn ||| ~~~s.readReg64 rm)
  | lslv (n : Nat) (rn rm : Reg) :
    Alu s (.dataProc2 .W64 .LSLV (x n) rn rm) n
      (s.readReg64 rn <<< ((s.readReg64 rm).toNat % 64))
  | lsrv (n : Nat) (rn rm : Reg) :
    Alu s (.dataProc2 .W64 .LSRV (x n) rn rm) n
      (s.readReg64 rn >>> ((s.readReg64 rm).toNat % 64))
  | asrv (n : Nat) (rn rm : Reg) :
    Alu s (.dataProc2 .W64 .ASRV (x n) rn rm) n
      ((s.readReg64 rn).sshiftRight ((s.readReg64 rm).toNat % 64))
  | udiv (n : Nat) (rn rm : Reg) :
    Alu s (.dataProc2 .W64 .UDIV (x n) rn rm) n
      (if s.readReg64 rm = 0 then 0 else s.readReg64 rn / s.readReg64 rm)
  | movz (n : Nat) (imm : BitVec 16) (hw : Nat) :
    Alu s (.moveWide .W64 .MOVZ (x n) imm hw) n (imm.zeroExtend 64 <<< hw)
  | movk (n : Nat) (imm : BitVec 16) (hw : Nat) :
    Alu s (.moveWide .W64 .MOVK (x n) imm hw) n
      ((R s n &&& ~~~(0xffff#64 <<< hw)) ||| (imm.zeroExtend 64 <<< hw))
  | addImm (n : Nat) (rn : Reg) (imm : BitVec 12) (sh : Bool) :
    Alu s (.addSubImm .W64 .ADD (x n) rn imm sh) n
      (s.readReg64 rn + (if sh then imm.zeroExtend 64 <<< 12 else imm.zeroExtend 64))
  | subImm (n : Nat) (rn : Reg) (imm : BitVec 12) :
    Alu s (.addSubImm .W64 .SUB (x n) rn imm false) n (s.readReg64 rn - imm.zeroExtend 64)
  | csel (n : Nat) (rn rm : Reg) (cond : CondCode) :
    Alu s (.condSelect .W64 .CSEL (x n) rn rm cond) n
      (if ConditionHolds cond s.pstate then s.readReg64 rn else s.readReg64 rm)

/-- The effects of the register instructions: `udiv` shows its operands, the rest nothing. -/
def aluEff (s : Arm64.State) : Instr → List Effect
  | .dataProc2 .W64 .UDIV _ rn rm => [.divOp .W64 false (s.readReg64 rn) (s.readReg64 rm)]
  | _ => []

/-! ## Registers, `pc`, flags -/

theorem ofNat5_ne {n j : Nat} (hn : n < 32) (hj : j < 32) (h : j ≠ n) :
    BitVec.ofNat 5 j ≠ BitVec.ofNat 5 n := by
  intro he
  have := congrArg BitVec.toNat he
  simp at this
  omega

theorem ofNat5_beq31 {n : Nat} (hn : n < 31) : (BitVec.ofNat 5 n == 31#5) = false := by
  simp only [beq_eq_false_iff_ne]
  exact ofNat5_ne (by omega) (by omega) (by omega)

theorem R_eq (s : Arm64.State) {j : Nat} (hj : j < 31) :
    R s j = s.regs.read (BitVec.ofNat 5 j) := by
  simp only [R, x, CpuState.readReg64, ofNat5_beq31 hj]
  rfl

theorem R_writeReg64 (s : Arm64.State) {n j : Nat} (hn : n < 31) (hj : j < 31) (v : BitVec 64) :
    R (s.writeReg64 (x n) v) j = if j = n then v else R s j := by
  rw [R_eq _ hj, R_eq _ hj]
  simp only [CpuState.writeReg64, x, ofNat5_beq31 hn, RegFile.write, RegFile.read]
  by_cases h : j = n
  · subst h; simp
  · simp [h, ofNat5_ne (by omega : n < 32) (by omega : j < 32) h]

theorem x_inj {n j : Nat} (hn : n < 32) (hj : j < 32) : x n = x j ↔ n = j := by
  constructor
  · intro h
    have := congrArg BitVec.toNat (Reg.gpr.inj h)
    simp at this
    omega
  · intro h; rw [h]

@[simp] theorem R_advancePC (s : Arm64.State) (n : Nat) : R s.advancePC n = R s n := rfl
@[simp] theorem R_setPState (s : Arm64.State) (p : PState) (n : Nat) :
    R (s.setPState p) n = R s n := rfl
@[simp] theorem R_setPC (s : Arm64.State) (a : BitVec 64) (n : Nat) :
    R (s.setPC a) n = R s n := rfl
@[simp] theorem R_setMem (s : Arm64.State) (m : Mem LinuxVmMeta) (n : Nat) :
    R (s.setMem m) n = R s n := rfl
@[simp] theorem R_writeReg64_xzr (s : Arm64.State) (v : BitVec 64) (n : Nat) :
    R (s.writeReg64 .xzr v) n = R s n := rfl

theorem pcAt_succ (F : Frame) (k : Nat) : F.pcAt k + 4#64 = F.pcAt (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [Frame.pcAt, BitVec.toNat_add]
  omega

theorem pcAt_off (F : Frame) (k k' : Nat) :
    F.pcAt k + BitVec.ofInt 64 (4 * ((k' : Int) - k)) = F.pcAt k' := by
  apply BitVec.eq_of_toNat_eq
  simp [Frame.pcAt, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

theorem awc_add (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth]
  omega

theorem awc_sub (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_sub,
    BitVec.toNat_not]
  omega

/-- After `a - b`, the carry is set when there is no borrow. -/
theorem awc_sub_c (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  simp [AddWithCarry64, BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_not]
  omega

/-! ## Effects -/

theorem instEffects_dit {s s' : Arm64.State} (hd : s.dit = true) {i : Instr}
    (hc : isDitCovered i = true) : instEffects s s' i = instEffectsBase s s' i := by
  delta instEffects
  simp [hd, hc]

@[simp] theorem checkRegSPAligned_x (s : Arm64.State) (n : Nat) :
    checkRegSPAligned s (x n) = true := rfl

/-! ## One step -/

theorem fetch_at {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) :
    CpuProgram.fetchMem prog s.mem s.pc = some F.C[k] := by
  rw [hpc]
  exact fetch_MemOK hF prog hI.2.2.2.2 hk

theorem Run.single {prog : Program} {s s' : Arm64.State} {t : List Effect}
    (h : Step prog s s') (hu : ∀ s'', Step prog s s'' → s'' = s')
    (ht : stepEffects prog s s' = t) : Run prog s s' t := by
  have := Run.step h hu (Run.refl s')
  rwa [List.append_nil, ht] at this

/-- The instruction at `k` is the only step from `s`. -/
theorem run_exec {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k)
    (hsvc : F.C[k] ≠ .system false 0#16) :
    Run prog s (execInstPure F.C[k] s)
      (.pc s.pc :: instEffects s (execInstPure F.C[k] s) F.C[k]) := by
  have hf := fetch_at hF prog hI hk hpc
  refine Run.single (Step.exec hI.1 hf hsvc) (fun s' h => ?_) ?_
  · cases h with
    | exec _ hf' _ => rw [hf] at hf'; cases hf'; rfl
    | exec_svc _ hf' _ => rw [hf] at hf'; exact absurd (Option.some.inj hf') hsvc
    | halt_unmapped _ hf' => rw [hf] at hf'; cases hf'
  · simp only [stepEffects, hf]

/-- An instruction that writes `x n` and moves on. -/
theorem step_reg {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {n : Nat} {v : BitVec 64}
    (hn1 : 1 ≤ n) (hn2 : n < 30) {eff : List Effect} (hsvc : F.C[k] ≠ .system false 0#16)
    (hex : execInstPure F.C[k] s = (s.writeReg64 (x n) v).advancePC)
    (heff : instEffects s ((s.writeReg64 (x n) v).advancePC) F.C[k] = eff) :
    ∃ s', Run prog s s' (.pc s.pc :: eff) ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ R s' n = v ∧
      ∀ j, j < 31 → j ≠ n → R s' j = R s j := by
  have hr := run_exec hF prog hI hk hpc hsvc
  rw [hex, heff] at hr
  refine ⟨_, hr, ⟨hI.1, hI.2.1, ?_, ?_, hI.2.2.2.2⟩, ?_, rfl, rfl, ?_, ?_⟩
  · rw [R_advancePC, R_writeReg64 _ (by omega) (by omega), ite_eq_right (by omega)]
    exact hI.2.2.1
  · rw [R_advancePC, R_writeReg64 _ (by omega) (by omega), ite_eq_right (by omega)]
    exact hI.2.2.2.1
  · show s.pc + 4#64 = _
    rw [hpc, pcAt_succ]
  · rw [R_advancePC, R_writeReg64 _ (by omega) (by omega), ite_eq_left rfl]
  · intro j hj hne
    rw [R_advancePC, R_writeReg64 _ (by omega) hj, ite_eq_right hne]

theorem alu_not_svc {s : Arm64.State} {i : Instr} {n : Nat} {v : BitVec 64} (h : Alu s i n v) :
    i ≠ .system false 0#16 := by
  cases h <;> nofun

theorem alu_exec {s : Arm64.State} {i : Instr} {n : Nat} {v : BitVec 64} (h : Alu s i n v) :
    execInstPure i s = (s.writeReg64 (x n) v).advancePC := by
  cases h <;> (delta execInstPure; dsimp only) <;>
    simp [CpuState.readReg, CpuState.writeReg, evalAddSub, evalLogical, shiftVal, shift64,
      awc_add, awc_sub]

theorem alu_eff {s s' : Arm64.State} {i : Instr} {n : Nat} {v : BitVec 64} (h : Alu s i n v)
    (hd : s.dit = true) : instEffects s s' i = aluEff s i := by
  cases h <;>
    (delta instEffects instEffectsBase isDitCovered nonDitDataVals aluEff; dsimp only) <;>
    simp [hd, CpuState.readReg]

/-! ## Loads and stores -/

theorem exec_ldr_offset (s : Arm64.State) (n m : Nat) (off : BitVec 64)
    (h : s.mem.canRead (R s m + off) 8 = true) :
    execInstPure (.ldr .W64 .X64 false (x n) (.Offset (x m) off)) s =
      (s.writeReg64 (x n) (s.mem.read64 (R s m + off))).advancePC := by
  delta execInstPure; dsimp only
  simp [checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, h, Mem.readSized, CpuState.writeReg]

theorem eff_ldr_offset (s s' : Arm64.State) (n m : Nat) (off : BitVec 64) (hd : s.dit = true)
    (h : s.mem.canRead (R s m + off) 8 = true) :
    instEffects s s' (.ldr .W64 .X64 false (x n) (.Offset (x m) off)) =
      [.memRead (R s m + off) 8] := by
  delta instEffects instEffectsBase isDitCovered; dsimp only
  simp [hd, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, h]

theorem exec_str_offset (s : Arm64.State) (rt : Reg) (m : Nat) (off : BitVec 64)
    (h : s.mem.canWrite (R s m + off) 8 = true) :
    execInstPure (.str .X64 rt (.Offset (x m) off)) s =
      (s.setMem (s.mem.write64 (R s m + off) (s.readReg64 rt))).advancePC := by
  delta execInstPure; dsimp only
  simp [checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, h, Mem.writeSized]

theorem eff_str_offset (s s' : Arm64.State) (rt : Reg) (m : Nat) (off : BitVec 64)
    (hd : s.dit = true) (h : s.mem.canWrite (R s m + off) 8 = true) :
    instEffects s s' (.str .X64 rt (.Offset (x m) off)) = [.memWrite (R s m + off) 8] := by
  delta instEffects instEffectsBase isDitCovered; dsimp only
  simp [hd, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, h]

theorem exec_ldr_reg (s : Arm64.State) (n b m : Nat)
    (h : s.mem.canRead (R s b + R s m <<< 3) 8 = true) :
    execInstPure (.ldr .W64 .X64 false (x n) (.RegOffset (x b) (x m) .UXTX 3)) s =
      (s.writeReg64 (x n) (s.mem.read64 (R s b + R s m <<< 3))).advancePC := by
  delta execInstPure; dsimp only
  simp [checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, h, Mem.readSized,
    CpuState.writeReg]

theorem eff_ldr_reg (s s' : Arm64.State) (n b m : Nat) (hd : s.dit = true)
    (h : s.mem.canRead (R s b + R s m <<< 3) 8 = true) :
    instEffects s s' (.ldr .W64 .X64 false (x n) (.RegOffset (x b) (x m) .UXTX 3)) =
      [.memRead (R s b + R s m <<< 3) 8] := by
  delta instEffects instEffectsBase isDitCovered; dsimp only
  simp [hd, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, h]

theorem exec_str_reg (s : Arm64.State) (rt : Reg) (b m : Nat)
    (h : s.mem.canWrite (R s b + R s m <<< 3) 8 = true) :
    execInstPure (.str .X64 rt (.RegOffset (x b) (x m) .UXTX 3)) s =
      (s.setMem (s.mem.write64 (R s b + R s m <<< 3) (s.readReg64 rt))).advancePC := by
  delta execInstPure; dsimp only
  simp [checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, h, Mem.writeSized]

theorem eff_str_reg (s s' : Arm64.State) (rt : Reg) (b m : Nat) (hd : s.dit = true)
    (h : s.mem.canWrite (R s b + R s m <<< 3) 8 = true) :
    instEffects s s' (.str .X64 rt (.RegOffset (x b) (x m) .UXTX 3)) =
      [.memWrite (R s b + R s m <<< 3) 8] := by
  delta instEffects instEffectsBase isDitCovered; dsimp only
  simp [hd, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode, extendVal, h]

theorem elem_addr (F : Frame) (o j : Nat) :
    F.bb + BitVec.ofNat 64 o + BitVec.ofNat 64 j <<< 3 = F.elem o j := by
  apply BitVec.eq_of_toNat_eq
  simp [Frame.elem, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-! ## The instruction forms -/

theorem step_alu {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {n : Nat} {v : BitVec 64}
    (halu : Alu s F.C[k] n v) (hn1 : 1 ≤ n) (hn2 : n < 30) :
    ∃ s', Run prog s s' (.pc s.pc :: aluEff s F.C[k]) ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ R s' n = v ∧
      ∀ j, j < 31 → j ≠ n → R s' j = R s j :=
  step_reg hF prog hI hk hpc hn1 hn2 (alu_not_svc halu) (alu_exec halu) (alu_eff halu hI.2.1)

/-- `subs rd, rn, rm`, with `rd` either `xzr` (`cmp`) or a scratch register. -/
theorem step_subs {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {rd rn rm : Reg}
    (hC : F.C[k] = .addSubShift .W64 .SUBS rd rn rm .LSL 0)
    (hrd : rd = .xzr ∨ ∃ n, rd = x n ∧ 1 ≤ n ∧ n < 30) :
    ∃ s', Run prog s s' [.pc s.pc] ∧ Inv F s' ∧ s'.pc = F.pcAt (k + 1) ∧
      s'.mem = s.mem ∧
      ConditionHolds .CS s'.pstate = decide ((s.readReg64 rm).toNat ≤ (s.readReg64 rn).toNat) ∧
      ConditionHolds .CC s'.pstate = decide ((s.readReg64 rn).toNat < (s.readReg64 rm).toNat) ∧
      ∀ j, j < 31 → R s' j = (if rd = x j then s.readReg64 rn - s.readReg64 rm else R s j) := by
  have hd := hI.2.1
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; nofun
  have hex : execInstPure F.C[k] s =
      ((s.writeReg64 rd (s.readReg64 rn - s.readReg64 rm)).setPState
        (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) true).2).advancePC := by
    rw [hC]; delta execInstPure; dsimp only
    simp [CpuState.readReg, CpuState.writeReg, evalAddSub, shiftVal, shift64, awc_sub]
  have heff : ∀ s', instEffects s s' F.C[k] = [] := by
    intro s'; rw [hC, instEffects_dit hd rfl]; rfl
  have hr := run_exec hF prog hI hk hpc hsvc
  rw [hex, heff] at hr
  have hR : ∀ j, j < 31 →
      R ((s.writeReg64 rd (s.readReg64 rn - s.readReg64 rm)).setPState
        (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) true).2).advancePC j =
      (if rd = x j then s.readReg64 rn - s.readReg64 rm else R s j) := by
    intro j hj
    rw [R_advancePC, R_setPState]
    rcases hrd with rfl | ⟨n, rfl, hn1, hn2⟩
    · rw [R_writeReg64_xzr, ite_eq_right (by intro h; cases h)]
    · rw [R_writeReg64 _ (by omega) hj]
      by_cases h : j = n
      · subst h; simp
      · rw [ite_eq_right h, ite_eq_right (fun e => h ((x_inj (by omega) (by omega)).1 e).symm)]
  have hne : ∀ j, j < 31 → (j = 0 ∨ j = 30) → rd ≠ x j := by
    intro j hj hj' he
    rcases hrd with rfl | ⟨n, rfl, hn1, hn2⟩
    · cases he
    · have := (x_inj (by omega) (by omega)).1 he
      omega
  refine ⟨_, hr, ⟨hI.1, hd, ?_, ?_, hI.2.2.2.2⟩, ?_, rfl, ?_, ?_, hR⟩
  · rw [hR 0 (by omega), ite_eq_right (hne 0 (by omega) (by omega))]
    exact hI.2.2.1
  · rw [hR 30 (by omega), ite_eq_right (hne 30 (by omega) (by omega))]
    exact hI.2.2.2.1
  · show s.pc + 4#64 = _
    rw [hpc, pcAt_succ]
  · exact awc_sub_c _ _
  · show (!(AddWithCarry64 _ _ true).2.c) = _
    rw [awc_sub_c, ← decide_not]
    simp only [Nat.not_le]

/-- `cmp rn, #imm`. -/
theorem step_cmp_imm {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {rn : Reg}
    {imm : BitVec 12} (hC : F.C[k] = .addSubImm .W64 .SUBS .xzr rn imm false) :
    ∃ s', Run prog s s' [.pc s.pc] ∧ Inv F s' ∧ s'.pc = F.pcAt (k + 1) ∧
      s'.mem = s.mem ∧
      ConditionHolds .CS s'.pstate = decide (imm.toNat ≤ (s.readReg64 rn).toNat) ∧
      ConditionHolds .CC s'.pstate = decide ((s.readReg64 rn).toNat < imm.toNat) ∧
      ∀ j, j < 31 → R s' j = R s j := by
  have hd := hI.2.1
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; nofun
  have hex : execInstPure F.C[k] s =
      ((s.writeReg64 .xzr (s.readReg64 rn - imm.zeroExtend 64)).setPState
        (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).2).advancePC := by
    rw [hC]; delta execInstPure; dsimp only
    simp [CpuState.readReg, CpuState.writeReg, evalAddSub, awc_sub]
  have heff : ∀ s', instEffects s s' F.C[k] = [] := by
    intro s'; rw [hC, instEffects_dit hd rfl]; rfl
  have hr := run_exec hF prog hI hk hpc hsvc
  rw [hex, heff] at hr
  have himm : (imm.zeroExtend 64).toNat = imm.toNat := by
    have := imm.isLt
    simp
    omega
  refine ⟨_, hr, ⟨hI.1, hd, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2⟩, ?_, rfl, ?_, ?_,
    fun j _ => rfl⟩
  · show s.pc + 4#64 = _
    rw [hpc, pcAt_succ]
  · show (AddWithCarry64 _ _ true).2.c = _
    rw [awc_sub_c, himm]
  · show (!(AddWithCarry64 _ _ true).2.c) = _
    rw [awc_sub_c, himm, ← decide_not]
    simp only [Nat.not_le]

theorem step_ldr_slot {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {n slot : Nat}
    (hC : F.C[k] = .ldr .W64 .X64 false (x n) (.Offset (x 0) (BitVec.ofNat 64 (8 * slot))))
    (hslot : slot < F.L.nslots) (hn1 : 1 ≤ n) (hn2 : n < 30) :
    ∃ s', Run prog s s' [.pc s.pc, .memRead (F.slot slot) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      R s' n = s.mem.read64 (F.slot slot) ∧ ∀ j, j < 31 → j ≠ n → R s' j = R s j := by
  have hd := hI.2.1
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; nofun
  have hea : R s 0 + BitVec.ofNat 64 (8 * slot) = F.slot slot := by rw [hI.2.2.1]; rfl
  have hcan : s.mem.canRead (R s 0 + BitVec.ofNat 64 (8 * slot)) 8 = true := by
    rw [hea]; exact canRead_block hF hI.2.2.2.2 (slot_in hF hslot)
  have hex := exec_ldr_offset s n 0 _ hcan
  have heff := eff_ldr_offset s ((s.writeReg64 (x n) (s.mem.read64 (F.slot slot))).advancePC)
    n 0 _ hd hcan
  rw [hea, ← hC] at hex heff
  exact step_reg hF prog hI hk hpc hn1 hn2 hsvc hex heff

theorem step_str_slot {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {rt : Reg}
    {slot : Nat} (hC : F.C[k] = .str .X64 rt (.Offset (x 0) (BitVec.ofNat 64 (8 * slot))))
    (hslot : slot < F.L.nslots) :
    ∃ s', Run prog s s' [.pc s.pc, .memWrite (F.slot slot) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem.write64 (F.slot slot) (s.readReg64 rt) ∧
      s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  have hd := hI.2.1
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; nofun
  have hin := slot_in hF hslot
  have hea : R s 0 + BitVec.ofNat 64 (8 * slot) = F.slot slot := by rw [hI.2.2.1]; rfl
  have hcan : s.mem.canWrite (R s 0 + BitVec.ofNat 64 (8 * slot)) 8 = true := by
    rw [hea]; exact canWrite_block hF hI.2.2.2.2 hin
  have hex := exec_str_offset s rt 0 _ hcan
  have heff := eff_str_offset s
    ((s.setMem (s.mem.write64 (F.slot slot) (s.readReg64 rt))).advancePC) rt 0 _ hd hcan
  rw [hea, ← hC] at hex heff
  have hr := run_exec hF prog hI hk hpc hsvc
  rw [hex, heff] at hr
  refine ⟨_, hr, ⟨hI.1, hd, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.write64 hin _⟩, ?_, rfl, rfl,
    fun j _ => rfl⟩
  show s.pc + 4#64 = _
  rw [hpc, pcAt_succ]

theorem step_ldr_elem {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {n m o j : Nat}
    (hC : F.C[k] = .ldr .W64 .X64 false (x n) (.RegOffset (x 16) (x m) .UXTX 3))
    (h16 : R s 16 = F.bb + BitVec.ofNat 64 o) (hm : R s m = BitVec.ofNat 64 j)
    (hin : o + 8 * j + 8 ≤ F.L.size) (hn1 : 1 ≤ n) (hn2 : n < 30) :
    ∃ s', Run prog s s' [.pc s.pc, .memRead (F.elem o j) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      R s' n = s.mem.read64 (F.elem o j) ∧ ∀ j', j' < 31 → j' ≠ n → R s' j' = R s j' := by
  have hd := hI.2.1
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; nofun
  have hea : R s 16 + R s m <<< 3 = F.elem o j := by rw [h16, hm, elem_addr]
  have hcan : s.mem.canRead (R s 16 + R s m <<< 3) 8 = true := by
    rw [hea]; exact canRead_block hF hI.2.2.2.2 (elem_in hF hin)
  have hex := exec_ldr_reg s n 16 m hcan
  have heff := eff_ldr_reg s ((s.writeReg64 (x n) (s.mem.read64 (F.elem o j))).advancePC)
    n 16 m hd hcan
  rw [hea, ← hC] at hex heff
  exact step_reg hF prog hI hk hpc hn1 hn2 hsvc hex heff

theorem step_str_elem {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {n m o j : Nat}
    (hC : F.C[k] = .str .X64 (x n) (.RegOffset (x 16) (x m) .UXTX 3))
    (h16 : R s 16 = F.bb + BitVec.ofNat 64 o) (hm : R s m = BitVec.ofNat 64 j)
    (hin : o + 8 * j + 8 ≤ F.L.size) :
    ∃ s', Run prog s s' [.pc s.pc, .memWrite (F.elem o j) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem.write64 (F.elem o j) (R s n) ∧
      s'.pstate = s.pstate ∧ ∀ j', j' < 31 → R s' j' = R s j' := by
  have hd := hI.2.1
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; nofun
  have hin' := elem_in hF hin
  have hea : R s 16 + R s m <<< 3 = F.elem o j := by rw [h16, hm, elem_addr]
  have hcan : s.mem.canWrite (R s 16 + R s m <<< 3) 8 = true := by
    rw [hea]; exact canWrite_block hF hI.2.2.2.2 hin'
  have hex := exec_str_reg s (x n) 16 m hcan
  have heff := eff_str_reg s ((s.setMem (s.mem.write64 (F.elem o j) (R s n))).advancePC)
    (x n) 16 m hd hcan
  rw [hea, readReg64_x, ← hC] at hex
  rw [hea, ← hC] at heff
  have hr := run_exec hF prog hI hk hpc hsvc
  rw [hex, heff] at hr
  refine ⟨_, hr, ⟨hI.1, hd, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.write64 hin' _⟩, ?_, rfl, rfl,
    fun j _ => rfl⟩
  show s.pc + 4#64 = _
  rw [hpc, pcAt_succ]

/-! ## Branches -/

theorem step_b {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {off : BitVec 64} {k' : Nat}
    (hC : F.C[k] = .b off) (hoff : off = BitVec.ofInt 64 (4 * ((k' : Int) - k))) :
    ∃ s', Run prog s s' [.pc s.pc] ∧ Inv F s' ∧ s'.pc = F.pcAt k' ∧ s'.mem = s.mem ∧
      s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  have hd := hI.2.1
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; nofun
  have hex : execInstPure F.C[k] s = s.setPC (F.pcAt k') := by
    rw [hC]
    show s.setPC (s.pc + off) = _
    rw [hpc, hoff, pcAt_off]
  have heff : ∀ s', instEffects s s' F.C[k] = [] := by
    intro s'; rw [hC, instEffects_dit hd rfl]; rfl
  have hr := run_exec hF prog hI hk hpc hsvc
  rw [hex, heff] at hr
  exact ⟨_, hr, ⟨hI.1, hd, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2⟩, rfl, rfl, rfl, fun j _ => rfl⟩

theorem step_bcond {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {cond : CondCode} {off : BitVec 64}
    {k' : Nat} (hC : F.C[k] = .bCond cond off)
    (hoff : off = BitVec.ofInt 64 (4 * ((k' : Int) - k))) :
    ∃ s', Run prog s s' [.pc s.pc, .branch (ConditionHolds cond s.pstate)] ∧
      Inv F s' ∧
      s'.pc = (if ConditionHolds cond s.pstate then F.pcAt k' else F.pcAt (k + 1)) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  have hd := hI.2.1
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; nofun
  have hex : execInstPure F.C[k] s =
      s.setPC (if ConditionHolds cond s.pstate then F.pcAt k' else F.pcAt (k + 1)) := by
    rw [hC]
    show (if ConditionHolds cond s.pstate then s.setPC (s.pc + off) else s.advancePC) = _
    cases ConditionHolds cond s.pstate
    · show s.setPC (s.pc + 4#64) = _
      rw [hpc, pcAt_succ]; rfl
    · show s.setPC (s.pc + off) = _
      rw [hpc, hoff, pcAt_off]; rfl
  have heff : ∀ s', instEffects s s' F.C[k] = [.branch (ConditionHolds cond s.pstate)] := by
    intro s'; rw [hC, instEffects_dit hd rfl]; rfl
  have hr := run_exec hF prog hI hk hpc hsvc
  rw [hex, heff] at hr
  exact ⟨_, hr, ⟨hI.1, hd, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2⟩, rfl, rfl, rfl, fun j _ => rfl⟩

theorem step_cbz {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {rt : Reg} {off : BitVec 64}
    {k' : Nat} (hC : F.C[k] = .cbz .W64 false rt off)
    (hoff : off = BitVec.ofInt 64 (4 * ((k' : Int) - k))) :
    ∃ s', Run prog s s' [.pc s.pc, .branch (s.readReg64 rt == 0#64)] ∧ Inv F s' ∧
      s'.pc = (if s.readReg64 rt = 0 then F.pcAt k' else F.pcAt (k + 1)) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  have hd := hI.2.1
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; nofun
  have hex : execInstPure F.C[k] s =
      s.setPC (if s.readReg64 rt = 0 then F.pcAt k' else F.pcAt (k + 1)) := by
    rw [hC]
    show (if (s.readReg64 rt == 0#64) = true then s.setPC (s.pc + off) else s.advancePC) = _
    by_cases h : s.readReg64 rt = 0
    · rw [ite_eq_left (show (s.readReg64 rt == 0#64) = true from beq_iff_eq.mpr h),
        ite_eq_left h, hpc, hoff, pcAt_off]
    · rw [ite_eq_right (show ¬(s.readReg64 rt == 0#64) = true from
        fun e => h (beq_iff_eq.mp e)), ite_eq_right h]
      show s.setPC (s.pc + 4#64) = _
      rw [hpc, pcAt_succ]
  have heff : ∀ s', instEffects s s' F.C[k] = [.branch (s.readReg64 rt == 0#64)] := by
    intro s'; rw [hC, instEffects_dit hd rfl]; rfl
  have hr := run_exec hF prog hI hk hpc hsvc
  rw [hex, heff] at hr
  exact ⟨_, hr, ⟨hI.1, hd, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2⟩, rfl, rfl, rfl, fun j _ => rfl⟩

theorem step_brk {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) (hC : F.C[k] = .system true 1#16) :
    ∃ s', Run prog s s' [.pc s.pc, .varTime] ∧ s'.status = .Exited 101#64 := by
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; intro h; cases h
  have hex : execInstPure F.C[k] s = s.setStatus (.Exited 101#64) := by rw [hC]; rfl
  have heff : ∀ s', instEffects s s' F.C[k] = [.varTime] := by
    intro s'; rw [hC]
    delta instEffects instEffectsBase isDitCovered nonDitDataVals; dsimp only
    simp
  have hr := run_exec hF prog hI hk hpc hsvc
  rw [hex, heff] at hr
  exact ⟨_, hr, rfl⟩

/-- `ret` to `F.ret`, then the step that finds nothing to fetch there and halts. -/
theorem step_ret_halt {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k)
    (hC : F.C[k] = .ret (x 30)) :
    ∃ s', Run prog s s' [.pc s.pc, .pc F.ret] ∧ s'.status = .Halted ∧
      s'.pc = F.ret ∧ s'.mem = s.mem := by
  have hd := hI.2.1
  have hsvc : F.C[k] ≠ .system false 0#16 := by rw [hC]; nofun
  have hex : execInstPure F.C[k] s = s.setPC F.ret := by
    rw [hC]
    show s.setPC (R s 30) = _
    rw [hI.2.2.2.1]
  have heff : ∀ s', instEffects s s' F.C[k] = [] := by
    intro s'; rw [hC, instEffects_dit hd rfl]; rfl
  have hr := run_exec hF prog hI hk hpc hsvc
  rw [hex, heff] at hr
  have hf : CpuProgram.fetchMem prog (s.setPC F.ret).mem (s.setPC F.ret).pc = none :=
    fetch_ret hF prog hI.2.2.2.2
  have hst : Step prog (s.setPC F.ret) { s.setPC F.ret with status := .Halted } :=
    Step.halt_unmapped hI.1 hf
  have hr2 : Run prog (s.setPC F.ret) { s.setPC F.ret with status := .Halted } [.pc F.ret] := by
    refine Run.single hst (fun s'' h => ?_) ?_
    · cases h with
      | exec _ hf' _ => rw [hf] at hf'; cases hf'
      | exec_svc _ hf' _ => rw [hf] at hf'; cases hf'
      | halt_unmapped _ _ => rfl
    · simp only [stepEffects, hf]
      rfl
  exact ⟨_, hr.trans hr2, rfl, rfl, rfl⟩

end A64.Proof
