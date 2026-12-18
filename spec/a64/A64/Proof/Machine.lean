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

theorem Run.trans {prog : Program} {s1 s2 s3 : Arm64.State} {t1 t2 : List Effect}
    (h1 : Run prog s1 s2 t1) (h2 : Run prog s2 s3 t2) : Run prog s1 s3 (t1 ++ t2) := by
  sorry

theorem Run.toStepsTrace {prog : Program} {s1 s2 : Arm64.State} {t : List Effect}
    (h : Run prog s1 s2 t) : StepsTrace prog s1 s2 t := by
  sorry

/-- A run that stops is the only run from its first state that stops. -/
theorem Run.unique {prog : Program} {s s1 s2 : Arm64.State} {t1 t2 : List Effect}
    (h : Run prog s s1 t1) (hs1 : s1.status ≠ .Running) (h' : StepsTrace prog s s2 t2)
    (hs2 : s2.status ≠ .Running) : s2 = s1 ∧ t2 = t1 := by
  sorry

@[simp] theorem readReg64_x (s : Arm64.State) (n : Nat) : s.readReg64 (x n) = R s n := rfl

@[simp] theorem readReg64_xzr (s : Arm64.State) : s.readReg64 .xzr = 0 := by
  sorry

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
      (((s.readReg64 rn).zeroExtend 128 * (s.readReg64 rm).zeroExtend 128 >>> 64).truncate 64)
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

theorem step_alu {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {n : Nat} {v : BitVec 64}
    (halu : Alu s F.C[k] n v) (hn1 : 1 ≤ n) (hn2 : n < 30) :
    ∃ s', Run prog s s' (.pc s.pc :: aluEff s F.C[k]) ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ R s' n = v ∧
      ∀ j, j < 31 → j ≠ n → R s' j = R s j := by
  sorry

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
  sorry

/-- `cmp rn, #imm`. -/
theorem step_cmp_imm {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {rn : Reg}
    {imm : BitVec 12} (hC : F.C[k] = .addSubImm .W64 .SUBS .xzr rn imm false) :
    ∃ s', Run prog s s' [.pc s.pc] ∧ Inv F s' ∧ s'.pc = F.pcAt (k + 1) ∧
      s'.mem = s.mem ∧
      ConditionHolds .CS s'.pstate = decide (imm.toNat ≤ (s.readReg64 rn).toNat) ∧
      ConditionHolds .CC s'.pstate = decide ((s.readReg64 rn).toNat < imm.toNat) ∧
      ∀ j, j < 31 → R s' j = R s j := by
  sorry

theorem step_ldr_slot {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {n slot : Nat}
    (hC : F.C[k] = .ldr .W64 .X64 false (x n) (.Offset (x 0) (BitVec.ofNat 64 (8 * slot))))
    (hslot : slot < F.L.nslots) (hn1 : 1 ≤ n) (hn2 : n < 30) :
    ∃ s', Run prog s s' [.pc s.pc, .memRead (F.slot slot) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      R s' n = s.mem.read64 (F.slot slot) ∧ ∀ j, j < 31 → j ≠ n → R s' j = R s j := by
  sorry

theorem step_str_slot {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {rt : Reg}
    {slot : Nat} (hC : F.C[k] = .str .X64 rt (.Offset (x 0) (BitVec.ofNat 64 (8 * slot))))
    (hslot : slot < F.L.nslots) :
    ∃ s', Run prog s s' [.pc s.pc, .memWrite (F.slot slot) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem.write64 (F.slot slot) (s.readReg64 rt) ∧
      s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  sorry

theorem step_ldr_elem {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {n m o j : Nat}
    (hC : F.C[k] = .ldr .W64 .X64 false (x n) (.RegOffset (x 16) (x m) .UXTX 3))
    (h16 : R s 16 = F.bb + BitVec.ofNat 64 o) (hm : R s m = BitVec.ofNat 64 j)
    (hin : o + 8 * j + 8 ≤ F.L.size) (hn1 : 1 ≤ n) (hn2 : n < 30) :
    ∃ s', Run prog s s' [.pc s.pc, .memRead (F.elem o j) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      R s' n = s.mem.read64 (F.elem o j) ∧ ∀ j', j' < 31 → j' ≠ n → R s' j' = R s j' := by
  sorry

theorem step_str_elem {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {n m o j : Nat}
    (hC : F.C[k] = .str .X64 (x n) (.RegOffset (x 16) (x m) .UXTX 3))
    (h16 : R s 16 = F.bb + BitVec.ofNat 64 o) (hm : R s m = BitVec.ofNat 64 j)
    (hin : o + 8 * j + 8 ≤ F.L.size) :
    ∃ s', Run prog s s' [.pc s.pc, .memWrite (F.elem o j) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem.write64 (F.elem o j) (R s n) ∧
      s'.pstate = s.pstate ∧ ∀ j', j' < 31 → R s' j' = R s j' := by
  sorry

theorem step_b {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {off : BitVec 64} {k' : Nat}
    (hC : F.C[k] = .b off) (hoff : off = BitVec.ofInt 64 (4 * ((k' : Int) - k))) :
    ∃ s', Run prog s s' [.pc s.pc] ∧ Inv F s' ∧ s'.pc = F.pcAt k' ∧ s'.mem = s.mem ∧
      s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  sorry

theorem step_bcond {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {cond : CondCode} {off : BitVec 64}
    {k' : Nat} (hC : F.C[k] = .bCond cond off)
    (hoff : off = BitVec.ofInt 64 (4 * ((k' : Int) - k))) :
    ∃ s', Run prog s s' [.pc s.pc, .branch (ConditionHolds cond s.pstate)] ∧
      Inv F s' ∧
      s'.pc = (if ConditionHolds cond s.pstate then F.pcAt k' else F.pcAt (k + 1)) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  sorry

theorem step_cbz {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) {rt : Reg} {off : BitVec 64}
    {k' : Nat} (hC : F.C[k] = .cbz .W64 false rt off)
    (hoff : off = BitVec.ofInt 64 (4 * ((k' : Int) - k))) :
    ∃ s', Run prog s s' [.pc s.pc, .branch (s.readReg64 rt == 0#64)] ∧ Inv F s' ∧
      s'.pc = (if s.readReg64 rt = 0 then F.pcAt k' else F.pcAt (k + 1)) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  sorry

theorem step_brk {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State} (hI : Inv F s)
    {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k) (hC : F.C[k] = .system true 1#16) :
    ∃ s', Run prog s s' [.pc s.pc, .varTime] ∧ s'.status = .Exited 101#64 := by
  sorry

/-- `ret` to `F.ret`, then the step that finds nothing to fetch there and halts. -/
theorem step_ret_halt {F : Frame} (hF : F.WF) (prog : Program) {s : Arm64.State}
    (hI : Inv F s) {k : Nat} (hk : k < F.C.size) (hpc : s.pc = F.pcAt k)
    (hC : F.C[k] = .ret (x 30)) :
    ∃ s', Run prog s s' [.pc s.pc, .pc F.ret] ∧ s'.status = .Halted ∧
      s'.pc = F.ret ∧ s'.mem = s.mem := by
  sorry

end A64.Proof
