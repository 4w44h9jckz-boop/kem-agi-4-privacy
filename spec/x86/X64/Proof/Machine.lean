import X64.Proof.Mem

/-!
# What each instruction the emitter uses does in the model

One lemma per form, on a running state (`s.ms = none`), in the `step ⟨op, len⟩ s` shape: what the
step leaves in `ms`, `rip`, the registers, the memory and, where a later instruction reads them,
the flags. Most follow from the model's own characterization theorems (`X86/Theorems.lean`);
`imul`, `mul`, `div`, the shifts by `cl` and `cmov` have none there, and are read off `step`
here. Then the arithmetic the model does, in the terms of `UInt64`: the low half of a signed
product, the high half of an unsigned one, `div` with a zero high half, and the shift counts.
-/

namespace X64.Proof

open X86 CT

attribute [local simp] Cpu.stopped Cpu.readOperand Cpu.writeOperand Cpu.setReg
  Cpu.setRip Cpu.setFlags Cpu.writeMem Cpu.readMem Cpu.undefBit Oracle.draw
  Cpu.push Cpu.popValue wellFormed2 Operand.isMem

variable {s : Cpu} {len : Nat}

/-! ## Moves -/

theorem e_movRR (h : s.ms = none) (d r : GPR) :
    let t := step ⟨.mov .q (.reg d) (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧ t.regs = s.regs.set d (s.regs.get r) ∧
      t.mem = s.mem ∧ t.flags = s.flags := by
  rw [step_mov_reg_reg _ _ _ h]
  simp [h, Cpu.getReg]

theorem e_movRI (h : s.ms = none) (d : GPR) (v : Val) :
    let t := step ⟨.mov .q (.reg d) (.imm v), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧ t.regs = s.regs.set d v ∧
      t.mem = s.mem := by
  rw [step_mov_reg_imm _ _ _ h]
  simp [h]

theorem e_movRM (h : s.ms = none) (d : GPR) (ea : Ea) (hl : ea.lock = false) :
    let t := step ⟨.mov .q (.reg d) (.mem ea), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (rd64 s.mem (ea.addr s (s.rip + BitVec.ofNat 64 len))) ∧
      t.mem = s.mem ∧ t.flags = s.flags := by
  rw [step_mov_reg_mem _ _ _ h hl]
  simp [h]

theorem e_movMR (h : s.ms = none) (ea : Ea) (r : GPR) (hl : ea.lock = false) :
    let t := step ⟨.mov .q (.mem ea) (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧ t.regs = s.regs ∧
      t.mem = s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get r) := by
  rw [step_mov_mem_reg _ _ _ h hl]
  simp [h, Cpu.getReg]

/-! ## Arithmetic and logic -/

theorem e_add (h : s.ms = none) (d r : GPR) :
    let t := step ⟨.bin .add .q (.reg d) (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d + s.regs.get r) ∧ t.mem = s.mem := by
  rw [step_add_reg_reg _ _ _ h]
  simp [h, Cpu.getReg, Flags.addResult]

theorem e_sub (h : s.ms = none) (d r : GPR) :
    let t := step ⟨.bin .sub .q (.reg d) (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d - s.regs.get r) ∧ t.mem = s.mem ∧
      t.flags = Flags.sub .q (s.regs.get d) (s.regs.get r) s.flags := by
  rw [step_sub_reg_reg _ _ _ h]
  simp [h, Cpu.getReg, Flags.subResult]

theorem e_and (h : s.ms = none) (d r : GPR) :
    let t := step ⟨.bin .and .q (.reg d) (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d &&& s.regs.get r) ∧ t.mem = s.mem := by
  rw [step_and_reg_reg _ _ _ h]
  simp [h, Cpu.getReg]

theorem e_or (h : s.ms = none) (d r : GPR) :
    let t := step ⟨.bin .or .q (.reg d) (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d ||| s.regs.get r) ∧ t.mem = s.mem := by
  rw [step_or_reg_reg _ _ _ h]
  simp [h, Cpu.getReg]

theorem e_xor (h : s.ms = none) (d r : GPR) :
    let t := step ⟨.bin .xor .q (.reg d) (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d ^^^ s.regs.get r) ∧ t.mem = s.mem := by
  rw [step_xor_reg_reg _ _ _ h]
  simp [h, Cpu.getReg]

theorem e_addI (h : s.ms = none) (d : GPR) (v : Val) :
    let t := step ⟨.bin .add .q (.reg d) (.imm v), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d + v) ∧ t.mem = s.mem := by
  simp [step, h, Cpu.getReg, Flags.addResult]

theorem e_subI (h : s.ms = none) (d : GPR) (v : Val) :
    let t := step ⟨.bin .sub .q (.reg d) (.imm v), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d - v) ∧ t.mem = s.mem := by
  rw [step_sub_reg_imm _ _ _ h]
  simp [h, Cpu.getReg, Flags.subResult]

theorem e_cmpI (h : s.ms = none) (r : GPR) (v : Val) :
    let t := step ⟨.bin .cmp .q (.reg r) (.imm v), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧ t.regs = s.regs ∧ t.mem = s.mem ∧
      t.flags = Flags.sub .q (s.regs.get r) v s.flags := by
  rw [step_cmp_reg_imm _ _ _ h]
  simp [h, Cpu.getReg]

theorem e_cmp (h : s.ms = none) (d r : GPR) :
    let t := step ⟨.bin .cmp .q (.reg d) (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧ t.regs = s.regs ∧ t.mem = s.mem ∧
      t.flags = Flags.sub .q (s.regs.get d) (s.regs.get r) s.flags := by
  rw [step_cmp_reg_reg _ _ _ h]
  simp [h, Cpu.getReg]

theorem e_test (h : s.ms = none) (r : GPR) :
    let t := step ⟨.bin .test .q (.reg r) (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧ t.regs = s.regs ∧ t.mem = s.mem ∧
      Cc.eval .e t.flags = decide (s.regs.get r = 0) := by
  rw [step_test_reg_reg _ _ _ h]
  simp only [h, Cpu.getReg, Value.isZero, cc_e_of_logic]
  simp
  rfl

theorem e_not (h : s.ms = none) (d : GPR) :
    let t := step ⟨.un .not .q (.reg d), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (~~~ s.regs.get d) ∧ t.mem = s.mem := by
  rw [step_not_reg _ _ h]
  simp [h, Cpu.getReg]

theorem e_neg (h : s.ms = none) (d : GPR) :
    let t := step ⟨.un .neg .q (.reg d), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (0 - s.regs.get d) ∧ t.mem = s.mem := by
  rw [step_neg_reg _ _ h]
  simp [h, Cpu.getReg, Flags.subResult]

theorem e_imul (h : s.ms = none) (d r : GPR) :
    let t := step ⟨.imulr .q d (.reg r) none, len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (Value.imulPair .q (s.regs.get d) (s.regs.get r)).1 ∧
      t.mem = s.mem := by
  have : (Size.q != Size.b) = true := by decide
  simp [step, h, Cpu.getReg, imulrEncodable, this]

theorem e_mul (h : s.ms = none) (r : GPR) :
    let t := step ⟨.muldiv .mul .q (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = (s.regs.set .rax (Value.mulPair .q (s.regs.get .rax) (s.regs.get r)).1).set .rdx
        (Value.mulPair .q (s.regs.get .rax) (s.regs.get r)).2 ∧ t.mem = s.mem := by
  simp [step, h, Cpu.getReg, Cpu.setMdPair]

theorem e_div (h : s.ms = none) (r : GPR) {q m : Val}
    (hd : Value.divPairU .q (s.regs.get .rdx) (s.regs.get .rax) (s.regs.get r) = some (q, m)) :
    let t := step ⟨.muldiv .div .q (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = (s.regs.set .rax q).set .rdx m ∧ t.mem = s.mem := by
  simp [step, h, Cpu.getReg, Cpu.setMdPair, Cpu.mdHi, hd]

/-- What a shift by `n` leaves in a 64-bit register. -/
def shiftRes : ShiftKind → Val → Nat → Val
  | .shl, x, n => x <<< n
  | .shr, x, n => x >>> n
  | .sar, x, n => x.sshiftRight n

theorem e_shift (h : s.ms = none) (k : ShiftKind) (d : GPR) :
    let t := step ⟨.shift k .q (.reg d) .cl, len⟩ s
    let n := (s.regs.get .rcx).toNat % 64
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (shiftRes k (s.regs.get d) n) ∧ t.mem = s.mem := by
  have hn : Flags.shiftCount .q (BitVec.setWidth 8 (Value.trunc .b (s.regs.get .rcx))) =
      (s.regs.get .rcx).toNat % 64 := by
    simp [Flags.shiftCount, Value.trunc, Size.mask]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hsar : ∀ (v : Val) (n : Nat), Value.sar .q v n = v.sshiftRight n := by
    intro v n
    have : Value.signExt .q v = v := by simp [Value.signExt, Size.mask]
    simp [Value.sar, this]
  by_cases hz : (s.regs.get .rcx).toNat % 64 = 0 <;>
    cases k <;> simp [step, h, Cpu.getReg, hn, hsar, hz, shiftRes]

theorem e_cmov (h : s.ms = none) (c : Cc) (d r : GPR) :
    let t := step ⟨.cmov c .q d (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (if c.eval s.flags then s.regs.get r else s.regs.get d) ∧
      t.mem = s.mem ∧ t.flags = s.flags := by
  simp [step, h, Cpu.getReg]

/-! ## Branches -/

theorem e_jcc (h : s.ms = none) (c : Cc) (dv : Val)
    (hc : c.eval s.flags = true → canonical (s.rip + BitVec.ofNat 64 len + dv) = true) :
    let t := step ⟨.jcc c dv, len⟩ s
    t.ms = none ∧ t.rip = (if c.eval s.flags then s.rip + BitVec.ofNat 64 len + dv
      else s.rip + BitVec.ofNat 64 len) ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  rw [step_jcc _ _ h hc]
  simp [h]

theorem e_jmp (h : s.ms = none) (dv : Val)
    (hc : canonical (s.rip + BitVec.ofNat 64 len + dv) = true) :
    let t := step ⟨.jmp (.rel dv), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len + dv ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  rw [step_jmp_rel _ h hc]
  simp [h]

theorem e_ud2 (h : s.ms = none) :
    let t := step ⟨.ud2, len⟩ s
    t.ms = some (.byDesign "ud2: #UD is the instruction's meaning") ∧ t.regs = s.regs ∧
      t.mem = s.mem := by
  rw [step_ud2 h]
  simp

/-! ## The prologue and the epilogue -/

theorem e_push (h : s.ms = none) (r : GPR) :
    let t := step ⟨.push .q (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set .rsp (s.regs.get .rsp - 8) ∧
      t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8) (s.regs.get r) := by
  rw [step_push_reg _ _ h]
  simp [h, Cpu.getReg]

theorem e_pop (h : s.ms = none) (r : GPR) (hr : r ≠ .rsp) :
    let t := step ⟨.pop .q (.reg r), len⟩ s
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
      t.regs = (s.regs.set .rsp (s.regs.get .rsp + 8)).set r (rd64 s.mem (s.regs.get .rsp)) ∧
      t.mem = s.mem := by
  rw [step_pop_reg _ _ h (Ne.symm hr)]
  simp [h]

theorem e_ret (h : s.ms = none) (hc : canonical (rd64 s.mem (s.regs.get .rsp)) = true) :
    let t := step ⟨.ret, len⟩ s
    t.ms = none ∧ t.rip = rd64 s.mem (s.regs.get .rsp) ∧
      t.regs = s.regs.set .rsp (s.regs.get .rsp + 8) ∧ t.mem = s.mem := by
  rw [step_ret_taken h hc]
  simp [h]

/-! ## The model's arithmetic at 64 bits -/

theorem sval_emod (x : Val) : Value.sval .q x % 2 ^ 64 = (x.toNat : Int) := by
  have := x.isLt
  simp only [Value.sval, Value.uval, Value.trunc_q, Size.bits_q]
  split <;> omega

theorem imulPair_fst (a b : Val) : (Value.imulPair .q a b).1 = a * b := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.imulPair, Size.bits_q, BitVec.toNat_ofNat, BitVec.toNat_mul]
  have h1 : (((Value.sval .q a * Value.sval .q b) % (2 : Int) ^ (2 * 64)).toNat % 2 ^ 64 : Nat) =
      (((Value.sval .q a * Value.sval .q b) % (2 : Int) ^ (2 * 64)) % 2 ^ 64).toNat := by
    have : 0 ≤ (Value.sval .q a * Value.sval .q b) % (2 : Int) ^ (2 * 64) :=
      Int.emod_nonneg _ (by decide)
    omega
  rw [Nat.mod_mod, h1, Int.emod_emod_of_dvd _ (by decide), Int.mul_emod, sval_emod, sval_emod]
  omega

theorem mulPair_q (a b : Val) :
    Value.mulPair .q a b = (a * b, BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)) := by
  simp only [Value.mulPair, Value.uval, Value.trunc_q, Size.bits_q, Prod.mk.injEq, and_true]
  apply BitVec.eq_of_toNat_eq
  simp

theorem divPairU_q (a b : Val) (hb : b ≠ 0) :
    Value.divPairU .q 0 a b = some (a / b, a % b) := by
  have hb' : b.toNat ≠ 0 := fun h => hb (BitVec.eq_of_toNat_eq (by simpa using h))
  have hq : a.toNat / b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
  simp only [Value.divPairU, Value.dividendU, Value.uval, Value.trunc_q, Size.bits_q]
  simp [hb', Nat.not_le.2 hq]
  have := a.isLt
  have : a.toNat % b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp <;> omega

end X64.Proof
