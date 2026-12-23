import X64.Proof.Machine
import X64.Proof.Compile

/-!
# Running one instruction of the code

Each `r_` lemma runs the instruction at the head of `CodeAt p a (i :: rest)` from a running
state at `a`, and says what the state after it holds, in the terms of `Machine.lean`. The
branch lemmas take the target from the code: a forward branch over a piece of code lands where
`CodeAt` puts the code after it, and a backward one where it puts the piece it jumps back to.
Then the two effective addresses the code uses: a slot, `[rdi + 8 k]`, and an array word,
`[rdi + 8 r + o]`.
-/

namespace X64.Proof

open X86 CT

variable {p : Program} {a : BitVec 64} {rest : List Instr} {s : Cpu} {len : Nat}

theorem r_movRR {d r : GPR} (hc : CodeAt p a (⟨.mov .q (.reg d) (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get r) ∧ t.mem = s.mem ∧ t.flags = s.flags := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := e_movRR (len := len) hl d r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4, h5⟩

theorem r_movRI {d : GPR} {v : Val} (hc : CodeAt p a (⟨.mov .q (.reg d) (.imm v), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d v ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_movRI (len := len) hl d v
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

theorem r_movRM {d : GPR} {ea : Ea} (hc : CodeAt p a (⟨.mov .q (.reg d) (.mem ea), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) (hlk : ea.lock = false) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (rd64 s.mem (ea.addr s (a + BitVec.ofNat 64 len))) ∧
      t.mem = s.mem ∧ t.flags = s.flags := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := e_movRM (len := len) hl d ea hlk
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, hpc ▸ h3, h4, h5⟩

theorem r_movMR {r : GPR} {ea : Ea} (hc : CodeAt p a (⟨.mov .q (.mem ea) (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) (hlk : ea.lock = false) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧ t.regs = s.regs ∧
      t.mem = s.mem.writeSize .q (ea.addr s (a + BitVec.ofNat 64 len)) (s.regs.get r) := by
  obtain ⟨h1, h2, h3, h4⟩ := e_movMR (len := len) hl ea r hlk
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, hpc ▸ h4⟩

theorem r_add {d r : GPR} (hc : CodeAt p a (⟨.bin .add .q (.reg d) (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d + s.regs.get r) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_add (len := len) hl d r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

theorem r_sub {d r : GPR} (hc : CodeAt p a (⟨.bin .sub .q (.reg d) (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d - s.regs.get r) ∧ t.mem = s.mem ∧
      t.flags = Flags.sub .q (s.regs.get d) (s.regs.get r) s.flags := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := e_sub (len := len) hl d r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4, h5⟩

theorem r_and {d r : GPR} (hc : CodeAt p a (⟨.bin .and .q (.reg d) (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d &&& s.regs.get r) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_and (len := len) hl d r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

theorem r_or {d r : GPR} (hc : CodeAt p a (⟨.bin .or .q (.reg d) (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d ||| s.regs.get r) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_or (len := len) hl d r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

theorem r_xor {d r : GPR} (hc : CodeAt p a (⟨.bin .xor .q (.reg d) (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d ^^^ s.regs.get r) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_xor (len := len) hl d r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

/-- `xor r, r` zeroes `r`. -/
theorem r_zero {r : GPR} (hc : CodeAt p a (⟨.bin .xor .q (.reg r) (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set r 0 ∧ t.mem = s.mem := by
  obtain ⟨t, h0, h1, h2, h3, h4⟩ := r_xor hc hpc hl
  exact ⟨t, h0, h1, h2, by rw [h3, BitVec.xor_self]; rfl, h4⟩

theorem r_addI {d : GPR} {v : Val} (hc : CodeAt p a (⟨.bin .add .q (.reg d) (.imm v), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d + v) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_addI (len := len) hl d v
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

theorem r_subI {d : GPR} {v : Val} (hc : CodeAt p a (⟨.bin .sub .q (.reg d) (.imm v), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d - v) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_subI (len := len) hl d v
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

theorem r_cmpI {r : GPR} {v : Val} (hc : CodeAt p a (⟨.bin .cmp .q (.reg r) (.imm v), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧ t.regs = s.regs ∧
      t.mem = s.mem ∧ t.flags = Flags.sub .q (s.regs.get r) v s.flags := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := e_cmpI (len := len) hl r v
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4, h5⟩

theorem r_cmp {d r : GPR} (hc : CodeAt p a (⟨.bin .cmp .q (.reg d) (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧ t.regs = s.regs ∧
      t.mem = s.mem ∧ t.flags = Flags.sub .q (s.regs.get d) (s.regs.get r) s.flags := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := e_cmp (len := len) hl d r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4, h5⟩

theorem r_test {r : GPR} (hc : CodeAt p a (⟨.bin .test .q (.reg r) (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧ t.regs = s.regs ∧
      t.mem = s.mem ∧ Cc.eval .e t.flags = decide (s.regs.get r = 0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := e_test (len := len) hl r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4, h5⟩

theorem r_not {d : GPR} (hc : CodeAt p a (⟨.un .not .q (.reg d), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (~~~ s.regs.get d) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_not (len := len) hl d
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

theorem r_neg {d : GPR} (hc : CodeAt p a (⟨.un .neg .q (.reg d), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (0 - s.regs.get d) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_neg (len := len) hl d
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

theorem r_imul {d r : GPR} (hc : CodeAt p a (⟨.imulr .q d (.reg r) none, len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (s.regs.get d * s.regs.get r) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_imul (len := len) hl d r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, by rw [h3, imulPair_fst], h4⟩

theorem r_mul {r : GPR} (hc : CodeAt p a (⟨.muldiv .mul .q (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = (s.regs.set .rax (s.regs.get .rax * s.regs.get r)).set .rdx
        (BitVec.ofNat 64 ((s.regs.get .rax).toNat * (s.regs.get r).toNat / 2 ^ 64)) ∧
      t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_mul (len := len) hl r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, by rw [h3, mulPair_q], h4⟩

theorem r_div {r : GPR} (hc : CodeAt p a (⟨.muldiv .div .q (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) (hz : s.regs.get .rdx = 0) (hr : s.regs.get r ≠ 0) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = (s.regs.set .rax (s.regs.get .rax / s.regs.get r)).set .rdx
        (s.regs.get .rax % s.regs.get r) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_div (len := len) hl r (by rw [hz]; exact divPairU_q _ _ hr)
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

theorem r_shift {k : ShiftKind} {d : GPR}
    (hc : CodeAt p a (⟨.shift k .q (.reg d) .cl, len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (shiftRes k (s.regs.get d) ((s.regs.get .rcx).toNat % 64)) ∧
      t.mem = s.mem := by
  obtain ⟨h1, h2, h3, h4⟩ := e_shift (len := len) hl k d
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

theorem r_cmov {c : Cc} {d r : GPR} (hc : CodeAt p a (⟨.cmov c .q d (.reg r), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = a + BitVec.ofNat 64 len ∧
      t.regs = s.regs.set d (if c.eval s.flags then s.regs.get r else s.regs.get d) ∧
      t.mem = s.mem ∧ t.flags = s.flags := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := e_cmov (len := len) hl c d r
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4, h5⟩

theorem r_ud2 (hc : CodeAt p a (⟨.ud2, len⟩ :: rest)) (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = some (.byDesign "ud2: #UD is the instruction's meaning") ∧
      t.mem = s.mem := by
  obtain ⟨h1, -, h3⟩ := e_ud2 (len := len) hl
  exact ⟨_, Steps.one hc hpc hl, h1, h3⟩

/-! ## Branches -/

theorem rel_nat (n : Nat) : rel (n : Int) = BitVec.ofNat 64 n := BitVec.ofInt_natCast 64 n

theorem CodeAt.tail {i : Instr} {is : List Instr} (h : CodeAt p a (i :: is)) :
    CodeAt p (a + BitVec.ofNat 64 i.len) is := h.2.2

/-- A conditional branch over `skip`, to the code after it. -/
theorem r_jcc {c : Cc} {dv : Val} {skip : List Instr} (hdv : dv = BitVec.ofNat 64 (lenL skip))
    (hc : CodeAt p a (⟨.jcc c dv, len⟩ :: skip ++ rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧
      t.rip = (if c.eval s.flags then a + BitVec.ofNat 64 len + BitVec.ofNat 64 (lenL skip)
        else a + BitVec.ofNat 64 len) ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.flags = s.flags := by
  subst hdv
  have hcan : canonical (a + BitVec.ofNat 64 len + BitVec.ofNat 64 (lenL skip)) = true :=
    (CodeAt.right hc.2.2).canon
  obtain ⟨h1, h2, h3, h4⟩ := e_jcc (len := len) hl c (BitVec.ofNat 64 (lenL skip))
    (fun _ => hpc ▸ hcan)
  refine ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4, ?_⟩
  rw [step_jcc _ _ hl (fun _ => hpc ▸ hcan)]

/-- An unconditional branch over `skip`. -/
theorem r_jmp {dv : Val} {skip : List Instr} (hdv : dv = BitVec.ofNat 64 (lenL skip))
    (hc : CodeAt p a (⟨.jmp (.rel dv), len⟩ :: skip ++ rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧
      t.rip = a + BitVec.ofNat 64 len + BitVec.ofNat 64 (lenL skip) ∧ t.regs = s.regs ∧
      t.mem = s.mem := by
  subst hdv
  have hcan : canonical (a + BitVec.ofNat 64 len + BitVec.ofNat 64 (lenL skip)) = true :=
    (CodeAt.right hc.2.2).canon
  obtain ⟨h1, h2, h3, h4⟩ := e_jmp (len := len) hl (BitVec.ofNat 64 (lenL skip)) (hpc ▸ hcan)
  exact ⟨_, Steps.one hc hpc hl, h1, hpc ▸ h2, h3, h4⟩

/-- An unconditional branch back by `n` bytes, to `b`. -/
theorem r_back {n : Nat} {b : BitVec 64} (hb : b + BitVec.ofNat 64 n = a + BitVec.ofNat 64 len)
    (hcb : canonical b = true)
    (hc : CodeAt p a (⟨.jmp (.rel (rel (-(n : Int)))), len⟩ :: rest))
    (hpc : s.rip = a) (hl : s.ms = none) :
    ∃ t, Steps p s t ∧ t.ms = none ∧ t.rip = b ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  have he : a + BitVec.ofNat 64 len + rel (-(n : Int)) = b := by
    rw [← hb, rel, BitVec.ofInt_neg, BitVec.ofInt_natCast]
    bv_omega
  obtain ⟨h1, h2, h3, h4⟩ := e_jmp (len := len) hl (rel (-(n : Int))) (by rw [hpc, he]; exact hcb)
  exact ⟨_, Steps.one hc hpc hl, h1, by rw [h2, hpc, he], h3, h4⟩

/-! ## Addresses -/

theorem addr_blockAt (off : Nat) (s : Cpu) (nr : BitVec 64) :
    (blockAt off).addr s nr = s.regs.get .rdi + BitVec.ofNat 64 off := by
  simp [Ea.addr, Ea.offset, blockAt]

theorem addr_loadAt (off : Nat) (s : Cpu) (nr : BitVec 64) :
    (loadAt (blockAt off)).addr s nr = s.regs.get .rdi + BitVec.ofNat 64 off := by
  simp [Ea.addr, Ea.offset, loadAt, blockAt, Scale.toVal]

theorem addr_arrayAt (o : Nat) (r : GPR) (s : Cpu) (nr : BitVec 64) :
    (arrayAt o r).addr s nr = s.regs.get .rdi + s.regs.get r * 8 + BitVec.ofNat 64 o := by
  simp [Ea.addr, Ea.offset, arrayAt, Scale.toVal]

theorem elem_addr (bb : BitVec 64) (o j : Nat) :
    bb + BitVec.ofNat 64 j * 8 + BitVec.ofNat 64 o = bb + BitVec.ofNat 64 (o + 8 * j) := by
  bv_omega

end X64.Proof
