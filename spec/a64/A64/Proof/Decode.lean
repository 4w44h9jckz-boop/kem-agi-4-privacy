import A64.Encode

/-!
# The model's decoder inverts `enc`

`decode_enc` says that every word `enc` produces decodes, under the model's trusted decoder, to
the instruction it encodes. With it, the bytes of the emitted code fetch back as `compile`'s
instructions (`A64.Proof.fetch_of_enc`).

The proof has two halves, both by `simp` and checked by the kernel.

- `decode` is a chain of tests `(w &&& mask) == pattern`. For each form `enc` produces there is
  a lemma `Dec.dec_*`: a word whose bits under a mask `M` are `P` (`w &&& M = P`) decodes to the
  instruction read from its fields. Its proof unfolds `decode` and settles each test from the
  known bits (`Dec.known_*`), so `simp` follows the chain down to the right branch.
- A word built by `enc` has its fields at fixed places (`fld`); `Dec.fld_*` and
  `Dec.extract_fld_*` read them back.
-/

namespace A64.Proof

open Arm64

namespace Dec

/-! ## Words with known bits -/

theorem known_and {w M P m : BitVec 32} (h : w &&& M = P) (hm : m &&& M = m) :
    w &&& m = P &&& m := by
  rw [← h, BitVec.and_assoc, BitVec.and_comm M m, hm]

theorem known_beq {w M P m p : BitVec 32} (h : w &&& M = P) (hc : P &&& m ≠ p &&& M) :
    (w &&& m == p) = false := by
  rw [beq_eq_false_iff_ne]
  intro hp
  apply hc
  rw [← h, ← hp, BitVec.and_assoc, BitVec.and_assoc, BitVec.and_comm M m]

theorem known_eq {w M P c : BitVec 32} (h : w &&& M = P) (hc : P ≠ c &&& M) :
    (w == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro hw
  subst hw
  exact hc h.symm

theorem known_getLsbD {w M P : BitVec 32} {k : Nat} (h : w &&& M = P)
    (hk : M.getLsbD k = true) : w.getLsbD k = P.getLsbD k := by
  rw [← h, BitVec.getLsbD_and, hk, Bool.and_true]

theorem known_extract {w M P : BitVec 32} {k n : Nat} (h : w &&& M = P)
    (hk : M.extractLsb' k n = BitVec.allOnes n) : w.extractLsb' k n = P.extractLsb' k n := by
  rw [← h, BitVec.extractLsb'_and, hk, BitVec.and_allOnes]

/-! ## Fields of a word -/

theorem fld_and {n : Nat} (f : BitVec n) (k : Nat) (M : BitVec 32)
    (hM : M.extractLsb' k n = 0#n) : fld f k &&& M = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fld, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero]
  by_cases hik : i < k
  · simp [hik]
  · by_cases hn : i - k < n
    · have := congrArg (fun x => x.getLsbD (i - k)) hM
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hn, decide_true,
        Bool.true_and, show k + (i - k) = i by omega] at this
      simp [this]
    · simp [BitVec.getLsbD_of_ge f (i - k) (by omega)]

theorem fld_and_cover {n : Nat} (f : BitVec n) (k : Nat) (M : BitVec 32)
    (hM : M.extractLsb' k n = BitVec.allOnes n) : fld f k &&& M = fld f k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fld, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hik : i < k
  · simp [hik]
  · by_cases hn : i - k < n
    · have := congrArg (fun x => x.getLsbD (i - k)) hM
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, hn, decide_true,
        Bool.true_and, show k + (i - k) = i by omega] at this
      simp [this]
    · simp [BitVec.getLsbD_of_ge f (i - k) (by omega)]

theorem extract_fld_self {n : Nat} (f : BitVec n) (k : Nat) (hk : k + n ≤ 32) :
    (fld f k).extractLsb' k n = f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fld, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have : i < 32 := by omega
  simp [hi, this, show k + i < 32 by omega, show k + i - k = i by omega,
    show ¬ k + i < k by omega]

theorem extract_fld_out {n m : Nat} (f : BitVec m) (j k : Nat) (h : j + m ≤ k ∨ k + n ≤ j) :
    (fld f j).extractLsb' k n = 0#n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [fld, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_zero]
  by_cases hik : k + i < j
  · simp [hik]
  · simp [BitVec.getLsbD_of_ge f (k + i - j) (by omega)]

theorem getLsbD_fld_ofBool (b : Bool) (k : Nat) (hk : k < 32) :
    (fld (BitVec.ofBool b) k).getLsbD k = b := by
  simp [fld, hk]

theorem getLsbD_fld_out {m : Nat} (f : BitVec m) (j k : Nat) (h : k < j ∨ j + m ≤ k) :
    (fld f j).getLsbD k = false := by
  simp only [fld, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hkj : k < j
  · simp [hkj]
  · simp [BitVec.getLsbD_of_ge f (k - j) (by omega)]

/-- Follows the tests of `decode w` to the branch that the known bits `h : w &&& M = P` select,
and simplifies that branch. -/
local macro "dec_walk " h:ident : tactic => `(tactic| (
  delta decode
  dsimp only
  simp (disch := decide) only [known_and $h, known_beq $h, known_eq $h, known_getLsbD $h,
    known_extract $h, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.false_and,
    Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or,
    Bool.true_or, Bool.or_true, BitVec.reduceAnd, BitVec.reduceBEq, BitVec.reduceBNe,
    BitVec.reduceGetLsb, BitVec.reduceExtractLsb', BitVec.reduceToNat, Nat.reduceBEq,
    Nat.reduceMul, RegWidth.ofBool, AddSubOp.ofBits, LogicalOp.ofBits, ShiftType.ofBits,
    CondSelectOp.ofBits, AddSubOp.setsFlags, mkLoadStoreInst, ExtendType.ofBits]))

/-! ## What `decode` gives for each form `enc` produces -/

theorem dec_brk {w : BitVec 32} (h : w &&& 0xffe0001f#32 = 0xd4200000#32) :
    decode w = some (.system true (w.extractLsb' 5 16)) := by
  dec_walk h

theorem dec_addSubImm {w : BitVec 32} (op : AddSubOp)
    (h : w &&& 0xff800000#32 = addSubImmBase op) :
    decode w = some (.addSubImm .W64 op
      (if op.setsFlags then Reg.fromZRBits (w.extractLsb' 0 5)
        else Reg.fromSPBits (w.extractLsb' 0 5))
      (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  cases op <;> simp only [addSubImmBase] at h <;> dec_walk h

theorem dec_moveWide {w : BitVec 32} (op : MoveWideOp)
    (h : w &&& 0xff800000#32 = moveWideBase op) :
    decode w = some (.moveWide .W64 op (Reg.fromZRBits (w.extractLsb' 0 5)) (w.extractLsb' 5 16)
      ((w.extractLsb' 21 2).toNat * 16)) := by
  cases op <;> simp only [moveWideBase] at h <;> dec_walk h

theorem dec_b {w : BitVec 32} (h : w &&& 0xfc000000#32 = 0x14000000#32) :
    decode w = some (.b ((w.extractLsb' 0 26).signExtend 64 <<< 2)) := by
  dec_walk h

theorem dec_cbz {w : BitVec 32} (h : w &&& 0xfe000000#32 = 0xb4000000#32) :
    decode w = some (.cbz .W64 (w.getLsbD 24) (Reg.fromZRBits (w.extractLsb' 0 5))
      ((w.extractLsb' 5 19).signExtend 64 <<< 2)) := by
  dec_walk h

theorem dec_bCond {w : BitVec 32} (h : w &&& 0xff000010#32 = 0x54000000#32) :
    decode w = some (.bCond (CondCode.ofBits (w.extractLsb' 0 4))
      ((w.extractLsb' 5 19).signExtend 64 <<< 2)) := by
  dec_walk h

theorem dec_ret {w : BitVec 32} (h : w &&& 0xfffffc1f#32 = 0xd65f0000#32) :
    decode w = some (.ret (Reg.fromZRBits (w.extractLsb' 5 5))) := by
  dec_walk h

theorem dec_logicalShift {w : BitVec 32} (op : LogicalOp)
    (h : w &&& 0xffe00000#32 = logicalBase op) :
    decode w = some (.logicalShift .W64 op (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .LSL
      (w.extractLsb' 10 6).toNat) := by
  cases op <;> simp only [logicalBase] at h <;> dec_walk h

theorem dec_addSubShift {w : BitVec 32} (op : AddSubOp)
    (h : w &&& 0xffe00000#32 = addSubBase op) :
    decode w = some (.addSubShift .W64 op (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .LSL
      (w.extractLsb' 10 6).toNat) := by
  cases op <;> simp only [addSubBase] at h <;> dec_walk h

theorem dec_csel {w : BitVec 32} (h : w &&& 0xffe00c00#32 = 0x9a800000#32) :
    decode w = some (.condSelect .W64 .CSEL (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))
      (CondCode.ofBits (w.extractLsb' 12 4))) := by
  dec_walk h

theorem dec_dataProc2 {w : BitVec 32} (op : DataProc2Op)
    (h : w &&& 0xffe0fc00#32 = 0x9ac00000#32 ||| fld (dp2Opcode op) 10) :
    decode w = some (.dataProc2 .W64 op (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))) := by
  cases op <;>
    simp only [dp2Opcode, fld, BitVec.reduceSetWidth, BitVec.reduceHShiftLeft, BitVec.reduceOr]
      at h <;>
    dec_walk h

theorem dec_madd {w : BitVec 32} (h : w &&& 0xffe08000#32 = 0x9b000000#32) :
    decode w = some (.dataProc3 .W64 .MADD (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))
      (Reg.fromZRBits (w.extractLsb' 10 5))) := by
  dec_walk h

theorem dec_msub {w : BitVec 32} (h : w &&& 0xffe08000#32 = 0x9b008000#32) :
    decode w = some (.dataProc3 .W64 .MSUB (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))
      (Reg.fromZRBits (w.extractLsb' 10 5))) := by
  dec_walk h

theorem dec_umulh {w : BitVec 32} (h : w &&& 0xffe0fc00#32 = 0x9bc07c00#32) :
    decode w = some (.dataProc3 .W64 .UMULH (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .xzr) := by
  dec_walk h

theorem dec_ldrImm {w : BitVec 32} (h : w &&& 0xffc00000#32 = 0xf9400000#32) :
    decode w = some (.ldr .W64 .X64 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
        ((w.extractLsb' 10 12).setWidth 64 <<< 3))) := by
  dec_walk h

theorem dec_strImm {w : BitVec 32} (h : w &&& 0xffc00000#32 = 0xf9000000#32) :
    decode w = some (.str .X64 (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
        ((w.extractLsb' 10 12).setWidth 64 <<< 3))) := by
  dec_walk h

theorem dec_ldrReg {w : BitVec 32} (h : w &&& 0xffe0fc00#32 = 0xf8607800#32) :
    decode w = some (.ldr .W64 .X64 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.RegOffset (Reg.fromSPBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))
        .UXTX 3)) := by
  dec_walk h

theorem dec_strReg {w : BitVec 32} (h : w &&& 0xffe0fc00#32 = 0xf8207800#32) :
    decode w = some (.str .X64 (Reg.fromZRBits (w.extractLsb' 0 5))
      (.RegOffset (Reg.fromSPBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))
        .UXTX 3)) := by
  dec_walk h

/-! ## Operands -/

theorem zrBits_eq {r : Reg} {b : BitVec 5} (h : zrBits r = some b) : Reg.fromZRBits b = r := by
  cases r with
  | gpr i =>
    simp only [zrBits] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; simp [Reg.fromZRBits, *]
  | sp => simp [zrBits] at h
  | xzr => simp only [zrBits, Option.some.injEq] at h; subst h; rfl

theorem spBits_eq {r : Reg} {b : BitVec 5} (h : spBits r = some b) : Reg.fromSPBits b = r := by
  cases r with
  | gpr i =>
    simp only [spBits] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; simp [Reg.fromSPBits, *]
  | sp => simp only [spBits, Option.some.injEq] at h; subst h; rfl
  | xzr => simp [spBits] at h

theorem addSubImmRd_eq {op : AddSubOp} {r : Reg} {b : BitVec 5} (h : addSubImmRd op r = some b) :
    (if op.setsFlags then Reg.fromZRBits b else Reg.fromSPBits b) = r := by
  unfold addSubImmRd at h
  split at h
  · rename_i hs; simp [hs, zrBits_eq h]
  · rename_i hs; simp [hs, spBits_eq h]

theorem branchField_eq {off : BitVec 64} {n : Nat} {f : BitVec n}
    (h : branchField off n = some f) : f.signExtend 64 <<< 2 = off := by
  simp only [branchField] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; assumption
  · simp at h

theorem ofBits_condBits (c : CondCode) : CondCode.ofBits (condBits c) = c := by
  cases c <;> rfl

end Dec

open Dec

/-- Reads the fields of a word built with `fld`. -/
local macro "enc_fields" : tactic => `(tactic|
  simp (disch := decide) only [fld_and, fld_and_cover, extract_fld_self, extract_fld_out,
    getLsbD_fld_ofBool, getLsbD_fld_out, BitVec.and_or_distrib_right, BitVec.extractLsb'_or,
    BitVec.getLsbD_or, BitVec.or_zero, BitVec.zero_or, Bool.or_false, Bool.false_or, ↓reduceIte,
    Bool.false_eq_true, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceExtractLsb',
    BitVec.reduceGetLsb, BitVec.isValue, addSubImmBase, addSubBase, logicalBase, moveWideBase])

theorem decode_enc {i : Instr} {w : BitVec 32} (h : enc i = some w) : decode w = some i := by
  unfold enc at h
  split at h
  · -- addSubImm
    rename_i op rd rn imm sh
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, n, hn, rfl⟩ := h
    rw [dec_addSubImm op (by cases op <;> enc_fields)]
    cases op <;> enc_fields <;> rw [addSubImmRd_eq hd, spBits_eq hn]
  · -- addSubShift
    rename_i op rd rn rm amt
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, n, hn, m, hm, h⟩ := h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      rw [dec_addSubShift op (by cases op <;> enc_fields)]
      cases op <;> enc_fields <;>
        rw [zrBits_eq hd, zrBits_eq hn, zrBits_eq hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
    · simp at h
  · -- logicalShift
    rename_i op rd rn rm amt
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, n, hn, m, hm, h⟩ := h
    split at h
    · rename_i ha
      simp only [Option.some.injEq] at h
      subst h
      rw [dec_logicalShift op (by cases op <;> enc_fields)]
      cases op <;> enc_fields <;>
        rw [zrBits_eq hd, zrBits_eq hn, zrBits_eq hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
    · simp at h
  · -- dataProc2
    rename_i op rd rn rm
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, n, hn, m, hm, rfl⟩ := h
    rw [dec_dataProc2 op (by enc_fields)]
    enc_fields
    rw [zrBits_eq hd, zrBits_eq hn, zrBits_eq hm]
  · -- madd
    rename_i rd rn rm ra
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, n, hn, m, hm, a, ha, rfl⟩ := h
    rw [dec_madd (by enc_fields)]
    enc_fields
    rw [zrBits_eq hd, zrBits_eq hn, zrBits_eq hm, zrBits_eq ha]
  · -- msub
    rename_i rd rn rm ra
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, n, hn, m, hm, a, ha, rfl⟩ := h
    rw [dec_msub (by enc_fields)]
    enc_fields
    rw [zrBits_eq hd, zrBits_eq hn, zrBits_eq hm, zrBits_eq ha]
  · -- umulh
    rename_i rd rn rm
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, n, hn, m, hm, rfl⟩ := h
    rw [dec_umulh (by enc_fields)]
    enc_fields
    rw [zrBits_eq hd, zrBits_eq hn, zrBits_eq hm]
  · -- moveWide
    rename_i op rd imm hw
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    split at h
    · rename_i hhw
      simp only [Option.some.injEq] at h
      subst h
      rw [dec_moveWide op (by cases op <;> enc_fields)]
      cases op <;> enc_fields <;>
        rw [zrBits_eq hd, BitVec.toNat_ofNat, show hw / 16 % 2 ^ 2 * 16 = hw by omega]
    · simp at h
  · -- csel
    rename_i rd rn rm c
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, n, hn, m, hm, rfl⟩ := h
    rw [dec_csel (by enc_fields)]
    enc_fields
    rw [zrBits_eq hd, zrBits_eq hn, zrBits_eq hm, ofBits_condBits]
  · -- b
    rename_i off
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f, hf, rfl⟩ := h
    rw [dec_b (by enc_fields)]
    enc_fields
    rw [branchField_eq hf]
  · -- bCond
    rename_i c off
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨f, hf, rfl⟩ := h
    rw [dec_bCond (by enc_fields)]
    enc_fields
    rw [branchField_eq hf, ofBits_condBits]
  · -- cbz
    rename_i nz rt off
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t, ht, f, hf, rfl⟩ := h
    rw [dec_cbz (by cases nz <;> enc_fields)]
    cases nz <;> enc_fields <;> rw [branchField_eq hf, zrBits_eq ht]
  · -- ret
    rename_i rn
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨n, hn, rfl⟩ := h
    rw [dec_ret (by enc_fields)]
    enc_fields
    rw [zrBits_eq hn]
  · -- ldr
    rename_i rt addr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    unfold ldStAddr at h
    split at h
    · rename_i rn off
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨n, hn, h⟩ := h
      split at h
      · rename_i hoff
        simp only [Option.some.injEq] at h
        subst h
        rw [dec_ldrImm (by enc_fields)]
        enc_fields
        rw [hoff, zrBits_eq ht, spBits_eq hn]
      · simp at h
    · rename_i rn rm
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨n, hn, m, hm, rfl⟩ := h
      rw [dec_ldrReg (by enc_fields)]
      enc_fields
      rw [zrBits_eq ht, spBits_eq hn, zrBits_eq hm]
    · simp at h
  · -- str
    rename_i rt addr
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    unfold ldStAddr at h
    split at h
    · rename_i rn off
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨n, hn, h⟩ := h
      split at h
      · rename_i hoff
        simp only [Option.some.injEq] at h
        subst h
        rw [dec_strImm (by enc_fields)]
        enc_fields
        rw [hoff, zrBits_eq ht, spBits_eq hn]
      · simp at h
    · rename_i rn rm
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨n, hn, m, hm, rfl⟩ := h
      rw [dec_strReg (by enc_fields)]
      enc_fields
      rw [zrBits_eq ht, spBits_eq hn, zrBits_eq hm]
    · simp at h
  · -- brk
    rename_i imm
    simp only [Option.some.injEq] at h
    subst h
    rw [dec_brk (by enc_fields)]
    enc_fields
  · simp at h


end A64.Proof
