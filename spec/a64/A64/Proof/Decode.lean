import A64.Encode

/-!
# The model's decoder inverts `enc`

`decode_enc` says that every word `enc` produces decodes, under the model's trusted decoder, to
the instruction it encodes. With it, the bytes of the emitted code fetch back as `compile`'s
instructions (`A64.Proof.Frame.WF.of_bytes`).
-/

namespace A64.Proof

open Arm64

theorem ite_neg_eq {α : Type _} {c : Prop} [Decidable c] {t e r : α} (hc : ¬ c) (h : e = r) :
    ite c t e = r := by simp [hc, h]
theorem ite_pos_eq {α : Type _} {c : Prop} [Decidable c] {t e r : α} (hc : c) (h : t = r) :
    ite c t e = r := by simp [hc, h]

macro "steps" : tactic => `(tactic| repeat (first
    | (refine ite_neg_eq ?_ ?_; · bv_decide)
    | (refine ite_pos_eq ?_ ?_; · bv_decide)))

macro "walk" : tactic => `(tactic| (delta decode; dsimp only; steps))

macro "bit " w:ident k:num : tactic => `(tactic| first
  | simp only [show BitVec.getLsbD $w $k = true by bv_decide]
  | simp only [show BitVec.getLsbD $w $k = false by bv_decide])

macro "field2 " w:ident lo:num : tactic => `(tactic| first
  | simp only [show BitVec.extractLsb' $lo 2 $w = 0#2 by bv_decide]
  | simp only [show BitVec.extractLsb' $lo 2 $w = 1#2 by bv_decide]
  | simp only [show BitVec.extractLsb' $lo 2 $w = 2#2 by bv_decide]
  | simp only [show BitVec.extractLsb' $lo 2 $w = 3#2 by bv_decide])

theorem dec_brk {w : BitVec 32} (h : w &&& 0xffe0001f#32 = 0xd4200000#32) :
    decode w = some (.system true (w.extractLsb' 5 16)) := by
  walk; rfl

theorem dec_addSubImm {w : BitVec 32} (op : AddSubOp) (h : w &&& 0xff800000#32 = addSubImmBase op) :
    decode w = some (.addSubImm .W64 op
      (if op.setsFlags then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
      (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  cases op <;> simp only [addSubImmBase] at h <;> walk <;> bit w 31 <;> bit w 30 <;> bit w 29 <;> rfl

theorem dec_moveWide {w : BitVec 32} (op : MoveWideOp) (h : w &&& 0xff800000#32 = moveWideBase op) :
    decode w = some (.moveWide .W64 op (Reg.fromZRBits (w.extractLsb' 0 5)) (w.extractLsb' 5 16)
      ((w.extractLsb' 21 2).toNat * 16)) := by
  cases op <;> simp only [moveWideBase] at h <;> walk <;> bit w 31 <;> field2 w 29 <;> rfl

theorem dec_b {w : BitVec 32} (h : w &&& 0xfc000000#32 = 0x14000000#32) :
    decode w = some (.b ((w.extractLsb' 0 26).signExtend 64 <<< 2)) := by
  walk; rfl

theorem dec_cbz {w : BitVec 32} (h : w &&& 0xfe000000#32 = 0xb4000000#32) :
    decode w = some (.cbz .W64 (w.getLsbD 24) (Reg.fromZRBits (w.extractLsb' 0 5))
      ((w.extractLsb' 5 19).signExtend 64 <<< 2)) := by
  walk; bit w 31; rfl

theorem dec_bCond {w : BitVec 32} (h : w &&& 0xff000010#32 = 0x54000000#32) :
    decode w = some (.bCond (CondCode.ofBits (w.extractLsb' 0 4)) ((w.extractLsb' 5 19).signExtend 64 <<< 2)) := by
  walk; rfl

theorem dec_ret {w : BitVec 32} (h : w &&& 0xfffffc1f#32 = 0xd65f0000#32) :
    decode w = some (.ret (Reg.fromZRBits (w.extractLsb' 5 5))) := by
  walk; field2 w 21; rfl

theorem dec_logicalShift {w : BitVec 32} (op : LogicalOp) (h : w &&& 0xffe00000#32 = logicalBase op) :
    decode w = some (.logicalShift .W64 op (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .LSL
      (w.extractLsb' 10 6).toNat) := by
  cases op <;> simp only [logicalBase] at h <;> walk <;> bit w 31 <;> bit w 21 <;> field2 w 29 <;> field2 w 22 <;> rfl

theorem dec_addSubShift {w : BitVec 32} (op : AddSubOp) (h : w &&& 0xffe00000#32 = addSubBase op) :
    decode w = some (.addSubShift .W64 op (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .LSL
      (w.extractLsb' 10 6).toNat) := by
  cases op <;> simp only [addSubBase] at h <;> walk <;> bit w 31 <;> bit w 30 <;> bit w 29 <;> field2 w 22 <;> rfl

theorem dec_csel {w : BitVec 32} (h : w &&& 0xffe00c00#32 = 0x9a800000#32) :
    decode w = some (.condSelect .W64 .CSEL (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))
      (CondCode.ofBits (w.extractLsb' 12 4))) := by
  walk; bit w 31; bit w 30; bit w 10; rfl

theorem dec_dataProc2 {w : BitVec 32} (op : DataProc2Op)
    (h : w &&& 0xffe0fc00#32 = 0x9ac00000#32 ||| fld (dp2Opcode op) 10) :
    decode w = some (.dataProc2 .W64 op (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))) := by
  have e : w.extractLsb' 10 6 = dp2Opcode op := by simp only [fld] at h; bv_decide
  cases op <;> simp only [dp2Opcode, fld] at h e <;> walk <;> bit w 31 <;> simp only [e] <;> rfl

theorem dec_madd {w : BitVec 32} (h : w &&& 0xffe08000#32 = 0x9b000000#32) :
    decode w = some (.dataProc3 .W64 .MADD (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))
      (Reg.fromZRBits (w.extractLsb' 10 5))) := by
  walk; bit w 31; bit w 15; simp only [show w.extractLsb' 21 3 = 0#3 by bv_decide]; rfl

theorem dec_msub {w : BitVec 32} (h : w &&& 0xffe08000#32 = 0x9b008000#32) :
    decode w = some (.dataProc3 .W64 .MSUB (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5))
      (Reg.fromZRBits (w.extractLsb' 10 5))) := by
  walk; bit w 31; bit w 15; simp only [show w.extractLsb' 21 3 = 0#3 by bv_decide]; rfl

theorem dec_umulh {w : BitVec 32} (h : w &&& 0xffe0fc00#32 = 0x9bc07c00#32) :
    decode w = some (.dataProc3 .W64 .UMULH (Reg.fromZRBits (w.extractLsb' 0 5))
      (Reg.fromZRBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .xzr) := by
  walk; bit w 31; bit w 15; simp only [show w.extractLsb' 21 3 = 6#3 by bv_decide]; steps; rfl

theorem dec_ldrImm {w : BitVec 32} (h : w &&& 0xffc00000#32 = 0xf9400000#32) :
    decode w = some (.ldr .W64 .X64 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5)) ((w.extractLsb' 10 12).setWidth 64 <<< 3))) := by
  walk; field2 w 30; field2 w 22; rfl

theorem dec_strImm {w : BitVec 32} (h : w &&& 0xffc00000#32 = 0xf9000000#32) :
    decode w = some (.str .X64 (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5)) ((w.extractLsb' 10 12).setWidth 64 <<< 3))) := by
  walk; field2 w 30; field2 w 22; rfl

theorem dec_ldrReg {w : BitVec 32} (h : w &&& 0xffe0fc00#32 = 0xf8607800#32) :
    decode w = some (.ldr .W64 .X64 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.RegOffset (Reg.fromSPBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .UXTX 3)) := by
  walk; field2 w 30; field2 w 22; steps; bit w 12; simp only [show w.extractLsb' 13 3 = 3#3 by bv_decide]; rfl

theorem dec_strReg {w : BitVec 32} (h : w &&& 0xffe0fc00#32 = 0xf8207800#32) :
    decode w = some (.str .X64 (Reg.fromZRBits (w.extractLsb' 0 5))
      (.RegOffset (Reg.fromSPBits (w.extractLsb' 5 5)) (Reg.fromZRBits (w.extractLsb' 16 5)) .UXTX 3)) := by
  walk; field2 w 30; field2 w 22; steps; bit w 12; simp only [show w.extractLsb' 13 3 = 3#3 by bv_decide]; rfl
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

theorem branchField_eq {off : BitVec 64} {n : Nat} {f : BitVec n} (h : branchField off n = some f) :
    f.signExtend 64 <<< 2 = off := by
  simp only [branchField] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; assumption
  · simp at h

theorem ofBits_condBits (c : CondCode) : CondCode.ofBits (condBits c) = c := by
  cases c <;> rfl

theorem decode_enc {i : Instr} {w : BitVec 32} (h : enc i = some w) : decode w = some i := by
  unfold enc at h
  split at h
  · -- addSubImm
    rename_i op rd rn imm sh
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, fld] at h
    obtain ⟨d, hd, n, hn, h⟩ := h
    have hb : addSubImmBase op &&& 0x7fffff#32 = 0#32 := by cases op <;> rfl
    rw [dec_addSubImm op (by bv_decide), show w.extractLsb' 0 5 = d by bv_decide,
      show w.extractLsb' 5 5 = n by bv_decide, show w.extractLsb' 10 12 = imm by bv_decide,
      show w.getLsbD 22 = sh by bv_decide, spBits_eq hn]
    unfold addSubImmRd at hd
    split at hd
    · simp only [*, zrBits_eq hd, ite_true]
    · simp only [*, spBits_eq hd, ite_false, Bool.false_eq_true]
  · -- addSubShift
    rename_i op rd rn rm amt
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, n, hn, m, hm, h⟩ := h
    split at h
    · simp only [Option.some.injEq, fld] at h
      have hb : addSubBase op &&& 0x1fffff#32 = 0#32 := by cases op <;> rfl
      rw [dec_addSubShift op (by bv_decide), show w.extractLsb' 0 5 = d by bv_decide,
        show w.extractLsb' 5 5 = n by bv_decide, show w.extractLsb' 16 5 = m by bv_decide,
        show w.extractLsb' 10 6 = BitVec.ofNat 6 amt by bv_decide, zrBits_eq hd, zrBits_eq hn,
        zrBits_eq hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · simp at h
  · -- logicalShift
    rename_i op rd rn rm amt
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, n, hn, m, hm, h⟩ := h
    split at h
    · simp only [Option.some.injEq, fld] at h
      have hb : logicalBase op &&& 0x1fffff#32 = 0#32 := by cases op <;> rfl
      rw [dec_logicalShift op (by bv_decide), show w.extractLsb' 0 5 = d by bv_decide,
        show w.extractLsb' 5 5 = n by bv_decide, show w.extractLsb' 16 5 = m by bv_decide,
        show w.extractLsb' 10 6 = BitVec.ofNat 6 amt by bv_decide, zrBits_eq hd, zrBits_eq hn,
        zrBits_eq hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · simp at h
  · -- dataProc2
    rename_i op rd rn rm
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, n, hn, m, hm, h⟩ := h
    simp only [fld] at h
    rw [dec_dataProc2 op (by simp only [fld]; bv_decide), show w.extractLsb' 0 5 = d by bv_decide,
      show w.extractLsb' 5 5 = n by bv_decide, show w.extractLsb' 16 5 = m by bv_decide,
      zrBits_eq hd, zrBits_eq hn, zrBits_eq hm]
  · -- madd
    rename_i rd rn rm ra
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, fld] at h
    obtain ⟨d, hd, n, hn, m, hm, a, ha, h⟩ := h
    rw [dec_madd (by bv_decide), show w.extractLsb' 0 5 = d by bv_decide,
      show w.extractLsb' 5 5 = n by bv_decide, show w.extractLsb' 16 5 = m by bv_decide,
      show w.extractLsb' 10 5 = a by bv_decide, zrBits_eq hd, zrBits_eq hn, zrBits_eq hm,
      zrBits_eq ha]
  · -- msub
    rename_i rd rn rm ra
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, fld] at h
    obtain ⟨d, hd, n, hn, m, hm, a, ha, h⟩ := h
    rw [dec_msub (by bv_decide), show w.extractLsb' 0 5 = d by bv_decide,
      show w.extractLsb' 5 5 = n by bv_decide, show w.extractLsb' 16 5 = m by bv_decide,
      show w.extractLsb' 10 5 = a by bv_decide, zrBits_eq hd, zrBits_eq hn, zrBits_eq hm,
      zrBits_eq ha]
  · -- umulh
    rename_i rd rn rm
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, fld] at h
    obtain ⟨d, hd, n, hn, m, hm, h⟩ := h
    rw [dec_umulh (by bv_decide), show w.extractLsb' 0 5 = d by bv_decide,
      show w.extractLsb' 5 5 = n by bv_decide, show w.extractLsb' 16 5 = m by bv_decide,
      zrBits_eq hd, zrBits_eq hn, zrBits_eq hm]
  · -- moveWide
    rename_i op rd imm hw
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    split at h
    · rename_i hhw
      simp only [Option.some.injEq, fld] at h
      have hb : moveWideBase op &&& 0x7fffff#32 = 0#32 := by cases op <;> rfl
      rw [dec_moveWide op (by bv_decide), show w.extractLsb' 0 5 = d by bv_decide,
        show w.extractLsb' 5 16 = imm by bv_decide,
        show w.extractLsb' 21 2 = BitVec.ofNat 2 (hw / 16) by bv_decide, zrBits_eq hd,
        BitVec.toNat_ofNat]
      congr 3
      omega
    · simp at h
  · -- csel
    rename_i rd rn rm c
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, fld] at h
    obtain ⟨d, hd, n, hn, m, hm, h⟩ := h
    rw [dec_csel (by bv_decide), show w.extractLsb' 0 5 = d by bv_decide,
      show w.extractLsb' 5 5 = n by bv_decide, show w.extractLsb' 16 5 = m by bv_decide,
      show w.extractLsb' 12 4 = condBits c by bv_decide, zrBits_eq hd, zrBits_eq hn, zrBits_eq hm,
      ofBits_condBits]
  · -- b
    rename_i off
    simp only [Option.map_eq_some_iff, fld] at h
    obtain ⟨f, hf, h⟩ := h
    rw [dec_b (by bv_decide), show w.extractLsb' 0 26 = f by bv_decide, branchField_eq hf]
  · -- bCond
    rename_i c off
    simp only [Option.map_eq_some_iff, fld] at h
    obtain ⟨f, hf, h⟩ := h
    rw [dec_bCond (by bv_decide), show w.extractLsb' 5 19 = f by bv_decide,
      show w.extractLsb' 0 4 = condBits c by bv_decide, branchField_eq hf, ofBits_condBits]
  · -- cbz
    rename_i nz rt off
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, fld] at h
    obtain ⟨t, ht, f, hf, h⟩ := h
    rw [dec_cbz (by cases nz <;> bv_decide), show w.extractLsb' 5 19 = f by cases nz <;> bv_decide,
      show w.extractLsb' 0 5 = t by cases nz <;> bv_decide,
      show w.getLsbD 24 = nz by cases nz <;> bv_decide, branchField_eq hf, zrBits_eq ht]
  · -- ret
    rename_i rn
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, fld] at h
    obtain ⟨n, hn, h⟩ := h
    rw [dec_ret (by bv_decide), show w.extractLsb' 5 5 = n by bv_decide, zrBits_eq hn]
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
        simp only [Option.some.injEq, fld] at h
        rw [dec_ldrImm (by bv_decide), show w.extractLsb' 0 5 = t by bv_decide,
          show w.extractLsb' 5 5 = n by bv_decide,
          show w.extractLsb' 10 12 = off.extractLsb' 3 12 by bv_decide, hoff, zrBits_eq ht,
          spBits_eq hn]
      · simp at h
    · rename_i rn rm
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, fld] at h
      obtain ⟨n, hn, m, hm, h⟩ := h
      rw [dec_ldrReg (by bv_decide), show w.extractLsb' 0 5 = t by bv_decide,
        show w.extractLsb' 5 5 = n by bv_decide, show w.extractLsb' 16 5 = m by bv_decide,
        zrBits_eq ht, spBits_eq hn, zrBits_eq hm]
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
        simp only [Option.some.injEq, fld] at h
        rw [dec_strImm (by bv_decide), show w.extractLsb' 0 5 = t by bv_decide,
          show w.extractLsb' 5 5 = n by bv_decide,
          show w.extractLsb' 10 12 = off.extractLsb' 3 12 by bv_decide, hoff, zrBits_eq ht,
          spBits_eq hn]
      · simp at h
    · rename_i rn rm
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, fld] at h
      obtain ⟨n, hn, m, hm, h⟩ := h
      rw [dec_strReg (by bv_decide), show w.extractLsb' 0 5 = t by bv_decide,
        show w.extractLsb' 5 5 = n by bv_decide, show w.extractLsb' 16 5 = m by bv_decide,
        zrBits_eq ht, spBits_eq hn, zrBits_eq hm]
    · simp at h
  · -- brk
    rename_i imm
    simp only [Option.some.injEq, fld] at h
    rw [dec_brk (by bv_decide), show w.extractLsb' 5 16 = imm by bv_decide]
  · simp at h

end A64.Proof
