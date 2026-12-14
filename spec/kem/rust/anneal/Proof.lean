-- Proof that kem-ct's helpers ct::ix, ct::ct_div and ct::ct_mod meet Spec.lean
-- under Anneal's MIR semantics (Profile v1). Each body is run symbolically with
-- explicit local-slot lists: structural steps close by rfl, scalar writes go
-- through step_assign, and the two branch conditions are split by case.
module
prelude
public import Expected
import Anneal.MirWp
import Anneal.InitLemmas
import Anneal.MirWp.MarkerCrate

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas Anneal.MirWp.MarkerCrate

theorem step_assign {body : Body} {blk i : Nat} {locals locals1 locals2 : List LocalSlot}
    {bb : BasicBlock} {dst : LocalId} {rv : Rvalue} {dstTy : MirTy} {v : Val}
    {old : Option Val}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks blk = some bb)
    (hSt : Trusted.MirSemantics.getElem? bb.statements i = some (.assign ⟨dst, []⟩ rv))
    (hTy : Trusted.MirSemantics.getElem? body.locals dst = some dstTy)
    (hRv : evalRvalue body.locals locals entryMemory dstTy rv = .ok (v, locals1, entryMemory))
    (hC : checkVal v dstTy = true)
    (hOld : Trusted.MirSemantics.getElem? locals1 dst = some (.immediate old))
    (hSet : setElem? locals1 dst (.immediate (some v)) = some locals2) :
    evalStep (bodyProg body) 0 (mkState blk i locals) = .step (mkState blk (i + 1) locals2) := by
  unfold evalStep
  dsimp only [mkState]
  have hAct : activeFrameBody (bodyProg body)
      { defId := 0, blockIdx := blk, stmtIdx := i, locals := locals } = some body := rfl
  rw [hAct]
  try dsimp only
  rw [hBB]
  try dsimp only
  rw [hSt]
  dsimp only [evalStatement]
  rw [hTy]
  try dsimp only
  rw [hRv]
  dsimp only [writePlace]
  rw [hC]
  try dsimp only
  rw [hOld]
  try dsimp only
  rw [hSet]
  rfl


/-! ## Values -/

theorem toNat_lt (x : UInt64) : x.toNat < Nat.pow 2 64 := x.toBitVec.isLt

theorem bv_toNat (x : UInt64) : (BitVec.ofNat 128 x.toNat).toNat = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans (toNat_lt x) (by decide))

theorem checkVal_u64 (x : UInt64) : checkVal (Spec.u64 x) (.int .i64 false) = true :=
  checkVal_int_iff.mpr ⟨_, rfl, truncateBits_i64_ofNat_lt (toNat_lt x)⟩

theorem checkVal_usz (x : UInt64) : checkVal (Spec.usz x) (.int .isize false) = true :=
  checkVal_int_iff.mpr ⟨_, rfl, truncateBits_i64_ofNat_lt (toNat_lt x)⟩

theorem decode_u64 (x : UInt64) :
    decodeScalar ⟨.i64, false, BitVec.ofNat 128 x.toNat⟩ = Int.ofNat x.toNat := by
  rw [decodeScalar_unsigned, bv_toNat]
  exact congrArg Int.ofNat (Nat.mod_eq_of_lt (toNat_lt x))

/-! ## `ix` (body 0) -/

theorem ix_init (v : Val) :
    initLocalsLoop Captured.body_0 [v] 0 Captured.body_0.locals =
      [.immediate none, .immediate (some v), .dead, .dead, .dead, .dead] := rfl

def maxU64 : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 18446744073709551615⟩

theorem ix_gt_false (i : UInt64) :
    decide (decodeScalar ⟨.i64, false, BitVec.ofNat 128 i.toNat⟩ >
      decodeScalar ⟨.i64, false, BitVec.ofNat 128 18446744073709551615⟩) = false := by
  rw [decode_u64]
  have hMax : decodeScalar ⟨.i64, false, BitVec.ofNat 128 18446744073709551615⟩ =
      Int.ofNat 18446744073709551615 := by decide
  rw [hMax]
  have h : i.toNat < 18446744073709551615 + 1 := toNat_lt i
  apply decide_eq_false
  intro hgt
  exact Nat.not_lt_of_le (Nat.le_of_lt_succ h) ((int_ofNat_lt_iff _ _).mp hgt)

theorem usz_cast (i : UInt64) :
    evalIntToIntCast (Spec.u64 i) (.int .isize false) = .ok (Spec.usz i) := by
  unfold Spec.u64 Spec.usz
  rw [evalIntToIntCast_unsigned, bv_toNat]
  have h1 : Nat.mod i.toNat (intWidthModulus .i64) = i.toNat := nat_mod_eq_of_lt (toNat_lt i)
  rw [h1]
  have h2 : Nat.mod i.toNat (intWidthModulus .isize) = i.toNat := nat_mod_eq_of_lt (toNat_lt i)
  rw [h2]

theorem ix_cast (i : UInt64) :
    evalRvalue Captured.body_0.locals
      [.immediate none, .immediate (some (Spec.u64 i)), .immediate none, .dead, .dead, .immediate (some (Spec.u64 i))]
      entryMemory (.int .isize false) (.cast .intToInt (.move ⟨5, []⟩) (.int .isize false)) =
      .ok (Spec.usz i, [.immediate none, .immediate (some (Spec.u64 i)), .immediate none, .dead, .dead, .immediate none], entryMemory) := by
  have h : evalRvalue Captured.body_0.locals
      [.immediate none, .immediate (some (Spec.u64 i)), .immediate none, .dead, .dead, .immediate (some (Spec.u64 i))]
      entryMemory (.int .isize false) (.cast .intToInt (.move ⟨5, []⟩) (.int .isize false)) =
      (match evalIntToIntCast (Spec.u64 i) (.int .isize false) with
        | .error k => .error k
        | .ok res => .ok (res, [.immediate none, .immediate (some (Spec.u64 i)), .immediate none, .dead, .dead, .immediate none], entryMemory)) := rfl
  rw [h, usz_cast]

theorem ix_exec (i : UInt64) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0 [Spec.u64 i] 0 Captured.body_0.locals))
      (Spec.usz i) := by
  rw [ix_init]
  let v := Spec.u64 i
  let g : Bool := decide (decodeScalar ⟨.i64, false, BitVec.ofNat 128 i.toNat⟩ >
      decodeScalar ⟨.i64, false, BitVec.ofNat 128 18446744073709551615⟩)
  have s0 : evalStep (bodyProg Captured.body_0) 0
      (mkState 0 0 [.immediate none, .immediate (some v), .dead, .dead, .dead, .dead]) =
      .step (mkState 0 1 [.immediate none, .immediate (some v), .immediate none, .dead, .dead, .dead]) := rfl
  have s1 : evalStep (bodyProg Captured.body_0) 0
      (mkState 0 1 [.immediate none, .immediate (some v), .immediate none, .dead, .dead, .dead]) =
      .step (mkState 0 2 [.immediate none, .immediate (some v), .immediate none, .immediate none, .dead, .dead]) := rfl
  have s2 : evalStep (bodyProg Captured.body_0) 0
      (mkState 0 2 [.immediate none, .immediate (some v), .immediate none, .immediate none, .dead, .dead]) =
      .step (mkState 0 3 [.immediate none, .immediate (some v), .immediate none, .immediate (some v), .dead, .dead]) :=
    step_assign rfl rfl rfl rfl (checkVal_u64 i) rfl rfl
  have s3 : evalStep (bodyProg Captured.body_0) 0
      (mkState 0 3 [.immediate none, .immediate (some v), .immediate none, .immediate (some v), .dead, .dead]) =
      .step (mkState 0 4 [.immediate none, .immediate (some v), .immediate none, .immediate (some v), .immediate none, .dead]) := rfl
  have s4 : evalStep (bodyProg Captured.body_0) 0
      (mkState 0 4 [.immediate none, .immediate (some v), .immediate none, .immediate (some v), .immediate none, .dead]) =
      .step (mkState 0 5 [.immediate none, .immediate (some v), .immediate none, .immediate (some v), .immediate (some maxU64), .dead]) := rfl
  have s5 : evalStep (bodyProg Captured.body_0) 0
      (mkState 0 5 [.immediate none, .immediate (some v), .immediate none, .immediate (some v), .immediate (some maxU64), .dead]) =
      .step (mkState 0 6 [.immediate none, .immediate (some v), .immediate (some (.bool g)), .immediate none, .immediate none, .dead]) := rfl
  have hg : g = false := ix_gt_false i
  have sw : evalStep (bodyProg Captured.body_0) 0
      (mkState 0 6 [.immediate none, .immediate (some v), .immediate (some (.bool false)), .immediate none, .immediate none, .dead]) =
      .step (mkState 2 0 [.immediate none, .immediate (some v), .immediate none, .immediate none, .immediate none, .dead]) := rfl
  have b0 : evalStep (bodyProg Captured.body_0) 0
      (mkState 2 0 [.immediate none, .immediate (some v), .immediate none, .immediate none, .immediate none, .dead]) =
      .step (mkState 2 1 [.immediate none, .immediate (some v), .immediate none, .immediate none, .dead, .dead]) := rfl
  have b1 : evalStep (bodyProg Captured.body_0) 0
      (mkState 2 1 [.immediate none, .immediate (some v), .immediate none, .immediate none, .dead, .dead]) =
      .step (mkState 2 2 [.immediate none, .immediate (some v), .immediate none, .dead, .dead, .dead]) := rfl
  have b2 : evalStep (bodyProg Captured.body_0) 0
      (mkState 2 2 [.immediate none, .immediate (some v), .immediate none, .dead, .dead, .dead]) =
      .step (mkState 2 3 [.immediate none, .immediate (some v), .immediate none, .dead, .dead, .immediate none]) := rfl
  have b3 : evalStep (bodyProg Captured.body_0) 0
      (mkState 2 3 [.immediate none, .immediate (some v), .immediate none, .dead, .dead, .immediate none]) =
      .step (mkState 2 4 [.immediate none, .immediate (some v), .immediate none, .dead, .dead, .immediate (some v)]) := 
    step_assign rfl rfl rfl rfl (checkVal_u64 i) rfl rfl
  have b4 : evalStep (bodyProg Captured.body_0) 0
      (mkState 2 4 [.immediate none, .immediate (some v), .immediate none, .dead, .dead, .immediate (some v)]) =
      .step (mkState 2 5 [.immediate (some (Spec.usz i)), .immediate (some v), .immediate none, .dead, .dead, .immediate none]) := 
    step_assign (locals1 := [.immediate none, .immediate (some v), .immediate none, .dead, .dead, .immediate none]) rfl rfl rfl (ix_cast i) (checkVal_usz i) rfl rfl
  have b5 : evalStep (bodyProg Captured.body_0) 0
      (mkState 2 5 [.immediate (some (Spec.usz i)), .immediate (some v), .immediate none, .dead, .dead, .immediate none]) =
      .step (mkState 2 6 [.immediate (some (Spec.usz i)), .immediate (some v), .immediate none, .dead, .dead, .dead]) := rfl
  have b6 : evalStep (bodyProg Captured.body_0) 0
      (mkState 2 6 [.immediate (some (Spec.usz i)), .immediate (some v), .immediate none, .dead, .dead, .dead]) =
      .step (mkState 3 0 [.immediate (some (Spec.usz i)), .immediate (some v), .immediate none, .dead, .dead, .dead]) := rfl
  have c0 : evalStep (bodyProg Captured.body_0) 0
      (mkState 3 0 [.immediate (some (Spec.usz i)), .immediate (some v), .immediate none, .dead, .dead, .dead]) =
      .step (mkState 3 1 [.immediate (some (Spec.usz i)), .immediate (some v), .dead, .dead, .dead, .dead]) := rfl
  have ret : evalStep (bodyProg Captured.body_0) 0
      (mkState 3 1 [.immediate (some (Spec.usz i)), .immediate (some v), .dead, .dead, .dead, .dead]) = .done (.returned ⟨Spec.usz i, ⟨[]⟩⟩) := rfl
  refine .next s0 (.next s1 (.next s2 (.next s3 (.next s4 (.next s5 ?_)))))
  rw [hg]
  exact .next sw (.next b0 (.next b1 (.next b2 (.next b3 (.next b4 (.next b5 (.next b6
    (.next c0 (.ret ret)))))))))




/-! ## Arithmetic values -/

theorem toNat_div (a b : UInt64) : (a / b).toNat = Nat.div a.toNat b.toNat := rfl
theorem toNat_mod (a b : UInt64) : (a % b).toNat = Nat.mod a.toNat b.toNat := rfl

theorem bv_ofNat_toNat (x : BitVec 128) : BitVec.ofNat 128 x.toNat = x :=
  bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt x.isLt)

theorem bvOfInt_ofNat_eq (n : Nat) : bvOfInt 128 (Int.ofNat n) = BitVec.ofNat 128 n :=
  bitVec_eq_of_toNat_eq (bvOfInt_ofNat_toNat 128 n)

theorem u64_of_trunc {bits : BitVec 128} (h : truncateBits .i64 bits = bits) :
    Val.scalar ⟨.i64, false, bits⟩ = Spec.u64 ⟨BitVec.ofNat 64 bits.toNat⟩ := by
  have e1 : Val.scalar ⟨.i64, false, bits⟩ =
      Val.scalar ⟨.i64, false, truncateBits .i64 (BitVec.ofNat 128 bits.toNat)⟩ := by
    rw [bv_ofNat_toNat, h]
  rw [e1, truncateBits_i64_ofNat]
  rfl

theorem int_beq_zero_false {n : Nat} (h : n ≠ 0) : (Int.ofNat n == 0) = false := by
  cases hb : (Int.ofNat n == 0) with
  | false => rfl
  | true => exact absurd (Int.ofNat.inj (eq_of_beq hb)) h

theorem div_eval (a b : UInt64) (hb : b.toNat ≠ 0) :
    evalBinOp .div (Spec.u64 a) (Spec.u64 b) = .ok (Spec.u64 (a / b)) := by
  unfold Spec.u64
  dsimp only [evalBinOp]
  rw [ite_bool_false (b := BinOp.div.isShift) rfl,
      ite_bool_false (b := !(IntWidth.beq IntWidth.i64 IntWidth.i64 && (false == false))) rfl]
  dsimp only [evalArithOp]
  rw [decode_u64, decode_u64]
  rw [ite_bool_false (b := (true && _)) (int_beq_zero_false hb),
      ite_bool_false (b := (false && true && _)) rfl, truncateScalar_unsigned_eq]
  dsimp only
  rw [ite_bool_false (b := (_ && BinOp.div.isUnchecked)) (Bool.and_false _),
      ite_bool_false (b := BinOp.div.isOverflowing) rfl]
  have hq : intTdiv (Int.ofNat a.toNat) (Int.ofNat b.toNat) =
      Int.ofNat (Nat.div a.toNat b.toNat) := rfl
  have hlt : Nat.div a.toNat b.toNat < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (toNat_lt a)
  rw [hq, bvOfInt_ofNat_eq, truncateBits_i64_ofNat_lt hlt, toNat_div]

theorem rem_eval (a b : UInt64) (hb : b.toNat ≠ 0) :
    evalBinOp .rem (Spec.u64 a) (Spec.u64 b) = .ok (Spec.u64 (a % b)) := by
  unfold Spec.u64
  dsimp only [evalBinOp]
  rw [ite_bool_false (b := BinOp.rem.isShift) rfl,
      ite_bool_false (b := !(IntWidth.beq IntWidth.i64 IntWidth.i64 && (false == false))) rfl]
  dsimp only [evalArithOp]
  rw [decode_u64, decode_u64]
  rw [ite_bool_false (b := (true && _)) (int_beq_zero_false hb),
      ite_bool_false (b := (false && true && _)) rfl, truncateScalar_unsigned_eq]
  dsimp only
  rw [ite_bool_false (b := (_ && BinOp.rem.isUnchecked)) (Bool.and_false _),
      ite_bool_false (b := BinOp.rem.isOverflowing) rfl]
  have hq : intTmod (Int.ofNat a.toNat) (Int.ofNat b.toNat) =
      Int.ofNat (Nat.mod a.toNat b.toNat) := rfl
  have hlt : Nat.mod a.toNat b.toNat < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) (toNat_lt a)
  rw [hq, bvOfInt_ofNat_eq, truncateBits_i64_ofNat_lt hlt, toNat_mod]


/-! ## `ct_div` (body 1) and `ct_mod` (body 2) -/

noncomputable def eB (b : UInt64) : Bool :=
  decodeScalar ⟨.i64, false, BitVec.ofNat 128 b.toNat⟩ ==
    decodeScalar ⟨.i64, false, BitVec.ofNat 128 0⟩

theorem dec0 : decodeScalar ⟨.i64, false, BitVec.ofNat 128 0⟩ = Int.ofNat 0 := by decide

theorem eB_true {b : UInt64} (h : eB b = true) : b.toNat = 0 := by
  unfold eB at h
  have h1 := eq_of_beq h
  rw [decode_u64, dec0] at h1
  exact Int.ofNat.inj h1

theorem eB_false {b : UInt64} (h : eB b = false) : b.toNat ≠ 0 := by
  intro hz
  unfold eB at h
  rw [decode_u64, hz, dec0] at h
  exact absurd h (by decide)

theorem div_zero_val (a b : UInt64) (hz : b.toNat = 0) : Spec.u64 (a / b) = Spec.u64 0 := by
  unfold Spec.u64
  rw [toNat_div, hz]
  have h : Nat.div a.toNat 0 = 0 := Nat.div_zero _
  rw [h]
  rfl

theorem mod_zero_val (a b : UInt64) (hz : b.toNat = 0) : Spec.u64 (a % b) = Spec.u64 a := by
  unfold Spec.u64
  rw [toNat_mod, hz]
  have h : Nat.mod a.toNat 0 = a.toNat := Nat.mod_zero _
  rw [h]

theorem div_init (a b : UInt64) :
    initLocalsLoop Captured.body_1 [Spec.u64 a, Spec.u64 b] 0 Captured.body_1.locals =
      [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none] := rfl

theorem div_rv (a b : UInt64) (hb : b.toNat ≠ 0) :
    evalRvalue Captured.body_1.locals [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none] entryMemory (.int .i64 false)
      (.binaryOp .div (.move ⟨5, []⟩) (.move ⟨6, []⟩)) =
      .ok (Spec.u64 (a / b), [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .immediate none, .immediate none], entryMemory) := by
  have h : evalRvalue Captured.body_1.locals [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none] entryMemory (.int .i64 false)
      (.binaryOp .div (.move ⟨5, []⟩) (.move ⟨6, []⟩)) =
      (match evalBinOp .div (Spec.u64 a) (Spec.u64 b) with
        | .error k => .error k
        | .ok res => .ok (res, [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .immediate none, .immediate none], entryMemory)) := rfl
  rw [h, div_eval a b hb]

theorem div_exec (a b : UInt64) :
    Executes Captured.body_1
      (mkState 0 0 (initLocalsLoop Captured.body_1 [Spec.u64 a, Spec.u64 b] 0 Captured.body_1.locals))
      (Spec.u64 (a / b)) := by
  rw [div_init]
  have d0 : evalStep (bodyProg Captured.body_1) 0
      (mkState 0 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none]) =
      .step (mkState 0 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
  have d1 : evalStep (bodyProg Captured.body_1) 0
      (mkState 0 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
      .step (mkState 0 2 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) := rfl
  have d2 : evalStep (bodyProg Captured.body_1) 0
      (mkState 0 2 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) =
      .step (mkState 0 3 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate (some (Spec.u64 b)), .dead, .dead, .immediate none]) := 
    step_assign rfl rfl rfl rfl (checkVal_u64 b) rfl rfl
  have d3 : evalStep (bodyProg Captured.body_1) 0
      (mkState 0 3 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate (some (Spec.u64 b)), .dead, .dead, .immediate none]) =
      .step (mkState 0 4 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate (some (.bool (!(eB b)))), .immediate none, .dead, .dead, .immediate none]) := rfl
  refine .next d0 (.next d1 (.next d2 (.next d3 ?_)))
  cases hE : eB b with
  | true =>
    have hq : Spec.u64 (a / b) = Spec.u64 0 := div_zero_val a b (eB_true hE)
    rw [hq]
    have z0 : evalStep (bodyProg Captured.body_1) 0
        (mkState 0 4 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate (some (.bool (!true))), .immediate none, .dead, .dead, .immediate none]) =
        .step (mkState 3 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) := rfl
    have z1 : evalStep (bodyProg Captured.body_1) 0
        (mkState 3 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) =
        .step (mkState 3 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have z2 : evalStep (bodyProg Captured.body_1) 0
        (mkState 3 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 3 2 [.immediate (some (Spec.u64 0)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have z3 : evalStep (bodyProg Captured.body_1) 0
        (mkState 3 2 [.immediate (some (Spec.u64 0)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 4 0 [.immediate (some (Spec.u64 0)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have z4 : evalStep (bodyProg Captured.body_1) 0
        (mkState 4 0 [.immediate (some (Spec.u64 0)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 4 1 [.immediate (some (Spec.u64 0)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none]) := rfl
    have zr : evalStep (bodyProg Captured.body_1) 0
        (mkState 4 1 [.immediate (some (Spec.u64 0)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none]) = .done (.returned ⟨Spec.u64 0, ⟨[]⟩⟩) := rfl
    exact .next z0 (.next z1 (.next z2 (.next z3 (.next z4 (.ret zr)))))
  | false =>
    have hnz := eB_false hE
    have n0 : evalStep (bodyProg Captured.body_1) 0
        (mkState 0 4 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate (some (.bool (!false))), .immediate none, .dead, .dead, .immediate none]) =
        .step (mkState 1 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) := rfl
    have n1 : evalStep (bodyProg Captured.body_1) 0
        (mkState 1 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) =
        .step (mkState 1 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have n2 : evalStep (bodyProg Captured.body_1) 0
        (mkState 1 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 1 2 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .dead, .immediate none]) := rfl
    have n3 : evalStep (bodyProg Captured.body_1) 0
        (mkState 1 2 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .dead, .immediate none]) =
        .step (mkState 1 3 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .dead, .immediate none]) := 
      step_assign rfl rfl rfl rfl (checkVal_u64 a) rfl rfl
    have n4 : evalStep (bodyProg Captured.body_1) 0
        (mkState 1 3 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .dead, .immediate none]) =
        .step (mkState 1 4 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate none, .immediate none]) := rfl
    have n5 : evalStep (bodyProg Captured.body_1) 0
        (mkState 1 4 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate none, .immediate none]) =
        .step (mkState 1 5 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none]) := 
      step_assign rfl rfl rfl rfl (checkVal_u64 b) rfl rfl
    have n6 : evalStep (bodyProg Captured.body_1) 0
        (mkState 1 5 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none]) =
        .step (mkState 1 6 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate (some (.bool (eB b)))]) := rfl
    rw [hE] at n6
    have m0 : evalStep (bodyProg Captured.body_1) 0
        (mkState 1 6 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate (some (.bool false))]) =
        .step (mkState 2 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none]) := rfl
    have m1 : evalStep (bodyProg Captured.body_1) 0
        (mkState 2 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none]) =
        .step (mkState 2 1 [.immediate (some (Spec.u64 (a / b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .immediate none, .immediate none]) := 
      step_assign (locals1 := [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .immediate none, .immediate none]) rfl rfl rfl (div_rv a b hnz)
        (checkVal_u64 (a / b)) rfl rfl
    have m2 : evalStep (bodyProg Captured.body_1) 0
        (mkState 2 1 [.immediate (some (Spec.u64 (a / b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .immediate none, .immediate none]) =
        .step (mkState 2 2 [.immediate (some (Spec.u64 (a / b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .dead, .immediate none]) := rfl
    have m3 : evalStep (bodyProg Captured.body_1) 0
        (mkState 2 2 [.immediate (some (Spec.u64 (a / b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .dead, .immediate none]) =
        .step (mkState 2 3 [.immediate (some (Spec.u64 (a / b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have m4 : evalStep (bodyProg Captured.body_1) 0
        (mkState 2 3 [.immediate (some (Spec.u64 (a / b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 4 0 [.immediate (some (Spec.u64 (a / b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have m5 : evalStep (bodyProg Captured.body_1) 0
        (mkState 4 0 [.immediate (some (Spec.u64 (a / b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 4 1 [.immediate (some (Spec.u64 (a / b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none]) := rfl
    have mr : evalStep (bodyProg Captured.body_1) 0
        (mkState 4 1 [.immediate (some (Spec.u64 (a / b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none]) = .done (.returned ⟨Spec.u64 (a / b), ⟨[]⟩⟩) := rfl
    exact .next n0 (.next n1 (.next n2 (.next n3 (.next n4 (.next n5 (.next n6
      (.next m0 (.next m1 (.next m2 (.next m3 (.next m4 (.next m5 (.ret mr)))))))))))))


theorem mod_init (a b : UInt64) :
    initLocalsLoop Captured.body_2 [Spec.u64 a, Spec.u64 b] 0 Captured.body_2.locals =
      [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none] := rfl

theorem mod_rv (a b : UInt64) (hb : b.toNat ≠ 0) :
    evalRvalue Captured.body_2.locals [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none] entryMemory (.int .i64 false)
      (.binaryOp .rem (.move ⟨5, []⟩) (.move ⟨6, []⟩)) =
      .ok (Spec.u64 (a % b), [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .immediate none, .immediate none], entryMemory) := by
  have h : evalRvalue Captured.body_2.locals [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none] entryMemory (.int .i64 false)
      (.binaryOp .rem (.move ⟨5, []⟩) (.move ⟨6, []⟩)) =
      (match evalBinOp .rem (Spec.u64 a) (Spec.u64 b) with
        | .error k => .error k
        | .ok res => .ok (res, [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .immediate none, .immediate none], entryMemory)) := rfl
  rw [h, rem_eval a b hb]

theorem mod_exec (a b : UInt64) :
    Executes Captured.body_2
      (mkState 0 0 (initLocalsLoop Captured.body_2 [Spec.u64 a, Spec.u64 b] 0 Captured.body_2.locals))
      (Spec.u64 (a % b)) := by
  rw [mod_init]
  have d0 : evalStep (bodyProg Captured.body_2) 0
      (mkState 0 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none]) =
      .step (mkState 0 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
  have d1 : evalStep (bodyProg Captured.body_2) 0
      (mkState 0 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
      .step (mkState 0 2 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) := rfl
  have d2 : evalStep (bodyProg Captured.body_2) 0
      (mkState 0 2 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) =
      .step (mkState 0 3 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate (some (Spec.u64 b)), .dead, .dead, .immediate none]) := 
    step_assign rfl rfl rfl rfl (checkVal_u64 b) rfl rfl
  have d3 : evalStep (bodyProg Captured.body_2) 0
      (mkState 0 3 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate (some (Spec.u64 b)), .dead, .dead, .immediate none]) =
      .step (mkState 0 4 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate (some (.bool (!(eB b)))), .immediate none, .dead, .dead, .immediate none]) := rfl
  refine .next d0 (.next d1 (.next d2 (.next d3 ?_)))
  cases hE : eB b with
  | true =>
    have hq : Spec.u64 (a % b) = Spec.u64 a := mod_zero_val a b (eB_true hE)
    rw [hq]
    have z0 : evalStep (bodyProg Captured.body_2) 0
        (mkState 0 4 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate (some (.bool (!true))), .immediate none, .dead, .dead, .immediate none]) =
        .step (mkState 3 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) := rfl
    have z1 : evalStep (bodyProg Captured.body_2) 0
        (mkState 3 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) =
        .step (mkState 3 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have z2 : evalStep (bodyProg Captured.body_2) 0
        (mkState 3 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 3 2 [.immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := 
        step_assign rfl rfl rfl rfl (checkVal_u64 a) rfl rfl
    have z3 : evalStep (bodyProg Captured.body_2) 0
        (mkState 3 2 [.immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 4 0 [.immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have z4 : evalStep (bodyProg Captured.body_2) 0
        (mkState 4 0 [.immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 4 1 [.immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none]) := rfl
    have zr : evalStep (bodyProg Captured.body_2) 0
        (mkState 4 1 [.immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none]) = .done (.returned ⟨Spec.u64 a, ⟨[]⟩⟩) := rfl
    exact .next z0 (.next z1 (.next z2 (.next z3 (.next z4 (.ret zr)))))
  | false =>
    have hnz := eB_false hE
    have n0 : evalStep (bodyProg Captured.body_2) 0
        (mkState 0 4 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate (some (.bool (!false))), .immediate none, .dead, .dead, .immediate none]) =
        .step (mkState 1 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) := rfl
    have n1 : evalStep (bodyProg Captured.body_2) 0
        (mkState 1 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .immediate none, .dead, .dead, .immediate none]) =
        .step (mkState 1 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have n2 : evalStep (bodyProg Captured.body_2) 0
        (mkState 1 1 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 1 2 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .dead, .immediate none]) := rfl
    have n3 : evalStep (bodyProg Captured.body_2) 0
        (mkState 1 2 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .dead, .immediate none]) =
        .step (mkState 1 3 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .dead, .immediate none]) := 
      step_assign rfl rfl rfl rfl (checkVal_u64 a) rfl rfl
    have n4 : evalStep (bodyProg Captured.body_2) 0
        (mkState 1 3 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .dead, .immediate none]) =
        .step (mkState 1 4 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate none, .immediate none]) := rfl
    have n5 : evalStep (bodyProg Captured.body_2) 0
        (mkState 1 4 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate none, .immediate none]) =
        .step (mkState 1 5 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none]) := 
      step_assign rfl rfl rfl rfl (checkVal_u64 b) rfl rfl
    have n6 : evalStep (bodyProg Captured.body_2) 0
        (mkState 1 5 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none]) =
        .step (mkState 1 6 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate (some (.bool (eB b)))]) := rfl
    rw [hE] at n6
    have m0 : evalStep (bodyProg Captured.body_2) 0
        (mkState 1 6 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate (some (.bool false))]) =
        .step (mkState 2 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none]) := rfl
    have m1 : evalStep (bodyProg Captured.body_2) 0
        (mkState 2 0 [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none]) =
        .step (mkState 2 1 [.immediate (some (Spec.u64 (a % b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .immediate none, .immediate none]) := 
      step_assign (locals1 := [.immediate none, .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .immediate none, .immediate none]) rfl rfl rfl (mod_rv a b hnz)
        (checkVal_u64 (a % b)) rfl rfl
    have m2 : evalStep (bodyProg Captured.body_2) 0
        (mkState 2 1 [.immediate (some (Spec.u64 (a % b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .immediate none, .immediate none]) =
        .step (mkState 2 2 [.immediate (some (Spec.u64 (a % b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .dead, .immediate none]) := rfl
    have m3 : evalStep (bodyProg Captured.body_2) 0
        (mkState 2 2 [.immediate (some (Spec.u64 (a % b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .immediate none, .dead, .immediate none]) =
        .step (mkState 2 3 [.immediate (some (Spec.u64 (a % b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have m4 : evalStep (bodyProg Captured.body_2) 0
        (mkState 2 3 [.immediate (some (Spec.u64 (a % b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 4 0 [.immediate (some (Spec.u64 (a % b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) := rfl
    have m5 : evalStep (bodyProg Captured.body_2) 0
        (mkState 4 0 [.immediate (some (Spec.u64 (a % b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .immediate none, .dead, .dead, .dead, .immediate none]) =
        .step (mkState 4 1 [.immediate (some (Spec.u64 (a % b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none]) := rfl
    have mr : evalStep (bodyProg Captured.body_2) 0
        (mkState 4 1 [.immediate (some (Spec.u64 (a % b))), .immediate (some (Spec.u64 a)), .immediate (some (Spec.u64 b)), .dead, .dead, .dead, .dead, .immediate none]) = .done (.returned ⟨Spec.u64 (a % b), ⟨[]⟩⟩) := rfl
    exact .next n0 (.next n1 (.next n2 (.next n3 (.next n4 (.next n5 (.next n6
      (.next m0 (.next m1 (.next m2 (.next m3 (.next m4 (.next m5 (.ret mr)))))))))))))



/-! ## Arguments -/

theorem ix_valid (i : UInt64) : ValidEntryArgs Captured.body_0 [Spec.u64 i] := by
  unfold ValidEntryArgs
  change checkArgsMatch [Spec.u64 i] [.int .i64 false] = true
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_u64 i, rfl⟩

theorem valid2 (body : Body) (a b : UInt64)
    (h : checkArgsMatch [Spec.u64 a, Spec.u64 b] [.int .i64 false, .int .i64 false] = true →
      ValidEntryArgs body [Spec.u64 a, Spec.u64 b]) :
    ValidEntryArgs body [Spec.u64 a, Spec.u64 b] := by
  apply h
  rw [checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_u64 a, ?_⟩
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_u64 b, rfl⟩

theorem inv_u64 {v : Val} (hv : checkVal v (.int .i64 false) = true) :
    ∃ i : UInt64, v = Spec.u64 i := by
  rw [checkVal_int_iff] at hv
  let ⟨bits, hvEq, hTrunc⟩ := hv
  subst hvEq
  exact ⟨_, u64_of_trunc hTrunc⟩

theorem inv1 {args : List Val} (valid : checkArgsMatch args [.int .i64 false] = true) :
    ∃ i : UInt64, args = [Spec.u64 i] := by
  rw [checkArgsMatch_cons_iff] at valid
  let ⟨v, rest, hCons, hv, hNil⟩ := valid
  rw [checkArgsMatch_nil_iff] at hNil
  subst hCons
  subst hNil
  let ⟨i, hi⟩ := inv_u64 hv
  exact ⟨i, by rw [hi]⟩

theorem inv2 {args : List Val}
    (valid : checkArgsMatch args [.int .i64 false, .int .i64 false] = true) :
    ∃ a b : UInt64, args = [Spec.u64 a, Spec.u64 b] := by
  rw [checkArgsMatch_cons_iff] at valid
  let ⟨v, rest, hCons, hv, valid2⟩ := valid
  rw [checkArgsMatch_cons_iff] at valid2
  let ⟨w, rest2, hCons2, hw, hNil⟩ := valid2
  rw [checkArgsMatch_nil_iff] at hNil
  subst hCons
  subst hCons2
  subst hNil
  let ⟨a, ha⟩ := inv_u64 hv
  let ⟨b, hb⟩ := inv_u64 hw
  exact ⟨a, b, by rw [ha, hb]⟩

/-! ## The obligation -/

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    cases id with
    | zero =>
      injection found with hEq
      subst hEq
      refine bodyVerified_of_safe rfl rfl (fun args valid _ => ?_)
      unfold ValidEntryArgs at valid
      let ⟨i, hArgs⟩ := inv1 valid
      subst hArgs
      exact executes_safe (ix_exec i)
    | succ id =>
      cases id with
      | zero =>
        injection found with hEq
        subst hEq
        refine bodyVerified_of_safe rfl rfl (fun args valid _ => ?_)
        unfold ValidEntryArgs at valid
        let ⟨a, b, hArgs⟩ := inv2 valid
        subst hArgs
        exact executes_safe (div_exec a b)
      | succ id =>
        cases id with
        | zero =>
          injection found with hEq
          subst hEq
          refine bodyVerified_of_safe rfl rfl (fun args valid _ => ?_)
          unfold ValidEntryArgs at valid
          let ⟨a, b, hArgs⟩ := inv2 valid
          subst hArgs
          exact executes_safe (mod_exec a b)
        | succ id => cases found
  · refine ⟨fun i => ?_, fun a b => ?_, fun a b => ?_⟩
    · have h := total_of_executes (p := Captured.program) (defId := 0) (body := Captured.body_0)
        rfl rfl (ix_valid i) (ix_exec i)
      exact ⟨rfl, h.2.2, h.2.1⟩
    · have h := total_of_executes (p := Captured.program) (defId := 1) (body := Captured.body_1)
        rfl rfl (valid2 _ a b id) (div_exec a b)
      exact ⟨rfl, h.2.2, h.2.1⟩
    · have h := total_of_executes (p := Captured.program) (defId := 2) (body := Captured.body_2)
        rfl rfl (valid2 _ a b id) (mod_exec a b)
      exact ⟨rfl, h.2.2, h.2.1⟩


end Proof
