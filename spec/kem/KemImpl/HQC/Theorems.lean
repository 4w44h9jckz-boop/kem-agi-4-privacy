import KemImpl.HQC
import Std.Tactic.BVDecide

/-!
# HQC: constant-time theorems and checked building blocks

* Constant time of the nine programs (`keygen`, `encaps`, `decaps` for HQC-1, HQC-3, HQC-5),
  under `LeakModel.std` and also under `LeakModel.mulVar`: the programs contain no
  multiplication of secret values. Encapsulation has no `declassify` and gets `ConstantTime`.
  Key generation and decapsulation declassify the batch flag `dn` of `SampleFixedWeightVect$`
  (see the module `KemImpl.HQC` for why this is harmless), so their statement is the one of
  `ct_sound`: from low-equivalent states the runs have equal traces and low-equivalent final
  states, or traces that agree up to a first declassified value that differs.
* GF(2^8) multiplication: the program `gfMulS` computes the specification's `gfMul` on every
  pair of bytes (`exec_gfMulS`). The word-level circuit is matched to a bit-vector transcription
  of the specification by `bv_decide` (`gfMulW_bv`); the transcription is matched to the
  specification on natural numbers by a proof (`gfMulB_toNat`).
* The reduction of rejection-sampling candidates: `barrettE n` computes `x mod n` for every
  24-bit `x` (`run_barrettE_hqc1` and the others); the division-free identity
  `q·n + r = x, r < n` on words is checked by `bv_decide`, the rest is a proof.
* The Reed–Solomon generator polynomials computed by `rsGenerator` are the ones listed in the
  specification (Section 3.4.2).
-/

namespace KemImpl.HQC
open CT
open KemSpec.HQC (hqc1 hqc3 hqc5 gfMul clmul8 gfReduce gfPoly rsGenerator g1Listed g2Listed
  g3Listed)

/-! ## Constant time -/

/-- The conclusion of `ct_sound`, for programs with `declassify`. -/
def CTUpToDeclass (lk : LeakModel) (p : Policy) (s : Stmt) : Prop :=
  ∀ σ₁ σ₂, LowEq p σ₁ σ₂ → Related p (exec lk s σ₁) (exec lk s σ₂)

theorem hqc1_keygen_ct : CTUpToDeclass .std policyRej (keygen hqc1) :=
  ct_sound .std policyRej (keygen hqc1) (by decide +kernel)
theorem hqc1_encaps_ct : ConstantTime .std policy (encaps hqc1) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem hqc1_decaps_ct : CTUpToDeclass .std policyRej (decaps hqc1) :=
  ct_sound .std policyRej (decaps hqc1) (by decide +kernel)

theorem hqc3_keygen_ct : CTUpToDeclass .std policyRej (keygen hqc3) :=
  ct_sound .std policyRej (keygen hqc3) (by decide +kernel)
theorem hqc3_encaps_ct : ConstantTime .std policy (encaps hqc3) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem hqc3_decaps_ct : CTUpToDeclass .std policyRej (decaps hqc3) :=
  ct_sound .std policyRej (decaps hqc3) (by decide +kernel)

theorem hqc5_keygen_ct : CTUpToDeclass .std policyRej (keygen hqc5) :=
  ct_sound .std policyRej (keygen hqc5) (by decide +kernel)
theorem hqc5_encaps_ct : ConstantTime .std policy (encaps hqc5) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem hqc5_decaps_ct : CTUpToDeclass .std policyRej (decaps hqc5) :=
  ct_sound .std policyRej (decaps hqc5) (by decide +kernel)

/-! The same under `LeakModel.mulVar` (multiplications also leak their operands). -/

theorem hqc1_keygen_ct_mulVar : CTUpToDeclass .mulVar policyRej (keygen hqc1) :=
  ct_sound .mulVar policyRej (keygen hqc1) (by decide +kernel)
theorem hqc1_encaps_ct_mulVar : ConstantTime .mulVar policy (encaps hqc1) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem hqc1_decaps_ct_mulVar : CTUpToDeclass .mulVar policyRej (decaps hqc1) :=
  ct_sound .mulVar policyRej (decaps hqc1) (by decide +kernel)

theorem hqc3_keygen_ct_mulVar : CTUpToDeclass .mulVar policyRej (keygen hqc3) :=
  ct_sound .mulVar policyRej (keygen hqc3) (by decide +kernel)
theorem hqc3_encaps_ct_mulVar : ConstantTime .mulVar policy (encaps hqc3) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem hqc3_decaps_ct_mulVar : CTUpToDeclass .mulVar policyRej (decaps hqc3) :=
  ct_sound .mulVar policyRej (decaps hqc3) (by decide +kernel)

theorem hqc5_keygen_ct_mulVar : CTUpToDeclass .mulVar policyRej (keygen hqc5) :=
  ct_sound .mulVar policyRej (keygen hqc5) (by decide +kernel)
theorem hqc5_encaps_ct_mulVar : ConstantTime .mulVar policy (encaps hqc5) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem hqc5_decaps_ct_mulVar : CTUpToDeclass .mulVar policyRej (decaps hqc5) :=
  ct_sound .mulVar policyRej (decaps hqc5) (by decide +kernel)

/-! ## GF(2^8) multiplication -/

/-- The specification's carry-less product (`clmul8`) on 64-bit vectors. -/
def clmulB (a b : BitVec 64) : BitVec 64 :=
  (List.range 8).foldl (fun p i => if b.getLsbD i then p ^^^ (a <<< i) else p) 0

/-- The specification's reduction (`gfReduce`) on 64-bit vectors. -/
def gfReduceB (p : BitVec 64) : BitVec 64 :=
  (List.range 7).foldl (fun p i =>
    let j := 14 - i
    if p.getLsbD j then p ^^^ (BitVec.ofNat 64 gfPoly <<< (j - 8)) else p) p

theorem foldl_rel {α β : Type} (R : α → β → Prop) (f : α → Nat → α) (g : β → Nat → β)
    (l : List Nat) (x : α) (y : β) (h : R x y)
    (step : ∀ x y i, i ∈ l → R x y → R (f x i) (g y i)) : R (l.foldl f x) (l.foldl g y) := by
  induction l generalizing x y with
  | nil => exact h
  | cons i l ih =>
    exact ih (f x i) (g y i) (step x y i (List.mem_cons_self ..) h)
      (fun x y j hj => step x y j (List.mem_cons_of_mem _ hj))

theorem shl_lt (a i k m : Nat) (ha : a < 2 ^ k) (hi : i ≤ m) : a <<< i < 2 ^ (k + m) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi) (Nat.two_pow_pos _)

theorem clmulB_toNat (a b : Nat) (ha : a < 256) :
    (clmulB (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).toNat = clmul8 a b ∧
      clmul8 a b < 2 ^ 15 := by
  unfold clmulB clmul8
  refine foldl_rel (fun (x : BitVec 64) (n : Nat) => x.toNat = n ∧ n < 2 ^ 15) _ _ _ _ _
    (by simp) ?_
  intro x n i hi ⟨hx, hn⟩
  have hi : i < 8 := List.mem_range.mp hi
  have hs : a <<< i < 2 ^ 15 := shl_lt a i 8 7 ha (by omega)
  have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.getLsbD_ofNat]
  have : decide (i < 64) = true := by simp; omega
  rw [this, Bool.true_and]
  split
  · refine ⟨?_, Nat.xor_lt_two_pow hn hs⟩
    rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, ha', hx,
      Nat.mod_eq_of_lt (by omega)]
  · exact ⟨hx, hn⟩

theorem gfReduceB_toNat (p : BitVec 64) (n : Nat) (hp : p.toNat = n) (hn : n < 2 ^ 15) :
    (gfReduceB p).toNat = gfReduce n := by
  unfold gfReduceB gfReduce
  refine (foldl_rel (fun (x : BitVec 64) (n : Nat) => x.toNat = n ∧ n < 2 ^ 15) _ _ _ _ _
    ⟨hp, hn⟩ ?_).1
  intro x n i hi ⟨hx, hn⟩
  have hi : i < 7 := List.mem_range.mp hi
  have hs : gfPoly <<< (14 - i - 8) < 2 ^ 15 :=
    shl_lt gfPoly (14 - i - 8) 9 6 (by simp [gfPoly]) (by omega)
  simp only [← BitVec.testBit_toNat, hx]
  split
  · refine ⟨?_, Nat.xor_lt_two_pow hn ?_⟩
    · rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hx]
      simp only [gfPoly] at hs ⊢
      rw [Nat.mod_eq_of_lt (by decide : 285 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    · simp only [gfPoly] at hs ⊢; omega
  · exact ⟨hx, hn⟩

/-- The bit-vector transcription agrees with the specification (a proof, no enumeration). -/
theorem gfMulB_toNat (a b : Nat) (ha : a < 256) :
    (gfReduceB (clmulB (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))).toNat = gfMul a b :=
  gfReduceB_toNat _ _ (clmulB_toNat a b ha).1 (clmulB_toNat a b ha).2

theorem u64_ofNat (n : Nat) : UInt64.ofNat n = UInt64.ofBitVec (BitVec.ofNat 64 n) := rfl

/-- The word-level circuit (masks, two folding steps) agrees with the transcription of the
specification (bit-by-bit product, reduction from the top bit down) on all bytes: `bv_decide`. -/
theorem gfMulW_bv (a b : BitVec 64) (ha : a < 256) (hb : b < 256) :
    (gfMulW (UInt64.ofBitVec a) (UInt64.ofBitVec b)).toBitVec = gfReduceB (clmulB a b) := by
  simp only [gfMulW, gfReduceB, clmulB, gfPoly, List.range, List.range.loop, List.foldl,
    u64_ofNat]
  bv_decide (config := { timeout := 120 })

theorem gfMulW_eq (a b : UInt64) (ha : a < 256) (hb : b < 256) :
    gfMulW a b = (gfMul a.toNat b.toNat).toUInt64 := by
  have h := gfMulW_bv a.toBitVec b.toBitVec ha hb
  have h2 := gfMulB_toNat a.toNat b.toNat (by simpa [UInt64.lt_iff_toNat_lt] using ha)
  have e1 : BitVec.ofNat 64 a.toNat = a.toBitVec := by simp
  have e2 : BitVec.ofNat 64 b.toNat = b.toBitVec := by simp
  rw [e1, e2] at h2
  apply UInt64.toNat_inj.mp
  have h3 : (gfMulW a b).toNat = (gfReduceB (clmulB a.toBitVec b.toBitVec)).toNat := by
    rw [← h]; rfl
  rw [h3, h2, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
  rw [← h2]; exact BitVec.isLt _

/-- The program `gfMulS` computes `gfMulW`. -/
theorem run_gfMulS (dst a b : Var) (σ : State) (hb : b ≠ "ga") :
    (run (gfMulS dst (v a) (v b)) σ).get dst = gfMulW (σ.get a) (σ.get b) := by
  simp only [gfMulS, block, run, eval, State.get_set, clmulE, gfFoldE, gfMulW, nat, v_def,
    List.range, List.range.loop, List.foldl, BinOp.apply, Ne.symm hb, ite_true, ite_false,
    Exp.xor_def, Exp.and_def, Exp.sub_def, Exp.shl_def, Exp.shr_def, Exp.ofNat_def]
  simp

/-- The program `gfMulS` computes the specification's GF(2^8) product of two bytes. -/
theorem exec_gfMulS (lk : LeakModel) (dst a b : Var) (σ : State) (hb' : b ≠ "ga")
    (ha : σ.get a < 256) (hb : σ.get b < 256) :
    (exec lk (gfMulS dst (v a) (v b)) σ).1.get dst =
      (gfMul (σ.get a).toNat (σ.get b).toNat).toUInt64 := by
  rw [run_eq, run_gfMulS _ _ _ _ hb', gfMulW_eq _ _ ha hb]

/-! ## Reduction of rejection-sampling candidates

`barrettE n` reduces a 24-bit candidate modulo `n` with one Barrett step (multiplications by
constants done by shifts and additions) and one conditional subtraction. -/

/-- `mulConst` on words. -/
def mulConstW (x : UInt64) (c : Nat) : UInt64 :=
  (List.range (bitLen c)).foldl (fun (acc : UInt64) (i : Nat) =>
    if c.testBit i then acc + (x <<< i.toUInt64) else acc) 0

theorem eval_mulConst (σ : State) (x : Exp) (c : Nat) :
    eval σ (mulConst x c) = mulConstW (eval σ x) c := by
  unfold mulConst mulConstW
  suffices ∀ (l : List Nat) (e : Exp), eval σ (l.foldl (fun (acc : Exp) (i : Nat) =>
      if c.testBit i then acc + (x <<< nat i) else acc) e) =
      l.foldl (fun (acc : UInt64) (i : Nat) =>
        if c.testBit i then acc + (eval σ x <<< i.toUInt64) else acc) (eval σ e) from this _ _
  intro l
  induction l with
  | nil => intro e; rfl
  | cons i l ih =>
    intro e
    simp only [List.foldl_cons]
    rw [ih]
    split <;> rfl

/-- `barrettE` on words. -/
def barrettW (n : Nat) (x : UInt64) : UInt64 :=
  let r := x - mulConstW (mulConstW x (barrettMu n) >>> 32) n
  r - (n.toUInt64 &&& ((0 : UInt64) - ((1 : UInt64) - ((r - n.toUInt64) >>> 63))))

/-- The quotient that goes with `barrettW`. -/
def barrettQ (n : Nat) (x : UInt64) : UInt64 :=
  let q := mulConstW x (barrettMu n) >>> 32
  let r := x - mulConstW q n
  q + ((1 : UInt64) - ((r - n.toUInt64) >>> 63))

theorem run_barrettE (n : Nat) (x r : Var) (σ : State) (hx : x ≠ "rq") :
    (run (barrettE n (v x) r) σ).get r = barrettW n (σ.get x) := by
  simp only [barrettE, block, run, eval, State.get_set, eval_mulConst, nat, v_def,
    BinOp.apply, ltBit, Exp.and_def, Exp.sub_def, Exp.shr_def, Exp.ofNat_def,
    barrettW, Ne.symm hx, ite_true, ite_false]

/-- From a division with remainder on words that does not overflow, the remainder is `x mod n`. -/
theorem barrett_of_bv (n : Nat) (x : UInt64) (hn : n < 2 ^ 32)
    (h : barrettW n x < n.toUInt64 ∧ barrettQ n x < 16777216 ∧
      barrettQ n x * n.toUInt64 + barrettW n x = x) :
    barrettW n x = (x.toNat % n).toUInt64 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hn' : n.toUInt64.toNat = n := by simp [Nat.toUInt64]; omega
  have hc : (16777216 : UInt64).toNat = 16777216 := rfl
  simp only [UInt64.lt_iff_toNat_lt, hn', hc] at h1 h2
  have h3' := congrArg UInt64.toNat h3
  simp only [UInt64.toNat_add, UInt64.toNat_mul, hn'] at h3'
  have hq : (barrettQ n x).toNat * n < 2 ^ 56 := by
    have : (barrettQ n x).toNat * n ≤ 16777216 * n := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [Nat.mod_eq_of_lt (by omega : (barrettQ n x).toNat * n < 2 ^ 64)] at h3'
  rw [Nat.mod_eq_of_lt (by omega)] at h3'
  apply UInt64.toNat_inj.mp
  rw [← h3', Nat.toUInt64, UInt64.toNat_ofNat', Nat.mul_comm, Nat.mul_add_mod,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

/-- `barrettE 17669` divides 24-bit words by `n` with remainder (`bv_decide`). -/
theorem barrett_hqc1_bv (x : UInt64) (hx : x < 16777216) :
    barrettW 17669 x < Nat.toUInt64 17669 ∧ barrettQ 17669 x < 16777216 ∧
      barrettQ 17669 x * Nat.toUInt64 17669 + barrettW 17669 x = x := by
  simp only [barrettW, barrettQ, show barrettMu 17669 = 243079 by decide]
  simp only [mulConstW, show bitLen 243079 = 18 by decide, show bitLen 17669 = 15 by decide]
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.nil_append]
  simp (config := { decide := true }) only [ite_true, ite_false, Nat.toUInt64, u64_ofNat]
  bv_decide (config := { timeout := 120 })

/-- The program `barrettE 17669` reduces 24-bit candidates modulo `n`. -/
theorem run_barrettE_hqc1 (x r : Var) (σ : State) (hx : x ≠ "rq") (h : σ.get x < 16777216) :
    (run (barrettE 17669 (v x) r) σ).get r = ((σ.get x).toNat % 17669).toUInt64 := by
  rw [run_barrettE _ _ _ _ hx]
  exact barrett_of_bv 17669 _ (by decide) (barrett_hqc1_bv _ h)

/-- `barrettE 35851` divides 24-bit words by `n` with remainder (`bv_decide`). -/
theorem barrett_hqc3_bv (x : UInt64) (hx : x < 16777216) :
    barrettW 35851 x < Nat.toUInt64 35851 ∧ barrettQ 35851 x < 16777216 ∧
      barrettQ 35851 x * Nat.toUInt64 35851 + barrettW 35851 x = x := by
  simp only [barrettW, barrettQ, show barrettMu 35851 = 119800 by decide]
  simp only [mulConstW, show bitLen 119800 = 17 by decide, show bitLen 35851 = 16 by decide]
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.nil_append]
  simp (config := { decide := true }) only [ite_true, ite_false, Nat.toUInt64, u64_ofNat]
  bv_decide (config := { timeout := 120 })

/-- The program `barrettE 35851` reduces 24-bit candidates modulo `n`. -/
theorem run_barrettE_hqc3 (x r : Var) (σ : State) (hx : x ≠ "rq") (h : σ.get x < 16777216) :
    (run (barrettE 35851 (v x) r) σ).get r = ((σ.get x).toNat % 35851).toUInt64 := by
  rw [run_barrettE _ _ _ _ hx]
  exact barrett_of_bv 35851 _ (by decide) (barrett_hqc3_bv _ h)

/-- `barrettE 57637` divides 24-bit words by `n` with remainder (`bv_decide`). -/
theorem barrett_hqc5_bv (x : UInt64) (hx : x < 16777216) :
    barrettW 57637 x < Nat.toUInt64 57637 ∧ barrettQ 57637 x < 16777216 ∧
      barrettQ 57637 x * Nat.toUInt64 57637 + barrettW 57637 x = x := by
  simp only [barrettW, barrettQ, show barrettMu 57637 = 74517 by decide]
  simp only [mulConstW, show bitLen 74517 = 17 by decide, show bitLen 57637 = 16 by decide]
  simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.nil_append]
  simp (config := { decide := true }) only [ite_true, ite_false, Nat.toUInt64, u64_ofNat]
  bv_decide (config := { timeout := 120 })

/-- The program `barrettE 57637` reduces 24-bit candidates modulo `n`. -/
theorem run_barrettE_hqc5 (x r : Var) (σ : State) (hx : x ≠ "rq") (h : σ.get x < 16777216) :
    (run (barrettE 57637 (v x) r) σ).get r = ((σ.get x).toNat % 57637).toUInt64 := by
  rw [run_barrettE _ _ _ _ hx]
  exact barrett_of_bv 57637 _ (by decide) (barrett_hqc5_bv _ h)

/-! ## Reed–Solomon generator polynomials (Section 3.4.2) -/

theorem rsGenerator_hqc1 : (rsGenerator 15).toList = g1Listed := by decide +kernel
theorem rsGenerator_hqc3 : (rsGenerator 16).toList = g2Listed := by decide +kernel
theorem rsGenerator_hqc5 : (rsGenerator 29).toList = g3Listed := by decide +kernel

end KemImpl.HQC
