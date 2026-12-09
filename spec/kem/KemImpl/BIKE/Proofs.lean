import KemImpl.BIKE.Decode

/-!
# Proofs about pieces of the BIKE implementation

Statements about two branch-free fragments of the decoder, proved for all inputs (the vectors
test them on a few). `swar_eq` uses `bv_decide`; the other proofs are kernel-only.

* `popcount_eq`: the SWAR sequence of `popcount` counts the ones of a word.
* `thresholdOf_eq`: `thresholdOf` computes the specification's `threshold` (§2.6) for every
  weight below `2^20`, for any parameters whose constants fit in 32 bits. The division by
  `10^8` is a multiply-high by `⌈2^90 / 10^8⌉` and a shift (`div1e8`), and the `max` is a
  masked select (`sel_max`).
-/

namespace KemImpl.BIKE
open CT
open KemSpec.BIKE (Params)

/-- One bit at a time: add the low bit, shift right, `k` times. -/
def popcountGo : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | k + 1, y, acc => popcountGo k (y >>> 1) (acc + (y &&& 1))

/-- The number of ones of a word. -/
def popcountSpec (x : UInt64) : UInt64 := popcountGo 64 x 0

/-- The SWAR sequence of `popcount` on a word. -/
def swar (x : UInt64) : UInt64 :=
  let p1 : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let p2 : UInt64 := (p1 &&& (0x3333333333333333 : UInt64)) +
    ((p1 >>> 2) &&& (0x3333333333333333 : UInt64))
  let p3 : UInt64 := (p2 + (p2 >>> 4)) &&& (0x0F0F0F0F0F0F0F0F : UInt64)
  let p4 : UInt64 := p3 + (p3 >>> 8)
  let p5 : UInt64 := p4 + (p4 >>> 16)
  let p6 : UInt64 := p5 + (p5 >>> 32)
  p6 &&& (0x7F : UInt64)

theorem swar_eq (x : UInt64) : swar x = popcountSpec x := by
  simp only [swar, popcountSpec, popcountGo]
  bv_decide

/-- `popcount pfx x dst` leaves the number of ones of `x` in `dst`. -/
theorem popcount_eq (pfx : String) (x dst : Var) (σ : State) :
    (run (popcount pfx x dst) σ).get dst = popcountSpec (σ.get x) := by
  rw [← swar_eq]
  simp [popcount, swar, block, run, eval, State.get_set, BinOp.apply]

/-- `⌊x·M / 2^90⌋ = ⌊x / 10^8⌋` for every 64-bit `x`, with `M = ⌈2^90 / 10^8⌉`. -/
theorem div1e8 (x : Nat) (hx : x < 2 ^ 64) :
    x * 12379400392853802749 / 2 ^ 90 = x / 10 ^ 8 := by
  omega

private theorem shr63 (z : UInt64) (hz : z.toNat < 2 ^ 63) : z >>> 63 = 0 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have : UInt64.toNat 63 % 64 = 63 := rfl
  rw [this]; simp only [UInt64.toNat_zero]; omega

private theorem shr63_one (z : UInt64) (hz : 2 ^ 63 ≤ z.toNat) : z >>> 63 = 1 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h63 : UInt64.toNat 63 % 64 = 63 := rfl
  have h1 : UInt64.toNat 1 = 1 := rfl
  have := z.toNat_lt
  rw [h63, h1]; omega

/-- The masked select of `thresholdOf` is `max` on words below `2^63`: the top bit of `t - m`
is set exactly when `t < m`. -/
theorem sel_max (t m : UInt64) (ht : t.toNat < 2 ^ 63) (hm : m.toNat < 2 ^ 63) :
    t ^^^ (((0 : UInt64) - ((t - m) >>> 63)) &&& (m ^^^ t)) = if t < m then m else t := by
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    have hs : (t - m) >>> 63 = 1 := by
      apply shr63_one
      rw [UInt64.toNat_sub]
      omega
    rw [hs, UInt64.zero_sub, UInt64.neg_one_and, ← UInt64.xor_assoc, UInt64.xor_comm t m,
      UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    have hs : (t - m) >>> 63 = 0 := by
      apply shr63
      rw [UInt64.toNat_sub]
      omega
    rw [hs, UInt64.sub_self, UInt64.zero_and, UInt64.xor_zero]

/-- `thresholdOf p wt thr` leaves `threshold p S` (§2.6) in `thr`, where `S` is the value of
`wt`, for every `S < 2^20` (syndrome weights are below `r < 2^16`). -/
theorem thresholdOf_eq (p : Params) (wt thr : Var) (σ : State)
    (hA : p.thrA < 2 ^ 32) (hB : p.thrB < 2 ^ 32) (hm : p.thrMin < 2 ^ 32)
    (hS : (σ.get wt).toNat < 2 ^ 20) :
    (run (thresholdOf p wt thr) σ).get thr =
      (KemSpec.BIKE.threshold p (σ.get wt).toNat).toUInt64 := by
  simp only [thresholdOf, block, run, eval, State.get_set, Exp.ofNat_def, c, mulhi, select, ltBit,
    Exp.add_def, Exp.mul_def, Exp.shr_def, Exp.sub_def, Exp.xor_def, Exp.and_def, v_def,
    BinOp.apply]
  simp only [ite_true]
  generalize σ.get wt = S at *
  have hA' : p.thrA.toUInt64.toNat = p.thrA := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have hB' : p.thrB.toUInt64.toNat = p.thrB := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have hm' : p.thrMin.toUInt64.toNat = p.thrMin := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; omega
  have hAS : p.thrA * S.toNat < 2 ^ 52 := by
    have := Nat.mul_lt_mul_of_lt_of_lt hA hS
    omega
  have h1 : (p.thrA.toUInt64 * S + p.thrB.toUInt64).toNat = p.thrA * S.toNat + p.thrB := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, hA', hB']
    rw [Nat.mod_eq_of_lt (a := p.thrA * S.toNat) (by omega)]
    omega
  have hmul : thrMul.toNat = 12379400392853802749 := rfl
  have hy : UInt64.toNat ((Nat.toUInt64 (UInt64.toNat (p.thrA.toUInt64 * S + p.thrB.toUInt64) *
      thrMul.toNat / 2 ^ 64)) >>> (26 : UInt64)) = (p.thrA * S.toNat + p.thrB) / 10 ^ 8 := by
    rw [h1, hmul, UInt64.toNat_shiftRight]
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    have := div1e8 (p.thrA * S.toNat + p.thrB) (by omega)
    have hx : p.thrA * S.toNat + p.thrB < 2 ^ 53 := by omega
    generalize p.thrA * S.toNat + p.thrB = x at *
    have h26 : UInt64.toNat 26 % 64 = 26 := rfl
    rw [h26, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.div_div_eq_div_mul]
    exact this
  have hy63 : UInt64.toNat ((Nat.toUInt64 (UInt64.toNat (p.thrA.toUInt64 * S + p.thrB.toUInt64) *
      thrMul.toNat / 2 ^ 64)) >>> (26 : UInt64)) < 2 ^ 63 := by
    rw [hy]; omega
  have hm63 : p.thrMin.toUInt64.toNat < 2 ^ 63 := by
    rw [hm']; omega
  generalize (Nat.toUInt64 (UInt64.toNat (p.thrA.toUInt64 * S + p.thrB.toUInt64) *
    thrMul.toNat / 2 ^ 64)) >>> (26 : UInt64) = y at *
  rw [sel_max y _ hy63 hm63, KemSpec.BIKE.threshold]
  apply UInt64.toNat.inj
  split
  · rename_i hlt
    rw [UInt64.lt_iff_toNat_lt, hy, hm'] at hlt
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    omega
  · rename_i hlt
    rw [UInt64.lt_iff_toNat_lt, hy, hm'] at hlt
    simp only [Nat.toUInt64, UInt64.toNat_ofNat', hy]
    omega

/-- The three parameter sets satisfy the hypotheses of `thresholdOf_eq`. -/
theorem thresholdOf_params_ok :
    KemSpec.BIKE.all.all (fun p => p.thrA < 2 ^ 32 && p.thrB < 2 ^ 32 && p.thrMin < 2 ^ 32 &&
      p.r < 2 ^ 20) = true := by decide

end KemImpl.BIKE
