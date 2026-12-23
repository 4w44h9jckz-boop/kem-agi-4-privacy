import Standards.Fips202.Fast
import Fips203x.Basic
import KemImpl.Correct.Keccak
import KemImpl.Correct.SpongeSpec

/-!
# Keccak-f and the padded message

`KemSpec.Keccak` holds the state in 25 lanes of 64 bits; note 000014 holds it in a string of 1600 bits,
and its `Fast` module in 25 lanes indexed by `(x, y)`. `toLanes` and `bitsOf` carry our state to those.
Here Keccak-f[1600] is the note's `KECCAK_p 1600 24` (`bitsOf_keccakF`), and the bytes we absorb,
with the domain byte and pad10*1, are the note's padded bit string (`padded_spec`).
-/

namespace Fips203x
open KemSpec.Keccak (rotl rhoOffsets idx keccakF theta rho pi chi iota roundConstant)
open KemImpl.Correct.Keccak (roundL chiL rhoPiL thetaL colD colC piSrc round_get rounds
  keccakF_eq_rounds rounds_succ)

abbrev NLanes := Standards.Fips202.Fast.Lanes

/-- Our 25 lanes as the note's, lane `(x, y)` at index `x + 5y`. -/
def toLanes (s : KemSpec.Keccak.Lanes) : NLanes := .of fun x y => s[x + 5 * y]!

theorem rotl_eq_rot (w : UInt64) (n : Nat) (h : n < 64) :
    rotl w n = Standards.Fips202.Fast.rot w n.toUInt64 := by
  unfold rotl Standards.Fips202.Fast.rot
  simp only [Nat.mod_eq_of_lt h]
  by_cases h0 : n = 0
  · subst h0
    apply UInt64.toNat_inj.mp
    simp
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h0)]
    congr 2
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_sub]; omega

theorem rhoOffsets_eq : rhoOffsets = #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45,
    15, 21, 8, 18, 2, 61, 56, 14] := by decide +kernel

theorem round_lanes (s : KemSpec.Keccak.Lanes) (rc : UInt64) :
    Standards.Fips202.Fast.Lanes.of (fun x y => roundL rc (fun j => s[j]!) (x + 5 * y)) =
      Standards.Fips202.Fast.round (toLanes s) rc := by
  simp only [Standards.Fips202.Fast.Lanes.of, roundL, chiL, rhoPiL, thetaL, colD, colC, piSrc, idx, rhoOffsets_eq]
  simp only [Standards.Fips202.Fast.round, toLanes, Standards.Fips202.Fast.Lanes.of]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mod, Nat.zero_div, ite_true, ite_false, Nat.succ_ne_zero]
  simp (disch := decide) only [rotl_eq_rot]
  rfl


end Fips203x

namespace Fips203x
open KemSpec.Keccak (rotl rhoOffsets idx keccakF theta rho pi chi iota roundConstant)
open KemImpl.Correct.Keccak (roundL round_get rounds keccakF_eq_rounds rounds_succ)
open Standards.Fips202.Fast in
theorem of_congr (f g : Nat → Nat → UInt64) (h : ∀ x < 5, ∀ y < 5, f x y = g x y) :
    Lanes.of f = Lanes.of g := by
  unfold Lanes.of
  congr 1 <;> apply h <;> decide

theorem toLanes_round (ir : Nat) (s : KemSpec.Keccak.Lanes) :
    toLanes (iota ir (chi (pi (rho (theta s))))) =
      Standards.Fips202.Fast.round (toLanes s) (roundConstant ir) := by
  rw [← round_lanes]
  exact of_congr _ _ fun x hx y hy => round_get ir s _ (by omega)

theorem roundConstant_eq : ∀ i : Fin 24,
    roundConstant i = Standards.Fips202.Fast.constant ((0 : Int) + (i.val : Int)) := by decide +kernel

theorem toLanes_rounds (m : Nat) (s : KemSpec.Keccak.Lanes) :
    toLanes (rounds m s) = (List.range m).foldl
      (fun L i => Standards.Fips202.Fast.round L (roundConstant i)) (toLanes s) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rounds_succ, toLanes_round, ih, List.range_succ, List.foldl_append]; rfl

theorem toLanes_keccakF (s : KemSpec.Keccak.Lanes) :
    toLanes (keccakF s) = Standards.Fips202.Fast.permute 24 (toLanes s) := by
  rw [keccakF_eq_rounds, toLanes_rounds]
  unfold Standards.Fips202.Fast.permute Standards.fromTo
  rw [List.foldl_map]
  simp only [show (23 : Int) + 1 - (24 - (24 : Nat) : Int) = (24 : Nat) from rfl, Int.toNat_natCast]
  apply KemImpl.Correct.Sponge.foldl_congr_mem
  intro i hi L
  rw [List.mem_range] at hi
  unfold Standards.Fips202.Fast.Rnd
  rw [show (24 : Int) - ((24 : Nat) : Int) = 0 from rfl, roundConstant_eq ⟨i, hi⟩]

end Fips203x

namespace Fips203x
open KemSpec.Keccak (keccakF)
open KemImpl.Correct.Sponge (byteAt iterF keccakF_iterF xorPrefix xorPrefix_succ stepX stepX_get
  size_xorPrefix)
open Standards Standards.Fips202

/-- Our state as the note's string of 1600 bits. -/
def bitsOf (s : KemSpec.Keccak.Lanes) : Vector Bool 1600 := (toLanes s).string

theorem getElem_bitsOf (s : KemSpec.Keccak.Lanes) (t : Nat) (ht : t < 1600) :
    (bitsOf s)[t] = (s[t / 64]!).toNat.testBit (t % 64) := by
  rw [bitsOf, Standards.Fips202.Fast.getElem_string _ _ ht, toLanes, Standards.Fips202.Fast.lane_of,
    show t / 64 % 5 + 5 * (t / 64 / 5 % 5) = t / 64 by omega]
  rfl

theorem bitsOf_keccakF (s : KemSpec.Keccak.Lanes) : bitsOf (keccakF s) = KECCAK_p 1600 24 (bitsOf s) := by
  rw [bitsOf, toLanes_keccakF, Standards.Fips202.Fast.string_permute]; rfl

theorem repeat_shift {α : Type} (f : α → α) (n : Nat) (a : α) : Nat.repeat f n (f a) = Nat.repeat f (n + 1) a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih]

theorem bitsOf_iterF (t : Nat) (s : KemSpec.Keccak.Lanes) :
    bitsOf (iterF t s) = Nat.repeat (KECCAK_p 1600 24) t (bitsOf s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [iterF, ih, bitsOf_keccakF, repeat_shift]

theorem testBit_byteAt (s : KemSpec.Keccak.Lanes) (p j : Nat) (hp : p < 200) (hj : j < 8) :
    (byteAt s p).toNat.testBit j = (bitsOf s)[8 * p + j] := by
  rw [getElem_bitsOf _ _ (by omega), show (8 * p + j) / 64 = p / 8 by omega,
    show (8 * p + j) % 64 = 8 * (p % 8) + j by omega]
  unfold byteAt
  have h1 : (8 * (p % 8)).toUInt64.toNat = 8 * (p % 8) := by simp; omega
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h1,
    Nat.mod_eq_of_lt (show 8 * (p % 8) < 64 by omega)]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj, Nat.add_comm]

theorem testBit_stepX (s : KemSpec.Keccak.Lanes) (hs : s.size = 25) (b : UInt8) (i t : Nat) (hi : i < 200)
    (ht : t < 1600) :
    (bitsOf (stepX s b i))[t] = ((bitsOf s)[t] ^^ (decide (t / 8 = i) && b.toNat.testBit (t % 8))) := by
  rw [getElem_bitsOf _ _ ht, getElem_bitsOf _ _ ht, stepX_get _ _ _ _ (by omega)]
  by_cases hl : t / 64 = i / 8
  · rw [ite_yes hl, hl]
    have h1 : (8 * (i % 8)).toUInt64.toNat = 8 * (i % 8) := by simp; omega
    simp only [UInt64.toNat_xor, Nat.testBit_xor, UInt64.toNat_shiftLeft, h1, UInt8.toNat_toUInt64,
      Nat.mod_eq_of_lt (show 8 * (i % 8) < 64 by omega)]
    congr 1
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    have hb := b.toNat_lt
    by_cases hti : t / 8 = i
    · simp [show t % 64 < 64 by omega, show 8 * (i % 8) ≤ t % 64 by omega, hti,
        show t % 64 - 8 * (i % 8) = t % 8 by omega]
    · simp only [hti, decide_false, Bool.false_and]
      by_cases h2 : 8 * (i % 8) ≤ t % 64
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide)
          (show 8 ≤ t % 64 - 8 * (i % 8) by omega)))]
        simp
      · simp [h2]
  · rw [ite_no hl]
    have : ¬ t / 8 = i := by omega
    simp [this]

theorem testBit_xorPrefix (s : KemSpec.Keccak.Lanes) (hs : s.size = 25) (g : Nat → UInt8) (n t : Nat)
    (hn : n ≤ 200) (ht : t < 1600) :
    (bitsOf (xorPrefix s g n))[t] = ((bitsOf s)[t] ^^ (decide (t < 8 * n) && (g (t / 8)).toNat.testBit (t % 8))) := by
  induction n with
  | zero => simp [xorPrefix]
  | succ n ih =>
    rw [xorPrefix_succ, testBit_stepX _ (by rw [size_xorPrefix, hs]) _ _ _ (by omega) ht, ih (by omega)]
    by_cases h1 : t < 8 * n
    · simp [h1, show t < 8 * (n + 1) by omega, show t / 8 ≠ n by omega]
    · by_cases h2 : t / 8 = n
      · simp [h1, show t < 8 * (n + 1) by omega, h2]
      · simp [h1, h2, show ¬ t < 8 * (n + 1) by omega]

end Fips203x

namespace Fips203x
open KemSpec.Keccak (keccakF)
open KemImpl.Correct.Sponge (padByte absorbA absorbA_succ absorb_eq byteAt iterF sqOut squeeze_eq
  xorPrefix size_xorPrefix)
open Standards Standards.Fips202

/-- The rates of the sponge in bytes: SHA3-512, SHA3-256 and SHAKE256, SHAKE128. -/
def Rate (rate : Nat) : Prop := rate = 72 ∨ rate = 136 ∨ rate = 168

/-- The domain byte `ds` of our padding starts with the bits `sfx` that the note appends to the
message, then the first bit of pad10*1, then zeros. -/
structure Domain (ds : UInt8) (sfx : Bits) : Prop where
  len : sfx.length ≤ 6
  low : ∀ j (hj : j < sfx.length), ds.toNat.testBit j = sfx[j]
  one : ds.toNat.testBit sfx.length = true
  high : ∀ j, sfx.length < j → ds.toNat.testBit j = false

theorem testBit_or80 (ds : UInt8) (j : Nat) :
    (ds ||| 0x80).toNat.testBit j = (ds.toNat.testBit j || decide (j = 7)) := by
  rw [UInt8.toNat_or, Nat.testBit_or]
  congr 1
  rcases Nat.lt_or_ge j 8 with h | h
  · have : ∀ j : Fin 8, (0x80 : UInt8).toNat.testBit j = decide (j.val = 7) := by decide
    exact this ⟨j, h⟩
  · rw [Nat.testBit_lt_two_pow (show (0x80 : UInt8).toNat < 2 ^ j from
      Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h))]
    simp; omega

theorem testBit_80 (j : Nat) : (0x80 : UInt8).toNat.testBit j = decide (j = 7) := by
  have := testBit_or80 0 j
  simpa using this

theorem testBit_byte_high (u : UInt8) (j : Nat) (hj : 8 ≤ j) : u.toNat.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.toNat_lt (Nat.pow_le_pow_right (by decide) hj))

theorem pad10s1_eq (x m : Nat) [NeZero x] :
    pad10s1 x m = true :: (List.replicate (((-(m : Int) - 2) % (x : Int)).toNat) false ++ [true]) := by
  simp [pad10s1, zeros]

/-- The note's padded message, bit by bit, is our padded message. -/
theorem padded_spec (rate : Nat) (hr : Rate rate) (ds : UInt8) (sfx : Bits) (hd : Domain ds sfx)
    (M : ByteArray) :
    have : NeZero (8 * rate) := ⟨by rcases hr with rfl | rfl | rfl <;> decide⟩
    let N := bitsOfBytesLsb (bl M) ++ sfx
    (N ++ pad10s1 (8 * rate) N.length).length = 8 * rate * (M.size / rate + 1) ∧
      ∀ u (hu : u < (N ++ pad10s1 (8 * rate) N.length).length),
        (N ++ pad10s1 (8 * rate) N.length)[u] = (padByte rate ds M (u / 8)).toNat.testBit (u % 8) := by
  intro _ N
  have hs := hd.len
  have hNl : N.length = 8 * M.size + sfx.length := by simp [N]
  rw [pad10s1_eq]
  generalize hj : (((-(N.length : Int) - 2) % ((8 * rate : Nat) : Int)).toNat) = j
  have hq : 1 ≤ rate - M.size % rate := by
    have := Nat.mod_lt M.size (show 0 < rate by rcases hr with rfl | rfl | rfl <;> decide); omega
  have hjv : 8 * M.size + sfx.length + j + 2 = 8 * rate * (M.size / rate + 1) ∧
      8 * M.size + 8 * (rate - M.size % rate) = 8 * rate * (M.size / rate + 1) := by
    rw [hNl] at hj; rcases hr with rfl | rfl | rfl <;> omega
  have hlen : (N ++ true :: (List.replicate j false ++ [true])).length =
      8 * rate * (M.size / rate + 1) := by simp; omega
  refine ⟨hlen, fun u hu => ?_⟩
  rw [hlen] at hu
  have h7 : sfx.length < 7 := by omega
  rw [List.getElem_append]
  split
  · rename_i h1
    rw [hNl] at h1
    simp only [N, List.getElem_append]
    split
    · rename_i h2
      simp only [length_bitsOfBytesLsb, length_bl] at h2
      rw [Fips203.getElem_bitsOfBytesLsb, getElem_bl, getElem_toBitVec _ _ (Nat.mod_lt _ (by decide))]
      unfold padByte
      rw [ite_yes (by omega)]
    · rename_i h2
      simp only [length_bitsOfBytesLsb, length_bl] at h2
      simp only [length_bitsOfBytesLsb, length_bl]
      rw [← hd.low _ (by omega)]
      unfold padByte
      rw [ite_no (by omega), ite_yes (by omega), show u % 8 = u - 8 * M.size by omega]
      split
      · rw [testBit_or80]; simp; omega
      · rfl
  · rename_i h1
    rw [hNl] at h1
    simp only [List.getElem_cons, hNl]
    split
    · -- the first bit of pad10*1, bit `sfx.length` of the domain byte
      unfold padByte
      rw [ite_no (by omega), ite_yes (by omega), show u % 8 = sfx.length by omega]
      split
      · rw [testBit_or80, hd.one]; rfl
      · exact hd.one.symm
    · rw [List.getElem_append]
      split
      · rename_i h3
        simp only [List.length_replicate] at h3
        simp only [List.getElem_replicate]
        unfold padByte
        by_cases hu1 : u / 8 = M.size
        · rw [ite_no (by omega), ite_yes hu1]
          split
          · rw [testBit_or80, hd.high _ (by omega)]
            have : u % 8 ≠ 7 := by omega
            simp [this]
          · rw [hd.high _ (by omega)]
        · rw [ite_no (by omega), ite_no hu1]
          split
          · rw [testBit_80]; have : u % 8 ≠ 7 := by omega
            simp [this]
          · simp
      · rename_i h3
        simp only [List.length_replicate] at h3
        simp only [List.getElem_singleton]
        unfold padByte
        rw [ite_no (by omega)]
        by_cases hq1 : rate - M.size % rate = 1
        · rw [ite_yes (by omega), ite_yes hq1, testBit_or80]
          simp; omega
        · rw [ite_no (by omega), ite_yes (by omega), testBit_80]
          simp; omega

end Fips203x
