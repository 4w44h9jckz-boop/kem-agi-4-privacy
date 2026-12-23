import Fips203x.Keccak

/-!
# The sponge

Our absorbing phase is the note's `absorb` (`bitsOf_absorb`), and our sponge on a message, read as bits
least significant first, is the note's `SPONGE` on the message's bits followed by the domain bits
(`sponge_eq`).
-/

namespace Fips203x
open KemSpec.Keccak (keccakF)
open KemImpl.Correct.Sponge (padByte absorbA absorbA_succ absorb_eq byteAt iterF sqOut squeeze_eq
  xorPrefix size_xorPrefix)
open KemImpl.Correct.Keccak (keccakF_eq_rounds rounds_succ)
open Standards Standards.Fips202

theorem size_keccakF (s : KemSpec.Keccak.Lanes) : (keccakF s).size = 25 := by
  rw [keccakF_eq_rounds, show (24 : Nat) = 23 + 1 from rfl, rounds_succ]
  simp [KemSpec.Keccak.iota, KemSpec.Keccak.chi]

theorem size_absorbA (rate : Nat) (ds : UInt8) (M : ByteArray) (k : Nat) :
    (absorbA rate ds M k).size = 25 := by
  cases k with
  | zero => simp [absorbA]
  | succ k => rw [absorbA_succ, size_keccakF]

theorem foldl_finRange_range {σ : Type} (n : Nat) (g : σ → Fin n → σ) (G : σ → Nat → σ)
    (h : ∀ s (i : Fin n), g s i = G s i.val) (s : σ) :
    (List.finRange n).foldl g s = (List.range n).foldl G s := by
  rw [show g = fun s i => G s i.val from funext fun s => funext fun i => h s i, ← List.foldl_map]
  congr 1
  apply List.ext_getElem (by simp) (by simp)

/-- Block `i` of `r` bits of `P`, with `false` past its end. -/
def blockD (r : Nat) (P : Bits) (i : Nat) : Vector Bool r := .ofFn fun t => P.getD (r * i + t.val) false

theorem block_eq (r : Nat) (P : Bits) (i : Fin (P.length / r)) : block r P i = blockD r P i := by
  ext t ht
  have : r * i.val + t < P.length := by
    have := Nat.mul_le_mul_left r i.isLt; have := Nat.mul_div_le P.length r
    simp [Nat.mul_succ] at *; omega
  simp [block, blockD, List.getD_eq_getElem?_getD, this]

/-- Our absorbing phase is the note's. -/
theorem bitsOf_absorb (rate : Nat) (hr : Rate rate) (ds : UInt8) (sfx : Bits) (hd : Domain ds sfx)
    (M : ByteArray) (h8 : 8 * rate < 1600) :
    have : NeZero (8 * rate) := ⟨by rcases hr with rfl | rfl | rfl <;> decide⟩
    let N := bitsOfBytesLsb (bl M) ++ sfx
    bitsOf (KemSpec.Keccak.absorb rate ds M) =
      Fips202.absorb (KECCAK_p 1600 24) (8 * rate) h8 (N ++ pad10s1 (8 * rate) N.length) := by
  intro _ N
  have hr0 : 0 < rate := by rcases hr with rfl | rfl | rfl <;> decide
  have hr2 : rate ≤ 200 := by rcases hr with rfl | rfl | rfl <;> decide
  obtain ⟨hlen, hbit⟩ := padded_spec rate hr ds sfx hd M
  generalize hP : N ++ pad10s1 (8 * rate) N.length = P at hlen hbit
  rw [absorb_eq _ _ _ hr0]
  unfold Fips202.absorb
  rw [foldl_finRange_range _ _ (fun S i => KECCAK_p 1600 24
      (S ^^^ (blockD (8 * rate) P i ++ zeros (1600 - 8 * rate)).cast (by omega)))
    (fun S i => by rw [block_eq])]
  rw [hlen, Nat.mul_div_cancel_left _ (by omega)]
  generalize M.size / rate + 1 = k
  induction k with
  | zero =>
    ext t ht
    rw [getElem_bitsOf _ _ ht]
    simp [absorbA, zeros, show t / 64 < 25 by omega]
  | succ k ih =>
    rw [absorbA_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih,
      bitsOf_keccakF]
    apply congrArg
    ext t ht
    rw [testBit_xorPrefix _ (size_absorbA ..) _ _ _ hr2 ht, Standards.getElem_xor, Vector.getElem_cast,
      Vector.getElem_append]
    apply congrArg
    split
    · rename_i h1
      simp only [blockD, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
      rw [decide_eq_true h1, Bool.true_and]
      by_cases h2 : 8 * rate * k + t < P.length
      · rw [List.getElem?_eq_getElem h2, Option.getD_some, hbit _ h2,
          show 8 * rate * k = 8 * (k * rate) by rw [Nat.mul_assoc, Nat.mul_comm rate k]]
        rw [show (8 * (k * rate) + t) / 8 = k * rate + t / 8 by omega, show (8 * (k * rate) + t) % 8 = t % 8 by omega]
      · rw [List.getElem?_eq_none (by omega), Option.getD_none]
        unfold padByte
        rw [hlen] at h2
        have : k * rate + t / 8 ≥ M.size + (rate - M.size % rate) := by
          rcases hr with rfl | rfl | rfl <;> omega
        have := Nat.mod_lt M.size hr0
        rw [ite_no (by omega), ite_no (by omega), ite_no (by omega)]; simp
    · rename_i h1
      simp [h1, zeros]

theorem size_sponge (rate : Nat) (hr : Rate rate) (ds : UInt8) (M : ByteArray) (n : Nat) :
    (KemSpec.Keccak.sponge rate ds M n).size = n := by
  rw [KemSpec.Keccak.sponge, squeeze_eq _ _ _ (by rcases hr with rfl | rfl | rfl <;> decide),
    KemImpl.Correct.Sponge.size_sqOut]

/-- Bit `j` of byte `p` of our sponge is bit `8p + j` of the note's. -/
theorem testBit_sponge (rate : Nat) (hr : Rate rate) (ds : UInt8) (sfx : Bits) (hd : Domain ds sfx)
    (M : ByteArray) (n : Nat) (h : 0 < 8 * rate ∧ 8 * rate < 1600) (p j : Nat) (hp : p < n) (hj : j < 8) :
    ((KemSpec.Keccak.sponge rate ds M n)[p]!).toNat.testBit j =
      (SPONGE (KECCAK_p 1600 24) pad10s1 (8 * rate) (bitsOfBytesLsb (bl M) ++ sfx) (8 * n) h)[8 * p + j]'
        (by omega) := by
  have hr0 : 0 < rate := by omega
  rw [getElem_SPONGE _ _ _ _ _ _ _ (by omega), ← bitsOf_absorb rate hr ds sfx hd M h.2, ← bitsOf_iterF]
  rw [KemSpec.Keccak.sponge, squeeze_eq _ _ _ hr0, bget]
  simp only [KemImpl.Correct.Sponge.sqOut]
  rw [getElem!_pos _ _ (by simpa using hp), Array.getElem_ofFn]
  rw [testBit_byteAt _ _ _ (by rcases hr with rfl | rfl | rfl <;> omega) hj]
  have e1 : (8 * p + j) / (8 * rate) = p / rate := by
    rw [← Nat.div_div_eq_div_mul, show (8 * p + j) / 8 = p by omega]
  have e2 : (8 * p + j) % (8 * rate) = 8 * (p % rate) + j := by
    rcases hr with rfl | rfl | rfl <;> omega
  simp only [e1, e2]

/-- Our sponge is the note's, byte for byte. -/
theorem sponge_eq (rate : Nat) (hr : Rate rate) (ds : UInt8) (sfx : Bits) (hd : Domain ds sfx)
    (M : ByteArray) (n : Nat) (h : 0 < 8 * rate ∧ 8 * rate < 1600) :
    bv (KemSpec.Keccak.sponge rate ds M n) (size_sponge rate hr ds M n) =
      bytesOfBitsLsb (SPONGE (KECCAK_p 1600 24) pad10s1 (8 * rate) (bitsOfBytesLsb (bl M) ++ sfx) (8 * n) h) := by
  ext p hp : 1
  rw [getElem_bv]
  apply byte_ext
  intro j hj
  rw [Fips203.getElem_bytesOfBitsLsb _ _ _ hp hj, testBit_sponge rate hr ds sfx hd M n h p j hp hj]

end Fips203x
