import KemImpl.Correct.X25519Canon

/-!
# X25519 correctness, part 5: bytes, little-endian sums and the spec's codecs
-/

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

/-- `Σ_{i<n} 2^(8 i) · b i` -/
def D (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => D b n + 2 ^ (8 * n) * b n

theorem D_congr (b c : Nat → Nat) : ∀ n, (∀ i < n, b i = c i) → D b n = D c n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; simp only [D]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem D_lt (b : Nat → Nat) (hb : ∀ i, b i < 256) : ∀ n, D b n < 2 ^ (8 * n) := by
  intro n
  induction n with
  | zero => simp [D]
  | succ n ih =>
    simp only [D]
    have h1 := hb n
    have e : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by rw [Nat.mul_succ, Nat.pow_add]
    rw [e]
    have h2 : 2 ^ (8 * n) * b n ≤ 2 ^ (8 * n) * 255 := Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 ^ (8 * n) * 256 = 2 ^ (8 * n) * 255 + 2 ^ (8 * n) := by rw [Nat.mul_succ]
    omega

theorem D_testBit (b : Nat → Nat) (hb : ∀ i, b i < 256) : ∀ n t, t < 8 * n →
    (D b n).testBit t = (b (t / 8)).testBit (t % 8) := by
  intro n
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    intro t ht
    simp only [D]
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (D_lt b hb n)]
    by_cases h : t < 8 * n
    · rw [ite_eq_left h]; exact ih t h
    · rw [ite_eq_right h]
      have e1 : t / 8 = n := by omega
      have e2 : t % 8 = t - 8 * n := by omega
      rw [e1, e2]

theorem D_byte (b : Nat → Nat) (hb : ∀ i, b i < 256) (n i : Nat) (hi : i < n) :
    D b n / 2 ^ (8 * i) % 256 = b i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hk : k < 8
  · simp only [hk, decide_true, Bool.true_and]
    rw [D_testBit b hb n (k + 8 * i) (by omega)]
    rw [show (k + 8 * i) / 8 = i by omega, show (k + 8 * i) % 8 = k by omega]
  · simp only [hk, decide_false, Bool.false_and]
    have : b i < 2 ^ k :=
      Nat.lt_of_lt_of_le (hb i) (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 8 ≤ 2 ^ k)
    exact (Nat.testBit_lt_two_pow this).symm

/-- `Σ_{j<n} g j · 2^(16 j)` over `Nat`. -/
def W16 (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => W16 g n + g n * 2 ^ (16 * n)

theorem wsum_cast (g : Nat → Nat) : ∀ n, wsum (fun j => (g j : Int)) n = (W16 g n : Int) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [wsum, W16, ih]

theorem W16_D (d : Nat → Nat) : ∀ m, W16 (fun j => d (2 * j) + 256 * d (2 * j + 1)) m = D d (2 * m) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    simp only [W16, D, ih]
    have e1 : 2 ^ (8 * (2 * m)) = 2 ^ (16 * m) := by rw [← Nat.mul_assoc]
    have e2 : 2 ^ (8 * (2 * m + 1)) = 2 ^ (16 * m) * 256 := by
      rw [Nat.mul_add, Nat.pow_add, ← Nat.mul_assoc]
    rw [e1, e2]
    generalize 2 ^ (16 * m) = P
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]

/-! ## The spec's codecs as byte sums -/

theorem sum_shl_D (f : Nat → Nat) : ∀ n, ((List.range n).map fun i => f i <<< (8 * i)).sum = D f n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [D, Nat.shiftLeft_eq, Nat.mul_comm]

theorem dle_eq (b : KemSpec.Bytes) :
    KemSpec.X25519.decodeLittleEndian b 255 = D (fun i => b[i]!.toNat) 32 :=
  sum_shl_D _ 32

theorem decodeU_spec (ub : KemSpec.Bytes) (hs : ub.size = 32) :
    KemSpec.X25519.decodeUCoordinate ub =
      D (fun i => if i = 31 then ub[31]!.toNat &&& 127 else ub[i]!.toNat) 32 := by
  show KemSpec.X25519.decodeLittleEndian (ub.set! 31 (ub[31]! &&& 127)) 255 = _
  rw [dle_eq]
  apply D_congr
  intro i hi
  rw [ByteArray.getElem!_set! _ _ _ _ (by omega)]
  by_cases h : i = 31
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem decodeScalar_spec (kb : KemSpec.Bytes) (hs : kb.size = 32) :
    KemSpec.X25519.decodeScalar25519 kb =
      D (fun i => if i = 31 then (kb[31]!.toNat &&& 127) ||| 64 else
        if i = 0 then kb[0]!.toNat &&& 248 else kb[i]!.toNat) 32 := by
  unfold KemSpec.X25519.decodeScalar25519
  simp only
  rw [dle_eq]
  apply D_congr
  intro i hi
  have s1 : (kb.set! 0 (kb[0]! &&& 248)).size = 32 := by simp [hs]
  have s2 : ((kb.set! 0 (kb[0]! &&& 248)).set! 31 ((kb.set! 0 (kb[0]! &&& 248))[31]! &&& 127)).size
      = 32 := by simp [hs]
  rw [ByteArray.getElem!_set! _ _ _ _ (by omega), ByteArray.getElem!_set! _ _ _ _ (by omega),
    ByteArray.getElem!_set! _ _ _ _ (by omega), ByteArray.getElem!_set! _ _ _ _ (by omega),
    ByteArray.getElem!_set! _ _ _ _ (by omega)]
  by_cases h : i = 31
  · subst h; simp
  · by_cases h0 : i = 0
    · subst h0; simp
    · simp [h, h0, Ne.symm h, Ne.symm h0]

theorem encode_spec (x : Nat) (hx : x < KemSpec.X25519.p) :
    KemSpec.X25519.encodeUCoordinate x =
      ⟨(Array.range 32).map fun i => ((x / 2 ^ (8 * i)) % 256).toUInt8⟩ := by
  unfold KemSpec.X25519.encodeUCoordinate
  simp only [KemSpec.X25519.bits]
  rw [show (255 + 7) / 8 = 32 from rfl, Nat.mod_eq_of_lt hx]
  have e : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  congr 1
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.getElem_map, Nat.shiftRight_eq_div_pow, e]

end KemImpl.Correct.X25519Proof
