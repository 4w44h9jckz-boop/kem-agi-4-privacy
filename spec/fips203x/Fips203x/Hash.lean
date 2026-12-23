import Fips203x.Sponge

/-!
# The hash functions of FIPS 203, section 4.1

`KemSpec.Keccak`'s SHA3-256, SHA3-512, SHAKE128 and SHAKE256, and `KemSpec.MLKEM`'s `H`, `J`, `G` and
`PRF`, equal the note's on every input, with the note's functions of FIPS 202 taken from its text
(`Fips202.Functions.text`).
-/

namespace Fips203x
open Standards Standards.Fips202

theorem domain06 : Domain 0x06 [0, 1] where
  len := by decide
  low j hj := by
    have : ∀ j : Fin 2, (0x06 : UInt8).toNat.testBit j = ([0, 1] : Bits)[j] := by decide
    exact this ⟨j, hj⟩
  one := by decide
  high j hj := by
    rcases Nat.lt_or_ge j 8 with h | h
    · have : ∀ j : Fin 8, 2 < j.val → (0x06 : UInt8).toNat.testBit j = false := by decide
      exact this ⟨j, h⟩ hj
    · exact testBit_byte_high _ _ h

theorem domain1F : Domain 0x1F [1, 1, 1, 1] where
  len := by decide
  low j hj := by
    have : ∀ j : Fin 4, (0x1F : UInt8).toNat.testBit j = ([1, 1, 1, 1] : Bits)[j] := by decide
    exact this ⟨j, hj⟩
  one := by decide
  high j hj := by
    rcases Nat.lt_or_ge j 8 with h | h
    · have : ∀ j : Fin 8, 4 < j.val → (0x1F : UInt8).toNat.testBit j = false := by decide
      exact this ⟨j, h⟩ hj
    · exact testBit_byte_high _ _ h

theorem sha3_256_eq (m : ByteArray) (h : (KemSpec.Keccak.sha3_256 m).size = 32) :
    bv (KemSpec.Keccak.sha3_256 m) h = Fips203.SHA3_256 (bl m) :=
  sponge_eq 136 (by unfold Rate; omega) 0x06 [0, 1] domain06 m 32 (by decide)

theorem sha3_512_eq (m : ByteArray) (h : (KemSpec.Keccak.sha3_512 m).size = 64) :
    bv (KemSpec.Keccak.sha3_512 m) h = Fips203.SHA3_512 (bl m) :=
  sponge_eq 72 (by unfold Rate; omega) 0x06 [0, 1] domain06 m 64 (by decide)

theorem shake128_eq (m : ByteArray) (ℓ d : Nat) (h : (KemSpec.Keccak.shake128 m ℓ).size = ℓ)
    (hd : d = 8 * ℓ) :
    bv (KemSpec.Keccak.shake128 m ℓ) h = Fips203.SHAKE128 (bl m) d hd := by
  subst hd
  exact sponge_eq 168 (by unfold Rate; omega) 0x1F [1, 1, 1, 1] domain1F m ℓ (by decide)

theorem shake256_eq (m : ByteArray) (ℓ d : Nat) (h : (KemSpec.Keccak.shake256 m ℓ).size = ℓ)
    (hd : d = 8 * ℓ) :
    bv (KemSpec.Keccak.shake256 m ℓ) h = Fips203.SHAKE256 (bl m) d hd := by
  subst hd
  exact sponge_eq 136 (by unfold Rate; omega) 0x1F [1, 1, 1, 1] domain1F m ℓ (by decide)

theorem bv_extract (b : ByteArray) {n s : Nat} (hb : b.size = n) (i j : Nat) (h : i + s = j ∧ j ≤ n)
    (he : (b.extract i j).size = s) : bv (b.extract i j) he = slice (bv b hb) i j h := by
  apply bv_eq_of_bl
  rw [toList_slice, toList_bv, bl_extract, List.drop_take]

open KemSpec.MLKEM in
theorem H_eq (s : ByteArray) (h : (H s).size = 32) : bv (H s) h = Fips203.H (bl s) :=
  sha3_256_eq s h

open KemSpec.MLKEM in
theorem J_eq (s : ByteArray) (h : (J s).size = 32) : bv (J s) h = Fips203.J (bl s) :=
  shake256_eq s 32 _ h rfl

open KemSpec.MLKEM in
theorem G_eq (c : ByteArray) (h1 : (G c).1.size = 32) (h2 : (G c).2.size = 32) :
    (bv (G c).1 h1, bv (G c).2 h2) = Fips203.G (bl c) := by
  have hs : (KemSpec.Keccak.sha3_512 c).size = 64 := size_sponge 72 (by unfold Rate; omega) _ _ _
  simp only [G, Fips203.G]
  rw [bv_extract _ hs _ _ (by omega), bv_extract _ hs _ _ (by omega), sha3_512_eq]

open KemSpec.MLKEM in
theorem PRF_eq (η : Nat) (s : ByteArray) (hs : s.size = 32) (b : UInt8) (h : (PRF η s b).size = 64 * η) :
    bv (PRF η s b) h = Fips203.PRF η (bv s hs) b.toBitVec := by
  unfold PRF Fips203.PRF
  rw [shake256_eq _ _ (8 * 64 * η) h (by omega), bl_push, toList_bv]

end Fips203x
