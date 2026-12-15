import KemImpl.Correct.SpongeSpec
import KemSpec.Refine

/-!
# The ML-KEM-768 key layout

Facts about the specification that X-Wing's decapsulation uses: in an ML-KEM-768 key pair
`(ek, dk)`, `dk[1152 : 2336] = ek` and `ek[1152 : 1184] = ρ`. The sizes come from the hash
outputs (`size_sha3_256`, `size_shake256`) and from the sizes of `ek` and `dk`, which the
callers read off the programs' outputs.
-/

namespace KemImpl.Correct.XWingProof
open KemSpec

theorem size_sha3_256 (m : Bytes) : (KemSpec.Keccak.sha3_256 m).size = 32 := by
  unfold KemSpec.Keccak.sha3_256 KemSpec.Keccak.sponge
  rw [Sponge.squeeze_eq _ _ _ (by decide), Sponge.size_sqOut]

theorem size_sha3_256' (m : Bytes) : (KemSpec.MLKEM.H m).size = 32 := size_sha3_256 m

theorem size_sha3_512 (m : Bytes) : (KemSpec.Keccak.sha3_512 m).size = 64 := by
  unfold KemSpec.Keccak.sha3_512 KemSpec.Keccak.sponge
  rw [Sponge.squeeze_eq _ _ _ (by decide), Sponge.size_sqOut]

theorem size_shake256 (m : Bytes) (n : Nat) : (KemSpec.Keccak.shake256 m n).size = n := by
  unfold KemSpec.Keccak.shake256 KemSpec.Keccak.sponge
  rw [Sponge.squeeze_eq _ _ _ (by decide), Sponge.size_sqOut]

theorem size_G1 (c : Bytes) : (KemSpec.MLKEM.G c).1.size = 32 := by
  show (KemSpec.Keccak.sha3_512 c |>.extract 0 32).size = 32
  rw [ByteArray.size_extract, size_sha3_512]; rfl

theorem kpke_ek (p : KemSpec.MLKEM.Params) (d : Bytes) :
    ∃ X, (KemSpec.MLKEM.kpkeKeyGen p d).1 = X ++ (KemSpec.MLKEM.G (d.push p.k.toUInt8)).1 :=
  ⟨_, rfl⟩

theorem keyGenInternal_dk (p : KemSpec.MLKEM.Params) (d z : Bytes) :
    (KemSpec.MLKEM.keyGenInternal p d z).2 = (KemSpec.MLKEM.kpkeKeyGen p d).2 ++
      (KemSpec.MLKEM.keyGenInternal p d z).1 ++ KemSpec.MLKEM.H (KemSpec.MLKEM.keyGenInternal p d z).1 ++ z :=
  rfl

theorem extract_mid (a b c : Bytes) : (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  rw [ByteArray.append_assoc]
  show (a ++ (b ++ c)).extract (a.size + 0) (a.size + b.size) = b
  rw [ByteArray.extract_append_size_add, ByteArray.extract_append_eq_left rfl]

/-- In ML-KEM-768 key generation, `dk[1152 : 2336] = ek` and `ek[1152 : 1184] = ρ`. -/
theorem keyGen768_layout (d z : Bytes) (hz : z.size = 32)
    (hek : (KemSpec.MLKEM.keyGenInternal KemSpec.MLKEM.mlkem768 d z).1.size = 1184)
    (hdk : (KemSpec.MLKEM.keyGenInternal KemSpec.MLKEM.mlkem768 d z).2.size = 2400) :
    (KemSpec.MLKEM.keyGenInternal KemSpec.MLKEM.mlkem768 d z).2.extract 1152 2336 =
      (KemSpec.MLKEM.keyGenInternal KemSpec.MLKEM.mlkem768 d z).1 ∧
    (KemSpec.MLKEM.keyGenInternal KemSpec.MLKEM.mlkem768 d z).1.extract 1152 1184 =
      (KemSpec.MLKEM.G (d.push KemSpec.MLKEM.mlkem768.k.toUInt8)).1 := by
  generalize hK : KemSpec.MLKEM.keyGenInternal KemSpec.MLKEM.mlkem768 d z = K at hek hdk
  have hdk' := keyGenInternal_dk KemSpec.MLKEM.mlkem768 d z
  rw [hK] at hdk'
  obtain ⟨X, hX⟩ := kpke_ek KemSpec.MLKEM.mlkem768 d
  have h1 : K.1 = (KemSpec.MLKEM.kpkeKeyGen KemSpec.MLKEM.mlkem768 d).1 := by rw [← hK]; rfl
  have hP : (KemSpec.MLKEM.kpkeKeyGen KemSpec.MLKEM.mlkem768 d).2.size = 1152 := by
    have := congrArg ByteArray.size hdk'
    rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, size_sha3_256', hek,
      hz, hdk] at this
    omega
  constructor
  · rw [hdk', ByteArray.append_assoc]
    have := extract_mid (KemSpec.MLKEM.kpkeKeyGen KemSpec.MLKEM.mlkem768 d).2 K.1
      (KemSpec.MLKEM.H K.1 ++ z)
    rw [hP, hek] at this; exact this
  · have hR := size_G1 (d.push KemSpec.MLKEM.mlkem768.k.toUInt8)
    rw [h1, hX]
    have hXs : X.size = 1152 := by
      have := congrArg ByteArray.size (h1.trans hX)
      rw [ByteArray.size_append, hek, hR] at this; omega
    have := ByteArray.extract_append_eq_right (a := X)
      (b := (KemSpec.MLKEM.G (d.push KemSpec.MLKEM.mlkem768.k.toUInt8)).1) hXs.symm
      (by rw [hXs, hR])
    exact this

end KemImpl.Correct.XWingProof
