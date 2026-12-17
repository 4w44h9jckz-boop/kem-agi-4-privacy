/-
Descriptor/Sizes.lean -- the KEM descriptors' sizes against spec/kem's specifications.

The sizes that five KEM descriptors of `checklist/descriptors/kems/` state (`sizes` and the byte
counts of `seeded_inputs`), written here as Lean values. The executable checks that they equal
what it reads from the files. The theorems state that they are the byte lengths of spec/kem's
specifications:
- ML-KEM-768 and ML-KEM-1024: FIPS 203's Table 3 (`ekLen`, `dkLen`, `ctLen`, `ssLen` of
  `KemSpec.MLKEM.Params`) and the coins of `KemSpec.MLKEM.sizes` (`d || z`, 64 bytes, and `m`,
  32 bytes). `MLKEM.keyGen`, `MLKEM.encaps` and `MLKEM.decaps` accept only inputs of these
  lengths
- X-Wing: `KemSpec.XWing.sizes` (the encapsulation key, the 32-byte seed that is the
  decapsulation key, the ciphertext, and the coins of key generation and encapsulation), and its
  combiner asks SHA3-256's sponge for `ss` bytes. Its key and ciphertext are ML-KEM-768's
  followed by X25519's
- X25519: RFC 7748's `(bits + 7) / 8` bytes, which every output of `KemSpec.X25519.x25519` has
- FrodoKEM-640-AES (salted): `pkBytes`, `skBytes`, `ctBytes` and `lenSec` of
  `KemSpec.Frodo.frodo640 false .aes`. The unsalted eFrodoKEM-640's ciphertext is 32 bytes
  shorter. The descriptor states no `seeded_inputs`
-/
import KemSpec.Refine
import KemSpec.Frodo
import Descriptor.Types

namespace Descriptor

/-- What a KEM descriptor states of sizes: `sizes`, and the bytes of `seeded_inputs`' `keygen`
and `encaps`. -/
structure Stated where
  sizes : Sizes
  keygen : Option Nat
  encaps : Option Nat
  deriving DecidableEq, Repr

/-- The sizes a `kem` part states. -/
def Stated.of (k : Kem) : Stated :=
  ⟨k.sizes, k.seededInputs.map (·.keygen.bytes), k.seededInputs.map (·.encaps.bytes)⟩

/-! ## The descriptors' sizes -/

def mlkem768Stated : Stated := ⟨⟨1184, 2400, 1088, 32⟩, some 64, some 32⟩
def mlkem1024Stated : Stated := ⟨⟨1568, 3168, 1568, 32⟩, some 64, some 32⟩
def xwingStated : Stated := ⟨⟨1216, 32, 1120, 32⟩, some 32, some 64⟩
def x25519Stated : Stated := ⟨⟨32, 32, 32, 32⟩, some 32, some 32⟩
def frodo640SaltedStated : Stated := ⟨⟨9616, 19888, 9752, 16⟩, none, none⟩

/-- The files these values are the sizes of. -/
def statedSizes : List (Prod String Stated) :=
  [("checklist/descriptors/kems/ml-kem-768.json", mlkem768Stated),
   ("checklist/descriptors/kems/ml-kem-1024.json", mlkem1024Stated),
   ("checklist/descriptors/kems/x-wing.json", xwingStated),
   ("checklist/descriptors/kems/x25519.json", x25519Stated),
   ("checklist/descriptors/kems/frodokem-640-aes-salted.json", frodo640SaltedStated)]

/-! ## ML-KEM (FIPS 203) -/

/-- ML-KEM's sizes in spec/kem for parameter set `p`. -/
def mlkemSpec (p : KemSpec.MLKEM.Params) : Stated :=
  ⟨⟨p.ekLen, p.dkLen, p.ctLen, p.ssLen⟩, some (KemSpec.MLKEM.sizes p).keyCoins,
    some (KemSpec.MLKEM.sizes p).encCoins⟩

theorem mlkem768_sizes : mlkem768Stated = mlkemSpec KemSpec.MLKEM.mlkem768 := by decide

theorem mlkem1024_sizes : mlkem1024Stated = mlkemSpec KemSpec.MLKEM.mlkem1024 := by decide

/-- Key generation takes `d` and `z`, 32 bytes each: the 64 coins. -/
theorem mlkem_keyGen_lengths (p : KemSpec.MLKEM.Params) (d z : KemSpec.Bytes)
    (r : Prod KemSpec.Bytes KemSpec.Bytes) (h : KemSpec.MLKEM.keyGen p d z = some r) :
    d.size = 32 /\ z.size = 32 /\ d.size + z.size = (KemSpec.MLKEM.sizes p).keyCoins := by
  unfold KemSpec.MLKEM.keyGen at h
  split at h
  · cases h
  · simp only [KemSpec.MLKEM.sizes]
    omega

/-- Encapsulation takes a key of `ekLen` bytes and coins of 32 bytes. -/
theorem mlkem_encaps_lengths (p : KemSpec.MLKEM.Params) (ek m : KemSpec.Bytes)
    (r : Prod KemSpec.Bytes KemSpec.Bytes) (h : KemSpec.MLKEM.encaps p ek m = some r) :
    ek.size = p.ekLen /\ m.size = (KemSpec.MLKEM.sizes p).encCoins := by
  unfold KemSpec.MLKEM.encaps KemSpec.MLKEM.checkEncapsKey at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1.1, hc.2⟩
  · cases h

/-- Decapsulation takes a key of `dkLen` bytes and a ciphertext of `ctLen` bytes. -/
theorem mlkem_decaps_lengths (p : KemSpec.MLKEM.Params) (dk c : KemSpec.Bytes) (r : KemSpec.Bytes)
    (h : KemSpec.MLKEM.decaps p dk c = some r) : dk.size = p.dkLen /\ c.size = p.ctLen := by
  unfold KemSpec.MLKEM.decaps KemSpec.MLKEM.checkDecapsInput at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1.2, hc.1.1⟩
  · cases h

/-! ## X25519 (RFC 7748) -/

/-- `(bits + 7) / 8` bytes, the length of a scalar and of a u-coordinate. -/
def x25519Len : Nat := (KemSpec.X25519.bits + 7) / 8

def x25519Spec : Stated :=
  ⟨⟨x25519Len, x25519Len, x25519Len, x25519Len⟩, some x25519Len, some x25519Len⟩

theorem x25519_sizes : x25519Stated = x25519Spec := by decide

/-- Every output of X25519 has `(bits + 7) / 8` bytes: a public key, a ciphertext (the
ephemeral public key) and a shared secret. -/
theorem x25519_output_size (k u : KemSpec.Bytes) : (KemSpec.X25519.x25519 k u).size = x25519Len := by
  simp [KemSpec.X25519.x25519, KemSpec.X25519.encodeUCoordinate, ByteArray.size, x25519Len]

theorem x25519_publicKey_size (sk : KemSpec.Bytes) :
    (KemSpec.X25519.publicKey sk).size = x25519Stated.sizes.pk :=
  x25519_output_size _ _

theorem x25519_sharedSecret_size (sk pk : KemSpec.Bytes) :
    (KemSpec.X25519.sharedSecret sk pk).size = x25519Stated.sizes.ss :=
  x25519_output_size _ _

/-! ## X-Wing (draft-connolly-cfrg-xwing-kem-06) -/

/-- X-Wing's sizes in spec/kem: `XWing.sizes`, and SHA3-256's 32 bytes as `ss`. -/
def xwingSpec : Stated :=
  ⟨⟨KemSpec.XWing.sizes.ek, KemSpec.XWing.sizes.dk, KemSpec.XWing.sizes.ct, 32⟩,
    some KemSpec.XWing.sizes.keyCoins, some KemSpec.XWing.sizes.encCoins⟩

theorem xwing_sizes : xwingStated = xwingSpec := by decide

/-- The combiner is SHA3-256's sponge asked for `ss` bytes. -/
theorem xwing_ss (ssM ssX ctX pkX : KemSpec.Bytes) :
    KemSpec.XWing.combiner ssM ssX ctX pkX =
      KemSpec.Keccak.sponge 136 0x06 (ssM ++ ssX ++ ctX ++ pkX ++ KemSpec.XWing.label)
        xwingStated.sizes.ss :=
  rfl

/-- X-Wing's key and ciphertext are ML-KEM-768's followed by X25519's. -/
theorem xwing_concat :
    KemSpec.XWing.sizes.ek = KemSpec.MLKEM.mlkem768.ekLen + x25519Len /\
    KemSpec.XWing.sizes.ct = KemSpec.MLKEM.mlkem768.ctLen + x25519Len := by
  decide

/-! ## FrodoKEM (draft-longa-cfrg-frodokem-04) -/

/-- FrodoKEM's sizes in spec/kem for parameter set `p`; `ss` is `lenSec` bytes of SHAKE. -/
def frodoSpec (p : KemSpec.Frodo.Params) : Stated :=
  ⟨⟨p.pkBytes, p.skBytes, p.ctBytes, p.lenSec⟩, none, none⟩

theorem frodo640Salted_sizes :
    frodo640SaltedStated = frodoSpec (KemSpec.Frodo.frodo640 false .aes) := by
  decide

/-- The salt: eFrodoKEM-640's ciphertext is 32 bytes shorter. -/
theorem frodo640_salt :
    (KemSpec.Frodo.frodo640 true .aes).ctBytes + 32 = frodo640SaltedStated.sizes.ct := by
  decide

end Descriptor
