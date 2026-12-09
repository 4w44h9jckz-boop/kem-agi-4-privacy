import KemSpec.Keccak

/-!
# X-Wing (draft-connolly-cfrg-xwing-kem-06)

The suites draft's suite 0x01. X-Wing is ML-KEM-768 and X25519 joined by a SHA3-256 combiner.
This file states section 5 of draft-06 over its two components, given as `Parts`, so that it
can be read and checked without either. `KemCheck/XWing.lean` instantiates it with the
ML-KEM and X25519 specifications.
-/

namespace KemSpec.XWing

/-- What X-Wing needs from its components (draft-06 section 4). -/
structure Parts where
  /-- ML-KEM-768.KeyGen_internal(d, z) = (ek, dk) (FIPS 203 Algorithm 16) -/
  mlkemKeyGen : Bytes → Bytes → Bytes × Bytes
  /-- ML-KEM-768.Encaps_internal(ek, m) = (K, c) (FIPS 203 Algorithm 17) -/
  mlkemEncaps : Bytes → Bytes → Bytes × Bytes
  /-- ML-KEM-768.Decaps(dk, c) = K (FIPS 203 Algorithm 21) -/
  mlkemDecaps : Bytes → Bytes → Bytes
  /-- X25519(k, u) (RFC 7748 section 5) -/
  x25519 : Bytes → Bytes → Bytes

/-- The u-coordinate 9, little-endian. -/
def base : Bytes := Bytes.ofList (9 :: List.replicate 31 0)

/-- `5c2e2f2f5e5c`, the ASCII string `\./` followed by `/^\`. -/
def label : Bytes := Bytes.ofList [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c]

/-- Section 5.2: `(sk_M, sk_X, pk_M, pk_X)`. -/
def expandDecapsulationKey (P : Parts) (sk : Bytes) : Bytes × Bytes × Bytes × Bytes :=
  let expanded := Keccak.shake256 sk 96
  let (pkM, skM) := P.mlkemKeyGen (expanded.slice 0 32) (expanded.slice 32 32)
  let skX := expanded.slice 64 32
  let pkX := P.x25519 skX base
  (skM, skX, pkM, pkX)

/-- Section 5.2.1: the 1216-byte encapsulation key for seed `sk`. -/
def generateKeyPairDerand (P : Parts) (sk : Bytes) : Bytes × Bytes :=
  let (_, _, pkM, pkX) := expandDecapsulationKey P sk
  (sk, pkM ++ pkX)

/-- Section 5.3. -/
def combiner (ssM ssX ctX pkX : Bytes) : Bytes := Keccak.sha3_256 (ssM ++ ssX ++ ctX ++ pkX ++ label)

/-- Section 5.4.1: `(ss, ct)`. -/
def encapsulateDerand (P : Parts) (pk eseed : Bytes) : Bytes × Bytes :=
  let pkM := pk.slice 0 1184
  let pkX := pk.slice 1184 32
  let ekX := eseed.slice 32 32
  let ctX := P.x25519 ekX base
  let ssX := P.x25519 ekX pkX
  let (ssM, ctM) := P.mlkemEncaps pkM (eseed.slice 0 32)
  (combiner ssM ssX ctX pkX, ctM ++ ctX)

/-- Section 5.5. -/
def decapsulate (P : Parts) (ct sk : Bytes) : Bytes :=
  let (skM, skX, _, pkX) := expandDecapsulationKey P sk
  let ctM := ct.slice 0 1088
  let ctX := ct.slice 1088 32
  combiner (P.mlkemDecaps skM ctM) (P.x25519 skX ctX) ctX pkX

end KemSpec.XWing
