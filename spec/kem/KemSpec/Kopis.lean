import KemSpec.Kopis.TurboShake

/-!
# Kopis

Written from "The Kopis Key Encapsulation Mechanism", C2SP specification kopis v1.0.0
(2026-11-01, c2sp.org/kopis@v1.0.0), which specifies the scheme of A. Basso and M. Rosenberg,
"Kopis: A KEM for Obfuscation", IACR ePrint 2026/2268. Section names below are those of the
C2SP document. Functions keep the document's names, in Lean style.

Kopis is a Module-LWR KEM over `R = ℤ[X]/(X²⁵⁶ + 1)` with power-of-two moduli: `q = 2¹³` for
the matrix and secret arithmetic, `p = 2¹⁰` for public keys and ciphertexts, `2ᵗ` for the
compressed message part. Rounding is "add a constant, shift right". A secret key is 32 uniform
bytes; everything else is expanded from it with TurboSHAKE.

Ring elements are represented by their 256 canonical coefficients (lowest degree first), each
in `[0, 2ⁿ)` for an element of `Rn`.
-/

namespace KemSpec.Kopis
open KemSpec.Kopis.TurboShake (turboShake128 turboShake256)

/-! ## §Parameters, §Constants, §Parameter Sets -/

structure Params where
  name : String
  /-- `ℓ`, the module rank. -/
  ell : Nat
  /-- `t`, the bit width of the compressed message part. -/
  t : Nat
  /-- `μ`, the binomial parameter of secret generation (even). -/
  mu : Nat
  deriving Repr

def kopis512 : Params := { name := "Kopis-512", ell := 2, t := 3, mu := 10 }
def kopis768 : Params := { name := "Kopis-768", ell := 3, t := 4, mu := 8 }
def kopis1024 : Params := { name := "Kopis-1024", ell := 4, t := 6, mu := 6 }

def SK_SIZE : Nat := 32
def Params.PK_SIZE (P : Params) : Nat := 256 * P.ell * 10 / 8 + 32
def Params.CT_SIZE (P : Params) : Nat := 256 * P.t / 8 + 256 * P.ell * 10 / 8
/-- Length of the serialized vector part of a public key or ciphertext, `256*ℓ*10/8`. -/
def Params.vecBytes (P : Params) : Nat := 256 * P.ell * 10 / 8

def DOMSEP_KGEXPAND : UInt8 := 0x01
def DOMSEP_GENMAT : UInt8 := 0x02
def DOMSEP_GENSEC : UInt8 := 0x03
def DOMSEP_PKHASH : UInt8 := 0x04
def DOMSEP_FO : UInt8 := 0x05
def DOMSEP_NOREJECT : UInt8 := 0x06

/-! ## §Mathematical Definitions -/

/-- An element of `Rn`: 256 canonical coefficients. -/
abbrev Poly := Array Nat
/-- An element of `VecRn`. -/
abbrev PolyVec := Array Poly
/-- An element of `MatRn`, as a list of rows. -/
abbrev PolyMat := Array (Array Poly)

namespace Poly

/-- `make_rn([c; 256])` -/
def const (c : Nat) : Poly := Array.replicate 256 c

def add (n : Nat) (a b : Poly) : Poly := Array.ofFn (n := 256) fun i => (a[i.val]! + b[i.val]!) % 2 ^ n

def sub (n : Nat) (a b : Poly) : Poly :=
  Array.ofFn (n := 256) fun i => (a[i.val]! + 2 ^ n - b[i.val]! % 2 ^ n) % 2 ^ n

/-- Product in `Rn = (ℤ/2ⁿℤ)[X]/(X²⁵⁶ + 1)`: `X²⁵⁶ = −1`. -/
def mul (n : Nat) (a b : Poly) : Poly := Id.run do
  let mut acc : Array Int := Array.replicate 512 0
  for i in [0:256] do
    for j in [0:256] do
      acc := acc.modify (i + j) (· + ((a[i]! * b[j]! : Nat) : Int))
  return Array.ofFn (n := 256) fun k => ((acc[k.val]! - acc[k.val + 256]!) % (2 ^ n : Int)).toNat

/-- `r >> N`: each canonical coefficient shifted right. -/
def shiftRight (r : Poly) (N : Nat) : Poly := r.map (· >>> N)

/-- `r << N` in `Rn`: each canonical coefficient shifted left, reduced mod `2ⁿ`. -/
def shiftLeft (n : Nat) (r : Poly) (N : Nat) : Poly := r.map fun a => (a <<< N) % 2 ^ n

/-- `r as Rn`: the natural projection (or injection) on canonical coefficients. -/
def asRn (n : Nat) (r : Poly) : Poly := r.map (· % 2 ^ n)

end Poly

/-- `transpose(v) * w` for vectors: `Σ v[i] * w[i]`. -/
def rowVecMul (n : Nat) (v w : PolyVec) : Poly :=
  (List.range v.size).foldl (fun acc i => Poly.add n acc (Poly.mul n v[i]! w[i]!)) (Poly.const 0)

/-- `A * v` for a matrix given by rows: entry `i` is `Σ_j A[i][j] * v[j]`. -/
def matVecMul (n : Nat) (A : PolyMat) (v : PolyVec) : PolyVec := A.map fun row => rowVecMul n row v

def transpose (A : PolyMat) : PolyMat :=
  Array.ofFn (n := A.size) fun i => Array.ofFn (n := A.size) fun j => A[j.val]![i.val]!

/-- `to_bits_le(n, k)`: the `n` low bits of `k`, least significant first. -/
def toBitsLe (n k : Nat) : List Bool := (List.range n).map fun i => k.testBit i

/-- `from_bits_le(n, bits)`: `bits[0]` is the least significant bit. -/
def fromBitsLe (bits : List Bool) : Nat :=
  bits.zipIdx.foldl (fun acc (b, i) => if b then acc + 2 ^ i else acc) 0

/-! ## §Auxiliary Functions -/

/-- `serialize_elem(n, r)`: the `n`-bit coefficients, least significant bit first, packed into
`32n` bytes. -/
def serializeElem (n : Nat) (r : Poly) : Bytes :=
  let allBits := ((List.range 256).flatMap fun i => toBitsLe n r[i]!).toArray
  ⟨Array.ofFn (n := 32 * n) fun i => (fromBitsLe (allBits.extract (8 * i.val) (8 * i.val + 8)).toList).toUInt8⟩

/-- `deserialize_elem(n, bytes)` -/
def deserializeElem (n : Nat) (b : Bytes) : Poly :=
  let allBits := ((List.range (32 * n)).flatMap fun i => toBitsLe 8 b[i]!.toNat).toArray
  Array.ofFn (n := 256) fun i => fromBitsLe (allBits.extract (n * i.val) (n * i.val + n)).toList

/-- `serialize_vec(n, v)` -/
def serializeVec (n : Nat) (v : PolyVec) : Bytes :=
  v.foldl (fun acc r => acc ++ serializeElem n r) ByteArray.empty

/-- `deserialize_vec(n, bytes)` -/
def deserializeVec (P : Params) (n : Nat) (b : Bytes) : PolyVec :=
  Array.ofFn (n := P.ell) fun i => deserializeElem n (b.slice (n * 32 * i.val) (n * 32))

/-- `bit_slices(bytes)`: 512 consecutive slices of `μ/2` bits. -/
def bitSlices (P : Params) (b : Bytes) : Array (List Bool) :=
  let allBits := ((List.range (P.mu * 32)).flatMap fun i => toBitsLe 8 b[i]!.toNat).toArray
  Array.ofFn (n := 512) fun i => (allBits.extract (i.val * P.mu / 2) ((i.val + 1) * P.mu / 2)).toList

/-- `hamming(b)`: the number of set bits. -/
def hamming (b : List Bool) : Nat := b.count true

/-- `CompressToR10(v)`: `((v + 4) >> 3) as VecR10`, the addition in `R13`. -/
def compressToR10 (v : PolyVec) : PolyVec :=
  v.map fun r => Poly.asRn 10 (Poly.shiftRight (Poly.add 13 r (Poly.const 4)) 3)

/-- `CompressToRt(r)`: `((r + 4) >> (10 − t)) as Rt`, the addition in `R10`. -/
def compressToRt (P : Params) (r : Poly) : Poly :=
  Poly.asRn P.t (Poly.shiftRight (Poly.add 10 r (Poly.const 4)) (10 - P.t))

/-- `DecodeMsg(r)`: `((r + h2) >> 9) as R1` with `h2 = 2⁸ − 2^(10−t−1) + 4`. -/
def decodeMsg (P : Params) (r : Poly) : Poly :=
  let h2 := 2 ^ 8 - 2 ^ (10 - P.t - 1) + 4
  Poly.asRn 1 (Poly.shiftRight (Poly.add 10 r (Poly.const h2)) 9)

/-- `GenMat(seed)`: entry `(i, j)` is `deserialize_elem(13, TurboSHAKE128(seed || i || j, 416,
DOMSEP_GENMAT))`, with `i` and `j` single bytes; `A[i]` is row `i`. -/
def genMat (P : Params) (seed : Bytes) : PolyMat :=
  Array.ofFn (n := P.ell) fun i => Array.ofFn (n := P.ell) fun j =>
    deserializeElem 13
      (turboShake128 (seed ++ ⟨#[i.val.toUInt8, j.val.toUInt8]⟩) (256 * 13 / 8) DOMSEP_GENMAT)

/-- `GenSecret(seed)`: element `i` is built from `TurboSHAKE256(seed || i, μ·256/8,
DOMSEP_GENSEC)`; coefficient `k` is `hamming(vals[2k]) − hamming(vals[2k+1])` mod `2¹³`. -/
def genSecret (P : Params) (seed : Bytes) : PolyVec :=
  Array.ofFn (n := P.ell) fun i =>
    let buf := turboShake256 (seed.push i.val.toUInt8) (P.mu * 256 / 8) DOMSEP_GENSEC
    let vals := bitSlices P buf
    Array.ofFn (n := 256) fun k =>
      (hamming vals[2 * k.val]! + 2 ^ 13 - hamming vals[2 * k.val + 1]!) % 2 ^ 13

/-- `ExpandSecretKey(sk)`: `(vec_s, z, pk, pkh)`. -/
def expandSecretKey (P : Params) (sk : Bytes) : PolyVec × Bytes × Bytes × Bytes :=
  let randomness := turboShake256 (sk.push P.ell.toUInt8) 96 DOMSEP_KGEXPAND
  let matSeed := randomness.slice 0 32
  let secretSeed := randomness.slice 32 32
  let z := randomness.slice 64 32
  let matA := genMat P matSeed
  let vecS := genSecret P secretSeed
  let vecB := compressToR10 (matVecMul 13 (transpose matA) vecS)
  let pk := serializeVec 10 vecB ++ matSeed
  let pkh := turboShake256 pk 32 DOMSEP_PKHASH
  (vecS, z, pk, pkh)

/-! ## §PKE -/

/-- `SkToPk(sk)` -/
def skToPk (P : Params) (sk : Bytes) : Bytes := (expandSecretKey P sk).2.2.1

/-- `PkeEncrypt(randomness, pk, msg)` -/
def pkeEncrypt (P : Params) (randomness pk msg : Bytes) : Bytes :=
  let vecB := deserializeVec P 10 (pk.slice 0 P.vecBytes)
  let matSeed := pk.slice P.vecBytes 32
  let m := deserializeElem 1 msg
  let matA := genMat P matSeed
  let vecSp := genSecret P randomness
  let vecBp := compressToR10 (matVecMul 13 matA vecSp)
  let vp := rowVecMul 10 vecB (vecSp.map (Poly.asRn 10))
  let cm := compressToRt P (Poly.sub 10 vp (Poly.shiftLeft 10 (Poly.asRn 10 m) 9))
  serializeVec 10 vecBp ++ serializeElem P.t cm

/-- `PkeDecrypt(sk, ct)` -/
def pkeDecrypt (P : Params) (sk ct : Bytes) : Bytes :=
  let (vecS, _) := expandSecretKey P sk
  let vecBp := deserializeVec P 10 (ct.slice 0 P.vecBytes)
  let cm := deserializeElem P.t (ct.slice P.vecBytes (32 * P.t))
  let v := rowVecMul 10 vecBp (vecS.map (Poly.asRn 10))
  let cm10 := Poly.shiftLeft 10 (Poly.asRn 10 cm) (10 - P.t)
  serializeElem 1 (decodeMsg P (Poly.sub 10 v cm10))

/-! ## §KEM -/

/-- `KemEncap(randomness, pk)`: `(k, ct)`. -/
def kemEncap (P : Params) (randomness pk : Bytes) : Bytes × Bytes :=
  let pkh := turboShake256 pk 32 DOMSEP_PKHASH
  let b := turboShake256 (randomness ++ pkh) 64 DOMSEP_FO
  let k := b.slice 0 32
  let r := b.slice 32 32
  (k, pkeEncrypt P r pk randomness)

/-- `KemDecap(sk, ct)`. The comparison is written as a test here; the implementation compares
and selects without branching, as the document requires. -/
def kemDecap (P : Params) (sk ct : Bytes) : Bytes :=
  let (_, z, pk, pkh) := expandSecretKey P sk
  let randomness := pkeDecrypt P sk ct
  let b := turboShake256 (randomness ++ pkh) 64 DOMSEP_FO
  let k := b.slice 0 32
  let rp := b.slice 32 32
  let cp := pkeEncrypt P rp pk randomness
  if ct == cp then k else turboShake256 (z ++ ct) 32 DOMSEP_NOREJECT

/-! ## API with input lengths checked

The document types every input with a fixed length (`[u8; 32]`, `[u8; PK_SIZE]`,
`[u8; CT_SIZE]`); an input of another length is not in the domain of the functions. -/

def keygen? (P : Params) (sk : Bytes) : Option Bytes :=
  if sk.size = SK_SIZE then some (skToPk P sk) else none

def encaps? (P : Params) (randomness pk : Bytes) : Option (Bytes × Bytes) :=
  if randomness.size = 32 ∧ pk.size = P.PK_SIZE then some (kemEncap P randomness pk) else none

def decaps? (P : Params) (sk ct : Bytes) : Option Bytes :=
  if sk.size = SK_SIZE ∧ ct.size = P.CT_SIZE then some (kemDecap P sk ct) else none

end KemSpec.Kopis
