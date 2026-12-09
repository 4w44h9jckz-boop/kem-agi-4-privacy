import KemSpec.Keccak
import KemSpec.NTRU.Poly

/-!
# NTRU (NIST round 3)

Written from "NTRU: Algorithm Specifications and Supporting Documentation" (C. Chen,
O. Danba, J. Hoffstein, A. Hülsing, J. Rijneveld, J. M. Schanck, P. Schwabe, W. Whyte,
Z. Zhang, T. Saito, T. Yamakawa, K. Xagawa), September 2020, Section 1. Section numbers below
are that document's. Parameter sets: ntruhps2048509, ntruhps2048677, ntruhps4096821,
ntruhrss701 (§1.6).

A polynomial is an `Array Int` of length `n`, index `i` holding the coefficient of `x^i`.

Where the document and the reference implementation differ, the test vectors decide:

* §1.8.7/§1.8.8 index the coefficients of byte `i` as `v_{5i+1} … v_{5i+5}`, one past the
  zero-indexed convention of §1.8.2; byte `i` holds `v_{5i} … v_{5i+4}`, as the vectors show.
* §1.10.5 sorts the integers `A_i < 2^32`; the reference sorts them as signed 32-bit
  integers, which rotates the resulting sequence. The vectors follow the reference, so
  `fixedType` compares `A_i` as signed 32-bit values.
* §1.2 defines `T` (and so `L_r`) to exclude the zero polynomial, but `Ternary` (§1.10.3) can
  return zero and the reference's membership test in DPKE_Decrypt only checks that the
  coefficients are ternary. `inLr` follows the reference: otherwise an encapsulation whose `r`
  happened to be zero would not decapsulate.
* §1.11.4 note 2 says implementations should fail when the unused bits of the last ciphertext
  byte are not zero; the reference does, and so does `dpkeDecrypt`.
-/

namespace KemSpec.NTRU
open KemSpec.Poly

inductive Kind where
  | hps | hrss
  deriving DecidableEq, Repr

/-- §1.3: `n`, `log2 q`, and which family. -/
structure Params where
  name : String
  kind : Kind
  n : Nat
  logq : Nat
  deriving Repr

def hps2048509 : Params := ⟨"NTRU-HPS-2048-509", .hps, 509, 11⟩
def hps2048677 : Params := ⟨"NTRU-HPS-2048-677", .hps, 677, 11⟩
def hps4096821 : Params := ⟨"NTRU-HPS-4096-821", .hps, 821, 12⟩
def hrss701 : Params := ⟨"NTRU-HRSS-701", .hrss, 701, 13⟩

abbrev Poly := Array Int

namespace Params
variable (P : Params)

def q : Nat := 2 ^ P.logq
/-- §1.3.2: the weight `q/8 - 2` of `L_g` and `L_m` for ntru-hps. -/
def weight : Nat := P.q / 8 - 2

/-! §1.5: derived constants, in bytes. -/
def sampleIidBytes : Nat := P.n - 1
def sampleFixedTypeBytes : Nat := (30 * (P.n - 1) + 7) / 8
def sampleKeyBytes : Nat :=
  match P.kind with
  | .hps => P.sampleIidBytes + P.sampleFixedTypeBytes
  | .hrss => 2 * P.sampleIidBytes
def samplePlaintextBytes : Nat := P.sampleKeyBytes
def packedS3Bytes : Nat := (P.n - 1 + 4) / 5
def packedSqBytes : Nat := ((P.n - 1) * P.logq + 7) / 8
def packedRq0Bytes : Nat := P.packedSqBytes
def dpkePrivateKeyBytes : Nat := 2 * P.packedS3Bytes + P.packedSqBytes
def dpkePlaintextBytes : Nat := 2 * P.packedS3Bytes
def kemPublicKeyBytes : Nat := P.packedRq0Bytes
def prfKeyBytes (_ : Params) : Nat := 32
def kemPrivateKeyBytes : Nat := P.dpkePrivateKeyBytes + P.prfKeyBytes
def kemCiphertextBytes : Nat := P.packedRq0Bytes

end Params

variable (P : Params)

/-! ## §1.2: reductions and canonical representatives -/

/-- `Rq(a)`: reduce modulo `(q, Φ1 Φn) = (q, x^n - 1)`, coefficients in `[-q/2, q/2)`. -/
def Rq (a : Poly) : Poly := (modXn1 P.n a).map (cmod · P.q)

/-- Reduce modulo `Φn`: subtract `a_{n-1} · Φn`, which clears the coefficient of `x^{n-1}`. -/
def modPhiN (a : Poly) : Poly :=
  let b := modXn1 P.n a
  (Array.range P.n).map fun i => if i = P.n - 1 then 0 else b[i]! - b[P.n - 1]!

/-- `Sq(a)`, `S3(a)`, `S2(a)`: reduce modulo `(m, Φn)`, canonical representatives. -/
def Sq (a : Poly) : Poly := (modPhiN P a).map (cmod · P.q)
def S3 (a : Poly) : Poly := (modPhiN P a).map (cmod · 3)
def S2 (a : Poly) : Poly := (modPhiN P a).map (umod · 2)

/-- `Φn = 1 + x + … + x^{n-1}` over `Z/m`. -/
def phiN : Array Nat := Array.replicate P.n 1

/-- Pad or cut to `n` coefficients. -/
def toN (a : Array Int) : Poly := (Array.range P.n).map fun i => a.getD i 0

/-! ## §1.8: encodings -/

/-- §1.8.3 pack_Rq0 and §1.8.5 pack_Sq: the first `n - 1` coefficients, `log q` bits each. -/
def packRq0 (a : Poly) : Bytes :=
  packBits P.logq ((Array.range (P.n - 1)).map fun i => umod (Rq P a)[i]! P.q)
def packSq (a : Poly) : Bytes :=
  packBits P.logq ((Array.range (P.n - 1)).map fun i => umod (Sq P a)[i]! P.q)

/-- §1.8.4 unpack_Rq0: `v = Σ c_i x^i - c_i x^{n-1}`, so the coefficients sum to zero. -/
def unpackRq0 (b : Bytes) : Poly :=
  let c := (unpackBits P.logq (P.n - 1) b).map Int.ofNat
  let s := c.foldl (· + ·) 0
  Rq P (c.push (-s))

/-- §1.8.6 unpack_Sq. -/
def unpackSq (b : Bytes) : Poly := Sq P ((unpackBits P.logq (P.n - 1) b).map Int.ofNat)

/-- §1.8.7 pack_S3: five coefficients of `S3(a)` per byte in radix 3, coefficients taken in
`{0, 1, 2}`. -/
def packS3 (a : Poly) : Bytes := Id.run do
  let v := (S3 P a).map (umod · 3)
  let mut out := ByteArray.emptyWithCapacity P.packedS3Bytes
  for i in [0:P.packedS3Bytes] do
    let mut x := 0
    for j in [0:5] do x := x + 3 ^ j * v.getD (5 * i + j) 0
    out := out.push x.toUInt8
  return out

/-- §1.8.8 unpack_S3. -/
def unpackS3 (b : Bytes) : Poly := Id.run do
  let mut v : Poly := Array.replicate (5 * P.packedS3Bytes) 0
  for i in [0:P.packedS3Bytes] do
    let x := b[i]!.toNat
    for j in [0:5] do v := v.set! (5 * i + j) ((x / 3 ^ j) % 3 : Nat)
  return S3 P v

/-! ## §1.9: arithmetic -/

/-- §1.9.1 S3_inverse: the inverse in `S/3`, a field because 3 has order `n - 1` mod `n`. -/
def S3inverse (a : Poly) : Poly :=
  match inverse 3 (a.map (umod · 3)) (phiN P) with
  | some b => S3 P (b.map Int.ofNat)
  | none => Array.replicate P.n 0

/-- §1.9.1 S2_inverse. -/
def S2inverse (a : Poly) : Poly :=
  match inverse 2 (a.map (umod · 2)) (phiN P) with
  | some b => S2 P (b.map Int.ofNat)
  | none => Array.replicate P.n 0

/-- §1.9.2 Sq_inverse: Newton iteration from the inverse mod 2, doubling the precision. -/
def Sqinverse (a : Poly) : Poly := Id.run do
  let mut v := S2 P (S2inverse P a)
  let mut t := 1
  for _ in [0:P.logq] do
    if t < P.logq then
      v := Sq P (mul v (sub #[2] (mul a v)))
      t := 2 * t
  return Sq P v

/-- §1.9.3 Lift. For ntru-hrss, `m / Φ1` in `S/3` uses `S3(1/Φ1)` from the note there. -/
def lift (m : Poly) : Poly :=
  match P.kind with
  | .hps => S3 P m
  | .hrss =>
    let invPhi1 : Poly := (Array.range P.n).map fun i =>
      if i = P.n - 1 then 0 else if P.n % 3 = 1 then (i : Int) else 1 - (i : Int)
    let b := S3 P (mul m (S3 P invPhi1))
    toN P (mul #[-1, 1] (Array.extract b 0 (P.n - 1)))

/-! ## §1.10: sampling -/

/-- §1.10.3 Ternary: byte `i` (bits `8i+1 … 8i+8`) is the coefficient of `x^i`, mod 3. -/
def ternary (b : Bytes) : Poly :=
  S3 P (toN P ((Array.range (P.n - 1)).map fun i => (b[i]!.toNat : Int)))

/-- §1.10.4 Ternary_Plus: flip the signs of the even coefficients if `Σ v_i v_{i+1} < 0`. -/
def ternaryPlus (b : Bytes) : Poly :=
  let v := ternary P b
  let t := (List.range (P.n - 1)).foldl (fun acc i => acc + v[i]! * v[i + 1]!) 0
  let s : Int := if t < 0 then -1 else 1
  S3 P ((Array.range P.n).map fun i => if i % 2 = 0 then s * v[i]! else v[i]!)

/-- Bits `k … k + 29` of `b`, least significant first, as an integer. -/
def bits30 (b : Bytes) (k : Nat) : Nat :=
  (List.range 30).foldl (fun acc j => acc + bit b (k + j) <<< j) 0

/-- The value of a 32-bit word read as a signed (two's complement) integer. -/
def asInt32 (x : Nat) : Int := if x < 2 ^ 31 then x else (x : Int) - 2 ^ 32

/-- §1.10.5 Fixed_Type: tag `q/16 - 1` entries with 1 and `q/16 - 1` with 2, sort, keep the
tags. The sort compares the 32-bit values as signed integers (see the module note). -/
def fixedType (b : Bytes) : Poly :=
  let A := (Array.range (P.n - 1)).map fun i =>
    let tag := if i < P.q / 16 - 1 then 1 else if i < P.q / 8 - 2 then 2 else 0
    tag + 4 * bits30 b (30 * i)
  let sorted := A.qsort (fun x y => asInt32 x < asInt32 y)
  S3 P (toN P (sorted.map fun x => ((x % 4 : Nat) : Int)))

/-- §1.10.1 Sample_fg. -/
def sampleFg (b : Bytes) : Poly × Poly :=
  let fb := b.slice 0 P.sampleIidBytes
  let gb := b.slice P.sampleIidBytes (P.sampleKeyBytes - P.sampleIidBytes)
  match P.kind with
  | .hps => (ternary P fb, fixedType P gb)
  | .hrss => (ternaryPlus P fb, toN P (mul #[-1, 1] (ternaryPlus P gb)))

/-- §1.10.2 Sample_rm. -/
def sampleRm (b : Bytes) : Poly × Poly :=
  let rb := b.slice 0 P.sampleIidBytes
  let mb := b.slice P.sampleIidBytes (P.samplePlaintextBytes - P.sampleIidBytes)
  match P.kind with
  | .hps => (ternary P rb, fixedType P mb)
  | .hrss => (ternary P rb, ternary P mb)

/-! ## §1.11: the DPKE -/

/-- §1.11.2 DPKE_Public_Key: `(h, hq)`. -/
def dpkePublicKey (f g : Poly) : Poly × Poly :=
  let G := scale 3 g
  let v0 := Sq P (mul G f)
  let v1 := Sqinverse P v0
  (Rq P (mul (mul v1 G) G), Rq P (mul (mul v1 f) f))

/-- §1.11.1 DPKE_Key_Pair: `(packed_private_key, packed_public_key)`. -/
def dpkeKeyPair (coins : Bytes) : Bytes × Bytes :=
  let (f, g) := sampleFg P coins
  let fp := S3inverse P f
  let (h, hq) := dpkePublicKey P f g
  (packS3 P f ++ packS3 P fp ++ packSq P hq, packRq0 P h)

/-- §1.11.3 DPKE_Encrypt. -/
def dpkeEncrypt (pk rm : Bytes) : Bytes :=
  let r := S3 P (unpackS3 P (rm.slice 0 P.packedS3Bytes))
  let m0 := unpackS3 P (rm.slice P.packedS3Bytes P.packedS3Bytes)
  let m1 := lift P m0
  let h := unpackRq0 P pk
  packRq0 P (add (mul r h) m1)

/-- `r ∈ L_r`: every coefficient ternary (see the module note on the zero polynomial). -/
def inLr (r : Poly) : Bool := r.all fun c => -1 ≤ c && c ≤ 1

/-- `m ∈ L_m`: for ntru-hps exactly `q/16 - 1` coefficients `+1` and as many `-1`. -/
def inLm (m : Poly) : Bool :=
  match P.kind with
  | .hps => (m.filter (· == 1)).size == P.q / 16 - 1 && (m.filter (· == -1)).size == P.q / 16 - 1
  | .hrss => true

/-- §1.11.4 note 2: the bits of the last ciphertext byte beyond `(n - 1) log q` are zero. -/
def unusedBitsZero (c : Bytes) : Bool :=
  let used := ((P.n - 1) * P.logq) % 8
  used = 0 || c[c.size - 1]!.toNat >>> used == 0

/-- §1.11.4 DPKE_Decrypt: `(packed_rm, fail)`. -/
def dpkeDecrypt (sk ct : Bytes) : Bytes × Bool :=
  let c := unpackRq0 P ct
  let f := S3 P (unpackS3 P (sk.slice 0 P.packedS3Bytes))
  let fp := unpackS3 P (sk.slice P.packedS3Bytes P.packedS3Bytes)
  let hq := unpackSq P (sk.slice (2 * P.packedS3Bytes) P.packedSqBytes)
  let v1 := Rq P (mul c f)
  let m0 := S3 P (mul v1 fp)
  let m1 := lift P m0
  let r := Sq P (mul (sub c m1) hq)
  let ok := inLr r && inLm P m0 && unusedBitsZero P ct
  (packS3 P r ++ packS3 P m0, !ok)

/-! ## §1.12: the KEM

Randomness is passed as the byte strings the reference requests, in order: key generation
asks for `fg_bits` and then `prf_key` (§1.12.1), encapsulation for `coins` (§1.12.2). -/

def hash (b : Bytes) : Bytes := Keccak.sha3_256 b

/-- §1.12.1 Key_Pair: `(packed_public_key, packed_private_key)`. -/
def keyPair (fgBits prfKey : Bytes) : Bytes × Bytes :=
  let (sk, pk) := dpkeKeyPair P fgBits
  (pk, sk ++ prfKey)

/-- §1.12.2 Encapsulate: `(packed_ciphertext, shared_key)`. -/
def encapsulate (pk coins : Bytes) : Bytes × Bytes :=
  let (r, m) := sampleRm P coins
  let rm := packS3 P r ++ packS3 P m
  (dpkeEncrypt P pk rm, hash rm)

/-- §1.12.3 Decapsulate. -/
def decapsulate (sk ct : Bytes) : Bytes :=
  let (rm, fail) := dpkeDecrypt P (sk.slice 0 P.dpkePrivateKeyBytes) ct
  let prfKey := sk.slice P.dpkePrivateKeyBytes P.prfKeyBytes
  if fail then hash (prfKey ++ ct) else hash rm

end KemSpec.NTRU
