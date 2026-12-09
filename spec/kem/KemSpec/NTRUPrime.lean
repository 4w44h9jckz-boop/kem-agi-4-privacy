import KemSpec.SHA512
import KemSpec.NTRU.Poly

/-!
# Streamlined NTRU Prime (NIST round 3)

Written from "NTRU Prime: round 3" (D. J. Bernstein, B. B. Brumley, M.-S. Chen,
C. Chuengsatiansup, T. Lange, A. Marotzke, B.-Y. Peng, N. Tuveri, C. van Vredendaal,
B.-Y. Yang), 7 October 2020. Section numbers below are that document's. Parameter set
`kem/sntrup761` (§3.5): `p = 761`, `q = 4591`, `w = 286`.

Polynomials in `R = Z[x]/(x^p - x - 1)` are arrays of `p` integers; elements of `R/q` and
`R/3` use the representatives `{-(q-1)/2, …, (q-1)/2}` and `{-1, 0, 1}`.

The document leaves open how key generation and encapsulation turn random bytes into a uniform
small `g` and uniform `r, f ∈ Short` (§2.3.2, §2.3.7). The test vectors fix it, and this file
follows the reference: a small coefficient is `⌊3 L / 2^30⌋ - 1` for a 30-bit `L`; a `Short`
element is drawn exactly as §3.3 draws `HashShort`, from `p` little-endian 32-bit words (clear
bit 0 of the first `w`, set bit 0 and clear bit 1 of the rest, sort, reduce mod 4, subtract 1).
The randomness arrives as the byte strings the reference requests, in order: key generation asks
`4p` bytes for each candidate `g` until one is invertible in `R/3`, then `4p` bytes for `f`, then
`⌈p/4⌉` bytes for `ρ`; encapsulation asks `4p` bytes for `r`.
-/

namespace KemSpec.NTRUPrime
open KemSpec.Poly

structure Params where
  name : String
  p : Nat
  q : Nat
  w : Nat
  deriving Repr

def sntrup761 : Params := ⟨"sntrup761", 761, 4591, 286⟩

abbrev Poly := Array Int

namespace Params
variable (P : Params)
def q12 : Nat := (P.q - 1) / 2
/-- `⌈p/4⌉`: the length of an encoded small element (§3.1). -/
def smallBytes : Nat := (P.p + 3) / 4
end Params

variable (P : Params)

/-! ## §2.1: the rings -/

/-- Reduce an integer polynomial modulo `x^p - x - 1`: `x^i = x^{i-p} (x + 1)` for `i ≥ p`,
from the top down. -/
def modR (a : Poly) : Poly := Id.run do
  let mut c := a
  for k in [0:a.size] do
    let i := a.size - 1 - k
    if i ≥ P.p then
      let ci := c[i]!
      c := (c.modify (i - P.p) (· + ci)).modify (i - P.p + 1) (· + ci)
  return (Array.range P.p).map fun i => c.getD i 0

def Rq (a : Poly) : Poly := (modR P a).map (cmod · P.q)
def R3 (a : Poly) : Poly := (modR P a).map (cmod · 3)

/-- `x^p - x - 1` with coefficients in `Z/m`. -/
def modulus (m : Nat) : Array Nat :=
  (Array.range (P.p + 1)).map fun i => if i = P.p then 1 else if i ≤ 1 then m - 1 else 0

/-- `1/a` in `R/m` for `m ∈ {3, q}`, if `a` is invertible. -/
def recip (m : Nat) (a : Poly) : Option Poly :=
  (inverse m (a.map (umod · m)) (modulus P m)).map fun b =>
    (Array.range P.p).map fun i => cmod (b.getD i 0 : Int) m

/-- Weight: the number of nonzero coefficients. -/
def weight (a : Poly) : Nat := (a.filter (· != 0)).size

/-- `Round` (§2.1): each coefficient to the nearest multiple of 3. For
`a ∈ {-(q-1)/2, …, (q-1)/2}`, that is `a - (a mods 3)`. -/
def round (a : Poly) : Poly := a.map fun x => x - cmod x 3

/-! ## §2.3.2–§2.3.4: Streamlined NTRU Prime Core -/

/-- §2.3.2 KeyGen, given an invertible small `g` and `f ∈ Short`:
`h = g/(3f)` in `R/q`, and the secret key `(f, 1/g)`. -/
def keyGenCore (g f : Poly) : Poly × Poly × Poly :=
  let finv3 := (recip P P.q (f.map (3 * ·))).getD #[]
  let ginv := (recip P 3 g).getD #[]
  (Rq P (Poly.mul finv3 g), f, ginv)

/-- §2.3.3 Encrypt: `Round(h r)`. -/
def encrypt (r h : Poly) : Poly := round (Rq P (Poly.mul h r))

/-- §2.3.4 Decrypt. -/
def decrypt (c f v : Poly) : Poly :=
  let e := R3 P (Rq P (Poly.mul (f.map (3 * ·)) c))
  let r' := R3 P (Poly.mul e v)
  if weight r' = P.w then r'
  else (Array.range P.p).map fun i => if i < P.w then 1 else 0

/-! ## §3.1: encodings -/

/-- Figure 1, Encode. `M` holds the moduli, `0 ≤ R[i] < M[i] < 2^14`. The recursion halves
the length, so `fuel` (any bound on the number of levels) only has to exceed `log2 n + 1`. -/
def encode : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, R, M =>
    match M with
    | [] => []
    | [m0] => Id.run do
      let mut S := []
      let mut r := R.headD 0
      let mut m := m0
      for _ in [0:4] do
        if m > 1 then
          S := S ++ [r % 256]; r := r / 256; m := (m + 255) / 256
      return S
    | _ => Id.run do
      let Ra := R.toArray; let Ma := M.toArray
      let mut S := []
      let mut R2 := []
      let mut M2 := []
      for k in [0:M.length / 2] do
        let i := 2 * k
        let mut m := Ma[i]! * Ma[i + 1]!
        let mut r := Ra[i]! + Ma[i]! * Ra[i + 1]!
        for _ in [0:4] do
          if m ≥ 16384 then
            S := S ++ [r % 256]; r := r / 256; m := (m + 255) / 256
        R2 := R2 ++ [r]; M2 := M2 ++ [m]
      if M.length % 2 = 1 then
        R2 := R2 ++ [Ra[M.length - 1]!]; M2 := M2 ++ [Ma[M.length - 1]!]
      return S ++ encode fuel R2 M2

/-- Figure 2, Decode. -/
def decode : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, S, M =>
    match M with
    | [] => []
    | [m0] =>
      let x := (S.zipIdx.map fun (s, i) => s * 256 ^ i).foldl (· + ·) 0
      [x % m0]
    | _ => Id.run do
      let Sa := S.toArray; let Ma := M.toArray
      let mut k := 0
      let mut bottom : Array (Nat × Nat) := #[]
      let mut M2 := []
      for j in [0:M.length / 2] do
        let i := 2 * j
        let mut m := Ma[i]! * Ma[i + 1]!
        let mut r := 0
        let mut t := 1
        for _ in [0:4] do
          if m ≥ 16384 then
            r := r + Sa[k]! * t; t := t * 256; k := k + 1; m := (m + 255) / 256
        bottom := bottom.push (r, t)
        M2 := M2 ++ [m]
      if M.length % 2 = 1 then M2 := M2 ++ [Ma[M.length - 1]!]
      let R2 := (decode fuel (S.drop k) M2).toArray
      let mut R := []
      for j in [0:M.length / 2] do
        let i := 2 * j
        let (r0, t) := bottom[j]!
        let r := r0 + t * R2[j]!
        R := R ++ [r % Ma[i]!, (r / Ma[i]!) % Ma[i + 1]!]
      if M.length % 2 = 1 then R := R ++ [R2[R2.size - 1]!]
      return R

def bytesOf (l : List Nat) : Bytes := ⟨(l.map Nat.toUInt8).toArray⟩
def natsOf (b : Bytes) : List Nat := b.data.toList.map UInt8.toNat

/-- Encoding of field elements (§3.1): add `(q-1)/2`, `Encode` with `M = (q, …, q)`. -/
def rqEncode (a : Poly) : Bytes :=
  bytesOf (encode 32 (a.toList.map fun x => (x + (P.q12 : Int)).toNat) (List.replicate P.p P.q))

def rqDecode (b : Bytes) : Poly :=
  ((decode 32 (natsOf b) (List.replicate P.p P.q)).map fun (x : Nat) => (x : Int) - (P.q12 : Int)).toArray

/-- Encoding of rounded field elements (§3.1): add `(q-1)/2`, divide by 3, `Encode` with
`M = ((q-1)/3 + 1, …)`. -/
def roundedEncode (a : Poly) : Bytes :=
  bytesOf (encode 32 (a.toList.map fun x => ((x + (P.q12 : Int)) / 3).toNat)
    (List.replicate P.p ((P.q - 1) / 3 + 1)))

def roundedDecode (b : Bytes) : Poly :=
  ((decode 32 (natsOf b) (List.replicate P.p ((P.q - 1) / 3 + 1))).map
    fun (x : Nat) => 3 * (x : Int) - (P.q12 : Int)).toArray

/-- Encoding of small ring elements (§3.1): add 1, four coefficients per byte in radix 4. -/
def smallEncode (a : Poly) : Bytes := Id.run do
  let mut out := ByteArray.emptyWithCapacity P.smallBytes
  for i in [0:P.smallBytes] do
    let mut x := 0
    for j in [0:4] do x := x + 4 ^ j * (a.getD (4 * i + j) (-1) + 1).toNat
    out := out.push x.toUInt8
  return out

def smallDecode (b : Bytes) : Poly :=
  (Array.range P.p).map fun i => (((b[i / 4]!.toNat >>> (2 * (i % 4))) % 4 : Nat) : Int) - 1

/-! ## §3.1–§3.2: hashing -/

/-- `Hash_b(z)`: the first 32 bytes of SHA-512 of the byte `b` followed by `z`. -/
def hashB (b : Nat) (z : Bytes) : Bytes := (SHA512.sha512 (ByteArray.mk #[b.toUInt8] ++ z)).extract 0 32

/-- `HashConfirm(r, K) = Hash_2(Hash_3(r), Hash_4(K))`, given the cached `Hash_4(K)`. -/
def hashConfirm (rEnc cache : Bytes) : Bytes := hashB 2 (hashB 3 rEnc ++ cache)

/-- `HashSession(b, y, z) = Hash_b(Hash_3(y), z)`. -/
def hashSession (b : Nat) (y z : Bytes) : Bytes := hashB b (hashB 3 y ++ z)

/-! ## Turning random bytes into small elements (see the module note) -/

def word32 (b : Bytes) (i : Nat) : Nat :=
  b[4 * i]!.toNat + 256 * b[4 * i + 1]!.toNat + 65536 * b[4 * i + 2]!.toNat +
    16777216 * b[4 * i + 3]!.toNat

/-- A uniform small element: `⌊3 (L mod 2^30) / 2^30⌋ - 1` per coefficient. -/
def smallRandom (b : Bytes) : Poly :=
  (Array.range P.p).map fun i => (((word32 b i % 2 ^ 30) * 3 / 2 ^ 30 : Nat) : Int) - 1

/-- A uniform element of `Short`, by sorting tagged random words (§3.3, HashShort). -/
def shortRandom (b : Bytes) : Poly :=
  let L := (Array.range P.p).map fun i =>
    let x := word32 b i
    if i < P.w then x - x % 2 else x - x % 4 + 1
  (L.qsort (· < ·)).map fun x => ((x % 4 : Nat) : Int) - 1

/-! ## §2.3.6–§2.3.8: the KEM -/

/-- §2.3.6 KeyGen': `(pk, sk)` with `sk = (f, 1/g) ‖ pk ‖ ρ ‖ Hash_4(pk)`; `none` if the
randomness runs out before an invertible `g`. -/
def keyGen (rand : List Bytes) : Option (Bytes × Bytes) := Id.run do
  let mut rest := rand
  for _ in [0:rand.length] do
    match rest with
    | gb :: fb :: rho :: more =>
      let g := smallRandom P gb
      if (recip P 3 g).isSome then
        let f := shortRandom P fb
        let (h, f, v) := keyGenCore P g f
        let pk := rqEncode P h
        return some (pk, smallEncode P f ++ smallEncode P v ++ pk ++ rho ++ hashB 4 pk)
      rest := fb :: rho :: more
    | _ => return none
  return none

/-- The ciphertext `C = (c, HashConfirm(r, K))` for `r` (§2.3.7). -/
def hide (r : Poly) (pk cache : Bytes) : Bytes × Bytes :=
  let rEnc := smallEncode P r
  let c := encrypt P r (rqDecode P pk)
  (roundedEncode P c ++ hashConfirm rEnc cache, rEnc)

/-- §2.3.7 Encap: `(C, HashSession(1, r, C))`. -/
def encap (pk rb : Bytes) : Bytes × Bytes :=
  let (C, rEnc) := hide P (shortRandom P rb) pk (hashB 4 pk)
  (C, hashSession 1 rEnc C)

/-- §2.3.8 Decap. -/
def decap (sk C : Bytes) : Bytes :=
  let sb := P.smallBytes
  let f := smallDecode P (sk.slice 0 sb)
  let v := smallDecode P (sk.slice sb sb)
  let pkLen := sk.size - 3 * sb - 32
  let pk := sk.slice (2 * sb) pkLen
  let rho := sk.slice (2 * sb + pkLen) sb
  let cache := sk.slice (3 * sb + pkLen) 32
  let c := roundedDecode P (C.slice 0 (C.size - 32))
  let r' := decrypt P c f v
  let (C', rEnc) := hide P r' pk cache
  if C' == C then hashSession 1 rEnc C else hashSession 0 rho C

end KemSpec.NTRUPrime
