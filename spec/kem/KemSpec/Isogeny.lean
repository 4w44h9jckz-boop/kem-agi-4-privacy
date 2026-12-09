import KemSpec.Bytes

/-!
# CSIDH

W. Castryck, T. Lange, C. Martindale, L. Panny, J. Renes, "CSIDH: An Efficient Post-Quantum
Commutative Group Action", Asiacrypt 2018, ePrint 2018/383 (version 2018-11-18, the copy on
csidh.isogeny.org). Section numbers below refer to that paper.

* §4 "Parameters": `p = 4 · ℓ₁ ⋯ ℓₙ − 1` with small distinct odd primes `ℓᵢ`, base curve
  `E₀ : y² = x³ + x`. Every curve is a Montgomery curve `E_A : y² = x³ + A x² + x` over `F_p`.
* §6 "Non-interactive key exchange": a private key is `(e₁, …, eₙ)` with `eᵢ ∈ {−m, …, m}`,
  the public key is the coefficient `A` of `[𝔩₁^e₁ ⋯ 𝔩ₙ^eₙ] E₀`, and the shared secret is the
  coefficient of `[a] E_B` after checking that `E_B` is smooth (`B ∉ {±2}`) and supersingular.
* §5 Algorithm 1: verifying supersingularity.
* §8 Algorithm 2: evaluating the class-group action, with the codomain coefficient of an
  `ℓ`-isogeny from Renes [54, Prop. 1] as §8 states it, `τ(A − 3σ)`, and the image of a point from
  Costello–Hisil [15, Thm. 1] (`φ(x) = x ∏_{T ∈ ⟨K⟩ \ {0}} (x x_T − 1)/(x − x_T)`).

The paper's algorithms sample random points. The results do not depend on which points are
drawn (only the running time does), so this specification draws them deterministically: the
`t`-th point it needs has `x = t + 2`.

Everything is `Nat` arithmetic modulo `p`. Points are `x`-only projective pairs `(X : Z)`, with
`Z = 0` the point at infinity.

What the paper leaves to the implementation, taken from the authors' reference implementation
(csidh.isogeny.org, version 20261201): the byte encoding of `A` (little-endian, in 64-bit
words), and how private exponents are drawn from random bytes (`privateOfRandom`).
-/

namespace KemSpec.CSIDH

structure Params where
  name : String
  /-- `ℓ₁, …, ℓₙ`, small distinct odd primes (§4 "Parameters"). -/
  primes : List Nat
  /-- Private exponents lie in `{−m, …, m}` (§4 "Sampling from the class group", §6). -/
  m : Nat

namespace Params

def prod (P : Params) : Nat := P.primes.foldl (· * ·) 1

/-- `p = 4 · ℓ₁ ⋯ ℓₙ − 1` (§4 "Parameters"). -/
def p (P : Params) : Nat := 4 * P.prod - 1

def n (P : Params) : Nat := P.primes.length

/-- Number of 64-bit words of the reference implementation's field elements. -/
def limbs (P : Params) : Nat := (Nat.log2 P.p + 64) / 64

/-- Length in bytes of an encoded public key or shared secret. -/
def byteLen (P : Params) : Nat := 8 * P.limbs

end Params

/-- Primality by trial division (for building the parameter lists). -/
def isPrime (n : Nat) : Bool :=
  n ≥ 2 && (List.range n).all fun d => d < 2 || d * d > n || n % d ≠ 0

/-- The smallest `k` odd primes (searched below `bound`). -/
def smallOddPrimes (k bound : Nat) : List Nat :=
  ((List.range bound).filter fun q => q % 2 = 1 && isPrime q).take k

/-- CSIDH-512 (§8.1): `ℓ₁, …, ℓ₇₃` are the smallest 73 odd primes and `ℓ₇₄ = 587`; `m = 5`
(§1 "Why supersingular?": `log₂ 11⁷⁴ ≈ 256`). -/
def csidh512 : Params := ⟨"CSIDH-512", smallOddPrimes 73 400 ++ [587], 5⟩

/-- CSIDH-1024 as the reference implementation defines it (directory `p1024/`, `params.h`:
`NUM_PRIMES 130`, `MAX_EXPONENT 2`, and `constants.c`): the smallest 129 odd primes and 983,
`m = 2`. The paper names CSIDH-1024 as a size (§7, the table of quantum security estimates) but
does not list its primes. -/
def csidh1024 : Params := ⟨"CSIDH-1024", smallOddPrimes 129 740 ++ [983], 2⟩

/-- A toy parameter set for running the constant-time implementation in the interpreter, which
is far too slow for CSIDH-512 (not secure). The smallest 18 odd primes and 71 give
`p = 4 · 3 ⋯ 67 · 71 − 1`, a 90-bit prime; `m = 2`. -/
def toy : Params := ⟨"CSIDH-toy-90", smallOddPrimes 18 70 ++ [71], 2⟩

/-! ## The field `F_p` -/

section Field
variable (p : Nat)

def fadd (a b : Nat) : Nat := (a + b) % p
def fsub (a b : Nat) : Nat := (a + p - b % p) % p
def fmul (a b : Nat) : Nat := a * b % p

/-- `a ^ e mod p`, square and multiply over the bits of `e`. -/
def fpow (a e : Nat) : Nat := Id.run do
  let mut r := 1 % p
  let mut b := a % p
  let mut e := e
  for _ in [0:Nat.log2 e + 1] do
    if e % 2 = 1 then r := r * b % p
    b := b * b % p
    e := e / 2
  return r

/-- `a⁻¹ = a ^ (p − 2)`; `0` for `a = 0`. -/
def finv (a : Nat) : Nat := fpow p a (p - 2)

/-- Euler's criterion: `a` is a square in `F_p` (counting `0` as a square). -/
def isSquare (a : Nat) : Bool := fpow p a ((p - 1) / 2) ≠ p - 1

end Field

/-! ## `x`-only arithmetic on `E_A` (Montgomery 1987; the paper's §8 "Montgomery curves")

A curve is given by `A` and `a24 = (A + 2) / 4`. -/

structure Pt where
  X : Nat
  Z : Nat
  deriving Repr, BEq, Inhabited

def Pt.inf : Pt := ⟨1, 0⟩

section Curve
variable (p : Nat)

def isInf (P : Pt) : Bool := P.Z % p = 0

def a24Of (A : Nat) : Nat := fmul p (A + 2) (finv p 4)

/-- `x([2]P)`. -/
def xDBL (a24 : Nat) (P : Pt) : Pt :=
  let t := fmul p (fadd p P.X P.Z) (fadd p P.X P.Z)
  let s := fmul p (fsub p P.X P.Z) (fsub p P.X P.Z)
  let d := fsub p t s  -- 4XZ
  ⟨fmul p t s, fmul p d (fadd p s (fmul p a24 d))⟩

/-- `x(P + Q)` from `x(P)`, `x(Q)` and `x(P − Q)`. -/
def xADD (P Q D : Pt) : Pt :=
  let u := fmul p (fsub p P.X P.Z) (fadd p Q.X Q.Z)
  let v := fmul p (fadd p P.X P.Z) (fsub p Q.X Q.Z)
  ⟨fmul p D.Z (fmul p (fadd p u v) (fadd p u v)), fmul p D.X (fmul p (fsub p u v) (fsub p u v))⟩

/-- `x([k]P)`, by the Montgomery ladder over the bits of `k`. Valid for `x(P) ≠ 0`. -/
def xMUL (a24 : Nat) (k : Nat) (P : Pt) : Pt := Id.run do
  let mut r0 := Pt.inf
  let mut r1 := P
  for j in [0:Nat.log2 k + 1] do
    if k.testBit (Nat.log2 k - j) then
      r0 := xADD p r0 r1 P
      r1 := xDBL p a24 r1
    else
      r1 := xADD p r0 r1 P
      r0 := xDBL p a24 r0
  return r0

/-- `x([1]K), …, x([ℓ − 1]K)`. -/
def kernelPoints (a24 : Nat) (K : Pt) (ℓ : Nat) : List Pt := Id.run do
  let mut pts : Array Pt := #[K]
  let mut prev := K
  let mut cur := xDBL p a24 K
  for _ in [2:ℓ] do
    pts := pts.push cur
    let nxt := xADD p cur K prev
    prev := cur
    cur := nxt
  return pts.toList

/-- An `ℓ`-isogeny `φ : E_A → E_B` with kernel `⟨K⟩`, `K` of order `ℓ` (§8 "Montgomery
curves"): `B = τ (A − 3σ)` with `τ = ∏ x_T`, `σ = ∑ (x_T − 1/x_T)` over the `ℓ − 1` nonzero
points `T` of `⟨K⟩` (Renes, Prop. 1). Returns `B` and the images of `Qs`:
`φ(x) = x ∏ (x x_T − 1)/(x − x_T)` (Costello–Hisil, Thm. 1), written projectively as
`(X ∏ (X X_T − Z Z_T) : Z ∏ (X Z_T − Z X_T))`. -/
def isogeny (A a24 : Nat) (K : Pt) (ℓ : Nat) (Qs : List Pt) : Nat × List Pt :=
  let ts := kernelPoints p a24 K ℓ
  -- τ = ∏ X_T / ∏ Z_T; σ = σn / σd with x − 1/x = (X² − Z²)/(XZ)
  let tn := ts.foldl (fun acc T => fmul p acc T.X) 1
  let td := ts.foldl (fun acc T => fmul p acc T.Z) 1
  let (sn, sd) := ts.foldl (fun (sn, sd) T =>
    let xz := fmul p T.X T.Z
    (fadd p (fmul p sn xz) (fmul p sd (fsub p (fmul p T.X T.X) (fmul p T.Z T.Z))), fmul p sd xz))
    (0, 1)
  -- B = (tn/td) (A − 3 sn/sd) = tn (A sd − 3 sn) / (td sd)
  let B := fmul p (fmul p tn (fsub p (fmul p A sd) (fmul p 3 sn))) (finv p (fmul p td sd))
  let img (Q : Pt) : Pt :=
    ts.foldl (fun R T =>
      ⟨fmul p R.X (fsub p (fmul p Q.X T.X) (fmul p Q.Z T.Z)),
       fmul p R.Z (fsub p (fmul p Q.X T.Z) (fmul p Q.Z T.X))⟩) Q
  (B, Qs.map img)

end Curve

/-! ## Algorithm 2: the class-group action -/

/-- The `t`-th sampled `x`-coordinate. -/
def sampleX (t : Nat) : Nat := t + 2

/-- `[𝔩₁^e₁ ⋯ 𝔩ₙ^eₙ] E_A`, §8 Algorithm 2. `none` if `fuel` rounds do not suffice. -/
def action (P : Params) (A : Nat) (e : List Int) (fuel : Nat := 1000) : Option Nat := Id.run do
  let p := P.p
  let ls := P.primes.toArray
  let mut A := A
  let mut es := e.toArray
  for t in [0:fuel] do
    if es.all (· = 0) then return some A
    -- Sample x; s = +1 if x³ + Ax² + x is a square, else −1.
    let x := sampleX t
    let s : Int := if isSquare p (fmul p x (fadd p (fmul p x x) (fadd p (fmul p A x) 1))) then 1 else -1
    -- S = {i | eᵢ ≠ 0, sign(eᵢ) = s}
    let S := (List.range ls.size).filter fun i => es[i]! ≠ 0 && (es[i]! > 0) == (s > 0)
    if S.isEmpty then continue
    let mut k := S.foldl (fun k i => k * ls[i]!) 1
    let mut a24 := a24Of p A
    let mut Q := xMUL p a24 ((p + 1) / k) ⟨x, 1⟩
    for i in S do
      let R := xMUL p a24 (k / ls[i]!) Q
      if isInf p R then continue
      let (B, imgs) := isogeny p A a24 R ls[i]! [Q]
      A := B
      a24 := a24Of p A
      Q := imgs.headD Pt.inf
      k := k / ls[i]!
      es := es.set! i (es[i]! - s)
  return if es.all (· = 0) then some A else none

/-! ## Algorithm 1: verifying supersingularity, and public-key validation -/

/-- §5 Algorithm 1 on `E_A`, trying the points `sampleX 0, 1, …` until one is conclusive.
`d > 4√p` is tested as `d² > 16 p`. -/
def supersingular (P : Params) (A : Nat) (fuel : Nat := 16) : Bool := Id.run do
  let p := P.p
  let a24 := a24Of p A
  for t in [0:fuel] do
    let Pt0 : Pt := ⟨sampleX t, 1⟩
    let mut d := 1
    for ℓ in P.primes do
      let Qi := xMUL p a24 ((p + 1) / ℓ) Pt0
      if !isInf p (xMUL p a24 ℓ Qi) then return false  -- #E(F_p) ∤ p + 1: ordinary
      if !isInf p Qi then d := d * ℓ                    -- ℓ divides the order of P
      if d * d > 16 * p then return true
  return false

/-- §6 "Key exchange": a public key `B` is accepted if `B ∈ F_p`, `B ∉ {±2}` (smooth) and
`E_B` is supersingular. -/
def validate (P : Params) (B : Nat) : Bool :=
  B < P.p && B ≠ 2 && B ≠ P.p - 2 && supersingular P B

/-! ## Encodings and the key-exchange API -/

def natOfLE (b : Bytes) : Nat := b.data.foldr (fun x acc => acc * 256 + x.toNat) 0

def leOfNat (len : Nat) (x : Nat) : Bytes :=
  ⟨Array.ofFn (n := len) fun i => (x / 256 ^ i.val % 256).toUInt8⟩

/-- Private exponents from random bytes, as the reference implementation draws them
(`csidh_private`): each request is 64 bytes; each byte gives two 4-bit values, low nibble first,
read as signed (`−8 … 7`) and kept if in `{−m, …, m}`, until `n` are kept. `none` if the
requests run out first. -/
def privateOfRandom (P : Params) (reqs : List Bytes) : Option (List Int) := Id.run do
  let mut out : Array Int := #[]
  for buf in reqs do
    for j in [0:2 * buf.size] do
      if out.size < P.n then
        let nib := (buf[j / 2]!.toNat >>> (4 * (j % 2))) % 16
        let v : Int := if nib ≥ 8 then (nib : Int) - 16 else nib
        if v.natAbs ≤ P.m then out := out.push v
  return if out.size = P.n then some out.toList else none

/-- Key generation: the private key and the encoded public key `[a] E₀` (`E₀` has `A = 0`). -/
def keygen (P : Params) (reqs : List Bytes) : Option (List Int × Bytes) := do
  let e ← privateOfRandom P reqs
  let A ← action P 0 e
  return (e, leOfNat P.byteLen A)

/-- The shared secret `[a] E_B` for an encoded public key `B`; `none` if `B` is rejected. -/
def shared (P : Params) (e : List Int) (pk : Bytes) : Option Bytes := do
  let B := natOfLE pk
  if !validate P B then none
  let S ← action P B e
  return leOfNat P.byteLen S

end KemSpec.CSIDH
