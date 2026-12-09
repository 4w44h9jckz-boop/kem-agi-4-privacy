import KemSpec.Bytes

/-!
# Integer polynomials and polynomials over prime fields

Shared by the NTRU and Streamlined NTRU Prime specifications. A polynomial is an array of
coefficients, index `i` holding the coefficient of `x^i`. Integer polynomials use `Int`;
polynomials over `Z/m` (for a prime `m`) use `Nat` coefficients in `[0, m)`.

Inverses are computed with the extended Euclidean algorithm. The standards do not prescribe an
algorithm (the inverse is unique), and this one is deliberately different from the
constant-time divstep iteration the implementations use, so the two check each other.
-/

namespace KemSpec.Poly

/-- `x mod m` as the representative in `[-⌊m/2⌋, m - ⌊m/2⌋)`: for odd `m` that is
`{-(m-1)/2, …, (m-1)/2}`, for even `m` it is `{-m/2, …, m/2 - 1}`. -/
def cmod (x : Int) (m : Nat) : Int := (x + (m / 2 : Nat)) % (m : Int) - (m / 2 : Nat)

/-- `x mod m` in `[0, m)`. -/
def umod (x : Int) (m : Nat) : Nat := (x % (m : Int)).toNat

/-- The product in `Z[x]`, of length `a.size + b.size - 1`. -/
def mul (a b : Array Int) : Array Int := Id.run do
  let mut c := Array.replicate (a.size + b.size - 1) (0 : Int)
  for i in [0:a.size] do
    let ai := a[i]!
    if ai != 0 then
      for j in [0:b.size] do
        c := c.modify (i + j) (· + ai * b[j]!)
  return c

def add (a b : Array Int) : Array Int :=
  (Array.range (max a.size b.size)).map fun i => a.getD i 0 + b.getD i 0

def sub (a b : Array Int) : Array Int :=
  (Array.range (max a.size b.size)).map fun i => a.getD i 0 - b.getD i 0

def scale (c : Int) (a : Array Int) : Array Int := a.map (c * ·)

/-- Reduce modulo `x^n - 1`: the coefficient of `x^i` moves to `x^(i mod n)`. -/
def modXn1 (n : Nat) (a : Array Int) : Array Int := Id.run do
  let mut r := Array.replicate n (0 : Int)
  for i in [0:a.size] do
    r := r.modify (i % n) (· + a[i]!)
  return r

/-! ## Polynomials over `Z/m`, `m` prime -/

/-- `a^e mod m` by square and multiply (`e < 2^64`). -/
def powMod (a e m : Nat) : Nat := Id.run do
  let mut r := 1 % m
  let mut b := a % m
  for i in [0:64] do
    if (e >>> i) % 2 = 1 then r := r * b % m
    b := b * b % m
  return r

/-- Drop zero leading coefficients; the zero polynomial is `#[]`. -/
def trim (a : Array Nat) : Array Nat := Id.run do
  let mut a := a
  for _ in [0:a.size] do
    if a.size > 0 && a.back! == 0 then a := a.pop
  return a

def subF (m : Nat) (a b : Array Nat) : Array Nat :=
  trim ((Array.range (max a.size b.size)).map fun i => (a.getD i 0 + m - b.getD i 0 % m) % m)

def mulF (m : Nat) (a b : Array Nat) : Array Nat :=
  if a.size = 0 || b.size = 0 then #[] else
  trim ((mul (a.map Int.ofNat) (b.map Int.ofNat)).map fun x => umod x m)

/-- Division with remainder by a nonzero `b`: `a = quo · b + rem` with `deg rem < deg b`. -/
def divMod (m : Nat) (a b : Array Nat) : Array Nat × Array Nat := Id.run do
  let b := trim b
  let inv := powMod b.back! (m - 2) m
  let mut r := trim a
  let mut quo : Array Nat := Array.replicate (r.size + 1 - b.size) 0
  for _ in [0:a.size + 1] do
    if r.size ≥ b.size then
      let d := r.size - b.size
      let c := r.back! * inv % m
      quo := quo.set! d c
      for j in [0:b.size] do
        r := r.modify (d + j) fun x => (x + m - c * b[j]! % m) % m
      r := trim r
  return (trim quo, r)

/-- The inverse of `a` modulo `M` over `Z/m`, if `gcd(a, M) = 1`. Extended Euclid keeps
`s_i · a ≡ r_i (mod M)`; when `r_{i+1} = 0`, `r_i` is the gcd. -/
def inverse (m : Nat) (a M : Array Nat) : Option (Array Nat) := Id.run do
  let mut r0 := trim M
  let mut r1 := trim (a.map (· % m))
  let mut s0 : Array Nat := #[]
  let mut s1 : Array Nat := #[1]
  for _ in [0:M.size + a.size + 2] do
    if r1.size > 0 then
      let (qq, rr) := divMod m r0 r1
      let s2 := subF m s0 (mulF m qq s1)
      r0 := r1; r1 := rr
      s0 := s1; s1 := s2
  if r0.size != 1 then return none
  let c := powMod r0[0]! (m - 2) m
  return some (trim (s0.map (· * c % m)))

/-! ## Bit strings

FIPS 202 and both NTRU documents order the bits of a byte string least significant bit first. -/

/-- Bit `k` of a byte string, least significant bit of each byte first. -/
def bit (b : Bytes) (k : Nat) : Nat := ((b[k / 8]!.toNat) >>> (k % 8)) % 2

/-- Concatenate the `w`-bit little-endian forms of `vs`, zero-padded to whole bytes. -/
def packBits (w : Nat) (vs : Array Nat) : Bytes := Id.run do
  let nbits := w * vs.size
  let mut out := ByteArray.mk (Array.replicate ((nbits + 7) / 8) 0)
  for i in [0:vs.size] do
    for j in [0:w] do
      let k := w * i + j
      if (vs[i]! >>> j) % 2 = 1 then
        out := out.set! (k / 8) (out[k / 8]! ||| ((1 : UInt8) <<< (k % 8).toUInt8))
  return out

/-- The inverse of `packBits`: `cnt` values of `w` bits each. -/
def unpackBits (w cnt : Nat) (b : Bytes) : Array Nat :=
  (Array.range cnt).map fun i => (List.range w).foldl (fun acc j => acc + bit b (w * i + j) <<< j) 0

end KemSpec.Poly
