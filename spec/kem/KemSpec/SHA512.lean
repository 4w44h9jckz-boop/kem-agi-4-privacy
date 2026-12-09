import KemSpec.Bytes

/-!
# SHA-512 (FIPS 180-4)

Words are 64-bit (`UInt64`), big-endian in the message (FIPS 180-4 §3.1). The constants are
computed as the standard defines them rather than copied from a table: the initial hash value
(§5.3.5) is the first 64 bits of the fractional parts of the square roots of the first eight
primes, and the round constants (§4.2.3) are the first 64 bits of the fractional parts of the
cube roots of the first eighty primes.
-/

namespace KemSpec.SHA512

/-- The first `k` primes, by trial division (`k` is at most 80 here). -/
def primes (k : Nat) : List Nat := Id.run do
  let mut ps : Array Nat := #[]
  let mut n := 2
  for _ in [0:20 * k + 10] do
    if ps.size < k then
      if ps.all (fun p => n % p ≠ 0) then ps := ps.push n
    n := n + 1
  return ps.toList

/-- The largest `r < 2^bits` with `r ^ e ≤ x`, found bit by bit from the top. -/
def iroot (e bits x : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [0:bits] do
    let c := r ||| (1 <<< (bits - 1 - i))
    if c ^ e ≤ x then r := c
  return r

/-- The first 64 bits of the fractional part of `p^(1/e)`: `⌊(p · 2^(64e))^(1/e)⌋ mod 2^64`. -/
def fracRoot (e p : Nat) : UInt64 := (iroot e 72 (p * 2 ^ (64 * e))).toUInt64

/-- §5.3.5: the initial hash value `H(0)`. -/
def H0 : Array UInt64 := ((primes 8).map (fracRoot 2)).toArray

/-- §4.2.3: the constants `K_0 … K_79`. -/
def K : Array UInt64 := ((primes 80).map (fracRoot 3)).toArray

/-- §3.2: `ROTR^n(x)` for `0 < n < 64`. -/
def rotr (x : UInt64) (n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

/-! §4.1.3: the six logical functions. -/
def ch (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bigSigma0 (x : UInt64) : UInt64 := rotr x 28 ^^^ rotr x 34 ^^^ rotr x 39
def bigSigma1 (x : UInt64) : UInt64 := rotr x 14 ^^^ rotr x 18 ^^^ rotr x 41
def smallSigma0 (x : UInt64) : UInt64 := rotr x 1 ^^^ rotr x 8 ^^^ (x >>> 7)
def smallSigma1 (x : UInt64) : UInt64 := rotr x 19 ^^^ rotr x 61 ^^^ (x >>> 6)

/-- §5.1.2: append the bit 1, then zeros, then the message length in bits as a 128-bit
big-endian integer, so that the total is a multiple of 1024 bits. -/
def pad (m : Bytes) : Bytes := Id.run do
  let l := m.size
  -- k zero bytes after 0x80 with l + 1 + k ≡ 112 (mod 128)
  let k := (128 + 112 - (l + 1) % 128) % 128
  let mut p := m.push 0x80
  for _ in [0:k] do p := p.push 0
  let bits := 8 * l
  for i in [0:16] do p := p.push ((bits >>> (8 * (15 - i))) % 256).toUInt8
  return p

/-- Big-endian word `j` of a 128-byte block (§5.2.2). -/
def word (blk : Bytes) (j : Nat) : UInt64 := Id.run do
  let mut w : UInt64 := 0
  for i in [0:8] do w := (w <<< 8) ||| blk[8 * j + i]!.toUInt64
  return w

/-- §6.4.2: process one block. -/
def compress (H : Array UInt64) (blk : Bytes) : Array UInt64 := Id.run do
  -- step 1: the message schedule
  let mut W : Array UInt64 := (Array.range 16).map (word blk)
  for t in [16:80] do
    W := W.push (smallSigma1 W[t - 2]! + W[t - 7]! + smallSigma0 W[t - 15]! + W[t - 16]!)
  -- steps 2 and 3
  let mut a := H[0]!; let mut b := H[1]!; let mut c := H[2]!; let mut d := H[3]!
  let mut e := H[4]!; let mut f := H[5]!; let mut g := H[6]!; let mut h := H[7]!
  for t in [0:80] do
    let t1 := h + bigSigma1 e + ch e f g + K[t]! + W[t]!
    let t2 := bigSigma0 a + maj a b c
    h := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
  -- step 4
  return #[H[0]! + a, H[1]! + b, H[2]! + c, H[3]! + d, H[4]! + e, H[5]! + f, H[6]! + g, H[7]! + h]

/-- §6.4: SHA-512 of a byte string; the digest is `H(N)` written big-endian. -/
def sha512 (m : Bytes) : Bytes := Id.run do
  let p := pad m
  let mut H := H0
  for i in [0:p.size / 128] do
    H := compress H (p.extract (128 * i) (128 * i + 128))
  let mut out := ByteArray.emptyWithCapacity 64
  for j in [0:64] do out := out.push (H[j / 8]! >>> (8 * (7 - j % 8)).toUInt64).toUInt8
  return out

end KemSpec.SHA512
