import KemSpec.Bytes

/-!
# X25519 (RFC 7748)

The X25519 function of A. Langley, M. Hamburg and S. Turner, "Elliptic Curves for Security",
RFC 7748 (January 2016), section 5, written over `Nat` with every field operation reduced
modulo `p = 2^255 - 19`. The decoding and encoding functions follow the Python code of
section 5; the scalar multiplication follows the Montgomery ladder of section 5 step by step.

This is the classical half of X-Wing; `publicKey` and `sharedSecret` are the Diffie-Hellman
use of section 6.1.
-/

namespace KemSpec.X25519

/-- Section 4.1: the field prime. -/
def p : Nat := 2 ^ 255 - 19

/-- Section 5: `bits = 255` for X25519. -/
def bits : Nat := 255

/-- Section 5: `a24 = (486662 - 2) / 4`. -/
def a24 : Nat := 121665

/-! ## The field GF(p) (section 5: "All calculations are performed in GF(p)") -/

def fadd (a b : Nat) : Nat := (a + b) % p
/-- `a - b mod p`; `b % p` keeps the truncated `Nat` subtraction exact for any `b`. -/
def fsub (a b : Nat) : Nat := (a + p - b % p) % p
def fmul (a b : Nat) : Nat := (a * b) % p

/-- `x ^ e mod p` for `e < 2^256`, by square-and-multiply over the bits of `e` from bit 255
down to bit 0. -/
def fpow (x e : Nat) : Nat := Id.run do
  let mut r := 1
  for i in [0:256] do
    r := fmul r r
    if e.testBit (255 - i) then r := fmul r x
  return r

/-! ## Encodings (section 5) -/

/-- `decodeLittleEndian(b, bits) = sum(b[i] << 8*i for i in range((bits+7)/8))` -/
def decodeLittleEndian (b : Bytes) (bits : Nat) : Nat :=
  ((List.range ((bits + 7) / 8)).map fun i => b[i]!.toNat <<< (8 * i)).sum

/-- `decodeUCoordinate`: for X25519, mask the most significant bit of the final byte
(`bits % 8 = 7`, so the mask is `(1 << 7) - 1`). The result may be non-canonical
(between `p` and `2^255 - 1`); the ladder reduces it. -/
def decodeUCoordinate (u : Bytes) : Nat :=
  let n := (bits + 7) / 8
  let u := if bits % 8 ≠ 0 then u.set! (n - 1) (u[n - 1]! &&& ((1 <<< (bits % 8)) - 1).toUInt8)
    else u
  decodeLittleEndian u bits

/-- `encodeUCoordinate`: reduce mod `p`, then `(bits + 7) / 8 = 32` bytes little-endian. -/
def encodeUCoordinate (u : Nat) : Bytes :=
  let u := u % p
  ⟨(Array.range ((bits + 7) / 8)).map fun i => ((u >>> (8 * i)) &&& 0xff).toUInt8⟩

/-- `decodeScalar25519`: clear the three low bits of byte 0 and the top bit of byte 31, set
bit 6 of byte 31, then decode little-endian. -/
def decodeScalar25519 (k : Bytes) : Nat :=
  let k := k.set! 0 (k[0]! &&& 248)
  let k := k.set! 31 (k[31]! &&& 127)
  let k := k.set! 31 (k[31]! ||| 64)
  decodeLittleEndian k 255

/-! ## The Montgomery ladder (section 5) -/

/-- `cswap(swap, x_2, x_3)`: swap the pair when `swap = 1`. Section 5 gives a masked
implementation; this is the function it computes. -/
def cswap (swap : Nat) (x2 x3 : Nat) : Nat × Nat := if swap = 1 then (x3, x2) else (x2, x3)

/-- The ladder of section 5 on a decoded scalar `k` and u-coordinate `u`, returning
`x_2 * z_2^(p - 2)`. A non-canonical `u` is processed as if reduced modulo `p`. -/
def ladder (k u : Nat) : Nat := Id.run do
  let x1 := u % p
  let mut x2 := 1
  let mut z2 := 0
  let mut x3 := u % p
  let mut z3 := 1
  let mut swap := 0
  for i in [0:bits] do
    let t := bits - 1 - i
    let kt := (k >>> t) &&& 1
    swap := swap ^^^ kt
    (x2, x3) := cswap swap x2 x3
    (z2, z3) := cswap swap z2 z3
    swap := kt
    let A := fadd x2 z2
    let AA := fmul A A
    let B := fsub x2 z2
    let BB := fmul B B
    let E := fsub AA BB
    let C := fadd x3 z3
    let D := fsub x3 z3
    let DA := fmul D A
    let CB := fmul C B
    let s := fadd DA CB
    x3 := fmul s s
    let d := fsub DA CB
    z3 := fmul x1 (fmul d d)
    x2 := fmul AA BB
    z2 := fmul E (fadd AA (fmul a24 E))
  (x2, x3) := cswap swap x2 x3
  (z2, z3) := cswap swap z2 z3
  return fmul x2 (fpow z2 (p - 2))

/-- `X25519(k, u)` on 32-byte strings. -/
def x25519 (k u : Bytes) : Bytes :=
  encodeUCoordinate (ladder (decodeScalar25519 k) (decodeUCoordinate u))

/-! ## Diffie-Hellman (section 6.1) -/

/-- The u-coordinate of the base point, 9, as a byte 9 followed by 31 zero bytes. -/
def basePoint : Bytes := ⟨(Array.replicate 32 (0 : UInt8)).set! 0 9⟩

/-- `K_A = X25519(a, 9)` -/
def publicKey (sk : Bytes) : Bytes := x25519 sk basePoint

/-- `K = X25519(a, K_B)` -/
def sharedSecret (sk pk : Bytes) : Bytes := x25519 sk pk

/-- The iterated test of section 5.2: start with `k = u = 9`; each iteration sets `k` to
`X25519(k, u)` and `u` to the old `k`. Returns the final `k`. -/
def iterate (n : Nat) : Bytes := Id.run do
  let mut k := basePoint
  let mut u := basePoint
  for _ in [0:n] do
    let k' := x25519 k u
    u := k
    k := k'
  return k

end KemSpec.X25519
