/-
Descriptor/Secp256k1.lean -- the `sec1-compressed-secp256k1` encoding of an address field.

A byte string has this encoding when it is a SEC1 compressed point on secp256k1: 33 bytes, a tag
`0x02` or `0x03`, then the x-coordinate as a 32-byte big-endian integer with `x < p`, such that
`x^3 + 7` is a square modulo `p`. Here `p = 2^256 - 2^32 - 977`. Since `p = 3 (mod 4)`, a square
`c` has the square root `c^((p+1)/4)`, so `c` is a square if and only if that root squared is
`c` again (`isSquare`). The tag then picks one of the two roots, and every `x` that passes gives
a point.

Lean core only: modular exponentiation by squaring on `Nat`, with the exponent's bits as fuel.

Proved here, by `decide +kernel` (the kernel evaluates the check):
  * the generator's x-coordinate passes with either tag (`generator_ok`);
  * `x = 0` and `x = 5` fail, since `7` and `5^3 + 7` are not squares (`zero_not_point`,
    `five_not_point`); `x = p` fails (`p_not_point`); a tag `0x04` fails (`tag4_not_point`);
    32 bytes fail (`short_not_point`).
We also prove that every byte string that passes has 33 bytes and the tag `0x02` or `0x03`
(`pointOk_shape`).
-/
import Descriptor.Bytes

namespace Descriptor.Secp256k1

/-- The field's prime `p = 2^256 - 2^32 - 977`. -/
def p : Nat := 2 ^ 256 - 2 ^ 32 - 977

/-- `b^e mod m` by squaring, reading `fuel` bits of `e` from the least significant one. -/
def powModAux : Nat -> Nat -> Nat -> Nat -> Nat -> Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    powModAux fuel (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

/-- `b^e mod m` for `e < 2^257`. -/
def powMod (b e m : Nat) : Nat := powModAux 257 (b % m) e m (1 % m)

/-- `c` is a square modulo `p`: its candidate root `c^((p+1)/4)` squares back to `c`. -/
def isSquare (c : Nat) : Bool :=
  let y := powMod c ((p + 1) / 4) p
  y * y % p == c % p

/-- `x < p` and `x^3 + 7` is a square modulo `p`. -/
def xOk (x : Nat) : Bool := decide (x < p) && isSquare ((x * x % p * x + 7) % p)

/-- A SEC1 compressed point on secp256k1. -/
def pointOk (b : Bytes) : Bool :=
  match b with
  | t :: xs => b.length == 33 && (t == 2 || t == 3) && xOk (beNat xs)
  | [] => false

theorem pointOk_shape (b : Bytes) (h : pointOk b = true) :
    b.length = 33 /\ exists t xs, b = t :: xs /\ (t = 2 \/ t = 3) := by
  match b, h with
  | t :: xs, h =>
    simp only [pointOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    exact ⟨h.1.1, t, xs, rfl, h.1.2⟩

/-- The generator's x-coordinate (SEC 2, Section 2.4.1), as 32 bytes. -/
def generatorX : Bytes :=
  [0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b, 0x07,
   0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17, 0x98]

/-- The 32 bytes of a number below `2^256`, big-endian. -/
def be32 (n : Nat) : Bytes := (List.range 32).map (fun i => UInt8.ofNat (n / 256 ^ (31 - i)))

theorem generator_ok : pointOk (2 :: generatorX) = true /\ pointOk (3 :: generatorX) = true := by
  decide +kernel

theorem zero_not_point : pointOk (2 :: be32 0) = false := by decide +kernel

theorem five_not_point : pointOk (2 :: be32 5) = false := by decide +kernel

theorem p_not_point : pointOk (2 :: be32 p) = false := by decide +kernel

theorem tag4_not_point : pointOk (4 :: generatorX) = false := by decide +kernel

theorem short_not_point : pointOk generatorX = false := by decide +kernel

end Descriptor.Secp256k1
