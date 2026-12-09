import KemSpec.Bytes

/-!
# AES-128 encryption (FIPS 197)

FrodoKEM's AES variants generate the matrix `A` with AES-128 encryption under the public key
`seedA` (draft-longa-cfrg-frodokem, Section 6.7.1). This module is the forward cipher of
FIPS 197 (2001, updated 2023) for a 128-bit key only: `Nk = 4`, `Nr = 10` (Table 3).

The S-box is computed as Section 5.1.1 defines it (the inverse in GF(2^8), Section 4.4, then
the affine map of Eq. (5.3)), and the round constants as Section 5.2 defines them (powers of
`x` by `XTIMES`), not copied from Tables 4 and 5.
-/

namespace KemSpec.AES

/-- `XTIMES(b) = b • {02}`, Section 4.2, Eq. (4.5): reduction modulo
`m(x) = x^8 + x^4 + x^3 + x + 1`. -/
def xtimes (b : UInt8) : UInt8 :=
  if b &&& 0x80 = 0 then b <<< 1 else (b <<< 1) ^^^ 0x1b

/-- Multiplication in GF(2^8), Section 4.2: the sum of `a • x^i` over the bits `i` of `b`. -/
def gmul (a b : UInt8) : UInt8 := Id.run do
  let mut r : UInt8 := 0
  let mut p := a
  for i in [0:8] do
    if (b >>> i.toUInt8) &&& 1 = 1 then r := r ^^^ p
    p := xtimes p
  return r

/-- The multiplicative inverse, Section 4.4, Eq. (4.11): `b^254` (which maps `{00}` to `{00}`,
as Eq. (5.2) asks). -/
def ginv (b : UInt8) : UInt8 := Id.run do
  let mut r : UInt8 := 1
  for _ in [0:254] do r := gmul r b
  return r

/-- Bit `i` of a byte (`b_i` in `{b7 ... b0}`, Section 3.2). -/
def bit (b : UInt8) (i : Nat) : UInt8 := (b >>> i.toUInt8) &&& 1

/-- `SBOX(b)`, Section 5.1.1: the affine transformation of Eq. (5.3) applied to `b^-1`, with
`c = {01100011}`. -/
def sboxCompute (b : UInt8) : UInt8 := Id.run do
  let bt := ginv b
  let c : UInt8 := 0x63
  let mut out : UInt8 := 0
  for i in [0:8] do
    let bi := bit bt i ^^^ bit bt ((i + 4) % 8) ^^^ bit bt ((i + 5) % 8) ^^^
      bit bt ((i + 6) % 8) ^^^ bit bt ((i + 7) % 8) ^^^ bit c i
    out := out ||| (bi <<< i.toUInt8)
  return out

/-- The S-box as a table of its 256 values. -/
def sboxTable : Array UInt8 := Array.ofFn (n := 256) fun i => sboxCompute i.val.toUInt8

def sbox (b : UInt8) : UInt8 := sboxTable[b.toNat]!

/-- `Rcon[j]`'s first byte, Section 5.2: `x^(j-1)`, by repeated `XTIMES`. -/
def rcon (j : Nat) : UInt8 := Id.run do
  let mut r : UInt8 := 1
  for _ in [1:j] do r := xtimes r
  return r

/-- A word is four bytes `[a0, a1, a2, a3]` (Section 3.5). -/
abbrev Word := Array UInt8

def rotWord (a : Word) : Word := #[a[1]!, a[2]!, a[3]!, a[0]!]           -- Eq. (5.10)
def subWord (a : Word) : Word := a.map sbox                               -- Eq. (5.11)
def xorWord (a b : Word) : Word := Array.zipWith (· ^^^ ·) a b

/-- `KEYEXPANSION(key)`, Algorithm 2, for `Nk = 4`, `Nr = 10`: 44 words. -/
def keyExpansion (key : Bytes) : Array Word := Id.run do
  let nk := 4
  let nr := 10
  let mut w : Array Word := #[]
  for i in [0:nk] do
    w := w.push #[key[4 * i]!, key[4 * i + 1]!, key[4 * i + 2]!, key[4 * i + 3]!]
  for i in [nk:4 * nr + 4] do
    let mut temp := w[i - 1]!
    if i % nk = 0 then
      temp := xorWord (subWord (rotWord temp)) #[rcon (i / nk), 0, 0, 0]
    w := w.push (xorWord w[i - nk]! temp)
  return w

/-- The state, Section 3.4: `s[r, c]` is stored at index `r + 4c`, so that copying the input
(Eq. (3.6)) and the output (Eq. (3.7)) is the identity. -/
abbrev State := Array UInt8

def subBytes (s : State) : State := s.map sbox

/-- Eq. (5.5): `s'[r, c] = s[r, (c + r) mod 4]`. -/
def shiftRows (s : State) : State :=
  Array.ofFn (n := 16) fun i => let r := i.val % 4; let c := i.val / 4; s[r + 4 * ((c + r) % 4)]!

/-- Eq. (5.8), with `{02} • b = XTIMES(b)` and `{03} • b = XTIMES(b) ⊕ b`. -/
def mixColumns (s : State) : State := Id.run do
  let mut out := s
  for c in [0:4] do
    let s0 := s[4 * c]!; let s1 := s[4 * c + 1]!; let s2 := s[4 * c + 2]!; let s3 := s[4 * c + 3]!
    let m2 := xtimes
    let m3 := fun b => xtimes b ^^^ b
    out := out.set! (4 * c) (m2 s0 ^^^ m3 s1 ^^^ s2 ^^^ s3)
    out := out.set! (4 * c + 1) (s0 ^^^ m2 s1 ^^^ m3 s2 ^^^ s3)
    out := out.set! (4 * c + 2) (s0 ^^^ s1 ^^^ m2 s2 ^^^ m3 s3)
    out := out.set! (4 * c + 3) (m3 s0 ^^^ s1 ^^^ s2 ^^^ m2 s3)
  return out

/-- Eq. (5.9): column `c` is XORed with `w[4·round + c]`. -/
def addRoundKey (s : State) (w : Array Word) (round : Nat) : State :=
  Array.ofFn (n := 16) fun i => let r := i.val % 4; let c := i.val / 4; s[i.val]! ^^^ w[4 * round + c]![r]!

/-- `CIPHER(in, Nr, w)`, Algorithm 1. -/
def cipher (input : Bytes) (nr : Nat) (w : Array Word) : Bytes := Id.run do
  let mut state : State := input.data
  state := addRoundKey state w 0
  for round in [1:nr] do
    state := subBytes state
    state := shiftRows state
    state := mixColumns state
    state := addRoundKey state w round
  state := subBytes state
  state := shiftRows state
  state := addRoundKey state w nr
  return ⟨state⟩

/-- `AES-128(in, key) = CIPHER(in, 10, KEYEXPANSION(key))`, Eq. (5.1). -/
def aes128 (key input : Bytes) : Bytes := cipher input 10 (keyExpansion key)

end KemSpec.AES
