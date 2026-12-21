/-
Descriptor/Sha256.lean -- SHA-256 (FIPS 180-4), one of the commitment's hashes.

Words are 32-bit, held as `Nat` below `2^32` and big-endian in the message (FIPS 180-4, Section
3.1). The functions are those of Sections 4.1.2, 5.1.1, 5.2.1, 6.2.1 and 6.2.2, and the
constants those of Sections 4.2.2 and 5.3.3, copied as the standard prints them. `spec/kem` has
SHA-512 and the Keccak family but no SHA-256, so it is written here, in Lean core.

Checked here, by `decide` (the kernel evaluates the hash): the two examples of FIPS 180-4's
SHA-256 example document, "abc" (one block) and the 56-byte
"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" (two blocks), and the empty
message (`sha256_abc`, `sha256_two_blocks`, `sha256_empty`). The output has 32 bytes whatever
the input (`sha256_length`).
-/
import Descriptor.Bytes

namespace Descriptor.Sha256

def w32 : Nat := 4294967296

/-- `ROTR^n(x)` for a word `x` and `0 < n < 32`. -/
def rotr (x n : Nat) : Nat := (x >>> n) ||| ((x <<< (32 - n)) % w32)

def ch (x y z : Nat) : Nat := (x &&& y) ^^^ ((w32 - 1 - x) &&& z)
def maj (x y z : Nat) : Nat := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bigSigma0 (x : Nat) : Nat := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def bigSigma1 (x : Nat) : Nat := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def smallSigma0 (x : Nat) : Nat := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def smallSigma1 (x : Nat) : Nat := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-- Section 4.2.2: `K_0` to `K_63`. -/
def K : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- Section 5.3.3: the initial hash value. -/
def H0 : List Nat :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Section 5.1.1: the bit 1, zeros, and the length in bits as 64 bits, to a multiple of 64
bytes. -/
def pad (m : Bytes) : Bytes :=
  let l := m.length
  let k := (64 + 56 - (l + 1) % 64) % 64
  m ++ [0x80] ++ List.replicate k 0 ++ (List.range 8).map (fun i => UInt8.ofNat (8 * l / 256 ^ (7 - i)))

/-- Four bytes, big-endian, as a word. -/
def word : Bytes -> Nat
  | [a, b, c, d] => ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat
  | _ => 0

/-- A block's sixteen words (Section 5.2.1). -/
def words (blk : Bytes) : List Nat := (List.range 16).map (fun i => word ((blk.drop (4 * i)).take 4))

/-- Section 6.2.2, step 1: the message schedule `W_0` to `W_63`, built from the sixteen words
by appending one word at a time. -/
def schedule (ws : List Nat) : List Nat :=
  (List.range 48).foldl (fun (w : List Nat) t =>
    let i := t + 16
    w ++ [(smallSigma1 (w.getD (i - 2) 0) + w.getD (i - 7) 0 + smallSigma0 (w.getD (i - 15) 0) +
      w.getD (i - 16) 0) % w32]) ws

/-- The working variables `a` to `h`. -/
structure Vars where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat

/-- Section 6.2.2, step 3: one round with `K_t` and `W_t`. -/
def round (v : Vars) (kw : Prod Nat Nat) : Vars :=
  let t1 := (v.h + bigSigma1 v.e + ch v.e v.f v.g + kw.1 + kw.2) % w32
  let t2 := (bigSigma0 v.a + maj v.a v.b v.c) % w32
  { a := (t1 + t2) % w32, b := v.a, c := v.b, d := v.c, e := (v.d + t1) % w32, f := v.e,
    g := v.f, h := v.g }

/-- Section 6.2.2: one block's compression. -/
def compress (hv : List Nat) (blk : Bytes) : List Nat :=
  let v0 : Vars := ⟨hv.getD 0 0, hv.getD 1 0, hv.getD 2 0, hv.getD 3 0, hv.getD 4 0, hv.getD 5 0,
    hv.getD 6 0, hv.getD 7 0⟩
  let v := (K.zip (schedule (words blk))).foldl round v0
  (hv.zip [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]).map (fun x => (x.1 + x.2) % w32)

/-- The 64-byte blocks of a padded message. -/
def blocks : Nat -> Bytes -> List Bytes
  | 0, _ => []
  | n + 1, b => if b.isEmpty then [] else b.take 64 :: blocks n (b.drop 64)

/-- A word as four bytes, big-endian. -/
def wordBytes (x : Nat) : Bytes :=
  [UInt8.ofNat (x / 16777216), UInt8.ofNat (x / 65536), UInt8.ofNat (x / 256), UInt8.ofNat x]

/-- SHA-256 of a byte string. -/
def sha256 (m : Bytes) : Bytes :=
  let pm := pad m
  ((blocks pm.length pm).foldl compress H0).flatMap wordBytes

theorem compress_length (hv : List Nat) (blk : Bytes) : (compress hv blk).length = min hv.length 8 := by
  simp [compress]

theorem sha256_length (m : Bytes) : (sha256 m).length = 32 := by
  have h : forall (bs : List Bytes) (hv : List Nat), hv.length = 8 -> (bs.foldl compress hv).length = 8 := by
    intro bs
    induction bs with
    | nil => intro hv h; exact h
    | cons b bs ih => intro hv h; exact ih _ (by rw [compress_length, h]; rfl)
  have h8 := h (blocks (pad m).length (pad m)) H0 rfl
  simp only [sha256]
  rw [List.length_flatMap]
  have hsum : forall (l : List Nat), (l.map (fun _ => (4 : Nat))).sum = 4 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have hw : (fun x => (wordBytes x).length) = (fun _ => (4 : Nat)) := rfl
  rw [hw, hsum, h8]

/-! ## FIPS 180-4's examples -/

theorem sha256_abc :
    sha256 (utf8 "abc") =
      [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
       0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad] := by
  decide +kernel

theorem sha256_two_blocks :
    sha256 (utf8 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
      [0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
       0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1] := by
  decide +kernel

theorem sha256_empty :
    sha256 [] =
      [0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
       0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55] := by
  decide +kernel

end Descriptor.Sha256
