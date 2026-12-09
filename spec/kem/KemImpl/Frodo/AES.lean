import CT.Lib
import KemSpec.Frodo.AES

/-!
# AES-128 encryption in the constant-time language, for public data

FrodoKEM's AES variants run AES-128 under the public seed `seedA` on public blocks
`i || j || 0 ... 0` (draft-longa-cfrg-frodokem, Section 6.7.1), so the key, the blocks and every
intermediate value are public. This implementation therefore uses table lookups indexed by the
state: it is for public data only, and every variable and array it uses is listed in
`vars` and `arrs` so that a policy can make them public.

Layout: a column of the state (FIPS 197, Section 3.5) is one word, its four bytes packed
little-endian (`s[0,c]` in bits 0..7). Round keys are packed the same way.

Tables, built by the program itself:
- `aesS`: the S-box, 256 constants taken from the specification (`KemSpec.AES.sbox`);
- `aesT`: four tables of 256 words, `aesT[256 m + x]` = the MixColumns column (Eq. (5.8)) of
  `SBOX(x)` placed in row `m`, rotated: `T0[x] = (2s, s, s, 3s)` with `s = SBOX(x)` and
  `Tm` its rotation by `m` bytes;
- `aesRK`: the 44 words of `KEYEXPANSION(key)` (Algorithm 2).

A round (Algorithm 1, lines 5 to 8) on columns `s0..s3` is then
`n_c = T0[s_c.0] ^ T1[s_(c+1).1] ^ T2[s_(c+2).2] ^ T3[s_(c+3).3] ^ w[4 round + c]`.

Loop counters: `setup` uses `i0` (it runs at the top level of a program), the round loop uses
`i2` (it runs inside two loops when `A` is generated).
-/

namespace KemImpl.Frodo.AES
open CT

def cN (n : Nat) : Exp := .const n.toUInt64

def col (c : Nat) : Var := "ae_s" ++ toString (c % 4)
def nxt (c : Nat) : Var := "ae_n" ++ toString (c % 4)
def tv (m : Nat) : Var := "ae_t" ++ toString m

/-- Byte `m` of a packed word. -/
def byteOf (e : Exp) (m : Nat) : Exp :=
  if m = 0 then e &&& (0xFF : Exp) else (e >>> cN (8 * m)) &&& (0xFF : Exp)

/-- Four bytes packed little-endian. -/
def packE (b0 b1 b2 b3 : Exp) : Exp := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- `XTIMES` (FIPS 197, Eq. (4.5)) on a byte, without a branch. -/
def xtimesE (x : Exp) : Exp :=
  ((x <<< (1 : Exp)) &&& (0xFF : Exp)) ^^^ (((0 : Exp) - (x >>> (7 : Exp))) &&& (0x1b : Exp))

/-- The S-box table, from the specification. -/
def sboxInit : Stmt :=
  block ((List.range 256).map fun x => st "aesS" (cN x) (.const (KemSpec.AES.sbox x.toUInt8).toUInt64))

/-- The four T tables, computed from the S-box: with `s = SBOX(x)`, `2s = XTIMES(s)` and
`3s = 2s ⊕ s`. -/
def tInit : Stmt :=
  let i := v "i0"; let x := v "ae_x"; let x2 := v "ae_w"; let x3 := v "ae_w" ^^^ v "ae_x"
  forR "i0" 0 256 (block [
    ld "ae_x" "aesS" i,
    "ae_w" ::= xtimesE x,
    st "aesT" i (packE x2 x x x3),
    st "aesT" (i + 256) (packE x3 x2 x x),
    st "aesT" (i + 512) (packE x x3 x2 x),
    st "aesT" (i + 768) (packE x x x3 x2)])

/-- `KEYEXPANSION` (Algorithm 2) for a 16-byte key at `key[off..off+16)`, into `aesRK`. -/
def keyExpansion (key : Arr) (off : Nat) : Stmt :=
  let i := v "i0"
  let w := v "ae_w"
  block [
    -- w[i] = key[4i..4i+3]
    forR "i0" 0 4 (block <|
      ["ae_w" ::= 0] ++
      (List.range 4).map (fun m => block [
        ld "ae_x" key (cN (off + m) + (i <<< 2)),
        "ae_w" ::= w ||| (v "ae_x" <<< cN (8 * m))]) ++
      [st "aesRK" i w]),
    "ae_rc" ::= 1,
    forR "i0" 1 11 (block <| [
      -- temp = SUBWORD(ROTWORD(w[4i - 1])) ⊕ Rcon[i]
      ld "ae_x" "aesRK" ((i <<< 2) - 1),
      "ae_w" ::= v "ae_rc"] ++
      (List.range 4).map (fun m => block [
        ld (tv 0) "aesS" (byteOf (v "ae_x") ((m + 1) % 4)),
        "ae_w" ::= w ^^^ (v (tv 0) <<< cN (8 * m))]) ++
      -- w[4i + c] = w[4i + c - 4] ⊕ w[4i + c - 1]
      ((List.range 4).map fun c => block [
        ld (tv 0) "aesRK" ((i <<< 2) - cN (4 - c)),
        "ae_w" ::= w ^^^ v (tv 0),
        st "aesRK" ((i <<< 2) + cN c) w]) ++
      ["ae_rc" ::= xtimesE (v "ae_rc")])]

/-- Tables and key schedule. -/
def setup (key : Arr) (off : Nat) : Stmt := block [sboxInit, tInit, keyExpansion key off]

/-- `CIPHER(in, 10, w)` (Algorithm 1) on the columns `ae_s0..3`, which hold the input
already XORed with the first round key (line 3). The output is left in `ae_n0..3`. -/
def rounds : Stmt :=
  let r := v "i2"
  let t := fun m => v (tv m)
  block [
    forR "i2" 1 10 (block <|
      ((List.range 4).map fun c => block [
        ld (tv 0) "aesT" (byteOf (v (col c)) 0),
        ld (tv 1) "aesT" (byteOf (v (col (c + 1))) 1 + 256),
        ld (tv 2) "aesT" (byteOf (v (col (c + 2))) 2 + 512),
        ld (tv 3) "aesT" (byteOf (v (col (c + 3))) 3 + 768),
        nxt c ::= t 0 ^^^ t 1 ^^^ t 2 ^^^ t 3,
        ld (tv 0) "aesRK" ((r <<< 2) + cN c),
        nxt c ::= v (nxt c) ^^^ t 0]) ++
      (List.range 4).map fun c => col c ::= v (nxt c)),
    -- lines 10 to 12: no MixColumns
    block <| (List.range 4).map fun c => block [
      ld (tv 0) "aesS" (byteOf (v (col c)) 0),
      ld (tv 1) "aesS" (byteOf (v (col (c + 1))) 1),
      ld (tv 2) "aesS" (byteOf (v (col (c + 2))) 2),
      ld (tv 3) "aesS" (byteOf (v (col (c + 3))) 3),
      nxt c ::= packE (t 0) (t 1) (t 2) (t 3),
      ld (tv 0) "aesRK" (cN (40 + c)),
      nxt c ::= v (nxt c) ^^^ t 0]]

/-- Encrypt the block whose packed columns are `inCols`; result in `ae_n0..3`. -/
def encrypt (inCols : List Exp) : Stmt :=
  block <| (inCols.zipIdx.map fun (e, c) => block [
    ld (tv 0) "aesRK" (cN c),
    col c ::= e ^^^ v (tv 0)]) ++ [rounds]

/-- Every variable the builders above use, loop counters aside. -/
def vars : List Var :=
  ["ae_x", "ae_w", "ae_rc"] ++ (List.range 4).map col ++ (List.range 4).map nxt ++
  (List.range 4).map tv

/-- Every array the builders above use. -/
def arrs : List Arr := ["aesS", "aesT", "aesRK"]

end KemImpl.Frodo.AES
