import CT.Lib
import KemImpl.Keccak
import KemImpl.Frodo.AES
import KemSpec.Frodo

/-!
# FrodoKEM in the constant-time language

Key generation, encapsulation and decapsulation of FrodoKEM and eFrodoKEM
(draft-longa-cfrg-frodokem-04, Section 7), one program per parameter set. Byte strings live in
arrays with one byte per cell, matrices in arrays with one entry per cell, row-major. Lengths
and dimensions are fixed when a program is built.

Arithmetic is on 64-bit words and wraps modulo `2^64`; since `q = 2^D` divides `2^64`, sums of
products are reduced once, with `&&& (q - 1)`, when an entry is final.

## What is secret

- `A` is generated from `seedA` (Section 6.7). With AES, the AES state indexes tables, so the
  programs that use the public `seedA` of a public key (encapsulation, decapsulation) make `A`,
  the AES tables and the AES state public (`KemImpl.Frodo.AES`). With SHAKE128 nothing needs
  `A` to be public, and it stays secret in every program: the theorems then say the trace does
  not depend on `A` either.
- Sampling (Section 6.5) compares `t` with every entry of `T_X`, branch-free.
- Decapsulation re-encrypts, compares `B'` with `B''` and `C` with `C'` with `CT.memEq`, and
  selects `k'` or `s` with `CT.cmovArr` (Section 7.3).
- Decapsulation takes the secret key as its four fields at their fixed offsets: `sk_s` (`s`,
  secret), `pk` (`seedA || b`, public: it is the public key), `sk_ST` (`S^T`, secret) and
  `pkh` (public: a hash of the public key).
- Key generation derives `seedA = SHAKE(z)` from secret randomness. With SHAKE128 for `A`,
  everything stays secret and no value is published. With AES, the 16 bytes of `seedA` are
  declassified before `A` is generated (see `KemImpl.Frodo.ConstantTime`).

## Names

The checker looks every variable up in the policy's list, and the kernel's cost grows with
that list, so the programs use few public names: loop counters are named by nesting depth
(`i0` at the top level, `i1` inside an `i0` loop, `i2` inside an `i1` loop), every Keccak
sponge uses the prefix `h_`, and every copy, comparison and selection the prefix `cp_`.
-/

namespace KemImpl.Frodo
open CT
open KemSpec.Frodo (Params PRG)

def cN (n : Nat) : Exp := .const n.toUInt64

/-- `e₀ ||| e₁ ||| ...` -/
def orAll : List Exp → Exp
  | [] => 0
  | [e] => e
  | e :: es => e ||| orAll es

/-- `e` shifted left by `s` bits, or right by `-s` bits if `s < 0`. -/
def shiftBy (e : Exp) (s : Int) : Exp :=
  if s = 0 then e else if s > 0 then e <<< cN s.toNat else e >>> cN (-s).toNat

/-- `SHAKE(in[inOff..inOff+inLen), 8 · outLen)` into `out[outOff..)`: SHAKE128 or SHAKE256
as the parameter set says (Table 1). -/
def shake (p : Params) (inA : Arr) (inOff inLen : Nat) (outA : Arr) (outOff outLen : Nat) : Stmt :=
  if p.shake256 then Keccak.shake256 "h_" inA (cN inOff) inLen outA (cN outOff) outLen
  else Keccak.shake128 "h_" inA (cN inOff) inLen outA (cN outOff) outLen

/-! ## Packing (Section 6.4)

Eight entries of `D` bits fill exactly `D` bytes, so both directions work on groups of eight
entries and `D` bytes, with shifts fixed when the program is built. In the bit stream of a
group, entry `e` occupies bits `[D e, D e + D)` and byte `k` bits `[8 k, 8 k + 8)`, most
significant bit first (Section 6.2). -/

/-- `Pack`: entries `src[0..count)`, each below `2^D`, into `D · count / 8` bytes of `dst` from
`dstOff`. -/
def pack (D : Nat) (src dst : Arr) (dstOff count : Nat) : Stmt :=
  let g := v "i0"
  let x := fun e => "pk_x" ++ toString e
  forR "i0" 0 (cN (count / 8)) (block <|
    (List.range 8).map (fun e => ld (x e) src ((g <<< 3) + cN e)) ++
    (List.range D).map fun k =>
      let es := (List.range 8).filter fun e => D * e < 8 * k + 8 && 8 * k < D * e + D
      st dst (cN dstOff + g * cN D + cN k)
        (orAll (es.map fun e => shiftBy (v (x e)) ((8 * k + 8 : Int) - (D * e + D))) &&& 0xFF))

/-- `Unpack`: `D · count / 8` bytes of `src` from `srcOff` into entries `dst[0..count)`, for
`8 < D ≤ 16`. The `D` bytes of a group form the big-endian number `hi · 2^L + lo`, with bytes
0 to 7 in `hi` and the `D - 8` others in `lo` (`L = 8 (D - 8)`); entry `e` is bits
`[s, s + D)` of it, `s = D (7 - e)`. -/
def unpack (D : Nat) (src : Arr) (srcOff : Nat) (dst : Arr) (count : Nat) : Stmt :=
  let g := v "i0"
  let hi := v "up_hi"
  let lo := v "up_lo"
  let L := 8 * (D - 8)
  forR "i0" 0 (cN (count / 8)) (block <|
    ["up_hi" ::= 0, "up_lo" ::= 0] ++
    (List.range D).map (fun k => block [
      ld "up_y" src (cN srcOff + g * cN D + cN k),
      if k < 8 then "up_hi" ::= hi ||| shiftBy (v "up_y") (8 * (7 - k))
      else "up_lo" ::= lo ||| shiftBy (v "up_y") (8 * (D - 1 - k))]) ++
    (List.range 8).map fun e =>
      let s := D * (7 - e)
      let val :=
        if s ≥ L then shiftBy hi (-((s - L : Nat) : Int))
        else if s + D ≤ L then shiftBy lo (-(s : Int))
        else shiftBy hi (L - s) ||| shiftBy lo (-(s : Int))
      st dst ((g <<< 3) + cN e) (val &&& cN (2 ^ D - 1)))

/-! ## Encoding (Section 6.3)

Eight entries of `B` bits are `B` bytes of the bit string, least significant bit first. -/

/-- `ec(val) = val · 2^(D - B)`, for `val < 2^B`. -/
def ecE (p : Params) (val : Exp) : Exp := val <<< cN (p.D - p.B)

/-- `dc(c) = ⌊c · 2^B / q⌉ mod 2^B = ((c + 2^(D - B - 1)) >> (D - B)) mod 2^B`, for `c < q`. -/
def dcE (p : Params) (c : Exp) : Exp :=
  ((c + cN (2 ^ (p.D - p.B - 1))) >>> cN (p.D - p.B)) &&& cN (2 ^ p.B - 1)

/-- `Encode`: the `B · nHat^2` bits at `src[srcOff..)` into the 64 entries of `dst`. -/
def encode (p : Params) (src : Arr) (srcOff : Nat) (dst : Arr) : Stmt :=
  let g := v "i0"
  forR "i0" 0 8 (block <|
    ["ec_w" ::= 0] ++
    (List.range p.B).map (fun t => block [
      ld "ec_y" src (cN srcOff + g * cN p.B + cN t),
      "ec_w" ::= v "ec_w" ||| shiftBy (v "ec_y") (8 * t)]) ++
    (List.range 8).map fun e =>
      st dst ((g <<< 3) + cN e) (ecE p (shiftBy (v "ec_w") (-(p.B * e : Int)) &&& cN (2 ^ p.B - 1))))

/-- `Decode`: the 64 entries of `src` (each below `q`) into `B · nHat^2` bits at
`dst[dstOff..)`. -/
def decode (p : Params) (src dst : Arr) (dstOff : Nat) : Stmt :=
  let g := v "i0"
  forR "i0" 0 8 (block <|
    ["dc_w" ::= 0] ++
    (List.range 8).map (fun e => block [
      ld "dc_x" src ((g <<< 3) + cN e),
      "dc_w" ::= v "dc_w" ||| shiftBy (dcE p (v "dc_x")) (p.B * e)]) ++
    (List.range p.B).map fun t =>
      st dst (cN dstOff + g * cN p.B + cN t) (shiftBy (v "dc_w") (-(8 * t : Int)) &&& 0xFF))

/-! ## Sampling (Sections 6.5 and 6.6) -/

/-- `Sample(r)` on the 16-bit word in `sa_r`, into `sa_e`: `t = r >> 1`,
`e = Σ_{i < d} [t > T_X(i)]`, where `[t > T] = (T - t) >> 63` because `t, T < 2^15`, then
`e` is negated (two's complement) when `r[0] = 1`. The result is `Sample(r) mod 2^64`. -/
def sampleE (p : Params) : Stmt := block [
  "sa_t" ::= v "sa_r" >>> 1,
  "sa_e" ::= ((List.range p.d).map fun i => (cN p.T[i]! - v "sa_t") >>> 63).foldl (· + ·) 0,
  "sa_s" ::= v "sa_r" &&& 1,
  "sa_e" ::= ((((0 : Exp) - v "sa_s") ^^^ v "sa_e") + v "sa_s")]

/-- `SampleMatrix`: `dst[k] = Sample(r^(off + k)) mod 2^16` for `k < count`, where `r^(i)` is
the little-endian 16-bit word at bytes `2i, 2i + 1` of `src`. -/
def sampleMatrix (p : Params) (src : Arr) (off : Nat) (dst : Arr) (count : Nat) : Stmt :=
  let k := v "i0"
  forR "i0" 0 (cN count) (block [
    ld "sa_lo" src (cN (2 * off) + (k <<< 1)),
    ld "sa_hi" src (cN (2 * off + 1) + (k <<< 1)),
    "sa_r" ::= v "sa_lo" ||| (v "sa_hi" <<< 8),
    sampleE p,
    st dst k (v "sa_e" &&& 0xFFFF)])

/-! ## Generating `A` (Section 6.7), one row at a time into `Arow` -/

/-- Before the rows: copy `seedA` (16 bytes at `seed[off..)`) after the two bytes of the row
index (SHAKE128), or build the AES tables and key schedule (AES). -/
def genSetup (p : Params) (seed : Arr) (off : Nat) : Stmt :=
  match p.prg with
  | .shake => copyArr "cp_" "ga_in" seed 16 2 off
  | .aes => AES.setup seed off

/-- Row `i` of `A` into `Arow[0..n)`, each entry reduced mod `q`. Runs inside an `i0` loop. -/
def genRow (p : Params) (i : Exp) : Stmt :=
  let j := v "i1"
  match p.prg with
  | .shake => block [
      -- SHAKE128(i || seedA, 16 n), Section 6.7.2
      st "ga_in" 0 (i &&& 0xFF),
      st "ga_in" 1 (i >>> 8),
      Keccak.shake128 "h_" "ga_in" 0 18 "ga_out" 0 (2 * p.n),
      forR "i1" 0 (cN p.n) (block [
        ld "g_lo" "ga_out" (j <<< 1),
        ld "g_hi" "ga_out" ((j <<< 1) + 1),
        st "Arow" j ((v "g_lo" ||| (v "g_hi" <<< 8)) &&& cN (p.q - 1))])]
  | .aes =>
      -- AES128(seedA, i || j || 0 ... 0) for j = 8 i1, Section 6.7.1: the first column is
      -- `i + 2^16 j`, the others zero
      forR "i1" 0 (cN (p.n / 8)) (block <|
        [AES.encrypt [i ||| (j <<< 19), 0, 0, 0]] ++
        (List.range 4).map fun c => block [
          st "Arow" ((j <<< 3) + cN (2 * c)) (v (AES.nxt c) &&& cN (p.q - 1)),
          st "Arow" ((j <<< 3) + cN (2 * c + 1)) ((v (AES.nxt c) >>> 16) &&& cN (p.q - 1))])

/-! ## Shared steps of encapsulation and decapsulation -/

def acc (j : Nat) : Var := "mm_acc" ++ toString j
def sv (r : Nat) : Var := "mm_s" ++ toString r

/-- From `gin = pkh || u || salt` and the public key `pk = seedA || b`, compute
`seedSE || k` into `g`, `B'' = S' A + E' mod q` into `Bpp` and `C' = S' B + E'' + Encode(u)
mod q` into `Cpp` (Section 7.2, steps after `pkh`; Section 7.3, re-encryption). -/
def encryptCore (p : Params) : Stmt :=
  let n := p.n
  let nb := p.nbar
  let mask := cN (p.q - 1)
  let i0 := v "i0"
  let i1 := v "i1"
  block [
    -- seedSE || k = SHAKE(pkh || u || salt, lenSE + lensec)
    shake p "gin" 0 (2 * p.lenSec + p.lenSalt) "g" 0 (p.lenSE + p.lenSec),
    -- r = SHAKE(0x96 || seedSE, 16 (2 n nHat + nHat^2))
    st "sein" 0 0x96,
    copyArr "cp_" "sein" "g" p.lenSE 1 0,
    shake p "sein" 0 (1 + p.lenSE) "rb" 0 (2 * (2 * n * nb + nb * nb)),
    -- S', E' (sampled straight into B''), E''
    sampleMatrix p "rb" 0 "Sp" (nb * n),
    sampleMatrix p "rb" (n * nb) "Bpp" (nb * n),
    sampleMatrix p "rb" (2 * n * nb) "Epp" (nb * nb),
    -- B'' = S' A + E': row i of A, times column i of S', is added to B''
    genSetup p "pk" 0,
    forR "i0" 0 (cN n) (block <|
      [genRow p i0] ++
      (List.range nb).map (fun r => ld (sv r) "Sp" (cN (r * n) + i0)) ++
      [forR "i1" 0 (cN n) (block <|
        [ld "mm_a" "Arow" i1] ++
        (List.range nb).map fun r => block [
          ld "mm_t" "Bpp" (cN (r * n) + i1),
          st "Bpp" (cN (r * n) + i1) (v "mm_t" + v (sv r) * v "mm_a")])]),
    forR "i0" 0 (cN (nb * n)) (block [ld "mm_t" "Bpp" i0, st "Bpp" i0 (v "mm_t" &&& mask)]),
    -- B = Unpack(b); C' = S' B + E'' + Encode(u)
    unpack p.D "pk" 16 "Bpk" (n * nb),
    encode p "gin" p.lenSec "Enc",
    forR "i0" 0 (cN nb) (block <|
      (List.range nb).map (fun j => acc j ::= 0) ++
      [forR "i1" 0 (cN n) (block <|
        [ld "mm_b" "Sp" (i0 * cN n + i1)] ++
        (List.range nb).map fun j => block [
          ld "mm_c" "Bpk" ((i1 <<< 3) + cN j),
          acc j ::= v (acc j) + v "mm_b" * v "mm_c"])] ++
      (List.range nb).map fun j => block [
        ld "mm_e" "Epp" ((i0 <<< 3) + cN j),
        ld "mm_f" "Enc" ((i0 <<< 3) + cN j),
        st "Cpp" ((i0 <<< 3) + cN j) ((v (acc j) + v "mm_e" + v "mm_f") &&& mask)])]

/-! ## Decapsulation (Section 7.3)

Inputs: `ct` (public), `sk_s`, `pk` (public), `sk_ST`, `pkh` (public). Output: `ss`. -/

def decaps (p : Params) : Stmt :=
  let n := p.n
  let nb := p.nbar
  let mask := cN (p.q - 1)
  let i0 := v "i0"
  let i1 := v "i1"
  let ctB := p.ctBytes
  block [
    -- B' = Unpack(c1), C = Unpack(c2)
    unpack p.D "ct" 0 "Bp" (nb * n),
    unpack p.D "ct" p.c1Bytes "Cm" (nb * nb),
    -- S^T as 16-bit words (mod 2^16, which q divides)
    forR "i0" 0 (cN (n * nb)) (block [
      ld "w_lo" "sk_ST" (i0 <<< 1),
      ld "w_hi" "sk_ST" ((i0 <<< 1) + 1),
      st "ST" i0 (v "w_lo" ||| (v "w_hi" <<< 8))]),
    -- M = C - B' S, with S[k, j] = S^T[j, k]
    forR "i0" 0 (cN nb) (block <|
      (List.range nb).map (fun j => acc j ::= 0) ++
      [forR "i1" 0 (cN n) (block <|
        [ld "mm_b" "Bp" (i0 * cN n + i1)] ++
        (List.range nb).map fun j => block [
          ld "mm_c" "ST" (cN (j * n) + i1),
          acc j ::= v (acc j) + v "mm_b" * v "mm_c"])] ++
      (List.range nb).map fun j => block [
        ld "mm_e" "Cm" ((i0 <<< 3) + cN j),
        st "M" ((i0 <<< 3) + cN j) ((v "mm_e" - v (acc j)) &&& mask)]),
    -- gin = pkh || u' || salt, u' = Decode(M)
    copyArr "cp_" "gin" "pkh" p.lenSec,
    decode p "M" "gin" p.lenSec,
    copyArr "cp_" "gin" "ct" p.lenSalt (2 * p.lenSec) (p.c1Bytes + p.c2Bytes),
    -- seedSE' || k', B'', C'
    encryptCore p,
    -- kHat = k' if B' = B'' and C = C', else s
    memEq "cp_" "ok1" "Bp" "Bpp" (nb * n),
    memEq "cp_" "ok2" "Cm" "Cpp" (nb * nb),
    copyArr "cp_" "kh" "sk_s" p.lenSec,
    copyArr "cp_" "kp" "g" p.lenSec 0 p.lenSE,
    cmovArr "cp_" (v "ok1" &&& v "ok2") "kh" "kp" p.lenSec,
    -- ss = SHAKE(c1 || c2 || salt || kHat, lensec)
    copyArr "cp_" "fin" "ct" ctB,
    copyArr "cp_" "fin" "kh" p.lenSec ctB 0,
    shake p "fin" 0 (ctB + p.lenSec) "ss" 0 p.lenSec]

/-! ## Encapsulation (Section 7.2)

Inputs: `pk` (public), `rand = u || salt`. Outputs: `ct`, `ss`. -/

def encaps (p : Params) : Stmt :=
  let ctB := p.ctBytes
  block [
    -- pkh = SHAKE(pk, lensec); gin = pkh || u || salt
    shake p "pk" 0 p.pkBytes "gin" 0 p.lenSec,
    copyArr "cp_" "gin" "rand" (p.lenSec + p.lenSalt) p.lenSec 0,
    encryptCore p,
    -- c1 = Pack(B'), c2 = Pack(C), ct = c1 || c2 || salt
    pack p.D "Bpp" "ct" 0 (p.nbar * p.n),
    pack p.D "Cpp" "ct" p.c1Bytes (p.nbar * p.nbar),
    copyArr "cp_" "ct" "rand" p.lenSalt (p.c1Bytes + p.c2Bytes) p.lenSec,
    -- ss = SHAKE(c1 || c2 || salt || k, lensec)
    copyArr "cp_" "fin" "ct" ctB,
    copyArr "cp_" "fin" "g" p.lenSec ctB p.lenSE,
    shake p "fin" 0 (ctB + p.lenSec) "ss" 0 p.lenSec]

/-! ## Key generation (Section 7.1.1)

Input: `rand = s || seedSE || z`. Outputs: `pk`, `sk`. -/

def keyGen (p : Params) : Stmt :=
  let n := p.n
  let nb := p.nbar
  let i0 := v "i0"
  let i1 := v "i1"
  let mask := cN (p.q - 1)
  let skST := p.lenSec + p.pkBytes
  block [
    -- seedA = SHAKE(z, lenA)
    (match p.prg with
     | .shake => shake p "rand" (p.lenSec + p.lenSE) 16 "seedA" 0 16
     | .aes => block [
        shake p "rand" (p.lenSec + p.lenSE) 16 "seedAs" 0 16,
        -- seedA is published as the first 16 bytes of pk: make it public for the AES
        -- table lookups that generate A
        forR "i0" 0 16 (block [
          ld "dl_x" "seedAs" i0,
          .declassify "dl_y" (v "dl_x"),
          st "seedA" i0 (v "dl_y")])]),
    -- r = SHAKE(0x5F || seedSE, 32 n nHat); S^T and E
    st "sein" 0 0x5F,
    copyArr "cp_" "sein" "rand" p.lenSE 1 p.lenSec,
    shake p "sein" 0 (1 + p.lenSE) "rb" 0 (4 * n * nb),
    sampleMatrix p "rb" 0 "ST" (nb * n),
    sampleMatrix p "rb" (n * nb) "E" (n * nb),
    -- B = A S + E, one row of A at a time, with S[k, j] = S^T[j, k]
    genSetup p "seedA" 0,
    forR "i0" 0 (cN n) (block <|
      [genRow p i0] ++
      (List.range nb).map (fun j => acc j ::= 0) ++
      [forR "i1" 0 (cN n) (block <|
        [ld "mm_a" "Arow" i1] ++
        (List.range nb).map fun j => block [
          ld "mm_c" "ST" (cN (j * n) + i1),
          acc j ::= v (acc j) + v "mm_a" * v "mm_c"])] ++
      (List.range nb).map fun j => block [
        ld "mm_e" "E" ((i0 <<< 3) + cN j),
        st "Bm" ((i0 <<< 3) + cN j) ((v (acc j) + v "mm_e") &&& mask)]),
    -- pk = seedA || Pack(B)
    copyArr "cp_" "pk" "seedA" 16,
    pack p.D "Bm" "pk" 16 (n * nb),
    -- pkh = SHAKE(pk, lensec)
    shake p "pk" 0 p.pkBytes "pkhA" 0 p.lenSec,
    -- sk = s || pk || S^T || pkh
    copyArr "cp_" "sk" "rand" p.lenSec,
    copyArr "cp_" "sk" "pk" p.pkBytes p.lenSec 0,
    forR "i0" 0 (cN (n * nb)) (block [
      ld "w_lo" "ST" i0,
      st "sk" (cN skST + (i0 <<< 1)) (v "w_lo" &&& 0xFF),
      st "sk" (cN (skST + 1) + (i0 <<< 1)) (v "w_lo" >>> 8)]),
    copyArr "cp_" "sk" "pkhA" p.lenSec (skST + 2 * n * nb) 0]

/-! ## Policies -/

/-- Loop counters: by nesting depth, the copy loops, the Keccak sponge loops. -/
def counters : List Var := ["i0", "i1", "i2", "cp_i"] ++ Keccak.counters "h_"

/-- What `unpack` uses; public when it unpacks public bytes. -/
def unpackVars : List Var := ["up_y", "up_hi", "up_lo"]

/-- Decapsulation: public are the ciphertext, the public-key fields of the secret key, what is
computed from them alone (`B'` and `C` unpacked, `b` unpacked; with AES, `A` and the AES state),
and loop counters. Secret: `s`, `S^T`, and everything computed from them. -/
def decapsPolicy (p : Params) : Policy :=
  match p.prg with
  | .shake => ⟨counters ++ unpackVars, ["ct", "pk", "pkh", "Bp", "Cm", "Bpk"]⟩
  | .aes => ⟨counters ++ unpackVars ++ AES.vars,
      ["ct", "pk", "pkh", "Bp", "Cm", "Bpk", "Arow"] ++ AES.arrs⟩

/-- Encapsulation: public are the public key, `b` unpacked, with AES `A` and the AES state,
and loop counters. Secret: the randomness `u || salt` and everything computed from it. -/
def encapsPolicy (p : Params) : Policy :=
  match p.prg with
  | .shake => ⟨counters ++ unpackVars, ["pk", "Bpk"]⟩
  | .aes => ⟨counters ++ unpackVars ++ AES.vars, ["pk", "Bpk", "Arow"] ++ AES.arrs⟩

/-- Key generation: with SHAKE128 for `A` only loop counters are public; with AES also the
declassified `seedA`, and `A` and the AES state computed from it. -/
def keyGenPolicy (p : Params) : Policy :=
  match p.prg with
  | .shake => ⟨counters, []⟩
  | .aes => ⟨counters ++ ["dl_y"] ++ AES.vars, ["seedA", "Arow"] ++ AES.arrs⟩

end KemImpl.Frodo
