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

- `A` is generated from the public `seedA` (Section 6.7); in encapsulation and decapsulation
  `seedA` comes from the public key, so `A`, the AES tables and state, and the SHAKE128 state
  that generate it are public, and AES uses table lookups (`KemImpl.Frodo.AES`).
- Sampling (Section 6.5) compares `t` with every entry of `T_X`, branch-free.
- Decapsulation re-encrypts, compares `B'` with `B''` and `C` with `C'` with `CT.memEq`, and
  selects `k'` or `s` with `CT.cmovArr` (Section 7.3).
- Decapsulation takes the secret key as its four fields at their fixed offsets: `sk_s` (`s`,
  secret), `pk` (`seedA || b`, public: it is the public key), `sk_ST` (`S^T`, secret) and
  `pkh` (public: a hash of the public key).
- Key generation derives `seedA = SHAKE(z)` from secret randomness. With SHAKE128 for `A`,
  everything stays secret and no value is published. With AES, the 16 bytes of `seedA` are
  declassified before `A` is generated (see `keyGenAES_ct` below).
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
def shake (p : Params) (pfx : String) (inA : Arr) (inOff inLen : Nat) (outA : Arr)
    (outOff outLen : Nat) : Stmt :=
  if p.shake256 then Keccak.shake256 pfx inA (cN inOff) inLen outA (cN outOff) outLen
  else Keccak.shake128 pfx inA (cN inOff) inLen outA (cN outOff) outLen

/-! ## Packing (Section 6.4)

Eight entries of `D` bits fill exactly `D` bytes, so both directions work on groups of eight
entries and `D` bytes, with shifts fixed when the program is built. In the bit stream of a
group, entry `e` occupies bits `[D e, D e + D)` and byte `k` bits `[8 k, 8 k + 8)`, most
significant bit first (Section 6.2). -/

/-- `Pack`: entries `src[0..count)`, each below `2^D`, into `D · count / 8` bytes of `dst` from
`dstOff`. -/
def pack (D : Nat) (src dst : Arr) (dstOff count : Nat) : Stmt :=
  let g := v "pk_g"
  let x := fun e => "pk_x" ++ toString e
  forR "pk_g" 0 (cN (count / 8)) (block <|
    (List.range 8).map (fun e => ld (x e) src ((g <<< 3) + cN e)) ++
    (List.range D).map fun k =>
      let es := (List.range 8).filter fun e => D * e < 8 * k + 8 && 8 * k < D * e + D
      st dst (cN dstOff + g * cN D + cN k)
        (orAll (es.map fun e => shiftBy (v (x e)) ((8 * k + 8 : Int) - (D * e + D))) &&& 0xFF))

/-- `Unpack`: `D · count / 8` bytes of `src` from `srcOff` into entries `dst[0..count)`. -/
def unpack (D : Nat) (src : Arr) (srcOff : Nat) (dst : Arr) (count : Nat) : Stmt :=
  let g := v "up_g"
  let y := fun k => "up_y" ++ toString k
  forR "up_g" 0 (cN (count / 8)) (block <|
    (List.range D).map (fun k => ld (y k) src (cN srcOff + g * cN D + cN k)) ++
    (List.range 8).map fun e =>
      let ks := (List.range D).filter fun k => 8 * k < D * e + D && D * e < 8 * k + 8
      st dst ((g <<< 3) + cN e)
        (orAll (ks.map fun k => shiftBy (v (y k)) ((D * e + D : Int) - (8 * k + 8))) &&& cN (2 ^ D - 1)))

/-! ## Encoding (Section 6.3)

Eight entries of `B` bits are `B` bytes of the bit string, least significant bit first. -/

/-- `ec(val) = val · 2^(D - B)`, for `val < 2^B`. -/
def ecE (p : Params) (val : Exp) : Exp := val <<< cN (p.D - p.B)

/-- `dc(c) = ⌊c · 2^B / q⌉ mod 2^B = ((c + 2^(D - B - 1)) >> (D - B)) mod 2^B`, for `c < q`. -/
def dcE (p : Params) (c : Exp) : Exp :=
  ((c + cN (2 ^ (p.D - p.B - 1))) >>> cN (p.D - p.B)) &&& cN (2 ^ p.B - 1)

/-- `Encode`: the `B · nHat^2` bits at `src[srcOff..)` into the 64 entries of `dst`. -/
def encode (p : Params) (src : Arr) (srcOff : Nat) (dst : Arr) : Stmt :=
  let g := v "ec_g"
  let y := fun t => "ec_y" ++ toString t
  forR "ec_g" 0 8 (block <|
    (List.range p.B).map (fun t => ld (y t) src (cN srcOff + g * cN p.B + cN t)) ++
    ["ec_w" ::= orAll ((List.range p.B).map fun t => shiftBy (v (y t)) (8 * t))] ++
    (List.range 8).map fun e =>
      st dst ((g <<< 3) + cN e) (ecE p (shiftBy (v "ec_w") (-(p.B * e : Int)) &&& cN (2 ^ p.B - 1))))

/-- `Decode`: the 64 entries of `src` (each below `q`) into `B · nHat^2` bits at
`dst[dstOff..)`. -/
def decode (p : Params) (src dst : Arr) (dstOff : Nat) : Stmt :=
  let g := v "dc_g"
  let x := fun e => "dc_x" ++ toString e
  forR "dc_g" 0 8 (block <|
    (List.range 8).map (fun e => ld (x e) src ((g <<< 3) + cN e)) ++
    ["dc_w" ::= orAll ((List.range 8).map fun e => shiftBy (dcE p (v (x e))) (p.B * e))] ++
    (List.range p.B).map fun t =>
      st dst (cN dstOff + g * cN p.B + cN t) (shiftBy (v "dc_w") (-(8 * t : Int)) &&& 0xFF))

/-! ## Sampling (Sections 6.5 and 6.6) -/

/-- `Sample(r)` as an expression of the 16-bit word `r` (a variable): `t = r >> 1`,
`e = Σ_{i < d} [t > T_X(i)]`, where `[t > T] = (T - t) >> 63` because `t, T < 2^15`, then
`e` is negated (two's complement) when `r[0] = 1`. The result is `Sample(r) mod 2^64`. -/
def sampleE (p : Params) (r : Var) : Stmt := block [
  "sa_t" ::= v r >>> 1,
  "sa_e" ::= ((List.range p.d).map fun i => (cN p.T[i]! - v "sa_t") >>> 63).foldl (· + ·) 0,
  "sa_s" ::= v r &&& 1,
  "sa_e" ::= ((((0 : Exp) - v "sa_s") ^^^ v "sa_e") + v "sa_s")]

/-- `SampleMatrix`: `dst[k] = Sample(r^(off + k)) mod 2^16` for `k < count`, where `r^(i)` is
the little-endian 16-bit word at bytes `2i, 2i + 1` of `src`. -/
def sampleMatrix (p : Params) (src : Arr) (off : Nat) (dst : Arr) (count : Nat) : Stmt :=
  let k := v "sa_k"
  forR "sa_k" 0 (cN count) (block [
    ld "sa_lo" src (cN (2 * off) + (k <<< 1)),
    ld "sa_hi" src (cN (2 * off + 1) + (k <<< 1)),
    "sa_r" ::= v "sa_lo" ||| (v "sa_hi" <<< 8),
    sampleE p "sa_r",
    st dst k (v "sa_e" &&& 0xFFFF)])

/-! ## Generating `A` (Section 6.7), one row at a time into `Arow` -/

/-- Before the rows: copy `seedA` (16 bytes at `seed[off..)`) after the two bytes of the row
index (SHAKE128), or build the AES tables and key schedule (AES). -/
def genSetup (p : Params) (seed : Arr) (off : Nat) : Stmt :=
  match p.prg with
  | .shake => copyArr "gs_" "ga_in" seed 16 2 off
  | .aes => AES.setup seed off

/-- Row `i` of `A` into `Arow[0..n)`, each entry reduced mod `q`. -/
def genRow (p : Params) (i : Exp) : Stmt :=
  let j := v "gj"
  match p.prg with
  | .shake => block [
      -- SHAKE128(i || seedA, 16 n), Section 6.7.2
      st "ga_in" 0 (i &&& 0xFF),
      st "ga_in" 1 (i >>> 8),
      Keccak.shake128 "ga_" "ga_in" 0 18 "ga_out" 0 (2 * p.n),
      forR "gj" 0 (cN p.n) (block [
        ld "g_lo" "ga_out" (j <<< 1),
        ld "g_hi" "ga_out" ((j <<< 1) + 1),
        st "Arow" j ((v "g_lo" ||| (v "g_hi" <<< 8)) &&& cN (p.q - 1))])]
  | .aes =>
      -- AES128(seedA, i || j || 0 ... 0) for j = 8 gj, Section 6.7.1: the first column is
      -- `i + 2^16 j`, the others zero
      forR "gj" 0 (cN (p.n / 8)) (block <|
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
  let gi := v "gi"
  let mj := v "mm_j"
  let mi := v "mm_i"
  let mk := v "mm_k"
  block [
    -- seedSE || k = SHAKE(pkh || u || salt, lenSE + lensec)
    shake p "h1_" "gin" 0 (2 * p.lenSec + p.lenSalt) "g" 0 (p.lenSE + p.lenSec),
    -- r = SHAKE(0x96 || seedSE, 16 (2 n nHat + nHat^2))
    st "sein" 0 0x96,
    copyArr "c1_" "sein" "g" p.lenSE 1 0,
    shake p "h2_" "sein" 0 (1 + p.lenSE) "rb" 0 (2 * (2 * n * nb + nb * nb)),
    -- S', E' (sampled straight into B''), E''
    sampleMatrix p "rb" 0 "Sp" (nb * n),
    sampleMatrix p "rb" (n * nb) "Bpp" (nb * n),
    sampleMatrix p "rb" (2 * n * nb) "Epp" (nb * nb),
    -- B'' = S' A + E': row i of A updates column i of S' times it
    genSetup p "pk" 0,
    forR "gi" 0 (cN n) (block <|
      [genRow p gi] ++
      (List.range nb).map (fun r => ld (sv r) "Sp" (cN (r * n) + gi)) ++
      [forR "mm_j" 0 (cN n) (block <|
        [ld "mm_a" "Arow" mj] ++
        (List.range nb).map fun r => block [
          ld "mm_t" "Bpp" (cN (r * n) + mj),
          st "Bpp" (cN (r * n) + mj) (v "mm_t" + v (sv r) * v "mm_a")])]),
    forR "mm_j" 0 (cN (nb * n)) (block [ld "mm_t" "Bpp" mj, st "Bpp" mj (v "mm_t" &&& mask)]),
    -- B = Unpack(b); C' = S' B + E'' + Encode(u)
    unpack p.D "pk" 16 "Bpk" (n * nb),
    encode p "gin" p.lenSec "Enc",
    forR "mm_i" 0 (cN nb) (block <|
      (List.range nb).map (fun j => acc j ::= 0) ++
      [forR "mm_k" 0 (cN n) (block <|
        [ld "mm_b" "Sp" (mi * cN n + mk)] ++
        (List.range nb).map fun j => block [
          ld "mm_c" "Bpk" ((mk <<< 3) + cN j),
          acc j ::= v (acc j) + v "mm_b" * v "mm_c"])] ++
      (List.range nb).map fun j => block [
        ld "mm_e" "Epp" ((mi <<< 3) + cN j),
        ld "mm_f" "Enc" ((mi <<< 3) + cN j),
        st "Cpp" ((mi <<< 3) + cN j) ((v (acc j) + v "mm_e" + v "mm_f") &&& mask)])]

/-! ## Decapsulation (Section 7.3)

Inputs: `ct` (public), `sk_s`, `pk` (public), `sk_ST`, `pkh` (public). Output: `ss`. -/

def decaps (p : Params) : Stmt :=
  let n := p.n
  let nb := p.nbar
  let mask := cN (p.q - 1)
  let mi := v "mm_i"
  let mk := v "mm_k"
  let ctB := p.ctBytes
  block [
    -- B' = Unpack(c1), C = Unpack(c2)
    unpack p.D "ct" 0 "Bp" (nb * n),
    unpack p.D "ct" p.c1Bytes "Cm" (nb * nb),
    -- S^T as 16-bit words (mod 2^16, which q divides)
    forR "w_k" 0 (cN (n * nb)) (block [
      ld "w_lo" "sk_ST" (v "w_k" <<< 1),
      ld "w_hi" "sk_ST" ((v "w_k" <<< 1) + 1),
      st "ST" (v "w_k") (v "w_lo" ||| (v "w_hi" <<< 8))]),
    -- M = C - B' S, with S[k, j] = S^T[j, k]
    forR "mm_i" 0 (cN nb) (block <|
      (List.range nb).map (fun j => acc j ::= 0) ++
      [forR "mm_k" 0 (cN n) (block <|
        [ld "mm_b" "Bp" (mi * cN n + mk)] ++
        (List.range nb).map fun j => block [
          ld "mm_c" "ST" (cN (j * n) + mk),
          acc j ::= v (acc j) + v "mm_b" * v "mm_c"])] ++
      (List.range nb).map fun j => block [
        ld "mm_e" "Cm" ((mi <<< 3) + cN j),
        st "M" ((mi <<< 3) + cN j) ((v "mm_e" - v (acc j)) &&& mask)]),
    -- gin = pkh || u' || salt, u' = Decode(M)
    copyArr "c2_" "gin" "pkh" p.lenSec,
    decode p "M" "gin" p.lenSec,
    copyArr "c3_" "gin" "ct" p.lenSalt (2 * p.lenSec) (p.c1Bytes + p.c2Bytes),
    -- seedSE' || k', B'', C'
    encryptCore p,
    -- kHat = k' if B' = B'' and C = C', else s
    memEq "q1_" "ok1" "Bp" "Bpp" (nb * n),
    memEq "q2_" "ok2" "Cm" "Cpp" (nb * nb),
    copyArr "c4_" "kh" "sk_s" p.lenSec,
    copyArr "c5_" "kp" "g" p.lenSec 0 p.lenSE,
    cmovArr "cm_" (v "ok1" &&& v "ok2") "kh" "kp" p.lenSec,
    -- ss = SHAKE(c1 || c2 || salt || kHat, lensec)
    copyArr "c6_" "fin" "ct" ctB,
    copyArr "c7_" "fin" "kh" p.lenSec ctB 0,
    shake p "h3_" "fin" 0 (ctB + p.lenSec) "ss" 0 p.lenSec]

/-! ## Encapsulation (Section 7.2)

Inputs: `pk` (public), `rand = u || salt`. Outputs: `ct`, `ss`. -/

def encaps (p : Params) : Stmt :=
  let ctB := p.ctBytes
  block [
    -- pkh = SHAKE(pk, lensec); gin = pkh || u || salt
    shake p "h0_" "pk" 0 p.pkBytes "gin" 0 p.lenSec,
    copyArr "c2_" "gin" "rand" (p.lenSec + p.lenSalt) p.lenSec 0,
    encryptCore p,
    -- c1 = Pack(B'), c2 = Pack(C), ct = c1 || c2 || salt
    pack p.D "Bpp" "ct" 0 (p.nbar * p.n),
    pack p.D "Cpp" "ct" p.c1Bytes (p.nbar * p.nbar),
    copyArr "c3_" "ct" "rand" p.lenSalt (p.c1Bytes + p.c2Bytes) p.lenSec,
    -- ss = SHAKE(c1 || c2 || salt || k, lensec)
    copyArr "c6_" "fin" "ct" ctB,
    copyArr "c7_" "fin" "g" p.lenSec ctB p.lenSE,
    shake p "h3_" "fin" 0 (ctB + p.lenSec) "ss" 0 p.lenSec]

/-! ## Key generation (Section 7.1.1)

Input: `rand = s || seedSE || z`. Outputs: `pk`, `sk`. -/

def keyGen (p : Params) : Stmt :=
  let n := p.n
  let nb := p.nbar
  let gi := v "gi"
  let mk := v "mm_k"
  let mask := cN (p.q - 1)
  let skST := p.lenSec + p.pkBytes
  block [
    -- seedA = SHAKE(z, lenA)
    (match p.prg with
     | .shake => shake p "h4_" "rand" (p.lenSec + p.lenSE) 16 "seedA" 0 16
     | .aes => block [
        shake p "h4_" "rand" (p.lenSec + p.lenSE) 16 "seedAs" 0 16,
        -- seedA is published as the first 16 bytes of pk: make it public for the AES
        -- table lookups that generate A
        forR "dl_i" 0 16 (block [
          ld "dl_x" "seedAs" (v "dl_i"),
          .declassify "dl_y" (v "dl_x"),
          st "seedA" (v "dl_i") (v "dl_y")])]),
    -- r = SHAKE(0x5F || seedSE, 32 n nHat); S^T and E
    st "sein" 0 0x5F,
    copyArr "c1_" "sein" "rand" p.lenSE 1 p.lenSec,
    shake p "h2_" "sein" 0 (1 + p.lenSE) "rb" 0 (4 * n * nb),
    sampleMatrix p "rb" 0 "ST" (nb * n),
    sampleMatrix p "rb" (n * nb) "E" (n * nb),
    -- B = A S + E, one row of A at a time, with S[k, j] = S^T[j, k]
    genSetup p "seedA" 0,
    forR "gi" 0 (cN n) (block <|
      [genRow p gi] ++
      (List.range nb).map (fun j => acc j ::= 0) ++
      [forR "mm_k" 0 (cN n) (block <|
        [ld "mm_a" "Arow" mk] ++
        (List.range nb).map fun j => block [
          ld "mm_c" "ST" (cN (j * n) + mk),
          acc j ::= v (acc j) + v "mm_a" * v "mm_c"])] ++
      (List.range nb).map fun j => block [
        ld "mm_e" "E" ((gi <<< 3) + cN j),
        st "Bm" ((gi <<< 3) + cN j) ((v (acc j) + v "mm_e") &&& mask)]),
    -- pk = seedA || Pack(B)
    copyArr "c2_" "pk" "seedA" 16,
    pack p.D "Bm" "pk" 16 (n * nb),
    -- pkh = SHAKE(pk, lensec)
    shake p "h5_" "pk" 0 p.pkBytes "pkhA" 0 p.lenSec,
    -- sk = s || pk || S^T || pkh
    copyArr "c3_" "sk" "rand" p.lenSec,
    copyArr "c4_" "sk" "pk" p.pkBytes p.lenSec 0,
    forR "w_k" 0 (cN (n * nb)) (block [
      ld "w_lo" "ST" (v "w_k"),
      st "sk" (cN skST + (v "w_k" <<< 1)) (v "w_lo" &&& 0xFF),
      st "sk" (cN (skST + 1) + (v "w_k" <<< 1)) (v "w_lo" >>> 8)]),
    copyArr "c5_" "sk" "pkhA" p.lenSec (skST + 2 * n * nb) 0]

/-! ## Policies -/

/-- The variables of a Keccak sponge with prefix `pfx` (see `KemImpl.Keccak`). -/
def spongeVars (pfx : String) : List Var :=
  let f := pfx ++ "f_"
  (List.range 25).map (fun i => f ++ "a" ++ toString i) ++
  (List.range 5).map (fun i => f ++ "c" ++ toString i) ++
  (List.range 5).map (fun i => f ++ "d" ++ toString i) ++
  (List.range 25).map (fun i => f ++ "b" ++ toString i) ++
  [f ++ "rc", f ++ "ir", pfx ++ "z", pfx ++ "blk", pfx ++ "j", pfx ++ "l", pfx ++ "x", pfx ++ "ob"]

/-- Loop counters. -/
def counters : List Var :=
  ["pk_g", "up_g", "ec_g", "dc_g", "sa_k", "gj", "gi", "mm_i", "mm_j", "mm_k", "w_k", "dl_i",
   "q1_i", "q2_i", "cm_i", "gs_i"] ++
  ["c1_", "c2_", "c3_", "c4_", "c5_", "c6_", "c7_"].map (· ++ "i") ++
  ["h0_", "h1_", "h2_", "h3_", "h4_", "h5_", "ga_"].flatMap Keccak.counters

/-- What generating `A` from a public seed uses. -/
def genVars : List Var := ["g_lo", "g_hi", "gs_x"] ++ spongeVars "ga_" ++ AES.vars
def genArrs : List Arr := ["Arow", "ga_in", "ga_out", "ga_S", "ga_f_RC"] ++ AES.arrs

/-- Decapsulation: the ciphertext, the public-key fields of the secret key and what is computed
from them alone (`B'` and `C` unpacked, `b` unpacked, `A`). Secret: `s`, `S^T`, and everything
computed from them. -/
def decapsPolicy : Policy :=
  ⟨counters ++ genVars ++ (List.range 16).map (fun k => "up_y" ++ toString k),
   ["ct", "pk", "pkh", "Bp", "Cm", "Bpk"] ++ genArrs⟩

/-- Encapsulation: the public key and what is computed from it alone. Secret: the randomness
`u || salt` and everything computed from it. -/
def encapsPolicy : Policy :=
  ⟨counters ++ genVars ++ (List.range 16).map (fun k => "up_y" ++ toString k),
   ["pk", "Bpk"] ++ genArrs⟩

/-- Key generation with SHAKE128 for `A`: only loop counters are public. -/
def keyGenShakePolicy : Policy := ⟨counters, []⟩

/-- Key generation with AES for `A`: the declassified `seedA` and what is computed from it
alone (`A` and the AES state). -/
def keyGenAESPolicy : Policy := ⟨counters ++ genVars ++ ["dl_y"], ["seedA"] ++ genArrs⟩

def keyGenPolicy (p : Params) : Policy :=
  match p.prg with
  | .shake => keyGenShakePolicy
  | .aes => keyGenAESPolicy

end KemImpl.Frodo
