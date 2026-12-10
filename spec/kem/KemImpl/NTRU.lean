import KemImpl.NTRU.Common
import KemImpl.Keccak
import KemSpec.NTRU

/-!
# NTRU (ntru-hps and ntru-hrss) in the constant-time language

Arrays hold one coefficient or one byte per cell. Coefficients modulo `q` are words whose low
`log q` bits matter (`q` is a power of two, so reduction is a mask); coefficients modulo 3 are
in `{0, 1, 2}`, with 2 standing for -1. Products are exact schoolbook products reduced modulo
`x^n - 1`. Inversion modulo 2 and 3 is the fixed-iteration divstep algorithm
(`2(n-1) - 1` steps, swaps by masks); the inverse modulo `q` follows by Newton iteration
(§1.9.2). `Fixed_Type` sorts with the bitonic network of `KemImpl.NTRU.Common`.

One deliberate difference from the reference: its `poly_S3_mul` reduces the integer product
modulo `q` before reducing modulo 3, which is exact only while every coefficient of the product
of two `{0, 1, 2}` polynomials stays below `q`, i.e. `4n ≤ q`. That holds for
ntruhps2048509, ntruhps4096821 and ntruhrss701 but not for ntruhps2048677 (`4 · 677 > 2048`).
Here the product is reduced modulo 3 directly, which is what §1.11.4 asks for; honest inputs
never come near the bound, so the vectors cannot tell the two apart.

Programs:
* `decaps`: inputs `sk`, `ct`; output `ss`.
* `encaps`: inputs `pk`, `rand` (the `Sample_rm` bytes); outputs `ct`, `ss`.
* `keygen`: input `rand` (`fg_bits ‖ prf_key`); outputs `pk`, `sk`.
-/

namespace KemImpl.NTRU
open CT KemImpl.NTRUCommon

variable (P : KemSpec.NTRU.Params)

def cn (n : Nat) : Exp := .const n.toUInt64
def qm1 : Exp := cn (P.q - 1)

/-! ## Encodings (§1.8) -/

/-- `dst[i] := ` the `log q`-bit field `i` of `src[off ..]`, for `i < cnt`. A field spans two
bytes, or three when it starts after bit `16 − log q` of its first byte; the third byte is read
only then (under a branch on the public bit offset), so the last field reads nothing past the
packed bytes. -/
def unpackQ (pfx : String) (dst src : Arr) (off : Exp) (cnt : Nat) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"; let w := pfx ++ "w"; let bp := pfx ++ "bp"
  let byte (k : Nat) : Stmt := block [
    ld x src (off + (v bp >>> 3) + cn k), w ::= v w ||| (v x <<< cn (8 * k))]
  forR i 0 (cn cnt) (block <|
    [bp ::= v i * cn P.logq, w ::= 0, byte 0, byte 1,
     ifNZ (ltBit (cn (16 - P.logq)) (v bp &&& 7)) (byte 2) .skip,
     st dst (v i) ((v w >>> (v bp &&& 7)) &&& qm1 P)])

/-- §1.8.4 unpack_Rq0: the first `n - 1` coefficients, then `a_{n-1} := -Σ a_i`. -/
def unpackRq0 (pfx : String) (dst src : Arr) (off : Exp) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"; let s := pfx ++ "sum"
  block [
    unpackQ P pfx dst src off (P.n - 1),
    s ::= 0,
    forR i 0 (cn (P.n - 1)) (block [ld x dst (v i), s ::= v s - v x]),
    st dst (cn (P.n - 1)) (v s)]

/-- §1.8.6 unpack_Sq: the first `n - 1` coefficients, `a_{n-1} := 0`. -/
def unpackSq (pfx : String) (dst src : Arr) (off : Exp) : Stmt :=
  block [unpackQ P pfx dst src off (P.n - 1), st dst (cn (P.n - 1)) 0]

/-- §1.8.3/§1.8.5 pack_Rq0, pack_Sq: `dst[off .. off + packed_sq_bytes) := ` the low
`log q` bits of `src[0 .. n-1)`, least significant first. `T` is a work array. -/
def packQ (pfx : String) (dst : Arr) (off : Exp) (src : Arr) (T : Arr) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"; let y := pfx ++ "y"; let bp := pfx ++ "bp"
  let nb := P.packedSqBytes
  block [
    forR i 0 (cn (nb + 3)) (st T (v i) 0),
    forR i 0 (cn (P.n - 1)) (block <|
      [bp ::= v i * cn P.logq, ld x src (v i), x ::= (v x &&& qm1 P) <<< (v bp &&& 7)] ++
      (List.range 3).map (fun k => block [
        ld y T ((v bp >>> 3) + cn k),
        st T ((v bp >>> 3) + cn k) (v y ||| ((v x >>> cn (8 * k)) &&& 0xFF))])),
    forR i 0 (cn nb) (block [ld x T (v i), st dst (off + v i) (v x)])]

/-- §1.8.8 unpack_S3: coefficient `5b + j` is digit `j` of byte `b` in radix 3; `a_{n-1} := 0`. -/
def unpackS3 (pfx : String) (dst src : Arr) (off : Exp) : Stmt :=
  let b := pfx ++ "b"; let x := pfx ++ "x"; let d := pfx ++ "d"
  let digits (byteIdx : Exp) (cnt : Nat) : List Stmt :=
    [ld x src (off + byteIdx)] ++ (List.range cnt).map fun j => block [
      divmodC pfx x d 3 (v x), st dst (byteIdx * 5 + cn j) (v d)]
  let full := (P.n - 1) / 5
  block <|
    [forR b 0 (cn full) (block (digits (v b) 5))] ++
    (if (P.n - 1) % 5 = 0 then [] else digits (cn full) ((P.n - 1) % 5)) ++
    [st dst (cn (P.n - 1)) 0]

/-- §1.8.7 pack_S3 of `src` (coefficients in `{0, 1, 2}`) into `dst[off ..]`. -/
def packS3 (pfx : String) (dst : Arr) (off : Exp) (src : Arr) : Stmt :=
  let b := pfx ++ "b"; let x := pfx ++ "x"; let y := pfx ++ "y"
  let byte (byteIdx : Exp) (cnt : Nat) : List Stmt :=
    [x ::= 0] ++ (List.range cnt).reverse.map (fun j => block [
      ld y src (byteIdx * 5 + cn j), x ::= v x * 3 + v y]) ++ [st dst (off + byteIdx) (v x)]
  let full := (P.n - 1) / 5
  block <|
    [forR b 0 (cn full) (block (byte (v b) 5))] ++
    (if (P.n - 1) % 5 = 0 then [] else byte (cn full) ((P.n - 1) % 5))

/-! ## Arithmetic -/

/-- `a := a mod 3` coefficient-wise, then modulo `Φn`: `a_i := (a_i + 2 a_{n-1}) mod 3`. -/
def mod3PhiN (pfx : String) (a : Arr) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"; let last := pfx ++ "last"
  block [
    ld last a (cn (P.n - 1)),
    forR i 0 (cn P.n) (block [
      ld x a (v i), modC pfx x 3 (v x + v last * 2), st a (v i) (v x)])]

/-- Modulo `(q, Φn)`: `a_i := a_i - a_{n-1}`. -/
def modqPhiN (pfx : String) (a : Arr) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"; let last := pfx ++ "last"
  block [
    ld last a (cn (P.n - 1)),
    forR i 0 (cn P.n) (block [ld x a (v i), st a (v i) (v x - v last)])]

/-- `{0, 1, 2} → {0, 1, q-1}`. -/
def z3ToZq (pfx : String) (a : Arr) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"
  forR i 0 (cn P.n) (block [
    ld x a (v i), st a (v i) (v x ||| (((0 : Exp) - (v x >>> 1)) &&& qm1 P))])

/-- `out := a · b mod (x^n - 1)` (exact, modulo `2^64`); `fg` is a work array. `out` may be
`a` or `b`. -/
def mulRq (pfx : String) (out a b fg : Arr) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"; let y := pfx ++ "y"
  block [
    mulFull pfx fg a b P.n,
    forR i 0 (cn (P.n - 1)) (block [
      ld x fg (v i), ld y fg (v i + cn P.n), st out (v i) (v x + v y)]),
    ld x fg (cn (P.n - 1)), st out (cn (P.n - 1)) (v x)]

/-- `out := S3(a)` for `a` in `R/q`: centre each coefficient in `[-q/2, q/2)` (add `-q mod 3`
to the upper half), then reduce modulo `(3, Φn)`. -/
def rqToS3 (pfx : String) (out a : Arr) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"
  block [
    forR i 0 (cn P.n) (block [
      ld x a (v i), x ::= v x &&& qm1 P,
      st out (v i) (v x + ((v x >>> cn (P.logq - 1)) <<< cn (1 - P.logq % 2)))]),
    mod3PhiN P pfx out]

/-- The divstep inverse in `S/3` (`m = 3`) or `S/2` (`m = 2`) of `a` (coefficients in
`{0, 1, 2}`), into `out`: `f = Φn`, `g = ` `a` reduced modulo `Φn` and reversed. -/
def s23Inv (m : Nat) (pfx : String) (out a : Arr) : Stmt :=
  let n := P.n
  let i := pfx ++ "i"; let f := pfx ++ "F"; let g := pfx ++ "G"; let vv := pfx ++ "V"
  let w := pfx ++ "W"; let delta := pfx ++ "delta"; let sign := pfx ++ "sign"
  let swap := pfx ++ "swap"; let t := pfx ++ "t"; let x := pfx ++ "x"; let y := pfx ++ "y"
  let f0 := pfx ++ "f0"; let g0 := pfx ++ "g0"; let last := pfx ++ "last"
  let red (dst : Var) (e : Exp) : Stmt := if m = 3 then modC pfx dst 3 e else dst ::= e &&& 1
  block [
    forR i 0 (cn n) (block [st vv (v i) 0, st w (v i) 0, st f (v i) 1]),
    st w 0 1,
    ld last a (cn (n - 1)),
    forR i 0 (cn (n - 1)) (block [
      ld x a (v i),
      if m = 3 then modC pfx x 3 ((v x &&& 3) + (v last &&& 3) * 2) else x ::= (v x ^^^ v last) &&& 1,
      st g (cn (n - 2) - v i) (v x)]),
    st g (cn (n - 1)) 0,
    delta ::= 1,
    forR (pfx ++ "loop") 0 (cn (2 * (n - 1) - 1)) (block [
      forR i 0 (cn (n - 1)) (block [ld x vv (cn (n - 2) - v i), st vv (cn (n - 1) - v i) (v x)]),
      st vv 0 0,
      ld f0 f 0, ld g0 g 0,
      red sign (if m = 3 then v g0 * v f0 * 2 else v g0 &&& v f0),
      swap ::= negMask (((0 : Exp) - v delta) &&& ((0 : Exp) - v g0)),
      delta ::= v delta ^^^ (v swap &&& (v delta ^^^ ((0 : Exp) - v delta))),
      delta ::= v delta + 1,
      forR i 0 (cn n) (block [
        ld x f (v i), ld y g (v i), t ::= v swap &&& (v x ^^^ v y),
        st f (v i) (v x ^^^ v t), st g (v i) (v y ^^^ v t),
        ld x vv (v i), ld y w (v i), t ::= v swap &&& (v x ^^^ v y),
        st vv (v i) (v x ^^^ v t), st w (v i) (v y ^^^ v t)]),
      -- g := (g + sign f) / x, w := w + sign v
      forR i 0 (cn (n - 1)) (block [
        ld x g (v i + 1), ld y f (v i + 1),
        if m = 3 then modC pfx x 3 (v x + v sign * v y) else x ::= v x ^^^ (v sign &&& v y),
        st g (v i) (v x)]),
      st g (cn (n - 1)) 0,
      forR i 0 (cn n) (block [
        ld x w (v i), ld y vv (v i),
        if m = 3 then modC pfx x 3 (v x + v sign * v y) else x ::= v x ^^^ (v sign &&& v y),
        st w (v i) (v x)])]),
    ld sign f 0,
    forR i 0 (cn (n - 1)) (block [
      ld x vv (cn (n - 2) - v i),
      if m = 3 then modC pfx x 3 (v sign * v x) else .skip,
      st out (v i) (v x)]),
    st out (cn (n - 1)) 0]

/-- §1.9.2: `out := a⁻¹` in `R/q` from the inverse modulo 2 by four Newton steps
`r := r (2 - a r)`. `T1`, `T2`, `T3` and `fg` are work arrays. -/
def rqInv (pfx : String) (out a : Arr) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"
  let b := pfx ++ "B"; let c := pfx ++ "C"; let fg := pfx ++ "FG"
  block [
    s23Inv P 2 (pfx ++ "2") out a,
    forR i 0 (cn P.n) (block [ld x a (v i), st b (v i) ((0 : Exp) - v x)]),
    forR (pfx ++ "it") 0 4 (block [
      mulRq P pfx c out b fg,
      ld x c 0, st c 0 (v x + 2),
      mulRq P pfx out c out fg])]

/-- §1.9.3 Lift of `m` (coefficients in `{0, 1, 2}`) into `out`, in `R/q`. For ntru-hrss,
`b = m / Φ1` in `S/3` by the linear recurrence of the reference (§1.9.3 note), then
`out = Φ1 · b`. -/
def lift (pfx : String) (out m : Arr) : Stmt :=
  let n := P.n; let i := pfx ++ "i"; let x := pfx ++ "x"; let y := pfx ++ "y"; let b := pfx ++ "Bl"
  match P.kind with
  | .hps => block [copyArr pfx out m n, z3ToZq P pfx out]
  | .hrss =>
    let t := 3 - n % 3
    let a (k : Nat) : Exp := v (pfx ++ "a" ++ toString k)
    let zj := pfx ++ "zj"; let b0 := pfx ++ "b0"; let b1 := pfx ++ "b1"; let b2 := pfx ++ "b2"
    block [
      ld (pfx ++ "a0") m 0, ld (pfx ++ "a1") m 1, ld (pfx ++ "a2") m 2,
      b0 ::= a 0 * cn (2 - t) + a 2 * cn t,
      b1 ::= a 1 * cn (2 - t),
      b2 ::= a 2 * cn (2 - t),
      zj ::= 0,
      forR i 3 (cn n) (block [
        ld x m (v i),
        b0 ::= v b0 + v x * (v zj + cn (2 * t)),
        b1 ::= v b1 + v x * (v zj + cn t),
        b2 ::= v b2 + v x * v zj,
        zj ::= (v zj + cn t) % 3]),
      b1 ::= v b1 + a 0 * (v zj + cn t),
      b2 ::= v b2 + a 0 * v zj,
      b2 ::= v b2 + a 1 * (v zj + cn t),
      st b 0 (v b0), st b 1 (v b1), st b 2 (v b2),
      forR i 3 (cn n) (block [
        ld x b (v i - 3), ld y m (v i), x ::= v x + v y * 2,
        ld y m (v i - 1), x ::= v x + v y * 2,
        ld y m (v i - 2), st b (v i) (v x + v y * 2)]),
      mod3PhiN P pfx b,
      z3ToZq P pfx b,
      ld x b 0, st out 0 ((0 : Exp) - v x),
      forR i 0 (cn (n - 1)) (block [
        ld x b (v i), ld y b (v i + 1), st out (v i + 1) (v x - v y)])]

/-! ## Sampling (§1.10) -/

/-- §1.10.3 Ternary: `dst[i] := src[off + i] mod 3` for `i < n - 1`; `dst[n-1] := 0`. -/
def ternary (pfx : String) (dst src : Arr) (off : Exp) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"
  block [
    forR i 0 (cn (P.n - 1)) (block [ld x src (off + v i), modC pfx x 3 (v x), st dst (v i) (v x)]),
    st dst (cn (P.n - 1)) 0]

/-- §1.10.4 Ternary_Plus: flip the signs of the even coefficients when `Σ v_i v_{i+1} < 0`,
computed with signed words. -/
def ternaryPlus (pfx : String) (dst src : Arr) (off : Exp) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"; let y := pfx ++ "y"; let s := pfx ++ "sum"
  block [
    ternary P pfx dst src off,
    -- {0, 1, 2} → {0, 1, -1}
    forR i 0 (cn P.n) (block [ld x dst (v i), st dst (v i) (v x ||| ((0 : Exp) - (v x >>> 1)))]),
    s ::= 0,
    forR i 0 (cn (P.n - 1)) (block [ld x dst (v i), ld y dst (v i + 1), s ::= v s + v x * v y]),
    s ::= 1 ||| negMask (v s),
    forR i 0 (cn ((P.n + 1) / 2)) (block [
      ld x dst (v i <<< 1), st dst (v i <<< 1) (v s * v x)]),
    -- {0, 1, -1} → {0, 1, 2}
    forR i 0 (cn P.n) (block [ld x dst (v i), st dst (v i) (v x + (3 &&& negMask (v x)))])]

/-- §1.10.5 Fixed_Type: tag 30-bit words, sort them as signed 32-bit integers (flipping bit
31 turns that order into the unsigned one), keep the tags. `L` is a work array. -/
def fixedType (pfx : String) (dst src : Arr) (off : Exp) (L : Arr) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"; let w := pfx ++ "w"; let bp := pfx ++ "bp"
  let half := P.q / 16 - 1
  let byte (k : Nat) : Stmt := block [
    ld x src (off + (v bp >>> 3) + cn k), w ::= v w ||| (v x <<< cn (8 * k))]
  -- The fifth byte is read only when the word starts at bit 3 or later of its first byte
  -- (`bp mod 8` is 4 or 6): otherwise all 30 bits are in four bytes, and for the last word
  -- the fifth byte would lie past the end of `src`. `bp` is public.
  let word (tag : Nat) : Stmt := block <|
    [bp ::= v i * 30, w ::= 0] ++ (List.range 4).map byte ++
    [ifNZ (ltBit 2 (v bp &&& 7)) (byte 4) .skip,
     st L (v i) (((((v w >>> (v bp &&& 7)) &&& 0x3FFFFFFF) <<< 2) ||| cn tag) ^^^ 0x80000000)]
  block [
    forR i 0 (cn half) (word 1),
    forR i (cn half) (cn (2 * half)) (word 2),
    forR i (cn (2 * half)) (cn (P.n - 1)) (word 0),
    sort pfx L (P.n - 1),
    forR i 0 (cn (P.n - 1)) (block [ld x L (v i), st dst (v i) (v x &&& 3)]),
    st dst (cn (P.n - 1)) 0]

/-- §1.10.1 Sample_fg / §1.10.2 Sample_rm: the first polynomial from `src[off ..]`, the second
from `src[off + n - 1 ..]`. -/
def sample (keys : Bool) (pfx : String) (a b src : Arr) (off : Exp) (L : Arr) : Stmt :=
  let off2 := off + cn (P.n - 1)
  match P.kind, keys with
  | .hps, _ => block [ternary P pfx a src off, fixedType P pfx b src off2 L]
  | .hrss, true => block [ternaryPlus P pfx a src off, ternaryPlus P pfx b src off2]
  | .hrss, false => block [ternary P pfx a src off, ternary P pfx b src off2]

/-! ## The KEM (§1.11, §1.12) -/

def s3b : Nat := P.packedS3Bytes

/-- §1.11.4 DPKE_Decrypt and §1.12.3 Decapsulate. -/
def decaps : Stmt :=
  let n := P.n; let i := "di"; let x := "dx"; let y := "dy"
  let fail := "dfail"; let t := "dt"
  let used := ((P.n - 1) * P.logq) % 8
  block [
    unpackRq0 P "du" "c" "ct" 0,
    unpackS3 P "du" "f" "sk" 0,
    z3ToZq P "dz" "f",
    mulRq P "dm" "cf" "c" "f" "fg",
    rqToS3 P "dr" "mf" "cf",
    unpackS3 P "du" "finv3" "sk" (cn (s3b P)),
    mulRq P "dm" "m" "mf" "finv3" "fg",
    mod3PhiN P "dr" "m",
    packS3 P "dp" "rm" (cn (s3b P)) "m",
    -- the unused bits of the last ciphertext byte
    ld x "ct" (cn (P.kemCiphertextBytes - 1)),
    t ::= v x &&& .const (((0xFF : Nat) <<< (8 - used)) % 256).toUInt64,
    -- m ∈ L_m (ntru-hps): as many 1s as 2s, and q/8 - 2 of them in all
    (match P.kind with
     | .hps => block [
        "dps" ::= 0, "dms" ::= 0,
        forR i 0 (cn n) (block [ld x "m" (v i),
          "dps" ::= v "dps" + (v x &&& 1), "dms" ::= v "dms" + (v x &&& 2)]),
        t ::= v t ||| (v "dps" ^^^ (v "dms" >>> 1)) ||| (v "dms" ^^^ cn P.weight)]
     | .hrss => .skip),
    -- b = c - Lift(m);  r = b · hq mod (q, Φn)
    lift P "dl" "liftm" "m",
    forR i 0 (cn n) (block [ld x "c" (v i), ld y "liftm" (v i), st "b" (v i) (v x - v y)]),
    unpackSq P "du" "invh" "sk" (cn (2 * s3b P)),
    mulRq P "dm" "r" "b" "invh" "fg",
    modqPhiN P "dq" "r",
    -- r ∈ L_r: coefficients in {0, 1, q-1}
    forR i 0 (cn (n - 1)) (block [ld x "r" (v i),
      t ::= v t ||| ((v x + 1) &&& cn (P.q - 4)) ||| ((v x + 2) &&& 4)]),
    ld x "r" (cn (n - 1)), t ::= v t ||| (v x &&& qm1 P),
    fail ::= 1 - isZero (v t),
    -- {0, 1, q-1} → {0, 1, 2}
    forR i 0 (cn n) (block [ld x "r" (v i), x ::= v x &&& qm1 P,
      st "r" (v i) (3 &&& (v x ^^^ (v x >>> cn (P.logq - 1))))]),
    packS3 P "dp" "rm" 0 "r",
    KemImpl.Keccak.sha3_256 "dh_" "rm" 0 (P.dpkePlaintextBytes) "ss" 0,
    -- implicit rejection: H(prf_key ‖ c)
    copyArr "dc" "buf" "sk" P.prfKeyBytes 0 P.dpkePrivateKeyBytes,
    copyArr "dc" "buf" "ct" P.kemCiphertextBytes P.prfKeyBytes 0,
    KemImpl.Keccak.sha3_256 "dh_" "buf" 0 (P.prfKeyBytes + P.kemCiphertextBytes) "rk" 0,
    cmovArr "dv" (v fail) "ss" "rk" 32]

/-- §1.11.3 DPKE_Encrypt and §1.12.2 Encapsulate. -/
def encaps : Stmt :=
  let i := "ei"; let x := "ex"; let y := "ey"
  block [
    sample P false "es" "r" "m" "rand" 0 "eL",
    packS3 P "ep" "rm" 0 "r",
    packS3 P "ep" "rm" (cn (s3b P)) "m",
    KemImpl.Keccak.sha3_256 "eh_" "rm" 0 (P.dpkePlaintextBytes) "ss" 0,
    z3ToZq P "ez" "r",
    unpackRq0 P "eu" "h" "pk" 0,
    mulRq P "em" "ctp" "r" "h" "fg",
    lift P "el" "liftm" "m",
    forR i 0 (cn P.n) (block [ld x "ctp" (v i), ld y "liftm" (v i), st "ctp" (v i) (v x + v y)]),
    packQ P "eq" "ct" 0 "ctp" "eT"]

/-- §1.11.1–§1.11.2 DPKE_Key_Pair and §1.12.1 Key_Pair. -/
def keygen : Stmt :=
  let n := P.n; let i := "ki"; let x := "kx"; let y := "ky"
  block [
    sample P true "ks" "f" "g" "rand" 0 "kL",
    s23Inv P 3 "k3" "finv3" "f",
    packS3 P "kp" "sk" 0 "f",
    packS3 P "kp" "sk" (cn (s3b P)) "finv3",
    z3ToZq P "kz" "f",
    z3ToZq P "kz" "g",
    (match P.kind with
     | .hps => forR i 0 (cn n) (block [ld x "g" (v i), st "g" (v i) (v x * 3)])
     | .hrss => block [
        forR i 0 (cn (n - 1)) (block [
          ld x "g" (cn (n - 2) - v i), ld y "g" (cn (n - 1) - v i),
          st "g" (cn (n - 1) - v i) ((v x - v y) * 3)]),
        ld x "g" 0, st "g" 0 ((0 : Exp) - v x * 3)]),
    mulRq P "km" "gf" "g" "f" "fg",
    rqInv P "kr" "invgf" "gf",
    mulRq P "km" "tmp" "invgf" "f" "fg",
    mulRq P "km" "invh" "tmp" "f" "fg",
    modqPhiN P "kq" "invh",
    packQ P "kk" "sk" (cn (2 * s3b P)) "invh" "kT",
    mulRq P "km" "tmp" "invgf" "g" "fg",
    mulRq P "km" "h" "tmp" "g" "fg",
    packQ P "kk" "pk" 0 "h" "kT",
    copyArr "kc" "sk" "rand" P.prfKeyBytes P.dpkePrivateKeyBytes P.sampleKeyBytes]

/-! ## Constant time -/

/-- Public variables computed from loop counters only: bit positions in packed strings, and
the period-3 sequence `zj` in the ntru-hrss Lift. -/
def indexVars (pfxs : List String) : List Var := pfxs.map (· ++ "bp")
def liftVars (pfx : String) : List Var := [pfx ++ "zj"]

/-- Decapsulation: the ciphertext is public; the secret key and everything computed from it
are secret. -/
def decapsPolicy : Policy :=
  ⟨dedup (loopVars (decaps P)) ++ indexVars ["du"] ++ liftVars "dl", ["ct"]⟩

/-- Encapsulation: the public key is public; the randomness and everything computed from it
are secret. -/
def encapsPolicy : Policy :=
  ⟨dedup (loopVars (encaps P)) ++ indexVars ["es", "eu", "eq"] ++ sortPub "es" ++ liftVars "el",
    ["pk"]⟩

/-- Key generation: everything but the loop counters and index variables is secret. -/
def keygenPolicy : Policy :=
  ⟨dedup (loopVars (keygen P)) ++ indexVars ["ks", "kk"] ++ sortPub "ks", []⟩

/-! ## Theorems

No program declassifies: each theorem follows from `check .std` by `ConstantTime.of_check`. -/

theorem ntruhps2048509_keygen_ct :
    ConstantTime .std (keygenPolicy KemSpec.NTRU.hps2048509) (keygen KemSpec.NTRU.hps2048509) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhps2048509_encaps_ct :
    ConstantTime .std (encapsPolicy KemSpec.NTRU.hps2048509) (encaps KemSpec.NTRU.hps2048509) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhps2048509_decaps_ct :
    ConstantTime .std (decapsPolicy KemSpec.NTRU.hps2048509) (decaps KemSpec.NTRU.hps2048509) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhps2048677_keygen_ct :
    ConstantTime .std (keygenPolicy KemSpec.NTRU.hps2048677) (keygen KemSpec.NTRU.hps2048677) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhps2048677_encaps_ct :
    ConstantTime .std (encapsPolicy KemSpec.NTRU.hps2048677) (encaps KemSpec.NTRU.hps2048677) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhps2048677_decaps_ct :
    ConstantTime .std (decapsPolicy KemSpec.NTRU.hps2048677) (decaps KemSpec.NTRU.hps2048677) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhps4096821_keygen_ct :
    ConstantTime .std (keygenPolicy KemSpec.NTRU.hps4096821) (keygen KemSpec.NTRU.hps4096821) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhps4096821_encaps_ct :
    ConstantTime .std (encapsPolicy KemSpec.NTRU.hps4096821) (encaps KemSpec.NTRU.hps4096821) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhps4096821_decaps_ct :
    ConstantTime .std (decapsPolicy KemSpec.NTRU.hps4096821) (decaps KemSpec.NTRU.hps4096821) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhrss701_keygen_ct :
    ConstantTime .std (keygenPolicy KemSpec.NTRU.hrss701) (keygen KemSpec.NTRU.hrss701) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhrss701_encaps_ct :
    ConstantTime .std (encapsPolicy KemSpec.NTRU.hrss701) (encaps KemSpec.NTRU.hrss701) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem ntruhrss701_decaps_ct :
    ConstantTime .std (decapsPolicy KemSpec.NTRU.hrss701) (decaps KemSpec.NTRU.hrss701) :=
  .of_check (by decide +kernel) (by decide +kernel)
end KemImpl.NTRU
