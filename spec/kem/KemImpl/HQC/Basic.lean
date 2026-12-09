import CT.Lib
import KemImpl.Keccak
import KemSpec.HQC

/-!
# HQC in the constant-time language: arithmetic building blocks

* GF(2^8) multiplication without tables (carry-less product by masks, two reduction steps) and
  inversion by a fixed addition chain.
* Byte strings (one byte per cell) to and from 64-bit words.
* Multiplication in `F_2[X]/(X^n − 1)` of a dense vector by a vector given by its support: for each
  support position `p = 64q + r` the dense vector is shifted by `r` bits (a shift by a secret
  amount, which `LeakModel.std` and `LeakModel.mulVar` treat as constant time) and then by `q`
  words through a barrel shifter, one stage per bit of `q`, each stage selecting with a mask over
  a fixed range of words. Memory addresses depend on loop counters only.
* The two fixed-weight samplers.

Builders name their temporaries with fixed short names; the programs that use them run them one
after another, never nested, so sharing names is safe.
-/

namespace KemImpl.HQC
open CT

/-- A constant. -/
def nat (n : Nat) : Exp := .const n.toUInt64

/-! ## GF(2^8) -/

/-- Carry-less product of two bytes: `Σ_i [b_i] (a << i)`. -/
def clmulE (a b : Exp) : Exp :=
  (List.range 8).foldl (fun (acc : Exp) (i : Nat) =>
    acc ^^^ (((0 : Exp) - ((b >>> nat i) &&& 1)) &&& (a <<< nat i))) 0

/-- One reduction step: `x^8 = x^4 + x^3 + x^2 + 1`. -/
def gfFoldE (p h : Exp) : Exp := (p &&& (255 : Exp)) ^^^ h ^^^ (h <<< 2) ^^^ (h <<< 3) ^^^ (h <<< 4)

/-- `dst := a · b` in GF(2^8), for `a, b < 256`. -/
def gfMulS (dst : Var) (a b : Exp) : Stmt := block [
  "ga" ::= a,
  "gb" ::= b,
  "gp" ::= clmulE (v "ga") (v "gb"),
  "gh" ::= v "gp" >>> 8,
  "gp" ::= gfFoldE (v "gp") (v "gh"),
  "gh" ::= v "gp" >>> 8,
  dst ::= gfFoldE (v "gp") (v "gh")]

/-- The same computation on words. -/
def gfMulW (a b : UInt64) : UInt64 :=
  let p := (List.range 8).foldl (fun (acc : UInt64) (i : Nat) =>
    acc ^^^ ((0 - ((b >>> i.toUInt64) &&& 1)) &&& (a <<< i.toUInt64))) 0
  let h := p >>> 8
  let p := (p &&& (255 : UInt64)) ^^^ h ^^^ (h <<< 2) ^^^ (h <<< 3) ^^^ (h <<< 4)
  let h := p >>> 8
  (p &&& (255 : UInt64)) ^^^ h ^^^ (h <<< 2) ^^^ (h <<< 3) ^^^ (h <<< 4)

/-- `dst := a^{-1} = a^254` by the addition chain 1 2 3 4 7 11 15 30 60 120 127 254. -/
def gfInvS (dst : Var) (a : Exp) : Stmt := block [
  "ia" ::= a,
  gfMulS "i2" (v "ia") (v "ia"),     -- a^2
  gfMulS "i3" (v "i2") (v "ia"),     -- a^3
  gfMulS "i4" (v "i2") (v "i2"),     -- a^4
  gfMulS "i7" (v "i4") (v "i3"),     -- a^7
  gfMulS "ix" (v "i7") (v "i4"),     -- a^11
  gfMulS "ix" (v "ix") (v "i4"),     -- a^15
  gfMulS "ix" (v "ix") (v "ix"),     -- a^30
  gfMulS "ix" (v "ix") (v "ix"),     -- a^60
  gfMulS "ix" (v "ix") (v "ix"),     -- a^120
  gfMulS "ix" (v "ix") (v "i7"),     -- a^127
  gfMulS dst (v "ix") (v "ix")]      -- a^254

/-! ## Arrays -/

/-- `dst[dOff + i] := src[sOff + i]` for `i < n`. -/
def copy (dst : Arr) (dOff : Nat) (src : Arr) (sOff n : Nat) : Stmt :=
  forR "wi" 0 (nat n) (block [
    ld "wx" src (v "wi" + nat sOff),
    st dst (v "wi" + nat dOff) (v "wx")])

/-- `dst[0, n) := 0` -/
def zero (dst : Arr) (n : Nat) : Stmt := forR "wi" 0 (nat n) (st dst (v "wi") 0)

/-- `dst[i] := src[sOff + 8i] + 2^8 src[sOff + 8i + 1] + ⋯` for `i < ⌈nb/8⌉`: `nb` bytes as
little-endian words. -/
def bytesToWords (dst : Arr) (src : Arr) (sOff nb : Nat) : Stmt :=
  let full := nb / 8
  let rest := nb % 8
  let word (base : Exp) (cnt : Nat) : Stmt := block <|
    ["wy" ::= 0] ++
    (List.range cnt).map (fun b => block [
      ld "wx" src (base + nat b),
      "wy" ::= v "wy" ||| (v "wx" <<< nat (8 * b))])
  block [
    forR "wi" 0 (nat full) (block [
      word ((v "wi" <<< 3) + nat sOff) 8,
      st dst (v "wi") (v "wy")]),
    if rest = 0 then .skip else block [
      word (nat (sOff + 8 * full)) rest,
      st dst (nat full) (v "wy")]]

/-- `dst[dOff + j] := byte j of the words src`, for `j < nb`. -/
def wordsToBytes (dst : Arr) (dOff : Nat) (src : Arr) (nb : Nat) : Stmt :=
  forR "wi" 0 (nat nb) (block [
    ld "wx" src (v "wi" >>> 3),
    st dst (v "wi" + nat dOff) ((v "wx" >>> ((v "wi" &&& 7) <<< 3)) &&& 255)])

/-! ## Multiplication in F_2[X]/(X^n − 1) -/

def words (n : Nat) : Nat := (n + 63) / 64

/-- Clear the bits from `n` up in the last word of `A`. -/
def maskTop (n : Nat) (A : Arr) : Stmt := block [
  ld "wx" A (nat (words n - 1)),
  st A (nat (words n - 1)) (v "wx" &&& nat (2 ^ (n % 64) - 1))]

/-- The number of bits of `n < 2^64` (structural, so that the kernel evaluates it directly). -/
def bitLen (n : Nat) : Nat :=
  (List.range 64).foldl (fun acc i => if n.testBit i then i + 1 else acc) 0

/-- The number of barrel-shifter stages: the bits of the largest word shift, `words n - 1`. -/
def stages (n : Nat) : Nat := bitLen (words n - 1)

/-- `O[0, W) := Σ_{t<w} X^{S[t]} · D mod (X^n − 1)` where `D` holds `W = ⌈n/64⌉` words with the bits
from `n` up zero and `S` holds `w` positions below `n`. Temporaries: arrays `mT`, `mA` of `2W`
words. -/
def mulSparse (n w : Nat) (S D O : Arr) : Stmt :=
  let W := words n
  let K := stages n
  let stage (k : Nat) : Stmt :=
    let s := 2 ^ k
    let lo := W + s                 -- words that may be nonzero before this stage
    let hi := min (2 * W) (W + 2 * s)
    block [
      "mm" ::= (0 : Exp) - ((v "mq" >>> nat k) &&& 1),
      -- [lo, hi): previously zero
      forR "mi" (nat lo) (nat hi) (block [
        ld "mx" "mT" (v "mi" - nat s),
        st "mT" (v "mi") (v "mm" &&& v "mx")]),
      -- [s, lo), from the top down
      forR "mi" 0 (nat (lo - s)) (block [
        ld "mx" "mT" (nat (lo - 1 - s) - v "mi"),
        ld "my" "mT" (nat (lo - 1) - v "mi"),
        st "mT" (nat (lo - 1) - v "mi") (select (v "mm") (v "mx") (v "my"))]),
      -- [0, s)
      forR "mi" 0 (nat s) (block [
        ld "my" "mT" (v "mi"),
        st "mT" (v "mi") (v "my" &&& ~~~(v "mm"))])]
  block [
    zero "mA" (2 * W),
    forR "mt" 0 (nat w) (block <| [
      ld "mp" S (v "mt"),
      "mr" ::= v "mp" &&& 63,
      "mq" ::= v "mp" >>> 6,
      "mc" ::= (63 : Exp) - v "mr",
      -- mT[0, W] := D << r
      ld "mx" D 0,
      st "mT" 0 (v "mx" <<< v "mr"),
      forR "mi" 1 (nat W) (block [
        ld "mx" D (v "mi"),
        ld "my" D (v "mi" - 1),
        st "mT" (v "mi") ((v "mx" <<< v "mr") ||| ((v "my" >>> 1) >>> v "mc"))]),
      ld "my" D (nat (W - 1)),
      st "mT" (nat W) ((v "my" >>> 1) >>> v "mc")] ++
      -- mT := mT shifted by q words
      (List.range K).map stage ++ [
      -- mA ^= mT
      forR "mi" 0 (nat (2 * W)) (block [
        ld "mx" "mA" (v "mi"),
        ld "my" "mT" (v "mi"),
        st "mA" (v "mi") (v "mx" ^^^ v "my")])]),
    -- O := mA mod (X^n − 1)
    forR "mi" 0 (nat W) (block [
      ld "mx" "mA" (v "mi"),
      ld "my" "mA" (v "mi" + nat (W - 1)),
      ld "mz" "mA" (v "mi" + nat W),
      st O (v "mi") (v "mx" ^^^ (v "my" >>> nat (n % 64)) ^^^ (v "mz" <<< nat (64 - n % 64)))]),
    ld "mx" O (nat (W - 1)),
    st O (nat (W - 1)) (v "mx" &&& nat (2 ^ (n % 64) - 1))]

/-- `O[0, W) ^= Σ_{t<w} X^{S[t]}` (the positions are distinct). -/
def xorSupport (n w : Nat) (S O : Arr) : Stmt :=
  forR "mt" 0 (nat w) (block [
    ld "mp" S (v "mt"),
    "mq" ::= v "mp" >>> 6,
    "mb" ::= (1 : Exp) <<< (v "mp" &&& 63),
    forR "mi" 0 (nat (words n)) (block [
      ld "mx" O (v "mi"),
      st O (v "mi") (v "mx" ^^^ (v "mb" &&& eqMask (v "mi") (v "mq")))])])

/-! ## Fixed-weight sampling

The samplers multiply secret values by public ones. They do it with shifts and additions,
so that the programs are constant time also under `LeakModel.mulVar` (cores whose multiplier
takes data-dependent time). -/

/-- `x · c` for a constant `c`: the sum of `x << i` over the set bits `i` of `c`. -/
def mulConst (x : Exp) (c : Nat) : Exp :=
  (List.range (bitLen c)).foldl (fun (acc : Exp) (i : Nat) =>
    if c.testBit i then acc + (x <<< nat i) else acc) 0

/-- `x · y` for a public `y < 2^bits`: the sum of `x << i` masked by bit `i` of `y`. -/
def mulPub (x y : Exp) (bits : Nat) : Exp :=
  (List.range bits).foldl (fun (acc : Exp) (i : Nat) =>
    acc + (((0 : Exp) - ((y >>> nat i) &&& (1 : Exp))) &&& (x <<< nat i))) 0

/-- `SampleFixedWeightVect` (no rejection) from `4w` bytes of `buf` at `off`: `S[i] := i + ⌊x_i (n − i) / 2^32⌋`,
then from `i = w − 2` down, `S[i] := i` if it equals a later position. -/
def sampleFixedWeight (n w : Nat) (buf : Arr) (off : Nat) (S : Arr) : Stmt := block [
  forR "fi" 0 (nat w) (block [
    ld "f0" buf ((v "fi" <<< 2) + nat off),
    ld "f1" buf ((v "fi" <<< 2) + nat (off + 1)),
    ld "f2" buf ((v "fi" <<< 2) + nat (off + 2)),
    ld "f3" buf ((v "fi" <<< 2) + nat (off + 3)),
    "fx" ::= v "f0" ||| (v "f1" <<< 8) ||| (v "f2" <<< 16) ||| (v "f3" <<< 24),
    st S (v "fi") (v "fi" + (mulPub (v "fx") (nat n - v "fi") (bitLen n) >>> 32))]),
  forR "fi" 0 (nat (w - 1)) (block [
    -- i = w − 2 − fi
    ld "fp" S (nat (w - 2) - v "fi"),
    "ff" ::= 0,
    forR "fj" (nat (w - 1) - v "fi") (nat w) (block [
      ld "fq" S (v "fj"),
      "ff" ::= v "ff" ||| eqBit (v "fq") (v "fp")]),
    st S (nat (w - 2) - v "fi") (select ((0 : Exp) - v "ff") (nat (w - 2) - v "fi") (v "fp"))])]

/-- `⌊2^32 / n⌋`, the Barrett constant for reducing 24-bit candidates. -/
def barrettMu (n : Nat) : Nat := 2 ^ 32 / n

/-- `x mod n` for `x < 2^24` without division: one Barrett step and one conditional subtraction.
Uses the temporary `rq`; `x` must not mention `rq`. -/
def barrettE (n : Nat) (x : Exp) (r : Var) : Stmt := block [
  "rq" ::= mulConst x (barrettMu n) >>> 32,
  r ::= x - mulConst (v "rq") n,
  r ::= v r - (nat n &&& ((0 : Exp) - ((1 : Exp) - ltBit (v r) (nat n))))]

/-- Process one 24-bit candidate (in `rc`, valid flag in `rk`) for the support `S` holding `cnt`
positions out of `w`: accept it at index `cnt` unless it is invalid, a repeat, or `S` is full.
Leaves in `rk` whether the candidate is still unused because `S` was full. -/
def offerCandidate (w : Nat) (S : Arr) (cnt : Var) : Stmt := block [
  "rf" ::= ltBit (v cnt) (nat w),
  "rd" ::= 0,
  forR "rt" 0 (nat w) (block [
    ld "rs" S (v "rt"),
    st S (v "rt") (select ((0 : Exp) - (eqBit (v "rt") (v cnt) &&& v "rk" &&& ((1 : Exp) ^^^ v "rd")))
      (v "rc") (v "rs")),
    "rd" ::= v "rd" ||| (eqBit (v "rs") (v "rc") &&& ltBit (v "rt") (v cnt))]),
  cnt ::= v cnt + (v "rk" &&& v "rf" &&& ((1 : Exp) ^^^ v "rd")),
  "rk" ::= v "rk" &&& ((1 : Exp) ^^^ v "rf")]

/-- Candidates per batch: 136 three-byte candidates are 408 bytes, three SHAKE256 blocks. -/
def batch : Nat := 136

/-- `SampleFixedWeightVect$` for the supports `Ss` in turn (one or two vectors drawn from the same
XOF stream), from the SHAKE256 state `k_S` (already absorbed). The candidates are processed in
batches of 136 without branching on them; after each batch the flag `dn`, whether every support
is full, is declassified and decides whether another batch is drawn. -/
def sampleFixedWeightRej (n w : Nat) (Ss : List (Arr × Var)) : Stmt :=
  let thr := (2 ^ 24 / n) * n    -- `KemSpec.HQC.rejectionBound`
  block <|
    Ss.map (fun (S, cnt) => block [zero S w, cnt ::= 0]) ++ [
    "dn" ::= 0,
    .whl ((1 : Exp) ^^^ v "dn") 10000 (block [
      KemImpl.Keccak.squeeze "k_" "k_S" 136 "rb" 0 (3 * batch),
      forR "rj" 0 (nat batch) (block <| [
        ld "r0" "rb" (v "rj" + v "rj" + v "rj"),
        ld "r1" "rb" (v "rj" + v "rj" + v "rj" + 1),
        ld "r2" "rb" (v "rj" + v "rj" + v "rj" + 2),
        "rc" ::= v "r0" ||| (v "r1" <<< 8) ||| (v "r2" <<< 16),
        "rk" ::= ltBit (v "rc") (nat thr),
        barrettE n (v "rc") "rc"] ++
        Ss.map (fun (S, cnt) => offerCandidate w S cnt)),
      .declassify "dn" (Ss.foldl (fun acc (_, cnt) => acc &&& eqBit (v cnt) (nat w)) 1)])]

end KemImpl.HQC
