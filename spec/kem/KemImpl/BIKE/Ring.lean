import CT.Lib
import KemSpec.BIKE

/-!
# BIKE in the constant-time language: arithmetic in `R = F2[X]/(X^r - 1)`

An element of `R` is an array of `n = ⌈r/64⌉` words, coefficient `i` at bit `i mod 64` of word
`i / 64`, with the bits from `r` on zero ("clean"). Byte strings use one byte per cell, as in
`KemImpl.Keccak`.

Secret data never decides a branch, a loop bound or an index:

* `X^k · b` for a secret `k` (`rotate`) reads the doubled copy `b ‖ b` from bit `r - k` with a
  barrel shifter: one pass per bit of the word offset, each pass selecting every word with a
  mask, then a shift by the bit offset (shifts take secret amounts; they are constant time).
* `a · b` for `a` given by its `w` secret positions (`sparseMul`) is the sum of `w` such
  rotations. Decapsulation and the decoder use only this form: `h0` and `h1` are sparse.
* `a · b` for two dense operands (`denseMul`, key generation only) is Karatsuba down to
  schoolbook products over 64-bit words. The 64×64 carry-less product uses integer
  multiplications on operands masked to every fifth bit: a column of such a product sums at
  most 13 terms, which fits below the next used bit, so bit `p` of the integer product is the
  parity of its column (see `clmulLo`).
* `a^(2^k)` (`kSquare`) is a public permutation of coefficients: coefficient `p` of the result
  is coefficient `p · 2^-k mod r` of `a`.

Variables whose names start with `#` hold public values (computed from loop counters and
constants); each program's policy lists them with its loop counters, and the checker enforces
that they never receive anything else.
-/

namespace KemImpl.BIKE
open CT
open KemSpec.BIKE (Params)

/-! ## Constants derived from the parameters (all public) -/

def nW (p : Params) : Nat := (p.r + 63) / 64
/-- `r mod 64` (nonzero for the three parameter sets). -/
def sR (p : Params) : Nat := p.r % 64
def lastMask (p : Params) : UInt64 := ((1 : UInt64) <<< (sR p).toUInt64) - 1
/-- Bits of a number below `2^16`. -/
def bitLen (x : Nat) : Nat := (List.range 17).foldl (fun acc b => if x ≥ 2 ^ b then b + 1 else acc) 0
/-- Number of passes of the barrel shifter: the word offset is at most `n - 1`. -/
def barrelSteps (p : Params) : Nat := bitLen (nW p - 1)

def c (x : Nat) : Exp := .const x.toUInt64

/-- Name of a public scalar. -/
def pub (s : String) : Var := "#" ++ s

/-- `dst[i] := 0` for `i < len`. -/
def zeroArr (pfx : String) (dst : Arr) (len : Nat) (off : Exp := 0) : Stmt :=
  forR (pfx ++ "zi") 0 (c len) (st dst (off + v (pfx ++ "zi")) 0)

/-- `dst[dOff + i] := src[sOff + i]` for `i < len`. -/
def copyW (pfx : String) (dst : Arr) (dOff : Exp) (src : Arr) (sOff : Exp) (len : Nat) : Stmt :=
  forR (pfx ++ "ci") 0 (c len) (block [
    ld (pfx ++ "cx") src (sOff + v (pfx ++ "ci")),
    st dst (dOff + v (pfx ++ "ci")) (v (pfx ++ "cx"))])

/-- Clear the bits from `r` on in the last word of `A[off ..]`. -/
def maskLast (pfx : String) (p : Params) (A : Arr) (off : Exp := 0) : Stmt := block [
  ld (pfx ++ "mx") A (off + c (nW p - 1)),
  st A (off + c (nW p - 1)) (v (pfx ++ "mx") &&& .const (lastMask p))]

/-! ## Bytes and polynomials -/

/-- `dst[0..n)` := the first `r` bits of the bytes `src[srcOff ..]`. Only the `⌈r/8⌉` bytes are
read: the last word takes `⌈r/8⌉ − 8 (n − 1)` of them. -/
def bytesToPoly (pfx : String) (p : Params) (dst : Arr) (src : Arr) (srcOff : Exp) : Stmt :=
  let word (cnt : Nat) : Stmt := block [
    (pfx ++ "acc") ::= 0,
    forR (pfx ++ "b") 0 (c cnt) (block [
      ld (pfx ++ "x") src (srcOff + (v (pfx ++ "w") <<< 3) + v (pfx ++ "b")),
      (pfx ++ "acc") ::= v (pfx ++ "acc") ||| (v (pfx ++ "x") <<< (v (pfx ++ "b") <<< 3))]),
    st dst (v (pfx ++ "w")) (v (pfx ++ "acc"))]
  block [
    forR (pfx ++ "w") 0 (c (nW p - 1)) (word 8),
    (pfx ++ "w") ::= c (nW p - 1),
    word (p.rBytes - 8 * (nW p - 1)),
    maskLast pfx p dst]

/-- `dst[dstOff + k]`, `k < ⌈r/8⌉`: the bytes of the polynomial `src[srcOff ..]`. -/
def polyToBytes (pfx : String) (p : Params) (dst : Arr) (dstOff : Exp) (src : Arr)
    (srcOff : Exp := 0) : Stmt :=
  forR (pfx ++ "k") 0 (c p.rBytes) (block [
    ld (pfx ++ "x") src (srcOff + (v (pfx ++ "k") >>> 3)),
    st dst (dstOff + v (pfx ++ "k")) ((v (pfx ++ "x") >>> ((v (pfx ++ "k") &&& 7) <<< 3)) &&& 255)])

/-! ## Rotation by a secret amount -/

/-- `D[0..2n]` := the `2r` bits `a ‖ a` (then zero words up to `n + 2^J`), for clean `a = A[aOff ..]`. Bit `r + j`
of `D` is bit `j` of `a`: word `n + u` of `D` is `(A[u] >> (64 - s)) | (A[u + 1] << s)`. -/
def dup (pfx : String) (p : Params) (D : Arr) (A : Arr) (aOff : Exp := 0) : Stmt :=
  let n := nW p
  let s := sR p
  block [
    copyW pfx D 0 A aOff (n - 1),
    ld (pfx ++ "x") A (aOff + c (n - 1)),
    ld (pfx ++ "y") A aOff,
    st D (c (n - 1)) (v (pfx ++ "x") ||| (v (pfx ++ "y") <<< c s)),
    forR (pfx ++ "u") 0 (c (n - 1)) (block [
      ld (pfx ++ "x") A (aOff + v (pfx ++ "u")),
      ld (pfx ++ "y") A (aOff + v (pfx ++ "u") + 1),
      st D (c n + v (pfx ++ "u")) ((v (pfx ++ "x") >>> c (64 - s)) ||| (v (pfx ++ "y") <<< c s))]),
    ld (pfx ++ "x") A (aOff + c (n - 1)),
    st D (c (2 * n - 1)) (v (pfx ++ "x") >>> c (64 - s)),
    st D (c (2 * n)) 0,
    -- `rotate`'s first pass reads up to word `n + 2^J − 1`; those words reach only scratch
    -- entries that are never used, but they must exist.
    forR (pfx ++ "z") (c (2 * n + 1)) (c (n + 2 ^ barrelSteps p)) (st D (v (pfx ++ "z")) 0)]

/-- Barrel shifter. For a secret `q ≤ r` held in variable `q`, consume the `n` words of bits
`[q, q + r)` of `D` (as `dup` lays it out): for each public `w < n`, `body w x` runs with `x` the
variable holding word `w` (bits beyond `r` in the last word are not cleared). `T` is scratch.

Pass `j` (from the top bit of the word offset `q / 64` down) sets
`T[i] := bit j ? T[i + 2^j] : T[i]` for every `i < n + 2^j`, with masks; after pass `j`,
`T[i] = D[i + (q / 64 with bits below j cleared)]` for `i < n + 2^j`. -/
def rotate (pfx : String) (p : Params) (T D : Arr) (q : Var) (body : Exp → Var → Stmt) : Stmt :=
  let n := nW p
  let J := barrelSteps p
  let qw := pfx ++ "qw"
  let qb := pfx ++ "qb"
  let m := pfx ++ "m"
  let i := pfx ++ "i"
  let pass (j : Nat) (src : Arr) : Stmt := block [
    m ::= (0 : Exp) - ((v qw >>> c j) &&& 1),
    forR i 0 (c (n + 2 ^ j)) (block [
      ld (pfx ++ "a") src (v i),
      ld (pfx ++ "b") src (v i + c (2 ^ j)),
      st T (v i) (select (v m) (v (pfx ++ "b")) (v (pfx ++ "a")))])]
  let w := pfx ++ "w"
  let x := pfx ++ "x"
  block <|
    [qw ::= v q >>> 6, qb ::= v q &&& 63] ++
    ((List.range J).reverse.map fun j => pass j (if j + 1 = J then D else T)) ++
    [forR w 0 (c n) (block [
      ld (pfx ++ "t0") T (v w),
      ld (pfx ++ "t1") T (v w + 1),
      -- (t1 << 1) << (63 - qb) is t1 << (64 - qb) for qb > 0, and 0 for qb = 0
      x ::= (v (pfx ++ "t0") >>> v qb) ||| ((v (pfx ++ "t1") <<< 1) <<< ((63 : Exp) - v qb)),
      body (v w) x])]

/-- `ACC[accOff ..] ^= Σ_k m_k · X^{k} · B` over the secret positions `W[wOff + i]`, `i < wt`,
for clean `B[bOff ..]`. If `masked` is given it computes, from a position `idx`, the exponent and a
0/1 condition: the term is added only where the condition is 1. `D` and `T` are scratch. The
last word of the result is cleared above `r`. -/
def sparseMul (pfx : String) (p : Params) (ACC : Arr) (accOff : Exp) (W : Arr) (wOff : Exp)
    (wt : Nat) (B : Arr) (bOff : Exp) (D T : Arr)
    (masked : Option (Exp → Exp × Exp) := none) : Stmt :=
  let idx := pfx ++ "idx"
  let q := pfx ++ "q"
  let mk := pfx ++ "mk"
  block [
    dup (pfx ++ "d") p D B bOff,
    forR (pfx ++ "k") 0 (c wt) (block [
      ld idx W (wOff + v (pfx ++ "k")),
      match masked with
      | none => block [q ::= c p.r - v idx, mk ::= .const 0xFFFFFFFFFFFFFFFF]
      | some f =>
        let (e, cond) := f (v idx)
        block [mk ::= (0 : Exp) - cond, q ::= (c p.r - e) &&& v mk],
      rotate (pfx ++ "r") p T D q fun w x => block [
        ld (pfx ++ "a") ACC (accOff + w),
        st ACC (accOff + w) (v (pfx ++ "a") ^^^ (v x &&& v mk))]]),
    maskLast pfx p ACC accOff]

/-! ## Dense multiplication (key generation) -/

/-- Masks of the bits `≡ m (mod 5)`. -/
def mask5 (m : Nat) : UInt64 :=
  (List.range 64).foldl (fun acc i => if i % 5 = m then acc ||| ((1 : UInt64) <<< i.toUInt64) else acc) 0

/-- The low 64 bits of the carry-less product of `a` and `b`, given `a_m = a & mask5 m` in
variables `as m`, and `b`. In `a_m * b_k` the coefficient of `2^p` is the number of pairs
`(i, j)`, `i ≡ m`, `j ≡ k (mod 5)`, `i + j = p`: at most 13, below `2^5`, so these fields do not
overlap and bit `p` (for `p ≡ m + k`) is that number's parity. XOR-ing the five products with
`m + k ≡ c` and keeping the bits `≡ c` gives the carry-less product's bits `≡ c`. -/
def clmulLo (as : Nat → Exp) (b : Exp) : Exp :=
  (List.range 5).foldl (fun acc cc =>
    let col := (List.range 5).foldl (fun e m =>
      e ^^^ (as m * (b &&& .const (mask5 ((cc + 5 - m) % 5))))) (0 : Exp)
    acc ||| (col &&& .const (mask5 cc))) (0 : Exp)

/-- The high 64 bits: the same with `mulhi`; bit `q` of the high word is bit `q + 64` of the
product, and `q + 64 ≡ c` means `q ≡ c + 1 (mod 5)`. -/
def clmulHi (as : Nat → Exp) (b : Exp) : Exp :=
  (List.range 5).foldl (fun acc cc =>
    let col := (List.range 5).foldl (fun e m =>
      e ^^^ mulhi (as m) (b &&& .const (mask5 ((cc + 5 - m) % 5)))) (0 : Exp)
    acc ||| (col &&& .const (mask5 ((cc + 1) % 5)))) (0 : Exp)

/-! ### Karatsuba, level by level

The operands are padded with zeros to `nPad = leaf · 2^depth` words. Level `ℓ` holds `3^ℓ`
products of length `L_ℓ = leaf · 2^(depth - ℓ)`; node `j` of level `ℓ` has the children
`3j` (low halves), `3j + 1` (high halves) and `3j + 2` (sums of the halves) at level `ℓ + 1`.
Operands of level `ℓ` are in arrays `A_ℓ`, `B_ℓ` (node `j` at `j · L_ℓ`), products in `P_ℓ`
(node `j` at `j · 2L_ℓ`). Every offset is a public expression of the loop counters. The
leaves are schoolbook products; going up, a node's product is
`L + X^(64·L_ℓ/2)·(M + L + H) + X^(64·L_ℓ)·H`. -/

/-- Recursion depth and leaf length (words): the least depth giving leaves of at most 24 words. -/
def karaShape (p : Params) : Nat × Nat :=
  let n := nW p
  let depth := (List.range 8).foldl
    (fun acc dd => if acc = 0 ∧ (n + 2 ^ dd - 1) / 2 ^ dd ≤ 24 then dd else acc) 0
  (depth, (n + 2 ^ depth - 1) / 2 ^ depth)

/-- `OUT := A · B mod (X^r - 1)` for clean `A`, `B` (`n` words each). Scratch arrays are named
from `pfx`. -/
def denseMul (pfx : String) (p : Params) (OUT A B : Arr) : Stmt :=
  let n := nW p
  let s := sR p
  let (depth, leaf) := karaShape p
  let nPad := leaf * 2 ^ depth
  let Aℓ := fun (l : Nat) => pfx ++ "A" ++ toString l
  let Bℓ := fun (l : Nat) => pfx ++ "B" ++ toString l
  let Pℓ := fun (l : Nat) => pfx ++ "P" ++ toString l
  let len := fun (l : Nat) => leaf * 2 ^ (depth - l)
  let j := pfx ++ "j"
  let k := pfx ++ "k"
  let i := pfx ++ "i"
  let i' := pfx ++ "i2"
  let am := fun m => pfx ++ "a" ++ toString m
  -- level ℓ → ℓ + 1: halves and their sum
  let prep := fun (l : Nat) =>
    let L := len l
    let H := L / 2
    forR j 0 (c (3 ^ l)) (forR k 0 (c H) (block [
      ld (pfx ++ "x") (Aℓ l) (v j * c L + v k),
      ld (pfx ++ "y") (Aℓ l) (v j * c L + c H + v k),
      st (Aℓ (l + 1)) (v j * c (3 * H) + v k) (v (pfx ++ "x")),
      st (Aℓ (l + 1)) (v j * c (3 * H) + c H + v k) (v (pfx ++ "y")),
      st (Aℓ (l + 1)) (v j * c (3 * H) + c (2 * H) + v k) (v (pfx ++ "x") ^^^ v (pfx ++ "y")),
      ld (pfx ++ "x") (Bℓ l) (v j * c L + v k),
      ld (pfx ++ "y") (Bℓ l) (v j * c L + c H + v k),
      st (Bℓ (l + 1)) (v j * c (3 * H) + v k) (v (pfx ++ "x")),
      st (Bℓ (l + 1)) (v j * c (3 * H) + c H + v k) (v (pfx ++ "y")),
      st (Bℓ (l + 1)) (v j * c (3 * H) + c (2 * H) + v k) (v (pfx ++ "x") ^^^ v (pfx ++ "y"))]))
  -- level ℓ + 1 → ℓ: L + X^H (M + L + H) + X^L H, children's products have 2·(L/2) = L words
  let combine := fun (l : Nat) =>
    let L := len l
    let H := L / 2
    let child := fun (t : Nat) (e : Exp) => v j * c (3 * L) + c (t * L) + e
    forR j 0 (c (3 ^ l)) (block [
      forR k 0 (c L) (block [
        ld (pfx ++ "x") (Pℓ (l + 1)) (child 0 (v k)),
        ld (pfx ++ "y") (Pℓ (l + 1)) (child 1 (v k)),
        st (Pℓ l) (v j * c (2 * L) + v k) (v (pfx ++ "x")),
        st (Pℓ l) (v j * c (2 * L) + c L + v k) (v (pfx ++ "y"))]),
      forR k 0 (c L) (block [
        ld (pfx ++ "x") (Pℓ (l + 1)) (child 0 (v k)),
        ld (pfx ++ "y") (Pℓ (l + 1)) (child 1 (v k)),
        ld (pfx ++ "z") (Pℓ (l + 1)) (child 2 (v k)),
        ld (pfx ++ "t") (Pℓ l) (v j * c (2 * L) + c H + v k),
        st (Pℓ l) (v j * c (2 * L) + c H + v k)
          (v (pfx ++ "t") ^^^ v (pfx ++ "x") ^^^ v (pfx ++ "y") ^^^ v (pfx ++ "z"))])])
  -- the 3^depth schoolbook products of `leaf` words
  let leaves :=
    forR j 0 (c (3 ^ depth)) (block [
      zeroArr (pfx ++ "z") (Pℓ depth) (2 * leaf) (v j * c (2 * leaf)),
      forR i 0 (c leaf) (block <|
        [ld (pfx ++ "a") (Aℓ depth) (v j * c leaf + v i)] ++
        (List.range 5).map (fun m => am m ::= v (pfx ++ "a") &&& .const (mask5 m)) ++
        [forR i' 0 (c leaf) (block [
          ld (pfx ++ "b") (Bℓ depth) (v j * c leaf + v i'),
          (pfx ++ "lo") ::= clmulLo (fun m => v (am m)) (v (pfx ++ "b")),
          (pfx ++ "hi") ::= clmulHi (fun m => v (am m)) (v (pfx ++ "b")),
          ld (pfx ++ "p0") (Pℓ depth) (v j * c (2 * leaf) + v i + v i'),
          st (Pℓ depth) (v j * c (2 * leaf) + v i + v i') (v (pfx ++ "p0") ^^^ v (pfx ++ "lo")),
          ld (pfx ++ "p1") (Pℓ depth) (v j * c (2 * leaf) + v i + v i' + 1),
          st (Pℓ depth) (v j * c (2 * leaf) + v i + v i' + 1) (v (pfx ++ "p1") ^^^ v (pfx ++ "hi"))])])])
  block <| [
    copyW (pfx ++ "ca") (Aℓ 0) 0 A 0 n,
    zeroArr (pfx ++ "za") (Aℓ 0) (nPad - n) (c n),
    copyW (pfx ++ "cb") (Bℓ 0) 0 B 0 n,
    zeroArr (pfx ++ "zb") (Bℓ 0) (nPad - n) (c n)] ++
    (List.range depth).map prep ++
    [leaves] ++
    (List.range depth).reverse.map combine ++ [
    -- reduce: bit r + i of the product goes to bit i
    forR (pfx ++ "w") 0 (c n) (block [
      ld (pfx ++ "x") (Pℓ 0) (v (pfx ++ "w")),
      ld (pfx ++ "y") (Pℓ 0) (v (pfx ++ "w") + c (n - 1)),
      ld (pfx ++ "z") (Pℓ 0) (v (pfx ++ "w") + c n),
      st OUT (v (pfx ++ "w"))
        (v (pfx ++ "x") ^^^ ((v (pfx ++ "y") >>> c s) ||| (v (pfx ++ "z") <<< c (64 - s))))]),
    maskLast pfx p OUT]

/-- `OUT := A^(2^k)` where the public variable `l` holds `2^-k mod r`: coefficient `p` of the
result is coefficient `p · l mod r` of `A` (squaring is `X^i ↦ X^(2i)`). -/
def kSquare (pfx : String) (p : Params) (OUT A : Arr) (l : Var) : Stmt :=
  let w := pfx ++ "w"
  let b := pfx ++ "b"
  -- the source position, a public expression of the loop counters and `l`
  let src : Exp := ((v w <<< 6) + v b) * v l % c p.r
  block [
    forR w 0 (c (nW p)) (block [
      (pfx ++ "acc") ::= 0,
      forR b 0 64 (block [
        ld (pfx ++ "x") A (src >>> 6),
        (pfx ++ "acc") ::= v (pfx ++ "acc") |||
          (((v (pfx ++ "x") >>> (src &&& 63)) &&& 1) <<< v b)]),
      st OUT (v w) (v (pfx ++ "acc"))]),
    maskLast pfx p OUT]

/-! ## Inversion (key generation): Itoh–Tsujii-like chain of §4.3.6

For odd-weight `a`, `a^(2^(r-1) - 1) = 1`, so `a^-1 = a^(2^(r-1) - 2) = (a^(2^(r-2) - 1))^2`.
With `f_i = a^(2^(2^i) - 1)`: `f_0 = a`, `f_i = f_{i-1} · f_{i-1}^(2^(2^(i-1)))`. The accumulator
`t` starts at `a = a^(2^1 - 1)` (bit 0 of `r - 2` is set, `r` being odd); when bit `i` of `r - 2`
is set, `t := t · f_i^(2^((r-2) mod 2^i))`, after which `t = a^(2^((r-2) mod 2^(i+1)) - 1)`. -/

/-- `2^e mod r`. -/
def pow2Mod (e r : Nat) : Nat := Id.run do
  let mut acc := 1 % r
  let mut base := 2 % r
  for i in [0:64] do
    if (e >>> i) % 2 = 1 then acc := acc * base % r
    base := base * base % r
  return acc

/-- `2^-k mod r` for prime `r`. -/
def invPow2 (r k : Nat) : Nat := pow2Mod ((r - 1) - k % (r - 1)) r

/-- The chain as a list of steps `(l, toT)`: square `f` (or, for `toT`, the new `f`) by
`l = 2^-k mod r`, then multiply into `f` (or into `t`). -/
def invSchedule (p : Params) : List (Nat × Bool) :=
  let maxI := bitLen (p.r - 2)
  (List.range (maxI - 1)).flatMap fun i' =>
    let i := i' + 1
    [(invPow2 p.r (2 ^ (i - 1)), false)] ++
      (if (p.r - 2) / 2 ^ i % 2 = 1 then [(invPow2 p.r ((p.r - 2) % 2 ^ i), true)] else [])

/-- `OUT := A^-1` for clean `A` of odd weight. Scratch arrays are named from `pfx`. The schedule
is a public table; each step copies `f` into `X`, sets `G := X^(2^k)` and `X := Y · G` where `Y`
is `f` or `t`, then stores `X` back. -/
def invert (pfx : String) (p : Params) (OUT A : Arr) : Stmt :=
  let n := nW p
  let sched := invSchedule p
  let tab := pfx ++ "sched"
  let F := pfx ++ "F"
  let Tt := pfx ++ "T"
  let X := pfx ++ "X"
  let G := pfx ++ "G"
  let Y := pfx ++ "Y"
  let st' := pfx ++ "st"
  let l := pub (pfx ++ "l")
  let toT := pub (pfx ++ "toT")
  block [
    block (sched.zipIdx.map fun ((lv, b), k) => block [
      st tab (c k) (c lv), st tab (c (sched.length + k)) (if b then 1 else 0)]),
    copyW (pfx ++ "a") F 0 A 0 n,
    copyW (pfx ++ "b") Tt 0 A 0 n,
    forR st' 0 (c sched.length) (block [
      ld l tab (v st'),
      ld toT tab (v st' + c sched.length),
      kSquare (pfx ++ "q") p G F l,
      ifNZ (v toT) (copyW (pfx ++ "c") Y 0 Tt 0 n) (copyW (pfx ++ "d") Y 0 F 0 n),
      denseMul (pfx ++ "m") p X Y G,
      ifNZ (v toT) (copyW (pfx ++ "e") Tt 0 X 0 n) (copyW (pfx ++ "f") F 0 X 0 n)]),
    -- a^-1 = t^2
    l ::= c (invPow2 p.r 1),
    kSquare (pfx ++ "s") p OUT Tt l]

/-- The public scalars and the public table of `invert`. -/
def invertPubVars (pfx : String) : List Var := [pub (pfx ++ "l"), pub (pfx ++ "toT")]
def invertPubArrs (pfx : String) : List Arr := [pfx ++ "sched"]

/-! ## Sampling (§2.4, Algorithm 3) -/

/-- Algorithm 3 on the secret bytes `S[4·(off + k)]`, `k < wt`: `WL[outOff + i]` is the position chosen at
step `i`, for steps `i = wt - 1, …, 0`. Step `i` reads word `k = wt - 1 - i`. The duplicate test
compares with every later entry and selects with a mask; no step is ever rejected. -/
def sample (pfx : String) (WL : Arr) (S : Arr) (off len wt : Nat) (outOff : Nat := 0) : Stmt :=
  let k := pfx ++ "k"
  -- the step number, a public expression of the loop counter
  let i : Exp := c (wt - 1) - v k
  let x := pfx ++ "x"
  let pos := pfx ++ "pos"
  let dupv := pfx ++ "dup"
  let byte := fun (j : Nat) => pfx ++ "y" ++ toString j
  block [
    forR k 0 (c wt) (block <|
      (List.range 4).map (fun j => ld (byte j) S ((v k <<< 2) + c (4 * off + j))) ++
      [x ::= v (byte 0) ||| (v (byte 1) <<< 8) ||| (v (byte 2) <<< 16) ||| (v (byte 3) <<< 24),
       -- line 4: pos = i + ⌊(len - i)·s / 2^32⌋
       pos ::= i + (((c len - i) * v x) >>> 32),
       dupv ::= 0,
       forR (pfx ++ "j") (i + 1) (c wt) (block [
         ld (pfx ++ "o") WL (c outOff + v (pfx ++ "j")),
         dupv ::= v dupv ||| eqBit (v (pfx ++ "o")) (v pos)]),
       -- line 5
       st WL (c outOff + i) (select ((0 : Exp) - v dupv) i (v pos))])]

/-- `OUT[outOff ..]` := the polynomial whose coefficients are 1 at positions `WL[wOff + k] - base`, `k < wt`,
for the positions in `[base, base + r)` (positions are distinct). Every word is built by
comparing it with every position. -/
def setBits (pfx : String) (p : Params) (OUT : Arr) (outOff : Nat) (WL : Arr) (wOff : Nat)
    (wt : Nat) (base : Nat) : Stmt :=
  let w := pfx ++ "w"
  let y := pfx ++ "y"
  block [
    forR w 0 (c (nW p)) (block [
      (pfx ++ "acc") ::= 0,
      forR (pfx ++ "k") 0 (c wt) (block [
        ld (pfx ++ "x") WL (c wOff + v (pfx ++ "k")),
        -- below `base` this wraps to a huge value whose word index matches no `w`
        y ::= v (pfx ++ "x") - c base,
        (pfx ++ "acc") ::= v (pfx ++ "acc") |||
          (((1 : Exp) <<< (v y &&& 63)) &&& eqMask (v y >>> 6) (v w))]),
      st OUT (c outOff + v w) (v (pfx ++ "acc"))]),
    maskLast pfx p OUT (c outOff)]

/-! ## Collecting the public scalars of a program -/

/-- The loop counters of `s`. -/
def loopVars : Stmt → List Var
  | .seq s t => loopVars s ++ loopVars t
  | .ite _ s t => loopVars s ++ loopVars t
  | .loop i _ _ b => i :: loopVars b
  | .whl _ _ b => loopVars b
  | _ => []

/-- Without repetitions (structural, for the kernel). -/
def dedup : List Var → List Var
  | [] => []
  | x :: xs => let ys := dedup xs; if ys.contains x then ys else x :: ys

end KemImpl.BIKE
