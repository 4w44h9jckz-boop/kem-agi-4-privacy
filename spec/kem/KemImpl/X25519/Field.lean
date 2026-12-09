import CT.Lib

/-!
# GF(2^255 - 19) in the constant-time language

A field element is 16 signed limbs of radix 2^16, each in its own 64-bit variable: element
`f` has limbs `pfx ++ f ++ "0"`, …, `pfx ++ f ++ "15"` (element names are letters only, so
limb names never clash) and stands for `Σ signed(f_i) · 2^(16 i) mod p`, where `signed` reads
a word as two's complement. This is the representation of TweetNaCl (D. J. Bernstein et al.);
the code here is written from the arithmetic, not copied.

Limb bounds. After `fmul`, `fsq` or `fmulSmall` (two carry passes), limbs 1–15 are in
`[0, 2^16)` and limb 0 in `[-38, 2^16 + 38)`. `fadd` and `fsub` do not carry, so their limbs
have magnitude below `2^17 + 76`. Products of such limbs are below `2^35` in magnitude, a sum
of 16 of them below `2^39`, and folding the upper half with the factor 38 (`2^256 ≡ 38`) stays
below `2^45`: far from overflowing a signed 64-bit word.

Carries use the arithmetic shift `sar`: a limb `x` splits as `x = sar(x, 16) · 2^16 +
(x & 0xffff)` for every signed `x` (see `KemImpl.X25519.Proofs`).

Every builder takes a prefix `pfx` for all its variable names. Builders take element names;
the output may be one of the inputs. Temporaries: the limbs of `t` and `q`, and `c`.
-/

namespace KemImpl.X25519
open CT

section
variable (pfx : String)

def nLimbs : Nat := 16

def limbs : List Nat := List.range nLimbs

/-- Limb `i` of element `f`. -/
def L (f : String) (i : Nat) : Var := pfx ++ f ++ toString i

/-- A scalar variable. -/
def V (x : String) : Var := pfx ++ x

/-- `e₀ + e₁ + …`, or `0` for no terms. -/
def sumE : List Exp → Exp
  | [] => 0
  | e :: es => es.foldl (· + ·) e

/-- `dst := a + b`, limb by limb, without carrying. -/
def fadd (dst a b : String) : Stmt :=
  block (limbs.map fun i => L pfx dst i ::= v (L pfx a i) + v (L pfx b i))

/-- `dst := a - b`, limb by limb, without carrying. -/
def fsub (dst a b : String) : Stmt :=
  block (limbs.map fun i => L pfx dst i ::= v (L pfx a i) - v (L pfx b i))

/-- `dst := a` -/
def fcopy (dst a : String) : Stmt := block (limbs.map fun i => L pfx dst i ::= v (L pfx a i))

/-- `dst := n` for a constant `n < 2^16`. -/
def fconst (dst : String) (n : Word) : Stmt :=
  block (limbs.map fun i => L pfx dst i ::= .const (if i = 0 then n else 0))

/-- One carry step on limb `i` of `src`, writing limb `i` of `dst`: `src_{i+1} += sar(src_i, 16)`
and `dst_i := src_i & 0xffff`; from limb 15 the carry wraps to limb 0 times 38, as
`2^256 ≡ 38 (mod p)`. -/
def carryStep (src dst : String) (i : Nat) : List Stmt :=
  if i + 1 < nLimbs then
    [L pfx src (i + 1) ::= v (L pfx src (i + 1)) + sar (v (L pfx src i)) 16,
     L pfx dst i ::= v (L pfx src i) &&& 0xffff]
  else
    [L pfx dst 0 ::= v (L pfx dst 0) + 38 * sar (v (L pfx src i)) 16,
     L pfx dst i ::= v (L pfx src i) &&& 0xffff]

/-- A full carry pass from `src` into `dst` (they may be the same element). -/
def carry (src dst : String) : Stmt := block (limbs.flatMap (carryStep pfx src dst))

/-- The products `a_i · b_j` with `i + j = k`. -/
def prods (a b : String) (k : Nat) : List Exp :=
  limbs.filterMap fun i =>
    if i ≤ k ∧ k - i < nLimbs then some (v (L pfx a i) * v (L pfx b (k - i))) else none

/-- Limb `k` of the product before carrying: `Σ_{i+j=k} a_i b_j + 38 Σ_{i+j=k+16} a_i b_j`. -/
def mulLimb (a b : String) (k : Nat) : Exp :=
  if k + 1 < nLimbs then sumE (prods pfx a b k) + 38 * sumE (prods pfx a b (k + nLimbs))
  else sumE (prods pfx a b k)

/-- `Σ_{i+j=k} a_i a_j`, with each pair `i < j` computed once and doubled. -/
def sqTerms (a : String) (k : Nat) : Exp :=
  let cross := limbs.filterMap fun i =>
    if i < k - i ∧ k - i < nLimbs then some (v (L pfx a i) * v (L pfx a (k - i))) else none
  let diag := if k % 2 = 0 ∧ k / 2 < nLimbs then [v (L pfx a (k / 2)) * v (L pfx a (k / 2))] else []
  match cross with
  | [] => sumE diag
  | _ => sumE ((sumE cross <<< 1) :: diag)

def sqLimb (a : String) (k : Nat) : Exp :=
  if k + 1 < nLimbs then sqTerms pfx a k + 38 * sqTerms pfx a (k + nLimbs) else sqTerms pfx a k

/-- `dst := a · b`: schoolbook product folded mod `2^256 - 38` into `t`, two carry passes on `t`
(`carry2_correct` in `KemImpl.X25519.Proofs` gives the resulting limb bounds), then a copy. -/
def fmul (dst a b : String) : Stmt := block [
  block (limbs.map fun k => L pfx "t" k ::= mulLimb pfx a b k),
  carry pfx "t" "t",
  carry pfx "t" "t",
  fcopy pfx dst "t"]

/-- `dst := a²` -/
def fsq (dst a : String) : Stmt := block [
  block (limbs.map fun k => L pfx "t" k ::= sqLimb pfx a k),
  carry pfx "t" "t",
  carry pfx "t" "t",
  fcopy pfx dst "t"]

/-- `dst := n · a` for a constant `n < 2^18`. -/
def fmulSmall (dst a : String) (n : Word) : Stmt := block [
  block (limbs.map fun k => L pfx "t" k ::= v (L pfx a k) * .const n),
  carry pfx "t" "t",
  carry pfx "t" "t",
  fcopy pfx dst "t"]

/-- Limb `i` of `cswap`: `c := m & (a_i ^ b_i); a_i ^= c; b_i ^= c`. -/
def cswapLimb (m a b : String) (i : Nat) : List Stmt := [
  V pfx "c" ::= v (V pfx m) &&& (v (L pfx a i) ^^^ v (L pfx b i)),
  L pfx a i ::= v (L pfx a i) ^^^ v (V pfx "c"),
  L pfx b i ::= v (L pfx b i) ^^^ v (V pfx "c")]

/-- Section 5's `cswap` on elements `a` and `b` with the mask held in variable `m` (all ones or
zero), limb by limb. -/
def cswap (m a b : String) : Stmt := block (limbs.flatMap (cswapLimb pfx m a b))

/-! ## Canonical form -/

/-- Limb `i` of `p = 2^255 - 19`. -/
def pLimb (i : Nat) : Word := if i = 0 then 0xffed else if i + 1 = nLimbs then 0x7fff else 0xffff

/-- `r := r - p` if `r ≥ p`, without a branch, for limbs in `[0, 2^16)`. The difference goes
limb by limb into `q` with the borrow taken from the sign of the previous limb; the last
borrow `c` is 1 exactly when `r < p`. Then `r := c ? r : q` by masking. -/
def condSubP (r : String) : Stmt := block [
  block (limbs.flatMap fun i =>
    if i = 0 then [L pfx "q" 0 ::= v (L pfx r 0) - .const (pLimb 0)]
    else [L pfx "q" i ::= v (L pfx r i) - .const (pLimb i) - (sar (v (L pfx "q" (i - 1))) 16 &&& 1),
          L pfx "q" (i - 1) ::= v (L pfx "q" (i - 1)) &&& 0xffff]),
  V pfx "c" ::= sar (v (L pfx "q" 15)) 16 &&& 1,
  L pfx "q" 15 ::= v (L pfx "q" 15) &&& 0xffff,
  V pfx "c" ::= v (V pfx "c") - 1,
  block (limbs.map fun i => L pfx r i ::= select (v (V pfx "c")) (v (L pfx "q" i)) (v (L pfx r i)))]

/-- Reduce `r` to the canonical representative in `[0, p)` with limbs in `[0, 2^16)`: three
carry passes bring every limb into `[0, 2^16)` and the value below `2^256 = 2p + 38`; two
conditional subtractions of `p` then leave a value below `p`. -/
def canon (r : String) : Stmt :=
  block [carry pfx r r, carry pfx r r, carry pfx r r, condSubP pfx r, condSubP pfx r]

end

end KemImpl.X25519
