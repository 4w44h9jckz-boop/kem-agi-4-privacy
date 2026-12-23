import CT.Lib

/-!
# GF(2^255 - 19) in the constant-time language

A field element is 5 unsigned limbs of radix 2^51, each in its own 64-bit variable: element `f`
has limbs `pfx ++ f ++ "0"`, …, `pfx ++ f ++ "4"` (element names are letters only, so limb names
never clash) and stands for `Σ f_i · 2^(51 i) mod p`. The code here is written from the
arithmetic below.

## Products

Write `A = Σ a_i 2^(51 i)` and `B = Σ b_j 2^(51 j)`. Since `2^255 ≡ 19 (mod p)`, the product is
`Σ_k S_k 2^(51 k)` modulo `p`, with `S_k = Σ_{i+j=k} a_i b_j + 19 Σ_{i+j=k+5} a_i b_j`: 25
products of two limbs. A product of limbs below `2^53` needs up to 111 bits, so each one is
split in two words. Before the products, the operands are shifted: `u_i = a_i · 2^7`,
`w_j = b_j · 2^6` and `z_j = 19 w_j` (`fsq` also takes `y_i = 2 a_i · 2^7`). For `x = X · 2^7`
and `y = Y · 2^6`, the full product is `X Y · 2^13`, so

- `lo(x, y) = (x · y mod 2^64) >> 13 = X Y mod 2^51` (`mul`, then a shift), and
- `hi(x, y) = ⌊x y / 2^64⌋ = ⌊X Y / 2^51⌋` (`mulhi`),

and `X Y = lo + 2^51 hi`. Each sum `S_k` is kept as two words, the sum of its `lo` halves and
the sum of its `hi` halves, so adding a term never carries out of a word and needs no
comparison. The `hi` sum of `S_k` has weight `2^(51 (k+1))`, so it goes into limb `k + 1`, and
the one of `S_4` goes into limb 0 times 19 (`prodLimb`):

`t_k = Σ lo(S_k) + Σ hi(S_{k-1})` for `k ≥ 1`, `t_0 = Σ lo(S_0) + 19 Σ hi(S_4)`.

`Σ t_k 2^(51 k) = Σ S_k 2^(51 k) - p Σ hi(S_4)`, the product modulo `p`. A carry pass
(`carry`) then moves `⌊t_k / 2^51⌋` into limb `k + 1` for `k = 0, …, 3` and
`19 ⌊t_4 / 2^51⌋` into limb 0, which subtracts a multiple of `p`.

## Limb bounds

- Reduced: every limb below `2^51 + 2^17`. `fmul`, `fsq`, `fmulSmall` and the decoder leave
  limbs 1–4 below `2^51` and limb 0 below `2^51 + 2^17`.
- `fadd` adds limb by limb; `fsub` computes `a_i + 2p_i - b_i`, with `2p = 2^256 - 38` in limbs
  `2^52 - 38, 2^52 - 2, …` (no limb of a reduced `b` exceeds them, so no word goes below zero).
  From reduced operands both leave limbs below `2^53`, which is what `fmul`, `fsq` and
  `fmulSmall` take.
- From limbs below `2^53`: `u_i < 2^60`, `w_j < 2^59`, `z_j < 2^63.25`, `y_i < 2^61`, all
  words. A term `X Y` is below `38 · 2^106 < 2^112`, and `S_k` below `77 · 2^106 < 2^113`, so the
  `hi` sum of `S_k` is below `2^62`; `S_4` has no factor 19 and is below `5 · 2^106 < 2^109`, so
  `19 Σ hi(S_4) < 2^62.3`. With at most five `lo` halves below `2^51`, every `t_k` is below
  `2^63`.
- The carry pass on limbs below `2^63`: each carry is below `2^12 + 1`, so limbs 1–4 end below
  `2^51` and limb 0 below `2^51 + 19 (2^12 + 1) < 2^51 + 2^17`.

Every builder takes a prefix `pfx` for all its variable names. Builders take element names; the
output may be one of the inputs. Temporaries: the limbs of `t` (the product), `u`, `w`, `z`
and `y` (the shifted operands), and the scalar `c`.
-/

namespace KemImpl.X25519
open CT

section
variable (pfx : String)

def nLimbs : Nat := 5

def limbs : List Nat := List.range nLimbs

/-- Limb `i` of element `f`. -/
def L (f : String) (i : Nat) : Var := pfx ++ f ++ toString i

/-- A scalar variable. -/
def V (x : String) : Var := pfx ++ x

/-- `e₀ + e₁ + …`, or `0` for no terms. -/
def sumE : List Exp → Exp
  | [] => 0
  | e :: es => es.foldl (· + ·) e

/-- `2^51 - 1`, the mask of one limb. -/
def mask : Word := 0x7ffffffffffff

/-- `dst := a + b`, limb by limb, without carrying. -/
def fadd (dst a b : String) : Stmt :=
  block (limbs.map fun i => L pfx dst i ::= v (L pfx a i) + v (L pfx b i))

/-- Limb `i` of `2p = 2^256 - 38`: `2^52 - 38` for limb 0, `2^52 - 2` for the others. -/
def twoP (i : Nat) : Word := if i = 0 then 0xfffffffffffda else 0xffffffffffffe

/-- `dst := a + 2p - b`, limb by limb, without carrying. -/
def fsub (dst a b : String) : Stmt :=
  block (limbs.map fun i => L pfx dst i ::= v (L pfx a i) + .const (twoP i) - v (L pfx b i))

/-- `dst := a` -/
def fcopy (dst a : String) : Stmt := block (limbs.map fun i => L pfx dst i ::= v (L pfx a i))

/-- `dst := n` for a constant `n < 2^51`. -/
def fconst (dst : String) (n : Word) : Stmt :=
  block (limbs.map fun i => L pfx dst i ::= .const (if i = 0 then n else 0))

/-! ## Carrying -/

/-- `f_{i+1} += f_i >> 51; f_i &= 2^51 - 1`. -/
def carryStep (f : String) (i : Nat) : List Stmt :=
  [L pfx f (i + 1) ::= v (L pfx f (i + 1)) + (v (L pfx f i) >>> 51),
   L pfx f i ::= v (L pfx f i) &&& .const mask]

/-- The carries from limb 0 up to limb 4, which keeps its carry. -/
def carryChain (f : String) : Stmt := block ((List.range 4).flatMap (carryStep pfx f))

/-- `f_0 += 19 (f_4 >> 51); f_4 &= 2^51 - 1`: the carry out of limb 4 has weight
`2^255 ≡ 19 (mod p)`. -/
def carryTop (f : String) : Stmt := block [
  L pfx f 0 ::= v (L pfx f 0) + (19 : Exp) * (v (L pfx f 4) >>> 51),
  L pfx f 4 ::= v (L pfx f 4) &&& .const mask]

/-- A carry pass on `f`, in place. -/
def carry (f : String) : Stmt := block [carryChain pfx f, carryTop pfx f]

/-! ## Products -/

/-- `X Y mod 2^51` for operands `x = X · 2^7` and `y = Y · 2^6`. -/
def lo (x y : Exp) : Exp := (x * y) >>> 13

/-- `⌊X Y / 2^51⌋` for operands `x = X · 2^7` and `y = Y · 2^6`. -/
def hi (x y : Exp) : Exp := mulhi x y

/-- Limb `k` of a product before carrying, from the operand pairs `P k` of the terms of `S_k`:
the `lo` halves of `S_k` and the `hi` halves of `S_{k-1}`, or for limb 0, the `lo` halves of
`S_0` and 19 times the `hi` halves of `S_4`. -/
def prodLimb (P : Nat → List (Exp × Exp)) (k : Nat) : Exp :=
  if k = 0 then sumE ((P 0).map fun t => lo t.1 t.2) + (19 : Exp) * sumE ((P 4).map fun t => hi t.1 t.2)
  else sumE ((P k).map (fun t => lo t.1 t.2) ++ (P (k - 1)).map fun t => hi t.1 t.2)

/-- `t_k := prodLimb P k` for the five limbs, then a carry pass on `t`. -/
def prodCarry (P : Nat → List (Exp × Exp)) : Stmt := block [
  block (limbs.map fun k => L pfx "t" k ::= prodLimb P k),
  carry pfx "t"]

/-- The operand pairs of `S_k` in `a · b`: `a_i b_j` with `i + j = k` as `(u_i, w_j)`, with
`i + j = k + 5` as `(u_i, z_j)`. -/
def mulPairs (k : Nat) : List (Exp × Exp) :=
  limbs.map fun i =>
    (v (L pfx "u" i), if i ≤ k then v (L pfx "w" (k - i)) else v (L pfx "z" (k + 5 - i)))

/-- `u_i := a_i << 7`, `w_j := b_j << 6`, `z_j := 19 w_j` (`z_0` is not needed). -/
def prepMul (a b : String) : Stmt := block [
  block (limbs.map fun i => L pfx "u" i ::= v (L pfx a i) <<< 7),
  block (limbs.map fun j => L pfx "w" j ::= v (L pfx b j) <<< 6),
  block ([1, 2, 3, 4].map fun j => L pfx "z" j ::= 19 * v (L pfx "w" j))]

/-- `dst := a · b` -/
def fmul (dst a b : String) : Stmt :=
  block [prepMul pfx a b, prodCarry pfx (mulPairs pfx), fcopy pfx dst "t"]

/-- The operand pairs of `S_k` in `a²`: each `a_i a_j` with `i ≤ j` once, `2 a_i a_j` for
`i < j` as `(y_i, ·)`, `a_i²` as `(u_i, ·)`, and `w_j` or `z_j` as in `mulPairs`. -/
def sqPairs (k : Nat) : List (Exp × Exp) :=
  limbs.filterMap fun i =>
    let j := (k + 5 - i) % 5
    if i ≤ j then
      some (if i < j then v (L pfx "y" i) else v (L pfx "u" i),
        if i ≤ k then v (L pfx "w" j) else v (L pfx "z" j))
    else none

/-- `u_i := a_i << 7`, `y_i := a_i << 8` for `i < 4`, `w_j := a_j << 6`, `z_j := 19 w_j` for
`j = 3, 4`: the operands `sqPairs` uses. -/
def prepSq (a : String) : Stmt := block [
  block (limbs.map fun i => L pfx "u" i ::= v (L pfx a i) <<< 7),
  block ([0, 1, 2, 3].map fun i => L pfx "y" i ::= v (L pfx a i) <<< 8),
  block (limbs.map fun j => L pfx "w" j ::= v (L pfx a j) <<< 6),
  block ([3, 4].map fun j => L pfx "z" j ::= 19 * v (L pfx "w" j))]

/-- `dst := a²` -/
def fsq (dst a : String) : Stmt :=
  block [prepSq pfx a, prodCarry pfx (sqPairs pfx), fcopy pfx dst "t"]

/-- The operand pair of `S_k` in `n · a`: `(u_k, n · 2^6)`. -/
def smallPairs (n : Word) (k : Nat) : List (Exp × Exp) := [(v (L pfx "u" k), .const (n <<< 6))]

/-- `dst := n · a` for a constant `n < 2^18`. -/
def fmulSmall (dst a : String) (n : Word) : Stmt := block [
  block (limbs.map fun i => L pfx "u" i ::= v (L pfx a i) <<< 7),
  prodCarry pfx (smallPairs pfx n),
  fcopy pfx dst "t"]

/-! ## Conditional swap -/

/-- Limb `i` of `cswap`: `c := m & (a_i ^ b_i); a_i ^= c; b_i ^= c`. -/
def cswapLimb (m a b : String) (i : Nat) : List Stmt := [
  V pfx "c" ::= v (V pfx m) &&& (v (L pfx a i) ^^^ v (L pfx b i)),
  L pfx a i ::= v (L pfx a i) ^^^ v (V pfx "c"),
  L pfx b i ::= v (L pfx b i) ^^^ v (V pfx "c")]

/-- Section 5's `cswap` on elements `a` and `b` with the mask held in variable `m` (all ones or
zero), limb by limb. -/
def cswap (m a b : String) : Stmt := block (limbs.flatMap (cswapLimb pfx m a b))

/-! ## Canonical form -/

/-- Reduce `r` to the canonical representative in `[0, p)` with limbs below `2^51`. From a
reduced element, a carry pass leaves limbs 1–4 below `2^51` and limb 0 below `2^51 + 19`, so the
value `r` is below `2^255 + 19 < 2 p`. Then `c := ⌊(r + 19) / 2^255⌋`, computed by the carries of
`r + 19` alone, is 1 if and only if `r ≥ p`; adding `19 c`, carrying, and dropping bit 255 gives
`r + 19 c - 2^255 c = r - c p`. -/
def canon (r : String) : Stmt := block [
  carry pfx r,
  V pfx "c" ::= v (L pfx r 0) + 19,
  V pfx "c" ::= v (L pfx r 1) + (v (V pfx "c") >>> 51),
  V pfx "c" ::= v (L pfx r 2) + (v (V pfx "c") >>> 51),
  V pfx "c" ::= v (L pfx r 3) + (v (V pfx "c") >>> 51),
  V pfx "c" ::= v (L pfx r 4) + (v (V pfx "c") >>> 51),
  V pfx "c" ::= v (V pfx "c") >>> 51,
  L pfx r 0 ::= v (L pfx r 0) + 19 * v (V pfx "c"),
  carryChain pfx r,
  L pfx r 4 ::= v (L pfx r 4) &&& .const mask]

end

end KemImpl.X25519
