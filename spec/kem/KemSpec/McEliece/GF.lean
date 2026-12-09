import KemSpec.Bytes

/-!
# Classic McEliece: parameters and finite-field arithmetic

Written from "Classic McEliece: conservative code-based cryptography: cryptosystem
specification", 23 October 2022 (Bernstein, Chou, Lange, von Maurich, Misoczki, Niederhagen,
Persichetti, Peters, Schwabe, Sendrier, Szefer, Wang), cited below as [spec].

An element `c₀ + c₁z + ⋯ + c_{m-1}z^{m-1}` of `F_q = F₂[z]/f(z)` is held as the integer
`c₀ + 2c₁ + ⋯ + 2^{m-1}c_{m-1}` in a `UInt64` ([spec] Section 6.2, "Field elements").
Polynomials over `F_q` are arrays of coefficients, constant term first.
-/

namespace KemSpec.McEliece

/-- A parameter set ([spec] Section 3 and Section 7). -/
structure Params where
  name : String
  m : Nat
  n : Nat
  t : Nat
  /-- `f(z)` with bit `i` the coefficient of `z^i`, including `z^m`. -/
  f : UInt64
  /-- `F(y) = y^t + Σ c·y^i`: the pairs `(i, c)` of its lower terms. -/
  F : List (Nat × UInt64)
  /-- Semi-systematic parameters `(µ, ν)` ([spec] Section 4.1). -/
  mu : Nat := 0
  nu : Nat := 0

namespace Params

def q (p : Params) : Nat := 2 ^ p.m
def mt (p : Params) : Nat := p.m * p.t
/-- The code dimension `k = n − mt`. -/
def k (p : Params) : Nat := p.n - p.mt
/-- All ones on the `m` field bits. -/
def gfMask (p : Params) : UInt64 := (1 <<< p.m.toUInt64) - 1

/-- `τ` of [spec] Section 5.4: `t` if `n = q`, `2t` if `q/2 ≤ n < q`, `4t` if `q/4 ≤ n < q/2`, ... -/
def tau (p : Params) : Nat := Id.run do
  let mut tau := p.t
  let mut lim := p.q
  for _ in [0:p.m] do
    if p.n < lim then
      tau := 2 * tau
      lim := lim / 2
  return tau

end Params

/-! ## `F_q = F₂[z]/f(z)` -/

/-- The carry-less product `Σ_{j < i, b_j = 1} a·z^j`: schoolbook multiplication in `F₂[z]` of
`a` by the low `i` bits of `b`. -/
def clmul (a b : UInt64) : Nat → UInt64
  | 0 => 0
  | i + 1 => clmul a b i ^^^ (if (b >>> i.toUInt64) &&& 1 = 1 then a <<< i.toUInt64 else 0)

/-- Reduction modulo `f` (of degree `m`) of a polynomial of degree below `m + j`: for
`d = m + j − 1` down to `m`, if the coefficient of `z^d` is 1, add `z^(d−m)·f`. -/
def reduceStep (m : Nat) (f : UInt64) (j : Nat) (x : UInt64) : UInt64 :=
  if (x >>> (m + j).toUInt64) &&& 1 = 1 then x ^^^ (f <<< j.toUInt64) else x

def reduce (m : Nat) (f : UInt64) : Nat → UInt64 → UInt64
  | 0, x => x
  | j + 1, x => reduce m f j (reduceStep m f j x)

/-- Multiplication in `F₂[z]/f(z)`: the product of two polynomials of degree below `m` has
degree at most `2m − 2`; reduce it modulo `f`. -/
def gfMul (m : Nat) (f : UInt64) (a b : UInt64) : UInt64 := reduce m f (m - 1) (clmul a b m)

namespace Params

def mul (p : Params) (a b : UInt64) : UInt64 := gfMul p.m p.f a b

/-- `a^e` by square and multiply (`e < 2^64`). -/
def pow (p : Params) (a : UInt64) (e : Nat) : UInt64 := Id.run do
  let mut r : UInt64 := 1
  let mut b := a
  for i in [0:64] do
    if e.testBit i then r := p.mul r b
    b := p.mul b b
  return r

/-- `a⁻¹ = a^(q−2)` for `a ≠ 0` (the multiplicative group has order `q − 1`); `0` maps to `0`. -/
def inv (p : Params) (a : UInt64) : UInt64 := p.pow a (p.q - 2)

/-- Evaluate a polynomial over `F_q` (constant term first) at `a`, by Horner's rule. -/
def eval (p : Params) (g : Array UInt64) (a : UInt64) : UInt64 :=
  g.foldr (fun c r => p.mul r a ^^^ c) 0

/-! ## `F_{q^t} = F_q[y]/F(y)` (used by Irreducible, [spec] Section 5.1) -/

/-- Product in `F_q[y]/F(y)` of two polynomials of degree below `t`. -/
def mulF (p : Params) (a b : Array UInt64) : Array UInt64 := Id.run do
  let t := p.t
  let mut prod := Array.replicate (2 * t - 1) (0 : UInt64)
  for i in [0:t] do
    for j in [0:t] do
      prod := prod.set! (i + j) (prod[i + j]! ^^^ p.mul a[i]! b[j]!)
  -- y^t = Σ c·y^i: fold the coefficient of y^d (d = 2t−2 down to t) into lower degrees
  for r in [0:t - 1] do
    let d := 2 * t - 2 - r
    let c := prod[d]!
    for (i, fi) in p.F do
      prod := prod.set! (d - t + i) (prod[d - t + i]! ^^^ p.mul c fi)
  return prod.extract 0 t

end Params

/-- Reverse the low `m` bits of `x`. -/
def bitrev (m : Nat) (x : Nat) : Nat := Id.run do
  let mut r := 0
  for j in [0:m] do
    if x.testBit j then r := r ||| (1 <<< (m - 1 - j))
  return r

end KemSpec.McEliece
