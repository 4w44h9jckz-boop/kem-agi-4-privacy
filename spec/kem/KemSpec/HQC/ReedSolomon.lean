import KemSpec.HQC.Params

/-!
# GF(2^8) and the shortened Reed–Solomon codes of HQC (Section 3.4.2)

GF(2^8) is built with the primitive polynomial `1 + α^2 + α^3 + α^4 + α^8`; elements are naturals
below 256, bit `i` the coefficient of `α^i`. The generator polynomials `g1, g2, g3` are computed as
`(x + α)(x + α^2)⋯(x + α^{2δ})` and checked against the coefficients the document lists.

The field functions are written with `List` folds (structural recursion) so that the kernel can
evaluate them; `KemImpl.HQC` proves its constant-time multiplication equal to `gfMul` on all inputs.
-/

namespace KemSpec.HQC

/-- `1 + α^2 + α^3 + α^4 + α^8` -/
def gfPoly : Nat := 0x11D

/-- Carry-less product of two polynomials of degree below 8. -/
def clmul8 (a b : Nat) : Nat :=
  (List.range 8).foldl (fun p i => if b.testBit i then p ^^^ (a <<< i) else p) 0

/-- Reduce a polynomial of degree at most 14 modulo `gfPoly`, from the top coefficient down. -/
def gfReduce (p : Nat) : Nat :=
  (List.range 7).foldl (fun p i =>
    let j := 14 - i
    if p.testBit j then p ^^^ (gfPoly <<< (j - 8)) else p) p

/-- Multiplication in GF(2^8). -/
def gfMul (a b : Nat) : Nat := gfReduce (clmul8 a b)

/-- `a^e` -/
def gfPow (a e : Nat) : Nat := (List.range e).foldl (fun p _ => gfMul p a) 1

/-- `a^{-1} = a^254` (for `a ≠ 0`; gives 0 for 0). -/
def gfInv (a : Nat) : Nat := gfPow a 254

/-- `α^i` for the primitive element `α = 2`, with `i` taken mod 255. -/
def alphaPow (i : Nat) : Nat := gfPow 2 (i % 255)

/-- `α^{-i}` -/
def alphaInv (i : Nat) : Nat := alphaPow (255 - i % 255)

/-! ## Polynomials over GF(2^8): arrays of coefficients, constant term first -/

/-- `p(x)` by Horner's rule. -/
def polyEval (p : Array Nat) (x : Nat) : Nat :=
  p.foldr (fun c acc => gfMul acc x ^^^ c) 0

/-- `(x + α)(x + α^2)⋯(x + α^{2δ})` -/
def rsGenerator (delta : Nat) : Array Nat := Id.run do
  let mut g : Array Nat := #[1]
  for i in [1:2 * delta + 1] do
    -- g := g · (x + α^i)
    let a := alphaPow i
    let mut g' := Array.replicate (g.size + 1) 0
    for j in [0:g.size] do
      g' := g'.modify (j + 1) (· ^^^ g[j]!)
      g' := g'.modify j (· ^^^ gfMul g[j]! a)
    g := g'
  return g

/-! The generator polynomials as listed in Section 3.4.2. -/
def g1Listed : List Nat := [89, 69, 153, 116, 176, 117, 111, 75, 73, 233, 242, 233, 65, 210, 21, 139,
  103, 173, 67, 118, 105, 210, 174, 110, 74, 69, 228, 82, 255, 181, 1]
def g2Listed : List Nat := [45, 216, 239, 24, 253, 104, 27, 40, 107, 50, 163, 210, 227, 134, 224, 158,
  119, 13, 158, 1, 238, 164, 82, 43, 15, 232, 246, 142, 50, 189, 29, 232, 1]
def g3Listed : List Nat := [49, 167, 49, 39, 200, 121, 124, 91, 240, 63, 148, 71, 150, 123, 87, 101,
  32, 215, 159, 71, 201, 115, 97, 210, 186, 183, 141, 217, 123, 12, 31, 243, 180, 219, 152, 239, 99,
  141, 4, 246, 191, 144, 8, 232, 47, 27, 141, 178, 130, 64, 124, 47, 39, 188, 216, 48, 199, 187, 1]

/-! ## Encoding (Section 3.4.2, "Encoding shortened Reed–Solomon codes")

The message `u = (u_0, …, u_{k−1})` is `u(x) = Σ u_i x^i`; the codeword is
`c(x) = b(x) + x^{n−k} u(x)` with `b(x) = x^{n−k} u(x) mod g(x)`. -/

def rsEncode (P : Params) (msg : Array Nat) : Array Nat := Id.run do
  let g := rsGenerator P.delta
  let nk := P.n1 - P.kBytes
  -- x^{n−k} u(x)
  let mut r := Array.replicate nk 0 ++ msg
  -- long division by the monic g(x), cancelling degrees n − 1 down to n − k
  for i in [0:P.kBytes] do
    let d := P.n1 - 1 - i
    let c := r[d]!
    for j in [0:nk + 1] do
      r := r.modify (d - nk + j) (· ^^^ gfMul c g[j]!)
  -- r is now b(x), of degree below n − k
  return r.extract 0 nk ++ msg

/-! ## Decoding (Section 3.4.2, "Decoding shortened Reed–Solomon codes")

Steps 1–6 of the document. Positions are `0 … n1 − 1`; position `j` has error-location number
`β = α^j`. -/

/-- Step 1: `S_i = r(α^i)` for `i = 1 … 2δ` (stored at index `i − 1`). -/
def syndromes (P : Params) (r : Array Nat) : Array Nat :=
  (Array.range (2 * P.delta)).map fun i => polyEval r (alphaPow (i + 1))

/-- Step 2: Berlekamp's iterative algorithm (Lin and Costello, Ch. 6). Row `μ` holds `σ^(μ)(x)`, the
discrepancy `d_μ` and the degree `l_μ`; rows run from `μ = −1` (`σ = 1, d = 1, l = 0`) and `μ = 0`
(`σ = 1, d = S_1, l = 0`). If `d_μ ≠ 0`,
`σ^(μ+1)(x) = σ^(μ)(x) + d_μ d_ρ^{-1} x^{μ−ρ} σ^(ρ)(x)` and `l_{μ+1} = max(l_μ, l_ρ + μ − ρ)`,
where `ρ` is an earlier row with `d_ρ ≠ 0` and the largest `ρ − l_ρ` (the earliest such row).
Returns `σ^(2δ)` (with `2δ + 1` coefficients) and `l_{2δ}`. -/
def berlekamp (P : Params) (S : Array Nat) : Array Nat × Nat := Id.run do
  let t2 := 2 * P.delta
  let mut sigma : Array Nat := (Array.replicate (t2 + 1) 0).set! 0 1
  let mut l : Nat := 0
  -- the row ρ: σ^(ρ), d_ρ, l_ρ and ρ + 1 (so that row −1 is 0)
  let mut sigmaR : Array Nat := (Array.replicate (t2 + 1) 0).set! 0 1
  let mut dR : Nat := 1
  let mut lR : Nat := 0
  let mut rho1 : Nat := 0
  for mu in [0:t2] do
    -- d_μ = S_{μ+1} + σ_1 S_μ + ⋯ + σ_{l_μ} S_{μ+1−l_μ}
    let mut d := S[mu]!
    for i in [1:l + 1] do
      d := d ^^^ gfMul sigma[i]! S[mu - i]!
    if d ≠ 0 then
      let c := gfMul d (gfInv dR)
      let shift := mu + 1 - rho1  -- μ − ρ
      let mut next := sigma
      for i in [0:t2 + 1 - shift] do
        next := next.modify (i + shift) (· ^^^ gfMul c sigmaR[i]!)
      let lNext := max l (lR + shift)
      -- row μ becomes the new ρ if μ − l_μ > ρ − l_ρ
      if lR + shift > l then
        sigmaR := sigma; dR := d; lR := l; rho1 := mu + 1
      sigma := next
      l := lNext
  return (sigma, l)

/-- Step 3: the error positions, `j < n1` with `σ(α^{-j}) = 0` (`α^j` is then an error-location
number). -/
def errorPositions (P : Params) (sigma : Array Nat) : List Nat :=
  (List.range P.n1).filter fun j => polyEval sigma (alphaInv j) == 0

/-- Step 4: `Z(x) = 1 + (S_1 + σ_1)x + (S_2 + σ_1 S_1 + σ_2)x^2 + ⋯ + (S_t + σ_1 S_{t−1} + ⋯ + σ_t)x^t`
with `t = l`, the degree from step 2 (coefficients above `t` are zero). -/
def zPoly (P : Params) (sigma : Array Nat) (t : Nat) (S : Array Nat) : Array Nat := Id.run do
  let t2 := 2 * P.delta
  let mut z := (Array.replicate (t2 + 1) 0).set! 0 1
  for i in [1:t + 1] do
    let mut c := S[i - 1]! ^^^ sigma[i]!
    for j in [1:i] do
      c := c ^^^ gfMul sigma[j]! S[i - j - 1]!
    z := z.set! i c
  return z

/-- Step 5: the error value at position `j_l` with `β_l = α^{j_l}`:
`e_{j_l} = Z(β_l^{-1}) / ∏_{i ≠ l} (1 + β_i β_l^{-1})`. -/
def errorValue (z : Array Nat) (pos : List Nat) (jl : Nat) : Nat :=
  let num := polyEval z (alphaInv jl)
  let den := (pos.filter (· ≠ jl)).foldl (fun acc ji => gfMul acc (1 ^^^ gfMul (alphaPow ji) (alphaInv jl))) 1
  gfMul num (gfInv den)

/-- Decoding: steps 1–6; the message is the last `k` symbols of the corrected word. The decoder
always returns a message (it never reports `⊥`); beyond the correction capacity the message is
wrong and the KEM's re-encryption check rejects. -/
def rsDecode (P : Params) (r : Array Nat) : Array Nat := Id.run do
  let S := syndromes P r
  let (sigma, l) := berlekamp P S
  let pos := errorPositions P sigma
  let z := zPoly P sigma l S
  let mut c := r
  for j in pos do
    c := c.modify j (· ^^^ errorValue z pos j)
  return c.extract (P.n1 - P.kBytes) P.n1

end KemSpec.HQC
