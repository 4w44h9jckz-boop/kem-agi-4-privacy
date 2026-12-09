import KemSpec.HQC.ReedSolomon

/-!
# Duplicated Reed–Muller codes and the concatenated code (Sections 3.4.1 and 3.4.3)

Binary vectors are natural numbers, bit `i` the coordinate `i`. The concatenated code maps the
`n1` Reed–Solomon symbols to `n1 n2` bits: symbol `i` occupies bits `i·n2 … (i+1)·n2 − 1`, as
`mult` copies of its RM(1,7) codeword.

RM(1,7) encodes the byte `m = (m_0, …, m_7)` as the function `x ↦ m_7 + Σ_{i<7} m_i x_i` on
`x ∈ F_2^7` (the bits of the position `x ∈ [0, 128)`): `m_7` multiplies the all-one vector and
`m_0 … m_6` the rows of the generator matrix of the Hadamard code.
-/

namespace KemSpec.HQC

/-- `⟨u, x⟩` over F_2 for `u, x ∈ F_2^7`. -/
def dot7 (u x : Nat) : Bool :=
  (List.range 7).foldl (fun b i => b ^^ (u.testBit i && x.testBit i)) false

/-- Bit `x` of the RM(1,7) codeword of `m`. -/
def rmBit (m x : Nat) : Bool := m.testBit 7 ^^ dot7 m x

/-- The RM(1,7) codeword of a byte, 128 bits. -/
def rmEncodeByte (m : Nat) : Nat :=
  (List.range 128).foldl (fun w x => if rmBit m x then w ||| (1 <<< x) else w) 0

/-- `C.Encode`: Reed–Solomon, then each symbol through the duplicated Reed–Muller code. -/
def codeEncode (P : Params) (msg : Array Nat) : Nat := Id.run do
  let c := rsEncode P msg
  let mut w := 0
  for i in [0:P.n1] do
    let rm := rmEncodeByte c[i]!
    for copy in [0:P.mult] do
      w := w ||| (rm <<< (i * P.n2 + 128 * copy))
  return w

/-- Decode one duplicated RM(1,7) block of `n2` bits (Section 3.4.3): `F(x) = Σ_copies (−1)^{bit}`,
its Hadamard transform `F̂(u) = Σ_x F(x) (−1)^{⟨u, x⟩}`, the `u` with the largest `|F̂(u)|` (the
smallest such `u` on ties) gives `m_0 … m_6`, and `m_7 = 1` when `F̂(u)` is negative (the closest
codeword then has the all-one vector added). -/
def rmDecodeBlock (P : Params) (blk : Nat) : Nat := Id.run do
  let F : Array Int := (Array.range 128).map fun x =>
    (List.range P.mult).foldl (fun s c => s + if blk.testBit (128 * c + x) then -1 else 1) 0
  let mut best : Nat := 0
  let mut bestVal : Int := 0
  for u in [0:128] do
    let mut t : Int := 0
    for x in [0:128] do
      t := if dot7 u x then t - F[x]! else t + F[x]!
    if t.natAbs > bestVal.natAbs then
      best := u
      bestVal := t
  return if bestVal < 0 then best + 128 else best

/-- `C.Decode`: maximum-likelihood decoding of each Reed–Muller block, then Reed–Solomon decoding. -/
def codeDecode (P : Params) (w : Nat) : Array Nat :=
  let syms := (Array.range P.n1).map fun i => rmDecodeBlock P ((w >>> (i * P.n2)) % 2 ^ P.n2)
  rsDecode P syms

end KemSpec.HQC
