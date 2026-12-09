import CT.Lib
import KemSpec.McEliece

/-!
# Classic McEliece: field arithmetic in the constant-time language

Elements of `F_q = F₂[z]/f(z)` are words below `2^m`. Multiplication is a carry-less product
built from shifts and masks (no multiply instruction, no table lookup, no branch), followed by
folds that replace `z^m` by `f(z) − z^m`. `gfMul_correct` proves that it computes the
specification's `gfMul` for `m = 12`, `f = z¹² + z³ + 1` on every pair of field elements.
-/

namespace KemImpl.McEliece
open CT KemSpec.McEliece

/-- The exponents `j < m` of `f(z)`. -/
def lowTerms (P : Params) : List Nat :=
  (List.range P.m).filter fun j => (P.f >>> j.toUInt64) &&& 1 == 1

/-- Number of folds that bring a product (degree ≤ 2m − 2) below degree `m`: a fold maps
degree `d ≥ m` to at most `max(m − 1, d − m + s)`, `s` the largest exponent of `lowTerms`. -/
def nFoldsAux (m s : Nat) (d : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if d < m then 0 else 1 + nFoldsAux m s (d - m + s) fuel

def nFolds (P : Params) : Nat := nFoldsAux P.m ((lowTerms P).foldl max 0) (2 * P.m - 2) P.m

/-- One fold: `r mod z^m + ⌊r / z^m⌋·(f(z) − z^m)`. -/
def foldE (P : Params) (r : Exp) : Exp :=
  (lowTerms P).foldl (fun acc j =>
    acc ^^^ (if j = 0 then r >>> .const P.m.toUInt64 else (r >>> .const P.m.toUInt64) <<< .const j.toUInt64))
    (r &&& .const P.gfMask)

/-- Carry-less product of `a` and the low `m` bits of `b`: `⊕ᵢ (a << i) & −((b >> i) & 1)`. -/
def clmulE (m : Nat) (a b : Exp) : Exp :=
  (List.range m).foldl (fun acc i =>
    acc ^^^ ((a <<< .const i.toUInt64) &&& ((0 : Exp) - ((b >>> .const i.toUInt64) &&& 1)))) 0

/-- `dst := a·b` in `F_q` (`a`, `b` field elements). Uses the temporary `pfx ++ "r"`. -/
def gfMulS (P : Params) (pfx : String) (dst : Var) (a b : Exp) : Stmt :=
  let r := pfx ++ "r"
  block ([r ::= clmulE P.m a b] ++
    (List.replicate (nFolds P - 1) (r ::= foldE P (v r))) ++ [dst ::= foldE P (v r)])

/-- `dst := x^(q−2)`, the inverse of `x ≠ 0` (and `0` for `x = 0`): `r ← x`, then `m − 2`
times `r ← r²·x` (giving `x^(2^(m−1) − 1)`), then `r ← r²`. Temporaries `pfx ++ "x"`,
`pfx ++ "y"`; loop counter `pfx ++ "k"`. -/
def gfInvS (P : Params) (pfx : String) (dst : Var) (x : Exp) : Stmt :=
  let xv := pfx ++ "x"
  let y := pfx ++ "y"
  block [
    xv ::= x,
    y ::= v xv,
    forR (pfx ++ "k") 0 (.const (P.m - 2).toUInt64) (block [
      gfMulS P (pfx ++ "m") y (v y) (v y),
      gfMulS P (pfx ++ "m") y (v y) (v xv)]),
    gfMulS P (pfx ++ "m") dst (v y) (v y)]

/-- The loop counters `gfInvS pfx` uses. -/
def gfInvCounters (pfx : String) : List Var := [pfx ++ "k"]

/-- `dst := Σ_{k ≤ deg} A[k]·a^k` by Horner's rule. Temporaries `pfx ++ "c"`, `pfx ++ "r"`;
loop counter `ctr`. -/
def hornerS (P : Params) (pfx : String) (ctr : Var) (dst : Var) (A : Arr) (deg : Nat) (a : Exp) : Stmt :=
  block [
    ld dst A (.const deg.toUInt64),
    forR ctr 0 (.const deg.toUInt64) (block [
      gfMulS P pfx dst (v dst) a,
      ld (pfx ++ "c") A ((.const (deg - 1).toUInt64 : Exp) - v ctr),
      dst ::= v dst ^^^ v (pfx ++ "c")])]

/-- Reverse the low `m` bits of `x`. -/
def bitrevE (m : Nat) (x : Exp) : Exp :=
  (List.range m).foldl (fun acc j =>
    acc ||| (((x >>> .const j.toUInt64) &&& 1) <<< .const (m - 1 - j).toUInt64)) 0

/-! ## Correctness of the multiplication for `m = 12` -/

/-- The field of mceliece348864(f): `m = 12`, `f(z) = z¹² + z³ + 1`. -/
def P12 : Params := { name := "m12", m := 12, n := 0, t := 0, f := 0x1009, F := [] }

theorem nFolds_P12 : nFolds P12 = 2 := by decide +kernel
theorem lowTerms_P12 : lowTerms P12 = [0, 3] := by decide +kernel
theorem range12 : List.range 12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide +kernel

theorem gfMul_unfold (x y : UInt64) : gfMul 12 0x1009 x y =
    reduceStep 12 0x1009 0 (reduceStep 12 0x1009 1 (reduceStep 12 0x1009 2 (reduceStep 12 0x1009 3
    (reduceStep 12 0x1009 4 (reduceStep 12 0x1009 5 (reduceStep 12 0x1009 6 (reduceStep 12 0x1009 7
    (reduceStep 12 0x1009 8 (reduceStep 12 0x1009 9 (reduceStep 12 0x1009 10 (clmul x y 12))))))))))) := rfl

/-- The multiplication program computes the specification's `gfMul 12 (z¹² + z³ + 1)` on
every pair of field elements (any prefix, any input variables). The reduction steps of the
specification are named one by one so that the formula stays linear in size; `bv_decide`
then checks the 64-bit identity. -/
theorem gfMul_correct (σ : State) (pfx : String) (a b : Var)
    (ha : σ.get a < 4096) (hb : σ.get b < 4096) :
    (run (gfMulS P12 pfx "d" (v a) (v b)) σ).get "d" = gfMul 12 0x1009 (σ.get a) (σ.get b) := by
  simp only [gfMulS, foldE, clmulE, nFolds_P12, lowTerms_P12, show P12.m = 12 from rfl,
    show P12.gfMask = 4095 from rfl, range12]
  simp only [List.foldl, List.replicate, List.cons_append, List.nil_append, block]
  simp only [run, Exp.xor_def, Exp.and_def, Exp.shl_def, Exp.shr_def, Exp.sub_def, Exp.ofNat_def,
    v_def, eval, State.get_set, BinOp.apply, ite_true, reduceIte, Nat.reduceEqDiff]
  rw [gfMul_unfold]
  generalize σ.get a = x at *
  generalize σ.get b = y at *
  generalize h0 : clmul x y 12 = c0
  generalize h1 : reduceStep 12 0x1009 10 c0 = c1
  generalize h2 : reduceStep 12 0x1009 9 c1 = c2
  generalize h3 : reduceStep 12 0x1009 8 c2 = c3
  generalize h4 : reduceStep 12 0x1009 7 c3 = c4
  generalize h5 : reduceStep 12 0x1009 6 c4 = c5
  generalize h6 : reduceStep 12 0x1009 5 c5 = c6
  generalize h7 : reduceStep 12 0x1009 4 c6 = c7
  generalize h8 : reduceStep 12 0x1009 3 c7 = c8
  generalize h9 : reduceStep 12 0x1009 2 c8 = c9
  generalize h10 : reduceStep 12 0x1009 1 c9 = c10
  generalize h11 : reduceStep 12 0x1009 0 c10 = c11
  simp only [clmul, reduceStep] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [Nat.reduceAdd, Nat.toUInt64, UInt64.reduceOfNat] at *
  bv_decide

/-! ## Correctness of the multiplication for `m = 13` -/

/-- The field of mceliece460896: `m = 13`, `f(z) = z¹³ + z⁴ + z³ + z + 1`. -/
def P13 : Params := { name := "m13", m := 13, n := 0, t := 0, f := 0x201B, F := [] }

theorem nFolds_P13 : nFolds P13 = 2 := by decide +kernel
theorem lowTerms_P13 : lowTerms P13 = [0, 1, 3, 4] := by decide +kernel
theorem range13 : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide +kernel

theorem gfMul13_unfold (x y : UInt64) : gfMul 13 0x201B x y =
    reduceStep 13 0x201B 0 (reduceStep 13 0x201B 1 (reduceStep 13 0x201B 2 (reduceStep 13 0x201B 3
    (reduceStep 13 0x201B 4 (reduceStep 13 0x201B 5 (reduceStep 13 0x201B 6 (reduceStep 13 0x201B 7
    (reduceStep 13 0x201B 8 (reduceStep 13 0x201B 9 (reduceStep 13 0x201B 10 (reduceStep 13 0x201B 11
    (clmul x y 13)))))))))))) := rfl

/-- As `gfMul_correct`, for `gfMul 13 (z¹³ + z⁴ + z³ + z + 1)`. -/
theorem gfMul13_correct (σ : State) (pfx : String) (a b : Var)
    (ha : σ.get a < 8192) (hb : σ.get b < 8192) :
    (run (gfMulS P13 pfx "d" (v a) (v b)) σ).get "d" = gfMul 13 0x201B (σ.get a) (σ.get b) := by
  simp only [gfMulS, foldE, clmulE, nFolds_P13, lowTerms_P13, show P13.m = 13 from rfl,
    show P13.gfMask = 8191 from rfl, range13]
  simp only [List.foldl, List.replicate, List.cons_append, List.nil_append, block]
  simp only [run, Exp.xor_def, Exp.and_def, Exp.shl_def, Exp.shr_def, Exp.sub_def, Exp.ofNat_def,
    v_def, eval, State.get_set, BinOp.apply, ite_true, reduceIte, Nat.reduceEqDiff]
  rw [gfMul13_unfold]
  generalize σ.get a = x at *
  generalize σ.get b = y at *
  generalize h0 : clmul x y 13 = c0
  generalize h1 : reduceStep 13 0x201B 11 c0 = c1
  generalize h2 : reduceStep 13 0x201B 10 c1 = c2
  generalize h3 : reduceStep 13 0x201B 9 c2 = c3
  generalize h4 : reduceStep 13 0x201B 8 c3 = c4
  generalize h5 : reduceStep 13 0x201B 7 c4 = c5
  generalize h6 : reduceStep 13 0x201B 6 c5 = c6
  generalize h7 : reduceStep 13 0x201B 5 c6 = c7
  generalize h8 : reduceStep 13 0x201B 4 c7 = c8
  generalize h9 : reduceStep 13 0x201B 3 c8 = c9
  generalize h10 : reduceStep 13 0x201B 2 c9 = c10
  generalize h11 : reduceStep 13 0x201B 1 c10 = c11
  generalize h12 : reduceStep 13 0x201B 0 c11 = c12
  simp only [clmul, reduceStep] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  simp only [Nat.reduceAdd, Nat.toUInt64, UInt64.reduceOfNat] at *
  bv_decide

/-- The parameter sets use these fields. -/
theorem fields : mceliece348864.m = 12 ∧ mceliece348864.f = 0x1009 ∧ mceliece348864f.m = 12 ∧
    mceliece348864f.f = 0x1009 ∧ mceliece460896.m = 13 ∧ mceliece460896.f = 0x201B := by decide

end KemImpl.McEliece
