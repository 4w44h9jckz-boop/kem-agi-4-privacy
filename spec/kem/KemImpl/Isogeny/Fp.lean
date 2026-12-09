import CT.Lib
import KemSpec.Isogeny

/-!
# `F_p` arithmetic for CSIDH in the constant-time language

A field element is an array of `n` 64-bit words, least significant first, holding the
Montgomery representative `a · R mod p` with `R = 2^(64 n)`, fully reduced (below `p`).

* `fmul`: Montgomery multiplication, coarsely integrated operand scanning (CIOS; Koç, Acar,
  Kaliski, "Analyzing and comparing Montgomery multiplication algorithms", IEEE Micro 1996),
  with 64 × 64 → 128-bit products from `mul` and `mulhi`, and a final subtraction of `p` done
  with a mask. It works for every odd `p < R`.
* `fadd`, `fsub`: add or subtract, then subtract or add `p` under a mask.

Carries and borrows come from bit formulas (Hacker's Delight, 2-13), not from comparisons:
`carry(x, y, x + y) = ((x ∧ y) ∨ ((x ∨ y) ∧ ¬(x + y))) >> 63` and
`borrow(x, y, x − y) = ((¬x ∧ y) ∨ ((¬x ∨ y) ∧ (x − y))) >> 63`.

All temporaries have fixed names (field operations run one after another); `fi` and `fj` are
the loop counters and are public. The modulus is the public array `cP`.
-/

namespace KemImpl.CSIDH
open CT

/-- A field: `n` words, modulus `p` (odd, `p < 2^(64 n)`). -/
structure FpCfg where
  n : Nat
  p : Nat

namespace FpCfg

def R (c : FpCfg) : Nat := 2 ^ (64 * c.n)

/-- `−p⁻¹ mod 2⁶⁴`, by Newton's iteration `x ← x (2 − p x)` (6 steps from 3 correct bits). -/
def pinv (c : FpCfg) : UInt64 := Id.run do
  let m := 2 ^ 64
  let mut x := c.p % m
  for _ in [0:6] do
    x := x * (2 * m + 2 - c.p * x % m) % m
  return (m - x).toUInt64

/-- The Montgomery representative of `a`. -/
def toMont (c : FpCfg) (a : Nat) : Nat := a * c.R % c.p

/-- `a` from its Montgomery representative. -/
def ofMont (c : FpCfg) (a : Nat) : Nat := a * KemSpec.CSIDH.finv c.p (c.R % c.p) % c.p

end FpCfg

def wordsOf (n x : Nat) : Array UInt64 := (Array.range n).map fun i => (x >>> (64 * i)).toUInt64
def natOfWords (ws : Array UInt64) : Nat := ws.foldr (fun w acc => acc * 2 ^ 64 + w.toNat) 0

/-- Carry out of `x + y`, given `s = x + y mod 2⁶⁴`. -/
def carryE (x y s : Exp) : Exp := ((x &&& y) ||| ((x ||| y) &&& ~~~s)) >>> 63
/-- Borrow out of `x − y`, given `d = x − y mod 2⁶⁴`. -/
def borrowE (x y d : Exp) : Exp := (((~~~x) &&& y) ||| (((~~~x) ||| y) &&& d)) >>> 63

/-! ### What the carry, borrow and product expressions compute

`carryW_bv` and `borrowW_bv` use `bv_decide` (so `#print axioms` lists its native-computation
axiom); the rest is ordinary arithmetic. -/

def carryW (x y s : UInt64) : UInt64 := ((x &&& y) ||| ((x ||| y) &&& ~~~s)) >>> 63
def borrowW (x y d : UInt64) : UInt64 := (((~~~x) &&& y) ||| (((~~~x) ||| y) &&& d)) >>> 63

theorem eval_carryE (σ : State) (x y s : Exp) :
    eval σ (carryE x y s) = carryW (eval σ x) (eval σ y) (eval σ s) := rfl
theorem eval_borrowE (σ : State) (x y d : Exp) :
    eval σ (borrowE x y d) = borrowW (eval σ x) (eval σ y) (eval σ d) := rfl

theorem carryW_bv (x y : UInt64) : carryW x y (x + y) = if x + y < x then 1 else 0 := by
  unfold carryW; bv_decide

theorem borrowW_bv (x y : UInt64) : borrowW x y (x - y) = if x < y then 1 else 0 := by
  unfold borrowW; bv_decide

theorem add_lt_iff (x y : UInt64) : x + y < x ↔ 2 ^ 64 ≤ x.toNat + y.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have hx := x.toNat_lt; have hy := y.toNat_lt
  by_cases h : x.toNat + y.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- The carry formula gives the carry of the 64-bit addition. -/
theorem carryW_spec (x y : UInt64) :
    (carryW x y (x + y)).toNat = (x.toNat + y.toNat) / 2 ^ 64 := by
  rw [carryW_bv]
  have hx := x.toNat_lt; have hy := y.toNat_lt
  by_cases h : x + y < x
  · have h' := (add_lt_iff x y).1 h
    simp only [h, ite_true]; simp; omega
  · have h' : ¬ 2 ^ 64 ≤ x.toNat + y.toNat := fun h' => h ((add_lt_iff x y).2 h')
    simp only [h, ite_false]; simp; omega

/-- The borrow formula gives the borrow of the 64-bit subtraction. -/
theorem borrowW_spec (x y : UInt64) :
    (borrowW x y (x - y)).toNat = if x.toNat < y.toNat then 1 else 0 := by
  rw [borrowW_bv]
  by_cases h : x < y
  · simp [h, UInt64.lt_iff_toNat_lt.1 h]
  · simp [h, show ¬ x.toNat < y.toNat from fun h' => h (UInt64.lt_iff_toNat_lt.2 h')]

/-- `mul` and `mulhi` are the low and high words of the 128-bit product. -/
theorem mul_mulhi (a b : UInt64) :
    (BinOp.apply .mul a b).toNat + (BinOp.apply .mulhi a b).toNat * 2 ^ 64 = a.toNat * b.toNat := by
  simp only [BinOp.apply, UInt64.toNat_mul]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have hab : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul'' ha hb
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hab]
  omega

/-- The constant arrays: `cP` (the modulus). -/
def fpInit (c : FpCfg) : Stmt :=
  block ((wordsOf c.n c.p).toList.zipIdx.map fun (w, i) => st "cP" (.const i.toUInt64) (.const w))

/-- Store a constant field element (given as a natural number, already in the representation
wanted) into `dst`. -/
def fset (c : FpCfg) (dst : Arr) (x : Nat) : Stmt :=
  block ((wordsOf c.n x).toList.zipIdx.map fun (w, i) => st dst (.const i.toUInt64) (.const w))

def FpCfg.N (c : FpCfg) : Exp := .const c.n.toUInt64

/-- `dst := a · b · R⁻¹ mod p` (CIOS). `dst` may be `a` or `b`. -/
def fmul (c : FpCfg) (dst a b : Arr) : Stmt :=
  let n := c.n
  block [
    forR "fj" 0 (.const (n + 2).toUInt64) (st "fT" (v "fj") 0),
    forR "fi" 0 c.N (block [
      ld "fb" b (v "fi"),
      -- t := t + a · b[i]
      "fC" ::= 0,
      forR "fj" 0 c.N (block [
        ld "fx" a (v "fj"),
        ld "ft" "fT" (v "fj"),
        "flo" ::= v "fx" * v "fb",
        "fhi" ::= mulhi (v "fx") (v "fb"),
        "fs" ::= v "ft" + v "flo",
        "fs2" ::= v "fs" + v "fC",
        st "fT" (v "fj") (v "fs2"),
        "fC" ::= v "fhi" + carryE (v "ft") (v "flo") (v "fs") + carryE (v "fs") (v "fC") (v "fs2")]),
      ld "ft" "fT" c.N,
      "fs" ::= v "ft" + v "fC",
      st "fT" c.N (v "fs"),
      st "fT" (.const (n + 1).toUInt64) (carryE (v "ft") (v "fC") (v "fs")),
      -- t := (t + m · p) / 2⁶⁴ with m = t[0] · (−p⁻¹) mod 2⁶⁴
      ld "ft" "fT" 0,
      "fm" ::= v "ft" * .const c.pinv,
      ld "fx" "cP" 0,
      "flo" ::= v "fm" * v "fx",
      "fs" ::= v "ft" + v "flo",
      "fC" ::= mulhi (v "fm") (v "fx") + carryE (v "ft") (v "flo") (v "fs"),
      forR "fj" 1 c.N (block [
        ld "fx" "cP" (v "fj"),
        ld "ft" "fT" (v "fj"),
        "flo" ::= v "fm" * v "fx",
        "fhi" ::= mulhi (v "fm") (v "fx"),
        "fs" ::= v "ft" + v "flo",
        "fs2" ::= v "fs" + v "fC",
        st "fT" (v "fj" - 1) (v "fs2"),
        "fC" ::= v "fhi" + carryE (v "ft") (v "flo") (v "fs") + carryE (v "fs") (v "fC") (v "fs2")]),
      ld "ft" "fT" c.N,
      "fs" ::= v "ft" + v "fC",
      st "fT" (.const (n - 1).toUInt64) (v "fs"),
      ld "fx" "fT" (.const (n + 1).toUInt64),
      st "fT" c.N (v "fx" + carryE (v "ft") (v "fC") (v "fs"))]),
    -- t < 2p: subtract p unless t < p
    "fB" ::= 0,
    forR "fj" 0 c.N (block [
      ld "ft" "fT" (v "fj"),
      ld "fx" "cP" (v "fj"),
      "fs" ::= v "ft" - v "fx",
      "fs2" ::= v "fs" - v "fB",
      st "fD" (v "fj") (v "fs2"),
      "fB" ::= borrowE (v "ft") (v "fx") (v "fs") ||| borrowE (v "fs") (v "fB") (v "fs2")]),
    ld "ft" "fT" c.N,
    "fm" ::= (0 : Exp) - (v "fB" &&& ((1 : Exp) ^^^ v "ft")),
    forR "fj" 0 c.N (block [
      ld "fx" "fT" (v "fj"),
      ld "fy" "fD" (v "fj"),
      st dst (v "fj") (select (v "fm") (v "fx") (v "fy"))])]

/-- `dst := a + b mod p`. -/
def fadd (c : FpCfg) (dst a b : Arr) : Stmt := block [
  "fC" ::= 0,
  forR "fj" 0 c.N (block [
    ld "fx" a (v "fj"),
    ld "fy" b (v "fj"),
    "fs" ::= v "fx" + v "fy",
    "fs2" ::= v "fs" + v "fC",
    st "fT" (v "fj") (v "fs2"),
    "fC" ::= carryE (v "fx") (v "fy") (v "fs") ||| carryE (v "fs") (v "fC") (v "fs2")]),
  "fB" ::= 0,
  forR "fj" 0 c.N (block [
    ld "ft" "fT" (v "fj"),
    ld "fx" "cP" (v "fj"),
    "fs" ::= v "ft" - v "fx",
    "fs2" ::= v "fs" - v "fB",
    st "fD" (v "fj") (v "fs2"),
    "fB" ::= borrowE (v "ft") (v "fx") (v "fs") ||| borrowE (v "fs") (v "fB") (v "fs2")]),
  -- keep a + b if it is below p: a borrow and no carry out
  "fm" ::= (0 : Exp) - (v "fB" &&& ((1 : Exp) ^^^ v "fC")),
  forR "fj" 0 c.N (block [
    ld "fx" "fT" (v "fj"),
    ld "fy" "fD" (v "fj"),
    st dst (v "fj") (select (v "fm") (v "fx") (v "fy"))])]

/-- `dst := a − b mod p`. -/
def fsub (c : FpCfg) (dst a b : Arr) : Stmt := block [
  "fB" ::= 0,
  forR "fj" 0 c.N (block [
    ld "fx" a (v "fj"),
    ld "fy" b (v "fj"),
    "fs" ::= v "fx" - v "fy",
    "fs2" ::= v "fs" - v "fB",
    st "fT" (v "fj") (v "fs2"),
    "fB" ::= borrowE (v "fx") (v "fy") (v "fs") ||| borrowE (v "fs") (v "fB") (v "fs2")]),
  -- add p back under the mask of the final borrow
  "fm" ::= (0 : Exp) - v "fB",
  "fC" ::= 0,
  forR "fj" 0 c.N (block [
    ld "ft" "fT" (v "fj"),
    ld "fx" "cP" (v "fj"),
    "fy" ::= v "fx" &&& v "fm",
    "fs" ::= v "ft" + v "fy",
    "fs2" ::= v "fs" + v "fC",
    st dst (v "fj") (v "fs2"),
    "fC" ::= carryE (v "ft") (v "fy") (v "fs") ||| carryE (v "fs") (v "fC") (v "fs2")])]

/-- `dst := src`. -/
def fcopy (c : FpCfg) (dst src : Arr) : Stmt :=
  forR "fj" 0 c.N (block [ld "fx" src (v "fj"), st dst (v "fj") (v "fx")])

/-- `dst := m = all ones ? a : b`, for a mask variable `m`. -/
def fsel (c : FpCfg) (m : Exp) (dst a b : Arr) : Stmt :=
  forR "fj" 0 c.N (block [
    ld "fx" a (v "fj"), ld "fy" b (v "fj"), st dst (v "fj") (select m (v "fx") (v "fy"))])

/-- Swap `a` and `b` when the mask `m` is all ones. -/
def fcswap (c : FpCfg) (m : Exp) (a b : Arr) : Stmt :=
  forR "fj" 0 c.N (block [
    ld "fx" a (v "fj"), ld "fy" b (v "fj"),
    "ft" ::= m &&& (v "fx" ^^^ v "fy"),
    st a (v "fj") (v "fx" ^^^ v "ft"), st b (v "fj") (v "fy" ^^^ v "ft")])

/-- `dst := 1` if `a = 0`, else `0` (a scalar variable). -/
def fisZero (c : FpCfg) (dst : Var) (a : Arr) : Stmt := block [
  "fC" ::= 0,
  forR "fj" 0 c.N (block [ld "fx" a (v "fj"), "fC" ::= v "fC" ||| v "fx"]),
  dst ::= isZero (v "fC")]

/-- `dst := 1` if `a = b`, else `0`. -/
def fisEq (c : FpCfg) (dst : Var) (a b : Arr) : Stmt := block [
  "fC" ::= 0,
  forR "fj" 0 c.N (block [ld "fx" a (v "fj"), ld "fy" b (v "fj"), "fC" ::= v "fC" ||| (v "fx" ^^^ v "fy")]),
  dst ::= isZero (v "fC")]

/-- `dst := a ^ e` for a public exponent `e < 2^(64 n)`, square and multiply over its bits, from
the top. The exponent is a constant of the program, which stores it in the public array `ex`. Temporaries: arrays `pwR`, `pwB`; public counters `pwk`, `pwbit`. -/
def fpow (c : FpCfg) (dst a : Arr) (e : Nat) (ex : Arr) (one : Arr) : Stmt :=
  let nb := Nat.log2 e + 1
  block [
    fset c ex e,
    fcopy c "pwB" a,
    fcopy c "pwR" one,
    forR "pwk" 0 (.const nb.toUInt64) (block [
      fmul c "pwR" "pwR" "pwR",
      "pwi" ::= .const (nb - 1).toUInt64 - v "pwk",
      ld "pwbit" ex (v "pwi" >>> 6),
      "pwbit" ::= (v "pwbit" >>> (v "pwi" &&& 63)) &&& 1,
      ifNZ (v "pwbit") (fmul c "pwR" "pwR" "pwB") .skip]),
    fcopy c dst "pwR"]

end KemImpl.CSIDH
