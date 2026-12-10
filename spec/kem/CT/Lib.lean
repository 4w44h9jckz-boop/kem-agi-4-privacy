import CT.Check
import Std.Tactic.BVDecide

/-!
# Constant-time building blocks

Branch-free comparisons and selection, written as `Exp` and `Stmt` builders, with proofs of
what they compute. Programs use these instead of branching on secrets.

Proofs about 64-bit bit tricks use `bv_decide`, whose certificate check runs compiled code: each
such proof adds an axiom, `<lemma>._native.bv_decide.ax_…`, stating that the compiled checker
accepted its certificate (listed by `#print axioms`; `Checks/Axioms.lean` allows these lemmas and
no others). The checker's soundness (`ct_sound`) does not use them.
-/

namespace CT

/-- 1 if `e = 0`, else 0, without a branch. -/
def isZero (e : Exp) : Exp := (1 : Exp) - ((e ||| ((0 : Exp) - e)) >>> 63)

/-- 1 if `a = b`, else 0. -/
def eqBit (a b : Exp) : Exp := isZero (a ^^^ b)

/-- All ones if `a = b`, else 0. -/
def eqMask (a b : Exp) : Exp := (0 : Exp) - eqBit a b

/-- 1 if `a < b`, for `a, b < 2^63`. -/
def ltBit (a b : Exp) : Exp := (a - b) >>> 63

/-- `a` where `m` is all ones, `b` where `m` is zero. -/
def select (m a b : Exp) : Exp := b ^^^ (m &&& (a ^^^ b))

theorem eval_isZero (σ : State) (e : Exp) :
    eval σ (isZero e) = if eval σ e = 0 then 1 else 0 := by
  simp only [isZero, Exp.sub_def, Exp.or_def, Exp.shr_def, Exp.ofNat_def, eval, BinOp.apply]
  generalize eval σ e = w
  split
  · subst_vars; decide
  · rename_i h
    have : (w ||| (0 - w)) >>> 63 = 1 := by bv_decide
    rw [this]; decide

theorem eval_select_ones (σ : State) (m a b : Exp) (hm : eval σ m = 0xFFFFFFFFFFFFFFFF) :
    eval σ (select m a b) = eval σ a := by
  simp only [select, Exp.xor_def, Exp.and_def, eval, BinOp.apply, hm]
  generalize eval σ a = x; generalize eval σ b = y
  bv_decide

theorem eval_select_zero (σ : State) (m a b : Exp) (hm : eval σ m = 0) :
    eval σ (select m a b) = eval σ b := by
  simp only [select, Exp.xor_def, Exp.and_def, eval, BinOp.apply, hm]
  generalize eval σ a = x; generalize eval σ b = y
  bv_decide

/-- `dst := (a[0..n) = b[0..n)) ? 1 : 0`, reading both arrays in full whatever their contents.
Temporaries are named with the prefix `pfx`. -/
def memEq (pfx : String) (dst : Var) (a b : Arr) (n : Nat) : Stmt := block [
  (pfx ++ "acc") ::= 0,
  forR (pfx ++ "i") 0 (.const n.toUInt64) (block [
    ld (pfx ++ "x") a (v (pfx ++ "i")),
    ld (pfx ++ "y") b (v (pfx ++ "i")),
    (pfx ++ "acc") ::= v (pfx ++ "acc") ||| (v (pfx ++ "x") ^^^ v (pfx ++ "y"))]),
  dst ::= isZero (v (pfx ++ "acc"))]

/-- `dst[0..n) := c ? src[0..n) : dst[0..n)` for `c ∈ {0, 1}`, touching every cell either way. -/
def cmovArr (pfx : String) (c : Exp) (dst src : Arr) (n : Nat) : Stmt := block [
  (pfx ++ "m") ::= (0 : Exp) - c,
  forR (pfx ++ "i") 0 (.const n.toUInt64) (block [
    ld (pfx ++ "x") dst (v (pfx ++ "i")),
    ld (pfx ++ "y") src (v (pfx ++ "i")),
    st dst (v (pfx ++ "i")) (select (v (pfx ++ "m")) (v (pfx ++ "y")) (v (pfx ++ "x")))])]

/-- `dst[0..n) := src[0..n)` -/
def copyArr (pfx : String) (dst src : Arr) (n : Nat) (dstOff srcOff : Nat := 0) : Stmt :=
  forR (pfx ++ "i") 0 (.const n.toUInt64) (block [
    ld (pfx ++ "x") src (v (pfx ++ "i") + .const srcOff.toUInt64),
    st dst (v (pfx ++ "i") + .const dstOff.toUInt64) (v (pfx ++ "x"))])

/-! ## Example: KyberSlash

ML-KEM's Compress₁ rounds `2x/q`. The reference code once divided by `q`, and division takes
time that depends on the dividend on many CPUs (KyberSlash). The checker rejects that version
and accepts the multiply-and-shift version that replaced it; the two agree on every input
below `q`. -/

def kyberslashDiv : Stmt := "r" ::= ((v "a" <<< 1) + 1664) / 3329 &&& 1
def kyberslashMul : Stmt := "r" ::= ((((v "a" <<< 1) + 1665) * 80635) >>> 28) &&& 1

/-- `a` is a secret coefficient; `r` is secret too. -/
def kyberslashPolicy : Policy := ⟨[], []⟩

example : check .std kyberslashPolicy kyberslashDiv = false := by decide
example : check .std kyberslashPolicy kyberslashMul = true := by decide
/-- On a core with a variable-time multiplier, the fix is not constant time either. -/
example : check .mulVar kyberslashPolicy kyberslashMul = false := by decide

theorem kyberslash_fix_correct (σ : State) (h : σ.get "a" < 3329) :
    eval σ (((v "a" <<< 1) + 1664) / 3329 &&& 1) =
      eval σ ((((v "a" <<< 1) + 1665) * 80635) >>> 28 &&& 1) := by
  simp only [Exp.div_def, Exp.and_def, Exp.add_def, Exp.mul_def, Exp.shl_def, Exp.shr_def, Exp.ofNat_def, v_def, eval, BinOp.apply]
  show ((σ.get "a" <<< (1 : UInt64)) + 1664) / 3329 &&& 1 =
    (((σ.get "a" <<< (1 : UInt64)) + 1665) * 80635) >>> (28 : UInt64) &&& 1
  generalize σ.get "a" = a at *
  bv_decide

theorem kyberslashMul_ct : ConstantTime .std kyberslashPolicy kyberslashMul :=
  .of_check (by decide) (by decide)

end CT
