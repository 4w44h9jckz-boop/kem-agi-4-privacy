import CT.Lib

/-!
# Building blocks shared by the NTRU and NTRU Prime implementations

Branch-free modular reduction by a constant (Barrett, no division instruction), division with
remainder by a constant, a compare-exchange and the bitonic sorting network built on it, and
schoolbook polynomial products. Coefficients are 64-bit words; signed values are two's
complement, so sums and products of small signed values wrap correctly.

Every builder takes a prefix `pfx` for its temporaries. Indices are always public expressions:
loop counters, constants, and the sorting network's index variables, which depend only on the
counters.
-/

namespace KemImpl.NTRUCommon
open CT

/-- The loop counters of a program, which a policy makes public. -/
def loopVars : Stmt → List Var
  | .seq s t => loopVars s ++ loopVars t
  | .ite _ s t => loopVars s ++ loopVars t
  | .loop i _ _ b => i :: loopVars b
  | .whl _ _ b => loopVars b
  | _ => []

def dedup : List Var → List Var
  | [] => []
  | x :: xs => let r := dedup xs; if r.contains x then r else x :: r

/-- All ones if the signed value `e` is negative, else zero. -/
def negMask (e : Exp) : Exp := sar e 63

/-- All ones if `e ≠ 0`, else zero. -/
def nonzeroMask (e : Exp) : Exp := isZero e - 1

/-- `⌊2^32 / m⌋`, the Barrett constant for `m`. -/
def barrettM (m : Nat) : UInt64 := (2 ^ 32 / m).toUInt64

/-- `dst := x mod m`, for `0 ≤ x < 2^32` and `2 ≤ m < 2^31`. The estimate `⌊x ⌊2^32/m⌋ / 2^32⌋`
is the quotient or one less, so one masked subtraction finishes the reduction. -/
def modC (pfx : String) (dst : Var) (m : Nat) (x : Exp) : Stmt :=
  let u := pfx ++ "u"; let r := pfx ++ "r"
  block [
    u ::= x,
    r ::= v u - ((v u * .const (barrettM m)) >>> 32) * .const m.toUInt64 - .const m.toUInt64,
    dst ::= v r + (Exp.const m.toUInt64 &&& negMask (v r))]

/-- `qd := ⌊x / m⌋; rd := x mod m`, for `0 ≤ x < 2^32` and `2 ≤ m < 2^31`. -/
def divmodC (pfx : String) (qd rd : Var) (m : Nat) (x : Exp) : Stmt :=
  let u := pfx ++ "u"; let t := pfx ++ "t"; let r := pfx ++ "r"; let k := pfx ++ "k"
  block [
    u ::= x,
    t ::= (v u * .const (barrettM m)) >>> 32,
    r ::= v u - v t * .const m.toUInt64 - .const m.toUInt64,
    k ::= negMask (v r),
    rd ::= v r + (Exp.const m.toUInt64 &&& v k),
    qd ::= v t + 1 + v k]

/-- `dst := x mods m`, the representative in `{-(m-1)/2, …, (m-1)/2}` (odd `m`), for a signed
`x` with `|x| < 2^26`: add a multiple of `m` that makes it non-negative, reduce, recentre. -/
def freeze (pfx : String) (dst : Var) (m : Nat) (x : Exp) : Stmt :=
  let bias := m * (2 ^ 26 / m + 1) + m / 2
  block [modC pfx dst m (x + .const bias.toUInt64), dst ::= v dst - .const (m / 2).toUInt64]

/-! ## Sorting -/

/-- Compare-exchange of `a[lo]` and `a[hi]` (values below `2^62`): ascending when `dir = 0`,
descending when `dir` is all ones. Only data moves; the indices are public. -/
def cswap (pfx : String) (a : Arr) (lo hi dir : Exp) : Stmt :=
  let x := pfx ++ "x"; let y := pfx ++ "y"; let d := pfx ++ "d"
  block [
    ld x a lo, ld y a hi,
    d ::= (v x ^^^ v y) &&& (negMask (v y - v x) ^^^ dir),
    st a lo (v x ^^^ v d),
    st a hi (v y ^^^ v d)]

def log2Ceil (n : Nat) : Nat := Id.run do
  let mut k := 0
  for _ in [0:64] do
    if 2 ^ k < n then k := k + 1
  return k

/-- Sort `a[0 .. n)` ascending (values below `2^32`) with Batcher's bitonic network on
`N = 2^⌈log2 n⌉` cells, the extra cells holding `2^32` so they end up last. Stage `(e, t)`
compares the cells `lo` and `lo + 2^s` (`s = e - 1 - t`) for every `lo` with bit `s` clear,
descending where bit `e` of `lo` is set. The network depends only on `n`. -/
def sort (pfx : String) (a : Arr) (n : Nat) : Stmt :=
  let lg := log2Ceil n
  let N := 2 ^ lg
  let e := pfx ++ "e"; let t := pfx ++ "t"; let i := pfx ++ "i"
  let s := pfx ++ "s"; let lo := pfx ++ "lo"; let dir := pfx ++ "dir"
  block [
    forR i (.const n.toUInt64) (.const N.toUInt64) (st a (v i) 0x100000000),
    forR e 1 (.const (lg + 1).toUInt64) (forR t 0 (v e) (forR i 0 (.const (N / 2).toUInt64) (block [
      s ::= v e - 1 - v t,
      lo ::= ((v i >>> v s) <<< (v s + 1)) ||| (v i &&& ((1 <<< v s) - 1)),
      dir ::= (0 : Exp) - ((v lo >>> v e) &&& 1),
      cswap pfx a (v lo) (v lo + (1 <<< v s)) (v dir)])))]

/-- The sorting network's public index variables (besides its loop counters). -/
def sortPub (pfx : String) : List Var := [pfx ++ "s", pfx ++ "lo", pfx ++ "dir"]

/-! ## Polynomial products -/

/-- `c[0 .. 2n-1) := a[0 .. n) · b[0 .. n)` in `Z[x]` (two's complement words, no reduction). -/
def mulFull (pfx : String) (c a b : Arr) (n : Nat) : Stmt :=
  let i := pfx ++ "i"; let j := pfx ++ "j"
  block [
    forR i 0 (.const (2 * n - 1).toUInt64) (st c (v i) 0),
    forR i 0 (.const n.toUInt64) (block [
      ld (pfx ++ "a") a (v i),
      forR j 0 (.const n.toUInt64) (block [
        ld (pfx ++ "b") b (v j),
        ld (pfx ++ "c") c (v i + v j),
        st c (v i + v j) (v (pfx ++ "c") + v (pfx ++ "a") * v (pfx ++ "b"))])])]

end KemImpl.NTRUCommon
