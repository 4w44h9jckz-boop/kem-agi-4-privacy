import KemImpl.McEliece.Decap

/-!
# Classic McEliece: sorting network and Beneš control bits in the constant-time language

`controlbits` of [spec] Figure 1 on a secret permutation. Its `composeinv(c, π)` (entry
`π[x]` of the result is `c[x]`) is a scatter through a secret index; here it is computed
without secret indices by sorting the words `π[x]·2^32 + c[x]` with a bitonic sorting network
(fixed compare-exchange pattern, branch-free compare-exchange) and keeping the low halves.

The recursion of Figure 1 is unrolled by depth instead of by call: at depth `d` the `2^d`
subproblems of size `2^(m−d)` sit in consecutive segments of one array of `q` cells and are
processed together, every loop running over the whole array. Subproblem `B` at depth `d`
writes its first-stage bits (`f`) to stage `d` and its last-stage bits (`l`) to stage
`2m − 2 − d`, at positions `2^d·j + B`; this is where the interleaving `z` of Figure 1 puts
them. Its two halves `M[2j + e]/2` become subproblems `B + e·2^d` at depth `d + 1`.

Inside a level, Figure 1 computes `cp, p, q = composeinv(c, q), composeinv(p, q),
composeinv(q, p)`; the first two sort on the same key `q` and are done by one sort of
`q·2^32 + p·2^16 + c`.
-/

namespace KemImpl.McEliece
open CT KemSpec.McEliece

/-- Sort every aligned segment of `2^lgn` cells of `A[0..N)` ascending (cell values below
`2^63`), with the bitonic network; `lgn` is a public variable set by the caller. Within a
segment, stage `s` merges blocks of `2^s` cells, in descending order when bit `s` of the
segment-local index is set (never at the last stage, `s = lgn`). -/
def sortSegs (A : Arr) (N : Nat) : Stmt := block [
  "nd1" ::= ((1 : Exp) <<< v "lgn") - 1,
  forR "s" 1 (v "lgn" + 1) (block [
    forR "rr" 0 (v "s") (block [
      "lj" ::= v "s" - 1 - v "rr",
      "jg" ::= (1 : Exp) <<< v "lj",
      forR "bk" 0 (cN N >>> (v "lj" + 1)) (block [
        "base" ::= v "bk" <<< (v "lj" + 1),
        "dir" ::= ((v "base" &&& v "nd1") >>> v "s") &&& 1,
        forR "o" 0 (v "jg") (block [
          ld "ta" A (v "base" + v "o"),
          ld "tb" A (v "base" + v "o" + v "jg"),
          "dd" ::= (v "ta" ^^^ v "tb") &&& ((0 : Exp) - (ltBit (v "tb") (v "ta") ^^^ v "dir")),
          st A (v "base" + v "o") (v "ta" ^^^ v "dd"),
          st A (v "base" + v "o" + v "jg") (v "tb" ^^^ v "dd")])])])])]

def lo32 : Exp := .const 0xFFFFFFFF

/-- `R := composeinv(C, K)` on every segment (`K` a permutation of each segment). -/
def composeinv (N : Nat) (R C K : Arr) : Stmt := block [
  forR "px" 0 (cN N) (block [
    ld "ta" K (v "px"), ld "tb" C (v "px"),
    st "W" (v "px") ((v "ta" <<< 32) ||| v "tb")]),
  sortSegs "W" N,
  forR "px" 0 (cN N) (block [ld "ta" "W" (v "px"), st R (v "px") (v "ta" &&& lo32)])]

/-- `(p, q) := (composeinv(p, q), composeinv(q, p))`. -/
def composePQ (N : Nat) : Stmt := block [
  forR "px" 0 (cN N) (block [
    ld "ta" "p" (v "px"), ld "tb" "q" (v "px"),
    st "W" (v "px") ((v "tb" <<< 32) ||| v "ta"),
    st "W2" (v "px") ((v "ta" <<< 32) ||| v "tb")]),
  sortSegs "W" N,
  sortSegs "W2" N,
  forR "px" 0 (cN N) (block [
    ld "ta" "W" (v "px"), st "p" (v "px") (v "ta" &&& lo32),
    ld "tb" "W2" (v "px"), st "q" (v "px") (v "tb" &&& lo32)])]

/-- `min(a, b)` for values below `2^63`. -/
def minE (a b : Exp) : Exp := select ((0 : Exp) - ltBit a b) a b

/-- `controlbits(π)` ([spec] Figure 1) for the permutation in array `pi` (`q` cells; it is
overwritten). The `(2m − 1)·2^(m−1)` control bits go to array `cb`, one bit per cell. -/
def controlBits (P : Params) : Stmt :=
  let m := P.m
  let N := P.q
  let half := N / 2
  block [
    forR "dep" 0 (cN (m - 1)) (block [
      "lgn" ::= cN m - v "dep",
      "nd1" ::= ((1 : Exp) <<< v "lgn") - 1,
      -- piinv = composeinv(range(n), pi)
      forR "px" 0 (cN N) (st "id" (v "px") (v "px" &&& v "nd1")),
      composeinv N "piinv" "id" "pi",
      -- p = [pi[x^1]], q = [pi[x]^1]
      forR "px" 0 (cN N) (block [
        ld "ta" "pi" (v "px" ^^^ 1), st "p" (v "px") (v "ta"),
        ld "tb" "pi" (v "px"), st "q" (v "px") (v "tb" ^^^ 1)]),
      composePQ N,
      -- c = [min(x, p[x])]
      forR "px" 0 (cN N) (block [
        ld "ta" "p" (v "px"), st "c" (v "px") (minE (v "px" &&& v "nd1") (v "ta"))]),
      composePQ N,
      -- for i in range(1, m − 1): cp, p, q = composeinv(c, q), composeinv(p, q), composeinv(q, p);
      -- c = min(c, cp)
      forR "it" 0 (v "lgn" - 2) (block [
        forR "px" 0 (cN N) (block [
          ld "ta" "q" (v "px"), ld "tb" "p" (v "px"), ld "tc" "c" (v "px"),
          st "W" (v "px") ((v "ta" <<< 32) ||| (v "tb" <<< 16) ||| v "tc"),
          st "W2" (v "px") ((v "tb" <<< 32) ||| v "ta")]),
        sortSegs "W" N,
        sortSegs "W2" N,
        forR "px" 0 (cN N) (block [
          ld "ta" "W" (v "px"), ld "tc" "c" (v "px"),
          st "c" (v "px") (minE (v "tc") (v "ta" &&& 0xFFFF)),
          st "p" (v "px") ((v "ta" >>> 16) &&& 0xFFFF),
          ld "tb" "W2" (v "px"), st "q" (v "px") (v "tb" &&& lo32)])]),
      -- f = [c[2j] mod 2]: stage dep; F = [x ^ f[x/2]]
      forR "px" 0 (cN N) (block [
        ld "ta" "c" ((v "px" >>> 1) <<< 1),
        st "F" (v "px") ((v "px" &&& v "nd1") ^^^ (v "ta" &&& 1))]),
      forR "px" 0 (cN half) (block [
        "xs" ::= (v "px" <<< 1) &&& v "nd1",
        ld "ta" "c" (v "px" <<< 1),
        st "cb" ((v "dep" <<< cN (m - 1)) + ((v "xs" >>> 1) <<< v "dep") + ((v "px" <<< 1) >>> v "lgn"))
          (v "ta" &&& 1)]),
      -- Fpi = composeinv(F, piinv)
      composeinv N "Fpi" "F" "piinv",
      -- l = [Fpi[2k] mod 2]: stage 2m − 2 − dep; L = [y ^ l[y/2]]
      forR "px" 0 (cN N) (block [
        ld "ta" "Fpi" ((v "px" >>> 1) <<< 1),
        st "Lp" (v "px") ((v "px" &&& v "nd1") ^^^ (v "ta" &&& 1))]),
      forR "px" 0 (cN half) (block [
        "xs" ::= (v "px" <<< 1) &&& v "nd1",
        ld "ta" "Fpi" (v "px" <<< 1),
        st "cb" (((cN (2 * m - 2) - v "dep") <<< cN (m - 1)) + ((v "xs" >>> 1) <<< v "dep") +
          ((v "px" <<< 1) >>> v "lgn")) (v "ta" &&& 1)]),
      -- M = composeinv(Fpi, L)
      composeinv N "M" "Fpi" "Lp",
      -- subproblems: M[2j + e]/2 becomes cell j of segment B + e·2^dep at depth dep + 1
      forR "px" 0 (cN N) (block [
        "xs" ::= v "px" &&& v "nd1",
        ld "ta" "M" (v "px"),
        st "pi" (((v "xs" &&& 1) <<< cN (m - 1)) + ((v "px" >>> v "lgn") <<< (v "lgn" - 1)) +
          (v "xs" >>> 1)) (v "ta" >>> 1)])]),
    -- depth m − 1, size 2: controlbits([a, b]) = [a], stage m − 1, position B
    forR "px" 0 (cN half) (block [
      ld "ta" "pi" (v "px" <<< 1),
      st "cb" (cN ((m - 1) * half) + v "px") (v "ta")])]

/-- The public loop counters and index variables of `sortSegs` and `controlBits`. -/
def cbCounters : List Var :=
  ["nd1", "s", "rr", "lj", "jg", "bk", "base", "dir", "o", "px", "xs", "dep", "lgn", "it"]

end KemImpl.McEliece
