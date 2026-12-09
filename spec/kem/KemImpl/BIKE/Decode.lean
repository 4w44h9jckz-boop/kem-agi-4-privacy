import KemImpl.BIKE.Ring

/-!
# The BGF decoder (§2.3, Algorithm 1) in the constant-time language

The decoder runs its `NbIter = 5` iterations whatever the input; the first iteration also runs
the two masked iterations. Every step reads the whole syndrome and writes the whole error
vector.

* **Counters.** For block `b`, `ctr(j) = Σ_{k ∈ supp h_b} s_{(j+k) mod r}`: the syndrome rotated
  by each of the `d` secret positions (`rotate`) is added into bit-sliced counters (slice `l`
  holds bit `l` of every counter). The `k`-th addition touches only the
  slices a counter `≤ k + 1` can reach; that number depends on the loop counter only.
* **Threshold.** `⌊(a·S + b) / 10^8⌋` is `mulhi(a·S + b, M) >> 26` with
  `M = ⌈2^90 / 10^8⌉`, exact for every 64-bit argument; `max` with the minimum is a masked
  select. `S` is a branch-free popcount.
* **Comparisons.** `ctr ≥ T` and `ctr ≥ T - τ` are computed slice by slice from the top bit,
  with masks, for 64 positions at a time.
* **Syndrome.** `s + eHᵀ = (c0 + e0)·h0 + e1·h1`, two sparse products with the secret positions.
* **Failure.** After the last iteration, `e` is cleared unless the syndrome is zero
  (Algorithm 1, lines 8–11, with Decaps' convention `⊥ = (0, 0)`).
-/

namespace KemImpl.BIKE
open CT
open KemSpec.BIKE (Params)

/-- Counter slices: counters reach `d`, thresholds stay below `2^(bitLen d + 1)`. -/
def slices (p : Params) : Nat := bitLen p.d + 1

/-- `⌈2^90 / 10^8⌉`. -/
def thrMul : UInt64 := 12379400392853802749

/-- Arrays of the decoder, named from `pfx`. -/
structure DecArrs where
  /-- the `2d` secret positions, `h0`'s then `h1`'s -/
  W : Arr
  /-- `c0`, `n` words -/
  C0 : Arr
  /-- the error, `2n` words (`e0` then `e1`) -/
  E : Arr

/-- Popcount of a word in variable `x` (SWAR, no multiplication), result in `dst`. -/
def popcount (pfx : String) (x dst : Var) : Stmt := block [
  (pfx ++ "p") ::= v x - ((v x >>> 1) &&& (.const 0x5555555555555555 : Exp)),
  (pfx ++ "p") ::= (v (pfx ++ "p") &&& (.const 0x3333333333333333 : Exp)) + ((v (pfx ++ "p") >>> 2) &&& (.const 0x3333333333333333 : Exp)),
  (pfx ++ "p") ::= (v (pfx ++ "p") + (v (pfx ++ "p") >>> 4)) &&& (.const 0x0F0F0F0F0F0F0F0F : Exp),
  (pfx ++ "p") ::= v (pfx ++ "p") + (v (pfx ++ "p") >>> 8),
  (pfx ++ "p") ::= v (pfx ++ "p") + (v (pfx ++ "p") >>> 16),
  (pfx ++ "p") ::= v (pfx ++ "p") + (v (pfx ++ "p") >>> 32),
  dst ::= v (pfx ++ "p") &&& (.const 0x7F : Exp)]

/-- `thr := max(⌊(thrA·wt + thrB) / 10^8⌋, thrMin)` (§2.6), for the weight in `wt`
(`thresholdOf_eq` proves it equals the specification's `threshold`). -/
def thresholdOf (p : Params) (wt thr : Var) : Stmt := block [
  thr ::= mulhi (c p.thrA * v wt + c p.thrB) (.const thrMul) >>> 26,
  thr ::= select ((0 : Exp) - ltBit (v thr) (c p.thrMin)) (c p.thrMin) (v thr)]

/-- `thr := threshold(|S|)` (§2.6). -/
def threshold (pfx : String) (p : Params) (S : Arr) (thr : Var) : Stmt :=
  let wt := pfx ++ "wt"
  block [
    wt ::= 0,
    forR (pfx ++ "w") 0 (c (nW p)) (block [
      ld (pfx ++ "x") S (v (pfx ++ "w")),
      popcount pfx (pfx ++ "x") (pfx ++ "cnt"),
      wt ::= v wt + v (pfx ++ "cnt")]),
    thresholdOf p wt thr]

/-- `S := s + eHᵀ = (c0 + e0)·h0 + e1·h1`. -/
def syndrome (pfx : String) (p : Params) (a : DecArrs) (S : Arr) : Stmt :=
  let n := nW p
  let b := pfx ++ "b"
  let X := pfx ++ "X"
  block [
    zeroArr pfx S n,
    forR b 0 2 (block [
      -- X := e_b, plus c0 for b = 0
      forR (pfx ++ "w") 0 (c n) (block [
        ld (pfx ++ "e") a.E (v b * c n + v (pfx ++ "w")),
        ld (pfx ++ "c") a.C0 (v (pfx ++ "w")),
        st X (v (pfx ++ "w")) (v (pfx ++ "e") ^^^ (v (pfx ++ "c") &&& ((0 : Exp) - isZero (v b))))]),
      sparseMul (pfx ++ "m") p S 0 a.W (v b * c p.d) p.d X 0 (pfx ++ "D") (pfx ++ "T")])]

/-- One step of the decoder on both blocks, with the syndrome `S`:
`mode = 0` is BFIter (threshold `T1`, gray threshold `T2 = T1 - τ`; records the black and gray
masks in `MSK`), `mode = 1, 2` is BFMaskedIter with the black or gray mask and threshold `T1`. -/
def step (pfx : String) (p : Params) (a : DecArrs) (S : Arr) (mode : Var) (T1 T2 : Var) : Stmt :=
  let n := nW p
  let ns := slices p
  let D := pfx ++ "D"
  let UPC := pfx ++ "UPC"
  let MSK := pfx ++ "MSK"
  let b := pfx ++ "b"
  let k := pfx ++ "k"
  let w := pfx ++ "w"
  let nsl := pub (pfx ++ "nsl")
  -- the number of slices the (k+1)-th addition can reach: bitLen (k + 1)
  let nslE : Exp := (List.range ns).foldl
    (fun e j => e + ((1 : Exp) - isZero ((v k + 1) >>> c j))) (0 : Exp)
  let sl := fun (l : Exp) => l * c n + v w
  block [
    dup (pfx ++ "d") p D S,
    forR b 0 2 (block [
      zeroArr (pfx ++ "z") UPC (ns * n),
      forR k 0 (c p.d) (block [
        nsl ::= nslE,
        ld (pfx ++ "q") a.W (v b * c p.d + v k),
        -- rotating right by the position: bit j becomes s_{(j + pos) mod r}
        rotate (pfx ++ "r") p (pfx ++ "T") D (pfx ++ "q") fun ww x => block [
          forR (pfx ++ "l") 0 (v nsl) (block [
            ld (pfx ++ "u") UPC (v (pfx ++ "l") * c n + ww),
            st UPC (v (pfx ++ "l") * c n + ww) (v (pfx ++ "u") ^^^ v x),
            x ::= v (pfx ++ "u") &&& v x])]]),
      -- compare every counter with T1 and T2, from the top slice down
      forR w 0 (c n) (block [
        (pfx ++ "gt1") ::= 0, (pfx ++ "eq1") ::= .const 0xFFFFFFFFFFFFFFFF,
        (pfx ++ "gt2") ::= 0, (pfx ++ "eq2") ::= .const 0xFFFFFFFFFFFFFFFF,
        forR (pfx ++ "l") 0 (c ns) (block [
          ld (pfx ++ "u") UPC (sl (c (ns - 1) - v (pfx ++ "l"))),
          (pfx ++ "t1") ::= (0 : Exp) - ((v T1 >>> (c (ns - 1) - v (pfx ++ "l"))) &&& 1),
          (pfx ++ "t2") ::= (0 : Exp) - ((v T2 >>> (c (ns - 1) - v (pfx ++ "l"))) &&& 1),
          (pfx ++ "gt1") ::= v (pfx ++ "gt1") ||| (v (pfx ++ "eq1") &&& v (pfx ++ "u") &&& ~~~(v (pfx ++ "t1"))),
          (pfx ++ "eq1") ::= v (pfx ++ "eq1") &&& ~~~(v (pfx ++ "u") ^^^ v (pfx ++ "t1")),
          (pfx ++ "gt2") ::= v (pfx ++ "gt2") ||| (v (pfx ++ "eq2") &&& v (pfx ++ "u") &&& ~~~(v (pfx ++ "t2"))),
          (pfx ++ "eq2") ::= v (pfx ++ "eq2") &&& ~~~(v (pfx ++ "u") ^^^ v (pfx ++ "t2"))]),
        -- positions from r on (last word) are not counters
        (pfx ++ "lm") ::= select (eqMask (v w) (c (n - 1))) (.const (lastMask p)) (.const 0xFFFFFFFFFFFFFFFF),
        (pfx ++ "ge1") ::= (v (pfx ++ "gt1") ||| v (pfx ++ "eq1")) &&& v (pfx ++ "lm"),
        (pfx ++ "ge2") ::= (v (pfx ++ "gt2") ||| v (pfx ++ "eq2")) &&& v (pfx ++ "lm"),
        ld (pfx ++ "e") a.E (v b * c n + v w),
        ifNZ (v mode)
          (block [
            ld (pfx ++ "mk") MSK ((v mode - 1) * c (2 * n) + v b * c n + v w),
            st a.E (v b * c n + v w) (v (pfx ++ "e") ^^^ (v (pfx ++ "mk") &&& v (pfx ++ "ge1")))])
          (block [
            st a.E (v b * c n + v w) (v (pfx ++ "e") ^^^ v (pfx ++ "ge1")),
            st MSK (v b * c n + v w) (v (pfx ++ "ge1")),
            st MSK (c (2 * n) + v b * c n + v w) (v (pfx ++ "ge2") &&& ~~~(v (pfx ++ "ge1")))])])])]

/-- Algorithm 1. Reads `a.W` (positions) and `a.C0`; writes the error to `a.E`, or zero if the
final syndrome is not zero. -/
def decoder (pfx : String) (p : Params) (a : DecArrs) : Stmt :=
  let n := nW p
  let S := pfx ++ "S"
  let it := pfx ++ "it"
  let mode := pfx ++ "mode"
  let T1 := pfx ++ "T1"
  let T2 := pfx ++ "T2"
  block [
    zeroArr pfx a.E (2 * n),
    syndrome (pfx ++ "s") p a S,
    forR it 0 (c p.nbIter) (block [
      -- iteration 1 runs BFIter and the two masked iterations, the others BFIter only
      forR mode 0 ((1 : Exp) + ((2 : Exp) * isZero (v it))) (block [
        ifNZ (v mode)
          (block [T1 ::= c ((p.d + 1) / 2 + 1), T2 ::= v T1])
          (block [threshold (pfx ++ "h") p S T1, T2 ::= v T1 - c p.tau]),
        step (pfx ++ "f") p a S mode T1 T2,
        syndrome (pfx ++ "s") p a S])]),
    -- lines 8–11: keep e only if s + eHᵀ = 0
    (pfx ++ "acc") ::= 0,
    forR (pfx ++ "w") 0 (c n) (block [
      ld (pfx ++ "x") S (v (pfx ++ "w")),
      (pfx ++ "acc") ::= v (pfx ++ "acc") ||| v (pfx ++ "x")]),
    (pfx ++ "ok") ::= (0 : Exp) - isZero (v (pfx ++ "acc")),
    forR (pfx ++ "w") 0 (c (2 * n)) (block [
      ld (pfx ++ "x") a.E (v (pfx ++ "w")),
      st a.E (v (pfx ++ "w")) (v (pfx ++ "x") &&& v (pfx ++ "ok"))])]

/-- The public scalars of `decoder` besides loop counters. -/
def decoderPubVars (pfx : String) : List Var := [pub (pfx ++ "f" ++ "nsl")]

end KemImpl.BIKE
