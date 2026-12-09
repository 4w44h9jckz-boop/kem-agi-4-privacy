import KemImpl.McEliece.Decap

/-!
# Classic McEliece encapsulation in the constant-time language

[spec] Sections 5.4 (FixedWeight), 4.3 (Encode) and 5.5 (Encap). Inputs: the public key `pk`
(public, one byte per cell) and the random bytes `rnd` (secret): attempt `k` of FixedWeight
reads the `σ₁τ/8 = 2τ` bytes at offset `2τk`. Outputs `ct` and `ss`.

One FixedWeight attempt runs in constant time:
- the `τ` values `dⱼ` and whether each is below `n` are computed for all `j`;
- the first `t` values below `n` are selected without secret indices: output slot `ℓ` takes
  `dⱼ` under the mask "`dⱼ < n` and exactly `ℓ` earlier values were below `n`", for all
  `(j, ℓ)`;
- distinctness is checked on all `t(t − 1)/2` pairs.

The attempt's success bit is then published with `declassify` and decides whether to try
again. This is the only declassification. It is harmless: a failed attempt's random bytes are
discarded and the next attempt reads fresh ones, so the published bits (how many attempts
failed before the one that is used) are independent of the error vector that is kept, which
is a function of the last attempt's bytes alone. The reference implementation publishes more
(each comparison with `n` and each equality test).

`ConstantTime` would claim equal traces for every secret input; with the declassification the
statement is `ct_sound`'s: equal traces, or traces equal up to a published success bit that
differs.
-/

namespace KemImpl.McEliece
open CT KemSpec.McEliece

/-- One FixedWeight attempt ([spec] Section 5.4, steps 2–4) on `rnd` at offset `off` (a
public variable): the selected values in `a[0..t)` and the success bit in `ok`. -/
def fixedWeightAttempt (P : Params) : Stmt := block [
  forR "l" 0 (cN P.t) (st "a" (v "l") 0),
  "cnt" ::= 0,
  forR "j" 0 (cN P.tau) (block [
    -- Step 2: dⱼ from the first m bits of the 16-bit group j.
    ld "x" "rnd" (v "off" + (v "j" <<< 1)),
    ld "y" "rnd" (v "off" + (v "j" <<< 1) + 1),
    "dj" ::= (v "x" ||| (v "y" <<< 8)) &&& .const P.gfMask,
    -- Step 3: dⱼ goes to slot `cnt` if it is below n.
    "vd" ::= ltBit (v "dj") (cN P.n),
    forR "l" 0 (cN P.t) (block [
      ld "x" "a" (v "l"),
      st "a" (v "l") (v "x" ||| (v "dj" &&& ((0 : Exp) - (v "vd" &&& eqBit (v "cnt") (v "l")))))]),
    "cnt" ::= v "cnt" + v "vd"]),
  -- at least t values below n
  "ok" ::= (1 : Exp) - ltBit (v "cnt") (cN P.t),
  -- Step 4: all distinct
  forR "i" 0 (cN P.t) (block [
    ld "x" "a" (v "i"),
    forR "l" 0 (v "i") (block [
      ld "y" "a" (v "l"),
      "ok" ::= v "ok" &&& ((1 : Exp) - eqBit (v "x") (v "y"))])])]

/-- `Encap(T)` ([spec] Section 5.5). -/
def encap (P : Params) (fuel : Nat := 256) : Stmt :=
  let n8 := P.n / 8
  let c8 := P.mt / 8
  let k8 := P.k / 8
  block [
    -- Step 1: FixedWeight, retried until an attempt succeeds.
    "go" ::= 1,
    "off" ::= 0,
    .whl (v "go") fuel (block [
      fixedWeightAttempt P,
      .declassify "okp" (v "ok"),
      "go" ::= (1 : Exp) - v "okp",
      "off" ::= v "off" + cN (2 * P.tau)]),
    -- Step 5 of FixedWeight: e with e_{aₗ} = 1, as n/8 bytes.
    forR "i" 0 (cN n8) (st "e" (v "i") 0),
    forR "l" 0 (cN P.t) (block [
      ld "y" "a" (v "l"),
      "bt" ::= (1 : Exp) <<< (v "y" &&& 7),
      "y" ::= v "y" >>> 3,
      forR "i" 0 (cN n8) (block [
        ld "x" "e" (v "i"),
        st "e" (v "i") (v "x" ||| (v "bt" &&& ((0 : Exp) - eqBit (v "y") (v "i"))))])]),
    -- Step 2: C = (I_mt | T)·e: bit i is eᵢ + ⟨row i of T, (e_mt, …, e_{n−1})⟩.
    forR "i" 0 (cN c8) (st "ct" (v "i") 0),
    "ro" ::= 0,
    forR "i" 0 (cN P.mt) (block [
      "acc" ::= 0,
      forR "j" 0 (cN k8) (block [
        ld "x" "pk" (v "ro" + v "j"),
        ld "y" "e" (v "j" + cN c8),
        "acc" ::= v "acc" ^^^ (v "x" &&& v "y")]),
      "acc" ::= v "acc" ^^^ (v "acc" >>> 4),
      "acc" ::= v "acc" ^^^ (v "acc" >>> 2),
      "acc" ::= v "acc" ^^^ (v "acc" >>> 1),
      ld "x" "e" (v "i" >>> 3),
      "acc" ::= (v "acc" ^^^ (v "x" >>> (v "i" &&& 7))) &&& 1,
      ld "y" "ct" (v "i" >>> 3),
      st "ct" (v "i" >>> 3) (v "y" ||| (v "acc" <<< (v "i" &&& 7))),
      "ro" ::= v "ro" + cN k8]),
    -- Step 3: K = H(1, e, C).
    st "hin" 0 1,
    forR "i" 0 (cN n8) (block [ld "x" "e" (v "i"), st "hin" (v "i" + 1) (v "x")]),
    forR "i" 0 (cN c8) (block [ld "x" "ct" (v "i"), st "hin" (v "i" + cN (1 + n8)) (v "x")]),
    KemImpl.Keccak.shake256 "h_" "hin" 0 (1 + n8 + c8) "ss" 0 32]

/-- Encapsulation: the public key is public; the random bytes and everything computed from
them are secret except the declassified success bit of each FixedWeight attempt (`okp`), and
what follows from it (`go`, the attempt counter `off`). -/
def encapPolicy : Policy := ⟨["l", "off", "go", "okp", "ro"] ++ counters, ["pk"]⟩

end KemImpl.McEliece
