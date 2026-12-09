import KemImpl.Keccak
import KemImpl.McEliece.GF
import KemSpec.McEliece

/-!
# Classic McEliece decapsulation in the constant-time language

[spec] Section 5.6 with the decoder of Section 4.4 (see `KemSpec.McEliece.decode`). Every
loop runs a fixed number of times and every array index is a loop counter or a function of
loop counters; secret values (the private key, the support, the syndromes, the error locator,
the error vector, the decoding result) only flow through arithmetic and masks.

- The support `α'ᵢ = bitrev(π(i))`: the Beneš network of the stored control bits is applied
  to the identity, stage by stage, with conditional swaps on masks.
- `1/g(α'ᵢ)²` for every `i`: Horner's rule and the inverse `x^(q−2)`.
- The syndrome of `v = (C, 0, …, 0)`: for every `i < mt`, `2t` multiply-accumulates.
- Berlekamp–Massey with exactly `2t` iterations; the shift of `B` by `x^sh` is kept explicit
  (`B` is multiplied by `x` every iteration) so that no index depends on secrets.
- Roots: the locator is evaluated at every `α'ᵢ`; `eᵢ = [value = 0]`. The syndrome of `e` is
  accumulated in the same loop.
- `b = [wt(e) = t ∧ S(e) = S(v)]` selects between `e` and `s` with a mask.

Byte strings live in arrays, one byte per cell (inputs `sk`, `ct`; output `ss`).
-/

namespace KemImpl.McEliece
open CT KemSpec.McEliece

/-- A constant. -/
def cN (n : Nat) : Exp := .const n.toUInt64

/-- Offsets in the private key ([spec] Section 6.2, "Private keys"). -/
def cLen (P : Params) : Nat := if P.mu = 0 && P.nu = 0 then 8 else (P.nu + 7) / 8
def gOff (P : Params) : Nat := 32 + cLen P
def cbOff (P : Params) : Nat := gOff P + 2 * P.t
def cbLen (P : Params) : Nat := (2 * P.m - 1) * 2 ^ (P.m - 4)
def sOff (P : Params) : Nat := cbOff P + cbLen P

/-- `g` (monic, `t + 1` coefficients) into array `g` from the private key `sk`. -/
def loadG (P : Params) (sk : Arr) : Stmt := block [
  forR "i" 0 (cN P.t) (block [
    ld "x" sk (cN (gOff P) + (v "i" <<< 1)),
    ld "y" sk (cN (gOff P) + (v "i" <<< 1) + 1),
    st "g" (v "i") ((v "x" ||| (v "y" <<< 8)) &&& .const P.gfMask)]),
  st "g" (cN P.t) 1]

/-- One stage of the in-place Beneš network ([spec] Section 6.2) on array `Pm`, swap distance
`gap = 2^lg` (`lg` already set), with control bits read from `cb` at bit offset
`st·2^(m−1)` (`st` the stage counter). -/
def benesStage (P : Params) (cb : Arr) (cbOffB : Nat) (Pm : Arr) : Stmt := block [
  "gap" ::= (1 : Exp) <<< v "lg",
  forR "j" 0 (cN (P.q / 2)) (block [
    "bi" ::= (v "st" <<< cN (P.m - 1)) + v "j",
    ld "x" cb (cN cbOffB + (v "bi" >>> 3)),
    "c" ::= (v "x" >>> (v "bi" &&& 7)) &&& 1,
    "pos" ::= (v "j" &&& (v "gap" - 1)) + ((v "j" >>> v "lg") <<< (v "lg" + 1)),
    ld "a" Pm (v "pos"),
    ld "b" Pm (v "pos" + v "gap"),
    "dd" ::= (v "a" ^^^ v "b") &&& ((0 : Exp) - v "c"),
    st Pm (v "pos") (v "a" ^^^ v "dd"),
    st Pm (v "pos" + v "gap") (v "b" ^^^ v "dd")])]

/-- `π = permutation(c)` ([spec] Figure 1) for the control bits at byte offset `cbOffB` of
`cb`, then the support `L[i] = bitrev(π(i))` for `i < n`. -/
def support (P : Params) (cb : Arr) (cbOffB : Nat) : Stmt := block [
  forR "i" 0 (cN P.q) (st "P" (v "i") (v "i")),
  forR "st" 0 (cN P.m) (block ["lg" ::= v "st", benesStage P cb cbOffB "P"]),
  forR "st" (cN P.m) (cN (2 * P.m - 1)) (block ["lg" ::= cN (2 * P.m - 2) - v "st", benesStage P cb cbOffB "P"]),
  forR "i" 0 (cN P.n) (block [ld "x" "P" (v "i"), st "L" (v "i") (bitrevE P.m (v "x"))])]

/-- `gi[i] = 1/g(L[i])²` for `i < n`. -/
def gInvSq (P : Params) : Stmt :=
  forR "i" 0 (cN P.n) (block [
    ld "a" "L" (v "i"),
    hornerS P "m" "k" "u" "g" P.t (v "a"),
    gfMulS P "m" "u" (v "u") (v "u"),
    gfInvS P "v" "u" (v "u"),
    st "gi" (v "i") (v "u")])

/-- `S[j] ^= u·a^j` for `j < 2t` (`u` is overwritten). -/
def accumulate (P : Params) (S : Arr) : Stmt :=
  forR "j" 0 (cN (2 * P.t)) (block [
    ld "x" S (v "j"),
    st S (v "j") (v "x" ^^^ v "u"),
    gfMulS P "m" "u" (v "u") (v "a")])

/-- The Berlekamp–Massey algorithm on `s[0..2t)` ([spec] Section 4.4 and
`KemSpec.McEliece.berlekampMassey`): `C` gets the connection polynomial (`2t + 1` cells). -/
def bm (P : Params) : Stmt :=
  let N := 2 * P.t
  block [
    forR "i" 0 (cN (N + 1)) (block [st "C" (v "i") 0, st "B" (v "i") 0]),
    st "C" 0 1,
    st "B" 1 1,
    "len" ::= 0,
    "bb" ::= 1,
    forR "r" 0 (cN N) (block [
      -- discrepancy d = Σ_{i ≤ r} C[i]·s[r − i]
      "d" ::= 0,
      forR "i" 0 (v "r" + 1) (block [
        ld "x" "C" (v "i"),
        ld "y" "s" (v "r" - v "i"),
        gfMulS P "m" "x" (v "x") (v "y"),
        "d" ::= v "d" ^^^ v "x"]),
      -- length change iff d ≠ 0 and 2L ≤ r
      "cm" ::= (0 : Exp) - (((1 : Exp) - isZero (v "d")) &&& ((1 : Exp) - ltBit (v "r") (v "len" <<< 1))),
      gfInvS P "v" "f" (v "bb"),
      gfMulS P "m" "f" (v "f") (v "d"),
      forR "i" 0 (cN (N + 1)) (block [
        ld "x" "C" (v "i"),
        st "T" (v "i") (v "x"),
        ld "y" "B" (v "i"),
        gfMulS P "m" "y" (v "y") (v "f"),
        st "C" (v "i") (v "x" ^^^ v "y")]),
      "len" ::= select (v "cm") (v "r" + 1 - v "len") (v "len"),
      "bb" ::= select (v "cm") (v "d") (v "bb"),
      -- B ← x·(length change ? T : B)
      forR "i" 0 (cN N) (block [
        ld "x" "T" (cN (N - 1) - v "i"),
        ld "y" "B" (cN (N - 1) - v "i"),
        st "B" (cN N - v "i") (select (v "cm") (v "x") (v "y"))]),
      st "B" 0 0])]

/-- `Decap(C, sk)` ([spec] Section 5.6): inputs `ct` (`mt/8` bytes) and `sk`; output `ss`. -/
def decap (P : Params) : Stmt :=
  let t := P.t
  let N := 2 * t
  let n8 := P.n / 8
  let c8 := P.mt / 8
  block [
    -- Step 2: g and the support from the private key.
    loadG P "sk",
    support P "sk" (cbOff P),
    gInvSq P,
    -- Decode, step 2: the syndrome of v = (C, 0, …, 0).
    forR "j" 0 (cN N) (block [st "s" (v "j") 0, st "s2" (v "j") 0]),
    forR "i" 0 (cN P.mt) (block [
      ld "x" "ct" (v "i" >>> 3),
      "c" ::= (v "x" >>> (v "i" &&& 7)) &&& 1,
      ld "a" "L" (v "i"),
      ld "u" "gi" (v "i"),
      "u" ::= v "u" &&& ((0 : Exp) - v "c"),
      accumulate P "s"]),
    bm P,
    -- the locator x^t·C(1/x)
    forR "i" 0 (cN (t + 1)) (block [ld "x" "C" (cN t - v "i"), st "loc" (v "i") (v "x")]),
    -- e from the roots of the locator, and its syndrome
    forR "i" 0 (cN n8) (st "e" (v "i") 0),
    "w" ::= 0,
    forR "i" 0 (cN P.n) (block [
      ld "a" "L" (v "i"),
      hornerS P "m" "k" "u" "loc" t (v "a"),
      "z" ::= isZero (v "u"),
      "w" ::= v "w" + v "z",
      ld "x" "e" (v "i" >>> 3),
      st "e" (v "i" >>> 3) (v "x" ||| (v "z" <<< (v "i" &&& 7))),
      ld "u" "gi" (v "i"),
      "u" ::= v "u" &&& ((0 : Exp) - v "z"),
      accumulate P "s2"]),
    -- Decode, step 4: wt(e) = t and S(e) = S(v).
    "d" ::= v "w" ^^^ cN t,
    forR "j" 0 (cN N) (block [
      ld "x" "s" (v "j"),
      ld "y" "s2" (v "j"),
      "d" ::= v "d" ||| (v "x" ^^^ v "y")]),
    "ok" ::= isZero (v "d"),
    -- Steps 3–4: K = H(b, e, C), with (b, e) = (0, s) if decoding failed.
    st "hin" 0 (v "ok"),
    "mk" ::= (0 : Exp) - v "ok",
    forR "i" 0 (cN n8) (block [
      ld "x" "e" (v "i"),
      ld "y" "sk" (cN (sOff P) + v "i"),
      st "hin" (v "i" + 1) (select (v "mk") (v "x") (v "y"))]),
    forR "i" 0 (cN c8) (block [
      ld "x" "ct" (v "i"),
      st "hin" (v "i" + cN (1 + n8)) (v "x")]),
    KemImpl.Keccak.shake256 "h_" "hin" 0 (1 + n8 + c8) "ss" 0 32]

/-- Loop counters and the public values computed from them. -/
def counters : List Var :=
  ["i", "j", "k", "r", "st", "lg", "gap", "pos", "bi", "vk"] ++ KemImpl.Keccak.counters "h_"

/-- Decapsulation: the ciphertext is public; the private key and everything computed from it
are secret. -/
def decapPolicy : Policy := ⟨counters, ["ct"]⟩

end KemImpl.McEliece
