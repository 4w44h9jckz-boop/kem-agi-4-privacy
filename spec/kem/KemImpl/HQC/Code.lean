import KemImpl.HQC.Basic

/-!
# The concatenated Reed–Muller / Reed–Solomon code in the constant-time language

Encoding: the Reed–Solomon systematic encoder as a shift register over GF(2^8), then each symbol
expanded to its RM(1,7) codeword with masks and written `mult` times.

Decoding runs a fixed number of steps whatever the received word:
* each Reed–Muller block: the sums `F(x)`, a fast Hadamard transform (7 butterfly passes), and a
  branch-free search for the largest `|F̂(u)|`;
* Reed–Solomon: the `2δ` syndromes by Horner's rule, Berlekamp's algorithm for `2δ` rounds with
  masked updates (the polynomials have `2δ + 1` coefficients, the degree bound), the roots by
  evaluating `σ(α^{-j})` at all `n1` positions (Chien search), `Z(x)`, and the error values of
  Section 3.4.2, `Z(β^{-1}) / ∏_{i≠l}(1 + β_i β^{-1})`, at every position with the product over all
  other positions, each factor masked by whether that position is an error.

The decoder computes exactly what `KemSpec.HQC.codeDecode` computes, on every input.
-/

namespace KemImpl.HQC
open CT
open KemSpec.HQC (Params)

/-! ## Encoding -/

/-- All ones if bit `i` of `e` is set, else zero. -/
def bitMask (e : Exp) (i : Nat) : Exp := (0 : Exp) - ((e >>> nat i) &&& (1 : Exp))

/-- `C.Encode`: the `k/8` bytes of `msg` to the `n1 n2 / 64` words of `V`. Temporaries: `rsc`,
`rsg`. -/
def codeEncode (P : Params) (msg : Arr) (V : Arr) : Stmt :=
  let K := P.kBytes
  let nk := P.n1 - K
  let g := KemSpec.HQC.rsGenerator P.delta
  block [
    -- the generator polynomial
    block ((List.range (nk + 1)).map fun j => st "rsg" (nat j) (nat g[j]!)),
    -- the parity symbols: x^{n−k} u(x) mod g(x) by a shift register
    zero "rsc" nk,
    forR "si" 0 (nat K) (block [
      ld "sm" msg (nat (K - 1) - v "si"),
      ld "sc" "rsc" (nat (nk - 1)),
      "sg" ::= v "sm" ^^^ v "sc",
      forR "sj" 0 (nat (nk - 1)) (block [
        -- position j = nk − 1 − sk, from the top down to 1
        ld "sx" "rsc" (nat (nk - 2) - v "sj"),
        ld "sy" "rsg" (nat (nk - 1) - v "sj"),
        gfMulS "sy" (v "sg") (v "sy"),
        st "rsc" (nat (nk - 1) - v "sj") (v "sx" ^^^ v "sy")]),
      ld "sy" "rsg" 0,
      gfMulS "sy" (v "sg") (v "sy"),
      st "rsc" 0 (v "sy")]),
    copy "rsc" nk msg 0 K,
    -- each symbol to its RM(1,7) codeword, repeated: bit x of the codeword of b is
    -- b_7 + Σ b_i x_i; words 2c and 2c + 1 of the block hold x < 64 and x ≥ 64
    forR "ei" 0 (nat P.n1) (block [
      ld "eb" "rsc" (v "ei"),
      "ew" ::= bitMask (v "eb") 7 ^^^
        (bitMask (v "eb") 0 &&& nat 0xAAAAAAAAAAAAAAAA) ^^^
        (bitMask (v "eb") 1 &&& nat 0xCCCCCCCCCCCCCCCC) ^^^
        (bitMask (v "eb") 2 &&& nat 0xF0F0F0F0F0F0F0F0) ^^^
        (bitMask (v "eb") 3 &&& nat 0xFF00FF00FF00FF00) ^^^
        (bitMask (v "eb") 4 &&& nat 0xFFFF0000FFFF0000) ^^^
        (bitMask (v "eb") 5 &&& nat 0xFFFFFFFF00000000),
      "ex" ::= v "ew" ^^^ bitMask (v "eb") 6,
      forR "ec" 0 (nat P.mult) (block [
        st V (v "ei" * nat (2 * P.mult) + (v "ec" <<< 1)) (v "ew"),
        st V (v "ei" * nat (2 * P.mult) + (v "ec" <<< 1) + 1) (v "ex")])])]

/-! ## Reed–Muller decoding -/

/-- Each block of `V` (`n1` blocks of `2 mult` words) to a byte of `rsr`. Temporaries: `dF`, `dG`. -/
def rmDecode (P : Params) (V : Arr) : Stmt :=
  let pass (src dst : Arr) : Stmt :=
    forR "dx" 0 64 (block [
      ld "da" src (v "dx" <<< 1),
      ld "db" src ((v "dx" <<< 1) + 1),
      st dst (v "dx") (v "da" + v "db"),
      st dst (v "dx" + 64) (v "da" - v "db")])
  forR "di" 0 (nat P.n1) (block [
    -- F(x) = mult − 2 · #{copies with bit x set}
    forR "dx" 0 128 (block [
      "dn1" ::= 0,
      forR "dc" 0 (nat P.mult) (block [
        ld "dw" V (v "di" * nat (2 * P.mult) + (v "dc" <<< 1) + (v "dx" >>> 6)),
        "dn1" ::= v "dn1" + ((v "dw" >>> (v "dx" &&& 63)) &&& 1)]),
      st "dF" (v "dx") (nat P.mult - (v "dn1" <<< 1))]),
    -- Hadamard transform, 7 passes (two's-complement words)
    pass "dF" "dG", pass "dG" "dF", pass "dF" "dG", pass "dG" "dF",
    pass "dF" "dG", pass "dG" "dF", pass "dF" "dG",
    -- the first largest |F̂(u)|
    "dpa" ::= 0, "dpp" ::= 0, "dpv" ::= 0,
    forR "dx" 0 128 (block [
      ld "dt" "dG" (v "dx"),
      "ds" ::= sar (v "dt") 63,
      "dab" ::= (v "dt" ^^^ v "ds") - v "ds",
      "dg" ::= (0 : Exp) - ltBit (v "dpa") (v "dab"),
      "dpa" ::= select (v "dg") (v "dab") (v "dpa"),
      "dpp" ::= select (v "dg") (v "dx") (v "dpp"),
      "dpv" ::= select (v "dg") (v "dt") (v "dpv")]),
    st "rsr" (v "di") (v "dpp" ||| ((v "dpv" >>> 63) <<< 7))])

/-! ## Reed–Solomon decoding -/

/-- Decode the `n1` symbols of `rsr` and write the `k/8` message bytes to `out`. Temporaries:
arrays `Sy`, `bs`, `bx`, `bo`, `ce`, `zz`. -/
def rsDecode (P : Params) (out : Arr) : Stmt :=
  let n1 := P.n1
  let t2 := 2 * P.delta
  let K := P.kBytes
  let alpha := KemSpec.HQC.alphaPow 1
  let alphaInv := KemSpec.HQC.alphaInv 1
  -- Horner: dst := Σ_i A[i] x^i over i < len
  let horner (dst : Var) (A : Arr) (len : Nat) (x : Exp) : Stmt := block [
    dst ::= 0,
    forR "hi" 0 (nat len) (block [
      ld "hc" A (nat (len - 1) - v "hi"),
      gfMulS dst (v dst) x,
      dst ::= v dst ^^^ v "hc"])]
  block [
    -- 1. syndromes S_i = r(α^i), i = 1 … 2δ, at index i − 1
    "ya" ::= 1,
    forR "yi" 0 (nat t2) (block [
      gfMulS "ya" (v "ya") (nat alpha),
      horner "yv" "rsr" n1 (v "ya"),
      st "Sy" (v "yi") (v "yv")]),
    -- 2. Berlekamp: bs = σ^(μ), bx = x^{μ−ρ} σ^(ρ), bl = l_μ, blr = l_ρ, bdr = d_ρ, brh = ρ + 1
    zero "bs" (t2 + 1), st "bs" 0 1,
    zero "bx" (t2 + 1), st "bx" 1 1,
    "bl" ::= 0, "blr" ::= 0, "bdr" ::= 1, "brh" ::= 0,
    forR "bm" 0 (nat t2) (block [
      -- d_μ = S_{μ+1} + Σ_{1 ≤ i ≤ μ} σ_i S_{μ+1−i} (σ_i = 0 above l_μ ≤ μ)
      ld "bd" "Sy" (v "bm"),
      forR "bi" 1 (v "bm" + 1) (block [
        ld "b1" "bs" (v "bi"),
        ld "b2" "Sy" (v "bm" - v "bi"),
        gfMulS "bt" (v "b1") (v "b2"),
        "bd" ::= v "bd" ^^^ v "bt"]),
      gfInvS "bv" (v "bdr"),
      gfMulS "bc" (v "bd") (v "bv"),
      "bh" ::= v "bm" + 1 - v "brh",                    -- μ − ρ
      -- row μ becomes ρ if d_μ ≠ 0 and l_ρ + μ − ρ > l_μ
      "bn" ::= (0 : Exp) - ((1 - isZero (v "bd")) &&& ltBit (v "bl") (v "blr" + v "bh")),
      -- σ += c · x^{μ−ρ} σ^(ρ), keeping the old σ in bo
      forR "bi" 0 (nat (t2 + 1)) (block [
        ld "b1" "bs" (v "bi"),
        st "bo" (v "bi") (v "b1"),
        ld "b2" "bx" (v "bi"),
        gfMulS "bt" (v "bc") (v "b2"),
        st "bs" (v "bi") (v "b1" ^^^ v "bt")]),
      "blo" ::= v "bl",
      "bl" ::= select (v "bn") (v "blr" + v "bh") (v "bl"),
      "blr" ::= select (v "bn") (v "blo") (v "blr"),
      "bdr" ::= select (v "bn") (v "bd") (v "bdr"),
      "brh" ::= select (v "bn") (v "bm" + 1) (v "brh"),
      -- bx := x · (new ρ ? old σ : bx)
      forR "bi" 0 (nat t2) (block [
        ld "b1" "bo" (nat (t2 - 1) - v "bi"),
        ld "b2" "bx" (nat (t2 - 1) - v "bi"),
        st "bx" (nat t2 - v "bi") (select (v "bn") (v "b1") (v "b2"))]),
      st "bx" 0 0]),
    -- 3. ce[j] = [σ(α^{-j}) = 0]
    "cx" ::= 1,
    forR "cj" 0 (nat n1) (block [
      horner "cv" "bs" (t2 + 1) (v "cx"),
      st "ce" (v "cj") (isZero (v "cv")),
      gfMulS "cx" (v "cx") (nat alphaInv)]),
    -- 4. Z(x): z_i = S_i + σ_1 S_{i−1} + ⋯ + σ_{i−1} S_1 + σ_i for i ≤ l, 0 above
    zero "zz" (t2 + 1), st "zz" 0 1,
    forR "zi" 1 (nat (t2 + 1)) (block [
      ld "z1" "Sy" (v "zi" - 1),
      ld "z2" "bs" (v "zi"),
      "zc" ::= v "z1" ^^^ v "z2",
      forR "zj" 1 (v "zi") (block [
        ld "z1" "bs" (v "zj"),
        ld "z2" "Sy" (v "zi" - v "zj" - 1),
        gfMulS "zt" (v "z1") (v "z2"),
        "zc" ::= v "zc" ^^^ v "zt"]),
      st "zz" (v "zi") (v "zc" &&& ((0 : Exp) - ((1 : Exp) ^^^ ltBit (v "bl") (v "zi"))))]),
    -- 5–6. at each position j, X = α^{-j}: e_j = Z(X) / ∏_{i ≠ j, ce[i]} (1 + α^i X)
    "cx" ::= 1,
    forR "cj" 0 (nat n1) (block [
      horner "cn" "zz" (t2 + 1) (v "cx"),
      "cd" ::= 1,
      "cy" ::= v "cx",
      forR "ci" 0 (nat n1) (block [
        ld "ck" "ce" (v "ci"),
        "cf" ::= (1 : Exp) ^^^ (v "cy" &&& ((0 : Exp) - (v "ck" &&& ((1 : Exp) ^^^ eqBit (v "ci") (v "cj"))))),
        gfMulS "cd" (v "cd") (v "cf"),
        gfMulS "cy" (v "cy") (nat alpha)]),
      gfInvS "cv" (v "cd"),
      gfMulS "cv" (v "cn") (v "cv"),
      ld "ck" "ce" (v "cj"),
      ld "cr" "rsr" (v "cj"),
      st "rsr" (v "cj") (v "cr" ^^^ (v "cv" &&& ((0 : Exp) - v "ck"))),
      gfMulS "cx" (v "cx") (nat alphaInv)]),
    copy out 0 "rsr" (n1 - K) K]

/-- `C.Decode` of the `n1 n2 / 64` words of `V` into the `k/8` bytes of `out`. -/
def codeDecode (P : Params) (V : Arr) (out : Arr) : Stmt := block [rmDecode P V, rsDecode P out]

end KemImpl.HQC
