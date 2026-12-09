import KemImpl.Isogeny.Fp

/-!
# Montgomery-curve arithmetic for CSIDH in the constant-time language

`x`-only projective points `(X : Z)` are pairs of field-element arrays. The curve is kept
projectively as `(A : C)`, with `(A24 : C24) = (A + 2C : 4C)` for doubling.

* `xDBL`, `xADD`: the Montgomery-ladder formulas (Montgomery 1987, as in Costello–Longa–Naehrig
  and the CSIDH paper §8).
* `ladder`: `[k]P` for a *public* scalar `k`, read from the public array `lK` with bit length in
  the public variable `lN`; one differential addition and one doubling per bit, with the
  operands swapped by a mask.
* `isogeny`: an `ℓ`-isogeny with kernel `⟨K⟩` (Costello–Hisil, Asiacrypt 2017, Thm. 1), over
  the `d = (ℓ − 1)/2` points `[1]K, …, [d]K`: the codomain `A' = π² (A − 6σ)` with
  `π = ∏ x_k`, `σ = ∑ (x_k − 1/x_k)`, and the image `φ(x) = x ∏ ((x x_k − 1)/(x − x_k))²`, both
  written projectively, for two points at once. `d` is public (the degree is public).

Public scalar arithmetic (`bigOne`, `bigMulSmall`, `bigBits`) works on public arrays with public
temporaries; it computes the cofactors, which depend only on public data.
-/

namespace KemImpl.CSIDH
open CT

structure PtA where
  X : Arr
  Z : Arr

def pt (s : String) : PtA := ⟨s ++ "X", s ++ "Z"⟩

section
variable (c : FpCfg)

def pcopy (dst src : PtA) : Stmt := block [fcopy c dst.X src.X, fcopy c dst.Z src.Z]
def pcswap (m : Exp) (a b : PtA) : Stmt := block [fcswap c m a.X b.X, fcswap c m a.Z b.Z]
def psel (m : Exp) (dst a b : PtA) : Stmt := block [fsel c m dst.X a.X b.X, fsel c m dst.Z a.Z b.Z]

/-- `dst := [2] src` on the curve with `(A24 : C24)`. -/
def xDBL (dst src : PtA) (a24 c24 : Arr) : Stmt := block [
  fsub c "dT0" src.X src.Z, fmul c "dT0" "dT0" "dT0",   -- (X − Z)²
  fadd c "dT1" src.X src.Z, fmul c "dT1" "dT1" "dT1",   -- (X + Z)²
  fmul c dst.Z c24 "dT0",
  fmul c dst.X dst.Z "dT1",                             -- C24 (X − Z)² (X + Z)²
  fsub c "dT1" "dT1" "dT0",                             -- 4XZ
  fmul c "dT0" a24 "dT1",
  fadd c dst.Z dst.Z "dT0",
  fmul c dst.Z dst.Z "dT1"]                             -- 4XZ (C24 (X − Z)² + A24 · 4XZ)

/-- `dst := P + Q` given `D = P − Q`. -/
def xADD (dst P Q D : PtA) : Stmt := block [
  fadd c "aT0" P.X P.Z, fsub c "aT1" P.X P.Z,
  fadd c "aT2" Q.X Q.Z, fsub c "aT3" Q.X Q.Z,
  fmul c "aT1" "aT1" "aT2",                             -- u = (XP − ZP)(XQ + ZQ)
  fmul c "aT0" "aT0" "aT3",                             -- w = (XP + ZP)(XQ − ZQ)
  fadd c "aT2" "aT1" "aT0", fsub c "aT3" "aT1" "aT0",
  fmul c "aT2" "aT2" "aT2", fmul c "aT3" "aT3" "aT3",
  fmul c "aT2" D.Z "aT2", fmul c "aT3" D.X "aT3",       -- (ZD (u + w)² : XD (u − w)²)
  fcopy c dst.X "aT2", fcopy c dst.Z "aT3"]

/-! ### Public scalars -/

/-- `arr := 1` (`c.n` words). -/
def bigOne (arr : Arr) : Stmt :=
  forR "bj" 0 c.N (st arr (v "bj") (isZero (v "bj")))

/-- `arr := arr · m` for a public word `m` (the product must fit in `c.n` words). -/
def bigMulSmall (arr : Arr) (m : Exp) : Stmt := block [
  "bc" ::= 0,
  forR "bj" 0 c.N (block [
    ld "bx" arr (v "bj"),
    "blo" ::= v "bx" * m,
    "bs" ::= v "blo" + v "bc",
    st arr (v "bj") (v "bs"),
    "bc" ::= mulhi (v "bx") m + carryE (v "blo") (v "bc") (v "bs")])]

/-- `lN :=` the bit length of `lK`. -/
def bigBits : Stmt := block [
  "lN" ::= 0,
  forR "bj" 0 (.const (64 * c.n).toUInt64) (block [
    ld "bx" "lK" (v "bj" >>> 6),
    ifNZ ((v "bx" >>> (v "bj" &&& 63)) &&& 1) ("lN" ::= v "bj" + 1) .skip])]

/-- `lK := m`, a public word, and its bit length. -/
def scalarWord (m : Exp) : Stmt := block [
  forR "bj" 0 c.N (st "lK" (v "bj") 0),
  st "lK" 0 m,
  bigBits c]

/-! ### Scalar multiplication -/

/-- `dst := [lK] src` (Montgomery ladder; `lK`, `lN` public). -/
def ladder (dst src : PtA) (a24 c24 : Arr) : Stmt :=
  let R0 := pt "lR0"
  let R1 := pt "lR1"
  let P := pt "lP"
  block [
    pcopy c P src,
    fcopy c R0.X "cOne", fcopy c R0.Z "cZero",
    pcopy c R1 src,
    forR "lj" 0 (v "lN") (block [
      "lq" ::= v "lN" - 1 - v "lj",
      ld "lw" "lK" (v "lq" >>> 6),
      "lm" ::= (0 : Exp) - ((v "lw" >>> (v "lq" &&& 63)) &&& 1),
      pcswap c (v "lm") R0 R1,
      xADD c R1 R0 R1 P,
      xDBL c R0 R0 a24 c24,
      pcswap c (v "lm") R0 R1]),
    pcopy c dst R0]

/-! ### Isogenies -/

/-- An isogeny of degree `2d + 1` (`d` in the public variable `gd`) with kernel `⟨K⟩`, `K` of
that order, from the curve `(cA : cC)`. Writes the codomain to `(gA : gC)` and the images of the
points `Qs` to `outs`. -/
def isogeny (K : PtA) (Qs outs : List PtA) : Stmt :=
  let cur := pt "gc"
  let nxt := pt "gn"
  let tmp := pt "g5"
  let acc := fun (j : Nat) => (s!"gAX{j}", s!"gAZ{j}")
  block <| [
    pcopy c cur K,
    xDBL c nxt K "cA24" "cC24",
    fcopy c "gPX" "cOne", fcopy c "gPZ" "cOne",
    fcopy c "gSN" "cZero", fcopy c "gSD" "cOne"] ++
    (List.range Qs.length).map (fun j => block [fcopy c (acc j).1 "cOne", fcopy c (acc j).2 "cOne"]) ++
    [forR "gk" 0 (v "gd") (block <| [
      -- π: ∏X, ∏Z
      fmul c "gPX" "gPX" cur.X, fmul c "gPZ" "gPZ" cur.Z,
      -- σ = SN/SD, adding (X² − Z²)/(XZ)
      fmul c "gt0" cur.X cur.Z,
      fmul c "gt1" cur.X cur.X, fmul c "gt2" cur.Z cur.Z, fsub c "gt1" "gt1" "gt2",
      fmul c "gSN" "gSN" "gt0", fmul c "gt2" "gSD" "gt1", fadd c "gSN" "gSN" "gt2",
      fmul c "gSD" "gSD" "gt0",
      fadd c "gt0" cur.X cur.Z, fsub c "gt1" cur.X cur.Z] ++
      -- images: (X − Z)(Xk + Zk) ± (X + Z)(Xk − Zk) = 2(X Xk − Z Zk), 2(X Zk − Z Xk)
      (Qs.zipIdx.map fun (Q, j) => block [
        fsub c "gt2" Q.X Q.Z, fmul c "gt2" "gt2" "gt0",
        fadd c "gt3" Q.X Q.Z, fmul c "gt3" "gt3" "gt1",
        fadd c "gt4" "gt2" "gt3", fmul c (acc j).1 (acc j).1 "gt4",
        fsub c "gt4" "gt2" "gt3", fmul c (acc j).2 (acc j).2 "gt4"]) ++
      -- next multiple: [k+2]K = [k+1]K + K, difference [k]K
      [xADD c tmp nxt K cur, pcopy c cur nxt, pcopy c nxt tmp])] ++
    (Qs.zipIdx.zip outs |>.map fun ((Q, j), O) => block [
      fmul c "gt0" (acc j).1 (acc j).1, fmul c O.X Q.X "gt0",
      fmul c "gt0" (acc j).2 (acc j).2, fmul c O.Z Q.Z "gt0"]) ++
    [-- A' = PX² (A SD − 6 C SN) / (PZ² C SD)
     fmul c "gt0" "gPX" "gPX", fmul c "gt1" "gPZ" "gPZ",
     fmul c "gt2" "cA" "gSD", fmul c "gt3" "cC" "gSN",
     fadd c "gt4" "gt3" "gt3", fadd c "gt4" "gt4" "gt3", fadd c "gt4" "gt4" "gt4",
     fsub c "gt2" "gt2" "gt4", fmul c "gA" "gt0" "gt2",
     fmul c "gt2" "cC" "gSD", fmul c "gC" "gt1" "gt2"]

end

end KemImpl.CSIDH
