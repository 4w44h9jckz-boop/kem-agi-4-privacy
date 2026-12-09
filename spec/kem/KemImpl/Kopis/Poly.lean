import CT.Lib

/-!
# Kopis ring arithmetic and encodings in the constant-time language

Polynomials are 256 consecutive cells of an array, one coefficient per 64-bit word; a vector of
`ℓ` polynomials is `256ℓ` consecutive cells. Arithmetic is done modulo `2⁶⁴` and reduced by
masking when a value is used: the moduli `2¹³`, `2¹⁰`, `2ᵗ` and `2` all divide `2⁶⁴`, so the low
bits of a wrapped sum or product are the low bits of the true one.

Every index is a constant or a function of loop counters, so every memory access and every loop
bound is public whatever the data; there are no branches on data.

Temporaries are shared between builders that never run nested inside one another. Counters
start with `p`, `e` or `g`; data temporaries with `x`.
-/

namespace KemImpl.Kopis.Poly
open CT

def c (n : Nat) : Exp := .const n.toUInt64

/-- `dst[dstOff + i] := src[srcOff + i]` for `i < n`. -/
def copy (src : Arr) (srcOff : Exp) (dst : Arr) (dstOff : Exp) (n : Nat) : Stmt :=
  forR "pc" 0 (c n) (block [
    ld "xc" src (srcOff + v "pc"),
    st dst (dstOff + v "pc") (v "xc")])

/-- Read `count` (a multiple of 8) `n`-bit values, least significant bit first, from the bytes
of `src` starting at `srcOff` (as `deserialize_elem` does, one polynomial after another), and
store `post x` for each value `x` into `dst` from `dstOff`. Eight values fill exactly `n`
bytes, so inside a group of eight the byte positions and shifts are constants; value `ci` of a
group starts at bit `n·ci`. `post` receives the variable `xu` holding the value. -/
def unpack (n : Nat) (src : Arr) (srcOff : Exp) (dst : Arr) (dstOff : Exp) (count : Nat)
    (post : Exp → Exp := id) : Stmt :=
  forR "pg" 0 (c (count / 8)) (block <|
    (List.range 8).flatMap fun ci =>
      let bit := n * ci
      let byte := bit / 8
      let sh := bit % 8
      let nb := (sh + n + 7) / 8
      (List.range nb).map (fun b => ld s!"xb{b}" src (srcOff + v "pg" * c n + c (byte + b))) ++
      [ "xu" ::= ((List.range nb).foldl (fun acc b => acc ||| (v s!"xb{b}" <<< c (8 * b))) (0 : Exp)
            >>> c sh) &&& c (2 ^ n - 1),
        st dst (dstOff + v "pg" * 8 + c ci) (post (v "xu"))])

/-- Write `count` (a multiple of 8) values of `src` (from `srcOff`), each reduced to `n` bits,
as bytes into `dst` from `dstOff` (as `serialize_elem` does). Byte `b` of a group of eight
values collects the bits `8b … 8b+7` of the group; value `ci` holds bits `n·ci … n·ci+n−1`. -/
def pack (n : Nat) (src : Arr) (srcOff : Exp) (dst : Arr) (dstOff : Exp) (count : Nat) : Stmt :=
  forR "pg" 0 (c (count / 8)) (block <|
    (List.range 8).map (fun ci =>
      ld s!"xp{ci}" src (srcOff + v "pg" * 8 + c ci)) ++
    (List.range n).map fun b =>
      let terms := (List.range 8).filterMap fun ci =>
        let lo := n * ci
        if lo + n ≤ 8 * b ∨ 8 * b + 8 ≤ lo then none
        else
          let x := v s!"xp{ci}" &&& c (2 ^ n - 1)
          some (if 8 * b ≤ lo then x <<< c (lo - 8 * b) else x >>> c (8 * b - lo))
      st dst (dstOff + v "pg" * c n + c b) (terms.foldl (· ||| ·) (0 : Exp) &&& 0xFF))

/-- Number of set bits among the low `h` bits of `e`, without branches. -/
def popcount (h : Nat) (e : Exp) : Exp :=
  (List.range h).foldl (fun acc b => acc + ((e >>> c b) &&& 1)) (0 : Exp)

/-- For negacyclic products: `E[eOff + m] = −b[m]` and `E[eOff + 256 + m] = b[m]` for the
polynomial `b` at `src[srcOff …]`, so that coefficient `k` of `a·b` in `ℤ[X]/(X²⁵⁶ + 1)` is
`Σ_t a[t] · E[eOff + 256 + k − t]`. -/
def extend (src : Arr) (srcOff : Exp) (E : Arr) (eOff : Exp) : Stmt :=
  forR "pe" 0 256 (block [
    ld "xe" src (srcOff + v "pe"),
    st E (eOff + v "pe") ((0 : Exp) - v "xe"),
    st E (eOff + 256 + v "pe") (v "xe")])

/-- `extend` for each of the `ell` polynomials of a vector: `E` holds `512·ell` cells. -/
def extendVec (ell : Nat) (src E : Arr) : Stmt :=
  forR "pv" 0 (c ell) (extend src (v "pv" * 256) E (v "pv" * 512))

/-- `out[outOff + k] := Σ_{j<ell} (P_j · b_j)[k]` (mod 2⁶⁴), where `P_j` is the polynomial at
`P[pOff j …]` and `b_j` is the polynomial extended into `E[512j …]`. This is `transpose(p) * b`
for vectors, and one row of a matrix-vector product. Product scanning, eight terms per step. -/
def innerProd (ell : Nat) (P : Arr) (pOff : Exp → Exp) (E : Arr) (out : Arr) (outOff : Exp) :
    Stmt :=
  forR "pk" 0 256 (block [
    "xacc" ::= 0,
    forR "pj" 0 (c ell) (forR "pt" 0 32 (block <|
      (List.range 8).flatMap (fun u => [
        ld s!"xa{u}" P (pOff (v "pj") + v "pt" * 8 + c u),
        ld s!"xe{u}" E (v "pj" * 512 + 256 + v "pk" - v "pt" * 8 - c u)]) ++
      ["xacc" ::= (List.range 8).foldl (fun acc u => acc + v s!"xa{u}" * v s!"xe{u}") (v "xacc")])),
    st out (outOff + v "pk") (v "xacc")])

/-- `a[i] := f a[i]` for `i < n`. -/
def mapArr (a : Arr) (n : Nat) (f : Exp → Exp) : Stmt :=
  forR "pm" 0 (c n) (block [
    ld "xm" a (v "pm"),
    st a (v "pm") (f (v "xm"))])

/-- `CompressToR10` on each value: `((x + 4) mod 2¹³) >> 3`. -/
def compress10 (x : Exp) : Exp := ((x + 4) &&& 0x1FFF) >>> 3

end KemImpl.Kopis.Poly
