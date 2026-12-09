import KemImpl.MLKEM.Arith
import KemImpl.Keccak

/-!
# ML-KEM polynomial operations in the constant-time language

A polynomial is 256 consecutive cells of an array, from a public offset; coefficients are
canonical (in `[0, q)`) unless stated otherwise. Byte strings use one byte per cell. Every
builder takes a prefix `pfx` for its temporaries. All loop bounds and array indices are built
from loop counters and constants, so they are public; no branch depends on a coefficient.
-/

namespace KemImpl.MLKEM
open CT KemSpec.MLKEM

def cst (n : Nat) : Exp := .const n.toUInt64

/-- A place in memory: an array and a public offset. -/
structure Loc where
  arr : Arr
  off : Exp := 0

/-- `o + i`, or `i` when the offset is the constant 0. -/
def addOff (o i : Exp) : Exp :=
  match o with
  | .const 0 => i
  | _ => o + i

/-- The index of cell `i` from the offset. -/
def Loc.at (l : Loc) (i : Exp) : Exp := addOff l.off i
/-- The place `e` cells further. -/
def Loc.plus (l : Loc) (e : Exp) : Loc := { l with off := addOff l.off e }
def Loc.plusN (l : Loc) (n : Nat) : Loc := l.plus (cst n)

/-- OR of a nonempty list of expressions. -/
def orAll : List Exp → Exp
  | [] => 0
  | e :: es => es.foldl (· ||| ·) e

/-- Sum of a nonempty list of expressions. -/
def sumAll : List Exp → Exp
  | [] => 0
  | e :: es => es.foldl (· + ·) e

def copyPub (pfx : String) : List Var := [pfx ++ "i"]

/-- `dst[0..n) := src[0..n)`. -/
def copyS (pfx : String) (dst src : Loc) (n : Nat) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"
  forR i 0 (cst n) (block [ld x src.arr (src.at (v i)), st dst.arr (dst.at (v i)) (v x)])

/-! ## Constant tables (§4.3, Appendix A) -/

/-- `ζ^BitRev7(i) mod q` for `i < 128` (Algorithms 9 and 10, step 5). -/
def zetaTable : List Nat := (List.range 128).map fun i => zetaPow (bitRev7 i)

/-- `ζ^(2·BitRev7(i)+1) mod q` for `i < 128` (Algorithm 11, step 2). -/
def gammaTable : List Nat := (List.range 128).map fun i => zetaPow (2 * bitRev7 i + 1)

/-- Write both tables to arrays `Z` and `Γ`. -/
def tablesS (Z Γ : Arr) : Stmt := block <|
  (zetaTable.zipIdx.map fun (w, i) => st Z (cst i) (cst w)) ++
  (gammaTable.zipIdx.map fun (w, i) => st Γ (cst i) (cst w))

/-! ## NTT (Algorithms 9 and 10) -/

/-- Loop variables of the NTT builders (public). -/
def nttPub (pfx : String) : List Var := ["l", "len", "b", "j", "s"].map (pfx ++ ·)

/-- Algorithm 9, in place on the polynomial at `a`. Layer `l` has `len = 128 >> l` and
`2^l` blocks; block `b` starts at `2·len·b` and uses `ζ^BitRev7(2^l + b)`. -/
def nttS (pfx : String) (Z : Arr) (a : Loc) : Stmt :=
  let l := pfx ++ "l"; let len := pfx ++ "len"; let b := pfx ++ "b"; let j := pfx ++ "j"
  let s := pfx ++ "s"; let z := pfx ++ "z"; let x := pfx ++ "x"; let y := pfx ++ "y"
  let t := pfx ++ "t"; let u := pfx ++ "u"
  forR l 0 7 (block [
    len ::= (128 : Exp) >>> v l,
    forR b 0 ((1 : Exp) <<< v l) (block [
      ld z Z (((1 : Exp) <<< v l) + v b),
      s ::= a.at ((v len <<< 1) * v b),
      forR j 0 (v len) (block [
        ld x a.arr (v s + v j + v len),
        ld y a.arr (v s + v j),
        u ::= v z * v x,
        t ::= modqE (v u),
        u ::= v y + qE - v t,
        st a.arr (v s + v j + v len) (csubqE (v u)),
        u ::= v y + v t,
        st a.arr (v s + v j) (csubqE (v u))])])])

/-- Algorithm 10, in place on the polynomial at `a`. Layer `l` has `len = 2 << l` and
`64 >> l` blocks; the index `i` of step 5 counts down from 127, so block `b` of layer `l` uses
`ζ^BitRev7((128 >> l) − 1 − b)`. Then every coefficient is multiplied by `3303 = 128⁻¹ mod q`
(step 14). -/
def invNttS (pfx : String) (Z : Arr) (a : Loc) : Stmt :=
  let l := pfx ++ "l"; let len := pfx ++ "len"; let b := pfx ++ "b"; let j := pfx ++ "j"
  let s := pfx ++ "s"; let z := pfx ++ "z"; let x := pfx ++ "x"; let y := pfx ++ "y"
  let u := pfx ++ "u"
  block [
    forR l 0 7 (block [
      len ::= (2 : Exp) <<< v l,
      forR b 0 ((64 : Exp) >>> v l) (block [
        ld z Z (((128 : Exp) >>> v l) - 1 - v b),
        s ::= a.at ((v len <<< 1) * v b),
        forR j 0 (v len) (block [
          ld x a.arr (v s + v j),
          ld y a.arr (v s + v j + v len),
          u ::= v x + v y,
          st a.arr (v s + v j) (csubqE (v u)),
          u ::= v z * (v y + qE - v x),
          st a.arr (v s + v j + v len) (modqE (v u))])])]),
    forR j 0 256 (block [
      ld x a.arr (a.at (v j)),
      u ::= v x * 3303,
      st a.arr (a.at (v j)) (modqE (v u))])]

/-! ## Products in T_q (Algorithms 11 and 12, §2.4.7) -/

def dotPub (pfx : String) : List Var := ["i", "j"].map (pfx ++ ·)

/-- `h := Σ_{j<k} f_j ×_Tq g_j` (2.14), where `f_j` starts at `fA[fOff j]` and `g_j` at
`gA[gOff j]` (`j` is the loop variable's expression). Each term of BaseCaseMultiply is a product
of canonical coefficients, below `2q²`; the `k ≤ 4` terms add up to less than `2^28`, and are
reduced once. -/
def dotS (pfx : String) (Γ : Arr) (k : Nat) (fA : Arr) (fOff : Exp → Exp) (gA : Arr)
    (gOff : Exp → Exp) (h : Loc) : Stmt :=
  let i := pfx ++ "i"; let j := pfx ++ "j"; let g := pfx ++ "g"
  let a0 := pfx ++ "a0"; let a1 := pfx ++ "a1"; let b0 := pfx ++ "b0"; let b1 := pfx ++ "b1"
  let c0 := pfx ++ "c0"; let c1 := pfx ++ "c1"; let t := pfx ++ "t"
  forR i 0 128 (block [
    ld g Γ (v i),
    c0 ::= 0,
    c1 ::= 0,
    forR j 0 (cst k) (block [
      ld a0 fA (fOff (v j) + (v i <<< 1)),
      ld a1 fA (fOff (v j) + (v i <<< 1) + 1),
      ld b0 gA (gOff (v j) + (v i <<< 1)),
      ld b1 gA (gOff (v j) + (v i <<< 1) + 1),
      t ::= v a1 * v b1,
      t ::= modqE (v t),
      c0 ::= v c0 + v t * v g + v a0 * v b0,
      c1 ::= v c1 + v a0 * v b1 + v a1 * v b0]),
    st h.arr (h.at (v i <<< 1)) (modqE (v c0)),
    st h.arr (h.at ((v i <<< 1) + 1)) (modqE (v c1))])

/-! ## Coefficient-wise operations -/

def mapPub (pfx : String) : List Var := [pfx ++ "i"]

/-- `dst[i] := f(a[i], b[i])` for `i < 256`, the result reduced with `csubqE` (so `f` must stay
below `2q`). -/
def zipS (pfx : String) (f : Exp → Exp → Exp) (a b dst : Loc) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"; let y := pfx ++ "y"; let u := pfx ++ "u"
  forR i 0 256 (block [
    ld x a.arr (a.at (v i)),
    ld y b.arr (b.at (v i)),
    u ::= f (v x) (v y),
    st dst.arr (dst.at (v i)) (csubqE (v u))])

/-- `dst := a + b` in `ℤ_q^256`. -/
def addS (pfx : String) (a b dst : Loc) : Stmt := zipS pfx (fun x y => x + y) a b dst
/-- `dst := a − b` in `ℤ_q^256`. -/
def subS (pfx : String) (a b dst : Loc) : Stmt := zipS pfx (fun x y => x + qE - y) a b dst

/-- `a[i] := f(a[i])` for `i < 256`. -/
def mapS (pfx : String) (f : Exp → Exp) (a : Loc) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"
  forR i 0 256 (block [ld x a.arr (a.at (v i)), st a.arr (a.at (v i)) (f (v x))])

/-- Compress_d on each coefficient, in place. -/
def compressS (pfx : String) (d : Nat) (a : Loc) : Stmt := mapS pfx (compressE d) a
/-- Decompress_d on each coefficient, in place. -/
def decompressS (pfx : String) (d : Nat) (a : Loc) : Stmt := mapS pfx (decompressE d) a

/-! ## ByteEncode_d and ByteDecode_d (Algorithms 5 and 6)

Eight `d`-bit coefficients make `d` bytes. Coefficient `t` of a group occupies bits
`[t·d, t·d + d)` of the group, byte `j` bits `[8j, 8j + 8)` (little-endian, Algorithms 3–4).
Which coefficients meet which bytes depends only on `d`, so each byte (or coefficient) is an
OR of shifted words, generated when the program is built. -/

def codePub (pfx : String) : List Var := [pfx ++ "g"]

/-- `e · 2^(a − b)`: a left shift by `a − b`, or a right shift by `b − a`. -/
def shiftL (e : Exp) (a b : Nat) : Exp :=
  if a ≥ b then (if a = b then e else e <<< cst (a - b)) else e >>> cst (b - a)

/-- ByteEncode_d of the polynomial at `src` (coefficients below `2^d`) into `32d` bytes at
`dst`. -/
def encodeS (pfx : String) (d : Nat) (src dst : Loc) : Stmt :=
  let g := pfx ++ "g"
  let c := fun t => pfx ++ "c" ++ toString t
  let byte := fun j =>
    let terms := (List.range 8).filter (fun t => t * d < 8 * j + 8 ∧ 8 * j < t * d + d)
    orAll (terms.map fun t => shiftL (v (c t)) (t * d) (8 * j)) &&& 0xFF
  forR g 0 32 (block <|
    (List.range 8).map (fun t => ld (c t) src.arr (src.at ((v g <<< 3) + cst t))) ++
    (List.range d).map (fun j => st dst.arr (dst.at (v g * cst d + cst j)) (byte j)))

/-- ByteDecode_d of `32d` bytes at `src` into the polynomial at `dst`. For `d = 12` the result
is reduced modulo `q` (each 12-bit value is below `2q`). -/
def decodeS (pfx : String) (d : Nat) (src dst : Loc) : Stmt :=
  let g := pfx ++ "g"; let x := pfx ++ "x"
  let b := fun j => pfx ++ "b" ++ toString j
  let coef := fun t =>
    let bytes := (List.range d).filter (fun j => t * d < 8 * j + 8 ∧ 8 * j < t * d + d)
    orAll (bytes.map fun j => shiftL (v (b j)) (8 * j) (t * d)) &&& cst (2 ^ d - 1)
  forR g 0 32 (block <|
    (List.range d).map (fun j => ld (b j) src.arr (src.at (v g * cst d + cst j))) ++
    (List.range 8).map (fun t =>
      if d = 12 then
        block [x ::= coef t, st dst.arr (dst.at ((v g <<< 3) + cst t)) (csubqE (v x))]
      else st dst.arr (dst.at ((v g <<< 3) + cst t)) (coef t)))

/-! ## SamplePolyCBD_η (Algorithm 8)

Four coefficients use `8η` bits, that is `η` bytes. Coefficient `t` of a group is
`x − y mod q`, with `x` the sum of bits `2ηt … 2ηt + η − 1` and `y` the sum of the next `η`. -/

def cbdPub (pfx : String) : List Var := [pfx ++ "g"]

def cbdS (pfx : String) (η : Nat) (src dst : Loc) : Stmt :=
  let g := pfx ++ "g"; let w := pfx ++ "w"; let u := pfx ++ "u"
  let b := fun j => pfx ++ "b" ++ toString j
  let bit := fun i => (v w >>> cst i) &&& 1
  let sumBits := fun (lo : Nat) => sumAll ((List.range η).map fun j => bit (lo + j))
  forR g 0 64 (block <|
    (List.range η).map (fun j => ld (b j) src.arr (src.at (v g * cst η + cst j))) ++
    [w ::= orAll ((List.range η).map fun j => shiftL (v (b j)) (8 * j) 0)] ++
    (List.range 4).map (fun t => block [
      u ::= sumBits (2 * η * t) + qE - sumBits (2 * η * t + η),
      st dst.arr (dst.at ((v g <<< 2) + cst t)) (csubqE (v u))]))

end KemImpl.MLKEM
