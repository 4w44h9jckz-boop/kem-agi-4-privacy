import KemImpl.McEliece.ControlBits

/-!
# Classic McEliece key generation in the constant-time language

[spec] Section 5.3 (SeededKeyGen) with 5.2 (FieldOrdering), 5.1 (Irreducible), 4.2 (MatGen),
and the private-key format of Section 6.2. Input: the seed `δ` (array `seed`, 32 bytes,
secret). Outputs `pk` and `sk`, one byte per cell.

An attempt (steps 1–7) runs in constant time and computes three secret bits: the `aᵢ` are
distinct (FieldOrdering), the minimal polynomial has degree `t` (Irreducible), the matrix has
the required (semi-)systematic form (MatGen). Their conjunction, the attempt's success bit, is
published with `declassify` and decides whether to restart with `δ'`. This is the only
declassification. It is harmless: a failed attempt's outputs are discarded, and the key that is
kept is computed from the seed of the successful attempt, an independent output block of
SHAKE256; the published bits say only how many attempts failed. The reference implementation
publishes more (where an attempt failed). Then, once, the control bits of the field ordering
(`controlBits`) and the byte encodings.

- FieldOrdering: the words `aᵢ·2^m + i` are sorted by the bitonic network; equal neighbours
  `aᵢ` are detected with masks.
- Irreducible: the powers `β⁰, …, β^t` in `F_q[y]/F(y)`, then Gauss–Jordan elimination over
  `F_q` with a fixed schedule: a zero pivot is repaired by adding every later row under a mask
  (the solution is unique, so the result is the one the specification's pivot search gives).
- MatGen: the `mt × n` binary matrix packed in 64-bit words (row-major, `⌈n/64⌉` words a row);
  Gauss–Jordan elimination with the same masked repair of zero pivots. For `(µ, ν) = (32, 64)`
  the pivots of the last 32 rows are found in the 64-column window starting at column
  `mt − 32` (an elimination on a 32 × 64 copy, with a branch-free count of trailing zeros); the
  columns and the support are then swapped as in [spec] Section 4.2, steps 4–5, before the
  elimination continues.
-/

namespace KemImpl.McEliece
open CT KemSpec.McEliece

/-- Words per matrix row. -/
def rowWords (P : Params) : Nat := (P.n + 63) / 64

/-- FieldOrdering ([spec] Section 5.2) on `E[off..off + 4q)`: `pi` and the bit `okF`. -/
def fieldOrderingS (P : Params) (off : Nat) : Stmt := block [
  forR "i" 0 (cN P.q) (block [
    ld "ta" "E" (cN off + (v "i" <<< 2)),
    ld "tb" "E" (cN off + (v "i" <<< 2) + 1),
    ld "tc" "E" (cN off + (v "i" <<< 2) + 2),
    ld "td" "E" (cN off + (v "i" <<< 2) + 3),
    st "K" (v "i") ((((v "ta" ||| (v "tb" <<< 8) ||| (v "tc" <<< 16) ||| (v "td" <<< 24))) <<< cN P.m) |||
      v "i")]),
  "lgn" ::= cN P.m,
  sortSegs "K" P.q,
  "x" ::= 0,
  forR "i" 1 (cN P.q) (block [
    ld "ta" "K" (v "i" - 1), ld "tb" "K" (v "i"),
    "x" ::= v "x" ||| eqBit (v "ta" >>> cN P.m) (v "tb" >>> cN P.m)]),
  "okF" ::= (1 : Exp) - v "x",
  forR "i" 0 (cN P.q) (block [ld "ta" "K" (v "i"), st "pi" (v "i") (v "ta" &&& cN (P.q - 1))])]

/-- `Mx[c·t + i]` is the coefficient of `yⁱ` in column `c`. -/
def mx (P : Params) (c i : Exp) : Exp := c * cN P.t + i

/-- Irreducible ([spec] Section 5.1) on `E[off..off + 2t)`: `g` (`t + 1` cells, monic) and
the bit `okI`. -/
def irreducibleS (P : Params) (off : Nat) : Stmt :=
  let t := P.t
  block [
    forR "i" 0 (cN t) (block [
      ld "ta" "E" (cN off + (v "i" <<< 1)),
      ld "tb" "E" (cN off + (v "i" <<< 1) + 1),
      st "beta" (v "i") ((v "ta" ||| (v "tb" <<< 8)) &&& .const P.gfMask)]),
    -- columns 0 and 1: 1 and β
    forR "i" 0 (cN t) (block [st "Mx" (v "i") 0, ld "ta" "beta" (v "i"), st "Mx" (cN t + v "i") (v "ta")]),
    st "Mx" 0 1,
    -- column c = column c − 1 times β in F_q[y]/F(y)
    forR "cc" 2 (cN (t + 1)) (block [
      forR "i" 0 (cN (2 * t - 1)) (st "prod" (v "i") 0),
      forR "i" 0 (cN t) (block [
        ld "ta" "Mx" (mx P (v "cc" - 1) (v "i")),
        forR "j" 0 (cN t) (block [
          ld "tb" "beta" (v "j"),
          gfMulS P "m" "tb" (v "ta") (v "tb"),
          ld "tc" "prod" (v "i" + v "j"),
          st "prod" (v "i" + v "j") (v "tc" ^^^ v "tb")])]),
      -- y^t = Σ c_i y^i: fold degrees 2t − 2, …, t
      forR "j" 0 (cN (t - 1)) (block ([
        "dg" ::= cN (2 * t - 2) - v "j",
        ld "ta" "prod" (v "dg")] ++
        P.F.map (fun (i, fi) => block [
          ld "tb" "prod" (v "dg" - cN t + cN i),
          (if fi = 1 then "tc" ::= v "ta" else gfMulS P "m" "tc" (v "ta") (.const fi)),
          st "prod" (v "dg" - cN t + cN i) (v "tb" ^^^ v "tc")]))),
      forR "i" 0 (cN t) (block [ld "ta" "prod" (v "i"), st "Mx" (mx P (v "cc") (v "i")) (v "ta")])]),
    -- Gauss–Jordan elimination on rows 0..t, columns 0..t (column t is β^t)
    "okI" ::= 1,
    forR "j" 0 (cN t) (block [
      forR "k" (v "j" + 1) (cN t) (block [
        ld "ta" "Mx" (mx P (v "j") (v "j")),
        "mk" ::= (0 : Exp) - isZero (v "ta"),
        forR "cc" (v "j") (cN (t + 1)) (block [
          ld "ta" "Mx" (mx P (v "cc") (v "j")),
          ld "tb" "Mx" (mx P (v "cc") (v "k")),
          st "Mx" (mx P (v "cc") (v "j")) (v "ta" ^^^ (v "tb" &&& v "mk"))])]),
      ld "ta" "Mx" (mx P (v "j") (v "j")),
      "okI" ::= v "okI" &&& ((1 : Exp) - isZero (v "ta")),
      gfInvS P "v" "inv" (v "ta"),
      forR "cc" (v "j") (cN (t + 1)) (block [
        ld "ta" "Mx" (mx P (v "cc") (v "j")),
        gfMulS P "m" "ta" (v "ta") (v "inv"),
        st "Mx" (mx P (v "cc") (v "j")) (v "ta")]),
      forR "k" 0 (cN t) (ifNZ ((1 : Exp) - eqBit (v "k") (v "j")) (block [
        ld "tt" "Mx" (mx P (v "j") (v "k")),
        forR "cc" (v "j") (cN (t + 1)) (block [
          ld "ta" "Mx" (mx P (v "cc") (v "j")),
          gfMulS P "m" "ta" (v "ta") (v "tt"),
          ld "tb" "Mx" (mx P (v "cc") (v "k")),
          st "Mx" (mx P (v "cc") (v "k")) (v "tb" ^^^ v "ta")])]) .skip)]),
    forR "i" 0 (cN t) (block [ld "ta" "Mx" (mx P (cN t) (v "i")), st "g" (v "i") (v "ta")]),
    st "g" (cN t) 1]

/-- [spec] Section 4.2, steps 1–2: `Mat` gets the binary form of `h_{i,j} = α_j^i / g(α_j)`,
row `i·m + b` holding bit `b`, packed 64 columns a word. `L[j] = α_j = bitrev(π(j))`. -/
def fillMatrix (P : Params) : Stmt :=
  let W := (rowWords P)
  block [
    forR "i" 0 (cN P.n) (block [ld "ta" "pi" (v "i"), st "L" (v "i") (bitrevE P.m (v "ta"))]),
    forR "i" 0 (cN (P.mt * W)) (st "Mat" (v "i") 0),
    forR "j" 0 (cN P.n) (block [
      ld "ta" "L" (v "j"),
      hornerS P "m" "k" "u" "g" P.t (v "ta"),
      gfInvS P "v" "h" (v "u"),
      "wj" ::= v "j" >>> 6,
      "bj" ::= v "j" &&& 63,
      forR "i" 0 (cN P.t) (block [
        forR "b" 0 (cN P.m) (block [
          "ix" ::= (v "i" * cN P.m + v "b") * cN W + v "wj",
          ld "tb" "Mat" (v "ix"),
          st "Mat" (v "ix") (v "tb" ||| (((v "h" >>> v "b") &&& 1) <<< v "bj"))]),
        gfMulS P "m" "h" (v "h") (v "ta")])])]

/-! ### Gauss–Jordan elimination

Column `r` is made a unit vector for `r = 0, 1, …, mt − 1` ([spec] Section 4.2, step 3; for
the f variants `movColumns` runs between pivots `mt − µ − 1` and `mt − µ`), eight pivots at a
time; `okM` records whether every pivot was found. Words before the pivot's word are zero in
all rows involved whenever all previous pivots were found, so only words `⌊r/64⌋, …` are
touched. For the block of rows
`r, …, r + 7` (in one word, as `r` is a multiple of 8):

- Step A, for `i = 0, …, 7` and pivot `p = r + i`: repair row `p` if it has a 0 in column `p`
  by adding the first later row with a 1 there, reduce row `p` by the block's earlier pivot
  rows, and clear column `p` in the other rows of the block. Rows below the block have not
  been reduced by the block's earlier pivots yet; their bit in column `p` after that reduction
  is computed on their pivot word alone (the block's pivot rows are an identity on columns
  `r, …, p − 1`), and the repair adds the unreduced row, which the reduction by the earlier
  pivot rows then corrects. The repair is one-hot: the masks are computed first on pivot words,
  then row `p` accumulates the masked rows word by word.
- Step B: every row outside the block adds the block rows selected by its bits in columns
  `r, …, r + 7` (read before any change), word by word, with the eight block words in
  variables. -/

/-- `x` with the block's earlier pivot rows `0..i` (pivot words in `pw0`, …) added where `x`
has a 1 in their pivot column. -/
def trueWord (x : Exp) (i : Nat) : Exp :=
  (List.range i).foldl (fun acc j =>
    acc ^^^ (v ("pw" ++ toString j) &&& ((0 : Exp) - ((x >>> (v "bt" + cN j)) &&& 1)))) x

/-- `row dst += row src` under mask `mk`, words `w, …` (`dstB`, `srcB` the rows' first cells). -/
def rowAdd (P : Params) (dstB srcB : Exp) : Stmt := block [
  "dk" ::= srcB - dstB,
  forR "ia" (dstB + v "w") (dstB + cN (rowWords P)) (block [
    ld "ta" "Mat" (v "ia" + v "dk"),
    ld "tb" "Mat" (v "ia"),
    st "Mat" (v "ia") (v "tb" ^^^ (v "ta" &&& v "mk"))])]

/-- Step A for pivot `r + i`. -/
def pivotStep (P : Params) (i : Nat) : Stmt :=
  let W := rowWords P
  block [
    "p" ::= v "r" + cN i,
    "pb" ::= v "p" * cN W,
    block ((List.range i).map fun j => ld ("pw" ++ toString j) "Mat" ((v "r" + cN j) * cN W + v "w")),
    ld "tb" "Mat" (v "pb" + v "w"),
    "lack" ::= ((trueWord (v "tb") i >>> (v "bt" + cN i)) &&& 1) ^^^ 1,
    -- one-hot masks: the first later row with a 1 in column p, if row p has a 0 there
    "fnd" ::= 0,
    forR "k" (v "p" + 1) (cN P.mt) (block [
      ld "ta" "Mat" (v "k" * cN W + v "w"),
      "tk" ::= (trueWord (v "ta") i >>> (v "bt" + cN i)) &&& 1,
      st "msk" (v "k") ((0 : Exp) - (v "lack" &&& v "tk" &&& (v "fnd" ^^^ 1))),
      "fnd" ::= v "fnd" ||| v "tk"]),
    forR "cc" (v "w") (cN W) (block [
      ld "acc" "Mat" (v "pb" + v "cc"),
      forR "k" (v "p" + 1) (cN P.mt) (block [
        ld "ta" "Mat" (v "k" * cN W + v "cc"),
        ld "mk" "msk" (v "k"),
        "acc" ::= v "acc" ^^^ (v "ta" &&& v "mk")]),
      st "Mat" (v "pb" + v "cc") (v "acc")]),
    -- reduce row p by the earlier pivot rows of the block
    block ((List.range i).map fun j => block [
      ld "tb" "Mat" (v "pb" + v "w"),
      "mk" ::= (0 : Exp) - ((v "tb" >>> (v "bt" + cN j)) &&& 1),
      rowAdd P (v "pb") ((v "r" + cN j) * cN W)]),
    ld "tb" "Mat" (v "pb" + v "w"),
    "okM" ::= v "okM" &&& ((v "tb" >>> (v "bt" + cN i)) &&& 1),
    -- clear column p in the other rows of the block
    block (((List.range 8).filter (· ≠ i)).map fun q => block [
      "qb" ::= (v "r" + cN q) * cN W,
      ld "tb" "Mat" (v "qb" + v "w"),
      "mk" ::= (0 : Exp) - ((v "tb" >>> (v "bt" + cN i)) &&& 1),
      rowAdd P (v "qb") (v "pb")])]

/-- Gauss–Jordan elimination of the pivots `r0, …, r1 − 1` (multiples of 8), in blocks. -/
def geBlocks (P : Params) (r0 r1 : Nat) : Stmt :=
  let W := rowWords P
  forR "blk" (cN (r0 / 8)) (cN (r1 / 8)) (block [
    "r" ::= v "blk" <<< 3,
    "w" ::= v "r" >>> 6,
    "bt" ::= v "r" &&& 63,
    block ((List.range 8).map (pivotStep P)),
    -- step B
    forR "k" 0 (cN P.mt) (block [
      ld "ta" "Mat" (v "k" * cN W + v "w"),
      st "bits" (v "k") ((v "ta" >>> v "bt") &&& 0xFF)]),
    forR "k" (v "r") (v "r" + 8) (st "bits" (v "k") 0),
    forR "cc" (v "w") (cN W) (block [
      block ((List.range 8).map fun q => ld ("q" ++ toString q) "Mat" ((v "r" + cN q) * cN W + v "cc")),
      forR "k" 0 (cN P.mt) (block [
        "ix" ::= v "k" * cN W + v "cc",
        ld "ta" "Mat" (v "ix"),
        ld "tb" "bits" (v "k"),
        st "Mat" (v "ix") ((List.range 8).foldl (fun acc q =>
          acc ^^^ (v ("q" ++ toString q) &&& ((0 : Exp) - ((v "tb" >>> cN q) &&& 1)))) (v "ta"))])])])

/-- The 64 bits of row `kb/W` starting at column `mt − µ` into `dst`. -/
def windowLoad (P : Params) (dst : Var) : Stmt :=
  let col := P.mt - P.mu
  let w0 := col / 64
  let sh := col % 64
  block [
    ld "ta" "Mat" (v "kb" + cN w0),
    if sh = 0 then dst ::= v "ta" else block [
      ld "tb" "Mat" (v "kb" + cN (w0 + 1)),
      dst ::= (v "ta" >>> cN sh) ||| (v "tb" <<< cN (64 - sh))]]

def windowStore (P : Params) (src : Var) : Stmt :=
  let col := P.mt - P.mu
  let w0 := col / 64
  let sh := col % 64
  if sh = 0 then st "Mat" (v "kb" + cN w0) (v src) else block [
    ld "ta" "Mat" (v "kb" + cN w0),
    ld "tb" "Mat" (v "kb" + cN (w0 + 1)),
    st "Mat" (v "kb" + cN w0) ((v "ta" &&& .const ((1 <<< sh.toUInt64) - 1)) ||| (v src <<< cN sh)),
    st "Mat" (v "kb" + cN (w0 + 1)) ((v "tb" &&& .const (~~~((1 <<< sh.toUInt64) - 1))) |||
      (v src >>> cN (64 - sh)))]

/-- [spec] Section 4.2 for `(µ, ν) = (32, 64)`, run when rows `0, …, mt − 33` are reduced:
the pivot columns `c_{mt−32+j} = mt − 32 + cz[j]` of the last 32 rows within the window of
64 columns from `mt − 32` (fail if there are fewer than 32), the column selections `piv`
(bit `cz[j]` set), then the swaps of step 5 on `pi` and on the columns of `Mat`. -/
def movColumns (P : Params) : Stmt :=
  let r0 := P.mt - 32
  block [
    forR "i" 0 32 (block ["kb" ::= (v "i" + cN r0) * cN (rowWords P), windowLoad P "tw", st "buf" (v "i") (v "tw")]),
    "piv" ::= 0,
    forR "i" 0 32 (block [
      "tt" ::= 0,
      forR "j" (v "i") 32 (block [ld "ta" "buf" (v "j"), "tt" ::= v "tt" ||| v "ta"]),
      "okM" ::= v "okM" &&& ((1 : Exp) - isZero (v "tt")),
      -- cz = number of trailing zeros of tt
      "cz" ::= 0, "seen" ::= 0,
      forR "b" 0 64 (block [
        "seen" ::= v "seen" ||| ((v "tt" >>> v "b") &&& 1),
        "cz" ::= v "cz" + ((1 : Exp) - v "seen")]),
      st "czl" (v "i") (v "cz"),
      "piv" ::= v "piv" ||| ((1 : Exp) <<< v "cz"),
      forR "j" (v "i" + 1) 32 (block [
        ld "ta" "buf" (v "i"), ld "tb" "buf" (v "j"),
        st "buf" (v "i") (v "ta" ^^^ (v "tb" &&& (((v "ta" >>> v "cz") &&& 1) - 1)))]),
      forR "j" (v "i" + 1) 32 (block [
        ld "ta" "buf" (v "i"), ld "tb" "buf" (v "j"),
        st "buf" (v "j") (v "tb" ^^^ (v "ta" &&& ((0 : Exp) - ((v "tb" >>> v "cz") &&& 1))))])]),
    -- step 5 on the support: swap π(mt − 32 + j) and π(mt − 32 + cz[j]), j = 0, 1, …
    forR "j" 0 32 (block [
      ld "cz" "czl" (v "j"),
      forR "k" (v "j" + 1) 64 (block [
        ld "ta" "pi" (cN r0 + v "j"), ld "tb" "pi" (cN r0 + v "k"),
        "dd" ::= (v "ta" ^^^ v "tb") &&& ((0 : Exp) - eqBit (v "k") (v "cz")),
        st "pi" (cN r0 + v "j") (v "ta" ^^^ v "dd"),
        st "pi" (cN r0 + v "k") (v "tb" ^^^ v "dd")])]),
    -- step 5 on the matrix: the same column swaps in every row
    forR "i" 0 (cN P.mt) (block [
      "kb" ::= v "i" * cN (rowWords P),
      windowLoad P "tw",
      forR "j" 0 32 (block [
        ld "cz" "czl" (v "j"),
        "dd" ::= ((v "tw" >>> v "j") ^^^ (v "tw" >>> v "cz")) &&& 1,
        "tw" ::= v "tw" ^^^ (v "dd" <<< v "cz") ^^^ (v "dd" <<< v "j")]),
      windowStore P "tw"])]

/-- MatGen ([spec] Section 4.2) after `fillMatrix`: the bit `okM`, `Mat` in systematic form. -/
def matGenS (P : Params) : Stmt := block [
  "okM" ::= 1,
  if P.mu = 0 then geBlocks P 0 P.mt
  else block [geBlocks P 0 (P.mt - P.mu), movColumns P, geBlocks P (P.mt - P.mu) P.mt]]

/-- `KeyGen` with the seed in `seed` ([spec] Section 5.3). -/
def keyGen (P : Params) (fuel : Nat := 1000) : Stmt :=
  let n8 := P.n / 8
  let k8 := P.k / 8
  let foOff := n8
  let irOff := n8 + 4 * P.q
  block [
    st "sb" 0 64,
    forR "i" 0 32 (block [ld "ta" "seed" (v "i"), st "sb" (v "i" + 1) (v "ta")]),
    "go" ::= 1,
    .whl (v "go") fuel (block [
      -- Step 1: E = G(δ) = SHAKE256(64, δ).
      KemImpl.Keccak.shake256 "k_" "sb" 0 33 "E" 0 P.eBytes,
      -- the δ of this attempt goes to the private key
      forR "i" 0 32 (block [ld "ta" "sb" (v "i" + 1), st "sk" (v "i") (v "ta")]),
      -- Steps 4–7.
      fieldOrderingS P foOff,
      irreducibleS P irOff,
      fillMatrix P,
      matGenS P,
      .declassify "okp" (v "okF" &&& v "okI" &&& v "okM"),
      "go" ::= (1 : Exp) - v "okp",
      -- Step 2: δ ← δ' (used only if this attempt failed).
      forR "i" 0 32 (block [ld "ta" "E" (cN (P.eBytes - 32) + v "i"), st "sb" (v "i" + 1) (v "ta")])]),
    -- Step 9: the private key (δ, c, g, α, s).
    (if P.mu = 0 && P.nu = 0 then
      forR "i" 0 8 (st "sk" (v "i" + 32) (select ((0 : Exp) - ltBit (v "i") 4) 0xFF 0))
    else
      forR "i" 0 (cN ((P.nu + 7) / 8)) (st "sk" (v "i" + 32) ((v "piv" >>> (v "i" <<< 3)) &&& 0xFF))),
    forR "i" 0 (cN P.t) (block [
      ld "ta" "g" (v "i"),
      st "sk" (cN (gOff P) + (v "i" <<< 1)) (v "ta" &&& 0xFF),
      st "sk" (cN (gOff P) + (v "i" <<< 1) + 1) (v "ta" >>> 8)]),
    controlBits P,
    forR "i" 0 (cN (cbLen P)) (block ([
      "ta" ::= 0] ++ (List.range 8).map (fun b => block [
        ld "tb" "cb" ((v "i" <<< 3) + cN b),
        "ta" ::= v "ta" ||| (v "tb" <<< cN b)]) ++ [
      st "sk" (cN (cbOff P) + v "i") (v "ta")])),
    forR "i" 0 (cN n8) (block [ld "ta" "E" (v "i"), st "sk" (cN (sOff P) + v "i") (v "ta")]),
    -- the public key: row i of T is columns mt, …, n − 1 of row i
    forR "i" 0 (cN P.mt) (block [
      "kb" ::= v "i" * cN (rowWords P),
      forR "j" 0 (cN k8) (block [
        "pb" ::= cN P.mt + (v "j" <<< 3),
        ld "ta" "Mat" (v "kb" + (v "pb" >>> 6)),
        st "pk" (v "i" * cN k8 + v "j") ((v "ta" >>> (v "pb" &&& 63)) &&& 0xFF)])])]

/-- Key generation: nothing is public but loop counters, values computed from them, and the
declassified success bit of each attempt (`okp`, `go`). -/
def keyGenPolicy : Policy :=
  ⟨["i", "j", "k", "b", "cc", "r", "dg", "wj", "bj", "ix", "w", "bt", "kb", "dk", "ia", "pb", "go", "okp", "blk", "p", "qb",
    "vk"] ++ cbCounters ++ KemImpl.Keccak.counters "k_", []⟩

end KemImpl.McEliece
