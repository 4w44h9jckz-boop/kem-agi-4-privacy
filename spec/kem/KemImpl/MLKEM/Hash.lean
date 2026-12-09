import KemImpl.MLKEM.Poly

/-!
# SHA-3 and SHAKE with one Keccak-f in the program text

`KemImpl.Keccak.sponge` writes a Keccak-f for the absorbing loop, one for the squeezing loop
and one for a last partial block, even when a loop runs zero times. ML-KEM hashes short inputs
many times, and the constant-time check of a program grows with its text, so this sponge runs
absorbing and squeezing in a single loop around one `KemImpl.Keccak.keccakF`: block `b`
XORs in input block `b` (the last one padded), permutes, and from the last input block on
writes an output block. The lengths are fixed when the program is built, so the branches
below test only the loop counter.

The output is that of FIPS 202's sponge, as `KemSpec.Keccak.sponge` computes it: the check
compares both on the test vectors through the ML-KEM programs.
-/

namespace KemImpl.MLKEM
open CT

/-- Every variable `spongeS pfx` and `xofS pfx` use: their own and those of Keccak-f with
prefix `pfx ++ "f"`. -/
def spongeVars (pfx : String) : List Var :=
  let f := pfx ++ "f"
  ["b", "j", "x", "l", "z"].map (pfx ++ ·) ++
  (List.range 25).map (fun i => f ++ "a" ++ toString i) ++
  (List.range 5).map (fun i => f ++ "c" ++ toString i) ++
  (List.range 5).map (fun i => f ++ "d" ++ toString i) ++
  (List.range 25).map (fun i => f ++ "b" ++ toString i) ++
  [f ++ "rc", f ++ "ir"]

/-- The array of round constants of `spongeS pfx`. -/
def spongeRC (pfx : String) : Arr := pfx ++ "fRC"

/-- `S[j/8] ^= byte << 8 (j mod 8)` for `j < n`, bytes from `inA[off ..]`. -/
def xorBytesS (pfx : String) (S : Arr) (inA : Arr) (off : Exp) (n : Nat) : Stmt :=
  forR (pfx ++ "j") 0 (cst n) (block [
    ld (pfx ++ "x") inA (addOff off (v (pfx ++ "j"))),
    KemImpl.Keccak.xorByte pfx S (v (pfx ++ "j")) (v (pfx ++ "x"))])

/-- Write `n` bytes of the state to `outA[off ..]`. -/
def extractS (pfx : String) (S : Arr) (outA : Arr) (off : Exp) (n : Nat) : Stmt :=
  forR (pfx ++ "j") 0 (cst n) (block [
    ld (pfx ++ "l") S (v (pfx ++ "j") >>> 3),
    st outA (addOff off (v (pfx ++ "j")))
      ((v (pfx ++ "l") >>> ((v (pfx ++ "j") &&& 7) <<< 3)) &&& 0xFF)])

/-- FIPS 202 sponge: `outLen` bytes of `Keccak[2·(200 − rate)]` with domain bits `ds` on
`inLen` bytes. Block `b` for `b < full + nOut`, where `full = ⌊inLen / rate⌋` blocks are full
and `nOut = ⌈outLen / rate⌉`: XOR input block `b` if `b < full`, the last partial block and the
padding if `b = full`; permute; write output block `b − full` if `b ≥ full`. -/
def spongeS (pfx : String) (S : Arr) (rate : Nat) (ds : UInt64) (inA : Arr) (inOff : Exp)
    (inLen : Nat) (outA : Arr) (outOff : Exp) (outLen : Nat) : Stmt :=
  let full := inLen / rate
  let rest := inLen % rate
  let nOut := (outLen + rate - 1) / rate
  let lastOut := outLen - (nOut - 1) * rate
  let b := pfx ++ "b"
  let blkOff := fun (base : Exp) (k : Nat) =>
    addOff base ((if k = 0 then v b else v b - cst k) * cst rate)
  block [
    forR (pfx ++ "z") 0 25 (st S (v (pfx ++ "z")) 0),
    forR b 0 (cst (full + nOut)) (block [
      ifNZ (ltBit (v b) (cst full)) (xorBytesS pfx S inA (blkOff inOff 0) rate) .skip,
      ifNZ (eqBit (v b) (cst full)) (block [
        xorBytesS pfx S inA (addOff inOff (cst (full * rate))) rest,
        KemImpl.Keccak.xorByte pfx S (cst rest) (.const ds),
        KemImpl.Keccak.xorByte pfx S (cst (rate - 1)) 0x80]) .skip,
      KemImpl.Keccak.keccakF (pfx ++ "f") S,
      ifNZ (((1 : Exp) - ltBit (v b) (cst full)) &&& ltBit (v b) (cst (full + nOut - 1)))
        (extractS pfx S outA (blkOff outOff full) rate) .skip,
      ifNZ (eqBit (v b) (cst (full + nOut - 1)))
        (extractS pfx S outA (addOff outOff (cst ((nOut - 1) * rate))) lastOut) .skip])]

/-- H = SHA3-256 (4.4). -/
def sha3_256S (pfx : String) (S inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp) :=
  spongeS pfx S 136 0x06 inA inOff inLen outA outOff 32
/-- G = SHA3-512 (4.5). -/
def sha3_512S (pfx : String) (S inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp) :=
  spongeS pfx S 72 0x06 inA inOff inLen outA outOff 64
/-- SHAKE256, for J (4.4) and PRF (4.3). -/
def shake256S (pfx : String) (S inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp)
    (outLen : Nat) := spongeS pfx S 136 0x1F inA inOff inLen outA outOff outLen

/-! ## The XOF of SampleNTT

SampleNTT's XOF state is public (it is computed from `ρ`), so every variable its permutation
uses is in the policies. `keccakLoopS` computes Keccak-f[1600] with loops over the state array
and a few variables (the unrolled `KemImpl.Keccak.keccakF` uses 63), with the ρ offsets, π
destinations and round constants in tables. -/

/-- π destination of lane `i = x + 5y`: `B[y, 2x + 3y] = rot(A[x, y], r[x, y])`. -/
def piDest (i : Nat) : Nat := KemSpec.Keccak.idx (i / 5) (2 * (i % 5) + 3 * (i / 5))

/-- Write the tables `keccakLoopS pfx` reads. -/
def keccakTablesS (pfx : String) : Stmt := block <|
  (List.range 25).map (fun i => st (pfx ++ "R") (cst i) (cst KemSpec.Keccak.rhoOffsets[i]!)) ++
  (List.range 25).map (fun i => st (pfx ++ "P") (cst i) (cst (piDest i))) ++
  (List.range 24).map (fun r => st (pfx ++ "K") (cst r) (.const (KemSpec.Keccak.roundConstant r)))

/-- Keccak-f[1600] on the 25 lanes of `S` (lane `x + 5y` at index `x + 5y`), FIPS 202
Algorithm 7: θ, ρ and π, χ, ι for 24 rounds. Indices are functions of loop counters. -/
def keccakLoopS (pfx : String) (S : Arr) : Stmt :=
  let C := pfx ++ "C"; let B := pfx ++ "B"; let R := pfx ++ "R"; let P := pfx ++ "P"
  let K := pfx ++ "K"
  let r := pfx ++ "r"; let x := pfx ++ "x"; let y := pfx ++ "y"; let i := pfx ++ "i"
  let t := pfx ++ "t"; let u := pfx ++ "u"; let w := pfx ++ "w"; let o := pfx ++ "o"
  let lane := fun (xe ye : Exp) => xe + ye * 5
  forR r 0 24 (block [
    -- θ: C[x] = ⊕_y A[x, y]; A[x, y] ^= C[x − 1] ⊕ rot(C[x + 1], 1)
    forR x 0 5 (block <|
      [ld t S (v x)] ++
      (List.range 4).map (fun j => block [ld u S (v x + cst (5 * (j + 1))), t ::= v t ^^^ v u]) ++
      [st C (v x) (v t)]),
    forR x 0 5 (block [
      ld t C ((v x + 4) % 5),
      ld u C ((v x + 1) % 5),
      t ::= v t ^^^ ((v u <<< 1) ||| (v u >>> 63)),
      forR y 0 5 (block [ld w S (lane (v x) (v y)), st S (lane (v x) (v y)) (v w ^^^ v t)])]),
    -- ρ and π: B[π(i)] = rot(A[i], ρ(i)); a rotation by 0 gives (t <<< 0) ||| (t >>> 0) = t
    forR i 0 25 (block [
      ld t S (v i),
      ld o R (v i),
      ld w P (v i),
      st B (v w) ((v t <<< v o) ||| (v t >>> ((64 : Exp) - v o)))]),
    -- χ: A[x, y] = B[x, y] ⊕ (¬B[x + 1, y] ∧ B[x + 2, y])
    forR y 0 5 (forR x 0 5 (block [
      ld t B (lane (v x) (v y)),
      ld u B (lane ((v x + 1) % 5) (v y)),
      ld w B (lane ((v x + 2) % 5) (v y)),
      st S (lane (v x) (v y)) (v t ^^^ ((~~~v u) &&& v w))])),
    -- ι
    ld t K (v r),
    ld u S 0,
    st S 0 (v u ^^^ v t)])

/-- The variables of `keccakLoopS pfx`, and its arrays. -/
def keccakLoopVars (pfx : String) : List Var := ["r", "x", "y", "i", "t", "u", "w", "o"].map (pfx ++ ·)
def keccakLoopArrs (pfx : String) : List Arr := ["C", "B", "R", "P", "K"].map (pfx ++ ·)

/-- XOF.Init and XOF.Absorb (§4.1) of `inLen < 168` bytes: zero the state, XOR in the input and
the SHAKE128 padding. The first `XOF.Squeeze` block is then `keccakF` of the state. -/
def xofAbsorbS (pfx : String) (S inA : Arr) (inOff : Exp) (inLen : Nat) : Stmt := block [
  forR (pfx ++ "z") 0 25 (st S (v (pfx ++ "z")) 0),
  xorBytesS pfx S inA inOff inLen,
  KemImpl.Keccak.xorByte pfx S (cst inLen) 0x1F,
  KemImpl.Keccak.xorByte pfx S 167 0x80]

/-- The next 168-byte block of XOF output, to `outA[0 ..)`. Needs `keccakTablesS (pfx ++ "f")`
to have run. -/
def xofBlockS (pfx : String) (S outA : Arr) : Stmt := block [
  keccakLoopS (pfx ++ "f") S,
  extractS pfx S outA 0 168]

/-- The variables and arrays of `xofAbsorbS pfx` and `xofBlockS pfx`. -/
def xofVars (pfx : String) : List Var := ["z", "j", "x", "l"].map (pfx ++ ·) ++ keccakLoopVars (pfx ++ "f")
def xofArrs (pfx : String) : List Arr := keccakLoopArrs (pfx ++ "f")

end KemImpl.MLKEM
