import KemImpl.MLKEM.Poly

/-!
# SHA-3 and SHAKE on 25 lane variables

ML-KEM's hashes keep the Keccak state in 25 variables, one per 64-bit lane
(`KemImpl.Keccak.lane q i` for lane `i`), as the X25519 programs keep their limbs. The
permutation `permuteS` runs the 24 rounds of `KemImpl.Keccak.round` on those variables, with the
round constants in a table that `tableS` writes. Input bytes are XORed into the lanes directly
(`xorLanesS`, `xorConstS`) and output bytes are read from them (`extractLanesS`); a lane
variable cannot be indexed by a loop counter, so these builders have one loop over the bytes of
each lane, and the lane is fixed in the program text.

`spongeS`, for G, H, J and PRF, keeps the state in the lanes from the first input block to the
last output block. It runs absorbing and squeezing in a single loop around one `permuteS`:
block `b` XORs in input block `b` (the last one padded), permutes, and from the last input block
on writes an output block. The lengths are fixed when the program is built, so the branches
below test only the loop counter. ML-KEM hashes short inputs many times, and the constant-time
check of a program grows with its text, which is why there is one permutation in the text.

SampleNTT's XOF keeps its state in an array `S` between blocks (`xofAbsorbS`, `xofBlockS`):
each block loads the 25 lanes, permutes them, stores them back and writes the block's 168 bytes
to an array. The state has to outlive the candidate loop that follows each block, the
compaction and the rare branch of `genMatrixS`, and the proof of `genMatrixS`
(`KemImpl/Correct/GenMatrix.lean`) follows the state in `S` across them. The load and the
store are 25 operations each per block.

The output is that of FIPS 202's sponge, as `KemSpec.Keccak.sponge` computes it
(`KemImpl/Correct/Sponge.lean`, `KemImpl/Correct/Xof.lean`).
-/

namespace KemImpl.MLKEM
open CT
open KemImpl.Keccak (lane)

/-! ## The lanes -/

/-- Write the 24 round constants to `T[0 .. 24)`. -/
def tableS (T : Arr) : Stmt := block <|
  (List.range 24).map (fun r => st T (cst r) (.const (KemSpec.Keccak.roundConstant r)))

/-- Keccak-f[1600] (FIPS 202 Algorithm 7) on the lane variables `lane q 0 … lane q 24`: 24
rounds of `KemImpl.Keccak.round`, the round constant of round `r` read from `T[r]`. -/
def permuteS (q : String) (T : Arr) : Stmt :=
  forR (q ++ "ir") 0 24 (KemImpl.Keccak.round q T (q ++ "ir"))

/-- Set the 25 lanes to zero. -/
def zeroLanesS (q : String) : Stmt := block <| (List.range 25).map (fun i => lane q i ::= 0)

/-- Load lane `i` from `S[i]`. -/
def loadLanesS (q : String) (S : Arr) : Stmt := block <|
  (List.range 25).map (fun i => ld (lane q i) S (cst i))

/-- Store lane `i` to `S[i]`. -/
def storeLanesS (q : String) (S : Arr) : Stmt := block <|
  (List.range 25).map (fun i => st S (cst i) (v (lane q i)))

/-- The index of byte `j` of lane `i`, `8 i + j`, with `j` in a variable. -/
def laneIdx (i : Nat) (j : Var) : Exp := if i = 0 then v j else cst (8 * i) + v j

/-- How many of bytes `0 .. n` lane `i` holds: `min 8 (n − 8 i)`. -/
def laneBytes (n i : Nat) : Nat := min 8 (n - 8 * i)

/-- XOR bytes `0 .. n` of `inA[off ..]` into the state (`n ≤ 200`): byte `8 i + j` into bits
`8 j ..` of lane `i`, one loop over `j` for each lane. -/
def xorLanesS (pfx q : String) (inA : Arr) (off : Exp) (n : Nat) : Stmt := block <|
  (List.range ((n + 7) / 8)).map (fun i =>
    forR (pfx ++ "j") 0 (cst (laneBytes n i)) (block [
      ld (pfx ++ "x") inA (addOff off (laneIdx i (pfx ++ "j"))),
      lane q i ::= v (lane q i) ^^^ (v (pfx ++ "x") <<< (v (pfx ++ "j") <<< 3))]))

/-- XOR the constant byte `b` into byte `j` of the state (`j < 200`). -/
def xorConstS (q : String) (j : Nat) (b : UInt64) : Stmt :=
  lane q (j / 8) ::= v (lane q (j / 8)) ^^^ .const (b <<< (8 * (j % 8)).toUInt64)

/-- Write bytes `0 .. n` of the state to `outA[off ..]` (`n ≤ 200`), one loop for each lane. -/
def extractLanesS (pfx q : String) (outA : Arr) (off : Exp) (n : Nat) : Stmt := block <|
  (List.range ((n + 7) / 8)).map (fun i =>
    forR (pfx ++ "j") 0 (cst (laneBytes n i))
      (st outA (addOff off (laneIdx i (pfx ++ "j")))
        ((v (lane q i) >>> (v (pfx ++ "j") <<< 3)) &&& 0xFF)))

/-- The variables `permuteS q` writes: the lanes, θ's `c` and `d`, the `b` of ρ and π, the round
constant and the round counter. -/
def permuteVars (q : String) : List Var :=
  (List.range 25).map (lane q) ++ (List.range 5).map (fun x => q ++ "c" ++ toString x) ++
    (List.range 5).map (fun x => q ++ "d" ++ toString x) ++
    (List.range 25).map (fun i => q ++ "b" ++ toString i) ++ [q ++ "rc", q ++ "ir"]

/-! ## The sponge -/

/-- FIPS 202 sponge: `outLen` bytes of `Keccak[2·(200 − rate)]` with domain bits `ds` on
`inLen` bytes. Block `b` for `b < full + nOut`, where `full = ⌊inLen / rate⌋` blocks are full
and `nOut = ⌈outLen / rate⌉`: XOR input block `b` if `b < full`, the last partial block and the
padding if `b = full`; permute; write output block `b − full` if `b ≥ full`. The state is in the
lanes `lane (pfx ++ "f") i`; `T` holds the round constants. -/
def spongeS (pfx : String) (T : Arr) (rate : Nat) (ds : UInt64) (inA : Arr) (inOff : Exp)
    (inLen : Nat) (outA : Arr) (outOff : Exp) (outLen : Nat) : Stmt :=
  let full := inLen / rate
  let rest := inLen % rate
  let nOut := (outLen + rate - 1) / rate
  let lastOut := outLen - (nOut - 1) * rate
  let q := pfx ++ "f"
  let b := pfx ++ "b"
  let blkOff := fun (base : Exp) (k : Nat) =>
    addOff base ((if k = 0 then v b else v b - cst k) * cst rate)
  block [
    tableS T,
    zeroLanesS q,
    forR b 0 (cst (full + nOut)) (block [
      ifNZ (ltBit (v b) (cst full)) (xorLanesS pfx q inA (blkOff inOff 0) rate) .skip,
      ifNZ (eqBit (v b) (cst full)) (block [
        xorLanesS pfx q inA (addOff inOff (cst (full * rate))) rest,
        xorConstS q rest ds,
        xorConstS q (rate - 1) 0x80]) .skip,
      permuteS q T,
      ifNZ (((1 : Exp) - ltBit (v b) (cst full)) &&& ltBit (v b) (cst (full + nOut - 1)))
        (extractLanesS pfx q outA (blkOff outOff full) rate) .skip,
      ifNZ (eqBit (v b) (cst (full + nOut - 1)))
        (extractLanesS pfx q outA (addOff outOff (cst ((nOut - 1) * rate))) lastOut) .skip])]

/-- H = SHA3-256 (4.4). `T` holds the round constants. -/
def sha3_256S (pfx : String) (T inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp) :=
  spongeS pfx T 136 0x06 inA inOff inLen outA outOff 32
/-- G = SHA3-512 (4.5). -/
def sha3_512S (pfx : String) (T inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp) :=
  spongeS pfx T 72 0x06 inA inOff inLen outA outOff 64
/-- SHAKE256, for J (4.4) and PRF (4.3). -/
def shake256S (pfx : String) (T inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp)
    (outLen : Nat) := spongeS pfx T 136 0x1F inA inOff inLen outA outOff outLen

/-! ## The XOF of SampleNTT -/

/-- Write the round-constant table `xofBlockS pfx` reads (`pfx ++ "K"`, for the prefix
`pfx ++ "f"` of the lanes). -/
def keccakTablesS (pfx : String) : Stmt := tableS (pfx ++ "K")

/-- XOF.Init and XOF.Absorb (§4.1) of `inLen < 168` bytes: zero the state, XOR in the input and
the SHAKE128 padding, store the lanes to `S[0 .. 25)`. The first `XOF.Squeeze` block is then
`keccakF` of the state. -/
def xofAbsorbS (pfx : String) (S inA : Arr) (inOff : Exp) (inLen : Nat) : Stmt := block [
  zeroLanesS (pfx ++ "f"),
  xorLanesS pfx (pfx ++ "f") inA inOff inLen,
  xorConstS (pfx ++ "f") inLen 0x1F,
  xorConstS (pfx ++ "f") 167 0x80,
  storeLanesS (pfx ++ "f") S]

/-- The next 168-byte block of XOF output, to `outA[0 ..)`: load the lanes from `S[0 .. 25)`,
permute, store them back, write bytes `0 .. 168` of the state. Needs
`keccakTablesS (pfx ++ "f")` to have run. -/
def xofBlockS (pfx : String) (S outA : Arr) : Stmt := block [
  loadLanesS (pfx ++ "f") S,
  permuteS (pfx ++ "f") (pfx ++ "f" ++ "K"),
  storeLanesS (pfx ++ "f") S,
  extractLanesS pfx (pfx ++ "f") outA 0 168]

/-- The variables and arrays of `xofAbsorbS pfx` and `xofBlockS pfx` besides the state and the
output. -/
def xofVars (pfx : String) : List Var := ["j", "x"].map (pfx ++ ·) ++ permuteVars (pfx ++ "f")
def xofArrs (pfx : String) : List Arr := [pfx ++ "f" ++ "K"]

/-! ## Byte loops on a state array

`KemImpl.Keccak`'s sponge, which the other families use, keeps its state in an array and
moves one byte at a time between it and the input and output. These are its two byte loops;
the proof that it computes the sponge (`KemImpl/Correct/FrodoSponge.lean`) reads it through
them. -/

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

end KemImpl.MLKEM
