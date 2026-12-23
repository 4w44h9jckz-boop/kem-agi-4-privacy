import KemImpl.MLKEM.Hash

/-!
# ML-KEM sampling in the constant-time language

`genMatrixS` expands the seed `ρ` into the matrix `Â` (SampleNTT, Algorithm 7) without
branching on `ρ` or on anything computed from it, and without using such values as indices.
`ρ` is part of the encapsulation key, but a stealth-address receiver's encapsulation key is not
meant to be public: a sampler whose timing depends on `ρ` lets someone who times a sender's
machine learn whom the sender pays (`REVIEW.md`).

For each entry it squeezes a fixed `sampleBlocks = 5` SHAKE128 blocks (560 candidates) and
compacts the accepted candidates obliviously: every candidate gets a slot holding its value,
an acceptance bit and its displacement (the number of rejected candidates before it), and ten
rounds move each accepted candidate down by `2^r` in round `r` when bit `r` of its displacement
is set. The memory accesses of each round are fixed; what moves is chosen with masks. Accepted
candidates never collide: for accepted `i < j` with displacements `dᵢ ≤ dⱼ`, `dⱼ − dᵢ ≤ j − i − 1`,
so after round `r` their positions `i − (dᵢ mod 2^(r+1))` and `j − (dⱼ mod 2^(r+1))` differ. After
the last round the first 256 accepted candidates, in order, are in the first 256 slots, which is
what Algorithm 7 returns.

Fewer than 256 of the 560 candidates are below `q` with probability `2^-261.2` per entry
(FIPS 203 Appendix B, Table 4, gives `2^-261` for 280 iterations). Only then does the program
continue as Algorithm 7 does, squeezing more blocks; it first publishes the bit that says so
with `declassify`, and in that branch it publishes the count and the further candidates. Where
`ρ` is public these are public values, and the theorems are plain `ConstantTime`
(`CT.ConstantTime.of_checkPub`); where `ρ` is secret, two runs' traces are equal or differ first
at that bit.

`prfCbdS` samples noise polynomials, `SamplePolyCBD_η(PRF_η(s, N))` (Algorithm 8, (4.3)), from a
secret seed with no branch and no secret-dependent index.
-/

namespace KemImpl.MLKEM
open CT

/-- Upper bound on the number of further SHAKE128 blocks SampleNTT squeezes in the rare case
that the first `sampleBlocks` give fewer than 256 coefficients: `1024` blocks are `57344`
three-byte iterations, far above the 280 that FIPS 203 Appendix B (Table 4) allows as the least
limit. That loop stops as soon as 256 coefficients are accepted. -/
def sampleFuel : Nat := 1024

/-- SHAKE128 blocks squeezed for every entry of `Â`: 5 blocks are 840 bytes, 280 three-byte
groups, 560 candidates. -/
def sampleBlocks : Nat := 5

/-- `Â[i, j] := SampleNTT(ρ ‖ j ‖ i)` for `i, j < k` (Algorithm 13 steps 3–7, Algorithm 14
steps 4–8), written to `A[256 (k i + j) ..]`. Each 168-byte SHAKE128 block holds 56 three-byte
groups, each giving two candidates `d₁, d₂` (Algorithm 7 steps 5–15); a candidate is accepted if
it is below `q`. `nb` blocks are squeezed first (`sampleBlocks`; the checks also run smaller
values, which take the rare branch on every entry). Slot word: value in bits 0–11, displacement
in bits 16–25, acceptance in bit 31; a rejected candidate's slot is 0. -/
def genMatrixS (pfx : String) (k : Nat) (rho : Loc) (A : Arr) (nb : Nat := sampleBlocks) :
    Stmt :=
  let B := pfx ++ "B"; let C := pfx ++ "C"; let S := pfx ++ "S"; let W := pfx ++ "W"
  let h := pfx ++ "h"
  let i := pfx ++ "i"; let j := pfx ++ "j"; let o := pfx ++ "o"; let blk := pfx ++ "k"
  let t := pfx ++ "t"; let r := pfx ++ "r"; let s := pfx ++ "s"
  let b0 := pfx ++ "b0"; let b1 := pfx ++ "b1"; let b2 := pfx ++ "b2"
  let e := pfx ++ "e"; let a := pfx ++ "a"; let cn := pfx ++ "c"
  let x := pfx ++ "x"; let y := pfx ++ "y"
  let sf := pfx ++ "f"; let n := pfx ++ "n"; let d1 := pfx ++ "d1"; let d2 := pfx ++ "d2"
  let N := 112 * nb
  -- rounds: `2^R ≥ N`, above every displacement
  let R := Nat.log2 (N - 1) + 1
  let cand1 : Exp := v b0 ||| ((v b1 &&& 15) <<< 8)
  let cand2 : Exp := (v b1 >>> 4) ||| (v b2 <<< 4)
  -- the slot of candidate number `ci` (public), value `d`
  let slot := fun (ci d : Exp) => block [
    e ::= d,
    a ::= ltBit (v e) qE,
    st W ci (((0 : Exp) - v a) &&& (((1 : Exp) <<< 31) ||| ((ci - v cn) <<< 16) ||| v e)),
    cn ::= v cn + v a]
  let sh : Exp := (1 : Exp) <<< v r
  -- 1 if slot word `z` holds an accepted candidate that stays in round `r`, or that moves
  let stays := fun (z : Exp) => (z >>> 31) &&& ((z >>> (v r + 16)) ^^^ 1) &&& 1
  let moves := fun (z : Exp) => (z >>> 31) &&& (z >>> (v r + 16)) &&& 1
  let keep := fun (d : Var) =>
    ifNZ (ltBit (v d) qE &&& ltBit (v n) 256) (block [st A (v o + v n) (v d), n ::= v n + 1]) .skip
  block [
    keccakTablesS (h ++ "f"),
    copyS (pfx ++ "p") ⟨B, 0⟩ rho 32,
    forR i 0 (cst k) (forR j 0 (cst k) (block [
      st B 32 (v j),
      st B 33 (v i),
      xofAbsorbS h S B 0 34,
      o ::= ((v i * cst k) + v j) <<< 8,
      cn ::= 0,
      forR blk 0 (cst nb) (block [
        xofBlockS h S C,
        forR t 0 56 (block [
          ld b0 C (v t * 3),
          ld b1 C (v t * 3 + 1),
          ld b2 C (v t * 3 + 2),
          slot (v blk * 112 + v t * 2) cand1,
          slot (v blk * 112 + v t * 2 + 1) cand2])]),
      -- compaction: in round `r`, slot `s` takes the candidate at `s + 2^r` if it moves, else
      -- keeps its own if that stays, else becomes empty; ascending `s` reads only old cells
      forR r 0 (cst R) (block [
        forR s 0 (cst N - sh) (block [
          ld x W (v s),
          ld y W (v s + sh),
          st W (v s) ((v y &&& ((0 : Exp) - moves (v y))) ||| (v x &&& ((0 : Exp) - stays (v x))))]),
        forR s (cst N - sh) (cst N) (block [
          ld x W (v s),
          st W (v s) (v x &&& ((0 : Exp) - stays (v x)))])]),
      -- the first 256 slots, or all `N` if there are fewer (only in the checks' runs with fewer
      -- than three blocks; the rare branch then writes the rest)
      forR s 0 (cst (min 256 N)) (block [ld x W (v s), st A (v o + v s) (v x &&& 0xFFF)]),
      -- fewer than 256 accepted: publish that, then continue as Algorithm 7 does
      .declassify sf (ltBit (v cn) 256),
      ifNZ (v sf) (block [
        .declassify n (v cn),
        .whl (ltBit (v n) 256) sampleFuel (block [
          xofBlockS h S C,
          forR t 0 56 (block [
            ld b0 C (v t * 3),
            ld b1 C (v t * 3 + 1),
            ld b2 C (v t * 3 + 2),
            .declassify d1 cand1,
            .declassify d2 cand2,
            keep d1,
            keep d2])])]) .skip]))]

/-- The public variables of `genMatrixS pfx` besides its loop counters, where `ρ` is public:
everything it computes. -/
def genMatrixPub (pfx : String) : List Var :=
  (["o", "b0", "b1", "b2", "e", "a", "c", "x", "y", "f", "n", "d1", "d2", "px"].map (pfx ++ ·)) ++
    xofVars (pfx ++ "h")

/-- The public arrays of `genMatrixS pfx` where `ρ` is public (besides `ρ`'s array and the
output). -/
def genMatrixPubArrs (pfx : String) : List Arr :=
  ["B", "C", "S", "W"].map (pfx ++ ·) ++ xofArrs (pfx ++ "h")

/-- The public variables of `genMatrixS pfx` besides its loop counters, where `ρ` is secret: the
offset of each entry, and what the rare branch declassifies. No array is public. -/
def genMatrixPubKey (pfx : String) : List Var := ["o", "f", "n", "d1", "d2"].map (pfx ++ ·)

/-- `dst_N := SamplePolyCBD_η(PRF_η(s, N))` for `N = n0, …, n0 + cnt − 1`, the polynomial for
`N` at `dst + 256 (N − n0)`. `s` is 32 bytes. SHAKE256 runs with prefix `hp` and round-constant table `hS`. -/
def prfCbdS (pfx hp : String) (hS : Arr) (η : Nat) (s : Loc) (n0 cnt : Nat) (dst : Loc) : Stmt :=
  let P := pfx ++ "P"; let O := pfx ++ "O"; let i := pfx ++ "i"
  block [
    copyS (pfx ++ "p") ⟨P, 0⟩ s 32,
    forR i 0 (cst cnt) (block [
      st P 32 (v i + cst n0),
      shake256S hp hS P 0 33 O 0 (64 * η),
      cbdS (pfx ++ "c") η ⟨O, 0⟩ (dst.plus (v i <<< 8))])]

end KemImpl.MLKEM
