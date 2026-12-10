import KemImpl.MLKEM.Hash

/-!
# ML-KEM sampling in the constant-time language

`genMatrixS` expands the public seed `ρ` into the matrix `Â` (SampleNTT, Algorithm 7). Its
rejection loop branches on the XOF output, which is computed from `ρ` alone: `ρ` is part of
the encapsulation key, so the XOF state, the candidate values and the counter are all public,
and the policies list them as such (`genMatrixPub`). The trace therefore depends on `ρ`: where
the encapsulation key is not meant to be public, as for a stealth-address receiver, the timing of
encapsulation and decapsulation can identify it (`check-recipient`, `REVIEW.md`).

`prfCbdS` samples noise polynomials, `SamplePolyCBD_η(PRF_η(s, N))` (Algorithm 8, (4.3)), from a
secret seed with no branch and no secret-dependent index.
-/

namespace KemImpl.MLKEM
open CT

/-- Upper bound on the number of SHAKE128 blocks SampleNTT squeezes: `1024` blocks are
`57344` three-byte iterations, far above the 280 that FIPS 203 Appendix B (Table 4) allows as
the least limit. The loop stops as soon as 256 coefficients are accepted. -/
def sampleFuel : Nat := 1024

/-- `Â[i, j] := SampleNTT(ρ ‖ j ‖ i)` for `i, j < k` (Algorithm 13 steps 3–7, Algorithm 14
steps 4–8), written to `A[256 (k i + j) ..]`. Each 168-byte SHAKE128 block holds 56 three-byte
groups, each giving two candidates `d₁, d₂` (Algorithm 7 steps 5–15); a candidate is kept if it
is below `q` and fewer than 256 have been kept. -/
def genMatrixS (pfx : String) (k : Nat) (rho : Loc) (A : Arr) : Stmt :=
  let B := pfx ++ "B"; let C := pfx ++ "C"; let S := pfx ++ "S"; let h := pfx ++ "h"
  let i := pfx ++ "i"; let j := pfx ++ "j"; let n := pfx ++ "n"; let o := pfx ++ "o"
  let t := pfx ++ "t"; let b0 := pfx ++ "b0"; let b1 := pfx ++ "b1"; let b2 := pfx ++ "b2"
  let d1 := pfx ++ "d1"; let d2 := pfx ++ "d2"
  let keep := fun (d : Var) =>
    ifNZ (ltBit (v d) qE &&& ltBit (v n) 256) (block [st A (v o + v n) (v d), n ::= v n + 1]) .skip
  block [
    keccakTablesS (h ++ "f"),
    copyS (pfx ++ "p") ⟨B, 0⟩ rho 32,
    forR i 0 (cst k) (forR j 0 (cst k) (block [
      st B 32 (v j),
      st B 33 (v i),
      xofAbsorbS h S B 0 34,
      n ::= 0,
      o ::= ((v i * cst k) + v j) <<< 8,
      .whl (ltBit (v n) 256) sampleFuel (block [
        xofBlockS h S C,
        forR t 0 56 (block [
          ld b0 C (v t * 3),
          ld b1 C (v t * 3 + 1),
          ld b2 C (v t * 3 + 2),
          d1 ::= v b0 ||| ((v b1 &&& 15) <<< 8),
          d2 ::= (v b1 >>> 4) ||| (v b2 <<< 4),
          keep d1,
          keep d2])])]))]

/-- The public variables of `genMatrixS pfx`. -/
def genMatrixPub (pfx : String) : List Var :=
  (["n", "o", "b0", "b1", "b2", "d1", "d2", "px"].map (pfx ++ ·)) ++ xofVars (pfx ++ "h")

/-- The public arrays of `genMatrixS pfx` (besides `ρ`'s array and the output). -/
def genMatrixPubArrs (pfx : String) : List Arr :=
  ["B", "C", "S"].map (pfx ++ ·) ++ xofArrs (pfx ++ "h")

/-- `dst_N := SamplePolyCBD_η(PRF_η(s, N))` for `N = n0, …, n0 + cnt − 1`, the polynomial for
`N` at `dst + 256 (N − n0)`. `s` is 32 bytes. SHAKE256 runs with prefix `hp` and state `hS`. -/
def prfCbdS (pfx hp : String) (hS : Arr) (η : Nat) (s : Loc) (n0 cnt : Nat) (dst : Loc) : Stmt :=
  let P := pfx ++ "P"; let O := pfx ++ "O"; let i := pfx ++ "i"
  block [
    copyS (pfx ++ "p") ⟨P, 0⟩ s 32,
    forR i 0 (cst cnt) (block [
      st P 32 (v i + cst n0),
      shake256S hp hS P 0 33 O 0 (64 * η),
      cbdS (pfx ++ "c") η ⟨O, 0⟩ (dst.plus (v i <<< 8))])]

end KemImpl.MLKEM
