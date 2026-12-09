import KemImpl.MLKEM.KPKE

/-!
# ML-KEM (FIPS 203) in the constant-time language

Programs for ML-KEM.KeyGen_internal, ML-KEM.Encaps_internal and ML-KEM.Decaps_internal
(Algorithms 16–18) for the three parameter sets, each with its constant-time theorem.

## Builders

`keyGenS`, `encapsS` and `decapsS` take a name prefix for their temporaries and the places
(`Loc`: array and offset) of their inputs and outputs, so that other programs can embed them.
`keyGenProg`, `encapsProg` and `decapsProg` instantiate them with prefix `M` and these arrays,
bytes one per cell:

| program | inputs | outputs |
|---|---|---|
| `keyGenProg p` | `d` (32), `z` (32) | `ek` (384k+32), `dk` (768k+96) |
| `encapsProg p` | `ek` (384k+32), `m` (32) | `ct`, `ss` (32) |
| `decapsProg p` | `dk` (768k+96), `ek` (384k+32), `ct` | `ss` (32) |

`decapsProg` reads `dk_PKE`, `h` and `z` from `dk`, and the encryption key from `ek`, which
must hold the same bytes as `dk[384k : 768k+32]`: the encapsulation key is public, and the
program needs a public copy of it to expand `Â` from `ρ`.

## Policies

Public: the encapsulation key (`ek`), the ciphertext (`ct`), every loop counter, the NTT's
layer length and block start (functions of loop counters), and everything SampleNTT computes
from `ρ` (its SHAKE128 state, its byte buffers, its candidates and counter, and `Â`). Secret:
`d`, `z`, `m`, `dk` (all of it), and everything else. In key generation `ρ` comes out of
`G(d ‖ k)`, so it is secret until the program publishes it with `declassify`; it is part of
the encapsulation key the program outputs, so publishing it reveals nothing the output does
not. That is the only `declassify` (32 bytes). Encapsulation and decapsulation have none.

## Constant-time choices

- Arithmetic modulo `q` by Barrett reduction and conditional subtraction (`Arith.lean`),
  Compress by multiply-and-shift: no division on secret data.
- SampleNTT branches only on data computed from the public seed `ρ`.
- SamplePolyCBD, ByteEncode/ByteDecode: shifts and masks at indices fixed by loop counters.
- Decapsulation re-encrypts, compares the ciphertexts with `CT.memEq` (reading both in full)
  and selects `K̄` with `CT.cmovArr`: the comparison result is never branched on.
-/

namespace KemImpl.MLKEM
open CT KemSpec.MLKEM

/-! ## The programs -/

/-- ML-KEM.KeyGen_internal(d, z) (Algorithm 16), with K-PKE.KeyGen (Algorithm 13). -/
def keyGenS (p : Params) (pfx : String) (d z ek dk : Loc) : Stmt :=
  let k := p.k
  let Z := pfx ++ "Z"; let Γ := pfx ++ "G"; let Gi := pfx ++ "gi"; let Go := pfx ++ "go"
  let H := pfx ++ "H"; let HS := pfx ++ "HS"
  let R := pfx ++ "R"; let i := pfx ++ "i"; let x := pfx ++ "x"; let y := pfx ++ "y"
  block [
    tablesS Z Γ,
    copyS (pfx ++ "c") ⟨Gi, 0⟩ d 32,                                          -- 13.1: (ρ, σ) ← G(d ‖ k)
    st Gi 32 (cst k),
    sha3_512S H HS Gi 0 33 Go 0,
    -- ρ is part of the encapsulation key this program outputs: publish it.
    forR i 0 32 (block [ld x Go (v i), .declassify y (v x), st R (v i) (v y)]),
    kpkeKeyGenS p (pfx ++ "K") H HS Z Γ ⟨R, 0⟩ ⟨Go, 32⟩ ek dk,                     -- 13.2–20
    copyS (pfx ++ "c") (ek.plusN (384 * k)) ⟨R, 0⟩ 32,                        -- 13.19: ‖ ρ
    copyS (pfx ++ "c") (dk.plusN (384 * k)) ek (384 * k + 32),                -- 16.3: dk_PKE ‖ ek
    sha3_256S H HS ek.arr ek.off (384 * k + 32) dk.arr (dk.at (cst (768 * k + 32))),  -- ‖ H(ek)
    copyS (pfx ++ "c") (dk.plusN (768 * k + 64)) z 32]                        --   ‖ z

/-- ML-KEM.Encaps_internal(ek, m) (Algorithm 17): writes `c` at `ct` and `K` at `ss`. -/
def encapsS (p : Params) (pfx : String) (ek m ct ss : Loc) : Stmt :=
  let Z := pfx ++ "Z"; let Γ := pfx ++ "G"; let Gi := pfx ++ "gi"; let Go := pfx ++ "go"
  let H := pfx ++ "H"; let HS := pfx ++ "HS"
  block [
    tablesS Z Γ,
    copyS (pfx ++ "c") ⟨Gi, 0⟩ m 32,                                          -- 1: (K, r) ← G(m ‖ H(ek))
    sha3_256S H HS ek.arr ek.off p.ekLen Gi 32,
    sha3_512S H HS Gi 0 64 Go 0,
    kpkeEncryptS p (pfx ++ "E") H HS Z Γ ek ⟨Gi, 0⟩ ⟨Go, 32⟩ ct,                    -- 2
    copyS (pfx ++ "c") ss ⟨Go, 0⟩ 32]                                         -- 3

/-- ML-KEM.Decaps_internal(dk, c) (Algorithm 18), with `dk` given in its parts: `dk_PKE`
(`384k` bytes), `ek` (`384k + 32`), `h` and `z` (32 each). Reads the ciphertext from `ct[0 ..)`,
writes `K'` to `ss[0 .. 32)`. -/
def decapsS (p : Params) (pfx : String) (dkPke ek h z : Loc) (ct ss : Arr) : Stmt :=
  let Z := pfx ++ "Z"; let Γ := pfx ++ "G"; let Gi := pfx ++ "gi"; let Go := pfx ++ "go"
  let Ji := pfx ++ "ji"; let Kb := pfx ++ "kb"; let C2 := pfx ++ "c2"; let eq := pfx ++ "eq"
  let H := pfx ++ "H"; let HS := pfx ++ "HS"
  block [
    tablesS Z Γ,
    kpkeDecryptS p (pfx ++ "D") Z Γ dkPke ⟨ct, 0⟩ ⟨Gi, 0⟩,                    -- 5: m'
    copyS (pfx ++ "c") ⟨Gi, 32⟩ h 32,                                         -- 6: (K', r') ← G(m' ‖ h)
    sha3_512S H HS Gi 0 64 Go 0,
    copyS (pfx ++ "c") ⟨Ji, 0⟩ z 32,                                          -- 7: K̄ ← J(z ‖ c)
    copyS (pfx ++ "c") ⟨Ji, 32⟩ ⟨ct, 0⟩ p.ctLen,
    shake256S H HS Ji 0 (32 + p.ctLen) Kb 0 32,
    kpkeEncryptS p (pfx ++ "E") H HS Z Γ ek ⟨Gi, 0⟩ ⟨Go, 32⟩ ⟨C2, 0⟩,              -- 8: c' ← K-PKE.Encrypt(ek, m', r')
    memEq (pfx ++ "q") eq ct C2 p.ctLen,                                      -- 9: c = c'?
    copyS (pfx ++ "c") ⟨ss, 0⟩ ⟨Go, 0⟩ 32,
    cmovArr (pfx ++ "v") ((1 : Exp) - v eq) ss Kb 32]                         -- 10: if not, K' ← K̄

def keyGenProg (p : Params) : Stmt := keyGenS p "M" ⟨"d", 0⟩ ⟨"z", 0⟩ ⟨"ek", 0⟩ ⟨"dk", 0⟩

def encapsProg (p : Params) : Stmt := encapsS p "M" ⟨"ek", 0⟩ ⟨"m", 0⟩ ⟨"ct", 0⟩ ⟨"ss", 0⟩

def decapsProg (p : Params) : Stmt :=
  decapsS p "M" ⟨"dk", 0⟩ ⟨"ek", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩ ⟨"dk", cst (768 * p.k + 64)⟩
    "ct" "ss"

/-! ## Policies -/

/-- The loop counters of a program, each once. -/
def loopVars : Stmt → List Var
  | .loop i _ _ b => i :: loopVars b
  | .seq s t => loopVars s ++ loopVars t
  | .ite _ s t => loopVars s ++ loopVars t
  | .whl _ _ b => loopVars b
  | _ => []

def dedup : List Var → List Var
  | [] => []
  | x :: xs => let r := dedup xs; if r.contains x then r else x :: r

/-- Key generation: `d` and `z` secret; public are the loop counters, the published `ρ` (`My`,
array `MR`) and what K-PKE.KeyGen computes from it. -/
def keyGenPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (keyGenProg p)) ++ ["My"] ++ kpkePub "MK", "MR" :: kpkePubArrs "MK"⟩

/-- Encapsulation: `m` secret; public are `ek`, the loop counters and what K-PKE.Encrypt
computes from `ρ`. -/
def encapsPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (encapsProg p)) ++ kpkePub "ME", "ek" :: kpkePubArrs "ME"⟩

/-- Decapsulation: `dk` secret; public are `ek`, `ct`, the loop counters and what the
re-encryption computes from `ρ`. -/
def decapsPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (decapsProg p)) ++ nttExtraPub "MD" ++ kpkePub "ME",
    ["ek", "ct"] ++ kpkePubArrs "ME"⟩

end KemImpl.MLKEM
