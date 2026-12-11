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
must hold the same bytes as `dk[384k : 768k+32]`, so that its policy can make the encapsulation
key public and leave `dk` secret.

## Policies

Encapsulation and decapsulation: public are the encapsulation key (`ek`), the ciphertext
(`ct`), every loop counter, the NTT's layer length and block start (functions of loop counters),
and everything SampleNTT computes from `ρ` (its SHAKE128 state, its byte buffers and slots, its
candidates and counts, and `Â`). Secret: `m`, `dk` (all of it), and everything else.

Key generation: `ρ` comes out of `G(d ‖ k)` and stays secret, and so does everything SampleNTT
computes from it. Public are the loop counters, the NTT's layer length and block start, the
offset of each entry of `Â`, and what SampleNTT declassifies in the rare case that 560
candidates give fewer than 256 coefficients (`Sample.lean`): that bit, and in that case the
count and the further candidates. No array is public. Secret: `d`, `z` and everything else.

`KemImpl/RecipientKey.lean` proves the encapsulation trace independent of `ek` as well.

## Constant-time choices

- Arithmetic modulo `q` by Barrett reduction and conditional subtraction (`Arith.lean`),
  Compress by multiply-and-shift: no division on secret data.
- SampleNTT squeezes a fixed number of blocks and compacts the accepted candidates with masks
  (`Sample.lean`); it branches only in the rare case above, after declassifying it.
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
  block [
    tablesS Z Γ,
    copyS (pfx ++ "c") ⟨Gi, 0⟩ d 32,                                          -- 13.1: (ρ, σ) ← G(d ‖ k)
    st Gi 32 (cst k),
    sha3_512S H HS Gi 0 33 Go 0,
    kpkeKeyGenS p (pfx ++ "K") H HS Z Γ ⟨Go, 0⟩ ⟨Go, 32⟩ ek dk,                     -- 13.2–20
    copyS (pfx ++ "c") (ek.plusN (384 * k)) ⟨Go, 0⟩ 32,                       -- 13.19: ‖ ρ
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

/-- §7.2 modulus check: `ok := 1` if `ByteEncode_12(ByteDecode_12(ek[0 : 384k])) = ek[0 : 384k]`,
else `0`. (The type check, on the length, is the caller's: lengths are fixed in a program.) -/
def ekCheckS (p : Params) (pfx : String) (ek : Arr) (ok : Var) : Stmt :=
  let T := pfx ++ "T"; let B := pfx ++ "B"; let i := pfx ++ "i"
  block [
    forR i 0 (cst p.k) (block [
      decodeS (pfx ++ "d") 12 ⟨ek, v i * 384⟩ (polyAt T (v i)),
      encodeS (pfx ++ "e") 12 (polyAt T (v i)) ⟨B, v i * 384⟩]),
    memEq (pfx ++ "q") ok ek B (384 * p.k)]

/-- §7.3 hash check: `ok := 1` if `H(dk[384k : 768k + 32]) = dk[768k + 32 : 768k + 64]`,
else `0`. -/
def dkCheckS (p : Params) (pfx : String) (dk : Arr) (ok : Var) : Stmt :=
  let k := p.k
  block [
    sha3_256S (pfx ++ "H") (pfx ++ "HS") dk (cst (384 * k)) (384 * k + 32) (pfx ++ "h") 0,
    copyS (pfx ++ "c") ⟨pfx ++ "g", 0⟩ ⟨dk, cst (768 * k + 32)⟩ 32,
    memEq (pfx ++ "q") ok (pfx ++ "h") (pfx ++ "g") 32]

def keyGenProg (p : Params) : Stmt := keyGenS p "M" ⟨"d", 0⟩ ⟨"z", 0⟩ ⟨"ek", 0⟩ ⟨"dk", 0⟩

def encapsProg (p : Params) : Stmt := encapsS p "M" ⟨"ek", 0⟩ ⟨"m", 0⟩ ⟨"ct", 0⟩ ⟨"ss", 0⟩

def decapsProg (p : Params) : Stmt :=
  decapsS p "M" ⟨"dk", 0⟩ ⟨"ek", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩ ⟨"dk", cst (768 * p.k + 64)⟩
    "ct" "ss"

/-- Input `ek`, result in variable `Mok`. -/
def ekCheckProg (p : Params) : Stmt := ekCheckS p "M" "ek" "Mok"
/-- Input `dk`, result in variable `Mok`. -/
def dkCheckProg (p : Params) : Stmt := dkCheckS p "M" "dk" "Mok"

/-! ## Policies -/

/-- The loop counters of a program. -/
def loopVars : Stmt → List Var
  | .loop i _ _ b => i :: loopVars b
  | .seq s t => loopVars s ++ loopVars t
  | .ite _ s t => loopVars s ++ loopVars t
  | .whl _ _ b => loopVars b
  | _ => []

/-- Each name once. -/
def dedup : List Var → List Var
  | [] => []
  | x :: xs => let r := dedup xs; if r.contains x then r else x :: r

/-- Key generation: `d`, `z` and `ρ` secret; public are the loop counters and what SampleNTT
needs public with `ρ` secret (`kpkePubKey`). -/
def keyGenPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (keyGenProg p) ++ kpkePubKey "MK"), []⟩

/-- Encapsulation: `m` secret; public are `ek`, the loop counters and what K-PKE.Encrypt
computes from `ρ`. -/
def encapsPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (encapsProg p) ++ kpkePub "ME"), "ek" :: kpkePubArrs "ME"⟩

/-- Decapsulation: `dk` secret; public are `ek`, `ct`, the loop counters and what the
re-encryption computes from `ρ`. -/
def decapsPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (decapsProg p) ++ nttExtraPub "MD" ++ kpkePub "ME"),
    ["ek", "ct"] ++ kpkePubArrs "ME"⟩

/-- The encapsulation key check: `ek` and the loop counters public. The result is computed
without a branch; it is left secret, which only makes the theorem stronger. -/
def ekCheckPolicy (p : Params) : Policy := ⟨dedup (loopVars (ekCheckProg p)), ["ek"]⟩

/-- The decapsulation key check: only the loop counters public. -/
def dkCheckPolicy (p : Params) : Policy := ⟨dedup (loopVars (dkCheckProg p)), []⟩

/-! ## Constant-time theorems

Each `check` runs in the kernel (`decide +kernel`). Encapsulation and decapsulation declassify
only values computed from the public `ρ` (`Stmt.declassPub`), so their traces depend only on the
public variables and arrays (`ConstantTime.of_checkPub`). In key generation `ρ` is secret, so
its theorem is `ct_sound`'s: two runs from states that agree on the public inputs give equal
traces, or traces equal up to a `declassify` whose values differ — the bit that says 560
candidates were not enough for an entry, which is 1 with probability `2^-261.2` per entry. -/

theorem mlkem512_decaps_ct : ConstantTime .std (decapsPolicy mlkem512) (decapsProg mlkem512) :=
  .of_checkPub (by decide +kernel) (by decide +kernel)
theorem mlkem768_decaps_ct : ConstantTime .std (decapsPolicy mlkem768) (decapsProg mlkem768) :=
  .of_checkPub (by decide +kernel) (by decide +kernel)
theorem mlkem1024_decaps_ct : ConstantTime .std (decapsPolicy mlkem1024) (decapsProg mlkem1024) :=
  .of_checkPub (by decide +kernel) (by decide +kernel)

theorem mlkem512_encaps_ct : ConstantTime .std (encapsPolicy mlkem512) (encapsProg mlkem512) :=
  .of_checkPub (by decide +kernel) (by decide +kernel)
theorem mlkem768_encaps_ct : ConstantTime .std (encapsPolicy mlkem768) (encapsProg mlkem768) :=
  .of_checkPub (by decide +kernel) (by decide +kernel)
theorem mlkem1024_encaps_ct : ConstantTime .std (encapsPolicy mlkem1024) (encapsProg mlkem1024) :=
  .of_checkPub (by decide +kernel) (by decide +kernel)

theorem mlkem512_keygen_ct : ∀ σ₁ σ₂, LowEq (keyGenPolicy mlkem512) σ₁ σ₂ →
    Related (keyGenPolicy mlkem512) (exec .std (keyGenProg mlkem512) σ₁)
      (exec .std (keyGenProg mlkem512) σ₂) :=
  ct_sound .std _ _ (by decide +kernel)
theorem mlkem768_keygen_ct : ∀ σ₁ σ₂, LowEq (keyGenPolicy mlkem768) σ₁ σ₂ →
    Related (keyGenPolicy mlkem768) (exec .std (keyGenProg mlkem768) σ₁)
      (exec .std (keyGenProg mlkem768) σ₂) :=
  ct_sound .std _ _ (by decide +kernel)
theorem mlkem1024_keygen_ct : ∀ σ₁ σ₂, LowEq (keyGenPolicy mlkem1024) σ₁ σ₂ →
    Related (keyGenPolicy mlkem1024) (exec .std (keyGenProg mlkem1024) σ₁)
      (exec .std (keyGenProg mlkem1024) σ₂) :=
  ct_sound .std _ _ (by decide +kernel)

theorem mlkem512_ekcheck_ct : ConstantTime .std (ekCheckPolicy mlkem512) (ekCheckProg mlkem512) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem mlkem768_ekcheck_ct : ConstantTime .std (ekCheckPolicy mlkem768) (ekCheckProg mlkem768) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem mlkem1024_ekcheck_ct : ConstantTime .std (ekCheckPolicy mlkem1024) (ekCheckProg mlkem1024) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem mlkem512_dkcheck_ct : ConstantTime .std (dkCheckPolicy mlkem512) (dkCheckProg mlkem512) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem mlkem768_dkcheck_ct : ConstantTime .std (dkCheckPolicy mlkem768) (dkCheckProg mlkem768) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem mlkem1024_dkcheck_ct : ConstantTime .std (dkCheckPolicy mlkem1024) (dkCheckProg mlkem1024) :=
  .of_check (by decide +kernel) (by decide +kernel)

end KemImpl.MLKEM
