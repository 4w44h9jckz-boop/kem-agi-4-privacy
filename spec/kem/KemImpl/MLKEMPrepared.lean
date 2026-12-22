import KemImpl.MLKEM

/-!
# ML-KEM decapsulation with a prepared key

`decapsProg` samples the matrix `Â` from `ρ` (the last 32 bytes of `ek`) every time it runs,
inside the re-encryption (`kpkeEncryptS`, steps 3–8 of Algorithm 14). `Â` depends only on the
key, so a receiver can sample it once per key:

| program | inputs | outputs |
|---|---|---|
| `prepareProg p` | `ek` (384k+32) | `MEA` (`256 k²` coefficients, `Â` in NTT form) |
| `decapsPreparedProg p` | `dk` (768k+96), `ek` (384k+32), `MEA`, `ct` | `ss` (32) |

`prepareProg p` is the `genMatrixS` statement inside `decapsProg p`, with the same names, and
`decapsPreparedProg p` is `decapsProg p` without it (`kpkeEncryptS_split`, `decapsS_split`): it
reads `Â` from `MEA`, where `decapsProg` writes it. Neither program checks the decapsulation
key's hash (FIPS 203 §7.3); the Rust crate does that once, when it prepares the key.

## Policies

`prepareProg`: `ek` is public, so `ρ` and everything SampleNTT computes from it are, as in
`decapsPolicy`. `decapsPreparedProg`: public are `ek`, `ct`, `MEA` (computed from `ek`), the loop
counters and the NTT's layer length and block start. `dk` and everything else are secret. The
prepared decapsulation has no `declassify` (only SampleNTT had one), so its theorem is
`ConstantTime.of_check`'s.
-/

namespace KemImpl.MLKEM
open CT KemSpec.MLKEM

/-- Algorithm 14 from step 9 on: what `kpkeEncryptS` runs after it has decoded `t̂` into
`pfx ++ "T"` and sampled `Â` into `pfx ++ "A"`. -/
def kpkeEncryptTail (p : Params) (pfx hp : String) (hS Z Γ : Arr) (m r ct : Loc) : List Stmt :=
  let k := p.k
  let T := pfx ++ "T"; let A := pfx ++ "A"; let Y := pfx ++ "Y"; let E := pfx ++ "E"
  let U := pfx ++ "U"; let V := pfx ++ "W"; let Mu := pfx ++ "M"; let i := pfx ++ "i"
  [ prfCbdS (pfx ++ "r") hp hS p.η₁ r 0 k ⟨Y, 0⟩,                                  -- 9–12
    prfCbdS (pfx ++ "q") hp hS p.η₂ r k (k + 1) ⟨E, 0⟩,                            -- 13–17
    forR i 0 (cst k) (nttS (pfx ++ "n") Z (polyAt Y (v i))),                  -- 18
    forR i 0 (cst k) (block [                                                 -- 19
      dotS (pfx ++ "m") Γ k A (fun j => (j * cst k + v i) <<< 8) Y (fun j => j <<< 8)
        (polyAt U (v i)),
      invNttS (pfx ++ "n") Z (polyAt U (v i)),
      addS (pfx ++ "s") (polyAt U (v i)) (polyAt E (v i)) (polyAt U (v i))]),
    decodeS (pfx ++ "d") 1 m ⟨Mu, 0⟩,                                        -- 20
    decompressS (pfx ++ "s") 1 ⟨Mu, 0⟩,
    dotS (pfx ++ "m") Γ k T (fun j => j <<< 8) Y (fun j => j <<< 8) ⟨V, 0⟩,  -- 21
    invNttS (pfx ++ "n") Z ⟨V, 0⟩,
    addS (pfx ++ "s") ⟨V, 0⟩ (polyAt E (cst k)) ⟨V, 0⟩,
    addS (pfx ++ "s") ⟨V, 0⟩ ⟨Mu, 0⟩ ⟨V, 0⟩,
    forR i 0 (cst k) (block [                                                 -- 22
      compressS (pfx ++ "s") p.du (polyAt U (v i)),
      encodeS (pfx ++ "e") p.du (polyAt U (v i)) (ct.plus (v i * cst (32 * p.du)))]),
    compressS (pfx ++ "s") p.dv ⟨V, 0⟩,                                       -- 23
    encodeS (pfx ++ "e") p.dv ⟨V, 0⟩ (ct.plusN (32 * p.du * k))]

/-- Step 2 of Algorithm 14: `t̂ := ByteDecode_12(ek[0 : 384k])` into `pfx ++ "T"`. -/
def kpkeDecodeT (p : Params) (pfx : String) (ek : Loc) : Stmt :=
  forR (pfx ++ "i") 0 (cst p.k)
    (decodeS (pfx ++ "d") 12 (ek.plus (v (pfx ++ "i") * 384)) (polyAt (pfx ++ "T") (v (pfx ++ "i"))))

/-- `kpkeEncryptS` without steps 3–8: `Â` is read from `pfx ++ "A"`, which the caller has
filled (`prepareProg`). -/
def kpkeEncryptAS (p : Params) (pfx hp : String) (hS Z Γ : Arr) (ek m r ct : Loc) : Stmt :=
  block (kpkeDecodeT p pfx ek :: kpkeEncryptTail p pfx hp hS Z Γ m r ct)

/-- `kpkeEncryptS` is step 2, the sampling of `Â`, and the rest. -/
theorem kpkeEncryptS_split (p : Params) (pfx hp : String) (hS Z Γ : Arr) (ek m r ct : Loc) :
    kpkeEncryptS p pfx hp hS Z Γ ek m r ct =
      block (kpkeDecodeT p pfx ek :: genMatrixS (pfx ++ "a") p.k (ek.plusN (384 * p.k)) (pfx ++ "A") ::
        kpkeEncryptTail p pfx hp hS Z Γ m r ct) := rfl

/-- The steps of `decapsS` before the re-encryption. -/
def decapsHead (p : Params) (pfx : String) (dkPke h z : Loc) (ct : Arr) : List Stmt :=
  let Z := pfx ++ "Z"; let Γ := pfx ++ "G"; let Gi := pfx ++ "gi"; let Go := pfx ++ "go"
  let Ji := pfx ++ "ji"; let Kb := pfx ++ "kb"
  let H := pfx ++ "H"; let HS := pfx ++ "HS"
  [ tablesS Z Γ,
    kpkeDecryptS p (pfx ++ "D") Z Γ dkPke ⟨ct, 0⟩ ⟨Gi, 0⟩,
    copyS (pfx ++ "c") ⟨Gi, 32⟩ h 32,
    sha3_512S H HS Gi 0 64 Go 0,
    copyS (pfx ++ "c") ⟨Ji, 0⟩ z 32,
    copyS (pfx ++ "c") ⟨Ji, 32⟩ ⟨ct, 0⟩ p.ctLen,
    shake256S H HS Ji 0 (32 + p.ctLen) Kb 0 32]

/-- The steps of `decapsS` after the re-encryption. -/
def decapsTail (p : Params) (pfx : String) (ct ss : Arr) : List Stmt :=
  [ memEq (pfx ++ "q") (pfx ++ "eq") ct (pfx ++ "c2") p.ctLen,
    copyS (pfx ++ "c") ⟨ss, 0⟩ ⟨pfx ++ "go", 0⟩ 32,
    cmovArr (pfx ++ "v") ((1 : Exp) - v (pfx ++ "eq")) ss (pfx ++ "kb") 32]

/-- `decapsS` with `kpkeEncryptAS` for `kpkeEncryptS`: it reads `Â` from `pfx ++ "EA"`. -/
def decapsAS (p : Params) (pfx : String) (dkPke ek h z : Loc) (ct ss : Arr) : Stmt :=
  block (decapsHead p pfx dkPke h z ct ++
    kpkeEncryptAS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
      ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩ :: decapsTail p pfx ct ss)

/-- `decapsS` is the same steps with `kpkeEncryptS`. -/
theorem decapsS_split (p : Params) (pfx : String) (dkPke ek h z : Loc) (ct ss : Arr) :
    decapsS p pfx dkPke ek h z ct ss =
      block (decapsHead p pfx dkPke h z ct ++
        kpkeEncryptS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
          ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩ :: decapsTail p pfx ct ss) := rfl

/-- Samples `Â` from `ρ = ek[384k : 384k + 32]` into `MEA`: the statement `decapsProg p` runs
inside its re-encryption. -/
def prepareProg (p : Params) : Stmt :=
  genMatrixS ("M" ++ "E" ++ "a") p.k (Loc.plusN ⟨"ek", 0⟩ (384 * p.k)) ("M" ++ "E" ++ "A")

/-- `decapsProg p` with `Â` read from `MEA`. -/
def decapsPreparedProg (p : Params) : Stmt :=
  decapsAS p "M" ⟨"dk", 0⟩ ⟨"ek", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩ ⟨"dk", cst (768 * p.k + 64)⟩
    "ct" "ss"

/-- The arrays a prepared key holds besides `dk` and `ek`. -/
def preparedArrs : List Arr := ["M" ++ "E" ++ "A"]

/-- `prepareProg p` is the sampling step inside `decapsProg p`. -/
theorem decapsProg_split (p : Params) : decapsProg p =
    block (decapsHead p "M" ⟨"dk", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩ ⟨"dk", cst (768 * p.k + 64)⟩ "ct" ++
      block (kpkeDecodeT p ("M" ++ "E") ⟨"ek", 0⟩ :: prepareProg p ::
        kpkeEncryptTail p ("M" ++ "E") ("M" ++ "H") ("M" ++ "HS") ("M" ++ "Z") ("M" ++ "G")
          ⟨"M" ++ "gi", 0⟩ ⟨"M" ++ "go", 32⟩ ⟨"M" ++ "c2", 0⟩) ::
      decapsTail p "M" "ct" "ss") := rfl

/-- Preparation: `ek` public, and what SampleNTT computes from `ρ`, as in `decapsPolicy`. -/
def preparePolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (prepareProg p) ++ genMatrixPub ("ME" ++ "a")), "ek" :: kpkePubArrs "ME"⟩

/-- Prepared decapsulation: `dk` secret; public are `ek`, `ct`, `Â` (computed from `ek`), the loop
counters and the NTT's layer length and block start. -/
def decapsPreparedPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (decapsPreparedProg p) ++ nttExtraPub "MD" ++ nttExtraPub "ME"),
    ["ek", "ct", "MEA"]⟩

/-! ## Constant-time theorems -/

theorem mlkem512_prepare_ct : ConstantTime .std (preparePolicy mlkem512) (prepareProg mlkem512) :=
  .of_checkPub (by decide +kernel) (by decide +kernel)
theorem mlkem768_prepare_ct : ConstantTime .std (preparePolicy mlkem768) (prepareProg mlkem768) :=
  .of_checkPub (by decide +kernel) (by decide +kernel)
theorem mlkem1024_prepare_ct : ConstantTime .std (preparePolicy mlkem1024) (prepareProg mlkem1024) :=
  .of_checkPub (by decide +kernel) (by decide +kernel)

theorem mlkem512_decaps_prepared_ct :
    ConstantTime .std (decapsPreparedPolicy mlkem512) (decapsPreparedProg mlkem512) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem mlkem768_decaps_prepared_ct :
    ConstantTime .std (decapsPreparedPolicy mlkem768) (decapsPreparedProg mlkem768) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem mlkem1024_decaps_prepared_ct :
    ConstantTime .std (decapsPreparedPolicy mlkem1024) (decapsPreparedProg mlkem1024) :=
  .of_check (by decide +kernel) (by decide +kernel)

end KemImpl.MLKEM
