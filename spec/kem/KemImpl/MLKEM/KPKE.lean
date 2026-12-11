import KemImpl.MLKEM.Sample

/-!
# K-PKE (FIPS 203 §5) in the constant-time language

Polynomial vectors are arrays of `256 k` cells, polynomial `i` at `256 i`; the matrix `Â` has
`Â[i, j]` at `256 (k i + j)`. Step numbers refer to Algorithms 13, 14 and 15.
-/

namespace KemImpl.MLKEM
open CT KemSpec.MLKEM

/-- The polynomial with index `e` (an expression) in the vector at array `a`. -/
def polyAt (a : Arr) (e : Exp) : Loc := ⟨a, e <<< 8⟩

/-- Algorithm 13, K-PKE.KeyGen, from `G(d ‖ k) = ρ ‖ σ` already computed: `ρ` is at `rho`, `σ`
at `sigma`. Writes `ByteEncode_12(t̂)` (not `ρ`) to `ekT` and
`dk_PKE = ByteEncode_12(ŝ)` to `dkPke`. -/
def kpkeKeyGenS (p : Params) (pfx hp : String) (hS Z Γ : Arr) (rho sigma ekT dkPke : Loc) : Stmt :=
  let k := p.k
  let A := pfx ++ "A"; let SE := pfx ++ "V"; let T := pfx ++ "T"; let i := pfx ++ "i"
  block [
    genMatrixS (pfx ++ "a") k rho A,                                          -- 3–7
    prfCbdS (pfx ++ "r") hp hS p.η₁ sigma 0 (2 * k) ⟨SE, 0⟩,                        -- 8–15: s, then e
    forR i 0 (cst (2 * k)) (nttS (pfx ++ "n") Z (polyAt SE (v i))),           -- 16–17
    forR i 0 (cst k) (block [                                                 -- 18
      dotS (pfx ++ "m") Γ k A (fun j => (v i * cst k + j) <<< 8) SE (fun j => j <<< 8)
        (polyAt T (v i)),
      addS (pfx ++ "s") (polyAt T (v i)) (polyAt SE (v i + cst k)) (polyAt T (v i)),
      encodeS (pfx ++ "e") 12 (polyAt T (v i)) (ekT.plus (v i * 384)),        -- 19
      encodeS (pfx ++ "e") 12 (polyAt SE (v i)) (dkPke.plus (v i * 384))])]   -- 20

/-- Algorithm 14, K-PKE.Encrypt(ek_PKE, m, r), writing `c` at `ct`. `ek` is `384k + 32` bytes,
`m` and `r` 32 bytes each. -/
def kpkeEncryptS (p : Params) (pfx hp : String) (hS Z Γ : Arr) (ek m r ct : Loc) : Stmt :=
  let k := p.k
  let T := pfx ++ "T"; let A := pfx ++ "A"; let Y := pfx ++ "Y"; let E := pfx ++ "E"
  let U := pfx ++ "U"; let V := pfx ++ "W"; let Mu := pfx ++ "M"; let i := pfx ++ "i"
  block [
    forR i 0 (cst k) (decodeS (pfx ++ "d") 12 (ek.plus (v i * 384)) (polyAt T (v i))),  -- 2
    genMatrixS (pfx ++ "a") k (ek.plusN (384 * k)) A,                         -- 3–8
    prfCbdS (pfx ++ "r") hp hS p.η₁ r 0 k ⟨Y, 0⟩,                                  -- 9–12
    prfCbdS (pfx ++ "q") hp hS p.η₂ r k (k + 1) ⟨E, 0⟩,                            -- 13–17: e₁, then e₂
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

/-- Algorithm 15, K-PKE.Decrypt(dk_PKE, c), writing `m` (32 bytes) at `m`. -/
def kpkeDecryptS (p : Params) (pfx : String) (Z Γ : Arr) (dkPke c m : Loc) : Stmt :=
  let k := p.k
  let U := pfx ++ "U"; let V := pfx ++ "W"; let S := pfx ++ "S"; let W := pfx ++ "X"
  let i := pfx ++ "i"
  block [
    forR i 0 (cst k) (block [                                                 -- 1, 3
      decodeS (pfx ++ "d") p.du (c.plus (v i * cst (32 * p.du))) (polyAt U (v i)),
      decompressS (pfx ++ "s") p.du (polyAt U (v i))]),
    decodeS (pfx ++ "d") p.dv (c.plusN (32 * p.du * k)) ⟨V, 0⟩,              -- 2, 4
    decompressS (pfx ++ "s") p.dv ⟨V, 0⟩,
    forR i 0 (cst k) (decodeS (pfx ++ "d") 12 (dkPke.plus (v i * 384)) (polyAt S (v i))),  -- 5
    forR i 0 (cst k) (nttS (pfx ++ "n") Z (polyAt U (v i))),                  -- 6
    dotS (pfx ++ "m") Γ k S (fun j => j <<< 8) U (fun j => j <<< 8) ⟨W, 0⟩,
    invNttS (pfx ++ "n") Z ⟨W, 0⟩,
    subS (pfx ++ "s") ⟨V, 0⟩ ⟨W, 0⟩ ⟨W, 0⟩,
    compressS (pfx ++ "s") 1 ⟨W, 0⟩,                                          -- 7
    encodeS (pfx ++ "e") 1 ⟨W, 0⟩ m]

/-- The public variables, besides loop counters, of the K-PKE builders with prefix `pfx`: the
NTT's layer length and block start. -/
def nttExtraPub (pfx : String) : List Var := [pfx ++ "nlen", pfx ++ "ns"]

/-- The same, plus everything `genMatrixS` computes from `ρ`, where `ρ` is public (encryption
under a public key). -/
def kpkePub (pfx : String) : List Var := nttExtraPub pfx ++ genMatrixPub (pfx ++ "a")

def kpkePubArrs (pfx : String) : List Arr := (pfx ++ "A") :: genMatrixPubArrs (pfx ++ "a")

/-- The same where `ρ` is secret (key generation, or a key kept private): the matrix `Â` and
the sampler's state are secret. -/
def kpkePubKey (pfx : String) : List Var := nttExtraPub pfx ++ genMatrixPubKey (pfx ++ "a")

end KemImpl.MLKEM
