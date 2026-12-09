import KemSpec.Kopis

/-!
# Xiphos: diversifiable Kopis

Written from the draft ZIP "Xiphos: Diversifiable Kopis" (J. Grigg; credits D.-E. Hopwood;
created 2026-10-07; Status: Draft), pull request 1499 of the Zcash ZIPs repository, head commit
b31d2534e9d2c3deb490affe4e124398962ae8bf. Section names below are the draft's. It imports its
arithmetic, encodings and `GenSecret`, `GenMat`, `CompressToR10`, `DecodeMsg`, `PkeEncrypt`
from Kopis v1.0.0 (`KemSpec.Kopis`).

A Xiphos instantiation is a Kopis parameter set plus a diversifier length `DIVERSIFIER_SIZE`,
which the draft leaves to the application (the companion draft "Full Post-Quantum Privacy"
provisionally uses Kopis-768 with 11-byte diversifiers).

The draft gives no test vectors and no reference implementation and says its security has not
been established; this file only transcribes the algorithms.
-/

namespace KemSpec.Kopis.Xiphos
open KemSpec.Kopis TurboShake

/-! ## §Constants -/

def DOMSEP_DIVERSIFY : UInt8 := 0x51
def DOMSEP_CTHASH : UInt8 := 0x52
def DOMSEP_SHAREDSECRET : UInt8 := 0x53
def DOMSEP_FALLBACK : UInt8 := 0x54

/-! ## §Key Generation -/

/-- `XiphosExpandSecretKey(sk)`: `(s, z, mat_seed)`. -/
def expandSecretKey (P : Params) (sk : Bytes) : PolyVec × Bytes × Bytes :=
  let expanded := turboShake256 (sk.push P.ell.toUInt8) 96 DOMSEP_KGEXPAND
  let matSeed := expanded.slice 0 32
  let secretSeed := expanded.slice 32 32
  let z := expanded.slice 64 32
  (genSecret P secretSeed, z, matSeed)

/-- `XiphosDerivePublicKey(s, mat_seed, d)`: `(pk_d, pkh_d)`. -/
def derivePublicKey (P : Params) (s : PolyVec) (matSeed d : Bytes) : Bytes × Bytes :=
  let rhoD := turboShake256 (matSeed ++ d) 32 DOMSEP_DIVERSIFY
  let aD := genMat P rhoD
  let bD := compressToR10 (matVecMul 13 (transpose aD) s)
  let pkD := serializeVec 10 bD ++ rhoD
  (pkD, turboShake256 pkD 32 DOMSEP_PKHASH)

/-- `XiphosSkToPk(sk, d)` -/
def skToPk (P : Params) (sk d : Bytes) : Bytes :=
  let (s, _, matSeed) := expandSecretKey P sk
  (derivePublicKey P s matSeed d).1

/-! ## §Encapsulation -/

/-- `XiphosEncap(randomness, pk_d)`: `(k, ct)`. -/
def encap (P : Params) (randomness pkD : Bytes) : Bytes × Bytes :=
  let pkhD := turboShake256 pkD 32 DOMSEP_PKHASH
  let b := turboShake256 (randomness ++ pkhD) 64 DOMSEP_FO
  let r := b.slice 32 32
  let ct := pkeEncrypt P r pkD randomness
  let cth := turboShake256 ct 32 DOMSEP_CTHASH
  (turboShake256 (randomness ++ cth) 32 DOMSEP_SHAREDSECRET, ct)

/-! ## §Decapsulation -/

/-- `XiphosPkeDecrypt(sk, ct)` -/
def pkeDecrypt (P : Params) (sk ct : Bytes) : Bytes :=
  let (s, _, _) := expandSecretKey P sk
  let bPrime := deserializeVec P 10 (ct.slice 0 P.vecBytes)
  let cm := deserializeElem P.t (ct.slice P.vecBytes (32 * P.t))
  let v := rowVecMul 10 bPrime (s.map (Poly.asRn 10))
  let cm10 := Poly.shiftLeft 10 (Poly.asRn 10 cm) (10 - P.t)
  serializeElem 1 (decodeMsg P (Poly.sub 10 v cm10))

/-- What `XiphosDecap` computes before calling the closure: `(randomness, k, dummy_mat_seed)`. -/
def decapPrepare (P : Params) (sk ct : Bytes) : Bytes × Bytes × Bytes :=
  let (_, z, _) := expandSecretKey P sk
  let randomness := pkeDecrypt P sk ct
  let cth := turboShake256 ct 32 DOMSEP_CTHASH
  let k := turboShake256 (randomness ++ cth) 32 DOMSEP_SHAREDSECRET
  let dummyMatSeed := turboShake256 (z ++ cth) 32 DOMSEP_FALLBACK
  (randomness, k, dummyMatSeed)

/-- The acceptance bit of `XiphosDecap` after the closure returned `ok` (and, if `ok`, the
diversifier `d`): `inner.is_ok() & constant_time_equal(ct, cprime)`. On failure the fallback
inputs `(dummy_mat_seed, [0; DIVERSIFIER_SIZE])` are used, as the draft requires. -/
def decapAccept (P : Params) (dSize : Nat) (sk ct : Bytes) (ok : Bool) (d : Bytes) : Bool :=
  let (s, _, matSeed) := expandSecretKey P sk
  let (randomness, _, dummyMatSeed) := decapPrepare P sk ct
  let (selMatSeed, selD) :=
    if ok then (matSeed, d) else (dummyMatSeed, ⟨Array.replicate dSize 0⟩)
  let (pkD, pkhD) := derivePublicKey P s selMatSeed selD
  let b := turboShake256 (randomness ++ pkhD) 64 DOMSEP_FO
  let cPrime := pkeEncrypt P (b.slice 32 32) pkD randomness
  ok && ct == cPrime

/-- `XiphosDecap(sk, ct, decrypt)`: the closure gets the provisional key `k` and returns the
diversifier and a value, or fails; the value is released only if the closure succeeded and the
re-encryption under the diversified public key reproduces `ct`. -/
def decap {α : Type} (P : Params) (dSize : Nat) (sk ct : Bytes)
    (decrypt : Bytes → Option (Bytes × α)) : Option α :=
  let (s, z, matSeed) := expandSecretKey P sk
  let randomness := pkeDecrypt P sk ct
  let cth := turboShake256 ct 32 DOMSEP_CTHASH
  let k := turboShake256 (randomness ++ cth) 32 DOMSEP_SHAREDSECRET
  let dummyMatSeed := turboShake256 (z ++ cth) 32 DOMSEP_FALLBACK
  let inner := decrypt k
  let (selMatSeed, selD) := match inner with
    | some (d, _) => (matSeed, d)
    | none => (dummyMatSeed, ⟨Array.replicate dSize 0⟩)
  let (pkD, pkhD) := derivePublicKey P s selMatSeed selD
  let b := turboShake256 (randomness ++ pkhD) 64 DOMSEP_FO
  let cPrime := pkeEncrypt P (b.slice 32 32) pkD randomness
  let accept := inner.isSome && ct == cPrime
  if accept then inner.map (·.2) else none

/-- `decap` as `decapPrepare` followed by `decapAccept`: the two phases a batched
implementation may use (draft §Batch Decapsulation). An implementation runs the second phase
whatever the closure returned; `decapAccept` with `ok = false` is `false`, so the result is the
same. The check compares this with `decap`. -/
def decapTwoPhase {α : Type} (P : Params) (dSize : Nat) (sk ct : Bytes)
    (decrypt : Bytes → Option (Bytes × α)) : Option α :=
  let (_, k, _) := decapPrepare P sk ct
  match decrypt k with
  | some (d, value) => if decapAccept P dSize sk ct true d then some value else none
  | none => none

end KemSpec.Kopis.Xiphos
