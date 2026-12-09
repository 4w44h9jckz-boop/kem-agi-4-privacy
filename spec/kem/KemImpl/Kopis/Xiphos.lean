import KemImpl.Kopis

/-!
# Xiphos in the constant-time language

Programs for the draft ZIP "Xiphos: Diversifiable Kopis" (see `KemSpec.Kopis.Xiphos`), for a
Kopis parameter set and a diversifier length `dSize`:

* `keygen P dSize`: `sk`, diversifier `d` → `pk` (`XiphosSkToPk`).
* `encaps P`: `pk`, randomness `m` → `ct`, `ss` (`XiphosEncap`).
* `decaps1 P`: `sk`, `ct` → provisional key `k`, and the state `rnd` (the decrypted randomness)
  and `dum` (`dummy_mat_seed`) for the second phase.
* `decaps2 P dSize`: `sk`, `ct`, `rnd`, `dum`, the closure's result `ok[0] ∈ {0, 1}` and `dd`
  (its diversifier) → `acc[0]`, the acceptance bit.

The closure itself (the enclosing decryption) belongs to the application and is not modelled.
The split into two programs is the scheduling decomposition the draft allows in §Batch
Decapsulation; the second program runs the fallback derivation, the key reconstruction, the
re-encryption and the full comparison whatever `ok` is, and selects the matrix seed and the
diversifier with masks. The value release (`Ok(value)` or `Err`) is left to the caller, which
receives `acc` as a secret bit.
-/

namespace KemImpl.Kopis.Xiphos
open CT KemImpl.Kopis KemImpl.Kopis.Poly
open KemSpec.Kopis (Params kopis512 kopis768 kopis1024)

/-- `XiphosExpandSecretKey(sk)`: `exp = mat_seed || secret_seed || z`, the secret `S` and its
extension `E`. -/
def expandPart (P : Params) : Stmt := block [
  cp "sk" 0 "kgin" 0 32,
  st "kgin" 32 (c P.ell),
  TS.turboShake256 0x01 "kgin" 0 33 "exp" 0 96,
  genSecret P "exp" 32 "S",
  extendVec P.ell "S" "E"]

/-- `XiphosDerivePublicKey(s, mat_seed, d)` with `mat_seed = seedA[0 … 32)` and
`d = dA[0 … dSize)`: `rho`, the matrix `A`, the 10-bit vector `Bv` and `pk` (`pk_d`). -/
def derivePart (P : Params) (dSize : Nat) (seedA dA : Arr) : Stmt :=
  let ell := P.ell
  block [
    cp seedA 0 "dvin" 0 32,
    cp dA 0 "dvin" 32 dSize,
    TS.turboShake256 0x51 "dvin" 0 (32 + dSize) "rho" 0 32,
    genMat P "rho" 0 "A",
    forR "bi" 0 (c ell)
      (innerProd ell "A" (fun j => (j * c ell + v "bi") * 256) "E" "Bv" (v "bi" * 256)),
    mapArr "Bv" (256 * ell) compress10,
    pack 10 "Bv" 0 "pk" 0 (256 * ell),
    cp "rho" 0 "pk" (c P.vecBytes) 32]

def keygen (P : Params) (dSize : Nat) : Stmt := block [expandPart P, derivePart P dSize "exp" "d"]

/-- Kopis encapsulation gives the ciphertext; then `cth = TurboSHAKE256(ct, 32, DOMSEP_CTHASH)`
and `k = TurboSHAKE256(randomness || cth, 32, DOMSEP_SHAREDSECRET)`. -/
def encaps (P : Params) : Stmt := block [
  KemImpl.Kopis.encaps P,
  cp "m" 0 "kin" 0 32,
  TS.turboShake256 0x52 "ct" 0 P.CT_SIZE "kin" 32 32,
  TS.turboShake256 0x53 "kin" 0 64 "ss" 0 32]

def decaps1 (P : Params) : Stmt :=
  let ell := P.ell
  let h2 := 2 ^ 8 - 2 ^ (10 - P.t - 1) + 4
  block [
    expandPart P,
    -- XiphosPkeDecrypt(sk, ct)
    unpack 10 "ct" 0 "Bc" 0 (256 * ell),
    unpack P.t "ct" (c P.vecBytes) "cm" 0 256,
    innerProd ell "Bc" (fun j => j * 256) "E" "V" 0,
    forR "ek" 0 256 (block [
      ld "xv" "V" (v "ek"),
      ld "xw" "cm" (v "ek"),
      st "mb" (v "ek") ((((v "xv" - (v "xw" <<< c (10 - P.t))) + c h2) &&& 0x3FF) >>> 9)]),
    pack 1 "mb" 0 "rnd" 0 256,
    -- cth, k = TurboSHAKE256(randomness || cth, ...), dummy = TurboSHAKE256(z || cth, ...)
    TS.turboShake256 0x52 "ct" 0 P.CT_SIZE "cth" 0 32,
    cp "rnd" 0 "kin" 0 32,
    cp "cth" 0 "kin" 32 32,
    TS.turboShake256 0x53 "kin" 0 64 "k" 0 32,
    cp "exp" 64 "zin" 0 32,
    cp "cth" 0 "zin" 32 32,
    TS.turboShake256 0x54 "zin" 0 64 "dum" 0 32]

def decaps2 (P : Params) (dSize : Nat) : Stmt := block [
  expandPart P,
  -- ok as a bit and as a mask, without branching on it
  ld "xok" "ok" 0,
  "okb" ::= (1 : Exp) - isZero (v "xok"),
  "okm" ::= (0 : Exp) - v "okb",
  -- selected matrix seed: mat_seed if ok, else dummy_mat_seed
  forR "pc" 0 32 (block [
    ld "xa" "exp" (v "pc"),
    ld "xb" "dum" (v "pc"),
    st "sel" (v "pc") (select (v "okm") (v "xa") (v "xb"))]),
  -- selected diversifier: d if ok, else zeros
  forR "pc" 0 (c dSize) (block [
    ld "xa" "dd" (v "pc"),
    st "seld" (v "pc") (v "xa" &&& v "okm")]),
  derivePart P dSize "sel" "seld",
  -- b = TurboSHAKE256(randomness || pkh_d, 64, DOMSEP_FO); c' = PkeEncrypt(b[32..64], pk_d, rnd)
  cp "rnd" 0 "fo" 0 32,
  TS.turboShake256 0x04 "pk" 0 P.PK_SIZE "fo" 32 32,
  TS.turboShake256 0x05 "fo" 0 64 "fob" 0 64,
  unpack 1 "rnd" 0 "mb" 0 256,
  encryptPart P "fob" 32 "mb" "ct2",
  memEq "q_" "eq" "ct" "ct2" P.CT_SIZE,
  st "acc" 0 (v "eq" &&& v "okb")]

/-! ## Constant time

The same counters as Kopis are public. Key generation has no public input (the diversifier is
kept secret, which is the stronger statement); encapsulation makes `pk` public; both
decapsulation phases make `ct` public. The closure's result (`ok`, `dd`), the phase state
(`rnd`, `dum`) and the outputs stay secret. -/

def keygenPolicy : Policy := ⟨counters, []⟩
def encapsPolicy : Policy := ⟨counters, ["pk"]⟩
def decapsPolicy : Policy := ⟨counters, ["ct"]⟩

/-- `DIVERSIFIER_SIZE = 11`, as the "Full Post-Quantum Privacy" draft uses. -/
abbrev d11 : Nat := 11

theorem xiphos512_keygen_ct : ConstantTime .std keygenPolicy (keygen kopis512 d11) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem xiphos512_encaps_ct : ConstantTime .std encapsPolicy (encaps kopis512) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem xiphos512_decaps1_ct : ConstantTime .std decapsPolicy (decaps1 kopis512) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem xiphos512_decaps2_ct : ConstantTime .std decapsPolicy (decaps2 kopis512 d11) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem xiphos768_keygen_ct : ConstantTime .std keygenPolicy (keygen kopis768 d11) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem xiphos768_encaps_ct : ConstantTime .std encapsPolicy (encaps kopis768) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem xiphos768_decaps1_ct : ConstantTime .std decapsPolicy (decaps1 kopis768) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem xiphos768_decaps2_ct : ConstantTime .std decapsPolicy (decaps2 kopis768 d11) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem xiphos1024_keygen_ct : ConstantTime .std keygenPolicy (keygen kopis1024 d11) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem xiphos1024_encaps_ct : ConstantTime .std encapsPolicy (encaps kopis1024) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem xiphos1024_decaps1_ct : ConstantTime .std decapsPolicy (decaps1 kopis1024) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem xiphos1024_decaps2_ct : ConstantTime .std decapsPolicy (decaps2 kopis1024 d11) :=
  .of_check (by decide +kernel) (by decide +kernel)

example : check .mulVar keygenPolicy (keygen kopis768 d11) = false := by decide +kernel
example : check .mulVar encapsPolicy (encaps kopis768) = false := by decide +kernel
example : check .mulVar decapsPolicy (decaps1 kopis768) = false := by decide +kernel
example : check .mulVar decapsPolicy (decaps2 kopis768 d11) = false := by decide +kernel

end KemImpl.Kopis.Xiphos
