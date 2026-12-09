import KemImpl.Kopis.TurboShake
import KemImpl.Kopis.Poly
import KemSpec.Kopis

/-!
# Kopis in the constant-time language

Key generation (`SkToPk`), encapsulation (`KemEncap`) and decapsulation (`KemDecap`) of the C2SP
Kopis document, one program per parameter set. Byte strings are arrays with one byte per cell.

Inputs and outputs:

* `keygen P`: secret key `sk` (32 bytes) → public key `pk`.
* `encaps P`: public key `pk`, encapsulation randomness `m` (32 bytes) → `ct`, shared key `ss`.
* `decaps P`: secret key `sk`, ciphertext `ct` → `ss`.

Kopis makes no secret-dependent decision: matrix and secret generation read fixed amounts of
TurboSHAKE output, rounding is an addition and a shift, and decapsulation compares the
re-encryption with `ct` in full and selects the key with a mask (`CT.memEq`, `CT.cmovArr`).
So there is no `declassify`.

The programs compute what the document specifies but share work where the result is the same:
decapsulation reuses the matrix `A` and the vector `b` from re-deriving the public key for the
re-encryption (the document deserializes them again from `pk`), and the message bits of the
decryption serve directly as the re-encrypted message.
-/

namespace KemImpl.Kopis
open CT KemImpl.Kopis.Poly
open KemSpec.Kopis (Params kopis512 kopis768 kopis1024)

/-- Copy `n` cells between arrays at expression offsets. -/
def cp (src : Arr) (srcOff : Exp) (dst : Arr) (dstOff : Exp) (n : Nat) : Stmt :=
  Poly.copy src srcOff dst dstOff n

/-- One coefficient of `GenSecret`: `x` holds `μ` bits, two slices of `μ/2`; the coefficient is
`hamming(low) − hamming(high)` mod `2¹³`. -/
def secretCoeff (P : Params) (x : Exp) : Exp :=
  let h := P.mu / 2
  (popcount h (x &&& c (2 ^ h - 1)) - popcount h (x >>> c h)) &&& 0x1FFF

/-- One coefficient of `DecodeMsg(v − (cm << (10 − t)))`, with `h2 = 2⁸ − 2^(10−t−1) + 4`. -/
def decodeE (P : Params) (x w : Exp) : Exp :=
  (((x - (w <<< c (10 - P.t))) + c (2 ^ 8 - 2 ^ (10 - P.t - 1) + 4)) &&& 0x3FF) >>> 9

/-- One coefficient of `CompressToRt(v' − (m << 9))`. -/
def cmE (P : Params) (x w : Exp) : Exp := (((x - (w <<< 9)) + 4) &&& 0x3FF) >>> c (10 - P.t)

/-- `GenMat(seed)` with `seed = seedA[seedOff … +32]`: entry `(i, j)` to `A[(iℓ + j)·256 …]`. -/
def genMat (P : Params) (seedA : Arr) (seedOff : Exp) (A : Arr) : Stmt := block [
  cp seedA seedOff "gmin" 0 32,
  forR "gi" 0 (c P.ell) (forR "gj" 0 (c P.ell) (block [
    st "gmin" 32 (v "gi"),
    st "gmin" 33 (v "gj"),
    TS.turboShake128 0x02 "gmin" 0 34 "gmbuf" 0 (256 * 13 / 8),
    unpack 13 "gmbuf" 0 A ((v "gi" * c P.ell + v "gj") * 256) 256]))]

/-- `GenSecret(seed)` with `seed = seedA[seedOff … +32]`, into `S[256i …]` for `i < ℓ`. A group
of `μ` bits holds two slices of `μ/2` bits; the coefficient is the difference of their weights,
mod `2¹³`. -/
def genSecret (P : Params) (seedA : Arr) (seedOff : Exp) (S : Arr) : Stmt :=
  block [
    cp seedA seedOff "gsin" 0 32,
    forR "gi" 0 (c P.ell) (block [
      st "gsin" 32 (v "gi"),
      TS.turboShake256 0x03 "gsin" 0 33 "gsbuf" 0 (P.mu * 256 / 8),
      unpack P.mu "gsbuf" 0 S (v "gi" * 256) 256 (secretCoeff P)])]

/-- `ExpandSecretKey(sk)` up to the public key. Leaves `exp` (`mat_seed || secret_seed || z`),
the matrix `A`, the secret `S` and its extension `E`, the 10-bit vector `Bv`, and `pk`. -/
def keyPart (P : Params) : Stmt :=
  let ell := P.ell
  block [
    cp "sk" 0 "kgin" 0 32,
    st "kgin" 32 (c ell),
    TS.turboShake256 0x01 "kgin" 0 33 "exp" 0 96,
    genMat P "exp" 0 "A",
    genSecret P "exp" 32 "S",
    extendVec ell "S" "E",
    -- b = CompressToR10(transpose(A) * s): entry i is Σ_j A[j][i] s[j]
    forR "bi" 0 (c ell)
      (innerProd ell "A" (fun j => (j * c ell + v "bi") * 256) "E" "Bv" (v "bi" * 256)),
    mapArr "Bv" (256 * ell) compress10,
    pack 10 "Bv" 0 "pk" 0 (256 * ell),
    cp "exp" 0 "pk" (c P.vecBytes) 32]

/-- `PkeEncrypt(r, pk, m)` given the matrix `A`, the 10-bit vector `Bv` of `pk`, the message
bits in `mbA[0 … 256)` and `r = rA[rOff … +32]`; the ciphertext goes to `outA`. -/
def encryptPart (P : Params) (rA : Arr) (rOff : Exp) (mbA : Arr) (outA : Arr) : Stmt :=
  let ell := P.ell
  block [
    genSecret P rA rOff "Sp",
    extendVec ell "Sp" "Ep",
    -- b' = CompressToR10(A * s'): entry i is Σ_j A[i][j] s'[j]
    forR "bi" 0 (c ell)
      (innerProd ell "A" (fun j => (v "bi" * c ell + j) * 256) "Ep" "Bp" (v "bi" * 256)),
    mapArr "Bp" (256 * ell) compress10,
    pack 10 "Bp" 0 outA 0 (256 * ell),
    -- v' = transpose(b) * (s' as VecR10); cm = CompressToRt(v' − (m << 9))
    innerProd ell "Bv" (fun j => j * 256) "Ep" "Vp" 0,
    forR "ek" 0 256 (block [
      ld "xv" "Vp" (v "ek"),
      ld "xw" mbA (v "ek"),
      st "cmp" (v "ek") (cmE P (v "xv") (v "xw"))]),
    pack P.t "cmp" 0 outA (c P.vecBytes) 256]

/-! ## The three operations -/

def keygen (P : Params) : Stmt := keyPart P

def encaps (P : Params) : Stmt :=
  let ell := P.ell
  block [
    -- pkh = TurboSHAKE256(pk, 32, DOMSEP_PKHASH); b = TurboSHAKE256(m || pkh, 64, DOMSEP_FO)
    cp "m" 0 "fo" 0 32,
    TS.turboShake256 0x04 "pk" 0 P.PK_SIZE "fo" 32 32,
    TS.turboShake256 0x05 "fo" 0 64 "fob" 0 64,
    cp "fob" 0 "ss" 0 32,
    -- PkeEncrypt(b[32..64], pk, m)
    genMat P "pk" (c P.vecBytes) "A",
    unpack 10 "pk" 0 "Bv" 0 (256 * ell),
    unpack 1 "m" 0 "mb" 0 256,
    encryptPart P "fob" 32 "mb" "ct"]

def decaps (P : Params) : Stmt :=
  let ell := P.ell
  block [
    keyPart P,
    TS.turboShake256 0x04 "pk" 0 P.PK_SIZE "fo" 32 32,
    -- PkeDecrypt(sk, ct): v = transpose(b') * (s as VecR10); m' = DecodeMsg(v − (cm << (10−t)))
    unpack 10 "ct" 0 "Bc" 0 (256 * ell),
    unpack P.t "ct" (c P.vecBytes) "cm" 0 256,
    innerProd ell "Bc" (fun j => j * 256) "E" "V" 0,
    forR "ek" 0 256 (block [
      ld "xv" "V" (v "ek"),
      ld "xw" "cm" (v "ek"),
      st "mb" (v "ek") (decodeE P (v "xv") (v "xw"))]),
    pack 1 "mb" 0 "fo" 0 256,
    -- b = TurboSHAKE256(m' || pkh, 64, DOMSEP_FO); c' = PkeEncrypt(b[32..64], pk, m')
    TS.turboShake256 0x05 "fo" 0 64 "fob" 0 64,
    encryptPart P "fob" 32 "mb" "ct2",
    -- implicit rejection: TurboSHAKE256(z || ct, 32, DOMSEP_NOREJECT), selected without a branch
    memEq "q_" "eq" "ct" "ct2" P.CT_SIZE,
    cp "exp" 64 "rin" 0 32,
    cp "ct" 0 "rin" 32 P.CT_SIZE,
    TS.turboShake256 0x06 "rin" 0 (32 + P.CT_SIZE) "rej" 0 32,
    cp "fob" 0 "ss" 0 32,
    cmovArr "q_" ((1 : Exp) - v "eq") "ss" "rej" 32]

/-! ## Constant time

Public variables are the loop counters only. The decapsulation policy adds the ciphertext, the
encapsulation policy the public key; key generation has no public input. Everything else,
including every value derived from the secret key or the encapsulation randomness (and, in
decapsulation, the re-derived public key), is secret. -/

def counters : List Var :=
  ["tz", "tb", "tj", "to", "Kir", "pc", "pg", "pe", "pv", "pk", "pj", "pt", "pm",
   "gi", "gj", "bi", "ek", "q_i"]

def keygenPolicy : Policy := ⟨counters, []⟩
def encapsPolicy : Policy := ⟨counters, ["pk"]⟩
def decapsPolicy : Policy := ⟨counters, ["ct"]⟩

theorem kopis512_keygen_ct : ConstantTime .std keygenPolicy (keygen kopis512) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem kopis512_encaps_ct : ConstantTime .std encapsPolicy (encaps kopis512) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem kopis512_decaps_ct : ConstantTime .std decapsPolicy (decaps kopis512) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem kopis768_keygen_ct : ConstantTime .std keygenPolicy (keygen kopis768) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem kopis768_encaps_ct : ConstantTime .std encapsPolicy (encaps kopis768) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem kopis768_decaps_ct : ConstantTime .std decapsPolicy (decaps kopis768) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem kopis1024_keygen_ct : ConstantTime .std keygenPolicy (keygen kopis1024) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem kopis1024_encaps_ct : ConstantTime .std encapsPolicy (encaps kopis1024) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem kopis1024_decaps_ct : ConstantTime .std decapsPolicy (decaps kopis1024) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-! Under `LeakModel.mulVar` (multiplier with operand-dependent timing) the checker rejects all
three programs: the ring products multiply secret coefficients. -/

example : check .mulVar keygenPolicy (keygen kopis768) = false := by decide +kernel
example : check .mulVar encapsPolicy (encaps kopis768) = false := by decide +kernel
example : check .mulVar decapsPolicy (decaps kopis768) = false := by decide +kernel

end KemImpl.Kopis
