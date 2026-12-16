/-
Privacy/SaltedFO.lean -- salted FrodoKEM's Fujisaki-Okamoto structure as a KEM in the random
oracle model, and its key-revealing anonymity from its IND-CCA and its ciphertext-only anonymity.

`saltedFO kgP enc dec` is the encapsulation of `spec/kem/KemSpec/Frodo.lean` (`encaps`, `decaps`)
over an abstract public-key encryption scheme with explicit coins: key generation `kgP`,
encryption `enc pk u r` and decryption `dec sk c`, which always returns a message.

  Encapsulation draws a message `u` and a salt, reads coins `r` and a seed `k` from the oracle at
  `(pk, u, salt)`, encrypts `u` with `r` to `c`, and returns the ciphertext `(c, salt)` and the
  key read from the oracle at `(c, salt, k)`.
  Decapsulation decrypts `c` to `u'`, reads `(r', k')` at `(pk, u', salt)`, and keys with `k'`
  if re-encrypting `u'` with `r'` gives `c`, and with its secret seed `s` otherwise (implicit
  rejection; it never returns `none`).

The model differs from the byte-level code in three ways: the two SHAKE calls are one random
oracle on the sum of their input types, each reading its part of one output `(r, k, key)`; the
oracle gives the coins directly, where FrodoKEM expands `seedSE` with a further SHAKE call; and
the public key stands in for its hash `pkh`.

PROVED (`saltedFO_ano`): for every adversary `A`, in the random oracle model,

  ANO-CCA(A) ≤ IND-CCA(redANOR true A) + wANO(A) + IND-CCA(redANOR false A),

where ANO-CCA is VCVio's key-revealing game, wANO the ciphertext-only one (`AnoROM.wanoAdvantageR`)
and `AnoROM.redANOR` the reductions of `AnoROM.lean`. It is `AnoROM.ano_of_ind_wanoR`: key
generation draws coins without querying the oracle.

NOT PROVED: `saltedFO`'s IND-CCA and its ciphertext-only anonymity, which stay named terms
(`KEMScheme.IND_CCA_Advantage`, `AnoROM.wanoAdvantageR`). The intended route is the classical-ROM
argument for implicit rejection: decapsulation answered from the oracle's table by checking
plaintexts, with the correctness error `δ` and the `γ`-spread of `enc` as slack, and then the
challenge ciphertext made uniform by the pseudorandomness of LWE ciphertexts. Its first step is
proved: `decaps_sim` (`SaltedFOSim.lean`, `SaltedFODecaps.lean`) bounds the total variation
between decapsulation with the secret key and decapsulation from the oracle's table by
`δ * (qG + qD) + γ * qD`. The challenge hops are not carried out. No paper's theorem is cited for either term. Not covered: the quantum random oracle
model, and the correctness of `saltedFO`.
-/
import Privacy.AnoROM

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace SaltedFO

/-- The oracle's inputs: the first SHAKE call's `(pk, u, salt)` and the second's
`(c, salt, k)`. -/
abbrev foDom (PK Msg Salt C Seed : Type) := (PK × Msg × Salt) ⊕ (C × Salt × Seed)

/-- One random oracle for both SHAKE calls; each reads its part of `(r, k, key)`. -/
abbrev foSpec (PK Msg Salt C Seed Coins Key : Type) :=
  foDom PK Msg Salt C Seed →ₒ (Coins × Seed × Key)

variable {PK SK Msg Coins C Salt Seed Key : Type} [SampleableType Msg] [SampleableType Salt]
  [SampleableType Seed]

/-- Salted FrodoKEM's Fujisaki-Okamoto transform with implicit rejection, in the random oracle
model. The secret key holds the encryption key, the public key and the rejection seed `s`. -/
noncomputable def saltedFO [DecidableEq C] (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) :
    KEMScheme (OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key)) Key PK
      (SK × PK × Seed) (C × Salt) where
  keygen := liftM (do
    let kp ← kgP
    let s ← $ᵗ Seed
    return (kp.1, (kp.2, kp.1, s)) : ProbComp _)
  encaps pk := do
    let u ← (liftM ($ᵗ Msg) : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) Msg)
    let salt ← (liftM ($ᵗ Salt) : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) Salt)
    let g ← (query (spec := unifSpec + foSpec PK Msg Salt C Seed Coins Key)
      (.inr (.inl (pk, u, salt))) : OracleComp _ (Coins × Seed × Key))
    let c := enc pk u g.1
    let h ← (query (spec := unifSpec + foSpec PK Msg Salt C Seed Coins Key)
      (.inr (.inr (c, salt, g.2.1))) : OracleComp _ (Coins × Seed × Key))
    return ((c, salt), h.2.2)
  decaps sk ct := do
    let u' := dec sk.1 ct.1
    let g ← (query (spec := unifSpec + foSpec PK Msg Salt C Seed Coins Key)
      (.inr (.inl (sk.2.1, u', ct.2))) : OracleComp _ (Coins × Seed × Key))
    let kHat := if enc sk.2.1 u' g.1 = ct.1 then g.2.1 else sk.2.2
    let h ← (query (spec := unifSpec + foSpec PK Msg Salt C Seed Coins Key)
      (.inr (.inr (ct.1, ct.2, kHat))) : OracleComp _ (Coins × Seed × Key))
    return some h.2.2

variable [DecidableEq PK] [DecidableEq Msg] [DecidableEq Salt] [DecidableEq C] [DecidableEq Seed]
  [SampleableType (Coins × Seed × Key)] [SampleableType Key]

/-- **Key-revealing anonymity of salted FrodoKEM's transform from its IND-CCA and its
ciphertext-only anonymity**, in the random oracle model. -/
theorem saltedFO_ano (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc
      dec).ANO_CCA_Adversary) :
    (saltedFO kgP enc dec).ANO_CCA_Advantage
        (ProbCompRuntime.rom (foSpec PK Msg Salt C Seed Coins Key)) A
      ≤ (saltedFO kgP enc dec).IND_CCA_Advantage
          (ProbCompRuntime.rom (foSpec PK Msg Salt C Seed Coins Key))
          (AnoROM.redANOR (saltedFO kgP enc dec) true A)
        + AnoROM.wanoAdvantageR (saltedFO kgP enc dec) A
        + (saltedFO kgP enc dec).IND_CCA_Advantage
          (ProbCompRuntime.rom (foSpec PK Msg Salt C Seed Coins Key))
          (AnoROM.redANOR (saltedFO kgP enc dec) false A) :=
  AnoROM.ano_of_ind_wanoR _ _ rfl A

end SaltedFO

end PQSAP
