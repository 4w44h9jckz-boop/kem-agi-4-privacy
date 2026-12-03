/-
Privacy/XWing.lean -- X-Wing as the first suite with privacy terms (ERC `c43bf11`, suite `0x01`).

X-Wing is ML-KEM-768 with X25519, combined by SHA3-256 over both shared secrets, the X25519
ciphertext and the X25519 public key (draft-connolly-cfrg-xwing-kem). Here:

* X25519 is a Diffie-Hellman KEM over a group `G` with commutative scalars `F` (a prime field
  for X25519's subgroup) and a generator `g`
  (`dhKEM`; the curve, its clamping and its encodings are not modelled). Its correctness is
  proved (`dhKEM_correct`).
* PROVED, with no hardness assumption: the DH half's ciphertext does not depend on the
  receiver's key (`dhKEM_ciphertext_eq`, `dhKEM_ciphertext_indep`), so for an anonymity
  adversary that sees only ciphertexts, the two branches of VCVio's ANO-CPA experiment are the
  same computation (`dhKEM_ano_experiment_ciphertextOnly`): weak anonymity.
* DEFINED: the hybrid with the combiner as a random oracle (`hybridRO`), as a VCVio
  `KEMScheme` over `unifSpec + combinerSpec`, to run under `ProbCompRuntime.rom`.
* PROVED, in `Privacy/HybridINDCCA.lean`, in the standard model: a hybrid in this shape
  (`hybridKEM`, the combiner a function `F` keyed by the first half's secret) is IND-CCA if its
  first half is perfectly correct and IND-CCA and `F` is a one-point PRF:
  `Adv(A) ≤ Adv₁(redFirst true A) + prfAdvantage F (redPRF A) + Adv₁(redFirst false A)`
  (`hybrid_indcca_of_first`).
* PROVED, in `Privacy/HybridINDCCASecond.lean`, in the standard model: the same hybrid is
  IND-CCA if its second half is IND-CCA, its first half is C2PRI, both are correct, and `F`
  keyed by the second half's secret is a one-point PRF (`hybrid_indcca_of_second`). This does
  not cover X-Wing's X25519, which as a raw Diffie-Hellman KEM (`dhKEM`) is not IND-CCA:
  decapsulating `2 • c*` returns `2 • ss*`.
* PROVED, in `Privacy/XWingROM.lean`, in the random oracle model: X-Wing's X25519 side.
  `hybridRO` with a correct first half `K₁` and `dhKEM` is IND-CCA, with the combiner VCVio's
  random oracle: `Adv(A) ≤ preHit A + strongDHAdvantage (redSDH A) + c2priAdvantage K₁
  (redC2PRIrom A)` (`XWingROM.xwing_indcca_of_x25519`). `preHit A` is the probability that the
  adversary's phase before the challenge caches the challenge's combiner input. It is at most
  `q / |F|` when that phase makes `q` oracle and decapsulation queries and `r ↦ r • g` is
  injective (`XWingROM.preHit_le`, `XWingROM.xwing_indcca_of_x25519_bound`). Without the C2PRI
  term the statement is false:
  the combiner does not read the first half's ciphertext, so a second ciphertext `c₁'` that
  decapsulates to the same secret turns the query `(c₁', c₂*)` into the challenge key. X-Wing's
  proof from X25519 makes the same assumption of ML-KEM-768.
* STATED, NOT PROVED:
  - ANO-CCA from both halves (Bao and Pan's structure, ePrint 2026/396). Proved in part, in
    `Privacy/HybridANOCCA.lean`: for any KEM, key-revealing ANO-CCA is at most twice IND-CCA plus
    ciphertext-only anonymity (`ano_of_ind_wano`), and for the hybrid the IND-CCA terms come from
    its first half (`hybrid_anocca_of_first`). What remains is the hybrid's ciphertext-only
    anonymity from its halves': `Adv_wano(A) ≤ Adv_wano,1(C₁) + Adv_wano,2(C₂)` plus the
    combiner's query term, by the hop that switches the first half's key, then the second's.
  What remains: the reductions as VCVio programs, the decapsulation-oracle simulation on queries
  that reuse one half of the challenge, and the game hops with the random oracle's bad event.
* ML-KEM-768 and ML-KEM-1024 are KEMs of the core model taken as parameters, with their
  correctness as a hypothesis and their IND-CCA and anonymity as cited assumptions
  (`ERCSuite.ofCited`): Maram and Xagawa (ePrint 2022/1696) for round-3 Kyber's anonymity, and
  for FIPS 203 the conditions the ERC's Security Considerations state (CRYPTREC-EX-3502-2025,
  Section 4). X-Wing's suite record is built the same way: its IND-CCA and ANO-CCA are cited.
  The suite is built on the core model's `hybrid`, whose combiner reads both ciphertexts and
  not the public key, so the proved theorems above do not reach it until the suite is built
  on `hybridKEM` or `hybridRO`.
-/
import VCVio.CryptoFoundations.KeyEncapMech.ANO
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import Privacy.Suite

open OracleComp OracleSpec ENNReal

namespace PQSAP

/-! ## X25519 as a Diffie-Hellman KEM -/

section DH

variable (F : Type) [CommRing F] {G : Type} [AddCommGroup G] [Module F G] (g : G)

/-- X-Wing's X25519 half as a Diffie-Hellman KEM: the secret key is a scalar, the public key
and the ciphertext are multiples of the generator, and the shared secret is the DH value. -/
@[reducible] def dhKEM : KEM where
  PK := G
  SK := F
  CT := G
  SS := G
  Coins := F
  keygen c := (c • g, c)
  encaps pk r := (r • pk, r • g)
  decaps sk ct := sk • ct

theorem dhKEM_correct : (dhKEM F g).Correct := by
  intro kc ec
  show kc • (ec • g) = ec • (kc • g)
  rw [smul_smul, smul_smul, mul_comm]

variable [SampleableType F]

/-- The DH half's ciphertext is `r • g` for a uniform `r`, whatever the public key. -/
theorem dhKEM_ciphertext_eq (pk : G) :
    Prod.fst <$> (dhKEM F g).toScheme.encaps pk = (fun r : F => r • g) <$> ($ᵗ F) := by
  simp

/-- Weak anonymity, with no hardness assumption: the DH half's ciphertext does not depend on
the receiver's key. -/
theorem dhKEM_ciphertext_indep (pk pk' : G) :
    Prod.fst <$> (dhKEM F g).toScheme.encaps pk = Prod.fst <$> (dhKEM F g).toScheme.encaps pk' := by
  rw [dhKEM_ciphertext_eq, dhKEM_ciphertext_eq]

/-- An anonymity adversary that sees the challenge ciphertext but not the encapsulated key. -/
def ciphertextOnly {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    {kem : KEMScheme (OracleComp spec) K PK SK C} (State : Type) (pre : PK → PK → OracleComp spec State)
    (post : State → C → OracleComp spec Bool) : kem.ANO_CPA_Adversary where
  State := State
  preChallenge := pre
  postChallenge st c _ := post st c

/-- Weak anonymity in game form: for an adversary that sees only ciphertexts, VCVio's
ANO-CPA experiment is the same computation whichever key the challenge is encapsulated
under. -/
theorem dhKEM_ano_experiment_ciphertextOnly (State : Type) (pre : G → G → ProbComp State)
    (post : State → G → ProbComp Bool) :
    KEMScheme.ANO_CPA_Experiment (kem := (dhKEM F g).toScheme)
        (ciphertextOnly (kem := (dhKEM F g).toScheme) State pre post) false
      = KEMScheme.ANO_CPA_Experiment (kem := (dhKEM F g).toScheme)
        (ciphertextOnly (kem := (dhKEM F g).toScheme) State pre post) true := by
  simp only [KEMScheme.ANO_CPA_Experiment, ciphertextOnly, KEM.toScheme, bind_assoc, pure_bind]

end DH

/-! ## The hybrid with the combiner as a random oracle -/

section Hybrid

variable {K₁ PK₁ SK₁ C₁ K₂ PK₂ SK₂ C₂ Key : Type}

/-- X-Wing's combiner input, both shared secrets, the second half's ciphertext and public
key, answered by a random oracle with keys in `Key`. -/
abbrev combinerSpec (K₁ K₂ C₂ PK₂ Key : Type) : OracleSpec (K₁ × K₂ × C₂ × PK₂) :=
  (K₁ × K₂ × C₂ × PK₂) →ₒ Key

/-- The hybrid of two KEMs whose shared key is the random oracle on X-Wing's combiner input.
Decapsulation rejects when either half does. -/
noncomputable def hybridRO (A : KEMScheme ProbComp K₁ PK₁ SK₁ C₁)
    (B : KEMScheme ProbComp K₂ PK₂ SK₂ C₂) :
    KEMScheme (OracleComp (unifSpec + combinerSpec K₁ K₂ C₂ PK₂ Key)) Key (PK₁ × PK₂)
      (SK₁ × SK₂ × PK₂) (C₁ × C₂) where
  keygen := do
    let kp₁ ← liftM A.keygen
    let kp₂ ← liftM B.keygen
    return ((kp₁.1, kp₂.1), (kp₁.2, kp₂.2, kp₂.1))
  encaps pk := do
    let e₁ ← liftM (A.encaps pk.1)
    let e₂ ← liftM (B.encaps pk.2)
    let k ← (query (spec := unifSpec + combinerSpec K₁ K₂ C₂ PK₂ Key)
      (.inr (e₁.2, e₂.2, e₂.1, pk.2)) : OracleComp _ Key)
    return ((e₁.1, e₂.1), k)
  decaps sk c := do
    let k₁ ← liftM (A.decaps sk.1 c.1)
    let k₂ ← liftM (B.decaps sk.2.1 c.2)
    match k₁, k₂ with
    | some k₁, some k₂ =>
      some <$> (query (spec := unifSpec + combinerSpec K₁ K₂ C₂ PK₂ Key)
        (.inr (k₁, k₂, c.2, sk.2.2)) : OracleComp _ Key)
    | _, _ => return none

end Hybrid

/-! ## The ERC's suites as `ERCSuite`s

`0x03` is ML-KEM-1024; `0x01` is X-Wing, ML-KEM-768 with the DH KEM above combined by a
function `comb` standing for SHA3-256 (the core model's `hybrid`). The ML-KEM KEMs are
parameters with their correctness as a hypothesis; their IND-CCA and anonymity are cited. -/

/-- Where the suites' proofs are (the ERC's Section 2.2 and Security Considerations). -/
def mlkemIndCited : String :=
  "FIPS 203 (ML-KEM is IND-CCA2 secure, Section 3.2); the Fujisaki-Okamoto analysis of \
HHK17 in the (Q)ROM"
def mlkemAnoCited : String :=
  "Round-3 Kyber: Maram and Xagawa, ePrint 2022/1696. FIPS 203: anonymity in the QROM with a \
symmetric scheme, if ML-KEM is strongly collision-free under chosen-ciphertext attack and its \
K-PKE is strongly disjoint-simulatable and correct (CRYPTREC-EX-3502-2025, Section 4, as \
ERC-8441 reports)"
def xwingIndCited : String :=
  "X-Wing (Barbosa, Connolly, Duarte, Kaiser, Schwabe, Varner, Westerbaan, ePrint 2024/039): \
IND-CCA if ML-KEM-768 is and SHA3-256 is a PRF (standard model), or if X25519's strong \
Diffie-Hellman holds and ML-KEM-768 is C2PRI (random oracle); the first is machine-checked for \
hybridKEM in HybridINDCCA.lean and the second for hybridRO in XWingROM.lean, not yet for this \
suite's combiner"
def xwingAnoCited : String :=
  "ANO-CCA of a hybrid from both halves' (Bao and Pan, ePrint 2026/396), with ML-KEM-768's \
anonymity under the FIPS 203 conditions above and X25519's; machine-checked derivation open"

/-- ML-KEM-1024, suite `0x03`, as an `ERCSuite`. -/
noncomputable def mlkem1024Suite (M : KEM) [SampleableType M.Coins] [SampleableType M.SS]
    [DecidableEq M.CT] (hM : M.Correct) : ERCSuite :=
  ERCSuite.ofCited M hM mlkemIndCited mlkemAnoCited

/-- X-Wing, suite `0x01`, as an `ERCSuite`: ML-KEM-768 and the DH KEM, combined by `comb`. Its
correctness follows from ML-KEM-768's and the DH KEM's by the core model's `hybrid_correct`. -/
noncomputable def xwingSuite (M : KEM) (F : Type) [CommRing F] {G : Type} [AddCommGroup G]
    [Module F G] (g : G) (Out : Type)
    (comb : M.SS → (dhKEM F g).SS → M.CT → (dhKEM F g).CT → Out)
    [SampleableType (hybrid M (dhKEM F g) Out comb).Coins]
    [SampleableType Out] [DecidableEq (hybrid M (dhKEM F g) Out comb).CT]
    (hM : M.Correct) : ERCSuite :=
  ERCSuite.ofCited (hybrid M (dhKEM F g) Out comb)
    (hybrid_correct M (dhKEM F g) Out comb hM (dhKEM_correct F g)) xwingIndCited xwingAnoCited

end PQSAP
