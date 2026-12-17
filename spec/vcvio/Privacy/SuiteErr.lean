/-
Privacy/SuiteErr.lean -- the ERC's suite type with a correctness error, and X-Wing's suite on it
for any second KEM and a first KEM with a correctness error.

`ERCSuite` (`Suite.lean`) asks for a perfectly correct KEM (`correct : kem.Correct`), which
ML-KEM is not: its decryption fails with small probability. `ERCSuiteErr` has the same fields,
except that the correctness field is a bound `corrBound` on the correctness error `kem.corrErr`
(`XWingErr.lean`), the probability that VCVio's correctness experiment of the KEM outputs
`false` (`ERCSuiteErr.correctnessExperiment_le`).

DEFINED:
* `ERCSuiteErr`, and `ERCSuite.toErr`, an `ERCSuite` as an `ERCSuiteErr` with `corrBound = 0`
  and the same model, assumptions, reductions, slacks and citations.
* `ERCSuiteErr.ofCited K δ h`, a suite whose IND-CCA and ANO-CCA are cited, in the standard
  model, through the identity reduction, for a KEM with `K.corrErr ≤ δ`; `mlkem1024SuiteErr`,
  ML-KEM-1024 on it. `mlkem1024Suite_toErr`: `(mlkem1024Suite M hM).toErr` is
  `mlkem1024SuiteErr M 0 _`.
* `xwingModelErr K₁ K₂ Key H`, the random oracle model for `hybridFn K₁ K₂ Key H` with any second
  KEM `K₂`: the games run `XWingErr.hybRO K₁ K₂ Key`, which answered by `H` is `hybridFn`.
* `xwingSuiteErr K₁ K₂ Key H δ₁ δ₂ h₁ h₂ hct`, X-Wing's suite with first half `K₁`
  (`K₁.corrErr ≤ δ₁`) and second half `K₂` (`K₂.corrErr ≤ δ₂`, and `K₂.CtIndep`: its ciphertext
  does not depend on the public key); `xwingSuiteErrDH`, the case `K₂ = dhKEM F g` with
  `δ₂ = 0`.

PROVED:
* `corrErr_hybridFn_le`: `(hybridFn K₁ K₂ Key H).corrErr ≤ K₁.corrErr + K₂.corrErr`, for every
  combiner `H` (a union bound over the two halves' independent coins). So `xwingSuiteErr`'s
  correctness bound is `δ₁ + δ₂`.
* `xwingSuiteErr`'s IND-CCA field, from `XWingErr.hyb_indcca_of_first`: for every IND-CCA
  adversary `A`,

      Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redFirst A) + (mlHit A + δ₁).

  `xwingSuiteErr_ind_bound` states it with `mlHit A ≤ (q₁ + q₂) / |SS₁|`.
* `xwingSuiteErr`'s ANO-CCA field, from `XWingErr.hyb_anocca_of_first`: for every ANO-CCA
  adversary `A`, with `A₁ = redANOR true A` and `A₀ = redANOR false A`,

      Adv(A) ≤ (Adv₁(redFirst A₁) + openAnoAdvantage K₁ (redOpenG A) + Adv₁(redFirst A₀))
               + ((mlHit A₁ + δ₁) + (mlHit A₀ + δ₁)),

  with `Adv₁` the first half's IND-CCA advantage: the first half's IND-CCA, its open anonymity,
  `δ₁` twice, and the guessing terms. Nothing is assumed of `K₂` for IND-CCA; ANO-CCA uses
  `K₂.CtIndep` (`XWingANOErr.lean` says why it cannot be dropped).

NOT PROVED HERE:
* The list-level theorems of `Suite.lean` (`erc_pay_found`, ...) use the suites' perfect
  correctness, and are not restated for `ERCSuiteErr`.
* The route through X25519's strong Diffie-Hellman, which `xwingSuite` (`XWingSuite.lean`) also
  uses, is not part of `xwingSuiteErr`'s IND-CCA field: it stays over a prime-order group with a
  perfectly correct first half.
* The first half's IND-CCA and open anonymity are assumptions; the oracle is classical.
-/
import Privacy.XWingANOErr
import Privacy.XWingSuite

open OracleComp OracleSpec ENNReal

namespace PQSAP

/-! ## The suite type with a correctness error -/

/-- A suite of the ERC (Section 2.2) whose KEM may fail to decapsulate: as `ERCSuite`, with the
correctness field a bound on the correctness error. -/
structure ERCSuiteErr where
  kem : KEM
  [coins : SampleableType kem.Coins]
  [keys : SampleableType kem.SS]
  [ctEq : DecidableEq kem.CT]
  /-- The bound on the correctness error. -/
  corrBound : ℝ≥0∞
  /-- Correctness up to `corrBound`, machine-checked. -/
  correct : kem.corrErr ≤ corrBound
  /-- The model the two games below run in: the standard model, or the random oracle model. -/
  model : SecModel kem
  /-- The IND-CCA assumption: its adversaries and their advantage. -/
  IndAssumption : Type 1
  indAdvantage : IndAssumption → ℝ≥0∞
  /-- The named reduction from an IND-CCA adversary against the suite's KEM. -/
  indReduction : model.scheme.IND_CCA_Adversary → IndAssumption
  indSlack : model.scheme.IND_CCA_Adversary → ℝ≥0∞
  ind_cca : ∀ A, model.scheme.IND_CCA_Advantage model.runtime A
    ≤ indAdvantage (indReduction A) + indSlack A
  /-- The ANO-CCA assumption, reduction and bound, in the same form. -/
  AnoAssumption : Type 1
  anoAdvantage : AnoAssumption → ℝ≥0∞
  anoReduction : model.scheme.ANO_CCA_Adversary → AnoAssumption
  anoSlack : model.scheme.ANO_CCA_Adversary → ℝ≥0∞
  ano_cca : ∀ A, model.scheme.ANO_CCA_Advantage model.runtime A
    ≤ anoAdvantage (anoReduction A) + anoSlack A
  /-- Where the published proofs are, with their models and conditions (Section 2.2). -/
  indCited : String
  anoCited : String

attribute [instance] ERCSuiteErr.coins ERCSuiteErr.keys ERCSuiteErr.ctEq

/-- The suite's correctness bound bounds the probability that VCVio's correctness experiment of
its KEM fails. -/
theorem ERCSuiteErr.correctnessExperiment_le (s : ERCSuiteErr) [DecidableEq s.kem.SS] :
    Pr{let b ← s.kem.toScheme.correctnessExperiment}[b = false] ≤ s.corrBound :=
  (s.kem.corrErr_eq).symm ▸ s.correct

/-- A perfectly correct suite as a suite with correctness error `0`. -/
noncomputable def ERCSuite.toErr (s : ERCSuite) : ERCSuiteErr where
  kem := s.kem
  corrBound := 0
  correct := (s.kem.corrErr_eq_zero s.correct).le
  model := s.model
  IndAssumption := s.IndAssumption
  indAdvantage := s.indAdvantage
  indReduction := s.indReduction
  indSlack := s.indSlack
  ind_cca := s.ind_cca
  AnoAssumption := s.AnoAssumption
  anoAdvantage := s.anoAdvantage
  anoReduction := s.anoReduction
  anoSlack := s.anoSlack
  ano_cca := s.ano_cca
  indCited := s.indCited
  anoCited := s.anoCited

/-- A suite whose IND-CCA and ANO-CCA are cited rather than proved here, in the standard model,
for a KEM with correctness error at most `δ`: each is its own assumption, through the identity
reduction, as in `ERCSuite.ofCited`. -/
noncomputable def ERCSuiteErr.ofCited (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] (δ : ℝ≥0∞) (h : K.corrErr ≤ δ) (indCited anoCited : String) :
    ERCSuiteErr where
  kem := K
  corrBound := δ
  correct := h
  model := SecModel.standard K
  IndAssumption := K.toScheme.IND_CCA_Adversary
  indAdvantage := K.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
  indReduction := id
  indSlack := fun _ => 0
  ind_cca := fun _ => le_of_eq (add_zero _).symm
  AnoAssumption := K.toScheme.ANO_CCA_Adversary
  anoAdvantage := K.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp
  anoReduction := id
  anoSlack := fun _ => 0
  ano_cca := fun _ => le_of_eq (add_zero _).symm
  indCited := indCited
  anoCited := anoCited

/-- ML-KEM-1024, suite `0x03`, as an `ERCSuiteErr`, for a KEM with correctness error at most
`δ`. -/
noncomputable def mlkem1024SuiteErr (M : KEM) [SampleableType M.Coins] [SampleableType M.SS]
    [DecidableEq M.CT] (δ : ℝ≥0∞) (hδ : M.corrErr ≤ δ) : ERCSuiteErr :=
  ERCSuiteErr.ofCited M δ hδ mlkemIndCited mlkemAnoCited

/-- `mlkem1024Suite` with correctness error `0` is `mlkem1024SuiteErr` at `δ = 0`. -/
theorem mlkem1024Suite_toErr (M : KEM) [SampleableType M.Coins] [SampleableType M.SS]
    [DecidableEq M.CT] (hM : M.Correct) :
    (mlkem1024Suite M hM).toErr = mlkem1024SuiteErr M 0 (M.corrErr_eq_zero hM).le :=
  rfl

/-! ## The hybrid's correctness error -/

section Prod

variable {α β : Type} [SampleableType α] [SampleableType β]

/-- An event of the first coordinates of two uniform product draws. -/
theorem prEvent_uniformSample_prod_fst₂ (p : α → α → Prop) :
    Pr{let x ← $ᵗ (α × β); let y ← $ᵗ (α × β)}[p x.1 y.1]
      = Pr{let a ← $ᵗ α; let a' ← $ᵗ α}[p a a'] := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [prEvent_norm]
  refine prEvent_bind_congr_of_support _ _ _ fun a _ => ?_
  rw [OracleComp.prEvent_bind_const]
  exact (SampleableType.prEvent_uniformSample_prod (fun z : α × β => p a z.1)).symm.trans
    (SampleableType.prEvent_uniformSample_fst (fun x => p a x))

/-- An event of the second coordinates of two uniform product draws. -/
theorem prEvent_uniformSample_prod_snd₂ (p : β → β → Prop) :
    Pr{let x ← $ᵗ (α × β); let y ← $ᵗ (α × β)}[p x.2 y.2]
      = Pr{let b ← $ᵗ β; let b' ← $ᵗ β}[p b b'] := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [prEvent_norm]
  rw [OracleComp.prEvent_bind_const]
  refine prEvent_bind_congr_of_support _ _ _ fun b _ => ?_
  exact OracleComp.prEvent_bind_const _ _

end Prod

section Hyb

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins] (Key : Type)

/-- The hybrid's correctness error is at most the sum of its halves', whatever the combiner:
if both halves decapsulate correctly, the combiner gets the same input. -/
theorem corrErr_hybridFn_le (H : K₁.SS × K₂.SS × K₂.CT × K₂.PK → Key) :
    (hybridFn K₁ K₂ Key H).corrErr ≤ K₁.corrErr + K₂.corrErr := by
  refine le_trans ?_ (add_le_add
    (prEvent_uniformSample_prod_fst₂ (β := K₂.Coins) fun kc ec =>
      K₁.decaps (K₁.keygen kc).2 (K₁.encaps (K₁.keygen kc).1 ec).2
        ≠ (K₁.encaps (K₁.keygen kc).1 ec).1).le
    (prEvent_uniformSample_prod_snd₂ (α := K₁.Coins) fun kc ec =>
      K₂.decaps (K₂.keygen kc).2 (K₂.encaps (K₂.keygen kc).1 ec).2
        ≠ (K₂.encaps (K₂.keygen kc).1 ec).1).le)
  unfold KEM.corrErr
  refine (prEvent_bind_mono_of_support _ _ _ fun kc _ =>
    prEvent_mono_of_support _ _ (fun ec : K₁.Coins × K₂.Coins =>
      K₁.decaps (K₁.keygen kc.1).2 (K₁.encaps (K₁.keygen kc.1).1 ec.1).2
          ≠ (K₁.encaps (K₁.keygen kc.1).1 ec.1).1
        ∨ K₂.decaps (K₂.keygen kc.2).2 (K₂.encaps (K₂.keygen kc.2).1 ec.2).2
          ≠ (K₂.encaps (K₂.keygen kc.2).1 ec.2).1) fun ec _ hne => ?_).trans ?_
  · by_contra hc
    simp only [not_or, not_not] at hc
    exact hne (by simp only [hybridFn, hc.1, hc.2])
  · exact XWingErr.prEvent_bind_le_add_of_support _ _ _ _ fun kc _ => prEvent_or_le _ _ _

end Hyb

/-! ## X-Wing's suite with a correctness error -/

section XWing

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins] [DecidableEq K₁.CT]
  [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT] [DecidableEq K₂.PK]
  [SampleableType K₁.SS] (Key : Type) [SampleableType Key]
  (H : K₁.SS × K₂.SS × K₂.CT × K₂.PK → Key)

/-- The random oracle model for `hybridFn K₁ K₂ Key H`, any second half: the games run
`XWingErr.hybRO`, with the combiner the oracle, and answered by `H` it is the suite's KEM. -/
noncomputable def xwingModelErr : SecModel (hybridFn K₁ K₂ Key H) where
  ι := ℕ ⊕ (K₁.SS × K₂.SS × K₂.CT × K₂.PK)
  spec := unifSpec + XWingErr.roSpec K₁ K₂ Key
  scheme := XWingErr.hybRO K₁ K₂ Key
  runtime := ProbCompRuntime.rom (XWingErr.roSpec K₁ K₂ Key)
  real := fnImpl Key H
  keygen_real := fn_keygen K₁ K₂ Key H
  encaps_real := fn_encaps K₁ K₂ Key H
  decaps_real := fn_decaps K₁ K₂ Key H

/-- Where the proofs of `xwingSuiteErr`'s fields are. -/
def xwingIndCitedErr : String :=
  "X-Wing (Barbosa, Connolly, Duarte, Kaiser, Schwabe, Varner, Westerbaan, ePrint 2024/039): \
IND-CCA if ML-KEM-768 is and SHA3-256 is a random oracle. Machine-checked for this suite in the \
classical random oracle model (XWingErr.lean), for any second KEM and a first KEM with a \
correctness error, which enters the bound once"
def xwingAnoCitedErr : String :=
  "ANO-CCA of a hybrid from both halves' (Bao and Pan, ePrint 2026/396). Machine-checked for this \
suite in the classical random oracle model (XWingANOErr.lean): from the first half's IND-CCA and \
its anonymity with the challenge ciphertext also decapsulated under both keys, which this \
repository neither proves nor cites, for a second KEM whose ciphertext does not depend on the \
public key and a first KEM with a correctness error, which enters the bound twice"

variable (δ₁ δ₂ : ℝ≥0∞)

/-- X-Wing's suite as an `ERCSuiteErr`: first half `K₁` with correctness error at most `δ₁`,
second half `K₂` with correctness error at most `δ₂` whose ciphertext does not depend on the
public key, combiner `H`, in the random oracle model. Its IND-CCA is the route through the first
half (`XWingErr.hyb_indcca_of_first`), its ANO-CCA that route twice and the first half's open
anonymity (`XWingErr.hyb_anocca_of_first`). The IND-CCA assumption's adversary is an IND-CCA
adversary against `K₁`; the ANO-CCA assumption's is two of them and an open-anonymity adversary
against `K₁`. -/
noncomputable def xwingSuiteErr (h₁ : K₁.corrErr ≤ δ₁) (h₂ : K₂.corrErr ≤ δ₂)
    (hct : K₂.CtIndep) : ERCSuiteErr where
  kem := hybridFn K₁ K₂ Key H
  corrBound := δ₁ + δ₂
  correct := (corrErr_hybridFn_le K₁ K₂ Key H).trans (add_le_add h₁ h₂)
  model := xwingModelErr K₁ K₂ Key H
  IndAssumption := K₁.toScheme.IND_CCA_Adversary
  indAdvantage := K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
  indReduction := XWingErr.redFirst K₁ K₂ Key
  indSlack A := XWingErr.mlHit K₁ K₂ Key A + δ₁
  ind_cca A := ((XWingErr.hyb_indcca_of_first K₁ K₂ Key A).trans
    (add_le_add le_rfl h₁)).trans_eq (add_assoc _ _ _)
  AnoAssumption := (K₁.toScheme.IND_CCA_Adversary × K₁.toScheme.IND_CCA_Adversary)
    × K₁.toScheme.ANO_CCA_Adversary
  anoAdvantage p := K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp p.1.1
    + openAnoAdvantage K₁.toScheme p.2
    + K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp p.1.2
  anoReduction A :=
    ((XWingErr.redFirst K₁ K₂ Key (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) true A),
      XWingErr.redFirst K₁ K₂ Key (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) false A)),
    XWingErr.redOpenG K₁ K₂ Key A)
  anoSlack A :=
    (XWingErr.mlHit K₁ K₂ Key (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) true A) + δ₁)
      + (XWingErr.mlHit K₁ K₂ Key (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) false A) + δ₁)
  ano_cca A := by
    refine (XWingErr.hyb_anocca_of_first K₁ K₂ Key hct A).trans (le_of_le_of_eq
      (add_le_add (add_le_add (add_le_add le_rfl h₁) le_rfl) (add_le_add le_rfl h₁)) ?_)
    dsimp only
    ring
  indCited := xwingIndCitedErr
  anoCited := xwingAnoCitedErr

/-- The suite's IND-CCA field with the guessing term bounded: if the adversary's phases make at
most `q₁` and `q₂` queries to the random oracle and to decapsulation, its advantage is at most
the first half's IND-CCA advantage of the reduction plus `(q₁ + q₂) / |SS₁| + δ₁`. -/
theorem xwingSuiteErr_ind_bound [Fintype K₁.SS] (h₁ : K₁.corrErr ≤ δ₁) (h₂ : K₂.corrErr ≤ δ₂)
    (hct : K₂.CtIndep) (A : (XWingErr.hybRO K₁ K₂ Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => XWingROM.counted t = true) q₁)
    (hpost : ∀ st c k,
      IsQueryBoundP (A.postChallenge st c k) (fun t => XWingROM.counted t = true) q₂) :
    (xwingSuiteErr K₁ K₂ Key H δ₁ δ₂ h₁ h₂ hct).model.scheme.IND_CCA_Advantage
        (xwingSuiteErr K₁ K₂ Key H δ₁ δ₂ h₁ h₂ hct).model.runtime A
      ≤ (xwingSuiteErr K₁ K₂ Key H δ₁ δ₂ h₁ h₂ hct).indAdvantage
          ((xwingSuiteErr K₁ K₂ Key H δ₁ δ₂ h₁ h₂ hct).indReduction A)
        + ((q₁ + q₂ : ℕ) / Fintype.card K₁.SS + δ₁) :=
  ((xwingSuiteErr K₁ K₂ Key H δ₁ δ₂ h₁ h₂ hct).ind_cca A).trans (add_le_add le_rfl
    (add_le_add (XWingErr.mlHit_le K₁ K₂ Key A q₁ q₂ hpre hpost) le_rfl))

end XWing

section DH

variable (K₁ : KEM) [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS]
  [SampleableType K₁.SS] (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G]
  [Module F G] [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]
  (H : K₁.SS × G × G × G → Key)

/-- X-Wing, suite `0x01`, as an `ERCSuiteErr`: `xwingSuiteErr` with the Diffie-Hellman KEM as
its second half (correct, and its ciphertext does not depend on the key), for a first half with
correctness error at most `δ`. Its games run `XWingErr.hybRO K₁ (dhKEM F g) Key`, which is
`XWingROM.xwingRO K₁ F g Key` by definition. -/
noncomputable def xwingSuiteErrDH (δ : ℝ≥0∞) (h : K₁.corrErr ≤ δ) : ERCSuiteErr :=
  xwingSuiteErr K₁ (dhKEM F g) Key H δ 0 h ((dhKEM F g).corrErr_eq_zero (dhKEM_correct F g)).le
    (dhKEM_ctIndep F g)

/-- The correctness bound of X-Wing's suite is the first half's. -/
theorem xwingSuiteErrDH_corrBound (δ : ℝ≥0∞) (h : K₁.corrErr ≤ δ) :
    (xwingSuiteErrDH K₁ F g Key H δ h).corrBound = δ :=
  add_zero δ

end DH

end PQSAP
