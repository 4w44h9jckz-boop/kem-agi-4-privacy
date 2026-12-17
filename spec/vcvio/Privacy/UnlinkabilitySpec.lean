/-
Privacy/UnlinkabilitySpec.lean -- receiver unlinkability for one payment, for `n` payments and
with a scan oracle, for the suites of `SpecSuites.lean`: X-Wing's specification in the random
oracle model, and ML-KEM-1024's specification and programs in the standard model.

The unlinkability theorems are stated for any KEM in the random oracle model whose key generation
makes no oracle query (`UnlinkROM.unlinkabilityR`, `UnlinkMulti.multi_unlinkabilityR`,
`UnlinkScan.scan_unlinkabilityR`), and for any `ERCSuiteErr` in the standard model
(`UnlinkabilityErr.lean`, `UnlinkabilityScanErr.lean`). None of them uses the KEM's correctness,
so a suite's correctness error does not enter the bounds. This file applies them to the suites
and bounds the KEM's IND-CCA and ANO-CCA advantages by the suites' fields `ind_cca` and `ano_cca`.

PROVED, X-Wing's specification (`xwingSpecSuite δ₁ δ₂ h₁ h₂`), in the random oracle model with the
combiner SHA3-256 as the oracle, for a spend scheme whose tweak hides the spending key:
* `xwingSpecSuite_unlinkability`: one payment, the advantage at most the suite's IND-CCA term on
  `redIndR true A` and `redIndR false A`, `2 (q₁ + q₂) / 2^256` and its ANO-CCA term on
  `redAnoR A`. The suite's IND-CCA term is ML-KEM-768's IND-CCA advantage plus twice SHAKE256's
  generator advantage, plus `mlHit + δ₁`; its ANO-CCA term is ML-KEM-768's IND-CCA advantage on
  two reductions, its open anonymity, the generator advantages and `mlHit + δ₁` twice
  (`hybSeedSuiteErr`).
* `xwingSpecSuite_multi_unlinkability`: `n` payments, one such term per hybrid, with the
  derivation queries of all `n` payments.
* `xwingSpecSuite_scan_unlinkability`: one payment with a scan oracle, with the scan queries added
  to the guessing term.

PROVED, ML-KEM-1024 (suite `0x03`), in the standard model, for a spend scheme whose tweak hides
the spending key: for the specification (`mlkem1024SpecSuite δ hδ`) and the programs
(`mlkem1024ProgSuite δ hδ`), the bound on the suite's own terms for one payment
(`UnlinkErr.UnlinkabilityBound`), for `n` payments and with a scan oracle
(`UnlinkErr.ScanUnlinkabilityBound`). For the programs, `mlkem1024ProgSuite_unlinkability_spec`
states it on the specification's advantages:

  unlinkAdvantage_prog A ≤ (IND-CCA_spec(coreInd (redInd true A)) + 2 mlkemEpsDom)
                           + (IND-CCA_spec(coreInd (redInd false A)) + 2 mlkemEpsDom)
                           + 2 (q₁ + q₂) / 2^256
                           + (ANO-CCA_spec(coreAno (redAno A)) + 4 mlkemEpsDom).

The shared secrets are 32-byte strings (`card_bytesN`: `2^256` of them).

NAMED TERMS, not proved: as in `SpecSuites.lean`, ML-KEM's IND-CCA and ANO-CCA (cited), its open
anonymity, SHAKE256's generator advantage, `mlHit` and `mlkemEpsDom`.
-/
import Privacy.SpecSuites
import Privacy.UnlinkabilityScanErr
import Privacy.UnlinkabilityScanROM

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace SpecSuites

open Link KemSpec KemSpec.MLKEM UnlinkROM UnlinkMulti UnlinkScan

/-- There are `256^n` byte strings of length `n`. -/
theorem card_bytesN (n : Nat) : Fintype.card (BytesN n) = 256 ^ n := by
  rw [← Fintype.card_congr (vectorEquiv n), Fintype.card_congr (arrayVectorEquivFin UInt8 n),
    Fintype.card_fun, Fintype.card_fin, ← FinEnum.card_eq_fintypeCard]
  rfl

/-! ## X-Wing's specification, random oracle model -/

section XWingSpec

/-- The oracle's domain in X-Wing's games: the combiner's input. -/
abbrev xwingSpecD : Type :=
  (specKEM mlkem768).SS × x25519KEM.SS × x25519KEM.CT × x25519KEM.PK

/-- X-Wing's specification in the random oracle model, the scheme of `xwingSpecSuite`'s model:
the hybrid with key generation from the seed, the combiner the oracle. -/
noncomputable abbrev xwingSpecRO :=
  SeedPRG.hybSeeded (specKEM mlkem768) x25519KEM (BytesN 32) xwingSeedG

/-- Its key generation makes no oracle query. -/
theorem xwingSpecRO_keygen :
    xwingSpecRO.keygen = liftM ((fun s => SeedPRG.hybKG (specKEM mlkem768) x25519KEM
      (xwingSeedG s)) <$> ($ᵗ ((specKEM mlkem768).Coins × x25519KEM.Coins))) :=
  rfl

variable (δ₁ δ₂ : ℝ≥0∞) (h₁ : (specKEM mlkem768).corrErr ≤ δ₁) (h₂ : x25519KEM.corrErr ≤ δ₂)
  (S : SpendScheme) (Tag : Type) [SampleableType S.Priv] [SampleableType (S.Tweak × Tag)]

/-- **Receiver unlinkability for X-Wing's specification**, one payment, in the random oracle
model: `UnlinkROM.unlinkabilityR` for the scheme of `xwingSpecSuite`'s model, with its IND-CCA
and ANO-CCA advantages bounded by the suite's fields. The adversary queries the combiner's oracle
and the derivations; `q₁` and `q₂` bound its derivation queries. -/
theorem xwingSpecSuite_unlinkability (hT : TweakHides S Tag)
    (A : UnlinkAdversaryR xwingSpecD (BytesN 32) (BytesN 32) xwingSeededKEM.PK xwingSeededKEM.CT
      S Tag) (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => t.isRight = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => t.isRight = true) q₂) :
    unlinkAdvantageR S Tag xwingSpecRO A
      ≤ ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indAdvantage ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indReduction
            (redIndR S Tag xwingSpecRO true A))
          + (xwingSpecSuite δ₁ δ₂ h₁ h₂).indSlack (redIndR S Tag xwingSpecRO true A))
        + ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indAdvantage ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indReduction
            (redIndR S Tag xwingSpecRO false A))
          + (xwingSpecSuite δ₁ δ₂ h₁ h₂).indSlack (redIndR S Tag xwingSpecRO false A))
        + 2 * ((q₁ + q₂ : ℕ) * (Fintype.card (BytesN 32) : ℝ≥0∞)⁻¹)
        + ((xwingSpecSuite δ₁ δ₂ h₁ h₂).anoAdvantage ((xwingSpecSuite δ₁ δ₂ h₁ h₂).anoReduction
            (redAnoR S Tag xwingSpecRO A))
          + (xwingSpecSuite δ₁ δ₂ h₁ h₂).anoSlack (redAnoR S Tag xwingSpecRO A)) :=
  (unlinkabilityR S Tag xwingSpecRO _ xwingSpecRO_keygen hT A q₁ q₂ hpre hpost).trans
    (add_le_add (add_le_add (add_le_add ((xwingSpecSuite δ₁ δ₂ h₁ h₂).ind_cca _)
      ((xwingSpecSuite δ₁ δ₂ h₁ h₂).ind_cca _)) le_rfl) ((xwingSpecSuite δ₁ δ₂ h₁ h₂).ano_cca _))

/-- **Receiver unlinkability for X-Wing's specification, `n` payments**, in the random oracle
model: `UnlinkMulti.multi_unlinkabilityR` for the scheme of `xwingSpecSuite`'s model, each
hybrid's IND-CCA and ANO-CCA advantages bounded by the suite's fields. -/
theorem xwingSpecSuite_multi_unlinkability (hT : TweakHides S Tag)
    (A : MultiUnlinkAdversaryR xwingSpecD (BytesN 32) (BytesN 32) xwingSeededKEM.PK
      xwingSeededKEM.CT S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => t.isRight = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => t.isRight = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qg) :
    multiUnlinkAdvantageR S Tag xwingSpecRO A n
      ≤ ∑ i ∈ Finset.range n,
          (((xwingSpecSuite δ₁ δ₂ h₁ h₂).indAdvantage ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indReduction
                (redIndR S Tag xwingSpecRO true (redHybR S Tag xwingSpecRO A n i)))
              + (xwingSpecSuite δ₁ δ₂ h₁ h₂).indSlack
                (redIndR S Tag xwingSpecRO true (redHybR S Tag xwingSpecRO A n i)))
            + ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indAdvantage ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indReduction
                (redIndR S Tag xwingSpecRO false (redHybR S Tag xwingSpecRO A n i)))
              + (xwingSpecSuite δ₁ δ₂ h₁ h₂).indSlack
                (redIndR S Tag xwingSpecRO false (redHybR S Tag xwingSpecRO A n i)))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card (BytesN 32) : ℝ≥0∞)⁻¹)
            + ((xwingSpecSuite δ₁ δ₂ h₁ h₂).anoAdvantage ((xwingSpecSuite δ₁ δ₂ h₁ h₂).anoReduction
                (redAnoR S Tag xwingSpecRO (redHybR S Tag xwingSpecRO A n i)))
              + (xwingSpecSuite δ₁ δ₂ h₁ h₂).anoSlack
                (redAnoR S Tag xwingSpecRO (redHybR S Tag xwingSpecRO A n i)))) :=
  (multi_unlinkabilityR S Tag xwingSpecRO _ xwingSpecRO_keygen hT A n q₀ qg qs hpre hstep
    hguess).trans (Finset.sum_le_sum fun _ _ =>
      add_le_add (add_le_add (add_le_add ((xwingSpecSuite δ₁ δ₂ h₁ h₂).ind_cca _)
        ((xwingSpecSuite δ₁ δ₂ h₁ h₂).ind_cca _)) le_rfl) ((xwingSpecSuite δ₁ δ₂ h₁ h₂).ano_cca _))

/-- **Receiver unlinkability with a scan oracle for X-Wing's specification**, one payment, in the
random oracle model: `UnlinkScan.scan_unlinkabilityR` for the scheme of `xwingSpecSuite`'s model,
with its IND-CCA and ANO-CCA advantages bounded by the suite's fields. A scan decapsulates with
the specification's decapsulation, which queries the combiner's oracle. -/
theorem xwingSpecSuite_scan_unlinkability [DecidableEq Tag] (hT : TweakHides S Tag)
    (A : ScanAdversaryR xwingSpecD (BytesN 32) (BytesN 32) xwingSeededKEM.PK xwingSeededKEM.CT
      S Tag) (q₁ q₂ qs₁ qs₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDeriveQ t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDeriveQ t = true) q₂)
    (hspre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isScanQ t = true) qs₁)
    (hspost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isScanQ t = true) qs₂) :
    scanAdvantageR S Tag xwingSpecRO A
      ≤ ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indAdvantage ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indReduction
            (redIndSR S Tag xwingSpecRO true A))
          + (xwingSpecSuite δ₁ δ₂ h₁ h₂).indSlack (redIndSR S Tag xwingSpecRO true A))
        + ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indAdvantage ((xwingSpecSuite δ₁ δ₂ h₁ h₂).indReduction
            (redIndSR S Tag xwingSpecRO false A))
          + (xwingSpecSuite δ₁ δ₂ h₁ h₂).indSlack (redIndSR S Tag xwingSpecRO false A))
        + 2 * ((q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card (BytesN 32) : ℝ≥0∞)⁻¹)
        + ((xwingSpecSuite δ₁ δ₂ h₁ h₂).anoAdvantage ((xwingSpecSuite δ₁ δ₂ h₁ h₂).anoReduction
            (redAnoSR S Tag xwingSpecRO A))
          + (xwingSpecSuite δ₁ δ₂ h₁ h₂).anoSlack (redAnoSR S Tag xwingSpecRO A)) :=
  (scan_unlinkabilityR S Tag xwingSpecRO _ xwingSpecRO_keygen hT A q₁ q₂ qs₁ qs₂ hpre hpost hspre
    hspost).trans
    (add_le_add (add_le_add (add_le_add ((xwingSpecSuite δ₁ δ₂ h₁ h₂).ind_cca _)
      ((xwingSpecSuite δ₁ δ₂ h₁ h₂).ind_cca _)) le_rfl) ((xwingSpecSuite δ₁ δ₂ h₁ h₂).ano_cca _))

end XWingSpec

/-! ## ML-KEM-1024's specification and programs, standard model -/

section MLKEM1024

variable (δ : ℝ≥0∞) (hδ : (specKEM mlkem1024).corrErr ≤ δ)

/-- The specification suite's shared secrets have byte equality. -/
instance mlkem1024SpecSuite_decEqSS : DecidableEq (mlkem1024SpecSuite δ hδ).kem.SS :=
  inferInstanceAs (DecidableEq (BytesN 32))

/-- The specification suite's shared secrets are 32-byte strings. -/
instance mlkem1024SpecSuite_fintypeSS : Fintype (mlkem1024SpecSuite δ hδ).kem.SS :=
  inferInstanceAs (Fintype (BytesN 32))

/-- The programs' suite's shared secrets have byte equality. -/
instance mlkem1024ProgSuite_decEqSS : DecidableEq (mlkem1024ProgSuite δ hδ).kem.SS :=
  inferInstanceAs (DecidableEq (BytesN 32))

/-- The programs' suite's shared secrets are 32-byte strings. -/
instance mlkem1024ProgSuite_fintypeSS : Fintype (mlkem1024ProgSuite δ hδ).kem.SS :=
  inferInstanceAs (Fintype (BytesN 32))

variable (S : SpendScheme) (Tag : Type) [SampleableType S.Priv] [SampleableType (S.Tweak × Tag)]

/-- **Receiver unlinkability for ML-KEM-1024's specification**, one payment, on the suite's own
terms: its cited IND-CCA and ANO-CCA on the reductions `redInd` and `redAno`, whatever the
correctness error. -/
theorem mlkem1024SpecSuite_unlinkability (hT : TweakHides S Tag) :
    UnlinkErr.UnlinkabilityBound (mlkem1024SpecSuite δ hδ) S Tag
      (fun b A => UnlinkErr.redInd (mlkem1024SpecSuite δ hδ) S Tag b A)
      (UnlinkErr.redAno (mlkem1024SpecSuite δ hδ) S Tag) :=
  UnlinkErr.unlinkabilityBound_of_le _ S Tag hT _ _
    (fun _ _ => (mlkem1024SpecSuite δ hδ).ind_cca _) (fun _ => (mlkem1024SpecSuite δ hδ).ano_cca _)

/-- **Receiver unlinkability for ML-KEM-1024's programs**, one payment, on the suite's own terms:
the specification's IND-CCA and ANO-CCA on the reductions transferred by `coreInd` and `coreAno`,
plus `2 mlkemEpsDom` and `4 mlkemEpsDom`. -/
theorem mlkem1024ProgSuite_unlinkability (hT : TweakHides S Tag) :
    UnlinkErr.UnlinkabilityBound (mlkem1024ProgSuite δ hδ) S Tag
      (fun b A => UnlinkErr.redInd (mlkem1024ProgSuite δ hδ) S Tag b A)
      (UnlinkErr.redAno (mlkem1024ProgSuite δ hδ) S Tag) :=
  UnlinkErr.unlinkabilityBound_of_le _ S Tag hT _ _
    (fun _ _ => (mlkem1024ProgSuite δ hδ).ind_cca _) (fun _ => (mlkem1024ProgSuite δ hδ).ano_cca _)

/-- The programs' suite's IND-CCA term: the specification's advantage on `coreInd B`, plus
`2 mlkemEpsDom`. -/
theorem mlkem1024ProgSuite_ind_terms
    (B : (mlkem1024ProgSuite δ hδ).model.scheme.IND_CCA_Adversary) :
    (mlkem1024ProgSuite δ hδ).indAdvantage ((mlkem1024ProgSuite δ hδ).indReduction B)
        + (mlkem1024ProgSuite δ hδ).indSlack B
      = (specKEM mlkem1024).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
          (coreInd (hi := progLengths mlkem1024) (hs := specLengths mlkem1024) B)
        + 2 * mlkemEpsDom mlkem1024 := by
  unfold mlkem1024ProgSuite
  dsimp only

/-- The programs' suite's ANO-CCA term: the specification's advantage on `coreAno B`, plus
`4 mlkemEpsDom`. -/
theorem mlkem1024ProgSuite_ano_terms
    (B : (mlkem1024ProgSuite δ hδ).model.scheme.ANO_CCA_Adversary) :
    (mlkem1024ProgSuite δ hδ).anoAdvantage ((mlkem1024ProgSuite δ hδ).anoReduction B)
        + (mlkem1024ProgSuite δ hδ).anoSlack B
      = (specKEM mlkem1024).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp
          (coreAno (hi := progLengths mlkem1024) (hs := specLengths mlkem1024) B)
        + 4 * mlkemEpsDom mlkem1024 := by
  unfold mlkem1024ProgSuite
  dsimp only

/-- **The programs' unlinkability from the specification's terms.** For ML-KEM-1024's programs,
one payment: the specification's IND-CCA advantage on two reductions plus `2 mlkemEpsDom` each,
`2 (q₁ + q₂) / 2^256`, and the specification's ANO-CCA advantage on a third plus
`4 mlkemEpsDom`. -/
theorem mlkem1024ProgSuite_unlinkability_spec (hT : TweakHides S Tag)
    (A : UnlinkErr.UnlinkAdversary (mlkem1024ProgSuite δ hδ) S Tag) (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDerive t = true) q₂) :
    UnlinkErr.unlinkAdvantage (mlkem1024ProgSuite δ hδ) S Tag A
      ≤ ((specKEM mlkem1024).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (coreInd (hi := progLengths mlkem1024) (hs := specLengths mlkem1024)
              (UnlinkErr.redInd (mlkem1024ProgSuite δ hδ) S Tag true A))
          + 2 * mlkemEpsDom mlkem1024)
        + ((specKEM mlkem1024).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (coreInd (hi := progLengths mlkem1024) (hs := specLengths mlkem1024)
              (UnlinkErr.redInd (mlkem1024ProgSuite δ hδ) S Tag false A))
          + 2 * mlkemEpsDom mlkem1024)
        + 2 * ((q₁ + q₂ : ℕ) * (2 ^ 256 : ℝ≥0∞)⁻¹)
        + ((specKEM mlkem1024).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp
            (coreAno (hi := progLengths mlkem1024) (hs := specLengths mlkem1024)
              (UnlinkErr.redAno (mlkem1024ProgSuite δ hδ) S Tag A))
          + 4 * mlkemEpsDom mlkem1024) := by
  have h := mlkem1024ProgSuite_unlinkability δ hδ S Tag hT A q₁ q₂ hpre hpost
  have hc : (Fintype.card (mlkem1024ProgSuite δ hδ).kem.SS : ℝ≥0∞) = 2 ^ 256 := by
    change (Fintype.card (BytesN 32) : ℝ≥0∞) = _
    rw [card_bytesN, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
  beta_reduce at h
  rw [hc,
    mlkem1024ProgSuite_ind_terms δ hδ (UnlinkErr.redInd (mlkem1024ProgSuite δ hδ) S Tag true A),
    mlkem1024ProgSuite_ind_terms δ hδ (UnlinkErr.redInd (mlkem1024ProgSuite δ hδ) S Tag false A),
    mlkem1024ProgSuite_ano_terms δ hδ (UnlinkErr.redAno (mlkem1024ProgSuite δ hδ) S Tag A)] at h
  exact h

/-- **ML-KEM-1024's specification, `n` payments**, on the suite's own terms, one term per hybrid.
-/
theorem mlkem1024SpecSuite_multi_unlinkability (hT : TweakHides S Tag)
    (A : UnlinkErr.MultiUnlinkAdversary (mlkem1024SpecSuite δ hδ) S Tag) (n q₀ qg : ℕ)
    (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => isDerive t = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    UnlinkErr.multiUnlinkAdvantage (mlkem1024SpecSuite δ hδ) S Tag A n
      ≤ ∑ i ∈ Finset.range n,
          (((mlkem1024SpecSuite δ hδ).indAdvantage ((mlkem1024SpecSuite δ hδ).indReduction
                (UnlinkErr.redInd (mlkem1024SpecSuite δ hδ) S Tag true
                  (UnlinkErr.redHyb (mlkem1024SpecSuite δ hδ) S Tag A n i)))
              + (mlkem1024SpecSuite δ hδ).indSlack (UnlinkErr.redInd (mlkem1024SpecSuite δ hδ) S Tag
                  true (UnlinkErr.redHyb (mlkem1024SpecSuite δ hδ) S Tag A n i)))
            + ((mlkem1024SpecSuite δ hδ).indAdvantage ((mlkem1024SpecSuite δ hδ).indReduction
                (UnlinkErr.redInd (mlkem1024SpecSuite δ hδ) S Tag false
                  (UnlinkErr.redHyb (mlkem1024SpecSuite δ hδ) S Tag A n i)))
              + (mlkem1024SpecSuite δ hδ).indSlack (UnlinkErr.redInd (mlkem1024SpecSuite δ hδ) S Tag
                  false (UnlinkErr.redHyb (mlkem1024SpecSuite δ hδ) S Tag A n i)))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card (mlkem1024SpecSuite δ hδ).kem.SS : ℝ≥0∞)⁻¹)
            + ((mlkem1024SpecSuite δ hδ).anoAdvantage ((mlkem1024SpecSuite δ hδ).anoReduction
                (UnlinkErr.redAno (mlkem1024SpecSuite δ hδ) S Tag
                  (UnlinkErr.redHyb (mlkem1024SpecSuite δ hδ) S Tag A n i)))
              + (mlkem1024SpecSuite δ hδ).anoSlack (UnlinkErr.redAno (mlkem1024SpecSuite δ hδ) S Tag
                  (UnlinkErr.redHyb (mlkem1024SpecSuite δ hδ) S Tag A n i)))) :=
  UnlinkErr.multi_unlinkability_of_bound _ S Tag _ _
    (mlkem1024SpecSuite_unlinkability δ hδ S Tag hT) A n q₀ qg qs hpre hstep hguess

/-- **ML-KEM-1024's programs, `n` payments**, on the suite's own terms, one term per hybrid. -/
theorem mlkem1024ProgSuite_multi_unlinkability (hT : TweakHides S Tag)
    (A : UnlinkErr.MultiUnlinkAdversary (mlkem1024ProgSuite δ hδ) S Tag) (n q₀ qg : ℕ)
    (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => isDerive t = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    UnlinkErr.multiUnlinkAdvantage (mlkem1024ProgSuite δ hδ) S Tag A n
      ≤ ∑ i ∈ Finset.range n,
          (((mlkem1024ProgSuite δ hδ).indAdvantage ((mlkem1024ProgSuite δ hδ).indReduction
                (UnlinkErr.redInd (mlkem1024ProgSuite δ hδ) S Tag true
                  (UnlinkErr.redHyb (mlkem1024ProgSuite δ hδ) S Tag A n i)))
              + (mlkem1024ProgSuite δ hδ).indSlack (UnlinkErr.redInd (mlkem1024ProgSuite δ hδ) S Tag
                  true (UnlinkErr.redHyb (mlkem1024ProgSuite δ hδ) S Tag A n i)))
            + ((mlkem1024ProgSuite δ hδ).indAdvantage ((mlkem1024ProgSuite δ hδ).indReduction
                (UnlinkErr.redInd (mlkem1024ProgSuite δ hδ) S Tag false
                  (UnlinkErr.redHyb (mlkem1024ProgSuite δ hδ) S Tag A n i)))
              + (mlkem1024ProgSuite δ hδ).indSlack (UnlinkErr.redInd (mlkem1024ProgSuite δ hδ) S Tag
                  false (UnlinkErr.redHyb (mlkem1024ProgSuite δ hδ) S Tag A n i)))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card (mlkem1024ProgSuite δ hδ).kem.SS : ℝ≥0∞)⁻¹)
            + ((mlkem1024ProgSuite δ hδ).anoAdvantage ((mlkem1024ProgSuite δ hδ).anoReduction
                (UnlinkErr.redAno (mlkem1024ProgSuite δ hδ) S Tag
                  (UnlinkErr.redHyb (mlkem1024ProgSuite δ hδ) S Tag A n i)))
              + (mlkem1024ProgSuite δ hδ).anoSlack (UnlinkErr.redAno (mlkem1024ProgSuite δ hδ) S Tag
                  (UnlinkErr.redHyb (mlkem1024ProgSuite δ hδ) S Tag A n i)))) :=
  UnlinkErr.multi_unlinkability_of_bound _ S Tag _ _
    (mlkem1024ProgSuite_unlinkability δ hδ S Tag hT) A n q₀ qg qs hpre hstep hguess

variable [DecidableEq Tag]

/-- **ML-KEM-1024's specification with a scan oracle**, one payment, on the suite's own terms. -/
theorem mlkem1024SpecSuite_scan_unlinkability (hT : TweakHides S Tag) :
    UnlinkErr.ScanUnlinkabilityBound (mlkem1024SpecSuite δ hδ) S Tag
      (fun b A => UnlinkErr.redIndS (mlkem1024SpecSuite δ hδ) S Tag b A)
      (UnlinkErr.redAnoS (mlkem1024SpecSuite δ hδ) S Tag) :=
  UnlinkErr.scanUnlinkabilityBound_of_le _ S Tag hT _ _
    (fun _ _ => (mlkem1024SpecSuite δ hδ).ind_cca _) (fun _ => (mlkem1024SpecSuite δ hδ).ano_cca _)

/-- **ML-KEM-1024's programs with a scan oracle**, one payment, on the suite's own terms. A scan
decapsulates with the programs. -/
theorem mlkem1024ProgSuite_scan_unlinkability (hT : TweakHides S Tag) :
    UnlinkErr.ScanUnlinkabilityBound (mlkem1024ProgSuite δ hδ) S Tag
      (fun b A => UnlinkErr.redIndS (mlkem1024ProgSuite δ hδ) S Tag b A)
      (UnlinkErr.redAnoS (mlkem1024ProgSuite δ hδ) S Tag) :=
  UnlinkErr.scanUnlinkabilityBound_of_le _ S Tag hT _ _
    (fun _ _ => (mlkem1024ProgSuite δ hδ).ind_cca _) (fun _ => (mlkem1024ProgSuite δ hδ).ano_cca _)

end MLKEM1024

end SpecSuites

end PQSAP
