/-
Privacy/XWingSuite.lean -- X-Wing, suite `0x01`, as an `ERCSuite` whose IND-CCA is proved, in the
random oracle model, from either half.

The suite's KEM is `hybridFn M (dhKEM F g) Key H` (`XWing.lean`): ML-KEM-768's role is played
by a correct core KEM `M`, X25519's by the Diffie-Hellman KEM, and the key is
`H (ss₁, ss₂, c₂, pk₂)`, X-Wing's combiner, with `H` a function standing for SHA3-256. Its
correctness follows from `M`'s and the DH KEM's (`hybridFn_correct`).

Its model (`xwingModel`) is the random oracle model: the games run `xwingRO`, which is `hybridRO`
with the combiner a query to VCVio's random oracle, under `ProbCompRuntime.rom`. Answered by `H`,
that oracle gives back the suite's KEM step for step (`fn_keygen`, `fn_encaps`, `fn_decaps`).

PROVED, the suite's IND-CCA field (`xwingSuite`'s `ind_cca`), from both directions: for every
IND-CCA adversary `A`,

    Adv(A) ≤ min (strongDHAdvantage (redSDH A) + c2priAdvantage M (redC2PRIrom A))
                 (Adv^{IND-CCA}_M (redMLKEM A))
             + max (preHit A) (mlHit A).

The first route is `XWingROM.xwing_indcca_of_x25519` (X25519's strong Diffie-Hellman and `M`'s
C2PRI), the second `XWingROM.xwing_indcca_of_mlkem` (`M`'s IND-CCA alone). The stated assumption
is the smaller of the two routes' advantages, so the bound is small if either half holds. The
slack is the larger guessing term: `preHit A ≤ q₁ / |F|` and `mlHit A ≤ (q₁ + q₂) / |SS|` for
`q₁` and `q₂` oracle and decapsulation queries in the adversary's two phases and a generator of
order `|F|`; `xwingSuite_ind_bound` states the field with these bounds.

PROVED, the suite's ANO-CCA field (`xwing_ano_cca`), from `XWingROM.xwing_anocca`: for every
ANO-CCA adversary `A`, with `A₁ = redANOR true A` and `A₀ = redANOR false A` its two IND-CCA
reductions,

    Adv(A) ≤ (indAdv A₁ + openAnoAdvantage M (redOpen A) + indAdv A₀) + (slack A₁ + slack A₀),

where `indAdv` and `slack` are the IND-CCA field's assumption and slack above. The assumption on
`M` is its anonymity with the challenge ciphertext also decapsulated under both keys
(`XWingANO.lean` says why plain anonymity is not enough); none is made of X25519.

NOT PROVED for this suite:
* The quantum random oracle model: the oracle is classical (see `XWingMLKEM.lean`).
* `M`'s open anonymity (`openAnoAdvantage`): an assumption in this file. `OpenAno.lean` bounds it
  by `M`'s IND-CCA, ANO-CCA and rejection pseudorandomness (`OpenAno.xwingSuite_ano_bound` states
  this field with that bound); rejection pseudorandomness is cited, not proved (Bao and Pan's
  Theorem 6, `OpenAno.lean`), and their Theorem 4 bounds `openAnoAdvantage` itself on paper.
* The curve, SHA3-256 and ML-KEM's decryption failures, as in `XWingROM.lean`.
-/
import Privacy.XWingMLKEM
import Privacy.XWingANO

open OracleComp OracleSpec ENNReal

namespace PQSAP

open XWingROM

/-- The smaller of two bounds, each an advantage plus a slack, is at most the smaller advantage
plus the larger slack. -/
theorem min_add_le_add_max (a b c d : ℝ≥0∞) : min (a + c) (b + d) ≤ min a b + max c d := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (add_le_add le_rfl (le_max_left _ _))
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (add_le_add le_rfl (le_max_right _ _))

section Suite

variable (M : KEM) [SampleableType M.Coins] [DecidableEq M.CT] [DecidableEq M.SS]
  [SampleableType M.SS] (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]
  (H : M.SS × G × G × G → Key)

/-- X-Wing's model: the random oracle model, with the combiner the oracle. Its scheme is
`xwingRO`, and answered by `H` it is the suite's KEM. -/
noncomputable def xwingModel : SecModel (hybridFn M (dhKEM F g) Key H) where
  ι := ℕ ⊕ (M.SS × G × G × G)
  spec := unifSpec + roSpec M (G := G) Key
  scheme := xwingRO M F g Key
  runtime := ProbCompRuntime.rom (roSpec M (G := G) Key)
  real := fnImpl Key H
  keygen_real := fn_keygen M (dhKEM F g) Key H
  encaps_real := fn_encaps M (dhKEM F g) Key H
  decaps_real := fn_decaps M (dhKEM F g) Key H

/-- The suite's IND-CCA assumption: an adversary for each problem (X25519's strong
Diffie-Hellman, `M`'s C2PRI, `M`'s IND-CCA). -/
abbrev XWingIndAssumption := (StrongDHAdversary G × C2PRIAdversary M) × M.toScheme.IND_CCA_Adversary

/-- Its advantage: the smaller of the two routes'. -/
noncomputable def xwingIndAdvantage (p : XWingIndAssumption M (G := G)) : ℝ≥0∞ :=
  min (strongDHAdvantage F g p.1.1 + c2priAdvantage M p.1.2)
    (M.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp p.2)

/-- The three reductions from an IND-CCA adversary against X-Wing. -/
noncomputable def xwingIndReduction (A : (xwingRO M F g Key).IND_CCA_Adversary) :
    XWingIndAssumption M (G := G) :=
  ((redSDH M F g Key A, redC2PRIrom M F g Key A), redMLKEM M F g Key A)

/-- The slack: the larger guessing term. -/
noncomputable def xwingIndSlack (A : (xwingRO M F g Key).IND_CCA_Adversary) : ℝ≥0∞ :=
  max (preHit M F g Key A) (mlHit M F g Key A)

/-- X-Wing's IND-CCA in the random oracle model, from either half. -/
theorem xwing_ind_cca (hM : M.Correct) (A : (xwingRO M F g Key).IND_CCA_Adversary) :
    (xwingRO M F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key)) A
      ≤ xwingIndAdvantage M F g (xwingIndReduction M F g Key A) + xwingIndSlack M F g Key A := by
  unfold xwingIndAdvantage xwingIndReduction xwingIndSlack
  exact (le_min ((xwing_indcca_of_x25519 M F g Key hM A).trans_eq (by ring))
    (xwing_indcca_of_mlkem M F g Key hM A)).trans (min_add_le_add_max _ _ _ _)

/-- X-Wing's ANO-CCA in the random oracle model, from its IND-CCA (through the two reductions
`AnoROM.redANOR`) and `M`'s open anonymity (through `redOpen`). -/
theorem xwing_ano_cca (hM : M.Correct) (A : (xwingRO M F g Key).ANO_CCA_Adversary) :
    (xwingRO M F g Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key)) A
      ≤ (xwingIndAdvantage M F g
            (xwingIndReduction M F g Key (AnoROM.redANOR (xwingRO M F g Key) true A))
          + openAnoAdvantage M.toScheme (redOpen M F g Key A)
          + xwingIndAdvantage M F g
            (xwingIndReduction M F g Key (AnoROM.redANOR (xwingRO M F g Key) false A)))
        + (xwingIndSlack M F g Key (AnoROM.redANOR (xwingRO M F g Key) true A)
          + xwingIndSlack M F g Key (AnoROM.redANOR (xwingRO M F g Key) false A)) := by
  refine (xwing_anocca M F g Key A).trans ?_
  calc _ ≤ (xwingIndAdvantage M F g
            (xwingIndReduction M F g Key (AnoROM.redANOR (xwingRO M F g Key) true A))
          + xwingIndSlack M F g Key (AnoROM.redANOR (xwingRO M F g Key) true A))
        + openAnoAdvantage M.toScheme (redOpen M F g Key A)
        + (xwingIndAdvantage M F g
            (xwingIndReduction M F g Key (AnoROM.redANOR (xwingRO M F g Key) false A))
          + xwingIndSlack M F g Key (AnoROM.redANOR (xwingRO M F g Key) false A)) :=
        add_le_add (add_le_add (xwing_ind_cca M F g Key hM _) le_rfl)
          (xwing_ind_cca M F g Key hM _)
    _ = _ := by ring

/-- X-Wing, suite `0x01`, as an `ERCSuite`: correct if `M` is, with its IND-CCA proved in the
random oracle model from either half, and its ANO-CCA from its IND-CCA and `M`'s open
anonymity. The IND-CCA assumption's adversary is a triple, one for each problem (X25519's strong
Diffie-Hellman, `M`'s C2PRI, `M`'s IND-CCA); its advantage is the smaller of the two routes'. The
ANO-CCA assumption's adversary is two such triples and an open-anonymity adversary against
`M`. -/
noncomputable def xwingSuite (hM : M.Correct) : ERCSuite where
  kem := hybridFn M (dhKEM F g) Key H
  correct := hybridFn_correct M (dhKEM F g) Key H hM (dhKEM_correct F g)
  model := xwingModel M F g Key H
  IndAssumption := XWingIndAssumption M (G := G)
  indAdvantage := xwingIndAdvantage M F g
  indReduction := xwingIndReduction M F g Key
  indSlack := xwingIndSlack M F g Key
  ind_cca := xwing_ind_cca M F g Key hM
  AnoAssumption := (XWingIndAssumption M (G := G) × XWingIndAssumption M (G := G))
    × M.toScheme.ANO_CCA_Adversary
  anoAdvantage p := xwingIndAdvantage M F g p.1.1 + openAnoAdvantage M.toScheme p.2
    + xwingIndAdvantage M F g p.1.2
  anoReduction A := ((xwingIndReduction M F g Key (AnoROM.redANOR (xwingRO M F g Key) true A),
      xwingIndReduction M F g Key (AnoROM.redANOR (xwingRO M F g Key) false A)),
    redOpen M F g Key A)
  anoSlack A := xwingIndSlack M F g Key (AnoROM.redANOR (xwingRO M F g Key) true A)
    + xwingIndSlack M F g Key (AnoROM.redANOR (xwingRO M F g Key) false A)
  ano_cca := xwing_ano_cca M F g Key hM
  indCited := xwingIndCited
  anoCited := xwingAnoCited

/-- The suite's IND-CCA field with the guessing terms bounded: if the adversary's phases make at
most `q₁` and `q₂` queries to the random oracle and to decapsulation and `r ↦ r • g` is
injective, its advantage is at most the stated assumption on its reductions plus the larger of
`q₁ / |F|` and `(q₁ + q₂) / |SS|`. -/
theorem xwingSuite_ind_bound [Fintype F] [Fintype M.SS] (hM : M.Correct)
    (hg : Function.Injective fun r : F => r • g)
    (A : (xwingRO M F g Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q₁)
    (hpost : ∀ st c k, IsQueryBoundP (A.postChallenge st c k) (fun t => counted t = true) q₂) :
    (xwingSuite M F g Key H hM).model.scheme.IND_CCA_Advantage
        (xwingSuite M F g Key H hM).model.runtime A
      ≤ (xwingSuite M F g Key H hM).indAdvantage ((xwingSuite M F g Key H hM).indReduction A)
        + max ((q₁ : ℝ≥0∞) / Fintype.card F) ((q₁ + q₂ : ℕ) / Fintype.card M.SS) :=
  ((xwingSuite M F g Key H hM).ind_cca A).trans (add_le_add le_rfl
    (max_le_max (preHit_le M F g Key hg A q₁ hpre) (mlHit_le M F g Key A q₁ q₂ hpre hpost)))

end Suite

end PQSAP
