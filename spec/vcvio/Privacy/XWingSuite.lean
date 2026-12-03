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

NOT PROVED for this suite:
* The quantum random oracle model: the oracle is classical (see `XWingMLKEM.lean`).
* ANO-CCA: cited, as its own assumption in this model through the identity reduction.
* The curve, SHA3-256 and ML-KEM's decryption failures, as in `XWingROM.lean`.
-/
import Privacy.XWingMLKEM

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

/-- X-Wing, suite `0x01`, as an `ERCSuite`: correct if `M` is, with its IND-CCA proved in the
random oracle model from either half, and its ANO-CCA cited. The assumption's adversary is a
triple, one for each problem (X25519's strong Diffie-Hellman, `M`'s C2PRI, `M`'s IND-CCA); its
advantage is the smaller of the two routes'. -/
noncomputable def xwingSuite (hM : M.Correct) : ERCSuite where
  kem := hybridFn M (dhKEM F g) Key H
  correct := hybridFn_correct M (dhKEM F g) Key H hM (dhKEM_correct F g)
  model := xwingModel M F g Key H
  IndAssumption := (StrongDHAdversary G × C2PRIAdversary M) × M.toScheme.IND_CCA_Adversary
  indAdvantage p := min (strongDHAdvantage F g p.1.1 + c2priAdvantage M p.1.2)
    (M.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp p.2)
  indReduction A := ((redSDH M F g Key A, redC2PRIrom M F g Key A), redMLKEM M F g Key A)
  indSlack A := max (preHit M F g Key A) (mlHit M F g Key A)
  ind_cca A := (le_min ((xwing_indcca_of_x25519 M F g Key hM A).trans_eq (by ring))
    (xwing_indcca_of_mlkem M F g Key hM A)).trans (min_add_le_add_max _ _ _ _)
  AnoAssumption := (xwingRO M F g Key).ANO_CCA_Adversary
  anoAdvantage := (xwingRO M F g Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
  anoReduction := id
  anoSlack _ := 0
  ano_cca _ := le_of_eq (add_zero _).symm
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
