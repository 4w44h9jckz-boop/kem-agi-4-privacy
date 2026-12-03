/-
Privacy/XWingSuite.lean -- X-Wing, suite `0x01`, as an `ERCSuite` whose IND-CCA is proved, in the
random oracle model.

The suite's KEM is `hybridFn M (dhKEM F g) Key H` (`XWing.lean`): ML-KEM-768's role is played
by a correct core KEM `M`, X25519's by the Diffie-Hellman KEM, and the key is
`H (ss₁, ss₂, c₂, pk₂)`, X-Wing's combiner, with `H` a function standing for SHA3-256. Its
correctness follows from `M`'s and the DH KEM's (`hybridFn_correct`).

Its model (`xwingModel`) is the random oracle model: the games run `xwingRO`, which is `hybridRO`
with the combiner a query to VCVio's random oracle, under `ProbCompRuntime.rom`. Answered by `H`,
that oracle gives back the suite's KEM step for step (`fn_keygen`, `fn_encaps`, `fn_decaps`).

PROVED, the suite's IND-CCA field (`xwingSuite`'s `ind_cca`, from
`XWingROM.xwing_indcca_of_x25519`): for every IND-CCA adversary `A`,

    Adv(A) ≤ (strongDHAdvantage (redSDH A) + c2priAdvantage M (redC2PRIrom A)) + preHit A.

The assumption is the pair: X25519's strong Diffie-Hellman and `M`'s C2PRI, with the reductions
`redSDH` and `redC2PRIrom` of `XWingROM.lean`. The slack is the guessing term `preHit A`, at most
`q / |F|` for `q` oracle and decapsulation queries before the challenge and a generator of order
`|F|` (`XWingROM.preHit_le`); `xwingSuite_ind_bound` states the field with that bound.

NOT PROVED for this suite:
* IND-CCA from ML-KEM-768 alone, the direction that holds against a quantum adversary. It is
  proved for `hybridKEM` (`hybrid_indcca_of_first`), whose combiner is a PRF keyed by the first
  half's secret, in the standard model, not for this suite's combiner. The field above rests on
  X25519, which a quantum adversary breaks.
* ANO-CCA: cited, as its own assumption in this model through the identity reduction.
* The curve, SHA3-256 and ML-KEM's decryption failures, as in `XWingROM.lean`.
-/
import Privacy.XWingROM

open OracleComp OracleSpec ENNReal

namespace PQSAP

open XWingROM

section Suite

variable (M : KEM) [SampleableType M.Coins] [DecidableEq M.CT] [DecidableEq M.SS]
  (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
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
random oracle model from X25519's strong Diffie-Hellman and `M`'s C2PRI, and its ANO-CCA cited.
The assumption's adversary is a pair, one for each problem, in `ULift` because the field's type
is `Type 1`. -/
noncomputable def xwingSuite (hM : M.Correct) : ERCSuite where
  kem := hybridFn M (dhKEM F g) Key H
  correct := hybridFn_correct M (dhKEM F g) Key H hM (dhKEM_correct F g)
  model := xwingModel M F g Key H
  IndAssumption := ULift (StrongDHAdversary G × C2PRIAdversary M)
  indAdvantage p := strongDHAdvantage F g p.down.1 + c2priAdvantage M p.down.2
  indReduction A := ⟨(redSDH M F g Key A, redC2PRIrom M F g Key A)⟩
  indSlack A := preHit M F g Key A
  ind_cca A := (xwing_indcca_of_x25519 M F g Key hM A).trans_eq (by ring)
  AnoAssumption := (xwingRO M F g Key).ANO_CCA_Adversary
  anoAdvantage := (xwingRO M F g Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
  anoReduction := id
  anoSlack _ := 0
  ano_cca _ := le_of_eq (add_zero _).symm
  indCited := xwingIndCited
  anoCited := xwingAnoCited

/-- The suite's IND-CCA field with the guessing term bounded: if the adversary's first phase
makes at most `q` queries to the random oracle and to decapsulation and `r ↦ r • g` is
injective, its advantage is at most the stated assumption on its reductions plus `q / |F|`. -/
theorem xwingSuite_ind_bound [Fintype F] (hM : M.Correct)
    (hg : Function.Injective fun r : F => r • g)
    (A : (xwingRO M F g Key).IND_CCA_Adversary) (q : ℕ)
    (hq : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q) :
    (xwingSuite M F g Key H hM).model.scheme.IND_CCA_Advantage
        (xwingSuite M F g Key H hM).model.runtime A
      ≤ (xwingSuite M F g Key H hM).indAdvantage ((xwingSuite M F g Key H hM).indReduction A)
        + q / Fintype.card F :=
  ((xwingSuite M F g Key H hM).ind_cca A).trans (add_le_add le_rfl (preHit_le M F g Key hg A q hq))

end Suite

end PQSAP
