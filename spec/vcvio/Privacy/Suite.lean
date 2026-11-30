/-
Privacy/Suite.lean -- the ERC's suite type (erc/erc-agile-kem-suites.md, Section 2.2 at
`c43bf11`) in VCVio, and the list-level model of `spec/lean/Lists.lean` built on it.

* A KEM of the core model (`PQSAP.KEM`, explicit coins) runs as a VCVio `KEMScheme` over
  `ProbComp`, its coins sampled uniformly (`KEM.toScheme`). Its functional correctness gives
  VCVio's perfect correctness (`KEM.toScheme_perfectlyCorrect`).
* `ERCSuite` bundles a KEM with its correctness and with its IND-CCA and ANO-CCA, each as a
  reduction to a stated assumption: the assumption's adversaries and advantage, a named
  reduction from the KEM game's adversaries, a slack term, and the bound. The games are
  VCVio's `KEMScheme.IND_CCA_Game` and the key-revealing `KEMScheme.ANO_CCA_Game` (Grubbs,
  Maram and Paterson's shape). A suite without these fields cannot be constructed.
* A property that is cited rather than proved is stated as its own assumption, through the
  identity reduction (`ERCSuite.ofCited`): the KEM's own IND-CCA or ANO-CCA advantage then
  appears, as a named term, in every bound built on the suite. The type does not check a
  citation; the ERC's Section 2.2 asks for one, and `indCited` and `anoCited` carry it.
* The list-level model of `Lists.lean` runs on a family of `ERCSuite`s (`ercAgile`), so every
  list theorem there holds for it from the suites' correctness fields alone
  (`erc_pay_found`, `erc_pay_found_under_chosen`).

An assumption appears only as a hypothesis or as a field of a structure value, never as an
`axiom` or `sorry`: `Axioms.lean` checks that every theorem here rests on Lean's standard axioms.
-/
import VCVio.CryptoFoundations.KeyEncapMech.ANO
import PQSAP
import Lists

open OracleComp OracleSpec ENNReal

namespace PQSAP

/-! ## A core KEM as a VCVio `KEMScheme` -/

/-- A KEM of the core model as a `KEMScheme` over `ProbComp`: key generation and
encapsulation draw their coins uniformly, and decapsulation never rejects. -/
@[reducible] noncomputable def KEM.toScheme (K : KEM) [SampleableType K.Coins] :
    KEMScheme ProbComp K.SS K.PK K.SK K.CT where
  keygen := do
    let c ← $ᵗ K.Coins
    return K.keygen c
  encaps pk := do
    let c ← $ᵗ K.Coins
    return ((K.encaps pk c).2, (K.encaps pk c).1)
  decaps sk ct := return some (K.decaps sk ct)

/-- With the core KEM's correctness, the correctness experiment is a constant `true` after
two uniform draws. -/
theorem KEM.toScheme_correctnessExperiment (K : KEM) [SampleableType K.Coins]
    [DecidableEq K.SS] (h : K.Correct) :
    K.toScheme.correctnessExperiment
      = (fun _ => true) <$> (do let kc ← $ᵗ K.Coins; let ec ← $ᵗ K.Coins; return (kc, ec)) := by
  simp only [KEMScheme.correctnessExperiment, bind_assoc, pure_bind, map_bind, map_pure]
  congr 1
  funext kc
  congr 1
  funext ec
  simp [h kc ec]

/-- Functional correctness gives VCVio's perfect correctness of the bridged KEM. -/
theorem KEM.toScheme_perfectlyCorrect (K : KEM) [SampleableType K.Coins] [DecidableEq K.SS]
    (h : K.Correct) : K.toScheme.PerfectlyCorrect ProbCompRuntime.probComp := by
  unfold KEMScheme.PerfectlyCorrect
  rw [ProbCompRuntime.probComp_evalDist, K.toScheme_correctnessExperiment h,
    OracleComp.evalDist_map_const]
  simp

/-! ## The suite type -/

/-- A suite of the ERC (Section 2.2): a KEM with explicit coins, its correctness, and its
IND-CCA and ANO-CCA, each as a named reduction to a stated assumption with its bound. -/
structure ERCSuite where
  kem : KEM
  [coins : SampleableType kem.Coins]
  [keys : SampleableType kem.SS]
  [ctEq : DecidableEq kem.CT]
  /-- Correctness, machine-checked. -/
  correct : kem.Correct
  /-- The IND-CCA assumption: its adversaries and their advantage. -/
  IndAssumption : Type 1
  indAdvantage : IndAssumption → ℝ≥0∞
  /-- The named reduction from an IND-CCA adversary against the suite's KEM. -/
  indReduction : kem.toScheme.IND_CCA_Adversary → IndAssumption
  indSlack : kem.toScheme.IND_CCA_Adversary → ℝ≥0∞
  ind_cca : ∀ A, kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp A
    ≤ indAdvantage (indReduction A) + indSlack A
  /-- The ANO-CCA assumption, reduction and bound, in the same form. -/
  AnoAssumption : Type 1
  anoAdvantage : AnoAssumption → ℝ≥0∞
  anoReduction : kem.toScheme.ANO_CCA_Adversary → AnoAssumption
  anoSlack : kem.toScheme.ANO_CCA_Adversary → ℝ≥0∞
  ano_cca : ∀ A, kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp A
    ≤ anoAdvantage (anoReduction A) + anoSlack A
  /-- Where the published proofs are, with their models and conditions (Section 2.2). -/
  indCited : String
  anoCited : String

attribute [instance] ERCSuite.coins ERCSuite.keys ERCSuite.ctEq

/-- A suite whose IND-CCA and ANO-CCA are cited rather than proved here: each is its own
assumption, through the identity reduction, so its advantage appears by name in every bound
built on the suite. -/
noncomputable def ERCSuite.ofCited (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] (h : K.Correct) (indCited anoCited : String) : ERCSuite where
  kem := K
  correct := h
  IndAssumption := K.toScheme.IND_CCA_Adversary
  indAdvantage := K.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
  indReduction := id
  indSlack := fun _ => 0
  ind_cca := fun _ => by simp
  AnoAssumption := K.toScheme.ANO_CCA_Adversary
  anoAdvantage := K.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp
  anoReduction := id
  anoSlack := fun _ => 0
  ano_cca := fun _ => by simp
  indCited := indCited
  anoCited := anoCited

/-- A suite is perfectly correct as a VCVio `KEMScheme`. -/
theorem ERCSuite.perfectlyCorrect (s : ERCSuite) [DecidableEq s.kem.SS] :
    s.kem.toScheme.PerfectlyCorrect ProbCompRuntime.probComp :=
  s.kem.toScheme_perfectlyCorrect s.correct

/-! ## The ERC's lists on suites of this type -/

section Lists

variable {Suite : Type} [DecidableEq Suite] {S : SpendScheme}

/-- The agile family of a list of `ERCSuite`s, with the ERC's derivation for each suite's
shared secret (Section 3). -/
@[reducible] def ercAgile (F : Suite → ERCSuite) (D : (s : Suite) → Derive (F s).kem.SS S.Tweak) :
    Agile Suite S where
  kem s := (F s).kem
  derive := D

variable (F : Suite → ERCSuite) (D : (s : Suite) → Derive (F s).kem.SS S.Tweak)
  (P : Spending S) {Key : Type} (N : AEAD Key) (noteKey : (s : Suite) → (F s).kem.SS → Key)

/-- `pay_found` on `ERCSuite`s: every payment a sender makes, under any deny lists, is found,
its one-time key opens the address paid, and its note opens, from the suites' correctness
fields and the AEAD's correctness. -/
theorem erc_pay_found (suites : List Suite) (hN : N.Correct) (w : Sender (ercAgile F D) P)
    (kc : (s : Suite) → (F s).kem.Coins) (older : (s : Suite) → List (F s).kem.SK)
    (spends retired : List (Prod P.Id S.Priv)) (coins : (s : Suite) → (F s).kem.Coins)
    (note : N.PT) (p : Payment (ercAgile F D) P N)
    (h : pay (ercAgile F D) P N noteKey w (listMeta (ercAgile F D) P suites kc spends) coins note
      = some p) :
    ∃ f, scanAll (ercAgile F D) P N noteKey
        (listReceiver (ercAgile F D) P kc older (spends ++ retired)) p = some f ∧
      P.addr f.spend (S.pub f.key) = p.stealth ∧ f.note = some note :=
  pay_found (ercAgile F D) P N noteKey suites (fun s _ => (F s).correct) hN w kc older spends
    retired coins note p h

/-- `pay_found_under_chosen` on `ERCSuite`s. -/
theorem erc_pay_found_under_chosen (hP : P.Separated) (suites : List Suite) (hN : N.Correct)
    (w : Sender (ercAgile F D) P) (kc : (s : Suite) → (F s).kem.Coins)
    (older : (s : Suite) → List (F s).kem.SK) (spends retired : List (Prod P.Id S.Priv))
    (coins : (s : Suite) → (F s).kem.Coins) (note : N.PT) (p : Payment (ercAgile F D) P N)
    (h : pay (ercAgile F D) P N noteKey w (listMeta (ercAgile F D) P suites kc spends) coins note
      = some p)
    (sp : Prod P.Id S.Pub)
    (hsp : chooseSpend (ercAgile F D) P w (listMeta (ercAgile F D) P suites kc spends).spends
      = some sp) :
    ∃ f, scanAll (ercAgile F D) P N noteKey
        (listReceiver (ercAgile F D) P kc older (spends ++ retired)) p = some f ∧ f.spend = sp.1 :=
  pay_found_under_chosen (ercAgile F D) P N noteKey hP suites (fun s _ => (F s).correct) hN w kc
    older spends retired coins note p h sp hsp

end Lists

end PQSAP
