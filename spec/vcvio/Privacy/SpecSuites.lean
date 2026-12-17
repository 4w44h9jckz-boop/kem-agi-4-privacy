/-
Privacy/SpecSuites.lean -- the ERC's suites on the specification's ML-KEM and X-Wing and on the
programs proved to refine them (PLAN 11.1(c)), as `ERCSuiteErr`s, with each remaining gap a named
term or a named hypothesis.

`LinkMLKEM.lean` and `LinkXWing.lean` give FIPS 203's ML-KEM (`specKEM p`), its constant-time
programs (`progKEM p`), X25519 on byte strings (`x25519KEM`) and X-Wing's combiner
(`xwingCombiner`, SHA3-256) as core KEMs over byte strings, and X-Wing's specification as the
hybrid `xwingHybrid` with the seed's SHAKE256 expansion `expandSeed`. `XWingErr.lean`,
`XWingANOErr.lean`, `SuiteErr.lean` and `SeedPRG.lean` give the hybrid's IND-CCA and ANO-CCA in
the random oracle model for any second KEM and a first KEM with a correctness error, with key
generation from a seed. This file puts the two together.

PROVED, X25519 on bytes:
* `x25519KEM_ctIndep`: its ciphertext `X25519(e, 9)` does not depend on the public key, so the
  hybrid's ANO-CCA theorem applies to it. Its correctness (the two Diffie-Hellman computations
  agree, RFC 7748) is not proved: it enters only the correctness bound, as a hypothesis
  `x25519KEM.corrErr ≤ δ₂` (`0` if `x25519KEM.Correct`, `x25519KEM_corrErr_eq_zero`).

DEFINED and PROVED, a hybrid with seeded key generation as a suite, for any halves `K₁` and `K₂`,
combiner `H` and coin map `G` (`hybSeedSuiteErr`):
* the KEM `hybridSeedFn K₁ K₂ Key H G` is `hybridFn K₁ K₂ Key H` with key generation
  `hybKG (G c)` on its uniform coins `c`; its model (`seedModel`) runs `SeedPRG.hybSeeded K₁ K₂
  Key G`, the hybrid in the random oracle model with that key generation, which answered by `H`
  is the KEM;
* its correctness error is at most `K₁.corrErr + K₂.corrErr + prgAdvantage G (corrPRG ...)`
  (`corrErr_hybridSeedFn_le`): the halves' errors are over uniform key coins, and replacing them
  by `G`'s output changes the probability of a decapsulation failure by at most the generator's
  advantage against the distinguisher that checks one encapsulation (`corrPRG`);
* its IND-CCA field is `SeedPRG.hybSeeded_indcca`:
      Adv(A) ≤ (Adv₁(redFirst A) + 2 prgAdvantage G (hybPRGInd A)) + (mlHit A + δ₁),
  and its ANO-CCA field `SeedPRG.hybSeeded_anocca`, which needs `K₂.CtIndep`.

DEFINED and PROVED, X-Wing's specification as a suite (`xwingSpecSuite δ₁ δ₂ h₁ h₂`): the suite
above with `K₁ = specKEM mlkem768`, `K₂ = x25519KEM`, keys `BytesN 32`, `H = xwingCombiner` and
`G = xwingSeedG`, which reads the 32-byte seed from X25519's key-coin slot and replaces both
halves' key coins by `expandSeed` of it. Its algorithms are `XWing.det`'s
(`xwingSeeded_keyGen_spec`, `xwingSeeded_encaps_spec`, `xwingSeeded_decaps_spec`, from the
factorization of `LinkXWing.lean`), except that the games run the combiner as the random oracle.
Its generator term is SHAKE256's own advantage as a generator from 32 bytes to `d ‖ z` and the
X25519 scalar, against a distinguisher that draws the encapsulation coins itself
(`prgAdvantage_xwingSeedG`).

DEFINED and PROVED, ML-KEM-1024 (suite `0x03`): `mlkem1024SpecSuite δ hδ`, the specification with
its IND-CCA and ANO-CCA cited, and `mlkem1024ProgSuite δ hδ`, the programs, whose IND-CCA and
ANO-CCA fields are the specification's advantages plus `2 mlkemEpsDom` and `4 mlkemEpsDom`
(`mlkem_ind_le`, `mlkem_ano_le`) and whose correctness bound is `δ + mlkemEpsDom`
(`mlkem_corrErr_le`, from `mlkem_corr`).

PROVED, X-Wing's programs through the first half: the hybrid on ML-KEM-768's programs,
`hybRO (progKEM mlkem768) x25519KEM (BytesN 32)`, has IND-CCA at most the specification's
ML-KEM-768 IND-CCA plus `2 mlkemEpsDom`, `mlHit` and `δ₁ + mlkemEpsDom` (`xwingProg_indcca`), and
the ANO-CCA analogue (`xwingProg_anocca`), whose open-anonymity term is the specification's plus
`4 mlkemEpsDom` (`open_transfer`, `refines_open`, `mlkem_open_le`).

NAMED HYPOTHESES, not proved: `δ₁` and `δ` bound the specification's correctness errors. FIPS 203
(Table 1) lists decryption failure rates of 2^-164.8 for ML-KEM-768 and 2^-174.8 for ML-KEM-1024;
that they bound `KEM.corrErr` of `specKEM` is cited, not proved. `δ₂` bounds X25519's, which is
`0` (RFC 7748).

NAMED TERMS, not proved: `prgAdvantage` (SHAKE256 as a generator), `mlkemEpsDom`, `mlHit` (at
most `(q₁ + q₂) / 2^256`), the first half's IND-CCA and open anonymity.

WHAT CHANGED FROM THE PLAN'S STATEMENT: the plan asks for `xwingSpecSuite`'s correctness bound to
be `δ₁ + δ₂`. That does not follow from the hypotheses: `δ₁` bounds ML-KEM-768's correctness
error over uniform coins `d ‖ z`, while X-Wing derives `d ‖ z` from the seed by SHAKE256, and a
generator whose outputs all fail to decapsulate would make the suite's error large while `δ₁`
stays small. The bound proved is `δ₁ + δ₂ + prgAdvantage xwingSeedG (corrPRG ...)`, the generator
term the same named assumption as in the IND-CCA and ANO-CCA fields.

`UnlinkabilitySpec.lean` gives receiver unlinkability for these suites: for one payment, for `n`
payments and with a scan oracle, X-Wing's in the random oracle model and ML-KEM-1024's in the
standard model (`UnlinkabilityErr.lean`, `UnlinkabilityScanErr.lean`).
-/
import Privacy.SuiteErr
import Privacy.SeedPRG
import Privacy.LinkXWing

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace SpecSuites

open Link KemSpec KemSpec.MLKEM

/-! ## Byte strings of a fixed length are finite -/

/-- Byte strings of length `n` are finite, as `Vector UInt8 n`. -/
instance fintypeBytesN (n : Nat) : Fintype (BytesN n) := Fintype.ofEquiv _ (vectorEquiv n)

/-! ## X25519 on byte strings -/

/-- The ciphertext of a core KEM is the byte-level encapsulation's, read at the encapsulation
coins. -/
theorem core_encaps_snd (D : DetKEM) (sz : KemSizes) (ss : Nat) (h : Lengths sz ss D)
    (pk : (core D sz ss h).PK) (c : (core D sz ss h).Coins) :
    ((core D sz ss h).encaps pk c).2 =
      ⟨(D.encaps pk.1 c.2.1).2, (h.encaps pk.1 c.2.1 pk.2 c.2.2).2⟩ :=
  rfl

/-- A byte-level KEM whose ciphertext does not depend on the key gives a core KEM whose
ciphertext does not. -/
theorem core_ctIndep (D : DetKEM) (sz : KemSizes) (ss : Nat) (h : Lengths sz ss D)
    (hD : ∀ pk pk' e, (D.encaps pk e).2 = (D.encaps pk' e).2) : (core D sz ss h).CtIndep := by
  intro pk pk' e
  rw [core_encaps_snd, core_encaps_snd]
  exact Subtype.ext (hD _ _ _)

/-- X25519's encapsulation: the secret `X25519(e, pk)` and the ciphertext `X25519(e, 9)`. -/
theorem x25519Det_encaps (pk e : Bytes) :
    x25519Det.encaps pk e = (X25519.x25519 e pk, X25519.x25519 e XWing.base) := rfl

/-- **X25519 on bytes, ciphertext independence.** The ciphertext `X25519(e, 9)` does not depend
on the public key. -/
theorem x25519KEM_ctIndep : x25519KEM.CtIndep :=
  core_ctIndep _ _ _ _ fun pk pk' e => by simp only [x25519Det_encaps]

/-- If the two Diffie-Hellman computations agree on all scalars (RFC 7748; not proved here),
X25519's correctness error is `0`. -/
theorem x25519KEM_corrErr_eq_zero (h : x25519KEM.Correct) : x25519KEM.corrErr = 0 :=
  x25519KEM.corrErr_eq_zero h

/-! ## Probabilities as masses on `true` -/

/-- The probability that a Boolean program outputs `true`, as an event. -/
theorem evalDist_true_eq (mx : ProbComp Bool) : 𝒟[mx] {true} = Pr{let b ← mx}[b = true] := by
  rw [prEvent_eq_evalDist_of_discrete]
  congr 1

/-- The probability that a Boolean program outputs `false`, as an event. -/
theorem evalDist_false_eq (mx : ProbComp Bool) : 𝒟[mx] {false} = Pr{let b ← mx}[b = false] := by
  rw [prEvent_eq_evalDist_of_discrete]
  congr 1

/-- The correctness error is the mass of `false` under VCVio's correctness experiment. -/
theorem corrErr_eq_evalDist (K : KEM) [SampleableType K.Coins] [DecidableEq K.SS] :
    K.corrErr = 𝒟[K.toScheme.correctnessExperiment] {false} := by
  rw [evalDist_false_eq, K.corrErr_eq]

/-! ## Rearranging the bounds -/

/-- The IND-CCA bound of `SeedPRG.hybSeeded_indcca` in the suite's form. -/
theorem ind_rearrange (a m c p δ : ℝ≥0∞) (h : c ≤ δ) :
    a + m + c + p ≤ (a + p) + (m + δ) :=
  calc a + m + c + p ≤ a + m + δ + p := by gcongr
    _ = (a + p) + (m + δ) := by ring

/-- The ANO-CCA bound of `SeedPRG.hybSeeded_anocca` in the suite's form. -/
theorem ano_rearrange (i₁ m₁ c o i₀ m₀ p δ : ℝ≥0∞) (h : c ≤ δ) :
    (i₁ + m₁ + c) + o + (i₀ + m₀ + c) + p ≤ (i₁ + o + i₀ + p) + ((m₁ + δ) + (m₀ + δ)) :=
  calc (i₁ + m₁ + c) + o + (i₀ + m₀ + c) + p ≤ (i₁ + m₁ + δ) + o + (i₀ + m₀ + δ) + p := by
        gcongr
    _ = (i₁ + o + i₀ + p) + ((m₁ + δ) + (m₀ + δ)) := by ring

/-! ## A hybrid with seeded key generation, as a suite -/

section Seeded

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins] [DecidableEq K₁.CT]
  [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT] [DecidableEq K₂.PK]
  [SampleableType K₁.SS] (Key : Type) [SampleableType Key] [DecidableEq Key]
  (H : K₁.SS × K₂.SS × K₂.CT × K₂.PK → Key) (G : K₁.Coins × K₂.Coins → K₁.Coins × K₂.Coins)

/-- The hybrid `hybridFn K₁ K₂ Key H` with key generation `hybKG (G c)` on its uniform coins `c`:
both halves' key-generation coins are computed by `G` (SHAKE256 of a seed, in X-Wing).
Encapsulation and decapsulation are the hybrid's. -/
@[reducible] def hybridSeedFn : KEM where
  PK := K₁.PK × K₂.PK
  SK := K₁.SK × K₂.SK × K₂.PK
  CT := K₁.CT × K₂.CT
  SS := Key
  Coins := K₁.Coins × K₂.Coins
  keygen c := SeedPRG.hybKG K₁ K₂ (G c)
  encaps := (hybridFn K₁ K₂ Key H).encaps
  decaps := (hybridFn K₁ K₂ Key H).decaps

omit [DecidableEq K₁.CT] [SampleableType K₁.SS] [DecidableEq Key] in
/-- With the oracle answered by `H`, the seeded hybrid's key generation is the KEM's. -/
theorem seed_keygen :
    simulateQ (fnImpl Key H) (SeedPRG.hybSeeded K₁ K₂ Key G).keygen
      = (hybridSeedFn K₁ K₂ Key H G).toScheme.keygen := by
  change simulateQ (fnImpl Key H) (liftM ((fun s => SeedPRG.hybKG K₁ K₂ (G s)) <$>
    ($ᵗ (K₁.Coins × K₂.Coins)))) = _
  rw [fn_liftM, map_eq_bind_pure_comp]
  rfl

/-- The random oracle model for the seeded hybrid: the games run `SeedPRG.hybSeeded`, the hybrid
in the random oracle model with key generation `hybKG (G s)` for a uniform `s`, which answered
by `H` is `hybridSeedFn`. -/
noncomputable def seedModel : SecModel (hybridSeedFn K₁ K₂ Key H G) where
  ι := ℕ ⊕ (K₁.SS × K₂.SS × K₂.CT × K₂.PK)
  spec := unifSpec + XWingErr.roSpec K₁ K₂ Key
  scheme := SeedPRG.hybSeeded K₁ K₂ Key G
  runtime := ProbCompRuntime.rom (XWingErr.roSpec K₁ K₂ Key)
  real := fnImpl Key H
  keygen_real := seed_keygen K₁ K₂ Key H G
  encaps_real := fn_encaps K₁ K₂ Key H
  decaps_real := fn_decaps K₁ K₂ Key H

/-- The distinguisher that checks the hybrid's correctness at the key-generation coins `c` it is
given: it draws encapsulation coins and outputs whether decapsulation fails. -/
noncomputable def corrPRG (c : K₁.Coins × K₂.Coins) : ProbComp Bool := do
  let e ← $ᵗ (K₁.Coins × K₂.Coins)
  return decide ((hybridFn K₁ K₂ Key H).decaps ((hybridFn K₁ K₂ Key H).keygen c).2
      ((hybridFn K₁ K₂ Key H).encaps ((hybridFn K₁ K₂ Key H).keygen c).1 e).2
    ≠ ((hybridFn K₁ K₂ Key H).encaps ((hybridFn K₁ K₂ Key H).keygen c).1 e).1)

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT]
  [DecidableEq K₂.PK] [SampleableType K₁.SS] [SampleableType Key] in
/-- **The seeded hybrid's correctness error.** It is at most the hybrid's with uniform key coins
plus the generator's advantage against `corrPRG`. -/
theorem corrErr_hybridSeedFn_le :
    (hybridSeedFn K₁ K₂ Key H G).corrErr
      ≤ (hybridFn K₁ K₂ Key H).corrErr + SeedPRG.prgAdvantage G (corrPRG K₁ K₂ Key H) := by
  have e1 : (hybridSeedFn K₁ K₂ Key H G).corrErr
      = 𝒟[do let s ← $ᵗ (K₁.Coins × K₂.Coins); corrPRG K₁ K₂ Key H (G s)] {true} := by
    rw [evalDist_true_eq]
    simp only [KEM.corrErr, corrPRG, prEvent_norm, decide_eq_true_eq]
    rfl
  have e2 : (hybridFn K₁ K₂ Key H).corrErr
      = 𝒟[do let c ← $ᵗ (K₁.Coins × K₂.Coins); corrPRG K₁ K₂ Key H c] {true} := by
    rw [evalDist_true_eq]
    simp only [KEM.corrErr, corrPRG, prEvent_norm, decide_eq_true_eq]
  rw [e1, e2, SeedPRG.prgAdvantage, Measure.boolDist]
  exact (ENNReal.absDiff_le_iff.1 le_rfl).1

/-- Where the proofs of the seeded hybrid's IND-CCA field are. -/
def seedIndCited : String :=
  "X-Wing (Barbosa, Connolly, Duarte, Kaiser, Schwabe, Varner, Westerbaan, ePrint 2024/039): \
IND-CCA if ML-KEM-768 is and SHA3-256 is a random oracle. Machine-checked for this suite in the \
classical random oracle model (XWingErr.lean, SeedPRG.lean), for a second KEM with no assumption, \
a first KEM with a correctness error, and key generation from a seed expanded by a generator \
whose advantage is a named term"

/-- Where the proofs of the seeded hybrid's ANO-CCA field are. -/
def seedAnoCited : String :=
  "ANO-CCA of a hybrid from both halves' (Bao and Pan, ePrint 2026/396). Machine-checked for this \
suite in the classical random oracle model (XWingANOErr.lean, SeedPRG.lean): from the first \
half's IND-CCA and its anonymity with the challenge ciphertext also decapsulated under both keys, \
which this repository neither proves nor cites, for a second KEM whose ciphertext does not depend \
on the public key, a first KEM with a correctness error, and key generation from a seed expanded \
by a generator whose advantage is a named term"

variable (δ₁ δ₂ : ℝ≥0∞)

/-- **A hybrid with seeded key generation as an `ERCSuiteErr`.** First half `K₁` with
correctness error at most `δ₁`, second half `K₂` with correctness error at most `δ₂` whose
ciphertext does not depend on the public key, combiner `H` (the random oracle in the games), key
generation `hybKG (G c)`. Correctness bound `δ₁ + δ₂ + prgAdvantage G (corrPRG ...)`. The
IND-CCA assumption's adversary is an IND-CCA adversary against `K₁` and a distinguisher against
`G`; the ANO-CCA assumption's is two IND-CCA adversaries and an open-anonymity adversary against
`K₁` and two distinguishers against `G`. -/
noncomputable def hybSeedSuiteErr (h₁ : K₁.corrErr ≤ δ₁) (h₂ : K₂.corrErr ≤ δ₂)
    (hct : K₂.CtIndep) : ERCSuiteErr where
  kem := hybridSeedFn K₁ K₂ Key H G
  corrBound := δ₁ + δ₂ + SeedPRG.prgAdvantage G (corrPRG K₁ K₂ Key H)
  correct := (corrErr_hybridSeedFn_le K₁ K₂ Key H G).trans
    (add_le_add ((corrErr_hybridFn_le K₁ K₂ Key H).trans (add_le_add h₁ h₂)) le_rfl)
  model := seedModel K₁ K₂ Key H G
  IndAssumption := K₁.toScheme.IND_CCA_Adversary × (K₁.Coins × K₂.Coins → ProbComp Bool)
  indAdvantage p := K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp p.1
    + 2 * SeedPRG.prgAdvantage G p.2
  indReduction A := (XWingErr.redFirst K₁ K₂ Key (SeedPRG.castInd A),
    SeedPRG.hybPRGInd K₁ K₂ Key G A)
  indSlack A := XWingErr.mlHit K₁ K₂ Key (SeedPRG.castInd A) + δ₁
  ind_cca A := (SeedPRG.hybSeeded_indcca K₁ K₂ Key G A).trans (ind_rearrange _ _ _ _ _ h₁)
  AnoAssumption := ((K₁.toScheme.IND_CCA_Adversary × K₁.toScheme.IND_CCA_Adversary)
    × K₁.toScheme.ANO_CCA_Adversary)
    × ((K₁.Coins × K₂.Coins → ProbComp Bool) × (K₁.Coins × K₂.Coins → ProbComp Bool))
  anoAdvantage p := K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp p.1.1.1
    + openAnoAdvantage K₁.toScheme p.1.2
    + K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp p.1.1.2
    + 2 * (SeedPRG.prgAdvantage G p.2.1 + SeedPRG.prgAdvantage G p.2.2)
  anoReduction A :=
    (((XWingErr.redFirst K₁ K₂ Key
        (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) true (SeedPRG.castAno A)),
      XWingErr.redFirst K₁ K₂ Key
        (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) false (SeedPRG.castAno A))),
      XWingErr.redOpenG K₁ K₂ Key (SeedPRG.castAno A)),
    (SeedPRG.hybPRGAno₀ K₁ K₂ Key G A, SeedPRG.hybPRGAno₁ K₁ K₂ Key G A))
  anoSlack A :=
    (XWingErr.mlHit K₁ K₂ Key
        (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) true (SeedPRG.castAno A)) + δ₁)
      + (XWingErr.mlHit K₁ K₂ Key
        (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) false (SeedPRG.castAno A)) + δ₁)
  ano_cca A := (SeedPRG.hybSeeded_anocca K₁ K₂ Key G hct A).trans
    (ano_rearrange _ _ _ _ _ _ _ _ h₁)
  indCited := seedIndCited
  anoCited := seedAnoCited

/-- The suite's KEM is the seeded hybrid. -/
theorem hybSeedSuiteErr_kem (h₁ : K₁.corrErr ≤ δ₁) (h₂ : K₂.corrErr ≤ δ₂) (hct : K₂.CtIndep) :
    (hybSeedSuiteErr K₁ K₂ Key H G δ₁ δ₂ h₁ h₂ hct).kem = hybridSeedFn K₁ K₂ Key H G :=
  rfl

/-- The suite's correctness bound. -/
theorem hybSeedSuiteErr_corrBound (h₁ : K₁.corrErr ≤ δ₁) (h₂ : K₂.corrErr ≤ δ₂)
    (hct : K₂.CtIndep) :
    (hybSeedSuiteErr K₁ K₂ Key H G δ₁ δ₂ h₁ h₂ hct).corrBound
      = δ₁ + δ₂ + SeedPRG.prgAdvantage G (corrPRG K₁ K₂ Key H) :=
  rfl

/-- The suite's IND-CCA field with the guessing term bounded: if the adversary's phases make at
most `q₁` and `q₂` queries to the random oracle and to decapsulation, its advantage is at most
the first half's IND-CCA advantage of the reduction, twice the generator's advantage, and
`(q₁ + q₂) / |SS₁| + δ₁`. -/
theorem hybSeedSuiteErr_ind_bound [Fintype K₁.SS] (h₁ : K₁.corrErr ≤ δ₁) (h₂ : K₂.corrErr ≤ δ₂)
    (hct : K₂.CtIndep) (A : (SeedPRG.hybSeeded K₁ K₂ Key G).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => XWingROM.counted t = true) q₁)
    (hpost : ∀ st c k,
      IsQueryBoundP (A.postChallenge st c k) (fun t => XWingROM.counted t = true) q₂) :
    (hybSeedSuiteErr K₁ K₂ Key H G δ₁ δ₂ h₁ h₂ hct).model.scheme.IND_CCA_Advantage
        (hybSeedSuiteErr K₁ K₂ Key H G δ₁ δ₂ h₁ h₂ hct).model.runtime A
      ≤ (hybSeedSuiteErr K₁ K₂ Key H G δ₁ δ₂ h₁ h₂ hct).indAdvantage
          ((hybSeedSuiteErr K₁ K₂ Key H G δ₁ δ₂ h₁ h₂ hct).indReduction A)
        + ((q₁ + q₂ : ℕ) / Fintype.card K₁.SS + δ₁) :=
  ((hybSeedSuiteErr K₁ K₂ Key H G δ₁ δ₂ h₁ h₂ hct).ind_cca A).trans (add_le_add le_rfl
    (add_le_add (XWingErr.mlHit_le K₁ K₂ Key (SeedPRG.castInd A) q₁ q₂ hpre hpost) le_rfl))

end Seeded

/-! ## X-Wing's specification as a suite -/

section XWingSpec

/-- X-Wing's key generation on the hybrid's coins: the 32-byte seed is the X25519 key-coin slot,
and SHAKE256's expansion of it (`expandSeed`) replaces both halves' key-generation coins, the
ML-KEM-768 coins `d ‖ z` and the X25519 scalar. The encapsulation coins are kept. -/
def xwingSeedG (c : (specKEM mlkem768).Coins × x25519KEM.Coins) :
    (specKEM mlkem768).Coins × x25519KEM.Coins :=
  (((expandSeed c.2.1.1).1, c.1.2), ((expandSeed c.2.1.1).2, c.2.2))

/-- X-Wing's specification as a core KEM with seeded key generation: the hybrid of ML-KEM-768's
specification and X25519 on bytes, combiner SHA3-256 (`xwingCombiner`), key generation from the
seed in X25519's key-coin slot. -/
@[reducible] def xwingSeededKEM : KEM :=
  hybridSeedFn (specKEM mlkem768) x25519KEM (BytesN 32) xwingCombiner xwingSeedG

/-- The seeded KEM's key generation is `xwingHybrid`'s at the expanded coins. -/
theorem xwingSeeded_keygen (c : xwingSeededKEM.Coins) :
    xwingSeededKEM.keygen c = xwingHybrid.keygen (xwingSeedG c) :=
  rfl

/-- **Key generation is X-Wing's.** With the seed `sk` in the key coins `c`, X-Wing's
encapsulation key is the seeded KEM's, ML-KEM-768's key followed by X25519's. -/
theorem xwingSeeded_keyGen_spec (c : xwingSeededKEM.Coins) :
    XWing.det.keyGen c.2.1.1
      = ((xwingSeededKEM.keygen c).1.1.1 ++ (xwingSeededKEM.keygen c).1.2.1, c.2.1.1) :=
  xwing_keyGen_eq_hybrid c.2.1.1 (xwingSeedG c) rfl

/-- **Encapsulation is X-Wing's.** Encapsulation to `pk_M ‖ pk_X` with coins `e_M ‖ e_X` returns
the seeded KEM's shared secret and its two ciphertexts concatenated. -/
theorem xwingSeeded_encaps_spec (pk : xwingSeededKEM.PK) (c : xwingSeededKEM.Coins) :
    XWing.det.encaps (pk.1.1 ++ pk.2.1) (c.1.2.1 ++ c.2.2.1) =
      ((xwingSeededKEM.encaps pk c).1.1,
        (xwingSeededKEM.encaps pk c).2.1.1 ++ (xwingSeededKEM.encaps pk c).2.2.1) :=
  xwing_encaps_eq_hybrid pk c

/-- **Decapsulation is X-Wing's.** Decapsulation of `ct_M ‖ ct_X` with the seed in the key coins
`c` is the seeded KEM's decapsulation with the key it generates from `c`. -/
theorem xwingSeeded_decaps_spec (c : xwingSeededKEM.Coins) (ct : xwingSeededKEM.CT) :
    XWing.det.decaps c.2.1.1 (ct.1.1 ++ ct.2.1)
      = (xwingSeededKEM.decaps (xwingSeededKEM.keygen c).2 ct).1 :=
  xwing_decaps_eq_hybrid c.2.1.1 (xwingSeedG c) rfl ct

/-- The distinguisher against SHAKE256 made from one against `xwingSeedG`: on the expanded key
coins `u` it draws the two halves' encapsulation coins and runs `B`. -/
noncomputable def xwingShakeDist
    (B : (specKEM mlkem768).Coins × x25519KEM.Coins → ProbComp Bool)
    (u : BytesN 64 × BytesN 32) : ProbComp Bool := do
  let e₁ ← $ᵗ BytesN 32
  let e₂ ← $ᵗ BytesN 32
  B ((u.1, e₁), (u.2, e₂))

/-- **The generator term is SHAKE256's advantage.** The advantage of any `B` against
`xwingSeedG` is SHAKE256's advantage as a generator from a uniform 32-byte seed to 96 bytes
(`expandSeed`), against `xwingShakeDist B`. -/
theorem prgAdvantage_xwingSeedG
    (B : (specKEM mlkem768).Coins × x25519KEM.Coins → ProbComp Bool) :
    SeedPRG.prgAdvantage xwingSeedG B
      = SeedPRG.prgAdvantage (fun s : BytesN 32 => expandSeed s.1) (xwingShakeDist B) := by
  have h1 : 𝒟[do let s ← $ᵗ ((specKEM mlkem768).Coins × x25519KEM.Coins); B (xwingSeedG s)]
      = 𝒟[do let s ← $ᵗ (BytesN 32); xwingShakeDist B (expandSeed s.1)] := by
    simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind, xwingSeedG,
      xwingShakeDist]
    rw [OracleComp.evalDist_bind_const]
    conv_lhs => rw [evalDist_bind_bind_swap_of_uniform]
    congr 1
  have h2 : 𝒟[do let c ← $ᵗ ((specKEM mlkem768).Coins × x25519KEM.Coins); B c]
      = 𝒟[do let u ← $ᵗ (BytesN 64 × BytesN 32); xwingShakeDist B u] := by
    simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind, xwingShakeDist]
    refine evalDist_bind_congr_of_support _ _ _ fun a _ => ?_
    conv_lhs => rw [evalDist_bind_bind_swap_of_uniform]
    congr 1
  unfold SeedPRG.prgAdvantage
  rw [h1, h2]

/-- X-Wing's suite on its specification. -/
def xwingSpecIndCited : String :=
  "X-Wing (draft-connolly-cfrg-xwing-kem-06; Barbosa, Connolly, Duarte, Kaiser, Schwabe, Varner, \
Westerbaan, ePrint 2024/039): IND-CCA if ML-KEM-768 is and SHA3-256 is a random oracle. \
Machine-checked for the specification (FIPS 203's ML-KEM-768 and RFC 7748's X25519 on bytes, \
spec/kem) in the classical random oracle model (XWingErr.lean, SeedPRG.lean, SpecSuites.lean), \
with ML-KEM-768's correctness error a hypothesis (FIPS 203, Table 1: 2^-164.8) and SHAKE256's \
expansion of the seed a generator whose advantage is a named term"

/-- X-Wing's suite on its specification. -/
def xwingSpecAnoCited : String :=
  "ANO-CCA of a hybrid from both halves' (Bao and Pan, ePrint 2026/396). Machine-checked for the \
specification in the classical random oracle model (XWingANOErr.lean, SeedPRG.lean, \
SpecSuites.lean): from ML-KEM-768's IND-CCA and its anonymity with the challenge ciphertext also \
decapsulated under both keys, which this repository neither proves nor cites; X25519's \
ciphertext does not depend on the key (x25519KEM_ctIndep)"

variable (δ₁ δ₂ : ℝ≥0∞) (h₁ : (specKEM mlkem768).corrErr ≤ δ₁) (h₂ : x25519KEM.corrErr ≤ δ₂)

/-- **X-Wing's specification as a suite** (suite `0x01`): `hybSeedSuiteErr` with first half
FIPS 203's ML-KEM-768 (`specKEM mlkem768`, correctness error at most `δ₁`, FIPS 203 Table 1 lists
2^-164.8), second half X25519 on bytes (`x25519KEM`, correctness error at most `δ₂`, which is `0`
by RFC 7748), keys of 32 bytes, combiner SHA3-256 (`xwingCombiner`; the random oracle in the
games), key generation from the seed by SHAKE256 (`xwingSeedG`). Its algorithms are `XWing.det`'s
(`xwingSeeded_keyGen_spec`, `xwingSeeded_encaps_spec`, `xwingSeeded_decaps_spec`). -/
noncomputable def xwingSpecSuite : ERCSuiteErr :=
  { hybSeedSuiteErr (specKEM mlkem768) x25519KEM (BytesN 32) xwingCombiner xwingSeedG δ₁ δ₂ h₁ h₂
      x25519KEM_ctIndep with
    indCited := xwingSpecIndCited
    anoCited := xwingSpecAnoCited }

/-- The suite's KEM is X-Wing's specification with seeded key generation. -/
theorem xwingSpecSuite_kem : (xwingSpecSuite δ₁ δ₂ h₁ h₂).kem = xwingSeededKEM :=
  rfl

/-- The suite's correctness bound: ML-KEM-768's and X25519's errors and SHAKE256's advantage
against the correctness check. -/
theorem xwingSpecSuite_corrBound :
    (xwingSpecSuite δ₁ δ₂ h₁ h₂).corrBound
      = δ₁ + δ₂ + SeedPRG.prgAdvantage xwingSeedG
          (corrPRG (specKEM mlkem768) x25519KEM (BytesN 32) xwingCombiner) :=
  rfl

end XWingSpec

/-! ## The correctness error, program and specification -/

/-- **ML-KEM's correctness error, program and specification.** For ML-KEM-512, -768 and -1024,
the programs' correctness error is at most the specification's plus `mlkemEpsDom p`. -/
theorem mlkem_corrErr_le (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    (progKEM p).corrErr ≤ (specKEM p).corrErr + mlkemEpsDom p := by
  rw [corrErr_eq_evalDist, corrErr_eq_evalDist]
  exact (ENNReal.absDiff_le_iff.1 (mlkem_corr p hp)).1

/-! ## Open anonymity, program and specification -/

section OpenTransfer

variable {PK SK CT SS : Type} [SampleableType SS]

/-- `openExp` after its two key generations, at the key pairs `kp0` and `kp1`. -/
noncomputable def openRest (S : KEMScheme ProbComp SS PK SK CT) (A : S.ANO_CCA_Adversary)
    (b : Bool) (kp0 kp1 : PK × SK) : ProbComp Bool := do
  let st ← simulateQ (S.ANO_CCA_preChallengeImpl kp0.2 kp1.2) (A.preChallenge kp0.1 kp1.1)
  let e ← S.encaps (if b then kp1.1 else kp0.1)
  let kRand ← $ᵗ SS
  simulateQ (S.ANO_CCA_preChallengeImpl kp0.2 kp1.2) (A.postChallenge st e.1 kRand)

theorem openExp_eq (S : KEMScheme ProbComp SS PK SK CT) (A : S.ANO_CCA_Adversary) (b : Bool) :
    openExp S A b = S.keygen >>= fun kp0 => S.keygen >>= fun kp1 => openRest S A b kp0 kp1 :=
  rfl

/-- After key generation `openExp` uses the scheme only through encapsulation under the two
public keys and decapsulation under the two secret keys. -/
theorem openRest_congr (S₁ S₂ : KEMScheme ProbComp SS PK SK CT) (A : S₁.ANO_CCA_Adversary)
    (b : Bool) (kp0 kp1 : PK × SK) (he0 : S₁.encaps kp0.1 = S₂.encaps kp0.1)
    (he1 : S₁.encaps kp1.1 = S₂.encaps kp1.1) (hd0 : S₁.decaps kp0.2 = S₂.decaps kp0.2)
    (hd1 : S₁.decaps kp1.2 = S₂.decaps kp1.2) :
    openRest S₁ A b kp0 kp1 = openRest S₂ (castAno A) b kp0 kp1 := by
  unfold openRest KEMScheme.ANO_CCA_preChallengeImpl
  rw [hd0, hd1]
  refine bind_congr fun st => ?_
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [he0]
    rfl
  · simp only [ite_true]
    rw [he1]
    rfl

variable {Coins : Type} [SampleableType Coins]
  (kg₁ kg₂ : Coins → PK × SK) (enc₁ enc₂ : PK → Coins → SS × CT) (dec₁ dec₂ : SK → CT → SS)

/-- `openExp` of two KEMs that agree on the key-generation coins in `Good` are within twice the
probability of coins outside `Good` in total variation, for each bit. -/
theorem open_etv (Good : Coins → Prop) (hG : ∀ c, Good c → AgreeAt kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ c)
    (A : (ofFns kg₁ enc₁ dec₁).toScheme.ANO_CCA_Adversary) (b : Bool) :
    measureETVDist (openExp (ofFns kg₁ enc₁ dec₁).toScheme A b)
      (openExp (ofFns kg₂ enc₂ dec₂).toScheme (castAno A) b)
      ≤ 2 * Pr{let c ← $ᵗ Coins}[¬ Good c] := by
  rw [openExp_eq, openExp_eq, two_mul]
  simp only [KEM.toScheme, bind_assoc, pure_bind]
  refine etv_bind_le _ _ _ Good _ fun c₀ h₀ => ?_
  refine (etv_bind_le _ _ _ Good 0 fun c₁ h₁ => ?_).trans (by rw [add_zero])
  obtain ⟨he₀, hd₀⟩ := (hG c₀ h₀).scheme
  obtain ⟨he₁, hd₁⟩ := (hG c₁ h₁).scheme
  rw [(hG c₀ h₀).keygen, (hG c₁ h₁).keygen, openRest_congr _ _ A _ _ _ he₀ he₁ hd₀ hd₁,
    measureETVDist_self]

/-- **Open-anonymity transfer.** The open-anonymity advantage of a KEM is at most that of a KEM
agreeing with it on the key-generation coins in `Good`, plus four times the probability of
coins outside `Good`. -/
theorem open_transfer (Good : Coins → Prop)
    (hG : ∀ c, Good c → AgreeAt kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ c)
    (A : (ofFns kg₁ enc₁ dec₁).toScheme.ANO_CCA_Adversary) :
    openAnoAdvantage (ofFns kg₁ enc₁ dec₁).toScheme A
      ≤ openAnoAdvantage (ofFns kg₂ enc₂ dec₂).toScheme (castAno A)
        + 4 * Pr{let c ← $ᵗ Coins}[¬ Good c] := by
  set μ₁ := 𝒟[openExp (ofFns kg₁ enc₁ dec₁).toScheme A true]
  set ν₁ := 𝒟[openExp (ofFns kg₁ enc₁ dec₁).toScheme A false]
  set μ₂ := 𝒟[openExp (ofFns kg₂ enc₂ dec₂).toScheme (castAno A) true]
  set ν₂ := 𝒟[openExp (ofFns kg₂ enc₂ dec₂).toScheme (castAno A) false]
  have hμ : μ₁.boolDist μ₂ ≤ 2 * Pr{let c ← $ᵗ Coins}[¬ Good c] :=
    (measure_absDiff_apply_le_measureETVDist _ _ (measurableSet_singleton _)).trans
      (open_etv kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ Good hG A true)
  have hν : ν₂.boolDist ν₁ ≤ 2 * Pr{let c ← $ᵗ Coins}[¬ Good c] := by
    rw [Measure.boolDist_comm]
    exact (measure_absDiff_apply_le_measureETVDist _ _ (measurableSet_singleton _)).trans
      (open_etv kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ Good hG A false)
  unfold openAnoAdvantage
  calc μ₁.boolDist ν₁ ≤ μ₁.boolDist μ₂ + (μ₂.boolDist ν₂ + ν₂.boolDist ν₁) :=
        (Measure.boolDist_triangle μ₁ μ₂ ν₁).trans
          (add_le_add le_rfl (Measure.boolDist_triangle μ₂ ν₂ ν₁))
    _ ≤ 2 * Pr{let c ← $ᵗ Coins}[¬ Good c]
          + (μ₂.boolDist ν₂ + 2 * Pr{let c ← $ᵗ Coins}[¬ Good c]) :=
        add_le_add hμ (add_le_add le_rfl hν)
    _ = μ₂.boolDist ν₂ + 4 * Pr{let c ← $ᵗ Coins}[¬ Good c] := by ring

end OpenTransfer

section RefinesOpen

variable (impl spec : DetKEM) (sz : KemSizes) (ss : Nat) (D : Domain)
  (hi : Lengths sz ss impl) (hs : Lengths sz ss spec)

/-- **Open anonymity, program and specification.** For a program that refines a specification
on a domain its key generation keeps, the program's open-anonymity advantage is at most the
specification's plus `4 * epsDom sz D`. -/
theorem refines_open (hR : RefinesOn sz D impl spec) (hC : Closed sz D spec)
    (A : (core impl sz ss hi).toScheme.ANO_CCA_Adversary) :
    openAnoAdvantage (core impl sz ss hi).toScheme A
      ≤ openAnoAdvantage (core spec sz ss hs).toScheme (coreAno A) + 4 * epsDom sz D := by
  rw [epsDom, ← prEvent_fst (β := BytesN sz.encCoins)]
  exact open_transfer _ _ _ _ _ _
    (fun c : BytesN sz.keyCoins × BytesN sz.encCoins => D.keyGen c.1.1)
    (agreeAt_of_refines impl spec sz ss D hi hs hR hC) A

end RefinesOpen

/-- **ML-KEM, open anonymity.** For ML-KEM-512, -768 and -1024 and every adversary, the
programs' open-anonymity advantage is at most the specification's plus `4 * mlkemEpsDom p`. -/
theorem mlkem_open_le (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (A : (progKEM p).toScheme.ANO_CCA_Adversary) :
    openAnoAdvantage (progKEM p).toScheme A
      ≤ openAnoAdvantage (specKEM p).toScheme (coreAno A) + 4 * mlkemEpsDom p :=
  refines_open _ _ _ _ _ _ _ (KemImpl.Correct.mlkem_refines p hp) (mlkemClosed p sampleBound) A

/-! ## ML-KEM-1024's specification and programs as suites -/

section MLKEM1024

theorem hp1024 : mlkem1024 = mlkem512 ∨ mlkem1024 = mlkem768 ∨ mlkem1024 = mlkem1024 :=
  Or.inr (Or.inr rfl)

variable (δ : ℝ≥0∞) (hδ : (specKEM mlkem1024).corrErr ≤ δ)

/-- **ML-KEM-1024's specification as a suite** (suite `0x03`): FIPS 203's ML-KEM-1024
(`specKEM mlkem1024`) with correctness error at most `δ` (FIPS 203, Table 1, lists 2^-174.8; a
hypothesis here), its IND-CCA and ANO-CCA cited, in the standard model. -/
noncomputable def mlkem1024SpecSuite : ERCSuiteErr :=
  mlkem1024SuiteErr (specKEM mlkem1024) δ hδ

/-- Where the proofs of the programs' suite's fields are. -/
def mlkemProgIndCited : String :=
  "The programs refine FIPS 203's ML-KEM-1024 on the domain where SampleNTT needs at most 1029 \
SHAKE128 blocks (spec/kem, KemImpl.Correct.mlkem_refines); their IND-CCA advantage is at most the \
specification's plus 2 mlkemEpsDom (Link.lean, LinkMLKEM.lean). The specification's IND-CCA: " ++
    mlkemIndCited

/-- Where the proofs of the programs' suite's fields are. -/
def mlkemProgAnoCited : String :=
  "The programs refine FIPS 203's ML-KEM-1024 on the domain where SampleNTT needs at most 1029 \
SHAKE128 blocks (spec/kem, KemImpl.Correct.mlkem_refines); their ANO-CCA advantage is at most the \
specification's plus 4 mlkemEpsDom (Link.lean, LinkMLKEM.lean). The specification's ANO-CCA: " ++
    mlkemAnoCited

/-- **ML-KEM-1024's programs as a suite**: the constant-time programs (`progKEM mlkem1024`) in the
standard model, with correctness bound `δ + mlkemEpsDom` and, as assumptions, the specification's
IND-CCA and ANO-CCA advantages: the IND-CCA field is
`Adv_prog(A) ≤ Adv_spec(coreInd A) + 2 mlkemEpsDom` (`mlkem_ind_le`), the ANO-CCA field
`Adv_prog(A) ≤ Adv_spec(coreAno A) + 4 mlkemEpsDom` (`mlkem_ano_le`). -/
noncomputable def mlkem1024ProgSuite : ERCSuiteErr where
  kem := progKEM mlkem1024
  corrBound := δ + mlkemEpsDom mlkem1024
  correct := (mlkem_corrErr_le mlkem1024 hp1024).trans (add_le_add hδ le_rfl)
  model := SecModel.standard (progKEM mlkem1024)
  IndAssumption := (specKEM mlkem1024).toScheme.IND_CCA_Adversary
  indAdvantage := (specKEM mlkem1024).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
  indReduction A := coreInd (hs := specLengths mlkem1024) A
  indSlack _ := 2 * mlkemEpsDom mlkem1024
  ind_cca A := mlkem_ind_le mlkem1024 hp1024 A
  AnoAssumption := (specKEM mlkem1024).toScheme.ANO_CCA_Adversary
  anoAdvantage := (specKEM mlkem1024).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp
  anoReduction A := coreAno (hs := specLengths mlkem1024) A
  anoSlack _ := 4 * mlkemEpsDom mlkem1024
  ano_cca A := mlkem_ano_le mlkem1024 hp1024 A
  indCited := mlkemProgIndCited
  anoCited := mlkemProgAnoCited

/-- The programs' suite's assumptions are the specification suite's: the same adversaries and
advantages. -/
theorem mlkem1024ProgSuite_indAdvantage :
    (mlkem1024ProgSuite δ hδ).indAdvantage = (mlkem1024SpecSuite δ hδ).indAdvantage ∧
      (mlkem1024ProgSuite δ hδ).anoAdvantage = (mlkem1024SpecSuite δ hδ).anoAdvantage :=
  ⟨rfl, rfl⟩

/-- The programs' suite's correctness bound. -/
theorem mlkem1024ProgSuite_corrBound :
    (mlkem1024ProgSuite δ hδ).corrBound = δ + mlkemEpsDom mlkem1024 :=
  rfl

end MLKEM1024

/-! ## X-Wing's programs through the first half -/

section XWingProg

theorem hp768 : mlkem768 = mlkem512 ∨ mlkem768 = mlkem768 ∨ mlkem768 = mlkem1024 :=
  Or.inr (Or.inl rfl)

/-- The hybrid with ML-KEM-768's programs as its first half and X25519 on bytes as its second,
the combiner a random oracle. -/
noncomputable abbrev hybProg :=
  XWingErr.hybRO (progKEM mlkem768) x25519KEM (BytesN 32)

/-- The random oracle model's interface for `hybProg`. -/
abbrev roProg := XWingErr.roSpec (progKEM mlkem768) x25519KEM (BytesN 32)

variable (δ₁ : ℝ≥0∞) (h₁ : (specKEM mlkem768).corrErr ≤ δ₁)
include h₁

/-- **X-Wing's programs through the first half, IND-CCA.** The hybrid on ML-KEM-768's programs,
X25519 on bytes and a random-oracle combiner has IND-CCA advantage at most the specification's
ML-KEM-768 IND-CCA advantage, `2 mlkemEpsDom`, the guessing term and `δ₁ + mlkemEpsDom`:

    Adv(A) ≤ Adv_spec(coreInd (redFirst A)) + 2 mlkemEpsDom + mlHit A + (δ₁ + mlkemEpsDom).

This is `XWingErr.hyb_indcca_of_first` at the programs, with `mlkem_ind_le` and
`mlkem_corrErr_le`. `xwingProgKEM`, X-Wing's program as one byte-level KEM, agrees with the
specification `xwingSpecKEM` on the domain (`xwing_ind`, `xwing_ano`, `xwing_corr`, within
`xwingEpsDom`), and the specification is the hybrid `xwingHybrid` with its seed expanded by
SHAKE256 (`xwing_keyGen_eq_hybrid`, ...). This theorem is about the hybrid whose first half runs
ML-KEM-768's program in place of its specification, without the seed expansion; it does not
cover SHA3-256 as a function. -/
theorem xwingProg_indcca (A : hybProg.IND_CCA_Adversary) :
    hybProg.IND_CCA_Advantage (ProbCompRuntime.rom roProg) A
      ≤ (specKEM mlkem768).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
          (coreInd (XWingErr.redFirst (progKEM mlkem768) x25519KEM (BytesN 32) A))
        + 2 * mlkemEpsDom mlkem768
        + XWingErr.mlHit (progKEM mlkem768) x25519KEM (BytesN 32) A
        + (δ₁ + mlkemEpsDom mlkem768) :=
  (XWingErr.hyb_indcca_of_first (progKEM mlkem768) x25519KEM (BytesN 32) A).trans
    (add_le_add (add_le_add (mlkem_ind_le mlkem768 hp768 _) le_rfl)
      ((mlkem_corrErr_le mlkem768 hp768).trans (add_le_add h₁ le_rfl)))

/-- **X-Wing's programs through the first half, ANO-CCA.** For the same hybrid, with
`A₁ = redANOR true A` and `A₀ = redANOR false A`,

    Adv(A) ≤ (Adv_spec(coreInd (redFirst A₁)) + 2 ε + mlHit A₁ + (δ₁ + ε))
             + (openAno_spec(coreAno (redOpenG A)) + 4 ε)
             + (Adv_spec(coreInd (redFirst A₀)) + 2 ε + mlHit A₀ + (δ₁ + ε)),

`ε = mlkemEpsDom mlkem768`, all of ML-KEM-768's terms the specification's. -/
theorem xwingProg_anocca (A : hybProg.ANO_CCA_Adversary) :
    hybProg.ANO_CCA_Advantage (ProbCompRuntime.rom roProg) A
      ≤ ((specKEM mlkem768).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (coreInd (XWingErr.redFirst (progKEM mlkem768) x25519KEM (BytesN 32)
              (AnoROM.redANOR hybProg true A)))
          + 2 * mlkemEpsDom mlkem768
          + XWingErr.mlHit (progKEM mlkem768) x25519KEM (BytesN 32)
              (AnoROM.redANOR hybProg true A)
          + (δ₁ + mlkemEpsDom mlkem768))
        + (openAnoAdvantage (specKEM mlkem768).toScheme
            (coreAno (XWingErr.redOpenG (progKEM mlkem768) x25519KEM (BytesN 32) A))
          + 4 * mlkemEpsDom mlkem768)
        + ((specKEM mlkem768).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (coreInd (XWingErr.redFirst (progKEM mlkem768) x25519KEM (BytesN 32)
              (AnoROM.redANOR hybProg false A)))
          + 2 * mlkemEpsDom mlkem768
          + XWingErr.mlHit (progKEM mlkem768) x25519KEM (BytesN 32)
              (AnoROM.redANOR hybProg false A)
          + (δ₁ + mlkemEpsDom mlkem768)) := by
  have hc := (mlkem_corrErr_le mlkem768 hp768).trans (add_le_add h₁ le_rfl)
  refine (XWingErr.hyb_anocca_of_first (progKEM mlkem768) x25519KEM (BytesN 32)
    x25519KEM_ctIndep A).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact add_le_add (add_le_add (mlkem_ind_le mlkem768 hp768 _) le_rfl) hc
  · exact mlkem_open_le mlkem768 hp768 _
  · exact add_le_add (add_le_add (mlkem_ind_le mlkem768 hp768 _) le_rfl) hc

end XWingProg

end SpecSuites

end PQSAP
