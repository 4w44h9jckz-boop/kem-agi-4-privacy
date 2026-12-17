/-
Privacy/SeedPRG.lean -- key generation from a short seed expanded by a pseudorandom generator:
the IND-CCA and ANO-CCA advantages with seeded key generation, bounded by those with uniform
key-generation coins and the generator's advantage.

X-Wing's private key is a 32-byte seed, which SHAKE256 expands into ML-KEM-768's key-generation
coins and the X25519 scalar. The proofs in `XWingErr.lean` and `XWingANOErr.lean` draw those
coins uniformly. This file proves the hop between the two, for any KEM whose key generation is a
function of uniform coins.

DEFINED:
* `prgAdvantage G B`: the distance between the probabilities that `B` outputs `true` on `G s`
  for a uniform seed `s` and on uniform coins.
* `withKeygen kem kg`: `kem` with key generation `kg`; encapsulation and decapsulation unchanged.
* `seeded rt kem f G`: `kem` with key generation `f (G s)` for a uniform seed `s`, where
  `kem`'s own key generation is `f c` for uniform coins `c`.
* `LiftRun rt`: a runtime that evaluates a program as a `ProbComp` program `run`, sampling lifted
  into the program run as itself. `LiftRun.rom` (the random oracle model, `run` simulating the
  oracle lazily from the empty cache) and `LiftRun.probComp` (the standard model) are instances.
* The named reductions to the generator: `redPRGInd` for IND-CCA; `redPRGAno₀` and `redPRGAno₁`
  for ANO-CCA, one for each key pair. Each runs the game with the key pair it is given, generates
  the other key pair itself, and outputs the game's result.

PROVED, for every KEM over `OracleComp spec` whose key generation is
`rt.liftProbComp (f <$> $ᵗ KC)` and every runtime with a `LiftRun` (`seeded_indcca`,
`seeded_anocca`): for every adversary `A` against the seeded KEM, with `A` itself as the
adversary against the KEM with uniform coins (`castInd`, `castAno`),

    Adv^{IND-CCA}_{seeded}(A) ≤ Adv^{IND-CCA}(A) + 2 · prgAdvantage G (redPRGInd A),
    Adv^{ANO-CCA}_{seeded}(A) ≤ Adv^{ANO-CCA}(A)
                                + 2 · (prgAdvantage G (redPRGAno₀ A)
                                       + prgAdvantage G (redPRGAno₁ A)).

The factor 2 is the advantage's normalization: VCVio's advantage is `|Pr[win] - Pr[lose]|`, twice
the distance of `Pr[win]` from `1/2`, while the generator's advantage is a difference of two
probabilities. For ANO-CCA the two key pairs are replaced one after the other: first key `0`
(`redPRGAno₀`, which generates key `1` from its own seed), then key `1` (`redPRGAno₁`, which
generates key `0` from its own uniform coins).

PROVED, the instance at the hybrid of `XWingErr.lean` (`hybSeeded`, key generation
`hybKG (G s)`, `G` mapping the seed to both halves' key coins, as SHAKE256 does in X-Wing):

    Adv^{IND-CCA}(A) ≤ Adv^{IND-CCA}_{K₁}(redFirst A) + mlHit A + K₁.corrErr
                       + 2 · prgAdvantage G (hybPRGInd A)                     (`hybSeeded_indcca`)

and the ANO-CCA bound of `XWingErr.hyb_anocca_of_first` plus
`2 · (prgAdvantage G (hybPRGAno₀ A) + prgAdvantage G (hybPRGAno₁ A))` (`hybSeeded_anocca`, for
`K₂.CtIndep`), with the adversary cast to the hybrid with uniform coins. `hybPRGInd`,
`hybPRGAno₀` and `hybPRGAno₁` are the reductions above at the hybrid, simulating the random
oracle (`LiftRun.rom`).

For a core KEM in the standard model (`KEM.toScheme`, under `ProbCompRuntime.probComp`), the
hypothesis on key generation holds with `f = K.keygen` (`toScheme_keygen`), so the two theorems
apply with `LiftRun.probComp`.

NOT PROVED: that SHAKE256 is a pseudorandom generator; `prgAdvantage` is a named term. In the
random oracle model the reductions simulate the combiner's oracle themselves, and the generator
is a function independent of that oracle, although SHAKE256 and SHA3-256 share Keccak.
-/
import Privacy.XWingANOErr

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace SeedPRG

/-! ## The generator's advantage and the Boolean bias -/

/-- The advantage of a distinguisher `B` against the generator `G`: the distance between the
probabilities that `B` outputs `true` on `G s` for a uniform seed and on uniform coins. -/
noncomputable def prgAdvantage {Seed KC : Type} [SampleableType Seed] [SampleableType KC]
    (G : Seed → KC) (B : KC → ProbComp Bool) : ℝ≥0∞ :=
  𝒟[do let s ← $ᵗ Seed; B (G s)].boolDist 𝒟[do let c ← $ᵗ KC; B c]

/-- The Boolean bias of a probability measure is at most another's plus twice their distance. -/
theorem boolBias_le_add (μ ν : Measure Bool) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.boolBias ≤ ν.boolBias + 2 * μ.boolDist ν := by
  rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure μ,
    Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure ν, Measure.boolDist,
    ← mul_add]
  gcongr
  rw [add_comm]
  exact ENNReal.absDiff_triangle _ _ _

instance (oa : ProbComp Bool) : IsProbabilityMeasure 𝒟[oa] := ⟨evalDist_apply_univ_eq_one oa⟩

/-! ## Runtimes that run as `ProbComp` programs -/

/-- A runtime that evaluates a program `oa` as the `ProbComp` program `run oa`, with sampling
lifted into the program run as itself. -/
structure LiftRun {ι : Type} {spec : OracleSpec ι} (rt : ProbCompRuntime (OracleComp spec)) where
  run : {α : Type} → OracleComp spec α → ProbComp α
  evalDist_eq : ∀ oa : OracleComp spec Bool, rt.evalDist oa = 𝒟[run oa]
  run_lift_bind : ∀ {γ α : Type} (p : ProbComp γ) (k : γ → OracleComp spec α),
    run (rt.liftProbComp p >>= k) = p >>= fun c => run (k c)

/-- The random oracle model: `run` simulates the oracle lazily from the empty cache. -/
noncomputable def LiftRun.rom (D : Type) [DecidableEq D] (R : Type) [SampleableType R] :
    LiftRun (ProbCompRuntime.rom (D →ₒ R)) where
  run oa := (simulateQ (D →ₒ R).romImpl oa).run' ∅
  evalDist_eq _ := rfl
  run_lift_bind p k := AnoROM.run'_liftM_bind p k ∅

/-- The standard model: `run` is the identity. -/
noncomputable def LiftRun.probComp : LiftRun ProbCompRuntime.probComp where
  run oa := oa
  evalDist_eq _ := rfl
  run_lift_bind _ _ := rfl

/-! ## The hop for one key pair -/

section Hop

variable {ι : Type} {spec : OracleSpec ι} {rt : ProbCompRuntime (OracleComp spec)}
  (L : LiftRun rt) {PK SK Seed KC : Type} [SampleableType Seed] [SampleableType KC]

/-- Replacing uniform key-generation coins by the generator's output on a uniform seed changes
the bias of any game that starts with key generation by at most twice the generator's advantage
against the game run on the coins it is given. -/
theorem bias_hop (f : KC → PK × SK) (G : Seed → KC) (rest : PK × SK → OracleComp spec Bool) :
    (rt.evalDist (rt.liftProbComp ((fun s => f (G s)) <$> ($ᵗ Seed)) >>= rest)).boolBias
      ≤ (rt.evalDist (rt.liftProbComp (f <$> ($ᵗ KC)) >>= rest)).boolBias
        + 2 * prgAdvantage G (fun c => L.run (rest (f c))) := by
  rw [L.evalDist_eq, L.evalDist_eq, L.run_lift_bind, L.run_lift_bind, bind_map_left,
    bind_map_left]
  exact boolBias_le_add _ _

end Hop

/-! ## Seeded key generation for a KEM -/

section KEM

variable {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type} [DecidableEq C] [SampleableType K]

/-- The KEM `kem` with key generation `kg`. -/
def withKeygen (kem : KEMScheme (OracleComp spec) K PK SK C) (kg : OracleComp spec (PK × SK)) :
    KEMScheme (OracleComp spec) K PK SK C :=
  { kem with keygen := kg }

/-- An IND-CCA adversary against one KEM as one against another with the same types. -/
def castInd {kem kem' : KEMScheme (OracleComp spec) K PK SK C} (A : kem.IND_CCA_Adversary) :
    kem'.IND_CCA_Adversary :=
  ⟨A.State, A.preChallenge, A.postChallenge⟩

/-- An ANO-CCA adversary against one KEM as one against another with the same types. -/
def castAno {kem kem' : KEMScheme (OracleComp spec) K PK SK C} (A : kem.ANO_CCA_Adversary) :
    kem'.ANO_CCA_Adversary :=
  ⟨A.State, A.preChallenge, A.postChallenge⟩

variable (rt : ProbCompRuntime (OracleComp spec)) (kem : KEMScheme (OracleComp spec) K PK SK C)

/-- The IND-CCA game after key generation, on the key pair `kp`. -/
noncomputable def indRest (A : kem.IND_CCA_Adversary) (kp : PK × SK) : OracleComp spec Bool := do
  let st ← simulateQ (kem.IND_CCA_preChallengeImpl kp.2) (A.preChallenge kp.1)
  let b ← rt.liftProbComp ($ᵗ Bool)
  let (cStar, kReal) ← kem.encaps kp.1
  let kRand ← rt.liftProbComp ($ᵗ K)
  let b' ← simulateQ (kem.IND_CCA_postChallengeImpl kp.2 cStar)
    (A.postChallenge st cStar (if b then kReal else kRand))
  return (b == b')

/-- The ANO-CCA game after key generation, on the key pairs `kp0` and `kp1`. -/
noncomputable def anoRest (A : kem.ANO_CCA_Adversary) (kp0 kp1 : PK × SK) :
    OracleComp spec Bool := do
  let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2) (A.preChallenge kp0.1 kp1.1)
  let b ← rt.liftProbComp ($ᵗ Bool)
  let (cStar, kStar) ← kem.encaps (if b then kp1.1 else kp0.1)
  let b' ← simulateQ (kem.ANO_CCA_postChallengeImpl kp0.2 kp1.2 cStar)
    (A.postChallenge st cStar kStar)
  return (b == b')

theorem ind_game (A : kem.IND_CCA_Adversary) :
    kem.IND_CCA_Game rt A = kem.keygen >>= indRest rt kem A :=
  rfl

omit [SampleableType K] in
theorem ano_game (A : kem.ANO_CCA_Adversary) :
    kem.ANO_CCA_Game rt A
      = kem.keygen >>= fun kp0 => kem.keygen >>= fun kp1 => anoRest rt kem A kp0 kp1 :=
  rfl

variable {KC Seed : Type} [SampleableType KC] [SampleableType Seed]

/-- `kem` with key generation `f (G s)` for a uniform seed `s`. -/
noncomputable def seeded (f : KC → PK × SK) (G : Seed → KC) :
    KEMScheme (OracleComp spec) K PK SK C :=
  withKeygen kem (rt.liftProbComp ((fun s => f (G s)) <$> ($ᵗ Seed)))

variable {rt} (L : LiftRun rt) (f : KC → PK × SK) (G : Seed → KC)

/-- The reduction to the generator for IND-CCA: on input `c` it runs the IND-CCA game with `A` on
the key pair `f c`, and outputs the game's result. -/
noncomputable def redPRGInd (A : kem.IND_CCA_Adversary) : KC → ProbComp Bool :=
  fun c => L.run (indRest rt kem A (f c))

/-- The reduction to the generator for the first ANO-CCA hop: on input `c` it runs the ANO-CCA
game with `A` on the key pair `f c` for key `0` and `f (G s)` for key `1`, from a seed `s` it
draws, and outputs the game's result. -/
noncomputable def redPRGAno₀ (A : kem.ANO_CCA_Adversary) : KC → ProbComp Bool :=
  fun c => L.run (rt.liftProbComp ((fun s => f (G s)) <$> ($ᵗ Seed)) >>= fun kp1 =>
    anoRest rt kem A (f c) kp1)

/-- The reduction to the generator for the second ANO-CCA hop: on input `c` it runs the ANO-CCA
game with `A` on the key pair `f c'` for key `0`, from coins `c'` it draws, and `f c` for key
`1`, and outputs the game's result. -/
noncomputable def redPRGAno₁ (A : kem.ANO_CCA_Adversary) : KC → ProbComp Bool :=
  fun c => L.run (rt.liftProbComp (f <$> ($ᵗ KC)) >>= fun kp0 => anoRest rt kem A kp0 (f c))

/-- **IND-CCA with seeded key generation.** If `kem`'s key generation is `f c` for uniform
coins `c`, the IND-CCA advantage of `A` against the seeded KEM is at most its advantage against
`kem` plus twice the generator's advantage against `redPRGInd A`. -/
theorem seeded_indcca (hkg : kem.keygen = rt.liftProbComp (f <$> ($ᵗ KC)))
    (A : (seeded rt kem f G).IND_CCA_Adversary) :
    (seeded rt kem f G).IND_CCA_Advantage rt A
      ≤ kem.IND_CCA_Advantage rt (castInd A)
        + 2 * prgAdvantage G (redPRGInd kem L f (castInd A)) := by
  unfold KEMScheme.IND_CCA_Advantage
  rw [ind_game, ind_game, hkg]
  exact bias_hop L f G (indRest rt kem (castInd A))

omit [SampleableType K] in
/-- **ANO-CCA with seeded key generation.** If `kem`'s key generation is `f c` for uniform
coins `c`, the ANO-CCA advantage of `A` against the seeded KEM is at most its advantage against
`kem` plus twice the generator's advantages against `redPRGAno₀ A` (key `0`) and
`redPRGAno₁ A` (key `1`). -/
theorem seeded_anocca (hkg : kem.keygen = rt.liftProbComp (f <$> ($ᵗ KC)))
    (A : (seeded rt kem f G).ANO_CCA_Adversary) :
    (seeded rt kem f G).ANO_CCA_Advantage rt A
      ≤ kem.ANO_CCA_Advantage rt (castAno A)
        + 2 * (prgAdvantage G (redPRGAno₀ kem L f G (castAno A))
          + prgAdvantage G (redPRGAno₁ kem L f (castAno A))) := by
  unfold KEMScheme.ANO_CCA_Advantage
  rw [ano_game, ano_game, hkg]
  change (rt.evalDist (rt.liftProbComp ((fun s => f (G s)) <$> ($ᵗ Seed)) >>= fun kp0 =>
      rt.liftProbComp ((fun s => f (G s)) <$> ($ᵗ Seed)) >>= fun kp1 =>
        anoRest rt kem (castAno A) kp0 kp1)).boolBias ≤ _
  rw [L.evalDist_eq, L.evalDist_eq]
  refine (boolBias_le_add _ _).trans (add_le_add le_rfl ?_)
  gcongr
  refine (Measure.boolDist_triangle _ 𝒟[L.run (rt.liftProbComp (f <$> ($ᵗ KC)) >>= fun kp0 =>
      rt.liftProbComp ((fun s => f (G s)) <$> ($ᵗ Seed)) >>= fun kp1 =>
        anoRest rt kem (castAno A) kp0 kp1)] _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · simp only [prgAdvantage, redPRGAno₀, L.run_lift_bind, bind_map_left]
  · simp only [prgAdvantage, redPRGAno₁, L.run_lift_bind, bind_map_left]
    congr 1 <;> exact evalDist_bind_bind_swap_of_uniform _ _ _

end KEM

/-- A core KEM's key generation in the standard model is `K.keygen` on uniform coins. -/
theorem toScheme_keygen (K : KEM) [SampleableType K.Coins] :
    K.toScheme.keygen = ProbCompRuntime.probComp.liftProbComp (K.keygen <$> ($ᵗ K.Coins)) := by
  simp only [map_eq_bind_pure_comp]
  rfl

/-! ## The hybrid of `XWingErr.lean` with seeded key generation -/

section Hyb

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins] [DecidableEq K₁.CT]
  [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT] [DecidableEq K₂.PK]
  [SampleableType K₁.SS] (Key : Type) [SampleableType Key]
  {Seed : Type} [SampleableType Seed] (G : Seed → K₁.Coins × K₂.Coins)

/-- The hybrid's key generation on both halves' key coins. -/
def hybKG (c : K₁.Coins × K₂.Coins) : (K₁.PK × K₂.PK) × (K₁.SK × K₂.SK × K₂.PK) :=
  (((K₁.keygen c.1).1, (K₂.keygen c.2).1), ((K₁.keygen c.1).2, (K₂.keygen c.2).2,
    (K₂.keygen c.2).1))

omit [DecidableEq K₁.CT] [SampleableType K₁.SS] in
/-- The hybrid's key generation is `hybKG` on uniform coins. -/
theorem hybRO_keygen :
    (XWingErr.hybRO K₁ K₂ Key).keygen
      = (ProbCompRuntime.rom (XWingErr.roSpec K₁ K₂ Key)).liftProbComp
          (hybKG K₁ K₂ <$> ($ᵗ (K₁.Coins × K₂.Coins))) := by
  rw [XWingErr.keygen_lift]
  change liftM _ = liftM _
  congr 1
  simp [SampleableType.uniformSample_prod_eq_bind, hybKG]

/-- The hybrid with key generation `hybKG (G s)` for a uniform seed `s`: X-Wing's key
generation, with `G` in SHAKE256's role. -/
noncomputable abbrev hybSeeded :
    KEMScheme (OracleComp (unifSpec + XWingErr.roSpec K₁ K₂ Key)) Key
      (K₁.PK × K₂.PK) (K₁.SK × K₂.SK × K₂.PK) (K₁.CT × K₂.CT) :=
  seeded (ProbCompRuntime.rom (XWingErr.roSpec K₁ K₂ Key)) (XWingErr.hybRO K₁ K₂ Key)
    (hybKG K₁ K₂) G

/-- The random oracle model's `LiftRun` for the hybrid's oracle. -/
noncomputable abbrev hybL := LiftRun.rom (K₁.SS × K₂.SS × K₂.CT × K₂.PK) Key

/-- The IND-CCA reduction to the generator for the seeded hybrid. -/
noncomputable abbrev hybPRGInd (A : (hybSeeded K₁ K₂ Key G).IND_CCA_Adversary) :
    K₁.Coins × K₂.Coins → ProbComp Bool :=
  redPRGInd (XWingErr.hybRO K₁ K₂ Key) (hybL K₁ K₂ Key) (hybKG K₁ K₂) (castInd A)

/-- The ANO-CCA reductions to the generator for the seeded hybrid, for key `0` and key `1`. -/
noncomputable abbrev hybPRGAno₀ (A : (hybSeeded K₁ K₂ Key G).ANO_CCA_Adversary) :
    K₁.Coins × K₂.Coins → ProbComp Bool :=
  redPRGAno₀ (XWingErr.hybRO K₁ K₂ Key) (hybL K₁ K₂ Key) (hybKG K₁ K₂) G (castAno A)

@[inherit_doc hybPRGAno₀]
noncomputable abbrev hybPRGAno₁ (A : (hybSeeded K₁ K₂ Key G).ANO_CCA_Adversary) :
    K₁.Coins × K₂.Coins → ProbComp Bool :=
  redPRGAno₁ (XWingErr.hybRO K₁ K₂ Key) (hybL K₁ K₂ Key) (hybKG K₁ K₂) (castAno A)

/-- **The seeded hybrid's IND-CCA**, from the route through the first half and the generator:

    Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redFirst A) + mlHit A + K₁.corrErr
             + 2 · prgAdvantage G (hybPRGInd A),

with `A` cast to the hybrid with uniform coins on the right. -/
theorem hybSeeded_indcca (A : (hybSeeded K₁ K₂ Key G).IND_CCA_Adversary) :
    (hybSeeded K₁ K₂ Key G).IND_CCA_Advantage (ProbCompRuntime.rom (XWingErr.roSpec K₁ K₂ Key)) A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
          (XWingErr.redFirst K₁ K₂ Key (castInd A))
        + XWingErr.mlHit K₁ K₂ Key (castInd A) + K₁.corrErr
        + 2 * prgAdvantage G (hybPRGInd K₁ K₂ Key G A) :=
  (seeded_indcca (XWingErr.hybRO K₁ K₂ Key) (hybL K₁ K₂ Key) (hybKG K₁ K₂) G
    (hybRO_keygen K₁ K₂ Key) A).trans
    (add_le_add (XWingErr.hyb_indcca_of_first K₁ K₂ Key _) le_rfl)

/-- **The seeded hybrid's ANO-CCA**, for a second half whose ciphertext does not depend on the
key: the bound of `XWingErr.hyb_anocca_of_first` plus twice the generator's advantages against
the reductions of the two hops, with `A` cast to the hybrid with uniform coins:

    Adv(A) ≤ (Adv₁(redFirst A₁) + mlHit A₁ + K₁.corrErr) + openAnoAdvantage (redOpenG A)
             + (Adv₁(redFirst A₀) + mlHit A₀ + K₁.corrErr)
             + 2 · (prgAdvantage G (hybPRGAno₀ A) + prgAdvantage G (hybPRGAno₁ A)),

for `A₁ = redANOR true A` and `A₀ = redANOR false A`. -/
theorem hybSeeded_anocca (hct : K₂.CtIndep) (A : (hybSeeded K₁ K₂ Key G).ANO_CCA_Adversary) :
    (hybSeeded K₁ K₂ Key G).ANO_CCA_Advantage (ProbCompRuntime.rom (XWingErr.roSpec K₁ K₂ Key)) A
      ≤ (K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (XWingErr.redFirst K₁ K₂ Key
              (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) true (castAno A)))
          + XWingErr.mlHit K₁ K₂ Key
              (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) true (castAno A))
          + K₁.corrErr)
        + openAnoAdvantage K₁.toScheme (XWingErr.redOpenG K₁ K₂ Key (castAno A))
        + (K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (XWingErr.redFirst K₁ K₂ Key
              (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) false (castAno A)))
          + XWingErr.mlHit K₁ K₂ Key
              (AnoROM.redANOR (XWingErr.hybRO K₁ K₂ Key) false (castAno A))
          + K₁.corrErr)
        + 2 * (prgAdvantage G (hybPRGAno₀ K₁ K₂ Key G A)
          + prgAdvantage G (hybPRGAno₁ K₁ K₂ Key G A)) :=
  (seeded_anocca (XWingErr.hybRO K₁ K₂ Key) (hybL K₁ K₂ Key) (hybKG K₁ K₂) G
    (hybRO_keygen K₁ K₂ Key) A).trans
    (add_le_add (XWingErr.hyb_anocca_of_first K₁ K₂ Key hct _) le_rfl)

end Hyb

end SeedPRG

end PQSAP
