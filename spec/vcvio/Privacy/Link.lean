/-
Privacy/Link.lean -- a KEM that agrees with another on all but a set of key-generation coins has
the other's IND-CCA, ANO-CCA and correctness error up to that set's probability; and the core KEM
of a byte-level KEM of `spec/kem` (`KemSpec.DetKEM`) over byte strings of fixed length, so that
`spec/kem`'s refinement theorems carry the privacy bounds from a specification to its programs.

* `BytesN n` is the type of byte strings of length `n`, uniform under VCVio's sampler of
  `Vector UInt8 n`. `core D sz ss h` is the core KEM (`PQSAP.KEM`) of a `DetKEM` `D` over byte
  strings of the lengths in `sz` (`KemSpec.KemSizes`), with `ss`-byte shared secrets. Its coins are
  a pair: key generation reads the first, encapsulation the second. `h : Lengths sz ss D` says that
  `D` returns outputs of these lengths on every input of the lengths in `sz`. The games'
  decapsulation oracles therefore take only ciphertexts of the right length, which are the inputs
  `KemSpec.RefinesOn` covers.

PROVED, for two core KEMs over the same types and a set `Good` of key-generation coins on which
the two give the same key pair and, under it, the same encapsulation for all coins and the same
decapsulation of every ciphertext (`AgreeAt`), with `ε = Pr[c ∉ Good]` for uniform coins `c`:

* the IND-CCA games are within `ε` in total variation (`ind_etv`), and the ANO-CCA games, which
  generate two key pairs, within `2ε` (`ano_etv`). So the probabilities that the games output
  `true` (the adversary guesses the bit) differ by at most `ε` and `2ε`;
* VCVio's advantages, the Boolean bias `|Pr[true] - Pr[false]|` of the games, which is
  `2 |Pr[true] - 1/2|`, differ by at most twice that: `2ε` for IND-CCA (`ind_transfer`) and `4ε`
  for ANO-CCA (`ano_transfer`);
* the correctness errors, the probabilities that VCVio's correctness experiment outputs `false`,
  differ by at most `ε` (`corr_transfer`).

The adversary is the same in both games: `castInd` and `castAno` (`coreInd` and `coreAno`
between core KEMs) change only its type. The factor 2 between the success probabilities and the
advantages comes from VCVio's definition of the advantage as a bias, and the bounds on the
advantages cannot be lowered to `ε` and `2ε` in general: an adversary that wins nearly always
against both KEMs on coins in `Good`, and on coins outside `Good` wins nearly always against one
and loses nearly always against the other, has IND-CCA advantages near `1` and `1 - 2ε`.

PROVED, for a program `impl` that refines a specification `spec` on a domain `D`
(`KemSpec.RefinesOn`), where every key pair generated from coins in `D` keeps every later
encapsulation and decapsulation under it in `D` (`Closed`): their core KEMs agree on those coins
(`agreeAt_of_refines`), so the three bounds hold with `ε = epsDom sz D`, the probability that
uniform key-generation coins fall outside `D` (`refines_ind`, `refines_ano`, `refines_corr`, and
`refines_ind_le`, `refines_ano_le` for the program's advantage alone).

NOT PROVED here: any value of `ε`, and any security property of either KEM. `LinkMLKEM.lean` and
`LinkXWing.lean` instantiate these theorems with the ML-KEM and X-Wing programs of `spec/kem` and
their specifications. There `ε` is the named term `mlkemEpsDom p` or `xwingEpsDom`, whose value
is cited from FIPS 203, Appendix B.
-/
import Privacy.Suite
import KemSpec.Refine
import VCVio.EvalDist.MeasureTVDist.Bind
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.OracleComp.Constructions.SampleableType.Measure

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace Link

/-! ## Byte strings of a fixed length -/

/-- Byte strings of length `n`. -/
abbrev BytesN (n : Nat) : Type := {b : KemSpec.Bytes // b.size = n}

/-- `Vector UInt8 n` and `BytesN n` hold the same byte strings. -/
def vectorEquiv (n : Nat) : Vector UInt8 n ≃ BytesN n where
  toFun v := ⟨⟨v.toArray⟩, v.size_toArray⟩
  invFun b := ⟨b.1.data, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uniform byte strings of length `n`: VCVio's uniform `Vector UInt8 n`. -/
instance (n : Nat) : SampleableType (BytesN n) := SampleableType.ofEquiv (vectorEquiv n)

/-! ## A core KEM from its functions -/

/-- The core KEM with key generation `kg`, encapsulation `enc` and decapsulation `dec` over the
given types. -/
@[reducible] def ofFns {PK SK CT SS Coins : Type} (kg : Coins → PK × SK)
    (enc : PK → Coins → SS × CT) (dec : SK → CT → SS) : KEM where
  PK := PK
  SK := SK
  CT := CT
  SS := SS
  Coins := Coins
  keygen := kg
  encaps := enc
  decaps := dec

section Games

variable {PK SK CT SS : Type}

/-- An IND-CCA adversary against one scheme as an adversary against another with the same
types: the same state and the same two phases. -/
def castInd {S₁ S₂ : KEMScheme ProbComp SS PK SK CT} (A : S₁.IND_CCA_Adversary) :
    S₂.IND_CCA_Adversary := ⟨A.State, A.preChallenge, A.postChallenge⟩

/-- An ANO-CCA adversary against one scheme as an adversary against another with the same
types. -/
def castAno {S₁ S₂ : KEMScheme ProbComp SS PK SK CT} (A : S₁.ANO_CCA_Adversary) :
    S₂.ANO_CCA_Adversary := ⟨A.State, A.preChallenge, A.postChallenge⟩

variable [DecidableEq CT]

/-- The IND-CCA game after key generation, at the key pair `kp`. -/
noncomputable def indRest [SampleableType SS] (S : KEMScheme ProbComp SS PK SK CT)
    (A : S.IND_CCA_Adversary) (kp : PK × SK) : ProbComp Bool :=
  KEMScheme.IND_CCA_Game (kem := { S with keygen := pure kp }) ProbCompRuntime.probComp
    (castInd A)

theorem ind_game_eq [SampleableType SS] (S : KEMScheme ProbComp SS PK SK CT)
    (A : S.IND_CCA_Adversary) :
    KEMScheme.IND_CCA_Game ProbCompRuntime.probComp A = S.keygen >>= fun kp => indRest S A kp := by
  unfold indRest KEMScheme.IND_CCA_Game
  simp only [pure_bind]
  rfl

/-- After key generation the IND-CCA game uses the scheme only through encapsulation under the
public key and decapsulation under the secret key. -/
theorem indRest_congr [SampleableType SS] (S₁ S₂ : KEMScheme ProbComp SS PK SK CT)
    (A : S₁.IND_CCA_Adversary) (kp : PK × SK) (he : S₁.encaps kp.1 = S₂.encaps kp.1)
    (hd : S₁.decaps kp.2 = S₂.decaps kp.2) : indRest S₁ A kp = indRest S₂ (castInd A) kp := by
  obtain ⟨pk, sk⟩ := kp
  unfold indRest KEMScheme.IND_CCA_Game KEMScheme.IND_CCA_preChallengeImpl
    KEMScheme.IND_CCA_postChallengeImpl
  simp only [pure_bind]
  simp only at he hd
  rw [he, hd]
  rfl

/-- The ANO-CCA game after its two key generations, at the key pairs `kp0` and `kp1`. -/
noncomputable def anoRest (S : KEMScheme ProbComp SS PK SK CT) (A : S.ANO_CCA_Adversary)
    (kp0 kp1 : PK × SK) : ProbComp Bool := do
  let st ← simulateQ (S.ANO_CCA_preChallengeImpl kp0.2 kp1.2) (A.preChallenge kp0.1 kp1.1)
  let b ← ProbCompRuntime.probComp.liftProbComp ($ᵗ Bool)
  let (cStar, kStar) ← S.encaps (if b then kp1.1 else kp0.1)
  let b' ← simulateQ (S.ANO_CCA_postChallengeImpl kp0.2 kp1.2 cStar)
    (A.postChallenge st cStar kStar)
  return (b == b')

theorem ano_game_eq (S : KEMScheme ProbComp SS PK SK CT) (A : S.ANO_CCA_Adversary) :
    KEMScheme.ANO_CCA_Game ProbCompRuntime.probComp A
      = S.keygen >>= fun kp0 => S.keygen >>= fun kp1 => anoRest S A kp0 kp1 := rfl

/-- After key generation the ANO-CCA game uses the scheme only through encapsulation under the
two public keys and decapsulation under the two secret keys. -/
theorem anoRest_congr (S₁ S₂ : KEMScheme ProbComp SS PK SK CT) (A : S₁.ANO_CCA_Adversary)
    (kp0 kp1 : PK × SK) (he0 : S₁.encaps kp0.1 = S₂.encaps kp0.1)
    (he1 : S₁.encaps kp1.1 = S₂.encaps kp1.1) (hd0 : S₁.decaps kp0.2 = S₂.decaps kp0.2)
    (hd1 : S₁.decaps kp1.2 = S₂.decaps kp1.2) :
    anoRest S₁ A kp0 kp1 = anoRest S₂ (castAno A) kp0 kp1 := by
  unfold anoRest KEMScheme.ANO_CCA_preChallengeImpl KEMScheme.ANO_CCA_postChallengeImpl
  rw [hd0, hd1]
  refine bind_congr fun st => bind_congr fun b => ?_
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [he0]
    rfl
  · simp only [ite_true]
    rw [he1]
    rfl

omit [DecidableEq CT] in
/-- VCVio's correctness experiment after key generation, at the key pair `kp`. -/
noncomputable def corrRest [DecidableEq SS] (S : KEMScheme ProbComp SS PK SK CT) (kp : PK × SK) :
    ProbComp Bool :=
  KEMScheme.correctnessExperiment { S with keygen := pure kp }

omit [DecidableEq CT] in
theorem corr_eq [DecidableEq SS] (S : KEMScheme ProbComp SS PK SK CT) :
    S.correctnessExperiment = S.keygen >>= fun kp => corrRest S kp := by
  unfold corrRest KEMScheme.correctnessExperiment
  simp only [pure_bind]

omit [DecidableEq CT] in
theorem corrRest_congr [DecidableEq SS] (S₁ S₂ : KEMScheme ProbComp SS PK SK CT) (kp : PK × SK)
    (he : S₁.encaps kp.1 = S₂.encaps kp.1) (hd : S₁.decaps kp.2 = S₂.decaps kp.2) :
    corrRest S₁ kp = corrRest S₂ kp := by
  obtain ⟨pk, sk⟩ := kp
  unfold corrRest KEMScheme.correctnessExperiment
  simp only [pure_bind]
  simp only at he hd
  rw [he, hd]

end Games

/-! ## Total variation from agreement on good draws -/

/-- Two continuations of one draw that are within `δ` in total variation on the draws in `Good`:
the two binds are within the probability of a draw outside `Good`, plus `δ`. -/
theorem etv_bind_le {α β : Type} [MeasurableSpace β] (mx : ProbComp α) (f g : α → ProbComp β)
    (Good : α → Prop) (δ : ℝ≥0∞) (h : ∀ a, Good a → measureETVDist (f a) (g a) ≤ δ) :
    measureETVDist (mx >>= f) (mx >>= g) ≤ Pr{let a ← mx}[¬ Good a] + δ := by
  let : MeasurableSpace α := ⊤
  calc measureETVDist (mx >>= f) (mx >>= g)
      ≤ 𝒟[mx] {a | ¬ Good a} + δ * 𝒟[mx] {a | ¬ Good a}ᶜ :=
        measureETVDist_bind_bind_le_of_bad mx f g Measurable.of_discrete Measurable.of_discrete
          MeasurableSet.of_discrete δ (ae_of_all _ fun a ha => h a (not_not.1 ha))
    _ ≤ 𝒟[mx] {a | ¬ Good a} + δ * 1 := by gcongr; exact prob_le_one
    _ = _ := by rw [mul_one, prEvent_eq_evalDist_of_discrete]

/-- The Boolean biases of two measures differ by at most the distances of their masses on `true`
and on `false`. -/
theorem boolBias_absDiff_le (μ ν : Measure Bool) :
    ENNReal.absDiff μ.boolBias ν.boolBias
      ≤ ENNReal.absDiff (μ {true}) (ν {true}) + ENNReal.absDiff (μ {false}) (ν {false}) := by
  unfold Measure.boolBias
  rw [ENNReal.absDiff_le_iff]
  constructor
  · calc ENNReal.absDiff (μ {true}) (μ {false})
        ≤ ENNReal.absDiff (μ {true}) (ν {true}) + ENNReal.absDiff (ν {true}) (μ {false}) :=
          ENNReal.absDiff_triangle _ _ _
      _ ≤ ENNReal.absDiff (μ {true}) (ν {true}) + (ENNReal.absDiff (ν {true}) (ν {false})
            + ENNReal.absDiff (ν {false}) (μ {false})) := by
          gcongr; exact ENNReal.absDiff_triangle _ _ _
      _ = _ := by rw [ENNReal.absDiff_comm (ν {false})]; ring
  · calc ENNReal.absDiff (ν {true}) (ν {false})
        ≤ ENNReal.absDiff (ν {true}) (μ {true}) + ENNReal.absDiff (μ {true}) (ν {false}) :=
          ENNReal.absDiff_triangle _ _ _
      _ ≤ ENNReal.absDiff (ν {true}) (μ {true}) + (ENNReal.absDiff (μ {true}) (μ {false})
            + ENNReal.absDiff (μ {false}) (ν {false})) := by
          gcongr; exact ENNReal.absDiff_triangle _ _ _
      _ = _ := by rw [ENNReal.absDiff_comm (ν {true})]; ring

/-- Two games within `ε` in total variation have Boolean biases within `2ε`. -/
theorem boolBias_le_of_etv (G₁ G₂ : ProbComp Bool) {ε : ℝ≥0∞} (h : measureETVDist G₁ G₂ ≤ ε) :
    ENNReal.absDiff 𝒟[G₁].boolBias 𝒟[G₂].boolBias ≤ 2 * ε := by
  rw [two_mul]
  exact (boolBias_absDiff_le _ _).trans (add_le_add
    ((measure_absDiff_apply_le_measureETVDist _ _ (measurableSet_singleton _)).trans h)
    ((measure_absDiff_apply_le_measureETVDist _ _ (measurableSet_singleton _)).trans h))

/-! ## The transfer -/

section Transfer

variable {PK SK CT SS Coins : Type} [SampleableType Coins]
  (kg₁ kg₂ : Coins → PK × SK) (enc₁ enc₂ : PK → Coins → SS × CT) (dec₁ dec₂ : SK → CT → SS)

/-- At key-generation coins `c` the two KEMs give the same key pair, and under it the same
encapsulation for all coins and the same decapsulation of every ciphertext. -/
def AgreeAt (c : Coins) : Prop :=
  kg₁ c = kg₂ c ∧ (∀ e, enc₁ (kg₁ c).1 e = enc₂ (kg₁ c).1 e) ∧
    ∀ ct, dec₁ (kg₁ c).2 ct = dec₂ (kg₁ c).2 ct

omit [SampleableType Coins] in
theorem AgreeAt.keygen {c : Coins} (h : AgreeAt kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ c) :
    kg₁ c = kg₂ c := h.1

/-- At coins where the two KEMs agree, their schemes encapsulate and decapsulate alike under the
key pair generated. -/
theorem AgreeAt.scheme {c : Coins} (h : AgreeAt kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ c) :
    (ofFns kg₁ enc₁ dec₁).toScheme.encaps (kg₂ c).1
        = (ofFns kg₂ enc₂ dec₂).toScheme.encaps (kg₂ c).1 ∧
      (ofFns kg₁ enc₁ dec₁).toScheme.decaps (kg₂ c).2
        = (ofFns kg₂ enc₂ dec₂).toScheme.decaps (kg₂ c).2 := by
  obtain ⟨hk, he, hd⟩ := h
  rw [← hk]
  have he' : enc₁ (kg₁ c).1 = enc₂ (kg₁ c).1 := funext he
  have hd' : dec₁ (kg₁ c).2 = dec₂ (kg₁ c).2 := funext hd
  constructor
  · show (do let e ← $ᵗ Coins; return ((enc₁ (kg₁ c).1 e).2, (enc₁ (kg₁ c).1 e).1)) = _
    rw [he']
  · show (fun ct => (return some (dec₁ (kg₁ c).2 ct) : ProbComp (Option SS))) = _
    rw [hd']

variable [SampleableType SS] [DecidableEq CT]

/-- The IND-CCA games of two KEMs that agree on the key-generation coins in `Good` are within
the probability of coins outside `Good` in total variation. -/
theorem ind_etv (Good : Coins → Prop) (hG : ∀ c, Good c → AgreeAt kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ c)
    (A : (ofFns kg₁ enc₁ dec₁).toScheme.IND_CCA_Adversary) :
    measureETVDist (KEMScheme.IND_CCA_Game ProbCompRuntime.probComp A)
      (KEMScheme.IND_CCA_Game ProbCompRuntime.probComp
        (castInd (S₂ := (ofFns kg₂ enc₂ dec₂).toScheme) A)) ≤ Pr{let c ← $ᵗ Coins}[¬ Good c] := by
  rw [ind_game_eq, ind_game_eq]
  simp only [KEM.toScheme, bind_assoc, pure_bind]
  refine (etv_bind_le _ _ _ Good 0 fun c hc => ?_).trans (by rw [add_zero])
  obtain ⟨he, hd⟩ := (hG c hc).scheme
  rw [(hG c hc).keygen, indRest_congr _ _ A _ he hd, measureETVDist_self]

/-- **IND-CCA transfer.** VCVio's IND-CCA advantages of two KEMs that agree on the
key-generation coins in `Good` differ by at most twice the probability of coins outside `Good`,
for every adversary. -/
theorem ind_transfer (Good : Coins → Prop)
    (hG : ∀ c, Good c → AgreeAt kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ c)
    (A : (ofFns kg₁ enc₁ dec₁).toScheme.IND_CCA_Adversary) :
    ENNReal.absDiff ((ofFns kg₁ enc₁ dec₁).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp A)
      ((ofFns kg₂ enc₂ dec₂).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (castInd A))
      ≤ 2 * Pr{let c ← $ᵗ Coins}[¬ Good c] := by
  unfold KEMScheme.IND_CCA_Advantage
  rw [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist]
  exact boolBias_le_of_etv _ _ (ind_etv kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ Good hG A)

omit [SampleableType SS] in
/-- The ANO-CCA games of two KEMs that agree on the key-generation coins in `Good` are within
twice the probability of coins outside `Good` in total variation: the game generates two key
pairs. -/
theorem ano_etv (Good : Coins → Prop) (hG : ∀ c, Good c → AgreeAt kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ c)
    (A : (ofFns kg₁ enc₁ dec₁).toScheme.ANO_CCA_Adversary) :
    measureETVDist (KEMScheme.ANO_CCA_Game ProbCompRuntime.probComp A)
      (KEMScheme.ANO_CCA_Game ProbCompRuntime.probComp
        (castAno (S₂ := (ofFns kg₂ enc₂ dec₂).toScheme) A))
      ≤ 2 * Pr{let c ← $ᵗ Coins}[¬ Good c] := by
  rw [ano_game_eq, ano_game_eq, two_mul]
  simp only [KEM.toScheme, bind_assoc, pure_bind]
  refine etv_bind_le _ _ _ Good _ fun c₀ h₀ => ?_
  refine (etv_bind_le _ _ _ Good 0 fun c₁ h₁ => ?_).trans (by rw [add_zero])
  obtain ⟨he₀, hd₀⟩ := (hG c₀ h₀).scheme
  obtain ⟨he₁, hd₁⟩ := (hG c₁ h₁).scheme
  rw [(hG c₀ h₀).keygen, (hG c₁ h₁).keygen, anoRest_congr _ _ A _ _ he₀ he₁ hd₀ hd₁,
    measureETVDist_self]

omit [SampleableType SS] in
/-- **ANO-CCA transfer.** VCVio's ANO-CCA advantages of two KEMs that agree on the
key-generation coins in `Good` differ by at most four times the probability of coins outside
`Good`, for every adversary. -/
theorem ano_transfer (Good : Coins → Prop)
    (hG : ∀ c, Good c → AgreeAt kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ c)
    (A : (ofFns kg₁ enc₁ dec₁).toScheme.ANO_CCA_Adversary) :
    ENNReal.absDiff ((ofFns kg₁ enc₁ dec₁).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp A)
      ((ofFns kg₂ enc₂ dec₂).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (castAno A))
      ≤ 4 * Pr{let c ← $ᵗ Coins}[¬ Good c] := by
  unfold KEMScheme.ANO_CCA_Advantage
  rw [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist,
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc]
  exact boolBias_le_of_etv _ _ (ano_etv kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ Good hG A)

omit [SampleableType SS] [DecidableEq CT] in
/-- **Correctness transfer.** The correctness errors of two KEMs that agree on the
key-generation coins in `Good`, the probabilities that VCVio's correctness experiment outputs
`false`, differ by at most the probability of coins outside `Good`. -/
theorem corr_transfer [DecidableEq SS] (Good : Coins → Prop)
    (hG : ∀ c, Good c → AgreeAt kg₁ kg₂ enc₁ enc₂ dec₁ dec₂ c) :
    ENNReal.absDiff (𝒟[(ofFns kg₁ enc₁ dec₁).toScheme.correctnessExperiment] {false})
      (𝒟[(ofFns kg₂ enc₂ dec₂).toScheme.correctnessExperiment] {false})
      ≤ Pr{let c ← $ᵗ Coins}[¬ Good c] := by
  refine (measure_absDiff_apply_le_measureETVDist _ _ (measurableSet_singleton _)).trans ?_
  rw [corr_eq, corr_eq]
  simp only [KEM.toScheme, bind_assoc, pure_bind]
  refine (etv_bind_le _ _ _ Good 0 fun c hc => ?_).trans (by rw [add_zero])
  obtain ⟨he, hd⟩ := (hG c hc).scheme
  rw [(hG c hc).keygen, corrRest_congr _ _ _ he hd, measureETVDist_self]

end Transfer

/-! ## The core KEM of a byte-level KEM -/

section Core

open KemSpec

/-- `D` returns a key pair of the lengths `sz.ek` and `sz.dk` from coins of length `sz.keyCoins`,
an `ss`-byte secret and a ciphertext of length `sz.ct` from a key and coins of the lengths in
`sz`, and an `ss`-byte secret from a decapsulation key and a ciphertext of the lengths in `sz`. -/
structure Lengths (sz : KemSizes) (ss : Nat) (D : DetKEM) : Prop where
  keyGen : ∀ c, c.size = sz.keyCoins → (D.keyGen c).1.size = sz.ek ∧ (D.keyGen c).2.size = sz.dk
  encaps : ∀ ek c, ek.size = sz.ek → c.size = sz.encCoins →
    (D.encaps ek c).1.size = ss ∧ (D.encaps ek c).2.size = sz.ct
  decaps : ∀ dk ct, dk.size = sz.dk → ct.size = sz.ct → (D.decaps dk ct).size = ss

/-- The core KEM of `D` over byte strings of the lengths in `sz`, with `ss`-byte shared secrets.
Its coins are a pair: key generation reads the first, encapsulation the second. -/
@[reducible] def core (D : DetKEM) (sz : KemSizes) (ss : Nat) (h : Lengths sz ss D) : KEM :=
  ofFns (Coins := BytesN sz.keyCoins × BytesN sz.encCoins)
    (fun c => (⟨(D.keyGen c.1.1).1, (h.keyGen c.1.1 c.1.2).1⟩,
      ⟨(D.keyGen c.1.1).2, (h.keyGen c.1.1 c.1.2).2⟩))
    (fun (pk : BytesN sz.ek) c => (⟨(D.encaps pk.1 c.2.1).1, (h.encaps pk.1 c.2.1 pk.2 c.2.2).1⟩,
      (⟨(D.encaps pk.1 c.2.1).2, (h.encaps pk.1 c.2.1 pk.2 c.2.2).2⟩ : BytesN sz.ct)))
    (fun (sk : BytesN sz.dk) (ct : BytesN sz.ct) =>
      (⟨D.decaps sk.1 ct.1, h.decaps sk.1 ct.1 sk.2 ct.2⟩ : BytesN ss))

/-- Every key pair `spec` generates from coins in `D` keeps every encapsulation and
decapsulation of the right lengths under it in `D`. -/
def Closed (sz : KemSizes) (D : Domain) (spec : DetKEM) : Prop :=
  ∀ c, c.size = sz.keyCoins → D.keyGen c →
    (∀ e, e.size = sz.encCoins → D.encaps (spec.keyGen c).1 e) ∧
      ∀ ct, ct.size = sz.ct → D.decaps (spec.keyGen c).2 ct

/-- The probability that uniform key-generation coins fall outside the domain `D`. -/
noncomputable def epsDom (sz : KemSizes) (D : Domain) : ℝ≥0∞ :=
  Pr{let c ← $ᵗ BytesN sz.keyCoins}[¬ D.keyGen c.1]

/-- Drawing the encapsulation coins along with the key-generation coins does not change the
probability of an event of the key-generation coins. -/
theorem prEvent_fst {α β : Type} [SampleableType α] [SampleableType β] (p : α → Prop) :
    Pr{let c ← $ᵗ (α × β)}[p c.1] = Pr{let a ← $ᵗ α}[p a] := by
  let : MeasurableSpace α := ⊤
  rw [SampleableType.prEvent_uniformSample_prod, map_eq_bind_pure_comp]
  simp only [prEvent_norm]
  rw [prEvent_bind_of_discrete]
  calc _ = ∫⁻ a, prEvent (pure (p a) : ProbComp Prop) ∂𝒟[$ᵗ α] :=
        lintegral_congr fun a => by
          rw [map_eq_bind_pure_comp]; exact OracleComp.prEvent_bind_const _ _
    _ = prEvent ($ᵗ α >>= fun a => (pure (p a) : ProbComp Prop)) :=
        (prEvent_bind_of_discrete _ _).symm
    _ = _ := by simp only [prEvent_norm]

/-- An IND-CCA adversary against one core KEM as an adversary against another of the same
lengths: `castInd` with the byte-string types named, so that checking the types does not compare
the two KEMs' functions. -/
noncomputable abbrev coreInd {impl spec : DetKEM} {sz : KemSizes} {ss : Nat}
    {hi : Lengths sz ss impl} {hs : Lengths sz ss spec} (A : (core impl sz ss hi).toScheme.IND_CCA_Adversary) :
    (core spec sz ss hs).toScheme.IND_CCA_Adversary :=
  castInd (SS := BytesN ss) (PK := BytesN sz.ek) (SK := BytesN sz.dk) (CT := BytesN sz.ct) A

/-- An ANO-CCA adversary against one core KEM as an adversary against another of the same
lengths, as `coreInd`. -/
noncomputable abbrev coreAno {impl spec : DetKEM} {sz : KemSizes} {ss : Nat}
    {hi : Lengths sz ss impl} {hs : Lengths sz ss spec} (A : (core impl sz ss hi).toScheme.ANO_CCA_Adversary) :
    (core spec sz ss hs).toScheme.ANO_CCA_Adversary :=
  castAno (SS := BytesN ss) (PK := BytesN sz.ek) (SK := BytesN sz.dk) (CT := BytesN sz.ct) A

variable (impl spec : DetKEM) (sz : KemSizes) (ss : Nat) (D : Domain)
  (hi : Lengths sz ss impl) (hs : Lengths sz ss spec)

/-- A program that refines `spec` on a domain closed under its key generation agrees with it,
as core KEMs, at every pair of coins whose key-generation part is in the domain. -/
theorem agreeAt_of_refines (hR : RefinesOn sz D impl spec) (hC : Closed sz D spec)
    (c : BytesN sz.keyCoins × BytesN sz.encCoins) (hc : D.keyGen c.1.1) :
    AgreeAt (core impl sz ss hi).keygen (core spec sz ss hs).keygen (core impl sz ss hi).encaps
      (core spec sz ss hs).encaps (core impl sz ss hi).decaps (core spec sz ss hs).decaps c := by
  have hk : impl.keyGen c.1.1 = spec.keyGen c.1.1 := hR.keyGen _ c.1.2 hc
  obtain ⟨hcE, hcD⟩ := hC c.1.1 c.1.2 hc
  refine ⟨?_, fun e => ?_, fun ct => ?_⟩
  · exact Prod.ext (Subtype.ext (congrArg Prod.fst hk)) (Subtype.ext (congrArg Prod.snd hk))
  · have h := hR.encaps (impl.keyGen c.1.1).1 e.2.1 (hi.keyGen _ c.1.2).1 e.2.2
      (by rw [hk]; exact hcE _ e.2.2)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · exact Subtype.ext (hR.decaps (impl.keyGen c.1.1).2 ct.1 (hi.keyGen _ c.1.2).2 ct.2
      (by rw [hk]; exact hcD _ ct.2))

/-- **IND-CCA, program and specification.** For every adversary, the program's and the
specification's IND-CCA advantages differ by at most `2 * epsDom sz D`. -/
theorem refines_ind (hR : RefinesOn sz D impl spec) (hC : Closed sz D spec)
    (A : (core impl sz ss hi).toScheme.IND_CCA_Adversary) :
    ENNReal.absDiff ((core impl sz ss hi).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp A)
      ((core spec sz ss hs).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (coreInd A))
      ≤ 2 * epsDom sz D := by
  rw [epsDom, ← prEvent_fst (β := BytesN sz.encCoins)]
  exact ind_transfer _ _ _ _ _ _ (fun c : BytesN sz.keyCoins × BytesN sz.encCoins => D.keyGen c.1.1)
    (agreeAt_of_refines impl spec sz ss D hi hs hR hC) A

/-- The program's IND-CCA advantage is at most the specification's plus `2 * epsDom sz D`. -/
theorem refines_ind_le (hR : RefinesOn sz D impl spec) (hC : Closed sz D spec)
    (A : (core impl sz ss hi).toScheme.IND_CCA_Adversary) :
    (core impl sz ss hi).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp A
      ≤ (core spec sz ss hs).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (coreInd A)
        + 2 * epsDom sz D :=
  (ENNReal.absDiff_le_iff.1 (refines_ind impl spec sz ss D hi hs hR hC A)).1

/-- **ANO-CCA, program and specification.** For every adversary, the program's and the
specification's ANO-CCA advantages differ by at most `4 * epsDom sz D`. -/
theorem refines_ano (hR : RefinesOn sz D impl spec) (hC : Closed sz D spec)
    (A : (core impl sz ss hi).toScheme.ANO_CCA_Adversary) :
    ENNReal.absDiff ((core impl sz ss hi).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp A)
      ((core spec sz ss hs).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (coreAno A))
      ≤ 4 * epsDom sz D := by
  rw [epsDom, ← prEvent_fst (β := BytesN sz.encCoins)]
  exact ano_transfer _ _ _ _ _ _ (fun c : BytesN sz.keyCoins × BytesN sz.encCoins => D.keyGen c.1.1)
    (agreeAt_of_refines impl spec sz ss D hi hs hR hC) A

/-- The program's ANO-CCA advantage is at most the specification's plus `4 * epsDom sz D`. -/
theorem refines_ano_le (hR : RefinesOn sz D impl spec) (hC : Closed sz D spec)
    (A : (core impl sz ss hi).toScheme.ANO_CCA_Adversary) :
    (core impl sz ss hi).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp A
      ≤ (core spec sz ss hs).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (coreAno A)
        + 4 * epsDom sz D :=
  (ENNReal.absDiff_le_iff.1 (refines_ano impl spec sz ss D hi hs hR hC A)).1

/-- **Correctness error, program and specification.** The probabilities that VCVio's
correctness experiment outputs `false` for the program and for the specification differ by at
most `epsDom sz D`. -/
theorem refines_corr (hR : RefinesOn sz D impl spec) (hC : Closed sz D spec) :
    ENNReal.absDiff (𝒟[(core impl sz ss hi).toScheme.correctnessExperiment] {false})
      (𝒟[(core spec sz ss hs).toScheme.correctnessExperiment] {false}) ≤ epsDom sz D := by
  rw [epsDom, ← prEvent_fst (β := BytesN sz.encCoins)]
  exact corr_transfer _ _ _ _ _ _
    (fun c : BytesN sz.keyCoins × BytesN sz.encCoins => D.keyGen c.1.1)
    (agreeAt_of_refines impl spec sz ss D hi hs hR hC)

end Core

end Link

end PQSAP
