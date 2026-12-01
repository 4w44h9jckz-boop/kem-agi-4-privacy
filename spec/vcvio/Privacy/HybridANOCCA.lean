/-
Privacy/HybridANOCCA.lean -- key-revealing ANO-CCA from IND-CCA and ciphertext-only anonymity,
for any KEM, and for the hybrid of `HybridINDCCA.lean`.

VCVio's `ANO_CCA_Game` is key-revealing: the adversary gets the challenge ciphertext and the
encapsulated key, with decapsulation oracles for both keys. Its ciphertext-only form
(`wanoAdvantage`) gives a uniform key instead, so only the ciphertext can depend on the hidden
bit.

PROVED, for every KEM over `ProbComp` (`ano_of_ind_wano`):

  ANO-CCA(A) ≤ IND-CCA(redANO true A) + wanoAdvantage A + IND-CCA(redANO false A).

`redANO b` is an IND-CCA adversary written as a VCVio program: its challenge key plays the
anonymity game's key `b`, and it generates the other key pair itself. The proof is four exact
hops: with the real key and with a uniform key, for each `b`, the anonymity experiment is
`redANO b`'s IND-CCA experiment. Two triangle inequalities finish it.

PROVED, for the hybrid (`hybrid_anocca_of_first`): each IND-CCA term above is bounded by
`hybrid_indcca_of_first`, so the hybrid's ANO-CCA reduces to its first half's IND-CCA, the
combiner's PRF assumption, and the hybrid's own ciphertext-only anonymity.

NOT PROVED HERE: the hybrid's ciphertext-only anonymity from its halves' (Bao and Pan's
structure). Switching the first half's ciphertext from one key to the other needs a reduction
against the first half's anonymity that still answers the hybrid's decapsulation queries
`(c₁*, c₂')` under both keys. Under the challenge key that is `F` of the encapsulated secret.
Under the other key it is `F` of the first half's decapsulation of `c₁*` under a key that did not
encapsulate it, which the anonymity game hides from the reduction. Bao and Pan handle both with
the combiner as a random oracle. In the standard model the second needs an extra property of the
first half, that such a wrong-key decapsulation is pseudorandom (ML-KEM's implicit rejection
gives it under a PRF assumption on its rejection hash). Without decapsulation queries, the
passive case is a two-step hybrid argument; X25519's half of it costs nothing
(`dhKEM_ano_experiment_ciphertextOnly`).
-/
import Privacy.HybridINDCCASecond

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

section Generic

variable {K PK SK C : Type} [DecidableEq C] [SampleableType K]

/-! ## The fixed-bit anonymity experiments -/

/-- VCVio's ANO-CCA game with the hidden bit fixed to `b`. With `real`, the adversary gets the
encapsulated key, as in VCVio's key-revealing game; otherwise a uniform key, independent of the
challenge, so that only the ciphertext can depend on `b` (ciphertext-only anonymity). -/
noncomputable def anoExp (kem : KEMScheme ProbComp K PK SK C) (A : kem.ANO_CCA_Adversary)
    (real b : Bool) : ProbComp Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2) (A.preChallenge kp0.1 kp1.1)
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let kRand ← $ᵗ K
  simulateQ (kem.ANO_CCA_postChallengeImpl kp0.2 kp1.2 e.1)
    (A.postChallenge st e.1 (if real then e.2 else kRand))

/-- The ANO-CCA game after its first phase, given the hidden bit. -/
noncomputable def anoBody (kem : KEMScheme ProbComp K PK SK C) (A : kem.ANO_CCA_Adversary)
    (kp0 kp1 : PK × SK) (st : A.State) (b : Bool) : ProbComp Bool := do
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let b' ← simulateQ (kem.ANO_CCA_postChallengeImpl kp0.2 kp1.2 e.1)
    (A.postChallenge st e.1 e.2)
  return (b == b')

/-- Ciphertext-only ANO-CCA: the distance between the two experiments in which the adversary
gets a uniform key, so that only the challenge ciphertext depends on the hidden bit. -/
noncomputable def wanoAdvantage (kem : KEMScheme ProbComp K PK SK C)
    (A : kem.ANO_CCA_Adversary) : ℝ≥0∞ :=
  𝒟[anoExp kem A false true].boolDist 𝒟[anoExp kem A false false]

/-- VCVio's ANO-CCA advantage is the distance between the two fixed-bit experiments with the real
key. -/
theorem ano_advantage_eq (kem : KEMScheme ProbComp K PK SK C) (A : kem.ANO_CCA_Adversary) :
    kem.ANO_CCA_Advantage ProbCompRuntime.probComp A
      = 𝒟[anoExp kem A true true].boolDist 𝒟[anoExp kem A true false] := by
  unfold KEMScheme.ANO_CCA_Advantage
  rw [ProbCompRuntime.probComp_evalDist]
  have hgame : KEMScheme.ANO_CCA_Game ProbCompRuntime.probComp A
      = kem.keygen >>= fun x0 => kem.keygen >>= fun x1 =>
          simulateQ (kem.ANO_CCA_preChallengeImpl x0.2 x1.2) (A.preChallenge x0.1 x1.1)
            >>= fun st => $ᵗ Bool >>= fun b => anoBody kem A x0 x1 st b := rfl
  have hreal : ∀ b, 𝒟[anoExp kem A true b] = 𝒟[do
      let kp0 ← kem.keygen
      let kp1 ← kem.keygen
      let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2) (A.preChallenge kp0.1 kp1.1)
      let e ← kem.encaps (if b then kp1.1 else kp0.1)
      simulateQ (kem.ANO_CCA_postChallengeImpl kp0.2 kp1.2 e.1) (A.postChallenge st e.1 e.2)] := by
    intro b
    unfold anoExp
    refine evalDist_bind_congr_of_support _ _ _ fun kp0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kp1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
    simp
  have hswap : 𝒟[KEMScheme.ANO_CCA_Game ProbCompRuntime.probComp A]
      = 𝒟[do
          let b ← $ᵗ Bool
          let z ← if b then (do
              let kp0 ← kem.keygen
              let kp1 ← kem.keygen
              let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2)
                (A.preChallenge kp0.1 kp1.1)
              let e ← kem.encaps kp1.1
              simulateQ (kem.ANO_CCA_postChallengeImpl kp0.2 kp1.2 e.1)
                (A.postChallenge st e.1 e.2))
            else (do
              let kp0 ← kem.keygen
              let kp1 ← kem.keygen
              let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2)
                (A.preChallenge kp0.1 kp1.1)
              let e ← kem.encaps kp0.1
              simulateQ (kem.ANO_CCA_postChallengeImpl kp0.2 kp1.2 e.1)
                (A.postChallenge st e.1 e.2))
          pure (b == z)] := by
    rw [hgame]
    calc _ = 𝒟[kem.keygen >>= fun x0 => kem.keygen >>= fun x1 => $ᵗ Bool >>= fun b =>
              simulateQ (kem.ANO_CCA_preChallengeImpl x0.2 x1.2) (A.preChallenge x0.1 x1.1)
                >>= fun st => anoBody kem A x0 x1 st b] :=
          evalDist_bind_congr_of_support _ _ _ fun x0 _ => evalDist_bind_congr_of_support _ _ _
            fun x1 _ => evalDist_bind_bind_swap_of_uniform _ _ _
      _ = 𝒟[kem.keygen >>= fun x0 => $ᵗ Bool >>= fun b => kem.keygen >>= fun x1 =>
              simulateQ (kem.ANO_CCA_preChallengeImpl x0.2 x1.2) (A.preChallenge x0.1 x1.1)
                >>= fun st => anoBody kem A x0 x1 st b] :=
          evalDist_bind_congr_of_support _ _ _ fun x0 _ => evalDist_bind_bind_swap_of_uniform _ _ _
      _ = 𝒟[$ᵗ Bool >>= fun b => kem.keygen >>= fun x0 => kem.keygen >>= fun x1 =>
              simulateQ (kem.ANO_CCA_preChallengeImpl x0.2 x1.2) (A.preChallenge x0.1 x1.1)
                >>= fun st => anoBody kem A x0 x1 st b] :=
          evalDist_bind_bind_swap_of_uniform _ _ _
      _ = _ := by
          congr 1
          refine bind_congr fun b => ?_
          cases b <;> simp [anoBody]
  rw [hswap, evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (by simp) (by simp), hreal, hreal]
  rfl

/-- In the real experiment the uniform key is never used, so it can be left out. -/
theorem anoExp_true (kem : KEMScheme ProbComp K PK SK C) (A : kem.ANO_CCA_Adversary) (b : Bool) :
    𝒟[anoExp kem A true b] = 𝒟[do
      let kp0 ← kem.keygen
      let kp1 ← kem.keygen
      let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2) (A.preChallenge kp0.1 kp1.1)
      let e ← kem.encaps (if b then kp1.1 else kp0.1)
      simulateQ (kem.ANO_CCA_postChallengeImpl kp0.2 kp1.2 e.1) (A.postChallenge st e.1 e.2)] := by
  unfold anoExp
  refine evalDist_bind_congr_of_support _ _ _ fun kp0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kp1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
  simp

/-! ## The reduction to IND-CCA -/

/-- The anonymity adversary's decapsulation oracle before the challenge, answered by an IND-CCA
adversary whose challenge key plays key `b`: queries for key `b` go to its own oracle, and those
for the other key it decapsulates with the key pair it generated, `skOther`. -/
def anoPreImpl (kem : KEMScheme ProbComp K PK SK C) (b : Bool) (skOther : SK) :
    QueryImpl kem.ANO_CCA_oracleSpec (OracleComp kem.IND_CCA_oracleSpec) :=
  QueryImpl.add (fun n => (query (spec := unifSpec + (C →ₒ Option K)) (.inl n) :
      OracleComp (unifSpec + (C →ₒ Option K)) _))
    fun bc => if bc.1 = b then
        (query (spec := unifSpec + (C →ₒ Option K)) (.inr bc.2) :
          OracleComp (unifSpec + (C →ₒ Option K)) _)
      else (liftM (kem.decaps skOther bc.2) : OracleComp (unifSpec + (C →ₒ Option K)) _)

/-- After the challenge: queries for key `b` go to the IND-CCA oracle, which refuses the
challenge itself; for the other key, the challenge is refused and every other ciphertext
decapsulated with `skOther`. -/
def anoPostImpl (kem : KEMScheme ProbComp K PK SK C) (b : Bool) (skOther : SK) (cStar : C) :
    QueryImpl kem.ANO_CCA_oracleSpec (OracleComp kem.IND_CCA_oracleSpec) :=
  QueryImpl.add (fun n => (query (spec := unifSpec + (C →ₒ Option K)) (.inl n) :
      OracleComp (unifSpec + (C →ₒ Option K)) _))
    fun bc => if bc.1 = b then
        (query (spec := unifSpec + (C →ₒ Option K)) (.inr bc.2) :
          OracleComp (unifSpec + (C →ₒ Option K)) _)
      else if bc.2 = cStar then pure none
      else (liftM (kem.decaps skOther bc.2) : OracleComp (unifSpec + (C →ₒ Option K)) _)

/-- The reduction from anonymity to IND-CCA for the hidden bit `b`: its IND-CCA challenge key is
the anonymity game's key `b`, and it generates the other key pair itself. It passes its
challenge, ciphertext and key, to the anonymity adversary. -/
noncomputable def redANO (kem : KEMScheme ProbComp K PK SK C) (b : Bool)
    (A : kem.ANO_CCA_Adversary) : kem.IND_CCA_Adversary where
  State := A.State × (PK × SK)
  preChallenge pk := do
    let kpo ← (liftM kem.keygen : OracleComp (unifSpec + (C →ₒ Option K)) (PK × SK))
    let st ← simulateQ (anoPreImpl kem b kpo.2)
      (A.preChallenge (if b then kpo.1 else pk) (if b then pk else kpo.1))
    return (st, kpo)
  postChallenge s c k := simulateQ (anoPostImpl kem b s.2.2 c) (A.postChallenge s.1 c k)

omit [DecidableEq C] [SampleableType K] in
/-- The reduction's pre-challenge oracle, run under the IND-CCA game's, is the anonymity game's,
with the challenge key in position `b` and the reduction's own key in the other. -/
theorem anoPre_compose (kem : KEMScheme ProbComp K PK SK C) (b : Bool) (sk skOther : SK)
    {α : Type} (oa : OracleComp kem.ANO_CCA_oracleSpec α) :
    simulateQ (kem.IND_CCA_preChallengeImpl sk) (simulateQ (anoPreImpl kem b skOther) oa)
      = simulateQ (kem.ANO_CCA_preChallengeImpl (if b then skOther else sk)
          (if b then sk else skOther)) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | ⟨j, c⟩)
  · dsimp only [anoPreImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [anoPreImpl, QueryImpl.add]
    by_cases hj : j = b
    · subst hj
      simp only [↓reduceIte]
      erw [simulateQ_spec_query]
      cases j <;> rfl
    · simp only [hj, ↓reduceIte]
      erw [simulateQ_pre_liftM]
      cases j <;> cases b <;> first | exact absurd rfl hj | rfl

omit [SampleableType K] in
/-- The same after the challenge. -/
theorem anoPost_compose (kem : KEMScheme ProbComp K PK SK C) (b : Bool) (sk skOther : SK)
    (cStar : C) {α : Type} (oa : OracleComp kem.ANO_CCA_oracleSpec α) :
    simulateQ (kem.IND_CCA_postChallengeImpl sk cStar)
        (simulateQ (anoPostImpl kem b skOther cStar) oa)
      = simulateQ (kem.ANO_CCA_postChallengeImpl (if b then skOther else sk)
          (if b then sk else skOther) cStar) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | ⟨j, c⟩)
  · dsimp only [anoPostImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [anoPostImpl, QueryImpl.add]
    by_cases hj : j = b
    · subst hj
      simp only [↓reduceIte]
      erw [simulateQ_spec_query]
      cases j <;> rfl
    · simp only [hj, ↓reduceIte]
      dsimp only [KEMScheme.ANO_CCA_postChallengeImpl, QueryImpl.add]
      by_cases hc : c = cStar
      · simp only [hc, ↓reduceIte]
        erw [simulateQ_pure]
        rfl
      · simp only [hc, ↓reduceIte]
        erw [simulateQ_post_liftM]
        cases j <;> cases b <;> first | exact absurd rfl hj | rfl

omit [SampleableType K] in
/-- The reduction's first phase under the IND-CCA game's oracle: it draws the other key pair and
plays the anonymity game's first phase. -/
theorem redANO_pre_bind (kem : KEMScheme ProbComp K PK SK C) (b : Bool)
    (A : kem.ANO_CCA_Adversary) (sk : SK) (pk : PK) {β : Type}
    (f : (redANO kem b A).State → ProbComp β) :
    (simulateQ (kem.IND_CCA_preChallengeImpl sk) ((redANO kem b A).preChallenge pk) >>= f)
      = (do
        let kpo ← kem.keygen
        let st ← simulateQ (kem.ANO_CCA_preChallengeImpl (if b then kpo.2 else sk)
            (if b then sk else kpo.2)) (A.preChallenge (if b then kpo.1 else pk) (if b then pk else kpo.1))
        f (st, kpo)) := by
  have h : simulateQ (kem.IND_CCA_preChallengeImpl sk) ((redANO kem b A).preChallenge pk)
      = (do
        let kpo ← kem.keygen
        let st ← simulateQ (kem.ANO_CCA_preChallengeImpl (if b then kpo.2 else sk)
            (if b then sk else kpo.2)) (A.preChallenge (if b then kpo.1 else pk) (if b then pk else kpo.1))
        pure ((st, kpo) : (redANO kem b A).State)) := by
    erw [simulateQ_bind, simulateQ_pre_liftM]
    refine bind_congr fun kpo => ?_
    erw [simulateQ_bind, anoPre_compose]
    refine bind_congr fun st => ?_
    erw [simulateQ_pure]
  rw [h]
  simp only [bind_assoc]
  rfl

omit [SampleableType K] in
/-- The reduction's second phase under the IND-CCA game's oracle. -/
theorem redANO_post (kem : KEMScheme ProbComp K PK SK C) (b : Bool) (A : kem.ANO_CCA_Adversary)
    (sk : SK) (s : (redANO kem b A).State) (c : C) (k : K) :
    simulateQ (kem.IND_CCA_postChallengeImpl sk c) ((redANO kem b A).postChallenge s c k)
      = simulateQ (kem.ANO_CCA_postChallengeImpl (if b then s.2.2 else sk)
          (if b then sk else s.2.2) c) (A.postChallenge s.1 c k) :=
  anoPost_compose kem b sk s.2.2 c _

/-! ## The hops -/

/-- With the real key, the anonymity experiment for the bit `b` is the IND-CCA real experiment
against `redANO b`. -/
theorem hopANO_real (kem : KEMScheme ProbComp K PK SK C) (A : kem.ANO_CCA_Adversary) (b : Bool) :
    𝒟[anoExp kem A true b] = 𝒟[indccaExp kem (redANO kem b A) true] := by
  rw [anoExp_true, indccaExp_true]
  simp only [redANO_pre_bind, redANO_post]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    exact (evalDist_bind_bind_swap_of_uniform _ _ _).symm

/-- With a uniform key, the anonymity experiment for the bit `b` is the IND-CCA random
experiment against `redANO b`. -/
theorem hopANO_rand (kem : KEMScheme ProbComp K PK SK C) (A : kem.ANO_CCA_Adversary) (b : Bool) :
    𝒟[anoExp kem A false b] = 𝒟[indccaExp kem (redANO kem b A) false] := by
  unfold anoExp indccaExp
  simp only [redANO_pre_bind, redANO_post, Bool.false_eq_true, ↓reduceIte]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    exact (evalDist_bind_bind_swap_of_uniform _ _ _).symm

/-- **Key-revealing ANO-CCA from IND-CCA and ciphertext-only anonymity.** For every KEM and every
anonymity adversary `A`, VCVio's ANO-CCA advantage is at most the KEM's IND-CCA advantage
against `redANO true A` and `redANO false A`, plus the ciphertext-only anonymity advantage of
`A` itself. -/
theorem ano_of_ind_wano (kem : KEMScheme ProbComp K PK SK C) (A : kem.ANO_CCA_Adversary) :
    kem.ANO_CCA_Advantage ProbCompRuntime.probComp A
      ≤ kem.IND_CCA_Advantage ProbCompRuntime.probComp (redANO kem true A)
        + wanoAdvantage kem A
        + kem.IND_CCA_Advantage ProbCompRuntime.probComp (redANO kem false A) := by
  rw [ano_advantage_eq, indcca_advantage_eq, indcca_advantage_eq]
  unfold wanoAdvantage
  rw [← hopANO_real kem A true, ← hopANO_rand kem A true, ← hopANO_real kem A false,
    ← hopANO_rand kem A false]
  set eT := 𝒟[anoExp kem A true true]
  set eF := 𝒟[anoExp kem A true false]
  set rT := 𝒟[anoExp kem A false true]
  set rF := 𝒟[anoExp kem A false false]
  calc eT.boolDist eF ≤ eT.boolDist rT + rT.boolDist eF := Measure.boolDist_triangle eT rT eF
    _ ≤ eT.boolDist rT + (rT.boolDist rF + rF.boolDist eF) := by
        gcongr
        exact Measure.boolDist_triangle rT rF eF
    _ = eT.boolDist rT + rT.boolDist rF + eF.boolDist rF := by
        rw [Measure.boolDist_comm rF eF, add_assoc]

end Generic

/-! ## The hybrid -/

section Hybrid

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins] [SampleableType K₁.SS]
  [DecidableEq K₁.CT] [DecidableEq K₂.CT] [DecidableEq K₂.SS] [DecidableEq K₂.PK]
  {Key : Type} [SampleableType Key] (F : K₁.SS → K₂.SS × K₂.CT × K₂.PK → Key)

/-- **The hybrid's key-revealing ANO-CCA, from its first half's IND-CCA.** With
`hybrid_indcca_of_first` for both of `ano_of_ind_wano`'s IND-CCA terms, the hybrid's ANO-CCA
advantage is at most the first half's IND-CCA and the combiner's PRF advantage against named
reductions, twice, plus the hybrid's ciphertext-only anonymity. -/
theorem hybrid_anocca_of_first (hK₁ : K₁.Correct) (A : (hybridKEM K₁ K₂ F).ANO_CCA_Adversary) :
    (hybridKEM K₁ K₂ F).ANO_CCA_Advantage ProbCompRuntime.probComp A
      ≤ (K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (redFirst K₁ K₂ F true (redANO (hybridKEM K₁ K₂ F) true A))
          + prfAdvantage F (redPRF K₁ K₂ F (redANO (hybridKEM K₁ K₂ F) true A))
          + K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (redFirst K₁ K₂ F false (redANO (hybridKEM K₁ K₂ F) true A)))
        + wanoAdvantage (hybridKEM K₁ K₂ F) A
        + (K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (redFirst K₁ K₂ F true (redANO (hybridKEM K₁ K₂ F) false A))
          + prfAdvantage F (redPRF K₁ K₂ F (redANO (hybridKEM K₁ K₂ F) false A))
          + K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (redFirst K₁ K₂ F false (redANO (hybridKEM K₁ K₂ F) false A))) := by
  refine (ano_of_ind_wano (hybridKEM K₁ K₂ F) A).trans ?_
  gcongr
  · exact hybrid_indcca_of_first K₁ K₂ F hK₁ _
  · exact hybrid_indcca_of_first K₁ K₂ F hK₁ _

end Hybrid

end PQSAP
