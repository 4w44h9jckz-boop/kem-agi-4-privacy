/-
Privacy/AnoROM.lean -- key-revealing ANO-CCA from IND-CCA and ciphertext-only anonymity, for a
KEM whose algorithms query a random oracle, as `xwingRO`'s do.

`HybridANOCCA.lean` proves this for KEMs over `ProbComp`. Here the KEM's algorithms are programs
over `unifSpec + (D →ₒ R)`, and the games run under `ProbCompRuntime.rom`, VCVio's lazily sampled
random oracle.

PROVED, for every such KEM whose key generation makes no oracle query (`ano_of_ind_wanoR`):

  ANO-CCA(A) ≤ IND-CCA(redANOR true A) + wanoAdvantageR A + IND-CCA(redANOR false A).

`redANOR b` generates the other key pair itself and answers the other key's decapsulation queries
by running decapsulation, oracle queries included, against the game's own oracle. The proof is
the four exact hops of `HybridANOCCA.lean`, in the random oracle model (`hopR`).

PROVED, for removing an oracle query whose answer is never used (`evalDist_ro_dummy`): querying
the lazily sampled oracle at a point and then running any program from the new cache has the
distribution of running it from the old one.
-/
import Privacy.HybridANOCCA
import VCVio.OracleComp.QueryTracking.RandomOracle.Commute
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace AnoROM

variable {D : Type} [DecidableEq D] {R : Type} [SampleableType R]

/-- A query to the lazy random oracle whose answer is never used changes nothing. -/
theorem evalDist_ro_dummy {α : Type} [MeasurableSpace α] (t : D)
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (s : (D →ₒ R).QueryCache) :
    𝒟[((D →ₒ R).randomOracle t).run s >>= fun z => (simulateQ (D →ₒ R).romImpl oa).run' z.2]
      = 𝒟[(simulateQ (D →ₒ R).romImpl oa).run' s] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp [StateT.run'_eq]
  | query_bind q k ih =>
    have ih' : ∀ u s', 𝒟[((D →ₒ R).randomOracle t).run s' >>= fun z =>
        Prod.fst <$> (simulateQ (D →ₒ R).romImpl (k u)).run z.2]
          = 𝒟[Prod.fst <$> (simulateQ (D →ₒ R).romImpl (k u)).run s'] := fun u s' => by
      simpa only [StateT.run'_eq] using ih u s'
    rcases q with n | t'
    · have h : ∀ s', ((D →ₒ R).romImpl (Sum.inl n)).run s'
          = (fun u => (u, s')) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) :=
        fun s' => roSim.run_apply_inl _ _ s'
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, h,
        bind_map_left, map_bind]
      rw [evalDist_bind_bind_swap_of_uniform]
      exact evalDist_bind_congr_of_support _ _ _ fun u _ => ih' u s
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
        OracleSpec.romImpl_apply_inr, map_bind]
      exact (randomOracle.evalDist_run_bind_run_swap t t' s
        (fun _ y c => Prod.fst <$> (simulateQ (D →ₒ R).romImpl (k y)).run c)).trans
        (evalDist_bind_congr_of_support _ _ _ fun y _ => ih' y.1 y.2)

/-! ## Running in the random oracle model -/

section Run

/-- A lifted coin flip at the start runs as the coin flip. -/
theorem run'_liftM_bind {γ β : Type} (p : ProbComp γ)
    (f : γ → OracleComp (unifSpec + (D →ₒ R)) β) (s : (D →ₒ R).QueryCache) :
    (simulateQ (D →ₒ R).romImpl ((liftM p : OracleComp (unifSpec + (D →ₒ R)) γ) >>= f)).run' s
      = p >>= fun c => (simulateQ (D →ₒ R).romImpl (f c)).run' s := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, map_bind]

/-- A lifted coin flip after a computation in the random oracle model can be drawn first. -/
theorem evalDist_run'_bind_liftM_swap {α γ β : Type} [MeasurableSpace β]
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) (p : ProbComp γ)
    (f : α → γ → OracleComp (unifSpec + (D →ₒ R)) β) (s : (D →ₒ R).QueryCache) :
    𝒟[(simulateQ (D →ₒ R).romImpl (oa >>= fun a =>
        (liftM p : OracleComp (unifSpec + (D →ₒ R)) γ) >>= fun c => f a c)).run' s]
      = 𝒟[p >>= fun c => (simulateQ (D →ₒ R).romImpl (oa >>= fun a => f a c)).run' s] := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, map_bind]
  exact evalDist_bind_bind_swap_of_uniform _ _ _

/-- A final `pure` runs as a map. -/
theorem run'_bind_pure {α β : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) (f : α → β)
    (s : (D →ₒ R).QueryCache) :
    (simulateQ (D →ₒ R).romImpl (oa >>= fun a => pure (f a))).run' s
      = f <$> (simulateQ (D →ₒ R).romImpl oa).run' s := by
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
    map_bind, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  rfl

/-- The single-bit game of a random oracle model experiment: if a computation draws a uniform
bit after a first phase and returns whether a guess matches it, its Boolean bias is the
distance between the two runs with the bit fixed. -/
theorem boolBias_coin {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α)
    (rest : α → Bool → OracleComp (unifSpec + (D →ₒ R)) Bool) :
    ((ProbCompRuntime.rom (D →ₒ R)).evalDist (oa >>= fun a =>
        (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool) >>= fun b =>
          rest a b >>= fun b' => pure (b == b'))).boolBias
      = ((ProbCompRuntime.rom (D →ₒ R)).evalDist (oa >>= fun a => rest a true)).boolDist
          ((ProbCompRuntime.rom (D →ₒ R)).evalDist (oa >>= fun a => rest a false)) := by
  simp only [ProbCompRuntime.rom_evalDist]
  rw [evalDist_run'_bind_liftM_swap]
  have h : ∀ b : Bool, (simulateQ (D →ₒ R).romImpl (oa >>= fun a =>
      rest a b >>= fun b' => pure (b == b'))).run' ∅
      = (do
          let z ← if b then (simulateQ (D →ₒ R).romImpl (oa >>= fun a => rest a true)).run' ∅
            else (simulateQ (D →ₒ R).romImpl (oa >>= fun a => rest a false)).run' ∅
          pure (b == z)) := by
    intro b
    have e : (oa >>= fun a => rest a b >>= fun b' => pure (b == b'))
        = (oa >>= fun a => rest a b) >>= fun b' => pure (b == b') := by simp only [bind_assoc]
    rw [e, run'_bind_pure, map_eq_bind_pure_comp]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_def]
  simp only [h]
  rw [evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (by simp) (by simp)]

end Run

/-! ## Key-revealing anonymity from IND-CCA and ciphertext-only anonymity -/

section Generic

variable {K PK SK C : Type} [DecidableEq C] [SampleableType K]
  (kem : KEMScheme (OracleComp (unifSpec + (D →ₒ R))) K PK SK C)

/-- VCVio's ANO-CCA game in the random oracle model with the hidden bit fixed to `b`: with `real`
the adversary gets the encapsulated key, otherwise a uniform one (ciphertext-only anonymity). -/
noncomputable def anoExpR (A : kem.ANO_CCA_Adversary) (real b : Bool) :
    OracleComp (unifSpec + (D →ₒ R)) Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2) (A.preChallenge kp0.1 kp1.1)
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let kRand ← (liftM ($ᵗ K) : OracleComp (unifSpec + (D →ₒ R)) K)
  simulateQ (kem.ANO_CCA_postChallengeImpl kp0.2 kp1.2 e.1)
    (A.postChallenge st e.1 (if real then e.2 else kRand))

/-- VCVio's IND-CCA game in the random oracle model with the hidden bit fixed. -/
noncomputable def indExpR (B : kem.IND_CCA_Adversary) (real : Bool) :
    OracleComp (unifSpec + (D →ₒ R)) Bool := do
  let kp ← kem.keygen
  let st ← simulateQ (kem.IND_CCA_preChallengeImpl kp.2) (B.preChallenge kp.1)
  let e ← kem.encaps kp.1
  let kRand ← (liftM ($ᵗ K) : OracleComp (unifSpec + (D →ₒ R)) K)
  simulateQ (kem.IND_CCA_postChallengeImpl kp.2 e.1)
    (B.postChallenge st e.1 (if real then e.2 else kRand))

/-- Ciphertext-only anonymity in the random oracle model: the distance between the two
experiments in which the adversary gets a uniform key. -/
noncomputable def wanoAdvantageR (A : kem.ANO_CCA_Adversary) : ℝ≥0∞ :=
  ((ProbCompRuntime.rom (D →ₒ R)).evalDist (anoExpR kem A false true)).boolDist
    ((ProbCompRuntime.rom (D →ₒ R)).evalDist (anoExpR kem A false false))

/-- VCVio's IND-CCA advantage in the random oracle model is the distance between the two
fixed-bit experiments. -/
theorem ind_advantage_eqR (B : kem.IND_CCA_Adversary) :
    kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) B
      = ((ProbCompRuntime.rom (D →ₒ R)).evalDist (indExpR kem B true)).boolDist
          ((ProbCompRuntime.rom (D →ₒ R)).evalDist (indExpR kem B false)) := by
  unfold KEMScheme.IND_CCA_Advantage
  have hgame : KEMScheme.IND_CCA_Game (ProbCompRuntime.rom (D →ₒ R)) B
      = (do
          let kp ← kem.keygen
          let st ← simulateQ (kem.IND_CCA_preChallengeImpl kp.2) (B.preChallenge kp.1)
          pure (kp, st)) >>= fun a =>
        (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool) >>= fun b =>
          (do
            let e ← kem.encaps a.1.1
            let kRand ← (liftM ($ᵗ K) : OracleComp (unifSpec + (D →ₒ R)) K)
            simulateQ (kem.IND_CCA_postChallengeImpl a.1.2 e.1)
              (B.postChallenge a.2 e.1 (if b then e.2 else kRand))) >>= fun b' =>
            pure (b == b') := by
    simp only [bind_assoc, pure_bind]
    rfl
  have hexp : ∀ r, indExpR kem B r = (do
          let kp ← kem.keygen
          let st ← simulateQ (kem.IND_CCA_preChallengeImpl kp.2) (B.preChallenge kp.1)
          pure (kp, st)) >>= fun a => (do
            let e ← kem.encaps a.1.1
            let kRand ← (liftM ($ᵗ K) : OracleComp (unifSpec + (D →ₒ R)) K)
            simulateQ (kem.IND_CCA_postChallengeImpl a.1.2 e.1)
              (B.postChallenge a.2 e.1 (if r then e.2 else kRand))) := by
    intro r
    simp only [indExpR, bind_assoc, pure_bind]
  rw [hgame, boolBias_coin, ← hexp, ← hexp]

/-- VCVio's ANO-CCA advantage in the random oracle model is the distance between the two
fixed-bit experiments with the real key. -/
theorem ano_advantage_eqR (A : kem.ANO_CCA_Adversary) :
    kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) A
      = ((ProbCompRuntime.rom (D →ₒ R)).evalDist (anoExpR kem A true true)).boolDist
          ((ProbCompRuntime.rom (D →ₒ R)).evalDist (anoExpR kem A true false)) := by
  unfold KEMScheme.ANO_CCA_Advantage
  have hgame : KEMScheme.ANO_CCA_Game (ProbCompRuntime.rom (D →ₒ R)) A
      = (do
          let kp0 ← kem.keygen
          let kp1 ← kem.keygen
          let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2)
            (A.preChallenge kp0.1 kp1.1)
          pure (kp0, kp1, st)) >>= fun a =>
        (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool) >>= fun b =>
          (do
            let e ← kem.encaps (if b then a.2.1.1 else a.1.1)
            simulateQ (kem.ANO_CCA_postChallengeImpl a.1.2 a.2.1.2 e.1)
              (A.postChallenge a.2.2 e.1 e.2)) >>= fun b' => pure (b == b') := by
    simp only [bind_assoc, pure_bind]
    rfl
  have hexp : ∀ r, (ProbCompRuntime.rom (D →ₒ R)).evalDist (anoExpR kem A true r)
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist ((do
          let kp0 ← kem.keygen
          let kp1 ← kem.keygen
          let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2)
            (A.preChallenge kp0.1 kp1.1)
          pure (kp0, kp1, st)) >>= fun a => (do
            let e ← kem.encaps (if r then a.2.1.1 else a.1.1)
            simulateQ (kem.ANO_CCA_postChallengeImpl a.1.2 a.2.1.2 e.1)
              (A.postChallenge a.2.2 e.1 e.2))) := by
    intro r
    have e1 : anoExpR kem A true r = (do
          let kp0 ← kem.keygen
          let kp1 ← kem.keygen
          let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2)
            (A.preChallenge kp0.1 kp1.1)
          let e ← kem.encaps (if r then kp1.1 else kp0.1)
          pure ((kp0, kp1, st), e)) >>= fun ae =>
        (liftM ($ᵗ K) : OracleComp (unifSpec + (D →ₒ R)) K) >>= fun _ =>
          simulateQ (kem.ANO_CCA_postChallengeImpl ae.1.1.2 ae.1.2.1.2 ae.2.1)
            (A.postChallenge ae.1.2.2 ae.2.1 ae.2.2) := by
      simp only [anoExpR, bind_assoc, pure_bind, ↓reduceIte]
    rw [e1, ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist,
      evalDist_run'_bind_liftM_swap, OracleComp.evalDist_bind_const]
    simp only [bind_assoc, pure_bind]
  rw [hgame, boolBias_coin, ← hexp, ← hexp]

/-! ### The reduction to IND-CCA -/

/-- A computation in the random oracle model, with the decapsulation oracle added on the right. -/
def liftL {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    OracleComp ((unifSpec + (D →ₒ R)) + (C →ₒ Option K)) α :=
  simulateQ (fun t => (query (spec := (unifSpec + (D →ₒ R)) + (C →ₒ Option K)) (.inl t) :
    OracleComp ((unifSpec + (D →ₒ R)) + (C →ₒ Option K)) _)) oa

omit [DecidableEq D] [SampleableType R] [DecidableEq C] [SampleableType K] in
/-- A computation embedded by `liftL` runs as itself under any handler that passes the random
oracle model's oracles through. -/
theorem simulateQ_liftL {α : Type} (impl : QueryImpl (C →ₒ Option K) (OracleComp (unifSpec + (D →ₒ R))))
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    simulateQ ((unifSpec + (D →ₒ R)).passthrough + impl) (liftL (C := C) (K := K) oa) = oa := by
  unfold liftL
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := QueryImpl.id' _) (fun t => ?_) oa,
    simulateQ_id']
  erw [simulateQ_spec_query]
  rfl

/-- The anonymity adversary's oracles before the challenge, answered by an IND-CCA adversary
whose challenge key plays key `b`: the random oracle and coins pass through, queries for key `b`
go to its decapsulation oracle, and those for the other key it decapsulates with `skOther`. -/
def anoPreImplR (b : Bool) (skOther : SK) :
    QueryImpl kem.ANO_CCA_oracleSpec (OracleComp kem.IND_CCA_oracleSpec) :=
  QueryImpl.add (fun t => (query (spec := (unifSpec + (D →ₒ R)) + (C →ₒ Option K)) (.inl t) :
      OracleComp ((unifSpec + (D →ₒ R)) + (C →ₒ Option K)) _))
    fun bc => if bc.1 = b then
        (query (spec := (unifSpec + (D →ₒ R)) + (C →ₒ Option K)) (.inr bc.2) :
          OracleComp ((unifSpec + (D →ₒ R)) + (C →ₒ Option K)) _)
      else liftL (kem.decaps skOther bc.2)

/-- The same after the challenge `cStar`, which is refused under the other key too. -/
def anoPostImplR (b : Bool) (skOther : SK) (cStar : C) :
    QueryImpl kem.ANO_CCA_oracleSpec (OracleComp kem.IND_CCA_oracleSpec) :=
  QueryImpl.add (fun t => (query (spec := (unifSpec + (D →ₒ R)) + (C →ₒ Option K)) (.inl t) :
      OracleComp ((unifSpec + (D →ₒ R)) + (C →ₒ Option K)) _))
    fun bc => if bc.1 = b then
        (query (spec := (unifSpec + (D →ₒ R)) + (C →ₒ Option K)) (.inr bc.2) :
          OracleComp ((unifSpec + (D →ₒ R)) + (C →ₒ Option K)) _)
      else if bc.2 = cStar then pure none
      else liftL (kem.decaps skOther bc.2)

/-- The reduction from anonymity to IND-CCA for the hidden bit `b`, in the random oracle model:
its challenge key is the anonymity game's key `b`, and it generates the other key pair itself. -/
noncomputable def redANOR (b : Bool) (A : kem.ANO_CCA_Adversary) : kem.IND_CCA_Adversary where
  State := A.State × (PK × SK)
  preChallenge pk := do
    let kpo ← liftL (C := C) (K := K) kem.keygen
    let st ← simulateQ (anoPreImplR kem b kpo.2)
      (A.preChallenge (if b then kpo.1 else pk) (if b then pk else kpo.1))
    return (st, kpo)
  postChallenge s c k := simulateQ (anoPostImplR kem b s.2.2 c) (A.postChallenge s.1 c k)

omit [DecidableEq D] [SampleableType R] [DecidableEq C] [SampleableType K] in
theorem simulateQ_pre_liftMR (sk : SK) {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    simulateQ (kem.IND_CCA_preChallengeImpl sk) (liftL oa) = oa :=
  simulateQ_liftL _ oa

omit [DecidableEq D] [SampleableType R] [SampleableType K] in
theorem simulateQ_post_liftMR (sk : SK) (cStar : C) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    simulateQ (kem.IND_CCA_postChallengeImpl sk cStar) (liftL oa) = oa :=
  simulateQ_liftL _ oa

omit [DecidableEq D] [SampleableType R] [DecidableEq C] [SampleableType K] in
theorem anoPre_composeR (b : Bool) (sk skOther : SK) {α : Type}
    (oa : OracleComp kem.ANO_CCA_oracleSpec α) :
    simulateQ (kem.IND_CCA_preChallengeImpl sk) (simulateQ (anoPreImplR kem b skOther) oa)
      = simulateQ (kem.ANO_CCA_preChallengeImpl (if b then skOther else sk)
          (if b then sk else skOther)) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | ⟨j, c⟩)
  · dsimp only [anoPreImplR, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [anoPreImplR, QueryImpl.add]
    by_cases hj : j = b
    · subst hj
      simp only [↓reduceIte]
      erw [simulateQ_spec_query]
      cases j <;> rfl
    · simp only [hj, ↓reduceIte]
      erw [simulateQ_pre_liftMR]
      cases j <;> cases b <;> first | exact absurd rfl hj | rfl

omit [DecidableEq D] [SampleableType R] [SampleableType K] in
theorem anoPost_composeR (b : Bool) (sk skOther : SK) (cStar : C) {α : Type}
    (oa : OracleComp kem.ANO_CCA_oracleSpec α) :
    simulateQ (kem.IND_CCA_postChallengeImpl sk cStar)
        (simulateQ (anoPostImplR kem b skOther cStar) oa)
      = simulateQ (kem.ANO_CCA_postChallengeImpl (if b then skOther else sk)
          (if b then sk else skOther) cStar) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | ⟨j, c⟩)
  · dsimp only [anoPostImplR, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [anoPostImplR, QueryImpl.add]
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
        erw [simulateQ_post_liftMR]
        cases j <;> cases b <;> first | exact absurd rfl hj | rfl

omit [DecidableEq D] [SampleableType R] [SampleableType K] in
theorem redANOR_pre_bind (b : Bool) (A : kem.ANO_CCA_Adversary) (sk : SK) (pk : PK) {β : Type}
    (f : (redANOR kem b A).State → OracleComp (unifSpec + (D →ₒ R)) β) :
    (simulateQ (kem.IND_CCA_preChallengeImpl sk) ((redANOR kem b A).preChallenge pk) >>= f)
      = (do
        let kpo ← kem.keygen
        let st ← simulateQ (kem.ANO_CCA_preChallengeImpl (if b then kpo.2 else sk)
            (if b then sk else kpo.2))
          (A.preChallenge (if b then kpo.1 else pk) (if b then pk else kpo.1))
        f (st, kpo)) := by
  have h : simulateQ (kem.IND_CCA_preChallengeImpl sk) ((redANOR kem b A).preChallenge pk)
      = (do
        let kpo ← kem.keygen
        let st ← simulateQ (kem.ANO_CCA_preChallengeImpl (if b then kpo.2 else sk)
            (if b then sk else kpo.2))
          (A.preChallenge (if b then kpo.1 else pk) (if b then pk else kpo.1))
        pure ((st, kpo) : (redANOR kem b A).State)) := by
    erw [simulateQ_bind, simulateQ_pre_liftMR]
    refine bind_congr fun kpo => ?_
    erw [simulateQ_bind, anoPre_composeR]
    refine bind_congr fun st => ?_
    erw [simulateQ_pure]
  rw [h]
  simp only [bind_assoc]
  rfl

omit [DecidableEq D] [SampleableType R] [SampleableType K] in
theorem redANOR_post (b : Bool) (A : kem.ANO_CCA_Adversary) (sk : SK)
    (s : (redANOR kem b A).State) (c : C) (k : K) :
    simulateQ (kem.IND_CCA_postChallengeImpl sk c) ((redANOR kem b A).postChallenge s c k)
      = simulateQ (kem.ANO_CCA_postChallengeImpl (if b then s.2.2 else sk)
          (if b then sk else s.2.2) c) (A.postChallenge s.1 c k) :=
  anoPost_composeR kem b sk s.2.2 c _

/-! ### The hops -/

/-- With key generation a lifted coin flip, the anonymity experiment for the bit `b` is the
IND-CCA experiment against `redANOR b`, with the real key or with a uniform one. -/
theorem hopR (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (A : kem.ANO_CCA_Adversary) (real b : Bool) :
    (ProbCompRuntime.rom (D →ₒ R)).evalDist (anoExpR kem A real b)
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist (indExpR kem (redANOR kem b A) real) := by
  unfold anoExpR indExpR
  simp only [redANOR_pre_bind, redANOR_post]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist, hkg, run'_liftM_bind,
      run'_liftM_bind]
    simp only [run'_liftM_bind]
    exact evalDist_bind_bind_swap_of_uniform _ _ _

/-- **Key-revealing ANO-CCA from IND-CCA and ciphertext-only anonymity, in the random oracle
model.** For a KEM whose key generation draws coins without querying the oracle, VCVio's ANO-CCA
advantage is at most the IND-CCA advantage of `redANOR true A` and `redANOR false A` plus the
ciphertext-only anonymity advantage of `A`. -/
theorem ano_of_ind_wanoR (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (A : kem.ANO_CCA_Adversary) :
    kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) A
      ≤ kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redANOR kem true A)
        + wanoAdvantageR kem A
        + kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redANOR kem false A) := by
  rw [ano_advantage_eqR, ind_advantage_eqR, ind_advantage_eqR]
  unfold wanoAdvantageR
  rw [← hopR kem kg hkg A true true, ← hopR kem kg hkg A false true,
    ← hopR kem kg hkg A true false, ← hopR kem kg hkg A false false]
  set eT := (ProbCompRuntime.rom (D →ₒ R)).evalDist (anoExpR kem A true true)
  set eF := (ProbCompRuntime.rom (D →ₒ R)).evalDist (anoExpR kem A true false)
  set rT := (ProbCompRuntime.rom (D →ₒ R)).evalDist (anoExpR kem A false true)
  set rF := (ProbCompRuntime.rom (D →ₒ R)).evalDist (anoExpR kem A false false)
  calc eT.boolDist eF ≤ eT.boolDist rT + rT.boolDist eF := Measure.boolDist_triangle eT rT eF
    _ ≤ eT.boolDist rT + (rT.boolDist rF + rF.boolDist eF) := by
        gcongr
        exact Measure.boolDist_triangle rT rF eF
    _ = eT.boolDist rT + rT.boolDist rF + eF.boolDist rF := by
        rw [Measure.boolDist_comm rF eF, add_assoc]

end Generic

end AnoROM


end PQSAP
