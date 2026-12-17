/-
Privacy/UnlinkabilityErr.lean -- receiver unlinkability for one payment and for `n` payments
under an `ERCSuiteErr`, a suite whose KEM may fail to decapsulate.

`Unlinkability.lean` and `UnlinkabilityMulti.lean` state the theorems for an `ERCSuite`, whose
KEM is perfectly correct. Their proofs use the suite's KEM and its instances and never its
correctness field: the game, the four experiments and the three reductions run key generation and
encapsulation only, and the reductions make no decapsulation query. So the same proofs hold for an
`ERCSuiteErr`, whose correctness field is a bound on the correctness error, and this file states
them for one, in the namespace `UnlinkErr`, with the declarations of `Unlinkability.lean` and the
standard-model section of `UnlinkabilityMulti.lean` and their proofs carried over with the suite's
type changed. `TweakHides`, `tweakHides_of_transitive`, `isDerive` and `boolDist_le_of_le` do not
depend on the suite and are used from `Unlinkability.lean`; the hybrid over the payments is
`UnlinkMulti`'s, for any oracle world.

PROVED, for an `ERCSuiteErr` `s` in the standard model, a spend scheme whose tweak hides the
spending key, and an adversary whose two phases make at most `q₁` and `q₂` derivation queries
(`UnlinkErr.unlinkability`):

  unlinkAdvantage A ≤ IND-CCA(redInd true A) + IND-CCA(redInd false A)
                      + 2 (q₁ + q₂) / |SS| + ANO-CCA(redAno A),

each advantage against `s.kem.toScheme`; for `n` payments, `n` copies of it, one per hybrid
(`UnlinkErr.multi_unlinkability`).

On the suite's own terms: `unlinkabilityBound_of_le` gives `UnlinkabilityBound` for any suite
whose IND-CCA and ANO-CCA fields bound the KEM's advantages against the reductions, as for every
suite in the standard model, and `unlinkabilityBound_ofCited` for every suite cited in the
standard model (`ERCSuiteErr.ofCited`); `multi_unlinkability_of_bound` and
`multi_unlinkability_ofCited` lift them to `n` payments. The correctness error does not enter
these bounds. `UnlinkabilitySpec.lean` applies them to ML-KEM-1024's suites on the specification
and on the programs.

`UnlinkabilityScanErr.lean` does the same for the adversary with a scan oracle.

NOT PROVED: as in `Unlinkability.lean`, the quantum random oracle model.
-/
import Privacy.UnlinkabilityMulti
import Privacy.SuiteErr

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace UnlinkErr

section Unlinkability

variable (s : ERCSuiteErr) (S : SpendScheme) (Tag : Type)

/-- The derivations as one random oracle on the suite's shared secret: the tweak and the view
tag (Sections 10.4 and 3). -/
abbrev deriveSpec : OracleSpec s.kem.SS := s.kem.SS →ₒ (S.Tweak × Tag)

/-- An unlinkability adversary: it sees both receivers' meta-addresses (viewing key and
spending key), then one announcement (ciphertext, view tag, stealth key), and guesses the
receiver. It may query the derivation oracle throughout. -/
structure UnlinkAdversary where
  State : Type
  pre : s.kem.PK × S.Pub → s.kem.PK × S.Pub →
    OracleComp (unifSpec + deriveSpec s S Tag) State
  post : State → s.kem.CT → Tag → S.Pub → OracleComp (unifSpec + deriveSpec s S Tag) Bool

variable [SampleableType S.Priv]

/-- Receiver unlinkability for one payment under suite `s`: two receivers, a hidden bit
picking the one paid, and the adversary's guess. -/
noncomputable def unlinkGame (A : UnlinkAdversary s S Tag) :
    OracleComp (unifSpec + deriveSpec s S Tag) Bool := do
  let kp₀ ← liftM s.kem.toScheme.keygen
  let kp₁ ← liftM s.kem.toScheme.keygen
  let sp₀ ← liftM ($ᵗ S.Priv)
  let sp₁ ← liftM ($ᵗ S.Priv)
  let st ← A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)
  let b ← liftM ($ᵗ Bool)
  let e ← liftM (s.kem.toScheme.encaps (if b then kp₁.1 else kp₀.1))
  let d ← (query (spec := unifSpec + deriveSpec s S Tag) (.inr e.2) : OracleComp _ (S.Tweak × Tag))
  let b' ← A.post st e.1 d.2 (S.tweakPub (S.pub (if b then sp₁ else sp₀)) d.1)
  return (b == b')

variable [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)]

/-- The unlinkability advantage, the Boolean bias of the game under VCVio's random-oracle
runtime. -/
noncomputable def unlinkAdvantage (A : UnlinkAdversary s S Tag) : ℝ≥0∞ :=
  ((ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist (unlinkGame s S Tag A)).boolBias

/-! ## The game with the receiver fixed -/

/-- The derivation oracle's cache. -/
abbrev DCache := (deriveSpec s S Tag).QueryCache

/-- The adversary's first phase, its derivation oracle lazily sampled from the empty cache. -/
noncomputable def preRun (A : UnlinkAdversary s S Tag) (pk0 pk1 : s.kem.PK) (sp0 sp1 : S.Priv) :
    ProbComp (A.State × DCache s S Tag) :=
  (simulateQ (deriveSpec s S Tag).romImpl (A.pre (pk0, S.pub sp0) (pk1, S.pub sp1))).run ∅

/-- The adversary's second phase, from the cache the first phase left. -/
noncomputable def postRun (A : UnlinkAdversary s S Tag) (st : A.State) (c : s.kem.CT) (tag : Tag)
    (P : S.Pub) (cache : DCache s S Tag) : ProbComp Bool :=
  (simulateQ (deriveSpec s S Tag).romImpl (A.post st c tag P)).run' cache

/-- The game with receiver `b` paid: the derivations of the encapsulated secret give the tag and
the stealth key. -/
noncomputable def realExp (A : UnlinkAdversary s S Tag) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ s.kem.Coins
  let kc1 ← $ᵗ s.kem.Coins
  let sp0 ← $ᵗ S.Priv
  let sp1 ← $ᵗ S.Priv
  let z ← preRun s S Tag A (s.kem.keygen kc0).1 (s.kem.keygen kc1).1 sp0 sp1
  let ec ← $ᵗ s.kem.Coins
  let d ← ((deriveSpec s S Tag).randomOracle
    (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).1).run z.2
  postRun s S Tag A z.1 (s.kem.encaps (if b then (s.kem.keygen kc1).1 else
    (s.kem.keygen kc0).1) ec).2 d.1.2 (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2

omit [SampleableType S.Priv] in
/-- The derivation query, run under the lazily sampled oracle. -/
theorem run_deriveQuery (k : s.kem.SS) (c : DCache s S Tag) :
    (simulateQ (deriveSpec s S Tag).romImpl (query (spec := unifSpec + deriveSpec s S Tag) (.inr k) :
      OracleComp _ (S.Tweak × Tag))).run c = ((deriveSpec s S Tag).randomOracle k).run c := by
  erw [simulateQ_spec_query]
  rfl

/-- The game's run with the receiver fixed is `realExp`. -/
theorem rom_real (A : UnlinkAdversary s S Tag) (b : Bool) :
    (ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist ((do
      let kp₀ ← liftM s.kem.toScheme.keygen
      let kp₁ ← liftM s.kem.toScheme.keygen
      let sp₀ ← liftM ($ᵗ S.Priv)
      let sp₁ ← liftM ($ᵗ S.Priv)
      let st ← A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)
      return (kp₀, kp₁, sp₀, sp₁, st)) >>= fun a => do
        let e ← liftM (s.kem.toScheme.encaps (if b then a.2.1.1 else a.1.1))
        let d ← (query (spec := unifSpec + deriveSpec s S Tag) (.inr e.2) :
          OracleComp _ (S.Tweak × Tag))
        A.post a.2.2.2.2 e.1 d.2 (S.tweakPub (S.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1))
      = 𝒟[realExp s S Tag A b] := by
  rw [ProbCompRuntime.rom_evalDist]
  congr 1
  simp only [realExp, preRun, postRun, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, map_bind, bind_map_left, bind_assoc, pure_bind,
    liftM_bind, liftM_pure, run_deriveQuery]
  rfl

theorem unlinkAdvantage_eq (A : UnlinkAdversary s S Tag) :
    unlinkAdvantage s S Tag A = 𝒟[realExp s S Tag A true].boolDist 𝒟[realExp s S Tag A false] := by
  unfold unlinkAdvantage
  have hg : unlinkGame s S Tag A = (do
      let kp₀ ← liftM s.kem.toScheme.keygen
      let kp₁ ← liftM s.kem.toScheme.keygen
      let sp₀ ← liftM ($ᵗ S.Priv)
      let sp₁ ← liftM ($ᵗ S.Priv)
      let st ← A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)
      return (kp₀, kp₁, sp₀, sp₁, st)) >>= fun a =>
        (liftM ($ᵗ Bool) : OracleComp (unifSpec + deriveSpec s S Tag) Bool) >>= fun b =>
          (do
            let e ← liftM (s.kem.toScheme.encaps (if b then a.2.1.1 else a.1.1))
            let d ← (query (spec := unifSpec + deriveSpec s S Tag) (.inr e.2) :
              OracleComp _ (S.Tweak × Tag))
            A.post a.2.2.2.2 e.1 d.2 (S.tweakPub (S.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1))
            >>= fun b' => pure (b == b') := by
    simp only [unlinkGame, bind_assoc, pure_bind]
  rw [hg, AnoROM.boolBias_coin, rom_real, rom_real]

/-! ## Hop 1: the challenge secret replaced by a uniform one (IND-CCA) -/

/-- `realExp` with the derivations read at a uniform secret `u` instead of the encapsulated one. -/
noncomputable def randExp (A : UnlinkAdversary s S Tag) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ s.kem.Coins
  let kc1 ← $ᵗ s.kem.Coins
  let sp0 ← $ᵗ S.Priv
  let sp1 ← $ᵗ S.Priv
  let z ← preRun s S Tag A (s.kem.keygen kc0).1 (s.kem.keygen kc1).1 sp0 sp1
  let ec ← $ᵗ s.kem.Coins
  let u ← $ᵗ s.kem.SS
  let d ← ((deriveSpec s S Tag).randomOracle u).run z.2
  postRun s S Tag A z.1 (s.kem.encaps (if b then (s.kem.keygen kc1).1 else
    (s.kem.keygen kc0).1) ec).2 d.1.2 (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2

/-- The IND-CCA reduction for receiver `b`: its challenge key is receiver `b`'s, it generates the
other receiver's key and both spending keys, runs the adversary with the derivation oracle
lazily sampled, and reads the challenge's derivations at its challenge key. It makes no
decapsulation query. -/
noncomputable def redInd (b : Bool) (A : UnlinkAdversary s S Tag) :
    s.kem.toScheme.IND_CCA_Adversary where
  State := A.State × DCache s S Tag × S.Priv
  preChallenge pk := (liftM (do
    let kco ← $ᵗ s.kem.Coins
    let sp0 ← $ᵗ S.Priv
    let sp1 ← $ᵗ S.Priv
    let z ← preRun s S Tag A (if b then (s.kem.keygen kco).1 else pk)
      (if b then pk else (s.kem.keygen kco).1) sp0 sp1
    return (z.1, z.2, if b then sp1 else sp0)) :
      OracleComp (unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) _)
  postChallenge st c k := (liftM (do
    let d ← ((deriveSpec s S Tag).randomOracle k).run st.2.1
    postRun s S Tag A st.1 c d.1.2 (S.tweakPub (S.pub st.2.2) d.1.1) d.2) :
      OracleComp (unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) Bool)

/-- With the real key, the reduction's IND-CCA experiment is `realExp`. -/
theorem ind_real (A : UnlinkAdversary s S Tag) (b : Bool) :
    𝒟[indccaExp s.kem.toScheme (redInd s S Tag b A) true] = 𝒟[realExp s S Tag A b] := by
  unfold indccaExp realExp
  simp only [redInd, simulateQ_pre_liftM, simulateQ_post_liftM, ↓reduceIte]
  simp only [bind_assoc, pure_bind]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun sp0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun sp1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
    exact OracleComp.evalDist_bind_const _ _
  · simp only [↓reduceIte]
    refine (evalDist_bind_bind_swap_of_uniform (γ := Bool) _ _ _).trans ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun sp0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun sp1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
    exact OracleComp.evalDist_bind_const _ _

/-- With a uniform key, the reduction's IND-CCA experiment is `randExp`. -/
theorem ind_rand (A : UnlinkAdversary s S Tag) (b : Bool) :
    𝒟[indccaExp s.kem.toScheme (redInd s S Tag b A) false] = 𝒟[randExp s S Tag A b] := by
  unfold indccaExp randExp
  simp only [redInd, simulateQ_pre_liftM, simulateQ_post_liftM, ↓reduceIte, Bool.false_eq_true]
  simp only [bind_assoc, pure_bind]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    exact evalDist_bind_bind_swap_of_uniform (γ := Bool) _ _ _

/-- Hop 1, for each receiver: the distance is the reduction's IND-CCA advantage. -/
theorem hop_ind (A : UnlinkAdversary s S Tag) (b : Bool) :
    𝒟[realExp s S Tag A b].boolDist 𝒟[randExp s S Tag A b]
      = s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redInd s S Tag b A) := by
  rw [indcca_advantage_eq, ind_real, ind_rand]

/-! ## Hop 2: the uniform secret's derivations replaced by fresh ones (hidden seed) -/

/-- `randExp` with the challenge's derivations fresh, independent of the oracle. -/
noncomputable def idealExp (A : UnlinkAdversary s S Tag) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ s.kem.Coins
  let kc1 ← $ᵗ s.kem.Coins
  let sp0 ← $ᵗ S.Priv
  let sp1 ← $ᵗ S.Priv
  let z ← preRun s S Tag A (s.kem.keygen kc0).1 (s.kem.keygen kc1).1 sp0 sp1
  let ec ← $ᵗ s.kem.Coins
  let d ← $ᵗ (S.Tweak × Tag)
  postRun s S Tag A z.1 (s.kem.encaps (if b then (s.kem.keygen kc1).1 else
    (s.kem.keygen kc0).1) ec).2 d.2 (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1) z.2

/-- The uniform secret as VCVio's hidden seed: its one derivation is the oracle at the seed. -/
def seedU : SecretEncoding (deriveSpec s S Tag) s.kem.SS Unit (S.Tweak × Tag) where
  enc u _ := u
  range_eq _ _ := rfl
  injective _ _ _ _ := rfl

/-- The derivation world: the adversary's oracle as the public one, and one derivation. -/
abbrev uSpec := (deriveSpec s S Tag).withDerivations Unit (S.Tweak × Tag)

/-- The adversary's programs, lifted into the derivation world. -/
noncomputable def liftU {α : Type} (oa : OracleComp (unifSpec + deriveSpec s S Tag) α) :
    OracleComp (uSpec s S Tag) α :=
  simulateQ ((deriveSpec s S Tag).withDerivationsLift Unit (S.Tweak × Tag)) oa

/-- `randExp` and `idealExp` as one program in the derivation world: the challenge's
derivations are its one derivation query. -/
noncomputable def hsU (A : UnlinkAdversary s S Tag) (b : Bool) : OracleComp (uSpec s S Tag) Bool := do
  let kc0 ← (liftM ($ᵗ s.kem.Coins) : OracleComp (uSpec s S Tag) _)
  let kc1 ← (liftM ($ᵗ s.kem.Coins) : OracleComp (uSpec s S Tag) _)
  let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (uSpec s S Tag) _)
  let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (uSpec s S Tag) _)
  let st ← liftU s S Tag (A.pre ((s.kem.keygen kc0).1, S.pub sp0) ((s.kem.keygen kc1).1, S.pub sp1))
  let ec ← (liftM ($ᵗ s.kem.Coins) : OracleComp (uSpec s S Tag) _)
  let d ← (query (spec := uSpec s S Tag) (.inr ()) : OracleComp (uSpec s S Tag) (S.Tweak × Tag))
  liftU s S Tag (A.post st (s.kem.encaps (if b then (s.kem.keygen kc1).1 else
    (s.kem.keygen kc0).1) ec).2 d.2 (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1))

omit [SampleableType S.Priv] in
theorem real_liftU (u : s.kem.SS) {α : Type} (oa : OracleComp (unifSpec + deriveSpec s S Tag) α) :
    simulateQ ((seedU s S Tag).realImpl u) (liftU s S Tag oa)
      = simulateQ (deriveSpec s S Tag).romImpl oa := by
  rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose, liftU]
  congr 1
  rw [← QueryImpl.simulateQ_compose, SecretEncoding.deriveImpl_comp_withDerivationsLift, simulateQ_id']

omit [SampleableType S.Priv] in
theorem real_liftM_U (u : s.kem.SS) {α : Type} (oa : ProbComp α) (c : DCache s S Tag) :
    (simulateQ ((seedU s S Tag).realImpl u) (liftM oa : OracleComp (uSpec s S Tag) α)).run c
      = (·, c) <$> oa := by
  rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose, SecretEncoding.simulateQ_deriveImpl_liftM,
    OracleSpec.simulateQ_romImpl_liftM_run]

omit [SampleableType S.Priv] in
theorem real_derive (u : s.kem.SS) (c : DCache s S Tag) :
    (simulateQ ((seedU s S Tag).realImpl u)
      (query (spec := uSpec s S Tag) (.inr ()) : OracleComp (uSpec s S Tag) (S.Tweak × Tag))).run c
      = ((deriveSpec s S Tag).randomOracle u).run c := by
  erw [simulateQ_spec_query, SecretEncoding.realImpl_run_derive]
  exact id_map _

/-- `randExp` with the uniform secret fixed to `u`. -/
noncomputable def randExpU (A : UnlinkAdversary s S Tag) (b : Bool) (u : s.kem.SS) :
    ProbComp Bool := do
  let kc0 ← $ᵗ s.kem.Coins
  let kc1 ← $ᵗ s.kem.Coins
  let sp0 ← $ᵗ S.Priv
  let sp1 ← $ᵗ S.Priv
  let z ← preRun s S Tag A (s.kem.keygen kc0).1 (s.kem.keygen kc1).1 sp0 sp1
  let ec ← $ᵗ s.kem.Coins
  let d ← ((deriveSpec s S Tag).randomOracle u).run z.2
  postRun s S Tag A z.1 (s.kem.encaps (if b then (s.kem.keygen kc1).1 else
    (s.kem.keygen kc0).1) ec).2 d.1.2 (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2

/-- In the real game with seed `u`, the program is `randExpU u`. -/
theorem hs_real (A : UnlinkAdversary s S Tag) (b : Bool) (u : s.kem.SS) :
    (fun z => z.1) <$> (simulateQ ((seedU s S Tag).realImpl u) (hsU s S Tag A b)).run ∅
      = randExpU s S Tag A b u := by
  simp only [hsU, randExpU, simulateQ_bind, StateT.run_bind, real_liftM_U, real_liftU, real_derive,
    map_bind, bind_map_left, preRun, postRun, StateT.run'_eq]
  rfl

omit [SampleableType S.Priv] in
/-- The ideal game's state on lifted programs: the public cache moves as the random oracle's, and
the derivation table stays. -/
theorem ideal_liftU {α : Type} (oa : OracleComp (unifSpec + deriveSpec s S Tag) α)
    (C : DCache s S Tag) (D : (Unit →ₒ (S.Tweak × Tag)).QueryCache) :
    (simulateQ (SecretEncoding.idealImpl (deriveSpec s S Tag) Unit (S.Tweak × Tag))
        (liftU s S Tag oa)).run (C, D)
      = (fun z => (z.1, (z.2, D))) <$> (simulateQ (deriveSpec s S Tag).romImpl oa).run C := by
  induction oa using OracleComp.inductionOn generalizing C with
  | pure a => simp [liftU]
  | query_bind t k ih =>
    simp only [liftU, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind] at ih ⊢
    rcases t with n | x
    · have h1 : (simulateQ (SecretEncoding.idealImpl (deriveSpec s S Tag) Unit (S.Tweak × Tag))
            ((deriveSpec s S Tag).withDerivationsLift Unit (S.Tweak × Tag) (Sum.inl n))).run (C, D)
          = (fun u => (u, (C, D))) <$> (unifSpec.query n : ProbComp _) := by
        erw [simulateQ_spec_query]
        rfl
      have h2 : ((deriveSpec s S Tag).romImpl (Sum.inl n)).run C
          = (fun u => (u, C)) <$> (unifSpec.query n : ProbComp _) := by
        change (unifFwdImpl (deriveSpec s S Tag) n).run C = _
        rw [unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM, bind_pure_comp]
        rfl
      rw [h1, h2, bind_map_left, bind_map_left]
      exact bind_congr fun u => ih u C
    · have h1 : (simulateQ (SecretEncoding.idealImpl (deriveSpec s S Tag) Unit (S.Tweak × Tag))
            ((deriveSpec s S Tag).withDerivationsLift Unit (S.Tweak × Tag) (Sum.inr x))).run (C, D)
          = (fun z => (z.1, (z.2, D))) <$> ((deriveSpec s S Tag).randomOracle x).run C := by
        erw [simulateQ_spec_query]
        rfl
      rw [h1, OracleSpec.romImpl_apply_inr, bind_map_left]
      exact bind_congr fun z => ih z.1 z.2

omit [SampleableType S.Priv] in
theorem ideal_derive (C : DCache s S Tag) :
    (simulateQ (SecretEncoding.idealImpl (deriveSpec s S Tag) Unit (S.Tweak × Tag))
      (query (spec := uSpec s S Tag) (.inr ()) : OracleComp (uSpec s S Tag) (S.Tweak × Tag))).run (C, ∅)
      = (fun d => (d, (C, (∅ : (Unit →ₒ (S.Tweak × Tag)).QueryCache).cacheQuery () d))) <$>
          ($ᵗ (S.Tweak × Tag)) := by
  erw [simulateQ_spec_query]
  change (fun z => (z.1, (C, z.2))) <$> ((Unit →ₒ (S.Tweak × Tag)).randomOracle ()).run ∅ = _
  rw [randomOracle.run_eq]
  simp only [QueryCache.empty_apply, bind_pure_comp, Functor.map_map]

/-- In the ideal game, the program is `idealExp`. -/
theorem hs_ideal (A : UnlinkAdversary s S Tag) (b : Bool) :
    (fun z => z.1) <$> (simulateQ (SecretEncoding.idealImpl (deriveSpec s S Tag) Unit (S.Tweak × Tag))
      (hsU s S Tag A b)).run (∅, ∅) = idealExp s S Tag A b := by
  simp only [hsU, idealExp, simulateQ_bind, StateT.run_bind, SecretEncoding.run_simulateQ_idealImpl_liftM,
    ideal_liftU, ideal_derive, map_bind, bind_map_left, preRun, postRun, StateT.run'_eq, Functor.map_map]

omit [SampleableType S.Priv] [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
theorem liftU_step (t : (unifSpec + deriveSpec s S Tag).Domain) :
    IsQueryBoundP ((deriveSpec s S Tag).withDerivationsLift Unit (S.Tweak × Tag) t)
      (fun t => XWingROM.pubQ t = true) (if isDerive t then 1 else 0) := by
  rcases t with n | x
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.pubQ] at h
  · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [isDerive]

omit [SampleableType S.Priv] [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
theorem liftU_bound {α : Type} (oa : OracleComp (unifSpec + deriveSpec s S Tag) α) (n : ℕ)
    (h : IsQueryBoundP oa (fun t => isDerive t = true) n) :
    IsQueryBoundP (liftU s S Tag oa) (fun t => XWingROM.pubQ t = true) n := by
  have := h.simulateQ_of_step_le (cost := 1) (fun t ht => by simpa [ht] using liftU_step s S Tag t)
    (fun t ht => by simpa [ht] using liftU_step s S Tag t)
  unfold liftU
  simpa using this

omit [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
/-- If the adversary's phases make at most `q₁` and `q₂` derivation queries, the program asks the
public oracle at most `q₁ + q₂` times; its one derivation query is not charged. -/
theorem hsU_bound (A : UnlinkAdversary s S Tag) (b : Bool) (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDerive t = true) q₂) :
    IsQueryBoundP (hsU s S Tag A b) (fun t => XWingROM.pubQ t = true) (q₁ + q₂) := by
  have hl : ∀ {β : Type} (m : ProbComp β), IsQueryBoundP
      (liftM m : OracleComp (uSpec s S Tag) β) (fun t => XWingROM.pubQ t = true) 0 :=
    fun m => isQueryBoundP_liftM_withDerivations (fun n => by simp [XWingROM.pubQ]) m
  refine (isQueryBoundP_bind (hl _) fun kc0 _ => isQueryBoundP_bind (hl _) fun kc1 _ =>
    isQueryBoundP_bind (hl _) fun sp0 _ => isQueryBoundP_bind (hl _) fun sp1 _ =>
    isQueryBoundP_bind (liftU_bound s S Tag _ q₁ (hpre _ _)) fun st _ =>
    isQueryBoundP_bind (hl _) fun ec _ =>
    isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 fun h => by simp [XWingROM.pubQ] at h)
      fun d _ => liftU_bound s S Tag _ q₂ (hpost _ _ _ _)).mono (by omega)

/-- An event of `randExp` is at most the same event of `idealExp` plus `(q₁ + q₂) / |SS|`, by
VCVio's hidden-seed lemma. -/
theorem hit_le [Fintype s.kem.SS] (A : UnlinkAdversary s S Tag) (b : Bool) (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDerive t = true) q₂)
    (P : Bool → Prop) :
    Pr{let x ← randExp s S Tag A b}[P x]
      ≤ Pr{let x ← idealExp s S Tag A b}[P x] + (q₁ + q₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹ := by
  have hε : ∀ t : s.kem.SS,
      Pr{let u ← $ᵗ s.kem.SS}[t ∈ Set.range ((seedU s S Tag).enc u)]
        ≤ (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹ := by
    intro t
    refine le_of_eq_of_le (prEvent_congr _ _ (fun u => u ∈ [t]) fun u => ?_)
      ((SampleableType.prEvent_uniformSample_mem_le [t]).trans_eq (by simp))
    constructor
    · rintro ⟨_, hp⟩
      exact List.mem_singleton.2 hp
    · intro hu
      exact ⟨(), (List.mem_singleton.1 hu)⟩
  have hseed := (seedU s S Tag).prEvent_realImpl_le_add_mul hε
    (p := fun t => XWingROM.pubQ t = true) (fun _ _ => rfl)
    (hsU_bound s S Tag A b q₁ q₂ hpre hpost) (fun _ z => P z.1)
  have hreal : Pr{let x ← randExp s S Tag A b}[P x]
      = Pr{let u ← $ᵗ s.kem.SS; let z ← (simulateQ ((seedU s S Tag).realImpl u)
          (hsU s S Tag A b)).run ∅}[P z.1] := by
    have key : ∀ u, (fun z => P z.1) <$> (simulateQ ((seedU s S Tag).realImpl u)
        (hsU s S Tag A b)).run ∅ = P <$> randExpU s S Tag A b u := fun u => by
      rw [← hs_real, Functor.map_map]
    simp only [key]
    unfold randExp randExpU
    simp only [map_bind]
    symm
    exact (prEvent_bind_congr_of_support _ _ _ fun kc0 _ =>
      (prEvent_bind_congr_of_support _ _ _ fun kc1 _ =>
        (prEvent_bind_congr_of_support _ _ _ fun sp0 _ =>
          (prEvent_bind_congr_of_support _ _ _ fun sp1 _ =>
            (prEvent_bind_congr_of_support _ _ _ fun z _ =>
              prEvent_bind_bind_swap_of_uniform _ _ _).trans
            (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
          (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
        (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
      (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
      (prEvent_bind_bind_swap_of_uniform _ _ _) |>.symm
  have hideal : Pr{let u ← $ᵗ s.kem.SS; let z ← (simulateQ (SecretEncoding.idealImpl
      (deriveSpec s S Tag) Unit (S.Tweak × Tag)) (hsU s S Tag A b)).run (∅, ∅)}[P z.1]
        = Pr{let x ← idealExp s S Tag A b}[P x] := by
    rw [OracleComp.prEvent_bind_const, ← hs_ideal, Functor.map_map]
  rw [hreal, ← hideal]
  exact hseed

/-- **The derivation step.** Replacing the derived tweak and tag by fresh ones moves the
experiment by at most `(q₁ + q₂) / |SS|`. -/
theorem hop_hit [Fintype s.kem.SS] (A : UnlinkAdversary s S Tag) (b : Bool) (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDerive t = true) q₂) :
    𝒟[randExp s S Tag A b].boolDist 𝒟[idealExp s S Tag A b]
      ≤ (q₁ + q₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹ :=
  boolDist_le_of_le _ _ _ (hit_le s S Tag A b q₁ q₂ hpre hpost)

/-! ## Hop 3: the stealth key made independent of the receiver -/

/-- `idealExp` with the stealth key built from receiver 0's spending key, whichever receiver is
paid: only the ciphertext depends on `b`. -/
noncomputable def anoTExp (A : UnlinkAdversary s S Tag) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ s.kem.Coins
  let kc1 ← $ᵗ s.kem.Coins
  let sp0 ← $ᵗ S.Priv
  let sp1 ← $ᵗ S.Priv
  let z ← preRun s S Tag A (s.kem.keygen kc0).1 (s.kem.keygen kc1).1 sp0 sp1
  let ec ← $ᵗ s.kem.Coins
  let d ← $ᵗ (S.Tweak × Tag)
  postRun s S Tag A z.1 (s.kem.encaps (if b then (s.kem.keygen kc1).1 else
    (s.kem.keygen kc0).1) ec).2 d.2 (S.tweakPub (S.pub sp0) d.1) z.2

/-- Hop 3: under `TweakHides`, the two experiments have one distribution. -/
theorem hop_tweak (hT : TweakHides S Tag) (A : UnlinkAdversary s S Tag) (b : Bool) :
    𝒟[idealExp s S Tag A b] = 𝒟[anoTExp s S Tag A b] := by
  unfold idealExp anoTExp
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
  have h := ((hT (S.pub (if b then sp1 else sp0)) (S.pub sp0)).bind_left fun x => postRun s S Tag A
    z.1 (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2 x.1 x.2
      z.2).evalDist_eq
  simpa only [bind_map_left] using h

/-! ## Hop 4: the receiver's ciphertext (ANO-CCA) -/

omit [SampleableType S.Priv] [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
theorem simulateQ_anoPre_liftM (sk0 sk1 : s.kem.SK) {α : Type} (oa : ProbComp α) :
    simulateQ (s.kem.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
      (liftM oa : OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) α) = oa := by
  unfold KEMScheme.ANO_CCA_preChallengeImpl KEMScheme.ANO_CCA_oracleSpec
  rw [QueryImpl.add_eq_hAdd, QueryImpl.simulateQ_add_liftM_left]
  simp

omit [SampleableType S.Priv] [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
theorem simulateQ_anoPost_liftM (sk0 sk1 : s.kem.SK) (cStar : s.kem.CT) {α : Type}
    (oa : ProbComp α) :
    simulateQ (s.kem.toScheme.ANO_CCA_postChallengeImpl sk0 sk1 cStar)
      (liftM oa : OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) α) = oa := by
  unfold KEMScheme.ANO_CCA_postChallengeImpl KEMScheme.ANO_CCA_oracleSpec
  rw [QueryImpl.add_eq_hAdd, QueryImpl.simulateQ_add_liftM_left]
  simp

/-- The ANO-CCA reduction: it draws both spending keys, runs the adversary on its two challenge
keys with the derivation oracle lazily sampled, and answers the challenge ciphertext with a fresh
tag and receiver 0's spending key under a fresh tweak. It ignores the encapsulated key and makes
no decapsulation query. -/
noncomputable def redAno (A : UnlinkAdversary s S Tag) : s.kem.toScheme.ANO_CCA_Adversary where
  State := A.State × DCache s S Tag × S.Priv
  preChallenge pk0 pk1 := (liftM (do
    let sp0 ← $ᵗ S.Priv
    let sp1 ← $ᵗ S.Priv
    let z ← preRun s S Tag A pk0 pk1 sp0 sp1
    return (z.1, z.2, sp0)) :
      OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) _)
  postChallenge st c _ := (liftM (do
    let d ← $ᵗ (S.Tweak × Tag)
    postRun s S Tag A st.1 c d.2 (S.tweakPub (S.pub st.2.2) d.1) st.2.1) :
      OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) Bool)

/-- The reduction's fixed-bit ANO-CCA experiment is `anoTExp`. -/
theorem ano_eq (A : UnlinkAdversary s S Tag) (b : Bool) :
    𝒟[anoExp s.kem.toScheme (redAno s S Tag A) true b] = 𝒟[anoTExp s S Tag A b] := by
  unfold anoExp anoTExp
  simp only [redAno, simulateQ_anoPre_liftM, simulateQ_anoPost_liftM]
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
  exact OracleComp.evalDist_bind_const _ _

/-- Hop 4: the distance is the reduction's ANO-CCA advantage. -/
theorem hop_ano (A : UnlinkAdversary s S Tag) :
    𝒟[anoTExp s S Tag A true].boolDist 𝒟[anoTExp s S Tag A false]
      = s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAno s S Tag A) := by
  rw [ano_advantage_eq, ano_eq, ano_eq]

/-! ## The theorem -/

/-- **Receiver unlinkability, one payment.** For a suite in the standard model, an adversary
whose two phases make at most `q₁` and `q₂` derivation queries, and a spend scheme whose tweak
hides the spending key,

    unlinkAdvantage A ≤ Adv^{IND-CCA}(redInd true A) + Adv^{IND-CCA}(redInd false A)
                        + 2 (q₁ + q₂) / |SS| + Adv^{ANO-CCA}(redAno A).

The three reductions make no decapsulation query. -/
theorem unlinkability [Fintype s.kem.SS] (hT : TweakHides S Tag) (A : UnlinkAdversary s S Tag)
    (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDerive t = true) q₂) :
    unlinkAdvantage s S Tag A
      ≤ s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redInd s S Tag true A)
        + s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redInd s S Tag false A)
        + 2 * ((q₁ + q₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
        + s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAno s S Tag A) := by
  rw [unlinkAdvantage_eq]
  have h3 : 𝒟[idealExp s S Tag A true].boolDist 𝒟[idealExp s S Tag A false]
      = s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAno s S Tag A) := by
    rw [hop_tweak s S Tag hT A true, hop_tweak s S Tag hT A false, hop_ano]
  set eT := 𝒟[realExp s S Tag A true]
  set eF := 𝒟[realExp s S Tag A false]
  set rT := 𝒟[randExp s S Tag A true]
  set rF := 𝒟[randExp s S Tag A false]
  set iT := 𝒟[idealExp s S Tag A true]
  set iF := 𝒟[idealExp s S Tag A false]
  set δ := ((q₁ + q₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
  have h1 : eT.boolDist rT = _ := hop_ind s S Tag A true
  have h2 : rT.boolDist iT ≤ δ := hop_hit s S Tag A true q₁ q₂ hpre hpost
  have h4 : rF.boolDist iF ≤ δ := hop_hit s S Tag A false q₁ q₂ hpre hpost
  have h5 : eF.boolDist rF = _ := hop_ind s S Tag A false
  calc eT.boolDist eF
      ≤ eT.boolDist rT + (rT.boolDist iT + (iT.boolDist iF + (iF.boolDist rF + rF.boolDist eF))) :=
        (Measure.boolDist_triangle eT rT eF).trans (add_le_add le_rfl
          ((Measure.boolDist_triangle rT iT eF).trans (add_le_add le_rfl
            ((Measure.boolDist_triangle iT iF eF).trans (add_le_add le_rfl
              (Measure.boolDist_triangle iF rF eF))))))
    _ ≤ _ := by
      rw [Measure.boolDist_comm iF rF, Measure.boolDist_comm rF eF, h1, h3, h5]
      calc _ ≤ s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redInd s S Tag true A)
            + (δ + (s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAno s S Tag A)
              + (δ + s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
                (redInd s S Tag false A)))) :=
            add_le_add le_rfl (add_le_add h2 (add_le_add le_rfl (add_le_add h4 le_rfl)))
        _ = _ := by ring

/-! ## The bound on the suite's own terms -/

/-- The bound in the suite's own terms: for every adversary whose phases make at most `q₁` and
`q₂` derivation queries, the advantage is at most the suite's IND-CCA term on two named
reductions, twice `(q₁ + q₂) / |SS|`, and its ANO-CCA term on a third. -/
def UnlinkabilityBound [Fintype s.kem.SS]
    (indRed : Bool → UnlinkAdversary s S Tag → s.model.scheme.IND_CCA_Adversary)
    (anoRed : UnlinkAdversary s S Tag → s.model.scheme.ANO_CCA_Adversary) : Prop :=
  ∀ (A : UnlinkAdversary s S Tag) (q₁ q₂ : ℕ),
    (∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₁) →
    (∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDerive t = true) q₂) →
    unlinkAdvantage s S Tag A
      ≤ (s.indAdvantage (s.indReduction (indRed true A)) + s.indSlack (indRed true A))
        + (s.indAdvantage (s.indReduction (indRed false A)) + s.indSlack (indRed false A))
        + 2 * ((q₁ + q₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
        + (s.anoAdvantage (s.anoReduction (anoRed A)) + s.anoSlack (anoRed A))

/-- The bound on the suite's own terms holds for any suite whose IND-CCA and ANO-CCA fields bound
the KEM's advantages against the three reductions, as for a suite in the standard model, when the
tweak hides the spending key. -/
theorem unlinkabilityBound_of_le [Fintype s.kem.SS] (hT : TweakHides S Tag)
    (indRed : Bool → UnlinkAdversary s S Tag → s.model.scheme.IND_CCA_Adversary)
    (anoRed : UnlinkAdversary s S Tag → s.model.scheme.ANO_CCA_Adversary)
    (hind : ∀ b A, s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redInd s S Tag b A)
      ≤ s.indAdvantage (s.indReduction (indRed b A)) + s.indSlack (indRed b A))
    (hano : ∀ A, s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAno s S Tag A)
      ≤ s.anoAdvantage (s.anoReduction (anoRed A)) + s.anoSlack (anoRed A)) :
    UnlinkabilityBound s S Tag indRed anoRed :=
  fun A q₁ q₂ hpre hpost => (unlinkability s S Tag hT A q₁ q₂ hpre hpost).trans
    (add_le_add (add_le_add (add_le_add (hind true A) (hind false A)) le_rfl) (hano A))

/-- A cited suite's shared secrets have the KEM's equality. -/
instance ofCited_decEqSS (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] [DecidableEq K.SS] (δ : ℝ≥0∞) (h : K.corrErr ≤ δ) (ic ac : String) :
    DecidableEq (ERCSuiteErr.ofCited K δ h ic ac).kem.SS :=
  inferInstanceAs (DecidableEq K.SS)

/-- A cited suite's shared secrets are the KEM's finite type. -/
instance ofCited_fintypeSS (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] [Fintype K.SS] (δ : ℝ≥0∞) (h : K.corrErr ≤ δ) (ic ac : String) :
    Fintype (ERCSuiteErr.ofCited K δ h ic ac).kem.SS :=
  inferInstanceAs (Fintype K.SS)

/-- **The bound holds for every suite cited in the standard model** (`ERCSuiteErr.ofCited`), with
the reductions `redInd` and `redAno`, when the tweak hides the spending key, whatever the
correctness error. -/
theorem unlinkabilityBound_ofCited (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] [DecidableEq K.SS] [Fintype K.SS] (δ : ℝ≥0∞) (h : K.corrErr ≤ δ)
    (ic ac : String) (hT : TweakHides S Tag) :
    UnlinkabilityBound (ERCSuiteErr.ofCited K δ h ic ac) S Tag
      (fun b A => redInd (ERCSuiteErr.ofCited K δ h ic ac) S Tag b A)
      (redAno (ERCSuiteErr.ofCited K δ h ic ac) S Tag) :=
  unlinkabilityBound_of_le (ERCSuiteErr.ofCited K δ h ic ac) S Tag hT _ _
    (fun _ _ => (ERCSuiteErr.ofCited K δ h ic ac).ind_cca _)
    (fun _ => (ERCSuiteErr.ofCited K δ h ic ac).ano_cca _)

end Unlinkability

/-! ## `n` payments -/

open UnlinkMulti (Ops MultiAdversary multiGame multiGame_one redPre redPost multi_le_sum budget_sum
  redPre_bound redPost_bound)

section Multi

variable (s : ERCSuiteErr) (S : SpendScheme) (Tag : Type) [SampleableType S.Priv]

/-- The world of `unlinkGame`: the suite's KEM over coins, and the derivation oracle. -/
noncomputable def stdOps : Ops (unifSpec + deriveSpec s S Tag) s.kem.PK s.kem.SK s.kem.CT
    s.kem.SS S.Priv S.Pub S.Tweak Tag where
  kg := liftM s.kem.toScheme.keygen
  spk := liftM ($ᵗ S.Priv)
  pub := S.pub
  coin := liftM ($ᵗ Bool)
  enc pk := liftM (s.kem.toScheme.encaps pk)
  der k := (query (spec := unifSpec + deriveSpec s S Tag) (.inr k) : OracleComp _ (S.Tweak × Tag))
  tw := S.tweakPub

/-- An adversary against `n` payments under suite `s`, with the derivation oracle throughout. -/
abbrev MultiUnlinkAdversary :=
  MultiAdversary (unifSpec + deriveSpec s S Tag) s.kem.PK s.kem.CT S.Pub Tag

/-- Receiver unlinkability for `n` payments under suite `s`: two receivers, a hidden bit picking
the one paid all `n` times, the adversary told each announcement in turn, and its guess. -/
noncomputable def multiUnlinkGame (A : MultiUnlinkAdversary s S Tag) (n : ℕ) :
    OracleComp (unifSpec + deriveSpec s S Tag) Bool :=
  multiGame (stdOps s S Tag) A n

/-- The reduction to one payment for hybrid `i` of `n`: payments before `i` to receiver 1, the
challenge as payment `i`, payments after `i` to receiver 0, each computed from the public keys
with the reduction's own derivation queries. -/
noncomputable def redHyb (A : MultiUnlinkAdversary s S Tag) (n i : ℕ) : UnlinkAdversary s S Tag where
  State := A.State × (s.kem.PK × S.Pub) × (s.kem.PK × S.Pub)
  pre := redPre (stdOps s S Tag) A i
  post := redPost (stdOps s S Tag) A n i

variable [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)]

/-- The unlinkability advantage for `n` payments, the Boolean bias of the game under VCVio's
random-oracle runtime. -/
noncomputable def multiUnlinkAdvantage (A : MultiUnlinkAdversary s S Tag) (n : ℕ) : ℝ≥0∞ :=
  ((ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist (multiUnlinkGame s S Tag A n)).boolBias

/-- For one payment, the advantage is the one-payment advantage of `redHyb A 1 0`, which plays
`A`'s first phase, then its step on the challenge and its guess. -/
theorem multiUnlinkAdvantage_one (A : MultiUnlinkAdversary s S Tag) :
    multiUnlinkAdvantage s S Tag A 1 = unlinkAdvantage s S Tag (redHyb s S Tag A 1 0) := by
  unfold multiUnlinkAdvantage multiUnlinkGame
  rw [multiGame_one]
  rfl

/-- **The hybrid, standard model.** The advantage for `n` payments is at most the sum of the
one-payment advantages of the `n` reductions. -/
theorem multi_le_sum_std (A : MultiUnlinkAdversary s S Tag) (n : ℕ) :
    multiUnlinkAdvantage s S Tag A n
      ≤ ∑ i ∈ Finset.range n, unlinkAdvantage s S Tag (redHyb s S Tag A n i) :=
  multi_le_sum (stdOps s S Tag) (fun X => (ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist X)
    (fun pre rest => AnoROM.boolBias_coin pre rest) A n

omit [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
theorem stdOps_enc (pk : s.kem.PK) :
    IsQueryBoundP ((stdOps s S Tag).enc pk) (fun t => isDerive t = true) 0 :=
  (isQueryBoundP_congr_pred fun t => by rcases t with n | x <;> rfl).1
    (isQueryBoundP_liftM_isRight _)

omit [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
theorem stdOps_der (k : s.kem.SS) :
    IsQueryBoundP ((stdOps s S Tag).der k) (fun t => isDerive t = true) 1 :=
  (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos

/-- **Receiver unlinkability, `n` payments, standard model.** For a suite in the standard model,
a spend scheme whose tweak hides the spending key, and an adversary whose first phase, step `j`
and guess make at most `q₀`, `qs j` and `qg` derivation queries, `n` times the one-payment bound
of `unlinkability`, one term per hybrid, each with the derivation queries of all `n` payments:
the adversary's `Q = q₀ + ∑_{j < n} qs j + qg` and the `n - 1` payments the reduction computes.

    multiUnlinkAdvantage A n ≤ ∑_{i < n} (Adv^{IND-CCA}(redInd true (redHyb A n i))
                                         + Adv^{IND-CCA}(redInd false (redHyb A n i))
                                         + 2 (Q + n - 1) / |SS|
                                         + Adv^{ANO-CCA}(redAno (redHyb A n i))). -/
theorem multi_unlinkability [Fintype s.kem.SS] (hT : TweakHides S Tag)
    (A : MultiUnlinkAdversary s S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => isDerive t = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    multiUnlinkAdvantage s S Tag A n
      ≤ ∑ i ∈ Finset.range n,
          (s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
              (redInd s S Tag true (redHyb s S Tag A n i))
            + s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
              (redInd s S Tag false (redHyb s S Tag A n i))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
            + s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp
              (redAno s S Tag (redHyb s S Tag A n i))) := by
  refine (multi_le_sum_std s S Tag A n).trans (Finset.sum_le_sum fun i hi => ?_)
  have h := Finset.mem_range.1 hi
  rw [← budget_sum q₀ qg qs h]
  exact unlinkability s S Tag hT (redHyb s S Tag A n i) _ _
    (redPre_bound (stdOps s S Tag) A q₀ qs (stdOps_enc s S Tag) (stdOps_der s S Tag) hpre hstep i)
    (redPost_bound (stdOps s S Tag) A qs qg (stdOps_enc s S Tag) (stdOps_der s S Tag) hstep hguess
      n i)

/-- **`n` times the one-payment bound, standard model.** If every one-payment adversary whose
phases make at most `q₁` and `q₂` derivation queries has advantage at most `δ (q₁ + q₂)`, then
every adversary against `n` payments whose phases make at most `q₀`, `qs j` and `qg` has advantage
at most `n * δ (Q + n - 1)`, with `Q = q₀ + ∑_{j < n} qs j + qg`. -/
theorem multi_le_mul (δ : ℕ → ℝ≥0∞)
    (hone : ∀ (B : UnlinkAdversary s S Tag) (q₁ q₂ : ℕ),
      (∀ P0 P1, IsQueryBoundP (B.pre P0 P1) (fun t => isDerive t = true) q₁) →
      (∀ st c tag P, IsQueryBoundP (B.post st c tag P) (fun t => isDerive t = true) q₂) →
      unlinkAdvantage s S Tag B ≤ δ (q₁ + q₂))
    (A : MultiUnlinkAdversary s S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => isDerive t = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    multiUnlinkAdvantage s S Tag A n ≤ n * δ (q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1)) := by
  refine (multi_le_sum_std s S Tag A n).trans ?_
  calc _ ≤ ∑ _i ∈ Finset.range n, δ (q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1)) :=
        Finset.sum_le_sum fun i hi => by
          rw [← budget_sum q₀ qg qs (Finset.mem_range.1 hi)]
          exact hone (redHyb s S Tag A n i) _ _
            (redPre_bound (stdOps s S Tag) A q₀ qs (stdOps_enc s S Tag) (stdOps_der s S Tag) hpre
              hstep i)
            (redPost_bound (stdOps s S Tag) A qs qg (stdOps_enc s S Tag) (stdOps_der s S Tag) hstep
              hguess n i)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The suite's own terms.** Any one-payment bound in the form of `UnlinkabilityBound` gives
the bound for `n` payments: one term per hybrid, with the reductions applied to `redHyb A n i`
and the derivation queries of all `n` payments. -/
theorem multi_unlinkability_of_bound [Fintype s.kem.SS]
    (indRed : Bool → UnlinkAdversary s S Tag → s.model.scheme.IND_CCA_Adversary)
    (anoRed : UnlinkAdversary s S Tag → s.model.scheme.ANO_CCA_Adversary)
    (hB : UnlinkabilityBound s S Tag indRed anoRed)
    (A : MultiUnlinkAdversary s S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => isDerive t = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    multiUnlinkAdvantage s S Tag A n
      ≤ ∑ i ∈ Finset.range n,
          ((s.indAdvantage (s.indReduction (indRed true (redHyb s S Tag A n i)))
              + s.indSlack (indRed true (redHyb s S Tag A n i)))
            + (s.indAdvantage (s.indReduction (indRed false (redHyb s S Tag A n i)))
              + s.indSlack (indRed false (redHyb s S Tag A n i)))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
            + (s.anoAdvantage (s.anoReduction (anoRed (redHyb s S Tag A n i)))
              + s.anoSlack (anoRed (redHyb s S Tag A n i)))) := by
  refine (multi_le_sum_std s S Tag A n).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← budget_sum q₀ qg qs (Finset.mem_range.1 hi)]
  exact hB (redHyb s S Tag A n i) _ _
    (redPre_bound (stdOps s S Tag) A q₀ qs (stdOps_enc s S Tag) (stdOps_der s S Tag) hpre hstep i)
    (redPost_bound (stdOps s S Tag) A qs qg (stdOps_enc s S Tag) (stdOps_der s S Tag) hstep hguess
      n i)

end Multi
/-- **Every suite cited in the standard model** (`ERCSuiteErr.ofCited`), when the tweak hides the
spending key: the bound for `n` payments on the suite's own terms, through
`unlinkabilityBound_ofCited`. -/
theorem multi_unlinkability_ofCited (S : SpendScheme) (Tag : Type) [SampleableType S.Priv]
    [SampleableType (S.Tweak × Tag)] (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] [DecidableEq K.SS] [Fintype K.SS] (δ : ℝ≥0∞) (h : K.corrErr ≤ δ)
    (ic ac : String) (hT : TweakHides S Tag)
    (A : MultiUnlinkAdversary (ERCSuiteErr.ofCited K δ h ic ac) S Tag)
    (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => isDerive t = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    multiUnlinkAdvantage (ERCSuiteErr.ofCited K δ h ic ac) S Tag A n
      ≤ ∑ i ∈ Finset.range n,
          (((ERCSuiteErr.ofCited K δ h ic ac).indAdvantage
                ((ERCSuiteErr.ofCited K δ h ic ac).indReduction
                  (redInd (ERCSuiteErr.ofCited K δ h ic ac) S Tag true
                    (redHyb (ERCSuiteErr.ofCited K δ h ic ac) S Tag A n i)))
              + (ERCSuiteErr.ofCited K δ h ic ac).indSlack
                  (redInd (ERCSuiteErr.ofCited K δ h ic ac) S Tag true
                    (redHyb (ERCSuiteErr.ofCited K δ h ic ac) S Tag A n i)))
            + ((ERCSuiteErr.ofCited K δ h ic ac).indAdvantage
                ((ERCSuiteErr.ofCited K δ h ic ac).indReduction
                  (redInd (ERCSuiteErr.ofCited K δ h ic ac) S Tag false
                    (redHyb (ERCSuiteErr.ofCited K δ h ic ac) S Tag A n i)))
              + (ERCSuiteErr.ofCited K δ h ic ac).indSlack
                  (redInd (ERCSuiteErr.ofCited K δ h ic ac) S Tag false
                    (redHyb (ERCSuiteErr.ofCited K δ h ic ac) S Tag A n i)))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card (ERCSuiteErr.ofCited K δ h ic ac).kem.SS : ℝ≥0∞)⁻¹)
            + ((ERCSuiteErr.ofCited K δ h ic ac).anoAdvantage
                ((ERCSuiteErr.ofCited K δ h ic ac).anoReduction
                  (redAno (ERCSuiteErr.ofCited K δ h ic ac) S Tag
                    (redHyb (ERCSuiteErr.ofCited K δ h ic ac) S Tag A n i)))
              + (ERCSuiteErr.ofCited K δ h ic ac).anoSlack
                  (redAno (ERCSuiteErr.ofCited K δ h ic ac) S Tag
                    (redHyb (ERCSuiteErr.ofCited K δ h ic ac) S Tag A n i)))) :=
  multi_unlinkability_of_bound (ERCSuiteErr.ofCited K δ h ic ac) S Tag
    (fun b B => redInd (ERCSuiteErr.ofCited K δ h ic ac) S Tag b B)
    (redAno (ERCSuiteErr.ofCited K δ h ic ac) S Tag)
    (unlinkabilityBound_ofCited S Tag K δ h ic ac hT) A n q₀ qg qs hpre hstep hguess

end UnlinkErr

end PQSAP
