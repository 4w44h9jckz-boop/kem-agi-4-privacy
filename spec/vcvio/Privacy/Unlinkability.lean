/-
Privacy/Unlinkability.lean -- receiver unlinkability for one payment under an `ERCSuite`: the
payment does not reveal which of two receivers it is for, with the ERC's derivations (the view
tag of Section 3 and the tweak of Section 10.4) as a random oracle.

The game (`unlinkGame`): the adversary sees both receivers' meta-addresses, then the ciphertext,
view tag and stealth key for the receiver a hidden bit picks, and guesses the bit. It may query
the derivation oracle throughout, and has no scanning or decapsulation oracle. The advantage
(`unlinkAdvantage`) is the game's Boolean bias under VCVio's random-oracle runtime.

PROVED (`unlinkability`): for a spend scheme whose tweak hides the spending key (`TweakHides`)
and every adversary `A` whose two phases make at most `q₁` and `q₂` derivation queries,

  unlinkAdvantage A ≤ IND-CCA(redInd true A) + IND-CCA(redInd false A)
                      + 2 (q₁ + q₂) / |SS| + ANO-CCA(redAno A),

each advantage against the suite's KEM (`s.kem.toScheme`). For each receiver `b`, the proof
goes through four experiments:

  1. `realExp b`, the game with the receiver fixed (`unlinkAdvantage_eq`);
  2. `randExp b`, the derivations read at a uniform secret instead of the encapsulated one. The
     distance is the IND-CCA advantage of `redInd b`, which takes receiver `b`'s key as its
     challenge key and reads the derivations at its challenge secret (`hop_ind`);
  3. `idealExp b`, the derivations fresh. The two differ only if `A` queries the uniform secret,
     at most `(q₁ + q₂) / |SS|` by VCVio's hidden-seed lemma (`hop_hit`);
  4. `anoTExp b`, the stealth key built from receiver 0's spending key, equal in distribution
     under `TweakHides` (`hop_tweak`). Only the ciphertext still depends on `b`, and the
     distance between the two receivers is the ANO-CCA advantage of `redAno` (`hop_ano`).

The three reductions make no decapsulation query. `TweakHides` follows from the tweaks acting
transitively on the spending keys (`tweakHides_of_transitive`), as secp256k1's scalars do.

On the suite's own terms (`UnlinkabilityBound`), the bound holds for every suite cited in the
standard model (`unlinkabilityBound_ofCited`): ML-KEM-1024's suite and the toy suites.

The game here runs a suite's KEM as its function form (`s.kem`), so for X-Wing it runs the
combiner as a function. `UnlinkabilityROM.lean` runs the game with a KEM that queries a random
oracle beside the derivation oracle, and proves the same bound for X-Wing's suite with the
combiner as the oracle (`UnlinkROM.xwing_unlinkability`, `UnlinkROM.xwingSuite_unlinkability`).

`UnlinkabilityMulti.lean` extends the bound to `n` payments to one of the two receivers, by a
hybrid over the payments (`UnlinkMulti.multi_unlinkability`).

NOT PROVED: the quantum random oracle model. An adversary that may also query the receivers' scans
is handled for one payment in `UnlinkabilityScan.lean` (`UnlinkScan.scan_unlinkability`), with
scans of the challenge ciphertext refused after the challenge; for `n` payments it is not proved.
-/
import Privacy.XWingANO

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

section Unlinkability

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type)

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

/-- The derivation queries of the adversary's oracle. -/
def isDerive {ι : Type} : ℕ ⊕ ι → Bool
  | .inr _ => true
  | _ => false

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

/-- Two Boolean programs are within `δ` if every event of the first is at most `δ` more likely
than in the second. -/
theorem boolDist_le_of_le (p q : ProbComp Bool) (δ : ℝ≥0∞)
    (h : ∀ P : Bool → Prop, Pr{let x ← p}[P x] ≤ Pr{let x ← q}[P x] + δ) :
    𝒟[p].boolDist 𝒟[q] ≤ δ := by
  unfold Measure.boolDist
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton, ENNReal.absDiff_le_iff]
  refine ⟨h (· = true), ?_⟩
  have hf := h (· = false)
  have hc : ∀ r : ProbComp Bool, Pr{let x ← r}[x = false] = 1 - Pr{let x ← r}[x = true] :=
    fun r => by
      rw [← prEvent_not_eq_one_sub]
      exact prEvent_congr_of_support _ _ _ fun x _ => by cases x <;> simp
  rw [hc, hc] at hf
  have ha : Pr{let x ← p}[x = true] ≤ 1 := prEvent_le_one _
  have hb : Pr{let x ← q}[x = true] ≤ 1 := prEvent_le_one _
  refine ENNReal.le_of_add_le_add_right (a := 1 - Pr{let x ← p}[x = true])
    (ENNReal.sub_ne_top ENNReal.one_ne_top) ?_
  calc Pr{let x ← q}[x = true] + (1 - Pr{let x ← p}[x = true])
      ≤ Pr{let x ← q}[x = true] + (1 - Pr{let x ← q}[x = true] + δ) := add_le_add le_rfl hf
    _ = 1 + δ := by rw [← add_assoc, add_tsub_cancel_of_le hb]
    _ = Pr{let x ← p}[x = true] + δ + (1 - Pr{let x ← p}[x = true]) := by
      rw [add_right_comm, add_tsub_cancel_of_le ha]

/-- **The derivation step.** Replacing the derived tweak and tag by fresh ones moves the
experiment by at most `(q₁ + q₂) / |SS|`. -/
theorem hop_hit [Fintype s.kem.SS] (A : UnlinkAdversary s S Tag) (b : Bool) (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDerive t = true) q₂) :
    𝒟[randExp s S Tag A b].boolDist 𝒟[idealExp s S Tag A b]
      ≤ (q₁ + q₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹ :=
  boolDist_le_of_le _ _ _ (hit_le s S Tag A b q₁ q₂ hpre hpost)

/-! ## Hop 3: the stealth key made independent of the receiver -/

/-- The tweak hides the spending key: with a uniform tweak and tag, the tag and the tweaked key
have one distribution whatever the spending key. `tweakHides_of_transitive` derives it from the
tweaks acting transitively on the spending keys. -/
def TweakHides : Prop :=
  ∀ P P' : S.Pub, ((fun d : S.Tweak × Tag => (d.2, S.tweakPub P d.1)) <$> ($ᵗ (S.Tweak × Tag)))
    =ᵈ ((fun d : S.Tweak × Tag => (d.2, S.tweakPub P' d.1)) <$> ($ᵗ (S.Tweak × Tag)))

omit [SampleableType S.Priv] in
/-- The tweak hides the spending key if, for any two spending keys, a bijection of the tweaks
carries one's tweaked keys onto the other's. A finite group acting transitively gives one: for
secp256k1, with `P = p * G` and `P' = p' * G`, the map `t ↦ t + p - p'` sends `P + t * G` to
`P' + (t + p - p') * G = P + t * G`. That needs the tweak uniform on all of `ZMod N`; the suites
draft's range check makes it uniform on `[1, N - 1]`, within `1/N` of that in statistical
distance per payment, a term the theorems here do not carry. -/
theorem tweakHides_of_transitive
    (hσ : ∀ P P' : S.Pub, ∃ σ : S.Tweak → S.Tweak, Function.Bijective σ ∧
      ∀ t, S.tweakPub P' (σ t) = S.tweakPub P t) :
    TweakHides S Tag := by
  intro P P'
  obtain ⟨σ, hb, hσ⟩ := hσ P P'
  have h0 := SampleableType.map_uniformSample_evalDistEq_of_bijective
    (α := S.Tweak × Tag) (hb.prodMap Function.bijective_id)
  have h1 := EvalDistEq.map_congr (fun d : S.Tweak × Tag => (d.2, S.tweakPub P' d.1)) h0
  rw [Functor.map_map] at h1
  simpa only [Prod.map_fst, Prod.map_snd, id, hσ] using h1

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

/-- A cited suite's shared secrets have the KEM's equality. -/
instance ofCited_decEqSS (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] [DecidableEq K.SS] (h : K.Correct) (ic ac : String) :
    DecidableEq (ERCSuite.ofCited K h ic ac).kem.SS :=
  inferInstanceAs (DecidableEq K.SS)

/-- A cited suite's shared secrets are the KEM's finite type. -/
instance ofCited_fintypeSS (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] [Fintype K.SS] (h : K.Correct) (ic ac : String) :
    Fintype (ERCSuite.ofCited K h ic ac).kem.SS :=
  inferInstanceAs (Fintype K.SS)

/-- **The bound holds for every suite cited in the standard model** (`ERCSuite.ofCited`:
ML-KEM-1024's suite and the toy suites), with the reductions `redInd` and `redAno`, when the
tweak hides the spending key. -/
theorem unlinkabilityBound_ofCited (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] [DecidableEq K.SS] [Fintype K.SS] (h : K.Correct) (ic ac : String)
    (hT : TweakHides S Tag) :
    UnlinkabilityBound (ERCSuite.ofCited K h ic ac) S Tag
      (fun b A => redInd (ERCSuite.ofCited K h ic ac) S Tag b A)
      (redAno (ERCSuite.ofCited K h ic ac) S Tag) := by
  intro A q₁ q₂ hpre hpost
  refine (unlinkability (ERCSuite.ofCited K h ic ac) S Tag hT A q₁ q₂ hpre hpost).trans
    (le_of_eq ?_)
  change _ = (_ + 0) + (_ + 0) + _ + (_ + 0)
  simp only [add_zero]
  rfl

end Unlinkability

end PQSAP
