/-
Privacy/UnlinkabilityROM.lean -- receiver unlinkability for one payment (`Unlinkability.lean`)
for a KEM in the random oracle model, whose algorithms query an oracle `D →ₒ R`, and its
instance for X-Wing's suite, whose KEM queries the combiner's oracle.

The game (`unlinkGameR`) is `unlinkGame` with the KEM run as a `KEMScheme` over
`unifSpec + (D →ₒ R)` and the adversary (`UnlinkAdversaryR`) given that oracle beside the
derivation oracle. The derivations are lazily sampled inside (`innerSecond`) and the model's
oracle outside, by `ProbCompRuntime.rom`; the advantage (`unlinkAdvantageR`) is the game's
Boolean bias.

PROVED (`unlinkabilityR`): for a KEM whose key generation makes no oracle query
(`kem.keygen = liftM kg`), a spend scheme whose tweak hides the spending key (`TweakHides`), and
every adversary `A` whose two phases make at most `q₁` and `q₂` derivation queries,

  unlinkAdvantageR A ≤ IND-CCA(redIndR true A) + IND-CCA(redIndR false A)
                       + 2 (q₁ + q₂) / |SS| + ANO-CCA(redAnoR A),

each advantage VCVio's game in the random oracle model (`ProbCompRuntime.rom (D →ₒ R)`). The
hops are those of `unlinkability`:

  1. `realR b`, the game with the receiver fixed (`unlinkAdvantageR_eq`);
  2. `randR b`, the derivations read at a uniform secret: the IND-CCA advantage of `redIndR b`
     (`hop_indR`);
  3. `idealR b`, the derivations fresh: at most `(q₁ + q₂) / |SS|` (`hop_hitR`). VCVio's
     hidden-seed lemma has one public oracle; `nest_swap` shows that the two lazily sampled
     oracles can be run in either order, and with the model's oracle inside the lemma applies
     with the derivation oracle as the public one (`hs_leR`);
  4. `anoTR b`, the stealth key from receiver 0's spending key, equal in distribution under
     `TweakHides` (`hop_tweakR`); the distance between the receivers is the ANO-CCA advantage of
     `redAnoR` (`hop_anoR`).

The three reductions pass the adversary's queries to the model's oracle through to their own
oracle, sample the derivations themselves, and make no decapsulation query.

PROVED (`xwing_unlinkability`, `xwingSuite_unlinkability`): the bound for `xwingRO`, the scheme
of `xwingSuite`'s model, with the combiner's oracle as `D →ₒ R` and `SS` X-Wing's key type; and
the same with the IND-CCA and ANO-CCA terms bounded by the suite's fields `ind_cca` and
`ano_cca`. Those rest on X-Wing's IND-CCA from either half and on ML-KEM's open anonymity
(`openAnoAdvantage`), which `OpenAno.lean` bounds by ML-KEM's IND-CCA, ANO-CCA and rejection
pseudorandomness.

`UnlinkabilityMulti.lean` extends both bounds to `n` payments to one of the two receivers
(`UnlinkMulti.multi_unlinkabilityR`, `UnlinkMulti.xwing_multi_unlinkability`,
`UnlinkMulti.xwingSuite_multi_unlinkability`).

NOT PROVED: the quantum random oracle model, as in `Unlinkability.lean`. An adversary that may also
query the receivers' scans is handled for one payment in `UnlinkabilityScanROM.lean`. The game
runs X-Wing's combiner as the random oracle, not as SHA3-256.
-/
import Privacy.Unlinkability
import Privacy.XWingSuite

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace UnlinkROM

/-! ## Two lazily sampled random oracles, nested in either order -/

section Nest

variable {D₁ R₁ D₂ R₂ : Type} [DecidableEq D₁] [DecidableEq D₂] [SampleableType R₁]
  [SampleableType R₂]

/-- The second oracle lazily sampled on a cache, the first oracle and coins passed through. -/
noncomputable def innerSecond :
    QueryImpl ((unifSpec + (D₁ →ₒ R₁)) + (D₂ →ₒ R₂))
      (StateT (D₂ →ₒ R₂).QueryCache (OracleComp (unifSpec + (D₁ →ₒ R₁)))) :=
  QueryImpl.add (fun t => StateT.lift (query (spec := unifSpec + (D₁ →ₒ R₁)) t :
      OracleComp (unifSpec + (D₁ →ₒ R₁)) _))
    fun x => StateT.mk fun c =>
      (liftM (((D₂ →ₒ R₂).randomOracle x).run c) : OracleComp (unifSpec + (D₁ →ₒ R₁)) _)

/-- The first oracle lazily sampled on a cache, the second oracle and coins passed through. -/
noncomputable def innerFirst :
    QueryImpl ((unifSpec + (D₁ →ₒ R₁)) + (D₂ →ₒ R₂))
      (StateT (D₁ →ₒ R₁).QueryCache (OracleComp (unifSpec + (D₂ →ₒ R₂)))) :=
  QueryImpl.add
    (QueryImpl.add (fun n => StateT.lift (query (spec := unifSpec + (D₂ →ₒ R₂)) (.inl n) :
        OracleComp (unifSpec + (D₂ →ₒ R₂)) _))
      fun t => StateT.mk fun c =>
        (liftM (((D₁ →ₒ R₁).randomOracle t).run c) : OracleComp (unifSpec + (D₂ →ₒ R₂)) _))
    fun x => StateT.lift (query (spec := unifSpec + (D₂ →ₒ R₂)) (.inr x) :
      OracleComp (unifSpec + (D₂ →ₒ R₂)) _)

omit [DecidableEq D₂] [SampleableType R₂] in
/-- A coin flip, mapped, in the random oracle model: the cache stays. -/
theorem rom_coin_map {β : Type} (n : ℕ) (f : Fin (n + 1) → β) (c : (D₁ →ₒ R₁).QueryCache) :
    (simulateQ (D₁ →ₒ R₁).romImpl (f <$> (query (spec := unifSpec + (D₁ →ₒ R₁)) (.inl n) :
        OracleComp (unifSpec + (D₁ →ₒ R₁)) _))).run c
      = (fun u => (f u, c)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rw [simulateQ_map, StateT.run_map]
  erw [simulateQ_spec_query, roSim.run_apply_inl]
  simp only [Functor.map_map]

omit [DecidableEq D₂] [SampleableType R₂] in
/-- A query to the random oracle, mapped. -/
theorem rom_query_map {β : Type} (t : D₁) (f : R₁ → β) (c : (D₁ →ₒ R₁).QueryCache) :
    (simulateQ (D₁ →ₒ R₁).romImpl (f <$> (query (spec := unifSpec + (D₁ →ₒ R₁)) (.inr t) :
        OracleComp (unifSpec + (D₁ →ₒ R₁)) _))).run c
      = (fun z => (f z.1, z.2)) <$> ((D₁ →ₒ R₁).randomOracle t).run c := by
  rw [simulateQ_map, StateT.run_map]
  erw [simulateQ_spec_query]
  rfl

omit [DecidableEq D₂] [SampleableType R₂] in
/-- A query to the random oracle. -/
theorem rom_query (t : D₁) (c : (D₁ →ₒ R₁).QueryCache) :
    (simulateQ (D₁ →ₒ R₁).romImpl (query (spec := unifSpec + (D₁ →ₒ R₁)) (.inr t) :
        OracleComp (unifSpec + (D₁ →ₒ R₁)) _)).run c
      = ((D₁ →ₒ R₁).randomOracle t).run c := by
  erw [simulateQ_spec_query]
  rfl

/-- **The two oracles commute.** Sampling the second oracle inside and the first outside gives
the run of sampling the first inside and the second outside, the two caches swapped. -/
theorem nest_swap {α : Type} (X : OracleComp ((unifSpec + (D₁ →ₒ R₁)) + (D₂ →ₒ R₂)) α)
    (c₁ : (D₁ →ₒ R₁).QueryCache) (c₂ : (D₂ →ₒ R₂).QueryCache) :
    (simulateQ (D₁ →ₒ R₁).romImpl ((simulateQ innerSecond X).run c₂)).run c₁
      = (fun z => ((z.1.1, z.2), z.1.2)) <$>
          (simulateQ (D₂ →ₒ R₂).romImpl ((simulateQ innerFirst X).run c₁)).run c₂ := by
  induction X using OracleComp.inductionOn generalizing c₁ c₂ with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind] at ih ⊢
    rcases t with (n | t) | x
    · have h1 : (innerSecond (D₂ := D₂) (R₂ := R₂) (Sum.inl (Sum.inl n))).run c₂
          = (fun u => (u, c₂)) <$> (query (spec := unifSpec + (D₁ →ₒ R₁)) (.inl n) :
            OracleComp (unifSpec + (D₁ →ₒ R₁)) _) := by
        simp [innerSecond, QueryImpl.add, StateT.run_lift, bind_pure_comp]
      have h2 : (innerFirst (D₁ := D₁) (R₁ := R₁) (Sum.inl (Sum.inl n))).run c₁
          = (fun u => (u, c₁)) <$> (query (spec := unifSpec + (D₂ →ₒ R₂)) (.inl n) :
            OracleComp (unifSpec + (D₂ →ₒ R₂)) _) := by
        simp [innerFirst, QueryImpl.add, StateT.run_lift, bind_pure_comp]
      rw [h1, h2, rom_coin_map, rom_coin_map, bind_map_left, bind_map_left]
      exact bind_congr fun u => ih u c₁ c₂
    · have h1 : (innerSecond (D₂ := D₂) (R₂ := R₂) (Sum.inl (Sum.inr t))).run c₂
          = (fun u => (u, c₂)) <$> (query (spec := unifSpec + (D₁ →ₒ R₁)) (.inr t) :
            OracleComp (unifSpec + (D₁ →ₒ R₁)) _) := by
        simp [innerSecond, QueryImpl.add, StateT.run_lift, bind_pure_comp]
      have h2 : (innerFirst (D₁ := D₁) (R₁ := R₁) (Sum.inl (Sum.inr t))).run c₁
          = (liftM (((D₁ →ₒ R₁).randomOracle t).run c₁) : OracleComp (unifSpec + (D₂ →ₒ R₂)) _) :=
        rfl
      rw [h1, h2, rom_query_map, bind_map_left, OracleSpec.simulateQ_romImpl_liftM_run,
        bind_map_left]
      exact bind_congr fun z => ih z.1 z.2 c₂
    · have h1 : (innerSecond (D₁ := D₁) (R₁ := R₁) (Sum.inr x)).run c₂
          = (liftM (((D₂ →ₒ R₂).randomOracle x).run c₂) : OracleComp (unifSpec + (D₁ →ₒ R₁)) _) :=
        rfl
      have h2 : (innerFirst (D₂ := D₂) (R₂ := R₂) (Sum.inr x)).run c₁
          = (fun u => (u, c₁)) <$> (query (spec := unifSpec + (D₂ →ₒ R₂)) (.inr x) :
            OracleComp (unifSpec + (D₂ →ₒ R₂)) _) := by
        simp [innerFirst, QueryImpl.add, StateT.run_lift, bind_pure_comp]
      rw [h1, h2, rom_query_map, bind_map_left, OracleSpec.simulateQ_romImpl_liftM_run,
        bind_map_left]
      exact bind_congr fun z => ih z.1 c₁ z.2

end Nest

/-! ## Rewriting under the random oracle model's runtime -/

section RomRun

variable {D : Type} [DecidableEq D] {R : Type} [SampleableType R]

/-- Two continuations with the same distribution from every cache give the same distribution
after a common prefix. -/
theorem rom_congr {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α)
    (f g : α → OracleComp (unifSpec + (D →ₒ R)) Bool) (s : (D →ₒ R).QueryCache)
    (h : ∀ a s', 𝒟[(simulateQ (D →ₒ R).romImpl (f a)).run' s']
      = 𝒟[(simulateQ (D →ₒ R).romImpl (g a)).run' s']) :
    𝒟[(simulateQ (D →ₒ R).romImpl (oa >>= f)).run' s]
      = 𝒟[(simulateQ (D →ₒ R).romImpl (oa >>= g)).run' s] := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
  simpa only [StateT.run'_eq] using h z.1 z.2

/-- A coin flip whose value is never used drops out. -/
theorem rom_drop {γ : Type} (p : ProbComp γ) (oa : OracleComp (unifSpec + (D →ₒ R)) Bool)
    (s : (D →ₒ R).QueryCache) :
    𝒟[(simulateQ (D →ₒ R).romImpl ((liftM p : OracleComp (unifSpec + (D →ₒ R)) γ) >>= fun _ =>
        oa)).run' s] = 𝒟[(simulateQ (D →ₒ R).romImpl oa).run' s] := by
  rw [AnoROM.run'_liftM_bind]
  exact OracleComp.evalDist_bind_const _ _

/-- Two lifted coin flips at the start can be swapped. -/
theorem rom_swap {γ δ : Type} (p : ProbComp γ) (q : ProbComp δ)
    (f : γ → δ → OracleComp (unifSpec + (D →ₒ R)) Bool) (s : (D →ₒ R).QueryCache) :
    𝒟[(simulateQ (D →ₒ R).romImpl ((liftM p : OracleComp (unifSpec + (D →ₒ R)) γ) >>= fun a =>
        (liftM q : OracleComp (unifSpec + (D →ₒ R)) δ) >>= fun b => f a b)).run' s]
      = 𝒟[(simulateQ (D →ₒ R).romImpl ((liftM q : OracleComp (unifSpec + (D →ₒ R)) δ) >>= fun b =>
        (liftM p : OracleComp (unifSpec + (D →ₒ R)) γ) >>= fun a => f a b)).run' s] := by
  simp only [AnoROM.run'_liftM_bind]
  exact evalDist_bind_bind_swap_of_uniform _ _ _

end RomRun

/-! ## The hidden-seed step beside a second oracle

The challenge's derivations are read at a uniform secret `u` in one experiment and drawn fresh in
the other. VCVio's hidden-seed lemma bounds the difference when the derivation oracle is the only
oracle. Here the model's oracle runs beside it; `nest_swap` moves the model's oracle inside, where
the hidden-seed lemma counts it as part of the program. -/

section HiddenSeedR

variable {D : Type} [DecidableEq D] {R : Type} [SampleableType R]
  {SS T : Type} [DecidableEq SS] [SampleableType T]

/-- Coins, the oracle `D →ₒ R`, and the oracle `SS →ₒ T`. -/
abbrev VSpec (D R SS T : Type) := (unifSpec + (D →ₒ R)) + (SS →ₒ T)

/-- A computation with coins and the oracle `D →ₒ R`, the oracle `SS →ₒ T` beside it. -/
def liftV {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) : OracleComp (VSpec D R SS T) α :=
  simulateQ (fun t => (query (spec := VSpec D R SS T) (.inl t) : OracleComp (VSpec D R SS T) _)) oa

omit [DecidableEq D] [SampleableType R] in
/-- A lifted computation runs as itself when `SS →ₒ T` is sampled inside, the cache unchanged. -/
theorem liftV_second {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α)
    (c : (SS →ₒ T).QueryCache) :
    (simulateQ innerSecond (liftV (SS := SS) (T := T) oa)).run c = (·, c) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => simp [liftV]
  | query_bind t k ih =>
    simp only [liftV, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind] at ih ⊢
    have h : (simulateQ (innerSecond (D₁ := D) (R₁ := R))
        (query (spec := VSpec D R SS T) (.inl t) : OracleComp (VSpec D R SS T) _)).run c
        = (fun u => (u, c)) <$> (query (spec := unifSpec + (D →ₒ R)) t :
          OracleComp (unifSpec + (D →ₒ R)) _) := by
      erw [simulateQ_spec_query]
      simp [innerSecond, QueryImpl.add, StateT.run_lift, bind_pure_comp]
    erw [h, bind_map_left]
    exact bind_congr fun u => ih u c

/-- With `D →ₒ R` sampled inside and `SS →ₒ T` outside, a lifted computation leaves the outer
cache unchanged. -/
theorem liftV_first {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α)
    (c₁ : (D →ₒ R).QueryCache) (C : (SS →ₒ T).QueryCache) :
    (simulateQ (SS →ₒ T).romImpl
        ((simulateQ innerFirst (liftV (SS := SS) (T := T) oa)).run c₁)).run C
      = (fun z => (z, C)) <$> (simulateQ (D →ₒ R).romImpl oa).run c₁ := by
  induction oa using OracleComp.inductionOn generalizing c₁ C with
  | pure a => simp [liftV]
  | query_bind t k ih =>
    simp only [liftV, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind] at ih ⊢
    rcases t with n | x
    · have h1 : (simulateQ (innerFirst (D₁ := D) (R₁ := R))
          (query (spec := VSpec D R SS T) (.inl (.inl n)) : OracleComp (VSpec D R SS T) _)).run c₁
          = (fun u => (u, c₁)) <$> (query (spec := unifSpec + (SS →ₒ T)) (.inl n) :
            OracleComp (unifSpec + (SS →ₒ T)) _) := by
        erw [simulateQ_spec_query]
        simp [innerFirst, QueryImpl.add, StateT.run_lift, bind_pure_comp]
      have h2 : ((D →ₒ R).romImpl (Sum.inl n)).run c₁
          = (fun u => (u, c₁)) <$> (unifSpec.query n : ProbComp _) := by
        change (unifFwdImpl (D →ₒ R) n).run c₁ = _
        rw [unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM, bind_pure_comp]
        rfl
      erw [h1]
      rw [rom_coin_map, h2, bind_map_left, bind_map_left]
      exact bind_congr fun u => ih u c₁ C
    · have h1 : (simulateQ (innerFirst (D₁ := D) (R₁ := R))
          (query (spec := VSpec D R SS T) (.inl (.inr x)) : OracleComp (VSpec D R SS T) _)).run c₁
          = (liftM (((D →ₒ R).randomOracle x).run c₁) : OracleComp (unifSpec + (SS →ₒ T)) _) := by
        erw [simulateQ_spec_query]
        rfl
      erw [h1]
      rw [OracleSpec.simulateQ_romImpl_liftM_run, OracleSpec.romImpl_apply_inr, bind_map_left]
      exact bind_congr fun z => ih z.1 z.2 C

omit [DecidableEq SS] [SampleableType T] in
/-- A query to `SS →ₒ T` passes through when `D →ₒ R` is sampled inside. -/
theorem innerFirst_derive (x : SS) (c : (D →ₒ R).QueryCache) :
    (simulateQ (innerFirst (D₁ := D) (R₁ := R))
        (query (spec := VSpec D R SS T) (.inr x) : OracleComp (VSpec D R SS T) _)).run c
      = (fun d => (d, c)) <$> (query (spec := unifSpec + (SS →ₒ T)) (.inr x) :
          OracleComp (unifSpec + (SS →ₒ T)) _) := by
  erw [simulateQ_spec_query]
  simp [innerFirst, QueryImpl.add, StateT.run_lift, bind_pure_comp]

/-- A program run with `SS →ₒ T` sampled inside and `D →ₒ R` outside, both from empty caches. -/
noncomputable def runN {α : Type} (X : OracleComp (VSpec D R SS T) α) : ProbComp α :=
  (simulateQ (D →ₒ R).romImpl ((simulateQ innerSecond X).run' ∅)).run' ∅

/-- A program run with `D →ₒ R` sampled inside and `SS →ₒ T` outside, both from empty caches. -/
noncomputable def runB {α : Type} (X : OracleComp (VSpec D R SS T) α) : ProbComp α :=
  (simulateQ (SS →ₒ T).romImpl ((simulateQ innerFirst X).run' ∅)).run' ∅

/-- The two orders give the same program. -/
theorem runN_eq_runB {α : Type} (X : OracleComp (VSpec D R SS T) α) : runN X = runB X := by
  unfold runN runB
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, nest_swap, Functor.map_map]

/-- The uniform secret as VCVio's hidden seed for `SS →ₒ T`: its one derivation is the oracle at
the seed. -/
def seedR : SecretEncoding (SS →ₒ T) SS Unit T where
  enc u _ := u
  range_eq _ _ := rfl
  injective _ _ _ _ := rfl

/-- Coins, the public oracle `SS →ₒ T`, and one derivation. -/
abbrev uSpecR (SS T : Type) := (SS →ₒ T).withDerivations Unit T

/-- A program with coins and `SS →ₒ T`, lifted into the derivation world. -/
noncomputable def liftUR {α : Type} (oa : OracleComp (unifSpec + (SS →ₒ T)) α) :
    OracleComp (uSpecR SS T) α :=
  simulateQ ((SS →ₒ T).withDerivationsLift Unit T) oa

omit [DecidableEq D] [SampleableType R] in
theorem real_liftUR (u : SS) {α : Type} (oa : OracleComp (unifSpec + (SS →ₒ T)) α) :
    simulateQ ((seedR (SS := SS) (T := T)).realImpl u) (liftUR oa)
      = simulateQ (SS →ₒ T).romImpl oa := by
  rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose, liftUR]
  congr 1
  rw [← QueryImpl.simulateQ_compose, SecretEncoding.deriveImpl_comp_withDerivationsLift,
    simulateQ_id']

omit [DecidableEq D] [SampleableType R] in
theorem real_deriveUR (u : SS) (c : (SS →ₒ T).QueryCache) :
    (simulateQ ((seedR (SS := SS) (T := T)).realImpl u)
      (query (spec := uSpecR SS T) (.inr ()) : OracleComp (uSpecR SS T) T)).run c
      = ((SS →ₒ T).randomOracle u).run c := by
  erw [simulateQ_spec_query, SecretEncoding.realImpl_run_derive]
  exact id_map _

omit [DecidableEq D] [SampleableType R] in
theorem ideal_liftUR {α : Type} (oa : OracleComp (unifSpec + (SS →ₒ T)) α)
    (C : (SS →ₒ T).QueryCache) (E : (Unit →ₒ T).QueryCache) :
    (simulateQ (SecretEncoding.idealImpl (SS →ₒ T) Unit T) (liftUR oa)).run (C, E)
      = (fun z => (z.1, (z.2, E))) <$> (simulateQ (SS →ₒ T).romImpl oa).run C := by
  induction oa using OracleComp.inductionOn generalizing C with
  | pure a => simp [liftUR]
  | query_bind t k ih =>
    simp only [liftUR, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind] at ih ⊢
    rcases t with n | x
    · have h1 : (simulateQ (SecretEncoding.idealImpl (SS →ₒ T) Unit T)
            ((SS →ₒ T).withDerivationsLift Unit T (Sum.inl n))).run (C, E)
          = (fun u => (u, (C, E))) <$> (unifSpec.query n : ProbComp _) := by
        erw [simulateQ_spec_query]
        rfl
      have h2 : ((SS →ₒ T).romImpl (Sum.inl n)).run C
          = (fun u => (u, C)) <$> (unifSpec.query n : ProbComp _) := by
        change (unifFwdImpl (SS →ₒ T) n).run C = _
        rw [unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM, bind_pure_comp]
        rfl
      rw [h1, h2, bind_map_left, bind_map_left]
      exact bind_congr fun u => ih u C
    · have h1 : (simulateQ (SecretEncoding.idealImpl (SS →ₒ T) Unit T)
            ((SS →ₒ T).withDerivationsLift Unit T (Sum.inr x))).run (C, E)
          = (fun z => (z.1, (z.2, E))) <$> ((SS →ₒ T).randomOracle x).run C := by
        erw [simulateQ_spec_query]
        rfl
      rw [h1, OracleSpec.romImpl_apply_inr, bind_map_left]
      exact bind_congr fun z => ih z.1 z.2

omit [DecidableEq D] [SampleableType R] in
theorem ideal_deriveUR (C : (SS →ₒ T).QueryCache) :
    (simulateQ (SecretEncoding.idealImpl (SS →ₒ T) Unit T)
      (query (spec := uSpecR SS T) (.inr ()) : OracleComp (uSpecR SS T) T)).run (C, ∅)
      = (fun d => (d, (C, (∅ : (Unit →ₒ T).QueryCache).cacheQuery () d))) <$> ($ᵗ T) := by
  erw [simulateQ_spec_query]
  change (fun z => (z.1, (C, z.2))) <$> ((Unit →ₒ T).randomOracle ()).run ∅ = _
  rw [randomOracle.run_eq]
  simp only [QueryCache.empty_apply, bind_pure_comp, Functor.map_map]

/-- The challenge with its derivation read from `SS →ₒ T` at `u`. -/
def chalReal {β : Type} (pre : OracleComp (VSpec D R SS T) β)
    (post : β → T → OracleComp (VSpec D R SS T) Bool) (u : SS) : OracleComp (VSpec D R SS T) Bool :=
  pre >>= fun z => (query (spec := VSpec D R SS T) (.inr u) : OracleComp (VSpec D R SS T) T) >>=
    post z

/-- The challenge with its derivation drawn fresh. -/
def chalIdeal {β : Type} (pre : OracleComp (VSpec D R SS T) β)
    (post : β → T → OracleComp (VSpec D R SS T) Bool) : OracleComp (VSpec D R SS T) Bool :=
  pre >>= fun z => liftV (liftM ($ᵗ T) : OracleComp (unifSpec + (D →ₒ R)) T) >>= post z

/-- Both challenges as one program in the derivation world, `D →ₒ R` sampled inside. -/
noncomputable def hsG {β : Type} (pre : OracleComp (VSpec D R SS T) β)
    (post : β → T → OracleComp (VSpec D R SS T) Bool) : OracleComp (uSpecR SS T) Bool := do
  let z ← liftUR ((simulateQ (innerFirst (D₁ := D) (R₁ := R)) pre).run ∅)
  let d ← (query (spec := uSpecR SS T) (.inr ()) : OracleComp (uSpecR SS T) T)
  liftUR ((simulateQ innerFirst (post z.1 d)).run' z.2)

theorem hsG_real {β : Type} (pre : OracleComp (VSpec D R SS T) β)
    (post : β → T → OracleComp (VSpec D R SS T) Bool) (u : SS) :
    (fun z => z.1) <$> (simulateQ ((seedR (SS := SS) (T := T)).realImpl u) (hsG pre post)).run ∅
      = runB (chalReal pre post u) := by
  simp only [hsG, runB, chalReal, simulateQ_bind, StateT.run_bind, StateT.run'_eq, real_liftUR,
    real_deriveUR, innerFirst_derive, simulateQ_map, StateT.run_map, map_bind, bind_map_left,
    Functor.map_map, rom_query]
  rfl

theorem hsG_ideal {β : Type} (pre : OracleComp (VSpec D R SS T) β)
    (post : β → T → OracleComp (VSpec D R SS T) Bool) :
    (fun z => z.1) <$>
        (simulateQ (SecretEncoding.idealImpl (SS →ₒ T) Unit T) (hsG pre post)).run (∅, ∅)
      = runB (chalIdeal pre post) := by
  simp only [hsG, runB, chalIdeal, simulateQ_bind, StateT.run_bind, StateT.run'_eq, ideal_liftUR,
    ideal_deriveUR, liftV_first, OracleSpec.simulateQ_romImpl_liftM_run, simulateQ_map,
    StateT.run_map, map_bind, bind_map_left, Functor.map_map]

omit [DecidableEq D] [SampleableType R] [DecidableEq SS] [SampleableType T] in
theorem liftUR_bound {α : Type} (oa : OracleComp (unifSpec + (SS →ₒ T)) α) (n : ℕ)
    (h : IsQueryBoundP oa (fun t => t.isRight = true) n) :
    IsQueryBoundP (liftUR oa) (fun t => XWingROM.pubQ t = true) n := by
  have hstep : ∀ t : (unifSpec + (SS →ₒ T)).Domain,
      IsQueryBoundP ((SS →ₒ T).withDerivationsLift Unit T t) (fun t => XWingROM.pubQ t = true)
        (if t.isRight then 1 else 0) := by
    rintro (n | x)
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.pubQ] at h
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp
  have := h.simulateQ_of_step_le (cost := 1) (fun t ht => by simpa [ht] using hstep t)
    (fun t ht => by simpa [ht] using hstep t)
  unfold liftUR
  simpa using this

omit [DecidableEq SS] [SampleableType T] in
/-- Sampling `D →ₒ R` inside keeps the count of queries to `SS →ₒ T`. -/
theorem innerFirst_bound {α : Type} (X : OracleComp (VSpec D R SS T) α) (n : ℕ)
    (h : IsQueryBoundP X (fun t => t.isRight = true) n) (c : (D →ₒ R).QueryCache) :
    IsQueryBoundP ((simulateQ (innerFirst (D₁ := D) (R₁ := R)) X).run c)
      (fun t => t.isRight = true) n := by
  refine h.simulateQ_run_of_step ?_ ?_ c
  · rintro ((m | d) | x) ht s
    · simp at ht
    · simp at ht
    · change IsQueryBoundP ((StateT.lift (query (spec := unifSpec + (SS →ₒ T)) (.inr x) :
        OracleComp (unifSpec + (SS →ₒ T)) _)).run s) _ 1
      rw [StateT.run_lift]
      exact isQueryBoundP_bind (p := fun t : ℕ ⊕ SS => t.isRight = true) (n := 1) (m := 0)
        ((isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos) fun _ _ => isQueryBoundP_pure _ _ _
  · rintro ((m | d) | x) ht s
    · change IsQueryBoundP ((StateT.lift (query (spec := unifSpec + (SS →ₒ T)) (.inl m) :
        OracleComp (unifSpec + (SS →ₒ T)) _)).run s) _ 0
      rw [StateT.run_lift]
      exact isQueryBoundP_bind (p := fun t : ℕ ⊕ SS => t.isRight = true) (n := 0) (m := 0)
        ((isQueryBoundP_query_iff _ _ 0).2 fun h => by simp at h) fun _ _ => isQueryBoundP_pure _ _ _
    · change IsQueryBoundP (liftM (((D →ₒ R).randomOracle d).run s) :
        OracleComp (unifSpec + (SS →ₒ T)) _) _ 0
      exact isQueryBoundP_liftM_isRight _
    · simp at ht

omit [DecidableEq SS] [SampleableType T] in
/-- If `pre` and `post` make at most `q₁` and `q₂` queries to `SS →ₒ T`, the program asks the
public oracle at most `q₁ + q₂` times; its one derivation query is not charged. -/
theorem hsG_bound {β : Type} (pre : OracleComp (VSpec D R SS T) β)
    (post : β → T → OracleComp (VSpec D R SS T) Bool) (q₁ q₂ : ℕ)
    (hpre : IsQueryBoundP pre (fun t => t.isRight = true) q₁)
    (hpost : ∀ z d, IsQueryBoundP (post z d) (fun t => t.isRight = true) q₂) :
    IsQueryBoundP (hsG pre post) (fun t => XWingROM.pubQ t = true) (q₁ + q₂) := by
  refine (isQueryBoundP_bind (liftUR_bound _ q₁ (innerFirst_bound pre q₁ hpre ∅)) fun z _ =>
    isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 fun h => by simp [XWingROM.pubQ] at h)
      fun d _ => liftUR_bound _ q₂ ?_).mono (by omega)
  rw [StateT.run'_eq]
  exact (isQueryBoundP_map_iff _ _ _).2 (innerFirst_bound _ q₂ (hpost _ _) _)

omit [DecidableEq D] [SampleableType R] [DecidableEq SS] [SampleableType T] in
/-- A lifted computation makes no query to `SS →ₒ T`. -/
theorem liftV_bound {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    IsQueryBoundP (liftV (SS := SS) (T := T) oa) (fun t => t.isRight = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [liftV, isQueryBoundP_pure]
  | query_bind t k ih =>
    simp only [liftV, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map] at ih ⊢
    exact isQueryBoundP_bind (n := 0) (m := 0)
      ((isQueryBoundP_query_iff _ _ 0).2 fun h => by simp at h) fun u _ => ih u

/-- **The hidden-seed step.** An event of the challenge read at a uniform secret is at most the
same event of the challenge with a fresh derivation plus `(q₁ + q₂) / |SS|`, by VCVio's hidden-seed
lemma. -/
theorem hs_leR [Fintype SS] [SampleableType SS] {β : Type} (pre : OracleComp (VSpec D R SS T) β)
    (post : β → T → OracleComp (VSpec D R SS T) Bool) (q₁ q₂ : ℕ)
    (hpre : IsQueryBoundP pre (fun t => t.isRight = true) q₁)
    (hpost : ∀ z d, IsQueryBoundP (post z d) (fun t => t.isRight = true) q₂) (P : Bool → Prop) :
    Pr{let u ← $ᵗ SS; let x ← runN (chalReal pre post u)}[P x]
      ≤ Pr{let x ← runN (chalIdeal pre post)}[P x]
        + (q₁ + q₂ : ℕ) * (Fintype.card SS : ℝ≥0∞)⁻¹ := by
  have hε : ∀ t : SS, Pr{let u ← $ᵗ SS}[t ∈ Set.range ((seedR (SS := SS) (T := T)).enc u)]
      ≤ (Fintype.card SS : ℝ≥0∞)⁻¹ := by
    intro t
    refine le_of_eq_of_le (prEvent_congr _ _ (fun u => u ∈ [t]) fun u => ?_)
      ((SampleableType.prEvent_uniformSample_mem_le [t]).trans_eq (by simp))
    constructor
    · rintro ⟨_, hp⟩
      exact List.mem_singleton.2 hp
    · intro hu
      exact ⟨(), (List.mem_singleton.1 hu)⟩
  have hseed := (seedR (SS := SS) (T := T)).prEvent_realImpl_le_add_mul hε
    (p := fun t => XWingROM.pubQ t = true) (fun _ _ => rfl)
    (hsG_bound pre post q₁ q₂ hpre hpost) (fun _ z => P z.1)
  have hreal : Pr{let u ← $ᵗ SS; let x ← runN (chalReal pre post u)}[P x]
      = Pr{let u ← $ᵗ SS; let z ← (simulateQ ((seedR (SS := SS) (T := T)).realImpl u)
          (hsG pre post)).run ∅}[P z.1] := by
    simp only [runN_eq_runB, ← hsG_real, Functor.map_map]
  have hideal : Pr{let u ← $ᵗ SS; let z ← (simulateQ (SecretEncoding.idealImpl
      (SS →ₒ T) Unit T) (hsG pre post)).run (∅, ∅)}[P z.1]
        = Pr{let x ← runN (chalIdeal pre post)}[P x] := by
    rw [OracleComp.prEvent_bind_const, runN_eq_runB, ← hsG_ideal, Functor.map_map]
  rw [hreal, ← hideal]
  exact hseed

end HiddenSeedR

/-! ## The game -/

section Game

variable {D : Type} [DecidableEq D] {R : Type} [SampleableType R] {SS PK SK CT : Type}
  (S : SpendScheme) (Tag : Type)

/-- The adversary's oracles: coins, the model's random oracle `D →ₒ R`, and the derivations, a
random oracle on the shared secret (the tweak and the view tag). -/
abbrev WSpec (D R SS : Type) (S : SpendScheme) (Tag : Type) :=
  (unifSpec + (D →ₒ R)) + (SS →ₒ (S.Tweak × Tag))

/-- An unlinkability adversary in the random oracle model: as `UnlinkAdversary`, with the
model's random oracle beside the derivations. -/
structure UnlinkAdversaryR (D R SS PK CT : Type) (S : SpendScheme) (Tag : Type) where
  State : Type
  pre : PK × S.Pub → PK × S.Pub → OracleComp (WSpec D R SS S Tag) State
  post : State → CT → Tag → S.Pub → OracleComp (WSpec D R SS S Tag) Bool

variable [DecidableEq CT] [SampleableType SS] [DecidableEq SS] [SampleableType S.Priv]
  [SampleableType (S.Tweak × Tag)]
  (kem : KEMScheme (OracleComp (unifSpec + (D →ₒ R))) SS PK SK CT)

/-- Receiver unlinkability for one payment, for a KEM in the random oracle model: `unlinkGame`
with the suite's KEM run as the model's scheme, which queries the model's random oracle, and the
adversary given that oracle too. -/
noncomputable def unlinkGameR (A : UnlinkAdversaryR D R SS PK CT S Tag) :
    OracleComp (WSpec D R SS S Tag) Bool := do
  let kp₀ ← liftV kem.keygen
  let kp₁ ← liftV kem.keygen
  let sp₀ ← liftV (liftM ($ᵗ S.Priv))
  let sp₁ ← liftV (liftM ($ᵗ S.Priv))
  let st ← A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)
  let b ← liftV (liftM ($ᵗ Bool))
  let e ← liftV (kem.encaps (if b then kp₁.1 else kp₀.1))
  let d ← (query (spec := WSpec D R SS S Tag) (.inr e.2) : OracleComp _ (S.Tweak × Tag))
  let b' ← A.post st e.1 d.2 (S.tweakPub (S.pub (if b then sp₁ else sp₀)) d.1)
  return (b == b')

/-- The unlinkability advantage in the random oracle model: the Boolean bias of the game. -/
noncomputable def unlinkAdvantageR (A : UnlinkAdversaryR D R SS PK CT S Tag) : ℝ≥0∞ :=
  ((ProbCompRuntime.rom (D →ₒ R)).evalDist
    ((simulateQ innerSecond (unlinkGameR S Tag kem A)).run' ∅)).boolBias

/-- One lazily sampled derivation at `k` from cache `c`, as a computation of the model. -/
noncomputable def deriveR (k : SS) (c : (SS →ₒ (S.Tweak × Tag)).QueryCache) :
    OracleComp (unifSpec + (D →ₒ R)) ((S.Tweak × Tag) × (SS →ₒ (S.Tweak × Tag)).QueryCache) :=
  liftM (((SS →ₒ (S.Tweak × Tag)).randomOracle k).run c)

omit [DecidableEq D] [SampleableType R] [DecidableEq CT] [SampleableType SS]
  [SampleableType S.Priv] in
/-- A derivation query runs the lazily sampled derivation oracle. -/
theorem derive_run (x : SS) (c : (SS →ₒ (S.Tweak × Tag)).QueryCache) :
    (simulateQ (innerSecond (D₁ := D) (R₁ := R))
        (query (spec := WSpec D R SS S Tag) (.inr x) : OracleComp (WSpec D R SS S Tag) _)).run c
      = deriveR (D := D) (R := R) S Tag x c := by
  erw [simulateQ_spec_query]
  rfl

/-- The adversary's first phase, its derivations lazily sampled from the empty cache. -/
noncomputable def preRunR (A : UnlinkAdversaryR D R SS PK CT S Tag) (pk0 pk1 : PK)
    (sp0 sp1 : S.Priv) :
    OracleComp (unifSpec + (D →ₒ R)) (A.State × (SS →ₒ (S.Tweak × Tag)).QueryCache) :=
  (simulateQ innerSecond (A.pre (pk0, S.pub sp0) (pk1, S.pub sp1))).run ∅

/-- The adversary's second phase, from the derivation cache the first phase left. -/
noncomputable def postRunR (A : UnlinkAdversaryR D R SS PK CT S Tag) (st : A.State) (c : CT)
    (tag : Tag) (P : S.Pub) (cache : (SS →ₒ (S.Tweak × Tag)).QueryCache) :
    OracleComp (unifSpec + (D →ₒ R)) Bool :=
  (simulateQ innerSecond (A.post st c tag P)).run' cache

/-- The game with receiver `b` paid, the derivations sampled, as a computation of the model. -/
noncomputable def realR (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    OracleComp (unifSpec + (D →ₒ R)) Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let z ← preRunR S Tag A kp0.1 kp1.1 sp0 sp1
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let d ← deriveR S Tag e.2 z.2
  postRunR S Tag A z.1 e.1 d.1.2 (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2

omit [DecidableEq D] [SampleableType R] [DecidableEq CT] [SampleableType SS] in
/-- The game with the bit drawn, as a computation of the model. -/
theorem game_run (A : UnlinkAdversaryR D R SS PK CT S Tag) :
    (simulateQ innerSecond (unlinkGameR S Tag kem A)).run' ∅
      = (do
          let kp0 ← kem.keygen
          let kp1 ← kem.keygen
          let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
          let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
          let z ← preRunR S Tag A kp0.1 kp1.1 sp0 sp1
          return (kp0, kp1, sp0, sp1, z)) >>= fun a =>
        (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool) >>= fun b =>
          (do
            let e ← kem.encaps (if b then a.2.1.1 else a.1.1)
            let d ← deriveR S Tag e.2 a.2.2.2.2.2
            postRunR S Tag A a.2.2.2.2.1 e.1 d.1.2
              (S.tweakPub (S.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1.1) d.2) >>= fun b' =>
            pure (b == b') := by
  simp only [unlinkGameR, preRunR, postRunR, simulateQ_bind, simulateQ_pure, StateT.run'_eq,
    StateT.run_bind, StateT.run_pure, liftV_second, derive_run, map_bind, bind_map_left, bind_assoc,
    pure_bind]
  rfl

omit [DecidableEq CT] [SampleableType SS] in
/-- **The advantage is the distance between the two receivers' experiments.** -/
theorem unlinkAdvantageR_eq (A : UnlinkAdversaryR D R SS PK CT S Tag) :
    unlinkAdvantageR S Tag kem A
      = ((ProbCompRuntime.rom (D →ₒ R)).evalDist (realR S Tag kem A true)).boolDist
          ((ProbCompRuntime.rom (D →ₒ R)).evalDist (realR S Tag kem A false)) := by
  unfold unlinkAdvantageR
  rw [game_run, AnoROM.boolBias_coin]
  congr 2 <;> simp only [realR, bind_assoc, pure_bind]

/-! ## Hop 1: the challenge secret replaced by a uniform one (IND-CCA) -/

/-- `realR` with the derivations read at a uniform secret instead of the encapsulated one. -/
noncomputable def randR (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    OracleComp (unifSpec + (D →ₒ R)) Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let z ← preRunR S Tag A kp0.1 kp1.1 sp0 sp1
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let u ← (liftM ($ᵗ SS) : OracleComp (unifSpec + (D →ₒ R)) SS)
  let d ← deriveR S Tag u z.2
  postRunR S Tag A z.1 e.1 d.1.2 (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2

/-- The IND-CCA reduction for receiver `b`, in the random oracle model: its challenge key is
receiver `b`'s, it generates the other receiver's key and both spending keys, runs the adversary
with the model's oracle passed to its own and the derivations lazily sampled, and reads the
challenge's derivations at its challenge key. It makes no decapsulation query. -/
noncomputable def redIndR (b : Bool) (A : UnlinkAdversaryR D R SS PK CT S Tag) :
    kem.IND_CCA_Adversary where
  State := A.State × (SS →ₒ (S.Tweak × Tag)).QueryCache × S.Priv
  preChallenge pk := AnoROM.liftL (do
    let kpo ← kem.keygen
    let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
    let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
    let z ← preRunR S Tag A (if b then kpo.1 else pk) (if b then pk else kpo.1) sp0 sp1
    return (z.1, z.2, if b then sp1 else sp0))
  postChallenge st c k := AnoROM.liftL (do
    let d ← deriveR S Tag k st.2.1
    postRunR S Tag A st.1 c d.1.2 (S.tweakPub (S.pub st.2.2) d.1.1) d.2)

omit [DecidableEq D] [SampleableType R] in
/-- The reduction's IND-CCA experiment, as a computation of the model. -/
theorem indExpR_redIndR (A : UnlinkAdversaryR D R SS PK CT S Tag) (b real : Bool) :
    AnoROM.indExpR kem (redIndR S Tag kem b A) real = (do
      let kp ← kem.keygen
      let kpo ← kem.keygen
      let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
      let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
      let z ← preRunR S Tag A (if b then kpo.1 else kp.1) (if b then kp.1 else kpo.1) sp0 sp1
      let e ← kem.encaps kp.1
      let kRand ← (liftM ($ᵗ SS) : OracleComp (unifSpec + (D →ₒ R)) SS)
      let d ← deriveR S Tag (if real then e.2 else kRand) z.2
      postRunR S Tag A z.1 e.1 d.1.2 (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2) := by
  simp only [AnoROM.indExpR, redIndR, AnoROM.simulateQ_pre_liftMR, AnoROM.simulateQ_post_liftMR,
    bind_assoc, pure_bind]

/-- Hop 1, real side: with the real key, the reduction's IND-CCA experiment is `realR b`. -/
theorem ind_realR (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    (ProbCompRuntime.rom (D →ₒ R)).evalDist (AnoROM.indExpR kem (redIndR S Tag kem b A) true)
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist (realR S Tag kem A b) := by
  rw [indExpR_redIndR, ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  unfold realR
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine rom_congr (D := D) (R := R) _ _ _ _ fun kp0 _ => rom_congr (D := D) (R := R) _ _ _ _ fun kp1 _ => ?_
    refine rom_congr (D := D) (R := R) _ _ _ _ fun sp0 _ => rom_congr (D := D) (R := R) _ _ _ _ fun sp1 _ => ?_
    refine rom_congr (D := D) (R := R) _ _ _ _ fun z _ => rom_congr (D := D) (R := R) _ _ _ _ fun e _ => ?_
    exact rom_drop (D := D) (R := R) _ _ _
  · simp only [↓reduceIte, hkg]
    refine (rom_swap _ _ _ _).trans ?_
    refine rom_congr (D := D) (R := R) _ _ _ _ fun kp0 _ => rom_congr (D := D) (R := R) _ _ _ _ fun kp1 _ => ?_
    refine rom_congr (D := D) (R := R) _ _ _ _ fun sp0 _ => rom_congr (D := D) (R := R) _ _ _ _ fun sp1 _ => ?_
    refine rom_congr (D := D) (R := R) _ _ _ _ fun z _ => rom_congr (D := D) (R := R) _ _ _ _ fun e _ => ?_
    exact rom_drop (D := D) (R := R) _ _ _

/-- Hop 1, random side: with a uniform key, the reduction's IND-CCA experiment is `randR b`. -/
theorem ind_randR (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    (ProbCompRuntime.rom (D →ₒ R)).evalDist (AnoROM.indExpR kem (redIndR S Tag kem b A) false)
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist (randR S Tag kem A b) := by
  rw [indExpR_redIndR, ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  unfold randR
  simp only [Bool.false_eq_true, ↓reduceIte, hkg]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    exact rom_swap _ _ _ _

/-- **Hop 1.** For each receiver, the distance is the reduction's IND-CCA advantage in the random
oracle model. -/
theorem hop_indR (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    ((ProbCompRuntime.rom (D →ₒ R)).evalDist (realR S Tag kem A b)).boolDist
        ((ProbCompRuntime.rom (D →ₒ R)).evalDist (randR S Tag kem A b))
      = kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redIndR S Tag kem b A) := by
  rw [AnoROM.ind_advantage_eqR, ind_realR S Tag kem kg hkg, ind_randR S Tag kem kg hkg]

/-! ## Hop 2: the uniform secret's derivations replaced by fresh ones (hidden seed) -/

/-- The game up to the challenge's derivations, receiver `b` paid: the keys, the adversary's first
phase and the encapsulation; it returns the adversary's state, the ciphertext and the receiver's
spending key. -/
noncomputable def preW (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    OracleComp (WSpec D R SS S Tag) (A.State × CT × S.Priv) := do
  let kp0 ← liftV kem.keygen
  let kp1 ← liftV kem.keygen
  let sp0 ← liftV (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let sp1 ← liftV (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let st ← A.pre (kp0.1, S.pub sp0) (kp1.1, S.pub sp1)
  let e ← liftV (kem.encaps (if b then kp1.1 else kp0.1))
  return (st, e.1, if b then sp1 else sp0)

/-- The adversary's second phase on the challenge's derivations `d`. -/
def postW (A : UnlinkAdversaryR D R SS PK CT S Tag) (z : A.State × CT × S.Priv)
    (d : S.Tweak × Tag) : OracleComp (WSpec D R SS S Tag) Bool :=
  A.post z.1 z.2.1 d.2 (S.tweakPub (S.pub z.2.2) d.1)

/-- `randExp`'s analogue in the random oracle model with the derivations drawn fresh. -/
noncomputable def idealR (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    OracleComp (unifSpec + (D →ₒ R)) Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let z ← preRunR S Tag A kp0.1 kp1.1 sp0 sp1
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let d ← (liftM ($ᵗ (S.Tweak × Tag)) : OracleComp (unifSpec + (D →ₒ R)) _)
  postRunR S Tag A z.1 e.1 d.2 (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1) z.2

omit [DecidableEq D] [SampleableType R] [DecidableEq CT] [SampleableType SS] in
theorem realU_run (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) (u : SS) :
    (simulateQ innerSecond (chalReal (preW S Tag kem A b) (postW S Tag A) u)).run' ∅
      = (do
          let kp0 ← kem.keygen
          let kp1 ← kem.keygen
          let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
          let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
          let z ← preRunR S Tag A kp0.1 kp1.1 sp0 sp1
          let e ← kem.encaps (if b then kp1.1 else kp0.1)
          return (kp0, kp1, sp0, sp1, z, e)) >>= fun a => (do
        let d ← deriveR S Tag u a.2.2.2.2.1.2
        postRunR S Tag A a.2.2.2.2.1.1 a.2.2.2.2.2.1 d.1.2
          (S.tweakPub (S.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1.1) d.2) := by
  simp only [chalReal, preW, postW, preRunR, postRunR, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind, liftV_second, derive_run, map_bind, bind_map_left, bind_assoc, pure_bind]
  rfl

omit [DecidableEq D] [SampleableType R] [DecidableEq CT] [SampleableType SS] in
theorem idealR_run (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    (simulateQ innerSecond (chalIdeal (preW S Tag kem A b) (postW S Tag A))).run' ∅
      = idealR S Tag kem A b := by
  simp only [chalIdeal, preW, postW, idealR, preRunR, postRunR, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind, liftV_second, map_bind, bind_map_left, bind_assoc, pure_bind]

omit [DecidableEq CT] in
/-- `randR` with its uniform secret drawn first. -/
theorem randR_dist (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    𝒟[(simulateQ (D →ₒ R).romImpl (randR S Tag kem A b)).run' ∅]
      = 𝒟[($ᵗ SS) >>= fun u => runN (chalReal (preW S Tag kem A b) (postW S Tag A) u)] := by
  have h : randR S Tag kem A b = (do
      let kp0 ← kem.keygen
      let kp1 ← kem.keygen
      let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
      let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
      let z ← preRunR S Tag A kp0.1 kp1.1 sp0 sp1
      let e ← kem.encaps (if b then kp1.1 else kp0.1)
      return (kp0, kp1, sp0, sp1, z, e)) >>= fun a =>
        (liftM ($ᵗ SS) : OracleComp (unifSpec + (D →ₒ R)) SS) >>= fun u => (do
          let d ← deriveR S Tag u a.2.2.2.2.1.2
          postRunR S Tag A a.2.2.2.2.1.1 a.2.2.2.2.2.1 d.1.2
            (S.tweakPub (S.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1.1) d.2) := by
    simp only [randR, bind_assoc, pure_bind]
  rw [h, AnoROM.evalDist_run'_bind_liftM_swap]
  simp only [runN, realU_run]

omit [DecidableEq CT] in
/-- **Hop 2.** Replacing the challenge's derivations at the uniform secret by fresh ones moves the
experiment by at most `(q₁ + q₂) / |SS|`, where `q₁` and `q₂` bound the adversary's derivation
queries in its two phases. -/
theorem hop_hitR [Fintype SS] (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => t.isRight = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => t.isRight = true) q₂) :
    ((ProbCompRuntime.rom (D →ₒ R)).evalDist (randR S Tag kem A b)).boolDist
        ((ProbCompRuntime.rom (D →ₒ R)).evalDist (idealR S Tag kem A b))
      ≤ (q₁ + q₂ : ℕ) * (Fintype.card SS : ℝ≥0∞)⁻¹ := by
  have hideal : (simulateQ (D →ₒ R).romImpl (idealR S Tag kem A b)).run' ∅
      = runN (chalIdeal (preW S Tag kem A b) (postW S Tag A)) := by
    rw [runN, idealR_run]
  have hb : IsQueryBoundP (preW S Tag kem A b) (fun t => t.isRight = true) q₁ := by
    refine (isQueryBoundP_bind (liftV_bound _) fun _ _ => isQueryBoundP_bind (liftV_bound _)
      fun _ _ => isQueryBoundP_bind (liftV_bound _) fun _ _ =>
      isQueryBoundP_bind (liftV_bound _) fun _ _ => isQueryBoundP_bind (hpre _ _) fun _ _ =>
      isQueryBoundP_bind (liftV_bound _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist, randR_dist, hideal]
  refine boolDist_le_of_le _ _ _ fun P => ?_
  rw [map_bind]
  exact hs_leR _ _ q₁ q₂ hb (fun _ _ => hpost _ _ _ _) P

/-! ## Hop 3: the stealth key made independent of the receiver -/

/-- `idealR` with the stealth key built from receiver 0's spending key, whichever receiver is
paid: only the ciphertext depends on `b`. -/
noncomputable def anoTR (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    OracleComp (unifSpec + (D →ₒ R)) Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let z ← preRunR S Tag A kp0.1 kp1.1 sp0 sp1
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let d ← (liftM ($ᵗ (S.Tweak × Tag)) : OracleComp (unifSpec + (D →ₒ R)) _)
  postRunR S Tag A z.1 e.1 d.2 (S.tweakPub (S.pub sp0) d.1) z.2

omit [DecidableEq CT] [SampleableType SS] in
/-- **Hop 3.** Under `TweakHides`, the two experiments have one distribution. -/
theorem hop_tweakR (hT : TweakHides S Tag) (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    (ProbCompRuntime.rom (D →ₒ R)).evalDist (idealR S Tag kem A b)
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist (anoTR S Tag kem A b) := by
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  unfold idealR anoTR
  refine rom_congr (D := D) (R := R) _ _ _ _ fun kp0 _ => rom_congr (D := D) (R := R) _ _ _ _
    fun kp1 _ => rom_congr (D := D) (R := R) _ _ _ _ fun sp0 _ => rom_congr (D := D) (R := R)
    _ _ _ _ fun sp1 _ => rom_congr (D := D) (R := R) _ _ _ _ fun z _ =>
    rom_congr (D := D) (R := R) _ _ _ _ fun e c => ?_
  rw [AnoROM.run'_liftM_bind, AnoROM.run'_liftM_bind]
  have h := ((hT (S.pub (if b then sp1 else sp0)) (S.pub sp0)).bind_left fun x =>
    (simulateQ (D →ₒ R).romImpl (postRunR S Tag A z.1 e.1 x.1 x.2 z.2)).run' c).evalDist_eq
  simpa only [bind_map_left] using h

/-! ## Hop 4: the receiver's ciphertext (ANO-CCA) -/

omit [DecidableEq D] [SampleableType R] [DecidableEq CT] [SampleableType SS] [DecidableEq SS] in
theorem simulateQ_anoPre_liftL (sk0 sk1 : SK) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    simulateQ (kem.ANO_CCA_preChallengeImpl sk0 sk1) (AnoROM.liftL oa) = oa :=
  AnoROM.simulateQ_liftL _ oa

omit [DecidableEq D] [SampleableType R] [SampleableType SS] [DecidableEq SS] in
theorem simulateQ_anoPost_liftL (sk0 sk1 : SK) (cStar : CT) {α : Type}
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) :
    simulateQ (kem.ANO_CCA_postChallengeImpl sk0 sk1 cStar) (AnoROM.liftL oa) = oa :=
  AnoROM.simulateQ_liftL _ oa

/-- The ANO-CCA reduction in the random oracle model: it draws both spending keys, runs the
adversary on its two challenge keys with the model's oracle passed to its own and the derivations
lazily sampled, and answers the challenge ciphertext with a fresh tag and receiver 0's spending
key under a fresh tweak. It ignores the encapsulated key and makes no decapsulation query. -/
noncomputable def redAnoR (A : UnlinkAdversaryR D R SS PK CT S Tag) : kem.ANO_CCA_Adversary where
  State := A.State × (SS →ₒ (S.Tweak × Tag)).QueryCache × S.Priv
  preChallenge pk0 pk1 := AnoROM.liftL (do
    let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
    let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
    let z ← preRunR S Tag A pk0 pk1 sp0 sp1
    return (z.1, z.2, sp0))
  postChallenge st c _ := AnoROM.liftL (do
    let d ← (liftM ($ᵗ (S.Tweak × Tag)) : OracleComp (unifSpec + (D →ₒ R)) _)
    postRunR S Tag A st.1 c d.2 (S.tweakPub (S.pub st.2.2) d.1) st.2.1)

/-- The reduction's fixed-bit ANO-CCA experiment is `anoTR`. -/
theorem ano_eqR (A : UnlinkAdversaryR D R SS PK CT S Tag) (b : Bool) :
    (ProbCompRuntime.rom (D →ₒ R)).evalDist (AnoROM.anoExpR kem (redAnoR S Tag kem A) true b)
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist (anoTR S Tag kem A b) := by
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  unfold AnoROM.anoExpR anoTR
  simp only [redAnoR, simulateQ_anoPre_liftL, simulateQ_anoPost_liftL, bind_assoc, pure_bind]
  refine rom_congr (D := D) (R := R) _ _ _ _ fun kp0 _ => rom_congr (D := D) (R := R) _ _ _ _
    fun kp1 _ => rom_congr (D := D) (R := R) _ _ _ _ fun sp0 _ => rom_congr (D := D) (R := R)
    _ _ _ _ fun sp1 _ => rom_congr (D := D) (R := R) _ _ _ _ fun z _ =>
    rom_congr (D := D) (R := R) _ _ _ _ fun e c => ?_
  exact rom_drop (D := D) (R := R) _ _ _

/-- **Hop 4.** The distance is the reduction's ANO-CCA advantage in the random oracle model. -/
theorem hop_anoR (A : UnlinkAdversaryR D R SS PK CT S Tag) :
    ((ProbCompRuntime.rom (D →ₒ R)).evalDist (anoTR S Tag kem A true)).boolDist
        ((ProbCompRuntime.rom (D →ₒ R)).evalDist (anoTR S Tag kem A false))
      = kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redAnoR S Tag kem A) := by
  rw [AnoROM.ano_advantage_eqR, ano_eqR, ano_eqR]

/-! ## The theorem -/

/-- **Receiver unlinkability, one payment, in the random oracle model.** For a KEM whose key
generation makes no oracle query (`hkg`), an adversary whose two phases make at most `q₁` and
`q₂` derivation queries, and a spend scheme whose tweak hides the spending key,

    unlinkAdvantageR A ≤ Adv^{IND-CCA}(redIndR true A) + Adv^{IND-CCA}(redIndR false A)
                         + 2 (q₁ + q₂) / |SS| + Adv^{ANO-CCA}(redAnoR A),

all advantages in the random oracle model. The three reductions pass the adversary's queries to
the model's oracle through to their own and make no decapsulation query. -/
theorem unlinkabilityR [Fintype SS] (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (hT : TweakHides S Tag) (A : UnlinkAdversaryR D R SS PK CT S Tag) (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => t.isRight = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => t.isRight = true) q₂) :
    unlinkAdvantageR S Tag kem A
      ≤ kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redIndR S Tag kem true A)
        + kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redIndR S Tag kem false A)
        + 2 * ((q₁ + q₂ : ℕ) * (Fintype.card SS : ℝ≥0∞)⁻¹)
        + kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redAnoR S Tag kem A) := by
  rw [unlinkAdvantageR_eq]
  have h3 : ((ProbCompRuntime.rom (D →ₒ R)).evalDist (idealR S Tag kem A true)).boolDist
      ((ProbCompRuntime.rom (D →ₒ R)).evalDist (idealR S Tag kem A false))
      = kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redAnoR S Tag kem A) := by
    rw [hop_tweakR S Tag kem hT A true, hop_tweakR S Tag kem hT A false, hop_anoR]
  set eT := (ProbCompRuntime.rom (D →ₒ R)).evalDist (realR S Tag kem A true)
  set eF := (ProbCompRuntime.rom (D →ₒ R)).evalDist (realR S Tag kem A false)
  set rT := (ProbCompRuntime.rom (D →ₒ R)).evalDist (randR S Tag kem A true)
  set rF := (ProbCompRuntime.rom (D →ₒ R)).evalDist (randR S Tag kem A false)
  set iT := (ProbCompRuntime.rom (D →ₒ R)).evalDist (idealR S Tag kem A true)
  set iF := (ProbCompRuntime.rom (D →ₒ R)).evalDist (idealR S Tag kem A false)
  set δ := ((q₁ + q₂ : ℕ) * (Fintype.card SS : ℝ≥0∞)⁻¹)
  have h1 : eT.boolDist rT = _ := hop_indR S Tag kem kg hkg A true
  have h2 : rT.boolDist iT ≤ δ := hop_hitR S Tag kem A true q₁ q₂ hpre hpost
  have h4 : rF.boolDist iF ≤ δ := hop_hitR S Tag kem A false q₁ q₂ hpre hpost
  have h5 : eF.boolDist rF = _ := hop_indR S Tag kem kg hkg A false
  calc eT.boolDist eF
      ≤ eT.boolDist rT + (rT.boolDist iT + (iT.boolDist iF + (iF.boolDist rF + rF.boolDist eF))) :=
        (Measure.boolDist_triangle eT rT eF).trans (add_le_add le_rfl
          ((Measure.boolDist_triangle rT iT eF).trans (add_le_add le_rfl
            ((Measure.boolDist_triangle iT iF eF).trans (add_le_add le_rfl
              (Measure.boolDist_triangle iF rF eF))))))
    _ ≤ _ := by
      rw [Measure.boolDist_comm iF rF, Measure.boolDist_comm rF eF, h1, h3, h5]
      calc _ ≤ kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redIndR S Tag kem true A)
            + (δ + (kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redAnoR S Tag kem A)
              + (δ + kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R))
                (redIndR S Tag kem false A)))) :=
            add_le_add le_rfl (add_le_add h2 (add_le_add le_rfl (add_le_add h4 le_rfl)))
        _ = _ := by ring

end Game

/-! ## X-Wing's suite -/

section XWing

open XWingROM

variable (M : KEM) [SampleableType M.Coins] [DecidableEq M.CT] [DecidableEq M.SS]
  [SampleableType M.SS] (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G]
  [Module F G] [DecidableEq G] (g : G) (Key : Type) [SampleableType Key] [DecidableEq Key]
  [Fintype Key] (H : M.SS × G × G × G → Key)
  (S : SpendScheme) (Tag : Type) [SampleableType S.Priv] [SampleableType (S.Tweak × Tag)]

omit [SampleableType M.SS] in
/-- **Receiver unlinkability for X-Wing**, in the random oracle model: `unlinkabilityR` for
`xwingRO`, the scheme of `xwingSuite`'s model, whose combiner is the oracle. The adversary queries
the combiner's oracle and the derivations; `q₁` and `q₂` bound its derivation queries. -/
theorem xwing_unlinkability (hT : TweakHides S Tag)
    (A : UnlinkAdversaryR (M.SS × G × G × G) Key Key (M.PK × G) (M.CT × G) S Tag) (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => t.isRight = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => t.isRight = true) q₂) :
    unlinkAdvantageR S Tag (xwingRO M F g Key) A
      ≤ (xwingRO M F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
          (redIndR S Tag (xwingRO M F g Key) true A)
        + (xwingRO M F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
          (redIndR S Tag (xwingRO M F g Key) false A)
        + 2 * ((q₁ + q₂ : ℕ) * (Fintype.card Key : ℝ≥0∞)⁻¹)
        + (xwingRO M F g Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
          (redAnoR S Tag (xwingRO M F g Key) A) :=
  unlinkabilityR S Tag (xwingRO M F g Key) _ (keygen_lift M F g Key) hT A q₁ q₂ hpre hpost

/-- **The bound on `xwingSuite`'s own terms.** The IND-CCA and ANO-CCA advantages above are
bounded by the suite's fields `ind_cca` and `ano_cca`: X-Wing's IND-CCA from either half, and its
ANO-CCA from its IND-CCA and `M`'s open anonymity. -/
theorem xwingSuite_unlinkability (hM : M.Correct) (hT : TweakHides S Tag)
    (A : UnlinkAdversaryR (M.SS × G × G × G) Key Key (M.PK × G) (M.CT × G) S Tag) (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => t.isRight = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => t.isRight = true) q₂) :
    unlinkAdvantageR S Tag (xwingRO M F g Key) A
      ≤ ((xwingSuite M F g Key H hM).indAdvantage ((xwingSuite M F g Key H hM).indReduction
            (redIndR S Tag (xwingRO M F g Key) true A))
          + (xwingSuite M F g Key H hM).indSlack (redIndR S Tag (xwingRO M F g Key) true A))
        + ((xwingSuite M F g Key H hM).indAdvantage ((xwingSuite M F g Key H hM).indReduction
            (redIndR S Tag (xwingRO M F g Key) false A))
          + (xwingSuite M F g Key H hM).indSlack (redIndR S Tag (xwingRO M F g Key) false A))
        + 2 * ((q₁ + q₂ : ℕ) * (Fintype.card Key : ℝ≥0∞)⁻¹)
        + ((xwingSuite M F g Key H hM).anoAdvantage ((xwingSuite M F g Key H hM).anoReduction
            (redAnoR S Tag (xwingRO M F g Key) A))
          + (xwingSuite M F g Key H hM).anoSlack (redAnoR S Tag (xwingRO M F g Key) A)) :=
  (xwing_unlinkability M F g Key S Tag hT A q₁ q₂ hpre hpost).trans
    (add_le_add (add_le_add (add_le_add ((xwingSuite M F g Key H hM).ind_cca _)
      ((xwingSuite M F g Key H hM).ind_cca _)) le_rfl) ((xwingSuite M F g Key H hM).ano_cca _))

end XWing

end UnlinkROM

end PQSAP
