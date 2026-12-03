/-
Privacy/XWingROM.lean -- X-Wing's X25519 side, in the random oracle model.

WORK IN PROGRESS.
-/
import VCVio.OracleComp.QueryTracking.RandomOracle.Programming
import Privacy.XWing
import Privacy.HybridINDCCASecond

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

section XWingROM

variable (K₁ : KEM) [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS]
  (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]

/-- The random oracle's interface: X-Wing's combiner input, the first half's shared secret and
the X25519 shared secret, ciphertext and public key. -/
abbrev roSpec : OracleSpec (K₁.SS × G × G × G) := combinerSpec K₁.SS G G G Key

/-- X-Wing in the random oracle model: `hybridRO` with the core KEM `K₁` as its first half and
the Diffie-Hellman KEM as its second. -/
noncomputable abbrev xwingRO :=
  hybridRO (Key := Key) K₁.toScheme (dhKEM F g).toScheme

/-- The random oracle model's handler for the combiner. -/
noncomputable abbrev romI : QueryImpl (unifSpec + roSpec K₁ (G := G) Key)
    (StateT (roSpec K₁ (G := G) Key).QueryCache ProbComp) :=
  (roSpec K₁ (G := G) Key).romImpl

/-- The pre-challenge oracles of the IND-CCA game, run in the random oracle model: decapsulation
asks the random oracle at the combiner input. -/
noncomputable def preR (sk₁ : K₁.SK) (x : F) :
    QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec)
      (StateT (roSpec K₁ (G := G) Key).QueryCache ProbComp) :=
  QueryImpl.add (romI K₁ Key) fun c =>
    some <$> (roSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)

/-- The post-challenge oracles, which refuse the challenge ciphertext. -/
noncomputable def postR (sk₁ : K₁.SK) (x : F) (cStar : K₁.CT × G) :
    QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec)
      (StateT (roSpec K₁ (G := G) Key).QueryCache ProbComp) :=
  QueryImpl.add (romI K₁ Key) fun c =>
    if c = cStar then pure none
    else some <$> (roSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)

omit [DecidableEq K₁.CT] in
theorem pre_compose (sk₁ : K₁.SK) (x : F) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec α) :
    simulateQ (romI K₁ Key)
        (simulateQ ((xwingRO K₁ F g Key).IND_CCA_preChallengeImpl (sk₁, x, x • g)) oa)
      = simulateQ (preR K₁ F g Key sk₁ x) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | c)
  · dsimp only [preR, KEMScheme.IND_CCA_preChallengeImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
  · dsimp only [preR, KEMScheme.IND_CCA_preChallengeImpl, QueryImpl.add]
    have h : (xwingRO K₁ F g Key).decaps (sk₁, x, x • g) c
        = some <$> (query (spec := unifSpec + roSpec K₁ (G := G) Key)
          (.inr (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)) : OracleComp _ Key) := by
      simp [hybridRO]
    erw [h, simulateQ_map, simulateQ_spec_query]
    rfl

end XWingROM

/-! ## Programming the oracle at the challenge point -/

section Programming

variable {D : Type} [DecidableEq D] {R : Type} [SampleableType R]

/-- The event `true` with `t` left unqueried, from an unprogrammed cache, is at most as likely as
`true` after programming `t`. -/
theorem lo_le (oa : OracleComp (unifSpec + (D →ₒ R)) Bool) (t : D) (u : R)
    (s : (D →ₒ R).QueryCache) :
    Pr{let z ← (simulateQ (D →ₒ R).romImpl oa).run s}[z.1 = true ∧ z.2 t = none]
      ≤ Pr{let z ← (simulateQ (D →ₒ R).romImpl oa).run (s.cacheQuery t u)}[z.1 = true] :=
  roSim.prEvent_run_uncached_le_run_cacheQuery oa t u (· = true) s

/-- The event `true` after programming `t` is at most as likely as `true` or `t` queried, from
the unprogrammed cache. -/
theorem le_up (oa : OracleComp (unifSpec + (D →ₒ R)) Bool) (t : D) (u : R)
    (s : (D →ₒ R).QueryCache) :
    Pr{let z ← (simulateQ (D →ₒ R).romImpl oa).run (s.cacheQuery t u)}[z.1 = true]
      ≤ Pr{let z ← (simulateQ (D →ₒ R).romImpl oa).run s}[z.1 = true ∨ z.2 t ≠ none] := by
  have h := roSim.prEvent_run_uncached_le_run_cacheQuery oa t u (· = false) s
  have h1 : Pr{let z ← (simulateQ (D →ₒ R).romImpl oa).run (s.cacheQuery t u)}[z.1 = true]
      = 1 - Pr{let z ← (simulateQ (D →ₒ R).romImpl oa).run (s.cacheQuery t u)}[z.1 = false] := by
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr_of_support _ _ _ fun z _ => by cases z.1 <;> simp
  have h2 : Pr{let z ← (simulateQ (D →ₒ R).romImpl oa).run s}[z.1 = true ∨ z.2 t ≠ none]
      = 1 - Pr{let z ← (simulateQ (D →ₒ R).romImpl oa).run s}[z.1 = false ∧ z.2 t = none] := by
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr_of_support _ _ _ fun z _ => by cases z.1 <;> simp
  rw [h1, h2]
  exact tsub_le_tsub_left h _

/-- A run from a cache that holds `t` ends with `t` still held. -/
theorem run_cached (oa : OracleComp (unifSpec + (D →ₒ R)) Bool) {t : D} {v : R}
    {s : (D →ₒ R).QueryCache} (hs : s t = some v) :
    ∀ z ∈ support ((simulateQ (D →ₒ R).romImpl oa).run s), z.2 t ≠ none := fun z hz => by
  have hle := le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl oa hz
  rw [hle hs]
  simp

/-- **The challenge step, lower bound.** Whatever the hidden bit, the game after its first
phase gives `true` at least as often as a run from the unprogrammed cache with an independent
key gives `true` without querying the challenge point `t`. -/
theorem hop_lo (b : Bool) (oa : R → OracleComp (unifSpec + (D →ₒ R)) Bool) (t : D)
    (s : (D →ₒ R).QueryCache) :
    Pr{let kR ← $ᵗ R
       let z ← (simulateQ (D →ₒ R).romImpl (oa kR)).run s}[z.1 = true ∧ z.2 t = none]
      ≤ Pr{let z₂ ← ((D →ₒ R).randomOracle t).run s
           let kR ← $ᵗ R
           let b' ← (simulateQ (D →ₒ R).romImpl (oa (if b then z₂.1 else kR))).run' z₂.2}[b' = true] := by
  rcases hs : s t with _ | v
  · rw [randomOracle.run_eq, hs]
    simp only [bind_assoc, pure_bind]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine le_trans (OracleComp.prEvent_bind_const ($ᵗ R) _).ge ?_
      refine prEvent_bind_mono_of_support _ _ _ fun u _ => ?_
      refine prEvent_bind_mono_of_support _ _ _ fun kR _ => ?_
      simpa [StateT.run'_eq] using lo_le (oa kR) t u s
    · refine prEvent_bind_mono_of_support _ _ _ fun u _ => ?_
      rw [OracleComp.prEvent_bind_const]
      simpa [StateT.run'_eq] using lo_le (oa u) t u s
  · rw [randomOracle.run_eq, hs]
    simp only [pure_bind]
    refine prEvent_bind_mono_of_support _ _ _ fun kR _ => ?_
    refine le_of_eq_of_le ?_ bot_le
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => run_cached (oa kR) hs z hz h.2

/-- **The challenge step, upper bound.** Whatever the hidden bit, the game after its first phase
gives `true` at most as often as a run from the unprogrammed cache with an independent key gives
`true` or queries the challenge point. -/
theorem hop_up (b : Bool) (oa : R → OracleComp (unifSpec + (D →ₒ R)) Bool) (t : D)
    (s : (D →ₒ R).QueryCache) :
    Pr{let z₂ ← ((D →ₒ R).randomOracle t).run s
       let kR ← $ᵗ R
       let b' ← (simulateQ (D →ₒ R).romImpl (oa (if b then z₂.1 else kR))).run' z₂.2}[b' = true]
      ≤ Pr{let kR ← $ᵗ R
           let z ← (simulateQ (D →ₒ R).romImpl (oa kR)).run s}[z.1 = true ∨ z.2 t ≠ none] := by
  rcases hs : s t with _ | v
  · rw [randomOracle.run_eq, hs]
    simp only [bind_assoc, pure_bind]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine le_trans ?_ (OracleComp.prEvent_bind_const ($ᵗ R) _).le
      refine prEvent_bind_mono_of_support _ _ _ fun u _ => ?_
      refine prEvent_bind_mono_of_support _ _ _ fun kR _ => ?_
      simpa [StateT.run'_eq] using le_up (oa kR) t u s
    · refine prEvent_bind_mono_of_support _ _ _ fun u _ => ?_
      rw [OracleComp.prEvent_bind_const]
      simpa [StateT.run'_eq] using le_up (oa u) t u s
  · rw [randomOracle.run_eq, hs]
    simp only [pure_bind]
    refine prEvent_bind_mono_of_support _ _ _ fun kR _ => ?_
    refine le_trans (prEvent_le_one _) (le_of_eq ?_)
    exact ((prEvent_eq_one_iff _ _).2 fun z hz => Or.inr (run_cached (oa kR) hs z hz)).symm

end Programming

/-! ## The game with its bit fixed -/

section Bridge

variable (K₁ : KEM) [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS]
  (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]

/-- The challenge ciphertext: the first half's encapsulation under coins `e`, and `r • g`. -/
def cSt (kc e : K₁.Coins) (r : F) : K₁.CT × G := ((K₁.encaps (K₁.keygen kc).1 e).2, r • g)

/-- The challenge's combiner input. -/
def tSt (kc e : K₁.Coins) (x r : F) : K₁.SS × G × G × G :=
  ((K₁.encaps (K₁.keygen kc).1 e).1, r • (x • g), r • g, x • g)

/-- The adversary's second phase with its decapsulation oracle, at the random oracle's
interface. -/
noncomputable def postP (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (kc : K₁.Coins) (x : F)
    (st : A.State) (e : K₁.Coins) (r : F) (k : Key) :
    OracleComp (unifSpec + roSpec K₁ (G := G) Key) Bool :=
  simulateQ ((xwingRO K₁ F g Key).IND_CCA_postChallengeImpl ((K₁.keygen kc).2, x, x • g)
    (cSt K₁ F g kc e r)) (A.postChallenge st (cSt K₁ F g kc e r) k)

/-- The adversary's first phase, run in the random oracle model from the empty cache. -/
noncomputable def preRun (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (kc : K₁.Coins) (x : F) :
    ProbComp (A.State × (roSpec K₁ (G := G) Key).QueryCache) :=
  (simulateQ (romI K₁ Key) (simulateQ
    ((xwingRO K₁ F g Key).IND_CCA_preChallengeImpl ((K₁.keygen kc).2, x, x • g))
    (A.preChallenge ((K₁.keygen kc).1, x • g)))).run ∅

/-- The game after its first phase, with the hidden bit fixed. -/
noncomputable def xrBody (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (kc : K₁.Coins) (x : F)
    (z₁ : A.State × (roSpec K₁ (G := G) Key).QueryCache) (b : Bool) : ProbComp Bool := do
  let e ← $ᵗ K₁.Coins
  let r ← $ᵗ F
  let z₂ ← ((roSpec K₁ (G := G) Key).randomOracle (tSt K₁ F g kc e x r)).run z₁.2
  let kR ← $ᵗ Key
  (simulateQ (romI K₁ Key) (postP K₁ F g Key A kc x z₁.1 e r (if b then z₂.1 else kR))).run' z₂.2

/-- VCVio's IND-CCA game for X-Wing in the random oracle model, with the hidden bit fixed. -/
noncomputable def xrExp (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (b : Bool) :
    ProbComp Bool := do
  let kc ← $ᵗ K₁.Coins
  let x ← $ᵗ F
  let z₁ ← preRun K₁ F g Key A kc x
  xrBody K₁ F g Key A kc x z₁ b

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [AddCommGroup G] in
theorem rom_lift {T : Type} (oa : ProbComp T) :
    (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)).liftProbComp.toFun T oa = liftM oa := rfl

omit [DecidableEq K₁.CT] in
theorem keygen_run (s : (roSpec K₁ (G := G) Key).QueryCache) :
    (simulateQ (romI K₁ Key) (xwingRO K₁ F g Key).keygen).run s
      = do
        let kc ← $ᵗ K₁.Coins
        let x ← $ᵗ F
        return ((((K₁.keygen kc).1, x • g), ((K₁.keygen kc).2, x, x • g)), s) := by
  simp [hybridRO, OracleSpec.simulateQ_romImpl_liftM_run]

omit [DecidableEq K₁.CT] in
theorem encaps_run (pk : K₁.PK × G) (s : (roSpec K₁ (G := G) Key).QueryCache) :
    (simulateQ (romI K₁ Key) ((xwingRO K₁ F g Key).encaps pk)).run s
      = do
        let e ← $ᵗ K₁.Coins
        let r ← $ᵗ F
        let z ← ((roSpec K₁ (G := G) Key).randomOracle
          ((K₁.encaps pk.1 e).1, r • pk.2, r • g, pk.2)).run s
        return ((((K₁.encaps pk.1 e).2, r • g), z.1), z.2) := by
  simp [hybridRO, OracleSpec.simulateQ_romImpl_liftM_run]

theorem game_run (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    (simulateQ (romI K₁ Key)
        (KEMScheme.IND_CCA_Game (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A)).run' ∅
      = do
        let kc ← $ᵗ K₁.Coins
        let x ← $ᵗ F
        let z₁ ← preRun K₁ F g Key A kc x
        let b ← $ᵗ Bool
        let b' ← xrBody K₁ F g Key A kc x z₁ b
        return (b == b') := by
  simp only [KEMScheme.IND_CCA_Game, simulateQ_bind, StateT.run'_eq, StateT.run_bind, rom_lift,
    OracleSpec.simulateQ_romImpl_liftM_run, simulateQ_pure, StateT.run_pure, bind_assoc, map_bind,
    map_pure, preRun, xrBody, bind_map_left]
  rw [keygen_run]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun kc => bind_congr fun x => bind_congr fun z₁ => bind_congr fun b => ?_
  rw [encaps_run]
  simp only [bind_assoc, pure_bind]
  rfl

/-- VCVio's IND-CCA advantage for X-Wing in the random oracle model (the Boolean bias of its
single game) is the distance between the two fixed-bit experiments. -/
theorem advantage_eq (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A
      = 𝒟[xrExp K₁ F g Key A true].boolDist 𝒟[xrExp K₁ F g Key A false] := by
  unfold KEMScheme.IND_CCA_Advantage
  rw [ProbCompRuntime.rom_evalDist]
  erw [game_run]
  have hswap : 𝒟[do
        let kc ← $ᵗ K₁.Coins
        let x ← $ᵗ F
        let z₁ ← preRun K₁ F g Key A kc x
        let b ← $ᵗ Bool
        let b' ← xrBody K₁ F g Key A kc x z₁ b
        return (b == b')]
      = 𝒟[do
          let b ← $ᵗ Bool
          let z ← if b then xrExp K₁ F g Key A true else xrExp K₁ F g Key A false
          pure (b == z)] := by
    calc _ = 𝒟[($ᵗ K₁.Coins) >>= fun kc => ($ᵗ F) >>= fun x => ($ᵗ Bool) >>= fun b =>
          preRun K₁ F g Key A kc x >>= fun z₁ => xrBody K₁ F g Key A kc x z₁ b >>= fun b' =>
            pure (b == b')] :=
          evalDist_bind_congr_of_support _ _ _ fun kc _ => evalDist_bind_congr_of_support _ _ _
            fun x _ => evalDist_bind_bind_swap_of_uniform _ _ _
      _ = 𝒟[($ᵗ K₁.Coins) >>= fun kc => ($ᵗ Bool) >>= fun b => ($ᵗ F) >>= fun x =>
          preRun K₁ F g Key A kc x >>= fun z₁ => xrBody K₁ F g Key A kc x z₁ b >>= fun b' =>
            pure (b == b')] :=
          evalDist_bind_congr_of_support _ _ _ fun kc _ => evalDist_bind_bind_swap_of_uniform _ _ _
      _ = 𝒟[($ᵗ Bool) >>= fun b => ($ᵗ K₁.Coins) >>= fun kc => ($ᵗ F) >>= fun x =>
          preRun K₁ F g Key A kc x >>= fun z₁ => xrBody K₁ F g Key A kc x z₁ b >>= fun b' =>
            pure (b == b')] := evalDist_bind_bind_swap_of_uniform _ _ _
      _ = _ := by
          congr 1
          refine bind_congr fun b => ?_
          cases b <;> simp [xrExp]
  rw [hswap]
  exact evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (by simp) (by simp)

/-! ## The challenge step -/

/-- The middle game: after the first phase, the adversary gets a uniform key independent of
everything, and the random oracle is not programmed at the challenge point. It returns the
adversary's guess and the cache's entry at the challenge point when the adversary stops. -/
noncomputable def midRun (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    ProbComp (Bool × Option Key) := do
  let kc ← $ᵗ K₁.Coins
  let x ← $ᵗ F
  let z₁ ← preRun K₁ F g Key A kc x
  let e ← $ᵗ K₁.Coins
  let r ← $ᵗ F
  let kR ← $ᵗ Key
  let z ← (simulateQ (romI K₁ Key) (postP K₁ F g Key A kc x z₁.1 e r kR)).run z₁.2
  return (z.1, z.2 (tSt K₁ F g kc e x r))

theorem xr_lo (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (b : Bool) :
    Pr{let w ← midRun K₁ F g Key A}[w.1 = true ∧ w.2 = none]
      ≤ Pr{let b' ← xrExp K₁ F g Key A b}[b' = true] := by
  simp only [midRun, xrExp, xrBody, map_bind, bind_pure_comp, Functor.map_map]
  refine prEvent_bind_mono_of_support _ _ _ fun kc _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun x _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun z₁ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun r _ => ?_
  exact hop_lo b (postP K₁ F g Key A kc x z₁.1 e r) (tSt K₁ F g kc e x r) z₁.2

theorem xr_up (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (b : Bool) :
    Pr{let b' ← xrExp K₁ F g Key A b}[b' = true]
      ≤ Pr{let w ← midRun K₁ F g Key A}[w.1 = true ∨ w.2 ≠ none] := by
  simp only [midRun, xrExp, xrBody, map_bind, bind_pure_comp, Functor.map_map]
  refine prEvent_bind_mono_of_support _ _ _ fun kc _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun x _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun z₁ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun r _ => ?_
  exact hop_up b (postP K₁ F g Key A kc x z₁.1 e r) (tSt K₁ F g kc e x r) z₁.2

/-- **The challenge step.** The two fixed-bit experiments differ by at most the probability that,
in the middle game, the challenge point is in the cache when the adversary stops: queried in
either phase, directly or through decapsulation. -/
theorem hop (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    𝒟[xrExp K₁ F g Key A true].boolDist 𝒟[xrExp K₁ F g Key A false]
      ≤ Pr{let w ← midRun K₁ F g Key A}[w.2 ≠ none] := by
  unfold Measure.boolDist
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton, ENNReal.absDiff_le_iff]
  have hup : Pr{let w ← midRun K₁ F g Key A}[w.1 = true ∨ w.2 ≠ none]
      ≤ Pr{let w ← midRun K₁ F g Key A}[w.1 = true ∧ w.2 = none]
        + Pr{let w ← midRun K₁ F g Key A}[w.2 ≠ none] :=
    le_trans (prEvent_mono_of_support _ _ _ fun w _ h => by
        by_cases hw : w.2 = none
        · exact Or.inl ⟨h.resolve_right (not_not.2 hw), hw⟩
        · exact Or.inr hw)
      (prEvent_or_le _ _ _)
  constructor
  · exact (xr_up K₁ F g Key A true).trans (hup.trans (add_le_add (xr_lo K₁ F g Key A false) le_rfl))
  · exact (xr_up K₁ F g Key A false).trans (hup.trans (add_le_add (xr_lo K₁ F g Key A true) le_rfl))

end Bridge

end PQSAP
