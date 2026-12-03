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

/-! ## Steps that only record -/

section Record

variable {α κ φ ψ : Type}

theorem lift_proj (oa : ProbComp α) (f : ψ → κ) (s : ψ) :
    Prod.map id f <$> (StateT.lift oa : StateT ψ ProbComp α).run s = (fun u => (u, f s)) <$> oa := by
  simp [StateT.run_lift]

theorem mk_proj (m : ProbComp (α × κ)) (fl : α × κ → φ) :
    Prod.map id Prod.fst <$> ((fun z => (z.1, z.2, fl z)) <$> m) = m := by
  simp [Functor.map_map]

theorem mk_proj_some (m : StateT κ ProbComp α) (s : κ) (fl : α × κ → φ) :
    Prod.map id Prod.fst <$> ((fun z => (some z.1, z.2, fl z)) <$> m.run s) = (some <$> m).run s := by
  simp [Functor.map_map]

end Record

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

/-- A step of the lazy random oracle at `pt` leaves every other entry of the cache alone. -/
theorem ro_support_apply {pt t : D} (h : pt ≠ t) {s : (D →ₒ R).QueryCache} {z : R × (D →ₒ R).QueryCache}
    (hz : z ∈ support (((D →ₒ R).randomOracle pt).run s)) : z.2 t = s t := by
  rw [randomOracle.run_eq] at hz
  rcases hs : s pt with _ | v
  · rw [hs] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact QueryCache.cacheQuery_of_ne _ _ (Ne.symm h)
  · rw [hs] at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]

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

/-! ## Recording a query at the challenge point -/

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [DecidableEq G] [SampleableType Key] in
theorem decaps_eq (sk₁ : K₁.SK) (x : F) (c : K₁.CT × G) :
    (xwingRO K₁ F g Key).decaps (sk₁, x, x • g) c
      = some <$> (query (spec := unifSpec + roSpec K₁ (G := G) Key)
          (.inr (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)) : OracleComp _ Key) := by
  simp [hybridRO]

theorem post_compose (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec α) :
    simulateQ (romI K₁ Key)
        (simulateQ ((xwingRO K₁ F g Key).IND_CCA_postChallengeImpl (sk₁, x, x • g) cS) oa)
      = simulateQ (postR K₁ F g Key sk₁ x cS) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | c)
  · dsimp only [postR, KEMScheme.IND_CCA_postChallengeImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
  · dsimp only [postR, KEMScheme.IND_CCA_postChallengeImpl, QueryImpl.add]
    by_cases h : c = cS
    · simp only [h, ↓reduceIte]
      exact simulateQ_pure _ _
    · simp only [h, ↓reduceIte]
      erw [decaps_eq, simulateQ_map, simulateQ_spec_query]
      rfl

/-- The post-challenge oracles of the middle game, which also record a query at the challenge
point `tS`: the adversary's own, by the point's `G` coordinate, or a decapsulation query's, by
its first ciphertext. -/
noncomputable def flagR (sk₁ : K₁.SK) (x : F) (cStar : K₁.CT × G) (tS : K₁.SS × G × G × G) :
    QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec)
      (StateT ((roSpec K₁ (G := G) Key).QueryCache × Option G × Option K₁.CT) ProbComp) :=
  QueryImpl.add
    (QueryImpl.add (fun n => (StateT.lift (query (spec := unifSpec) n) :
        StateT ((roSpec K₁ (G := G) Key).QueryCache × Option G × Option K₁.CT) ProbComp _))
      fun pt => StateT.mk fun σ =>
        (fun z => (z.1, z.2, if pt = tS then some pt.2.1 else σ.2.1, σ.2.2)) <$>
          ((roSpec K₁ (G := G) Key).randomOracle pt).run σ.1)
    fun c => StateT.mk fun σ =>
      if c = cStar then pure (none, σ)
      else (fun z => (some z.1, z.2, σ.2.1,
          if (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) = tS then some c.1 else σ.2.2)) <$>
        ((roSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)).run σ.1

/-- Recording changes no answer: dropping the record gives the middle game's oracles. -/
theorem flag_proj (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) (tS : K₁.SS × G × G × G)
    (t : ((xwingRO K₁ F g Key).IND_CCA_oracleSpec).Domain)
    (σ : (roSpec K₁ (G := G) Key).QueryCache × Option G × Option K₁.CT) :
    Prod.map id Prod.fst <$> (flagR K₁ F g Key sk₁ x cS tS t).run σ
      = (postR K₁ F g Key sk₁ x cS t).run σ.1 := by
  rcases t with (n | pt) | c
  · dsimp only [flagR, postR, QueryImpl.add]
    erw [roSim.run_apply_inl]
    exact lift_proj _ _ _
  · dsimp only [flagR, postR, QueryImpl.add]
    exact mk_proj _ _
  · dsimp only [flagR, postR, QueryImpl.add]
    by_cases h : c = cS
    · simp only [h, ↓reduceIte]
      show Prod.map id Prod.fst <$> (pure (none, σ) : ProbComp _) = (pure (none, σ.1) : ProbComp _)
      simp
    · simp only [h, ↓reduceIte]
      show Prod.map id Prod.fst <$> ((fun z => (some z.1, z.2, σ.2.1,
          if (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) = tS then some c.1 else σ.2.2)) <$>
            ((roSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)).run σ.1)
        = _
      exact mk_proj_some _ _ _

/-- The single oracle whose runs the flagged oracle's runs project to. -/
theorem flag_run (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) (tS : K₁.SS × G × G × G) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec α)
    (s : (roSpec K₁ (G := G) Key).QueryCache) (f : Option G) (d : Option K₁.CT) :
    (simulateQ (postR K₁ F g Key sk₁ x cS) oa).run s
      = Prod.map id Prod.fst <$> (simulateQ (flagR K₁ F g Key sk₁ x cS tS) oa).run (s, f, d) :=
  (OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (flag_proj K₁ F g Key sk₁ x cS tS) oa (s, f, d)).symm

/-- What the record means: the challenge point is cached only if a query there was recorded, a
recorded group element is the challenge point's, and a recorded ciphertext is a second preimage
of the challenge's first ciphertext. -/
def flagInv (sk₁ : K₁.SK) (cS : K₁.CT × G) (tS : K₁.SS × G × G × G)
    (σ : (roSpec K₁ (G := G) Key).QueryCache × Option G × Option K₁.CT) : Prop :=
  (σ.1 tS = none ∨ σ.2.1.isSome ∨ σ.2.2.isSome) ∧ (∀ Z, σ.2.1 = some Z → Z = tS.2.1)
    ∧ (∀ c, σ.2.2 = some c → c ≠ cS.1 ∧ K₁.decaps sk₁ c = tS.1)

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] [AddCommGroup G] in
theorem flagInv_ro {sk₁ : K₁.SK} {cS : K₁.CT × G} {tS : K₁.SS × G × G × G}
    {σ : (roSpec K₁ (G := G) Key).QueryCache × Option G × Option K₁.CT}
    (hσ : flagInv K₁ Key sk₁ cS tS σ) (pt : K₁.SS × G × G × G)
    {z : Key × (roSpec K₁ (G := G) Key).QueryCache}
    (hz : z ∈ support (((roSpec K₁ (G := G) Key).randomOracle pt).run σ.1)) :
    flagInv K₁ Key sk₁ cS tS (z.2, if pt = tS then some pt.2.1 else σ.2.1, σ.2.2) := by
  obtain ⟨h1, h2, h3⟩ := hσ
  by_cases hp : pt = tS
  · rw [ite_eq_left hp]
    exact ⟨Or.inr (Or.inl rfl), fun Z hZ => by rw [← Option.some.inj hZ, hp], h3⟩
  · rw [ite_eq_right hp]
    refine ⟨?_, h2, h3⟩
    rw [ro_support_apply hp hz]
    exact h1

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] in
theorem flagInv_dec {sk₁ : K₁.SK} {x : F} {cS : K₁.CT × G} {tS : K₁.SS × G × G × G}
    (hc : tS.2.2.1 = cS.2)
    {σ : (roSpec K₁ (G := G) Key).QueryCache × Option G × Option K₁.CT}
    (hσ : flagInv K₁ Key sk₁ cS tS σ) (c : K₁.CT × G) (hne : c ≠ cS)
    {z : Key × (roSpec K₁ (G := G) Key).QueryCache}
    (hz : z ∈ support (((roSpec K₁ (G := G) Key).randomOracle
      (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)).run σ.1)) :
    flagInv K₁ Key sk₁ cS tS (z.2, σ.2.1,
      if (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) = tS then some c.1 else σ.2.2) := by
  obtain ⟨h1, h2, h3⟩ := hσ
  by_cases hp : (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) = tS
  · rw [ite_eq_left hp]
    refine ⟨Or.inr (Or.inr rfl), h2, fun c' hc' => ?_⟩
    obtain rfl := Option.some.inj hc'
    refine ⟨fun h => hne (Prod.ext h ?_), by rw [← hp]⟩
    rw [← hc, ← hp]
  · rw [ite_eq_right hp]
    refine ⟨?_, h2, h3⟩
    rw [ro_support_apply hp hz]
    exact h1

/-- Every step of the flagged oracle keeps `flagInv`. -/
theorem flag_inv (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) (tS : K₁.SS × G × G × G)
    (hc : tS.2.2.1 = cS.2) :
    QueryImpl.PreservesInv (flagR K₁ F g Key sk₁ x cS tS) (flagInv K₁ Key sk₁ cS tS) := by
  rintro ((n | pt) | c) σ hσ z hz
  · dsimp only [flagR, QueryImpl.add] at hz
    rw [mem_support_lift_run_snd _ _ _ hz]
    exact hσ
  · dsimp only [flagR, QueryImpl.add] at hz
    change z ∈ support ((fun z => (z.1, z.2, if pt = tS then some pt.2.1 else σ.2.1, σ.2.2)) <$>
      ((roSpec K₁ (G := G) Key).randomOracle pt).run σ.1) at hz
    rw [support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact flagInv_ro K₁ Key hσ pt hw
  · dsimp only [flagR, QueryImpl.add] at hz
    by_cases h : c = cS
    · change z ∈ support (if c = cS then (pure (none, σ) : ProbComp _) else _) at hz
      rw [ite_eq_left h, support_pure] at hz
      rw [congrArg Prod.snd (show z = (none, σ) from hz)]
      exact hσ
    · change z ∈ support (if c = cS then (pure (none, σ) : ProbComp _) else
        (fun z => (some z.1, z.2, σ.2.1,
          if (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) = tS then some c.1 else σ.2.2)) <$>
        ((roSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)).run σ.1)
        at hz
      rw [ite_eq_right h, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact flagInv_dec K₁ F g Key hc hσ c h hw

/-- The middle game with the flagged oracle after the challenge. It returns whether the challenge
point was cached before the challenge, and the record. -/
noncomputable def flagRun (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    ProbComp (Bool × Option G × Option K₁.CT) := do
  let kc ← $ᵗ K₁.Coins
  let x ← $ᵗ F
  let z₁ ← preRun K₁ F g Key A kc x
  let e ← $ᵗ K₁.Coins
  let r ← $ᵗ F
  let kR ← $ᵗ Key
  let z ← (simulateQ (flagR K₁ F g Key (K₁.keygen kc).2 x (cSt K₁ F g kc e r)
      (tSt K₁ F g kc e x r)) (A.postChallenge z₁.1 (cSt K₁ F g kc e r) kR)).run (z₁.2, none, none)
  return (decide (z₁.2 (tSt K₁ F g kc e x r) ≠ none), z.2.2)

/-- The guessing term: the probability that the adversary's first phase, which runs before the
challenge exists, caches the challenge's combiner input, directly or through decapsulation. -/
noncomputable def preHitExp (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) : ProbComp Bool := do
  let kc ← $ᵗ K₁.Coins
  let x ← $ᵗ F
  let z₁ ← preRun K₁ F g Key A kc x
  let e ← $ᵗ K₁.Coins
  let r ← $ᵗ F
  return decide (z₁.2 (tSt K₁ F g kc e x r) ≠ none)

/-- The probability of `preHitExp`. -/
noncomputable def preHit (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) : ℝ≥0∞ :=
  Pr{let b ← preHitExp K₁ F g Key A}[b = true]

/-- The middle game's bad event is a hit before the challenge, or a recorded query after it. -/
theorem mid_le_flag (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    Pr{let w ← midRun K₁ F g Key A}[w.2 ≠ none]
      ≤ Pr{let w ← flagRun K₁ F g Key A}[w.1 = true ∨ w.2.1.isSome = true ∨ w.2.2.isSome = true] := by
  simp only [midRun, flagRun, map_bind, bind_pure_comp, Functor.map_map]
  refine prEvent_bind_mono_of_support _ _ _ fun kc _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun x _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun z₁ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun r _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun kR _ => ?_
  rw [postP, post_compose, flag_run K₁ F g Key _ _ _ (tSt K₁ F g kc e x r) _ z₁.2 none none,
    Functor.map_map]
  refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
  by_cases h₁ : z₁.2 (tSt K₁ F g kc e x r) = none
  · have hinv := simulateQ_run_preservesInv _ _
      (flag_inv K₁ F g Key (K₁.keygen kc).2 x (cSt K₁ F g kc e r) (tSt K₁ F g kc e x r) rfl) _ _
      (show flagInv K₁ Key (K₁.keygen kc).2 (cSt K₁ F g kc e r) (tSt K₁ F g kc e x r)
          (z₁.2, none, none) from
        And.intro (Or.inl h₁) (And.intro (fun _ h => by simp at h) (fun _ h => by simp at h)))
      z hz
    exact Or.inr (hinv.1.resolve_left h)
  · exact Or.inl (decide_eq_true h₁)

/-- The first of the three terms is the guessing term. -/
theorem flag_pre_eq (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    Pr{let w ← flagRun K₁ F g Key A}[w.1 = true] = preHit K₁ F g Key A := by
  simp only [preHit, flagRun, preHitExp, map_bind, bind_pure_comp, Functor.map_map]
  refine prEvent_bind_congr_of_support _ _ _ fun kc _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun x _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun z₁ _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun e _ => ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  refine prEvent_bind_congr_of_support _ _ _ fun r _ => ?_
  calc _ = prEvent (($ᵗ Key) >>= fun _ =>
        (pure (decide (z₁.2 (tSt K₁ F g kc e x r) ≠ none) = true) : ProbComp Prop)) :=
        prEvent_bind_congr_of_support _ _ _ fun kR _ => OracleComp.prEvent_bind_const _ _
    _ = _ := OracleComp.prEvent_bind_const _ _

/-! ## What a record means -/

/-- What the record means, from any starting cache: a recorded group element is the challenge
point's, and a recorded ciphertext is a second preimage of the challenge's first ciphertext. -/
def recInv (sk₁ : K₁.SK) (cS : K₁.CT × G) (tS : K₁.SS × G × G × G)
    (σ : (roSpec K₁ (G := G) Key).QueryCache × Option G × Option K₁.CT) : Prop :=
  (∀ Z, σ.2.1 = some Z → Z = tS.2.1) ∧ (∀ c, σ.2.2 = some c → c ≠ cS.1 ∧ K₁.decaps sk₁ c = tS.1)

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType F]
  [AddCommGroup G] [DecidableEq G] [SampleableType Key] in
theorem recInv_init (sk₁ : K₁.SK) (cS : K₁.CT × G) (tS : K₁.SS × G × G × G)
    (s : (roSpec K₁ (G := G) Key).QueryCache) : recInv K₁ Key sk₁ cS tS (s, none, none) :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Every step of the flagged oracle keeps `recInv`. -/
theorem rec_inv (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) (tS : K₁.SS × G × G × G)
    (hc : tS.2.2.1 = cS.2) :
    QueryImpl.PreservesInv (flagR K₁ F g Key sk₁ x cS tS) (recInv K₁ Key sk₁ cS tS) := by
  rintro ((n | pt) | c) σ hσ z hz
  · dsimp only [flagR, QueryImpl.add] at hz
    rw [mem_support_lift_run_snd _ _ _ hz]
    exact hσ
  · dsimp only [flagR, QueryImpl.add] at hz
    change z ∈ support ((fun z => (z.1, z.2, if pt = tS then some pt.2.1 else σ.2.1, σ.2.2)) <$>
      ((roSpec K₁ (G := G) Key).randomOracle pt).run σ.1) at hz
    rw [support_map] at hz
    obtain ⟨w, -, rfl⟩ := hz
    refine ⟨fun Z hZ => ?_, hσ.2⟩
    by_cases hp : pt = tS
    · change (if pt = tS then some pt.2.1 else σ.2.1) = some Z at hZ
      rw [ite_eq_left hp] at hZ
      rw [← Option.some.inj hZ, hp]
    · change (if pt = tS then some pt.2.1 else σ.2.1) = some Z at hZ
      rw [ite_eq_right hp] at hZ
      exact hσ.1 Z hZ
  · dsimp only [flagR, QueryImpl.add] at hz
    by_cases h : c = cS
    · change z ∈ support (if c = cS then (pure (none, σ) : ProbComp _) else _) at hz
      rw [ite_eq_left h, support_pure] at hz
      rw [congrArg Prod.snd (show z = (none, σ) from hz)]
      exact hσ
    · change z ∈ support (if c = cS then (pure (none, σ) : ProbComp _) else
        (fun z => (some z.1, z.2, σ.2.1,
          if (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) = tS then some c.1 else σ.2.2)) <$>
        ((roSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)).run σ.1)
        at hz
      rw [ite_eq_right h, support_map] at hz
      obtain ⟨w, -, rfl⟩ := hz
      refine ⟨hσ.1, fun c' hc' => ?_⟩
      change (if (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) = tS then some c.1 else σ.2.2)
        = some c' at hc'
      by_cases hp : (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) = tS
      · rw [ite_eq_left hp] at hc'
        obtain rfl := Option.some.inj hc'
        refine ⟨fun h' => h (Prod.ext h' ?_), by rw [← hp]⟩
        rw [← hc, ← hp]
      · rw [ite_eq_right hp] at hc'
        exact hσ.2 c' hc'

/-! ## The reduction to the first half's C2PRI -/

/-- The reduction to the first half's C2PRI. Given the first half's keys and an honest
ciphertext `c₁*`, it plays the middle game with an X25519 key it draws, records a decapsulation
query at the challenge point, and outputs its first ciphertext (or `c₁*`, which loses). -/
noncomputable def redC2PRIrom (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) : C2PRIAdversary K₁ where
  run pk₁ sk₁ c₁ := do
    let x ← $ᵗ F
    let z₁ ← (simulateQ (romI K₁ Key) (simulateQ
      ((xwingRO K₁ F g Key).IND_CCA_preChallengeImpl (sk₁, x, x • g))
      (A.preChallenge (pk₁, x • g)))).run ∅
    let r ← $ᵗ F
    let kR ← $ᵗ Key
    let z ← (simulateQ (flagR K₁ F g Key sk₁ x (c₁, r • g)
        (K₁.decaps sk₁ c₁, r • (x • g), r • g, x • g))
      (A.postChallenge z₁.1 (c₁, r • g) kR)).run (z₁.2, none, none)
    return z.2.2.2.getD c₁

/-- A recorded decapsulation query is a C2PRI break. -/
theorem flag_dec_le (hK₁ : K₁.Correct) (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    Pr{let w ← flagRun K₁ F g Key A}[w.2.2.isSome = true]
      ≤ c2priAdvantage K₁ (redC2PRIrom K₁ F g Key A) := by
  simp only [c2priAdvantage, c2priExp, flagRun, redC2PRIrom, map_bind, bind_pure_comp,
    Functor.map_map]
  refine prEvent_bind_mono_of_support _ _ _ fun kc _ => ?_
  refine le_of_eq_of_le ((prEvent_bind_congr_of_support _ _ _ fun x _ =>
    prEvent_bind_bind_swap_of_uniform _ _ _).trans (prEvent_bind_bind_swap_of_uniform _ _ _)) ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun x _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun z₁ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun r _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun kR _ => ?_
  rw [hK₁ kc e]
  refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
  have hinv := simulateQ_run_preservesInv _ _
    (rec_inv K₁ F g Key (K₁.keygen kc).2 x (cSt K₁ F g kc e r) (tSt K₁ F g kc e x r) rfl) _ _
    (recInv_init K₁ Key _ _ _ z₁.2) z hz
  change z.2.2.2.isSome = true at h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h1, h2⟩ := hinv.2 c hc
  change decide (z.2.2.2.getD _ ≠ _ ∧ _ = _) = true
  rw [hc, Option.getD_some]
  exact decide_eq_true ⟨h1, h2⟩

end Bridge

end PQSAP
