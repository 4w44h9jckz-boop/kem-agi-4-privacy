/-
Privacy/XWingROM.lean -- X-Wing's X25519 side, in the random oracle model: X-Wing is IND-CCA if
X25519's strong Diffie-Hellman problem is hard and its first half is ciphertext second-preimage
resistant, with the combiner a random oracle.

The scheme is `xwingRO`: `hybridRO` of `XWing.lean`, with a KEM `K₁` (ML-KEM-768's role) as its
first half and the Diffie-Hellman KEM `dhKEM F g` (X25519's role) as its second. Its key is
`H (ss₁, ss₂, c₂, pk₂)`, X-Wing's combiner input, and `H` is VCVio's random oracle: a lazily
sampled table (`randomOracle`), run with `ProbCompRuntime.rom`.

PROVED (`xwing_indcca_of_x25519`): for every IND-CCA adversary `A` against `xwingRO`,

    Adv(A) ≤ preHit A + strongDHAdvantage (redSDH A) + c2priAdvantage K₁ (redC2PRIrom A),

where `redSDH` and `redC2PRIrom` are VCVio programs below. The one hypothesis is `K₁`'s perfect
correctness. The terms:
* `preHit A`, a guessing term: the probability that the adversary's first phase, which runs
  before the challenge exists, puts the challenge's combiner input `t* = (ss₁*, x • Y, Y, X)` in
  the oracle's table, by asking for it or by a decapsulation query. `Y = r • g` is drawn after
  that phase, so for a generator of order `|F|` and `q` queries it is at most `q / |F|`
  (`preHit_le`, below).
* the strong Diffie-Hellman advantage (`strongDHExp`): given `x • g`, `y • g` and a decision
  oracle that says whether `B = x • A`, output `(x * y) • g`. `redSDH` never learns `x`.
* the first half's C2PRI advantage (`c2priExp` of `HybridINDCCASecond.lean`).
Nothing is assumed of the first half's IND-CCA.

The proof:
  1. `advantage_eq`: the advantage is the distance between two experiments with a fixed bit,
     `xrExp true` and `xrExp false`.
  2. `hop`: they differ only in the oracle's answer at `t*`, which one of them programs to the
     challenge key. VCVio's programming lemma (`roSim.prEvent_run_uncached_le_run_cacheQuery`)
     bounds the distance by the probability that `t*` is in the table at the end of a middle
     game that does not program it (`midRun`).
  3. `mid_le_flag`: in that game, `t*` is in the table only if it was before the challenge, or a
     query after it asked for `t*`. The post-challenge oracle `flagR` records such a query: the
     adversary's own, by its group element `x • Y`, or a decapsulation query `(c₁, Y)` with
     `c₁ ≠ c₁*` and `D₁ c₁ = ss₁*`, by `c₁`. The first case is `preHit` (`flag_pre_eq`).
  4. `flag_ro_le`: a recorded group element is `(x * r) • g`. `redSDH` gets `X` and `Y`, makes the
     first half's keys and the challenge's first ciphertext itself, and answers without `x`. A
     combiner input with public key `X` and a group element that the decision oracle puts on the
     line `Z = x • c₂` is read from a table keyed by `(ss₁, c₂)`, and so is a decapsulation query
     `(c₁, c₂)`, at `(D₁ c₁, c₂)`. `pre_proj` and `post_proj` show that this answers as the real
     oracle does, on the merged table (`merge`), and records the same queries.
  5. `flag_dec_le`: a recorded ciphertext is a second preimage of `c₁*`. `redC2PRIrom`, which
     holds `sk₁` and draws `x` itself, outputs it.

PROVED (`preHit_le`): if `A`'s first phase makes at most `q` queries to the random oracle and
to decapsulation, whatever the public key (VCVio's `IsQueryBoundP` with the predicate `counted`;
the adversary's coin flips are not counted), and `r ↦ r • g` is injective (a generator of order
`|F|`), then `preHit A ≤ q / |F|`. With the main theorem (`xwing_indcca_of_x25519_bound`):

    Adv(A) ≤ q / |F| + strongDHAdvantage (redSDH A) + c2priAdvantage K₁ (redC2PRIrom A).

The proof: each counted query adds at most one entry to the table, and a coin flip adds none
(`pre_step`), so the first phase ends with its table's entries in a list of length at most `q`
(`pre_keys`). The third component of `t*` is `r • g` for a uniform `r` drawn after that phase,
and by injectivity at most `q` values of `r` put `t*` in the list (`hit_le`, with VCVio's
`prEvent_uniformSample_mem_le`).

NOT PROVED HERE:
* The curve, its clamping and encodings, and SHA3-256 are not modelled: X25519 is a module over
  `F` with generator `g`, and SHA3-256 is the random oracle. Perfect correctness of the first
  half stands in for ML-KEM's decryption-failure bound.

The suite record `xwingSuite` (`XWingSuite.lean`) takes its IND-CCA field from this theorem and
from `xwing_indcca_of_mlkem` (`XWingMLKEM.lean`), the direction from ML-KEM-768 alone, whichever
gives the smaller bound: its model is this file's random oracle model, and its KEM is `hybridFn`,
which `xwingRO` is when the oracle answers with a function.
-/
import VCVio.OracleComp.QueryTracking.RandomOracle.Programming
import Privacy.XWing
import Privacy.HybridINDCCASecond

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace XWingROM

section Defs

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

end Defs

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

theorem lift_run (oa : ProbComp α) (s : ψ) :
    (StateT.lift oa : StateT ψ ProbComp α).run s = (fun u => (u, s)) <$> oa := by
  simp [StateT.run_lift]

theorem map_map_eq {β γ : Type} (f : β → γ) (g : α → β) (h : α → γ) (m : ProbComp α)
    (hfg : ∀ a, f (g a) = h a) : f <$> (g <$> m) = h <$> m := by
  rw [Functor.map_map]
  exact congrArg (· <$> m) (funext hfg)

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

/-- A step of the lazy random oracle at `pt` adds no entry to the cache but `pt`. -/
theorem ro_keys {pt : D} {s : (D →ₒ R).QueryCache} {z : R × (D →ₒ R).QueryCache}
    (hz : z ∈ support (((D →ₒ R).randomOracle pt).run s)) :
    ∀ t, z.2 t ≠ none → t = pt ∨ s t ≠ none := fun t ht => by
  by_cases h : t = pt
  · exact Or.inl h
  · rw [ro_support_apply (Ne.symm h) hz] at ht
    exact Or.inr ht

end Programming

/-! ## The game with its bit fixed -/

/-! ## The strong Diffie-Hellman problem -/

section StrongDH

variable (F : Type) [CommRing F] [SampleableType F] (G : Type) [AddCommGroup G] [Module F G]
  [DecidableEq G]

/-- The decision oracle of the strong Diffie-Hellman problem: asked `(A, B)`, it says whether
`B = x • A` for the secret scalar `x`. -/
abbrev ddhSpec : OracleSpec (G × G) := (G × G) →ₒ Bool

/-- A strong Diffie-Hellman adversary. Given `x • g` and `y • g`, with uniform sampling and the
decision oracle for `x`, it outputs a guess at `(x * y) • g`. -/
structure StrongDHAdversary where
  run : G → G → OracleComp (unifSpec + ddhSpec G) G

/-- The decision oracle for the scalar `x`, with uniform sampling passed through. -/
noncomputable def ddhImpl (x : F) : QueryImpl (unifSpec + ddhSpec G) ProbComp :=
  QueryImpl.id' unifSpec +
    (fun q : G × G => (pure (decide (q.2 = x • q.1)) : ProbComp Bool) : QueryImpl (ddhSpec G) ProbComp)

omit [SampleableType F] in
/-- The decision oracle's handler leaves a computation that only samples unchanged. -/
theorem ddh_liftM (x : F) {α : Type} (oa : ProbComp α) :
    simulateQ (ddhImpl F G x) (liftM oa : OracleComp (unifSpec + ddhSpec G) α) = oa :=
  (QueryImpl.simulateQ_add_liftM_left _ _ oa).trans (simulateQ_id' oa)

omit [SampleableType F] in
/-- A decision query is answered by the truth. -/
theorem ddh_query_bind (x : F) {α : Type} (q : G × G)
    (k : Bool → OracleComp (unifSpec + ddhSpec G) α) :
    simulateQ (ddhImpl F G x)
        ((liftM ((unifSpec + ddhSpec G).query (.inr q)) : OracleComp (unifSpec + ddhSpec G) Bool)
          >>= k)
      = simulateQ (ddhImpl F G x) (k (decide (q.2 = x • q.1))) := by
  unfold ddhImpl
  exact (QueryImpl.simulateQ_add_query_bind_right (QueryImpl.id' unifSpec)
    (fun q : G × G => (pure (decide (q.2 = x • q.1)) : ProbComp Bool)) q k).trans
    (pure_bind (decide (q.2 = x • q.1)) _)

omit [SampleableType F] in
/-- A step that only samples, lifted to a stateful step, keeps the state. -/
theorem ddh_lift_proj (x : F) {α ψ κ : Type} (q : ProbComp α) (f : ψ → κ) (s : ψ) :
    Prod.map id f <$> simulateQ (ddhImpl F G x)
        ((StateT.lift (liftM q) : StateT ψ (OracleComp (unifSpec + ddhSpec G)) α).run s)
      = (fun u => (u, f s)) <$> q := by
  rw [StateT.run_lift, simulateQ_bind, ddh_liftM]
  simp

variable {G} (g : G)

/-- The strong Diffie-Hellman experiment: the computational Diffie-Hellman problem, with the
decision oracle for the first exponent. -/
noncomputable def strongDHExp (B : StrongDHAdversary G) : ProbComp Bool := do
  let x ← $ᵗ F
  let y ← $ᵗ F
  let Z ← simulateQ (ddhImpl F G x) (B.run (x • g) (y • g))
  return decide (Z = (x * y) • g)

/-- The strong Diffie-Hellman advantage: the probability that the adversary outputs
`(x * y) • g`. -/
noncomputable def strongDHAdvantage (B : StrongDHAdversary G) : ℝ≥0∞ :=
  Pr{let b ← strongDHExp F g B}[b = true]

end StrongDH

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

/-! ## The reduction to strong Diffie-Hellman -/

/-- The second table of the strong Diffie-Hellman reduction: combiner inputs on the receiver's
Diffie-Hellman line, keyed by their first-half secret and X25519 ciphertext. -/
abbrev pSpec : OracleSpec (K₁.SS × G) := (K₁.SS × G) →ₒ Key

/-- The cache that the reduction's two tables stand for. An input whose public key is `x • g`
and whose group element is `x` times its ciphertext is read from `P`, any other from `T`. -/
def merge (x : F) (T : (roSpec K₁ (G := G) Key).QueryCache)
    (P : (pSpec K₁ (G := G) Key).QueryCache) : (roSpec K₁ (G := G) Key).QueryCache :=
  QueryCache.ofFn fun pt => if pt.2.2.2 = x • g ∧ pt.2.1 = x • pt.2.2.1 then P (pt.1, pt.2.2.1)
    else T pt

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType F]
  [SampleableType Key] in
theorem merge_empty (x : F) : merge K₁ F g Key x ∅ ∅ = ∅ := by
  refine QueryCache.ext fun pt => ?_
  simp only [merge, QueryCache.ofFn_apply]
  split_ifs <;> rfl

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] in
/-- An input on the line is answered from `P`, at its key. -/
theorem merge_ro_P (x : F) (T : (roSpec K₁ (G := G) Key).QueryCache)
    (P : (pSpec K₁ (G := G) Key).QueryCache) (pt : K₁.SS × G × G × G)
    (h : pt.2.2.2 = x • g ∧ pt.2.1 = x • pt.2.2.1) :
    (fun z => (z.1, merge K₁ F g Key x T z.2)) <$>
        ((pSpec K₁ (G := G) Key).randomOracle (pt.1, pt.2.2.1)).run P
      = ((roSpec K₁ (G := G) Key).randomOracle pt).run (merge K₁ F g Key x T P) := by
  have hm : merge K₁ F g Key x T P pt = P (pt.1, pt.2.2.1) := by
    simp only [merge, QueryCache.ofFn_apply, h, and_self, ↓reduceIte]
  rw [randomOracle.run_eq, randomOracle.run_eq, hm]
  rcases hP : P (pt.1, pt.2.2.1) with _ | u
  · simp only [map_bind, map_pure]
    refine bind_congr fun u => ?_
    congr 2
    refine QueryCache.ext fun pt' => ?_
    by_cases hpt : pt' = pt
    · subst hpt
      simp only [merge, QueryCache.ofFn_apply, h, and_self, ↓reduceIte,
        QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ hpt]
      simp only [merge, QueryCache.ofFn_apply]
      split_ifs with hl
      · refine QueryCache.cacheQuery_of_ne _ _ fun hk => hpt ?_
        obtain ⟨h1, h2⟩ := Prod.mk.inj hk
        exact Prod.ext h1 (Prod.ext (by rw [hl.2, h.2, h2]) (Prod.ext h2 (by rw [hl.1, h.1])))
      · rfl
  · simp

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] in
/-- An input off the line is answered from `T`. -/
theorem merge_ro_T (x : F) (T : (roSpec K₁ (G := G) Key).QueryCache)
    (P : (pSpec K₁ (G := G) Key).QueryCache) (pt : K₁.SS × G × G × G)
    (h : ¬ (pt.2.2.2 = x • g ∧ pt.2.1 = x • pt.2.2.1)) :
    (fun z => (z.1, merge K₁ F g Key x z.2 P)) <$>
        ((roSpec K₁ (G := G) Key).randomOracle pt).run T
      = ((roSpec K₁ (G := G) Key).randomOracle pt).run (merge K₁ F g Key x T P) := by
  have hm : merge K₁ F g Key x T P pt = T pt := by
    simp only [merge, QueryCache.ofFn_apply, h, ↓reduceIte]
  rw [randomOracle.run_eq, randomOracle.run_eq, hm]
  rcases hT : T pt with _ | u
  · simp only [map_bind, map_pure]
    refine bind_congr fun u => ?_
    congr 2
    refine QueryCache.ext fun pt' => ?_
    by_cases hpt : pt' = pt
    · subst hpt
      simp only [merge, QueryCache.ofFn_apply, h, ↓reduceIte, QueryCache.cacheQuery_self]
    · rw [QueryCache.cacheQuery_of_ne _ _ hpt]
      simp only [merge, QueryCache.ofFn_apply]
      split_ifs with hl
      · rfl
      · exact QueryCache.cacheQuery_of_ne _ _ hpt
  · simp

/-- The reduction's table oracle for one combiner input `pt`, given `X`: if the public key is `X`,
it asks the decision oracle whether the group element is on the line; if so it answers from `P`
at `(pt.1, pt.2.2.1)`, through `onP`, and otherwise from `T`. -/
noncomputable def lookup {σ : Type} (X : G) (pt : K₁.SS × G × G × G)
    (onP : ProbComp (Key × σ)) (onT : ProbComp (Key × σ)) :
    OracleComp (unifSpec + ddhSpec G) (Key × σ) :=
  if pt.2.2.2 = X then
    (liftM ((unifSpec + ddhSpec G).query (.inr (pt.2.2.1, pt.2.1))) :
      OracleComp (unifSpec + ddhSpec G) Bool) >>= fun b => if b then liftM onP else liftM onT
  else liftM onT

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType F]
  [SampleableType Key] in
theorem simulateQ_lookup {σ : Type} (x : F) (pt : K₁.SS × G × G × G)
    (onP : ProbComp (Key × σ)) (onT : ProbComp (Key × σ)) :
    simulateQ (ddhImpl F G x) (lookup K₁ Key (x • g) pt onP onT)
      = if pt.2.2.2 = x • g ∧ pt.2.1 = x • pt.2.2.1 then onP else onT := by
  unfold lookup
  by_cases hX : pt.2.2.2 = x • g
  · rw [ite_eq_left hX, ddh_query_bind]
    by_cases hZ : pt.2.1 = x • pt.2.2.1
    · simp only [hZ, hX, decide_true, and_self, ↓reduceIte, ddh_liftM]
    · simp only [hZ, decide_false, Bool.false_eq_true, and_false, ↓reduceIte, ddh_liftM]
  · simp only [hX, false_and, ↓reduceIte, ddh_liftM]

/-- The reduction's oracles before the challenge, without `x`. A combiner input that the
decision oracle puts on the receiver's line is answered from `P`, and so is a decapsulation
query `(c₁, c₂)`, at `(D₁ c₁, c₂)`; any other input from `T`. -/
noncomputable def sdhPre (sk₁ : K₁.SK) (X : G) :
    QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec)
      (StateT ((roSpec K₁ (G := G) Key).QueryCache × (pSpec K₁ (G := G) Key).QueryCache)
        (OracleComp (unifSpec + ddhSpec G))) :=
  QueryImpl.add
    (QueryImpl.add (fun n => StateT.lift (liftM (unifSpec.query n : ProbComp (Fin (n + 1)))))
      fun pt => StateT.mk fun σ => lookup K₁ Key X pt
        ((fun z => (z.1, σ.1, z.2)) <$>
          ((pSpec K₁ (G := G) Key).randomOracle (pt.1, pt.2.2.1)).run σ.2)
        ((fun z => (z.1, z.2, σ.2)) <$> ((roSpec K₁ (G := G) Key).randomOracle pt).run σ.1))
    fun c => StateT.mk fun σ => liftM ((fun z => (some z.1, σ.1, z.2)) <$>
      ((pSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, c.2)).run σ.2)

omit [DecidableEq K₁.CT] in
/-- The reduction's pre-challenge oracles answer as `preR` does, on the merged cache. -/
theorem pre_proj (sk₁ : K₁.SK) (x : F) (t : ((xwingRO K₁ F g Key).IND_CCA_oracleSpec).Domain)
    (σ : (roSpec K₁ (G := G) Key).QueryCache × (pSpec K₁ (G := G) Key).QueryCache) :
    Prod.map id (fun σ => merge K₁ F g Key x σ.1 σ.2) <$>
        simulateQ (ddhImpl F G x) ((sdhPre K₁ F g Key sk₁ (x • g) t).run σ)
      = (preR K₁ F g Key sk₁ x t).run (merge K₁ F g Key x σ.1 σ.2) := by
  rcases t with (n | pt) | c
  · dsimp only [sdhPre, preR, QueryImpl.add]
    erw [roSim.run_apply_inl]
    exact ddh_lift_proj F G x _ _ _
  · dsimp only [sdhPre, preR, QueryImpl.add]
    change _ = ((roSpec K₁ (G := G) Key).randomOracle pt).run (merge K₁ F g Key x σ.1 σ.2)
    erw [simulateQ_lookup]
    split_ifs with h
    · exact (map_map_eq _ _ _ _ fun _ => rfl).trans (merge_ro_P K₁ F g Key x σ.1 σ.2 pt h)
    · exact (map_map_eq _ _ _ _ fun _ => rfl).trans (merge_ro_T K₁ F g Key x σ.1 σ.2 pt h)
  · dsimp only [sdhPre, preR, QueryImpl.add]
    erw [ddh_liftM, StateT.run_map,
      ← merge_ro_P K₁ F g Key x σ.1 σ.2 (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) ⟨rfl, rfl⟩]
    exact (map_map_eq _ _ (fun z => (some z.1, merge K₁ F g Key x σ.1 z.2)) _ fun _ => rfl).trans
      (map_map_eq (fun p : Key × (roSpec K₁ (G := G) Key).QueryCache => (some p.1, p.2))
        (fun z : Key × (pSpec K₁ (G := G) Key).QueryCache => (z.1, merge K₁ F g Key x σ.1 z.2))
        _ _ fun _ => rfl).symm

/-- The reduction's oracles after the challenge `cS`, whose first-half secret is `ssS`. They add
to `sdhPre` the refusal of `cS` and the records of `flagR`: a query on the line at `(ssS, cS.2)`,
by its group element, and a decapsulation query at `(ssS, cS.2)`, by its first ciphertext. -/
noncomputable def sdhPost (sk₁ : K₁.SK) (X : G) (cS : K₁.CT × G) (ssS : K₁.SS) :
    QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec)
      (StateT ((roSpec K₁ (G := G) Key).QueryCache × (pSpec K₁ (G := G) Key).QueryCache ×
        Option G × Option K₁.CT) (OracleComp (unifSpec + ddhSpec G))) :=
  QueryImpl.add
    (QueryImpl.add (fun n => StateT.lift (liftM (unifSpec.query n : ProbComp (Fin (n + 1)))))
      fun pt => StateT.mk fun σ => lookup K₁ Key X pt
        ((fun z => (z.1, σ.1, z.2, if pt.1 = ssS ∧ pt.2.2.1 = cS.2 then some pt.2.1 else σ.2.2.1,
            σ.2.2.2)) <$> ((pSpec K₁ (G := G) Key).randomOracle (pt.1, pt.2.2.1)).run σ.2.1)
        ((fun z => (z.1, z.2, σ.2)) <$> ((roSpec K₁ (G := G) Key).randomOracle pt).run σ.1))
    fun c => StateT.mk fun σ =>
      if c = cS then pure (none, σ)
      else liftM ((fun z => (some z.1, σ.1, z.2, σ.2.2.1,
          if K₁.decaps sk₁ c.1 = ssS ∧ c.2 = cS.2 then some c.1 else σ.2.2.2)) <$>
        ((pSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, c.2)).run σ.2.1)

/-- The state of `flagR` that the reduction's state stands for. -/
def projQ (x : F) (σ : (roSpec K₁ (G := G) Key).QueryCache × (pSpec K₁ (G := G) Key).QueryCache ×
    Option G × Option K₁.CT) :
    (roSpec K₁ (G := G) Key).QueryCache × Option G × Option K₁.CT :=
  (merge K₁ F g Key x σ.1 σ.2.1, σ.2.2.1, σ.2.2.2)

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] in
theorem post_ro (x : F) (cS : K₁.CT × G) (ssS : K₁.SS) (pt : K₁.SS × G × G × G)
    (σ : (roSpec K₁ (G := G) Key).QueryCache × (pSpec K₁ (G := G) Key).QueryCache ×
      Option G × Option K₁.CT) :
    Prod.map id (projQ K₁ F g Key x) <$> simulateQ (ddhImpl F G x) (lookup K₁ Key (x • g) pt
        ((fun z => (z.1, σ.1, z.2, if pt.1 = ssS ∧ pt.2.2.1 = cS.2 then some pt.2.1 else σ.2.2.1,
            σ.2.2.2)) <$> ((pSpec K₁ (G := G) Key).randomOracle (pt.1, pt.2.2.1)).run σ.2.1)
        ((fun z => (z.1, z.2, σ.2)) <$> ((roSpec K₁ (G := G) Key).randomOracle pt).run σ.1))
      = (fun z => (z.1, z.2, if pt = (ssS, x • cS.2, cS.2, x • g) then some pt.2.1 else σ.2.2.1,
          σ.2.2.2)) <$>
        ((roSpec K₁ (G := G) Key).randomOracle pt).run (merge K₁ F g Key x σ.1 σ.2.1) := by
  rw [simulateQ_lookup]
  by_cases h : pt.2.2.2 = x • g ∧ pt.2.1 = x • pt.2.2.1
  · have hcond : (pt.1 = ssS ∧ pt.2.2.1 = cS.2) ↔ pt = (ssS, x • cS.2, cS.2, x • g) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact Prod.ext h1 (Prod.ext (by rw [h.2, h2]) (Prod.ext h2 h.1))
      · rintro rfl
        exact ⟨rfl, rfl⟩
    rw [ite_eq_left h, ← merge_ro_P K₁ F g Key x σ.1 σ.2.1 pt h, Functor.map_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun z => ?_)
    simp only [Prod.map_apply, id, projQ, if_congr hcond rfl rfl]
  · have hne : pt ≠ (ssS, x • cS.2, cS.2, x • g) := fun he => h (he ▸ ⟨rfl, rfl⟩)
    rw [ite_eq_right h, ← merge_ro_T K₁ F g Key x σ.1 σ.2.1 pt h, Functor.map_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun z => ?_)
    simp only [Prod.map_apply, id, projQ, hne, ↓reduceIte]

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] in
theorem post_dec (x : F) (sk₁ : K₁.SK) (cS : K₁.CT × G) (ssS : K₁.SS) (c : K₁.CT × G)
    (σ : (roSpec K₁ (G := G) Key).QueryCache × (pSpec K₁ (G := G) Key).QueryCache ×
      Option G × Option K₁.CT) :
    Prod.map id (projQ K₁ F g Key x) <$> simulateQ (ddhImpl F G x)
        (liftM ((fun z => (some z.1, σ.1, z.2, σ.2.2.1,
          if K₁.decaps sk₁ c.1 = ssS ∧ c.2 = cS.2 then some c.1 else σ.2.2.2)) <$>
        ((pSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, c.2)).run σ.2.1))
      = (fun z => (some z.1, z.2, σ.2.2.1,
          if (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) = (ssS, x • cS.2, cS.2, x • g) then some c.1
          else σ.2.2.2)) <$>
        ((roSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)).run
          (merge K₁ F g Key x σ.1 σ.2.1) := by
  have hcond : (K₁.decaps sk₁ c.1 = ssS ∧ c.2 = cS.2)
      ↔ (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) = (ssS, x • cS.2, cS.2, x • g) := by
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
    · intro he
      exact ⟨congrArg Prod.fst he, congrArg (fun p => p.2.2.1) he⟩
  rw [ddh_liftM, ← merge_ro_P K₁ F g Key x σ.1 σ.2.1 (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)
    ⟨rfl, rfl⟩, Functor.map_map, Functor.map_map]
  refine congrArg (· <$> _) (funext fun z => ?_)
  simp only [Prod.map_apply, id, projQ, if_congr hcond rfl rfl]

/-- The reduction's post-challenge oracles answer as `flagR` does, on the merged cache, and
record the same queries. -/
theorem post_proj (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) (ssS : K₁.SS)
    (t : ((xwingRO K₁ F g Key).IND_CCA_oracleSpec).Domain)
    (σ : (roSpec K₁ (G := G) Key).QueryCache × (pSpec K₁ (G := G) Key).QueryCache ×
      Option G × Option K₁.CT) :
    Prod.map id (projQ K₁ F g Key x) <$>
        simulateQ (ddhImpl F G x) ((sdhPost K₁ F g Key sk₁ (x • g) cS ssS t).run σ)
      = (flagR K₁ F g Key sk₁ x cS (ssS, x • cS.2, cS.2, x • g) t).run (projQ K₁ F g Key x σ) := by
  rcases t with (n | pt) | c
  · dsimp only [sdhPost, flagR, QueryImpl.add]
    exact (ddh_lift_proj F G x _ _ _).trans (lift_run _ _).symm
  · exact post_ro K₁ F g Key x cS ssS pt σ
  · dsimp only [sdhPost, flagR, QueryImpl.add]
    by_cases h : c = cS
    · simp only [h, ↓reduceIte]
      exact (congrArg _ (simulateQ_pure _ _)).trans (map_pure _ _)
    · simp only [h, ↓reduceIte]
      exact post_dec K₁ F g Key x sk₁ cS ssS c σ

omit [DecidableEq K₁.CT] in
/-- The reduction's whole first phase, run under the decision oracle, projects to the real one. -/
theorem pre_sim (sk₁ : K₁.SK) (x : F) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec α) :
    (simulateQ (preR K₁ F g Key sk₁ x) oa).run ∅
      = Prod.map id (fun σ => merge K₁ F g Key x σ.1 σ.2) <$>
          simulateQ (ddhImpl F G x) ((simulateQ (sdhPre K₁ F g Key sk₁ (x • g)) oa).run (∅, ∅)) := by
  rw [simulateQ_StateT_compose (sdhPre K₁ F g Key sk₁ (x • g)) (ddhImpl F G x)
      (fun t => StateT.mk fun s => simulateQ (ddhImpl F G x) ((sdhPre K₁ F g Key sk₁ (x • g) t).run s))
      (fun _ _ => rfl)]
  calc (simulateQ (preR K₁ F g Key sk₁ x) oa).run ∅
      = (simulateQ (preR K₁ F g Key sk₁ x) oa).run (merge K₁ F g Key x ∅ ∅) := by
        rw [merge_empty]
    _ = _ := (OracleComp.map_run_simulateQ_eq_of_query_map_eq
        (fun t => StateT.mk fun s =>
          simulateQ (ddhImpl F G x) ((sdhPre K₁ F g Key sk₁ (x • g) t).run s))
        (preR K₁ F g Key sk₁ x) (fun σ => merge K₁ F g Key x σ.1 σ.2)
        (fun t s => pre_proj K₁ F g Key sk₁ x t s) oa (∅, ∅)).symm

/-- The reduction's whole second phase, run under the decision oracle, projects to `flagR`'s. -/
theorem post_sim (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) (ssS : K₁.SS) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec α)
    (T : (roSpec K₁ (G := G) Key).QueryCache) (P : (pSpec K₁ (G := G) Key).QueryCache) :
    (simulateQ (flagR K₁ F g Key sk₁ x cS (ssS, x • cS.2, cS.2, x • g)) oa).run
        (merge K₁ F g Key x T P, none, none)
      = Prod.map id (projQ K₁ F g Key x) <$> simulateQ (ddhImpl F G x)
          ((simulateQ (sdhPost K₁ F g Key sk₁ (x • g) cS ssS) oa).run (T, P, none, none)) := by
  rw [simulateQ_StateT_compose (sdhPost K₁ F g Key sk₁ (x • g) cS ssS) (ddhImpl F G x)
      (fun t => StateT.mk fun s =>
        simulateQ (ddhImpl F G x) ((sdhPost K₁ F g Key sk₁ (x • g) cS ssS t).run s))
      (fun _ _ => rfl)]
  exact (OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (fun t => StateT.mk fun s =>
      simulateQ (ddhImpl F G x) ((sdhPost K₁ F g Key sk₁ (x • g) cS ssS t).run s))
    (flagR K₁ F g Key sk₁ x cS (ssS, x • cS.2, cS.2, x • g)) (projQ K₁ F g Key x)
    (fun t s => post_proj K₁ F g Key sk₁ x cS ssS t s) oa (T, P, none, none)).symm

/-- The reduction to strong Diffie-Hellman. Given `X` and `Y`, it makes the first half's keys
and the challenge's first ciphertext itself, and plays the game with `X` as the receiver's
X25519 key and `Y` as the challenge's X25519 ciphertext, answering with `sdhPre` and `sdhPost`,
which need no `x`. It outputs the group element of a recorded query at the challenge point. -/
noncomputable def redSDH (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) : StrongDHAdversary G where
  run X Y := do
    let kc ← (liftM ($ᵗ K₁.Coins) : OracleComp (unifSpec + ddhSpec G) K₁.Coins)
    let z₁ ← (simulateQ (sdhPre K₁ F g Key (K₁.keygen kc).2 X)
      (A.preChallenge ((K₁.keygen kc).1, X))).run (∅, ∅)
    let e ← (liftM ($ᵗ K₁.Coins) : OracleComp (unifSpec + ddhSpec G) K₁.Coins)
    let kR ← (liftM ($ᵗ Key) : OracleComp (unifSpec + ddhSpec G) Key)
    let z ← (simulateQ (sdhPost K₁ F g Key (K₁.keygen kc).2 X
        ((K₁.encaps (K₁.keygen kc).1 e).2, Y) (K₁.encaps (K₁.keygen kc).1 e).1)
      (A.postChallenge z₁.1 ((K₁.encaps (K₁.keygen kc).1 e).2, Y) kR)).run
        (z₁.2.1, z₁.2.2, none, none)
    return z.2.2.2.1.getD 0

/-- A query recorded at the challenge point is a strong Diffie-Hellman break. -/
theorem flag_ro_le (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    Pr{let w ← flagRun K₁ F g Key A}[w.2.1.isSome = true]
      ≤ strongDHAdvantage F g (redSDH K₁ F g Key A) := by
  simp only [strongDHAdvantage, strongDHExp, flagRun, map_bind, bind_pure_comp, Functor.map_map]
  refine le_of_eq_of_le ((prEvent_bind_bind_swap_of_uniform _ _ _).trans
    (prEvent_bind_congr_of_support _ _ _ fun x _ =>
      (prEvent_bind_congr_of_support _ _ _ fun kc _ =>
        (prEvent_bind_congr_of_support _ _ _ fun z₁ _ => prEvent_bind_bind_swap_of_uniform _ _ _).trans
          (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
        (prEvent_bind_bind_swap_of_uniform _ _ _))) ?_
  refine prEvent_bind_mono_of_support _ _ _ fun x _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun r _ => ?_
  simp only [redSDH, simulateQ_bind, ddh_liftM, map_bind, bind_pure_comp]
  refine prEvent_bind_mono_of_support _ _ _ fun kc _ => ?_
  rw [preRun, pre_compose, pre_sim, bind_map_left]
  refine prEvent_bind_mono_of_support _ _ _ fun z₁ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun kR _ => ?_
  have htS : tSt K₁ F g kc e x r = ((K₁.encaps (K₁.keygen kc).1 e).1,
      x • (cSt K₁ F g kc e r).2, (cSt K₁ F g kc e r).2, x • g) := by
    simp only [tSt, cSt]
    rw [smul_comm r x g]
  simp only [Prod.map_fst, Prod.map_snd, id_eq]
  rw [htS, post_sim, simulateQ_map, Functor.map_map, Functor.map_map]
  refine prEvent_mono_of_support _ _ _ fun w hw h => ?_
  have hw' : Prod.map id (projQ K₁ F g Key x) w ∈ support ((simulateQ (flagR K₁ F g Key
      (K₁.keygen kc).2 x (cSt K₁ F g kc e r) ((K₁.encaps (K₁.keygen kc).1 e).1,
        x • (cSt K₁ F g kc e r).2, (cSt K₁ F g kc e r).2, x • g))
      (A.postChallenge z₁.1 (cSt K₁ F g kc e r) kR)).run
        (merge K₁ F g Key x z₁.2.1 z₁.2.2, none, none)) := by
    rw [post_sim, support_map]
    exact Set.mem_image_of_mem _ hw
  have hinv := simulateQ_run_preservesInv _ _
    (rec_inv K₁ F g Key (K₁.keygen kc).2 x (cSt K₁ F g kc e r) _ rfl) _ _
    (recInv_init K₁ Key _ _ _ _) _ hw'
  change w.2.2.2.1.isSome = true at h
  obtain ⟨Z, hZ⟩ := Option.isSome_iff_exists.mp h
  change decide (w.2.2.2.1.getD 0 = (x * r) • g) = true
  rw [hZ, Option.getD_some, hinv.1 Z hZ]
  exact decide_eq_true (mul_smul x r g).symm

/-! ## The theorem -/

/-! ## The guessing term -/

/-- The queries a query bound counts: the random oracle's and decapsulation's. The adversary's
coin flips (`unifSpec`) are not counted. -/
def counted {ι₁ ι₂ : Type} : (ℕ ⊕ ι₁) ⊕ ι₂ → Bool
  | .inl (.inl _) => false
  | _ => true

omit [DecidableEq K₁.CT] in
/-- A step of `preR` adds at most one entry to the cache, and a coin flip adds none. -/
theorem pre_step (sk₁ : K₁.SK) (x : F) (t : ((xwingRO K₁ F g Key).IND_CCA_oracleSpec).Domain)
    (s : (roSpec K₁ (G := G) Key).QueryCache) {z : _ × (roSpec K₁ (G := G) Key).QueryCache}
    (hz : z ∈ support ((preR K₁ F g Key sk₁ x t).run s)) :
    (counted t = false → z.2 = s)
      ∧ (counted t = true → ∃ pt, ∀ t', z.2 t' ≠ none → t' = pt ∨ s t' ≠ none) := by
  rcases t with (n | pt) | c
  · dsimp only [preR, QueryImpl.add] at hz
    erw [roSim.run_apply_inl, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩
  · change z ∈ support (((roSpec K₁ (G := G) Key).randomOracle pt).run s) at hz
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨pt, ro_keys hz⟩⟩
  · change z ∈ support ((some <$> (roSpec K₁ (G := G) Key).randomOracle
      (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g) : StateT _ ProbComp _).run s) at hz
    rw [StateT.run_map, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨fun h => Bool.noConfusion h, fun _ => ⟨_, ro_keys hw⟩⟩

omit [DecidableEq K₁.CT] in
/-- A run of `preR` with at most `n` counted queries, from a cache whose entries are in `l₀`,
ends with a cache whose entries are in a list of length at most `n + |l₀|`. -/
theorem pre_keys (sk₁ : K₁.SK) (x : F) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec α) (n : ℕ)
    (hq : IsQueryBoundP oa (fun t => counted t = true) n)
    (s : (roSpec K₁ (G := G) Key).QueryCache) (l₀ : List (K₁.SS × G × G × G))
    (hs : ∀ t, s t ≠ none → t ∈ l₀)
    (z : α × (roSpec K₁ (G := G) Key).QueryCache)
    (hz : z ∈ support ((simulateQ (preR K₁ F g Key sk₁ x) oa).run s)) :
    ∃ l : List (K₁.SS × G × G × G), l.length ≤ n + l₀.length ∧ ∀ t, z.2 t ≠ none → t ∈ l := by
  induction oa using OracleComp.inductionOn generalizing n s l₀ z with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨l₀, Nat.le_add_left _ _, hs⟩
  | query_bind t mx ih =>
    have hq' := (isQueryBoundP_query_bind_iff _ t mx n).1 hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨h0, h1⟩ := pre_step K₁ F g Key sk₁ x t s hw
    cases ht : counted t
    · have hb := hq'.2 w.1
      rw [ite_eq_right (by simp [ht])] at hb
      rw [h0 ht] at hz
      exact ih w.1 n hb s l₀ hs z hz
    · obtain ⟨pt, hpt⟩ := h1 ht
      have hpos : 0 < n := by
        rcases hq'.1 with h | h
        · exact absurd ht h
        · exact h
      have hb := hq'.2 w.1
      rw [ite_eq_left ht] at hb
      obtain ⟨l, hl, hlz⟩ := ih w.1 (n - 1) hb w.2 (pt :: l₀) (fun t' h => by
        rcases hpt t' h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs t' h')) z hz
      refine ⟨l, ?_, hlz⟩
      rw [List.length_cons] at hl
      omega

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType Key] in
/-- If `r ↦ r • g` is injective, a uniform `r` puts the challenge input `tSt kc e x r` among the
entries of a cache whose entries are in `l` with probability at most `|l| / |F|`: the input's
third component is `r • g`. -/
theorem hit_le [Fintype F] (hg : Function.Injective fun r : F => r • g) (kc e : K₁.Coins) (x : F)
    (c : (roSpec K₁ (G := G) Key).QueryCache) (l : List (K₁.SS × G × G × G))
    (hc : ∀ t, c t ≠ none → t ∈ l) :
    Pr{let r ← $ᵗ F}[c (tSt K₁ F g kc e x r) ≠ none] ≤ l.length / Fintype.card F := by
  classical
  let L : List F := (l.map fun t => t.2.2.1).filterMap fun Y =>
    if h : ∃ r : F, r • g = Y then some h.choose else none
  have hL : ∀ r, c (tSt K₁ F g kc e x r) ≠ none → r ∈ L := fun r h => by
    have hm : r • g ∈ l.map fun t => t.2.2.1 := List.mem_map_of_mem (hc _ h)
    refine List.mem_filterMap.2 ⟨r • g, hm, ?_⟩
    have he : ∃ r' : F, r' • g = r • g := ⟨r, rfl⟩
    rw [dite_eq_left he]
    exact congrArg some (hg he.choose_spec)
  calc _ ≤ Pr{let r ← $ᵗ F}[r ∈ L] := prEvent_mono_of_support _ _ _ fun r _ h => hL r h
    _ ≤ L.length / Fintype.card F := SampleableType.prEvent_uniformSample_mem_le L
    _ ≤ l.length / Fintype.card F := by
        gcongr
        exact (List.length_filterMap_le _ _).trans (by simp)

omit [DecidableEq K₁.CT] in
/-- **The guessing term is at most `q / |F|`.** If the adversary's first phase makes at most `q`
queries to the random oracle and to decapsulation, whatever the public key, and `r ↦ r • g` is
injective (a generator of order `|F|`), then `preHit A ≤ q / |F|`. -/
theorem preHit_le [Fintype F] (hg : Function.Injective fun r : F => r • g)
    (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (q : ℕ)
    (hq : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q) :
    preHit K₁ F g Key A ≤ q / Fintype.card F := by
  unfold preHit preHitExp
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun kc _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun x _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z₁ hz₁ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun e _ => ?_
  unfold preRun at hz₁
  rw [pre_compose] at hz₁
  obtain ⟨l, hl, hkeys⟩ :=
    pre_keys K₁ F g Key _ x _ q (hq _) ∅ [] (fun t h => absurd rfl h) z₁ hz₁
  rw [bind_pure_comp, prEvent_map]
  refine le_trans (le_of_eq ?_) ((hit_le K₁ F g Key hg kc e x z₁.2 l hkeys).trans ?_)
  · exact prEvent_congr _ _ _ fun r => by simp
  · gcongr
    simpa using hl

/-- **X-Wing's X25519 side, in the random oracle model.** With the combiner a random oracle,
X-Wing's IND-CCA advantage is at most the sum of three terms:
- `preHit A`, the probability that the adversary's first phase, which runs before the challenge
  exists, asks the oracle at the challenge's combiner input, directly or through decapsulation;
- the strong Diffie-Hellman advantage of `redSDH A`, which never learns the receiver's X25519
  secret `x`;
- the C2PRI advantage of `redC2PRIrom A` against the first half.

`hK₁` is the first half's correctness. The first half's IND-CCA is not assumed. -/
theorem xwing_indcca_of_x25519 (hK₁ : K₁.Correct) (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A
      ≤ preHit K₁ F g Key A + strongDHAdvantage F g (redSDH K₁ F g Key A)
        + c2priAdvantage K₁ (redC2PRIrom K₁ F g Key A) := by
  rw [advantage_eq]
  calc _ ≤ Pr{let w ← midRun K₁ F g Key A}[w.2 ≠ none] := hop K₁ F g Key A
    _ ≤ Pr{let w ← flagRun K₁ F g Key A}[w.1 = true ∨ w.2.1.isSome = true ∨ w.2.2.isSome = true] :=
        mid_le_flag K₁ F g Key A
    _ ≤ Pr{let w ← flagRun K₁ F g Key A}[w.1 = true]
          + Pr{let w ← flagRun K₁ F g Key A}[w.2.1.isSome = true ∨ w.2.2.isSome = true] :=
        prEvent_or_le _ _ _
    _ ≤ Pr{let w ← flagRun K₁ F g Key A}[w.1 = true]
          + (Pr{let w ← flagRun K₁ F g Key A}[w.2.1.isSome = true]
            + Pr{let w ← flagRun K₁ F g Key A}[w.2.2.isSome = true]) :=
        add_le_add le_rfl (prEvent_or_le _ _ _)
    _ ≤ _ := by
        rw [flag_pre_eq, ← add_assoc]
        exact add_le_add (add_le_add le_rfl (flag_ro_le K₁ F g Key A)) (flag_dec_le K₁ F g Key hK₁ A)

/-- **X-Wing's X25519 side, with the guessing term bounded.** If the adversary's first phase makes
at most `q` queries to the random oracle and to decapsulation and `r ↦ r • g` is injective, its
IND-CCA advantage is at most `q / |F|` plus the strong Diffie-Hellman advantage of `redSDH A`
and the C2PRI advantage of `redC2PRIrom A`. -/
theorem xwing_indcca_of_x25519_bound [Fintype F] (hK₁ : K₁.Correct)
    (hg : Function.Injective fun r : F => r • g) (A : (xwingRO K₁ F g Key).IND_CCA_Adversary)
    (q : ℕ) (hq : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q) :
    (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A
      ≤ q / Fintype.card F + strongDHAdvantage F g (redSDH K₁ F g Key A)
        + c2priAdvantage K₁ (redC2PRIrom K₁ F g Key A) :=
  (xwing_indcca_of_x25519 K₁ F g Key hK₁ A).trans
    (add_le_add (add_le_add (preHit_le K₁ F g Key hg A q hq) le_rfl) le_rfl)

end Bridge

end XWingROM

end PQSAP
