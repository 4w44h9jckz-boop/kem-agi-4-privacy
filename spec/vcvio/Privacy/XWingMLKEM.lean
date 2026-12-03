/-
Privacy/XWingMLKEM.lean -- X-Wing's ML-KEM side, in the random oracle model: X-Wing is IND-CCA
if its first half is, with the combiner a random oracle. This direction does not rest on X25519.

The scheme is `xwingRO` of `XWingROM.lean`: `hybridRO` with a KEM `K₁` (ML-KEM-768's role) as its
first half, the Diffie-Hellman KEM as its second, and the combiner `H (ss₁, ss₂, c₂, pk₂)` as
VCVio's random oracle.

PROVED (`xwing_indcca_of_mlkem`): for every IND-CCA adversary `A` against `xwingRO`,

    Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redMLKEM A) + mlHit A,

where `redMLKEM` is a VCVio program below and the first term is VCVio's IND-CCA advantage for
`K₁` in the standard model. The one hypothesis is `K₁`'s perfect correctness; nothing is assumed
of X25519. If the adversary's two phases make at most `q₁` and `q₂` queries to the random oracle
and to decapsulation, whatever their inputs (`IsQueryBoundP` with `counted`; coin flips are not
counted), the guessing term `mlHit A` is at most `(q₁ + q₂) / |SS₁|` (`mlHit_le`), and

    Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redMLKEM A) + (q₁ + q₂) / |SS₁|   (`xwing_indcca_of_mlkem_bound`).

The proof:
  1. `advantage_eq` and `hop` (`XWingROM.lean`): the advantage is at most the probability that
     the challenge's combiner input `t* = (ss₁*, r • X, r • g, X)` is in the oracle's table when
     the adversary stops, in a game where the adversary gets a uniform key (`midRun`).
  2. `redMLKEM` plays that game around its own challenge `(c₁*, k)`. It draws the X25519 key `x`
     and the challenge's `r` itself, keeps the random oracle's table, and answers a decapsulation
     query `(c₁, c₂)` through its own decapsulation oracle at `c₁`, or with `k` if `c₁ = c₁*`. It
     outputs whether `(k, r • X, r • g, X)` is in the table. With `k` the real key its game is the
     middle game (`ml_real`: `K₁`'s correctness makes its answer at `c₁*` the real one), so the
     probability of step 1 is at most `K₁`'s IND-CCA advantage plus the probability with `k`
     uniform, `mlHit A`.
  3. `mlHit_le`: a uniform `k = u` enters only the combiner inputs `(u, ·)`, in the answers to
     queries that reuse `c₁*` and in the point the reduction looks up. This is VCVio's hidden-seed
     setting (`SecretEncoding`): the input `(u, p)` is the derivation of `p` under the seed `u`
     (`seedEnc`), and the whole game is one program with derivation queries (`hsGame`, equal in
     distribution by `ml_rand_eq`). VCVio's lemma (`SecretEncoding.prEvent_realImpl_le_add_mul`)
     bounds an event of that game by the same event in an ideal game, where derivations come
     from a separate table, plus `q / |SS₁|` for `q` public queries (`hsGame_bound`: `q₁ + q₂`).
     In the ideal game the derivation table never holds `(r • X, r • g, X)`, since a query that
     reuses `c₁*` differs from the challenge in its `c₂` (`hs_ideal`), so the event there has
     probability zero.

NOT PROVED HERE:
* The curve, SHA3-256 and ML-KEM's decryption failures, as in `XWingROM.lean`: perfect
  correctness of the first half stands in for ML-KEM's decryption-failure bound.
* The random oracle is classical. An adversary that queries SHA3-256 in superposition (the
  quantum random oracle model) is not covered, so this theorem is not by itself a post-quantum
  proof; it removes X25519 from the assumption, not the classical oracle.

With `XWingROM.lean`, X-Wing is IND-CCA in the random oracle model if either half's assumption
holds; the suite record `xwingSuite` (`XWingSuite.lean`) states the smaller of the two bounds.
-/
import VCVio.OracleComp.QueryTracking.RandomOracle.HiddenSeed
import Privacy.XWingROM

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace XWingROM

section MLKEM

variable (K₁ : KEM) [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS]
  (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]

/-! ## The reduction -/

/-- The first half's IND-CCA oracles: coin flips and its decapsulation. -/
abbrev k1Spec := unifSpec + (K₁.CT →ₒ Option K₁.SS)

/-- The reduction's answer to a decapsulation query `c` whose first ciphertext its own oracle
answers with `o`: the random oracle at the combiner input. -/
noncomputable def onDec (x : F) (c : K₁.CT × G) (s : (roSpec K₁ (G := G) Key).QueryCache)
    (o : Option K₁.SS) : OracleComp (k1Spec K₁) (Option Key × (roSpec K₁ (G := G) Key).QueryCache) :=
  match o with
  | some k => liftM ((fun z => (some z.1, z.2)) <$>
      ((roSpec K₁ (G := G) Key).randomOracle (k, x • c.2, c.2, x • g)).run s)
  | none => pure (none, s)

/-- The reduction's oracles before the challenge: the random oracle on its own table, and a
decapsulation query `(c₁, c₂)` through its own decapsulation oracle at `c₁`. -/
noncomputable def mlPre (x : F) :
    QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec)
      (StateT (roSpec K₁ (G := G) Key).QueryCache (OracleComp (k1Spec K₁))) :=
  QueryImpl.add (fun t => StateT.mk fun s => liftM (((romI K₁ Key) t).run s))
    fun c => StateT.mk fun s =>
      (query (spec := k1Spec K₁) (.inr c.1) : OracleComp (k1Spec K₁) (Option K₁.SS)) >>=
        onDec K₁ F g Key x c s

/-- After the challenge `cS`, with challenge key `k`: the challenge is refused, a query that
reuses its first ciphertext is answered with `k`, and every other query as before. -/
noncomputable def mlPost (x : F) (cS : K₁.CT × G) (k : K₁.SS) :
    QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec)
      (StateT (roSpec K₁ (G := G) Key).QueryCache (OracleComp (k1Spec K₁))) :=
  QueryImpl.add (fun t => StateT.mk fun s => liftM (((romI K₁ Key) t).run s))
    fun c => StateT.mk fun s =>
      if c = cS then pure (none, s)
      else if c.1 = cS.1 then onDec K₁ F g Key x c s (some k)
      else (query (spec := k1Spec K₁) (.inr c.1) : OracleComp (k1Spec K₁) (Option K₁.SS)) >>=
        onDec K₁ F g Key x c s

/-- **The reduction to the first half's IND-CCA.** It draws the X25519 key `x` itself, keeps the
random oracle's table, and answers decapsulation through its own oracle. On its challenge
`(c₁*, k)` it draws `r`, gives the adversary `(c₁*, r • g)` with a uniform key, answers queries
that reuse `c₁*` with `k`, and outputs whether the combiner input `(k, r • X, r • g, X)` is in
the table when the adversary stops. -/
noncomputable def redMLKEM (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    K₁.toScheme.IND_CCA_Adversary where
  State := A.State × F × (roSpec K₁ (G := G) Key).QueryCache
  preChallenge pk₁ := do
    let x ← (liftM ($ᵗ F) : OracleComp (k1Spec K₁) F)
    let z ← (simulateQ (mlPre K₁ F g Key x) (A.preChallenge (pk₁, x • g))).run ∅
    return (z.1, x, z.2)
  postChallenge s c₁ k := do
    let r ← (liftM ($ᵗ F) : OracleComp (k1Spec K₁) F)
    let kR ← (liftM ($ᵗ Key) : OracleComp (k1Spec K₁) Key)
    let z ← (simulateQ (mlPost K₁ F g Key s.2.1 (c₁, r • g) k)
      (A.postChallenge s.1 (c₁, r • g) kR)).run s.2.2
    return (z.2 (k, r • (s.2.1 • g), r • g, s.2.1 • g)).isSome

/-- The post-challenge oracles of the game in the random oracle model, with the first half's
shared secret for the challenge's first ciphertext replaced by `k`. -/
noncomputable def postK (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) (k : K₁.SS) :
    QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec)
      (StateT (roSpec K₁ (G := G) Key).QueryCache ProbComp) :=
  QueryImpl.add (romI K₁ Key) fun c =>
    if c = cS then pure none
    else if c.1 = cS.1 then
      some <$> (roSpec K₁ (G := G) Key).randomOracle (k, x • c.2, c.2, x • g)
    else some <$> (roSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)

omit [DecidableEq K₁.CT] in
/-- The reduction's first phase, run under the first half's oracles, is the game's (`preR`). -/
theorem mlPre_compose (sk₁ : K₁.SK) (x : F) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec α)
    (s : (roSpec K₁ (G := G) Key).QueryCache) :
    simulateQ (K₁.toScheme.IND_CCA_preChallengeImpl sk₁) ((simulateQ (mlPre K₁ F g Key x) oa).run s)
      = (simulateQ (preR K₁ F g Key sk₁ x) oa).run s := by
  refine simulateQ_StateT_compose _ _ _ (fun t s => ?_) oa s
  rcases t with t | c
  · exact simulateQ_pre_liftM _ _ _
  · change simulateQ (K₁.toScheme.IND_CCA_preChallengeImpl sk₁)
        ((query (spec := k1Spec K₁) (.inr c.1) : OracleComp (k1Spec K₁) (Option K₁.SS)) >>=
          onDec K₁ F g Key x c s)
      = (some <$> (roSpec K₁ (G := G) Key).randomOracle (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)).run s
    erw [simulateQ_bind, simulateQ_spec_query]
    change (pure (some (K₁.decaps sk₁ c.1)) : ProbComp _) >>= _ = _
    rw [pure_bind]
    dsimp only [onDec]
    rw [simulateQ_pre_liftM, StateT.run_map]

/-- The reduction's second phase, run under the first half's oracles, is `postK` with its
challenge key. -/
theorem mlPost_compose (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) (k : K₁.SS) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec α)
    (s : (roSpec K₁ (G := G) Key).QueryCache) :
    simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ cS.1)
        ((simulateQ (mlPost K₁ F g Key x cS k) oa).run s)
      = (simulateQ (postK K₁ F g Key sk₁ x cS k) oa).run s := by
  refine simulateQ_StateT_compose _ _ _ (fun t s => ?_) oa s
  rcases t with t | c
  · exact simulateQ_post_liftM _ _ _ _
  · by_cases h : c = cS
    · change simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ cS.1)
          (if c = cS then (pure (none, s) : OracleComp (k1Spec K₁) _) else _)
        = StateT.run (if c = cS then
            (pure none : StateT (roSpec K₁ (G := G) Key).QueryCache ProbComp (Option Key))
            else _) s
      simp only [h, ↓reduceIte]
      rfl
    · by_cases h₁ : c.1 = cS.1
      · change simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ cS.1)
            (if c = cS then (pure (none, s) : OracleComp (k1Spec K₁) _)
              else if c.1 = cS.1 then onDec K₁ F g Key x c s (some k) else _)
          = StateT.run (if c = cS then
              (pure none : StateT (roSpec K₁ (G := G) Key).QueryCache ProbComp (Option Key))
              else if c.1 = cS.1 then
              some <$> (roSpec K₁ (G := G) Key).randomOracle (k, x • c.2, c.2, x • g) else _) s
        simp only [h, h₁, ↓reduceIte]
        dsimp only [onDec]
        rw [simulateQ_post_liftM, StateT.run_map]
      · change simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ cS.1)
            (if c = cS then (pure (none, s) : OracleComp (k1Spec K₁) _)
              else if c.1 = cS.1 then onDec K₁ F g Key x c s (some k)
              else (query (spec := k1Spec K₁) (.inr c.1) : OracleComp (k1Spec K₁) (Option K₁.SS))
                >>= onDec K₁ F g Key x c s)
          = StateT.run (if c = cS then
              (pure none : StateT (roSpec K₁ (G := G) Key).QueryCache ProbComp (Option Key))
              else if c.1 = cS.1 then
              some <$> (roSpec K₁ (G := G) Key).randomOracle (k, x • c.2, c.2, x • g) else
              some <$> (roSpec K₁ (G := G) Key).randomOracle
                (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)) s
        simp only [h, h₁, ↓reduceIte]
        erw [simulateQ_bind, simulateQ_spec_query]
        change (if c.1 = cS.1 then (pure none : ProbComp _) else pure (some (K₁.decaps sk₁ c.1)))
          >>= _ = _
        rw [ite_eq_right h₁, pure_bind]
        dsimp only [onDec]
        rw [simulateQ_post_liftM, StateT.run_map]

/-- With the first half's own secret for the challenge's first ciphertext, `postK` is the game's
post-challenge oracle. -/
theorem postK_real (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) :
    postK K₁ F g Key sk₁ x cS (K₁.decaps sk₁ cS.1) = postR K₁ F g Key sk₁ x cS := by
  funext t
  rcases t with t | c
  · rfl
  · change (if c = cS then
        (pure none : StateT (roSpec K₁ (G := G) Key).QueryCache ProbComp (Option Key))
        else if c.1 = cS.1 then _ else _) =
      (if c = cS then
        (pure none : StateT (roSpec K₁ (G := G) Key).QueryCache ProbComp (Option Key)) else _)
    by_cases h : c = cS
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases h₁ : c.1 = cS.1
      · rw [ite_eq_left h₁, h₁]
      · rw [ite_eq_right h₁]

/-! ## The real world -/

variable [SampleableType K₁.SS]

/-- The first half's IND-CCA game against `redMLKEM A`, with the hidden bit fixed, written out:
the key the reduction gets for the challenge's first ciphertext is its shared secret or a uniform
`u`. -/
noncomputable def mlExp (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (b : Bool) :
    ProbComp Bool := do
  let kc ← $ᵗ K₁.Coins
  let x ← $ᵗ F
  let z₁ ← (simulateQ (preR K₁ F g Key (K₁.keygen kc).2 x)
    (A.preChallenge ((K₁.keygen kc).1, x • g))).run ∅
  let e ← $ᵗ K₁.Coins
  let u ← $ᵗ K₁.SS
  let r ← $ᵗ F
  let kR ← $ᵗ Key
  let k := if b then (K₁.encaps (K₁.keygen kc).1 e).1 else u
  let z ← (simulateQ (postK K₁ F g Key (K₁.keygen kc).2 x (cSt K₁ F g kc e r) k)
    (A.postChallenge z₁.1 (cSt K₁ F g kc e r) kR)).run z₁.2
  return (z.2 (k, r • (x • g), r • g, x • g)).isSome

omit [SampleableType K₁.SS] in
theorem redPre_run (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (pk₁ : K₁.PK) (sk₁ : K₁.SK) :
    simulateQ (K₁.toScheme.IND_CCA_preChallengeImpl sk₁) ((redMLKEM K₁ F g Key A).preChallenge pk₁)
      = do
        let x ← $ᵗ F
        let z ← (simulateQ (preR K₁ F g Key sk₁ x) (A.preChallenge (pk₁, x • g))).run ∅
        return (z.1, x, z.2) := by
  change simulateQ _ ((liftM ($ᵗ F) : OracleComp (k1Spec K₁) F) >>= fun x =>
    (simulateQ (mlPre K₁ F g Key x) (A.preChallenge (pk₁, x • g))).run ∅ >>= fun z =>
      pure (z.1, x, z.2)) = _
  erw [simulateQ_bind, simulateQ_pre_liftM]
  refine bind_congr fun x => ?_
  erw [simulateQ_bind, mlPre_compose]
  refine bind_congr fun z => ?_
  exact simulateQ_pure _ _

omit [SampleableType K₁.SS] in
theorem redPost_run (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (sk₁ : K₁.SK)
    (st : (redMLKEM K₁ F g Key A).State) (c₁ : K₁.CT) (k : K₁.SS) :
    simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ c₁)
        ((redMLKEM K₁ F g Key A).postChallenge st c₁ k)
      = do
        let r ← $ᵗ F
        let kR ← $ᵗ Key
        let z ← (simulateQ (postK K₁ F g Key sk₁ st.2.1 (c₁, r • g) k)
          (A.postChallenge st.1 (c₁, r • g) kR)).run st.2.2
        return (z.2 (k, r • (st.2.1 • g), r • g, st.2.1 • g)).isSome := by
  change simulateQ _ ((liftM ($ᵗ F) : OracleComp (k1Spec K₁) F) >>= fun r =>
    (liftM ($ᵗ Key) : OracleComp (k1Spec K₁) Key) >>= fun kR =>
    (simulateQ (mlPost K₁ F g Key st.2.1 (c₁, r • g) k)
      (A.postChallenge st.1 (c₁, r • g) kR)).run st.2.2 >>= fun z =>
      pure (z.2 (k, r • (st.2.1 • g), r • g, st.2.1 • g)).isSome) = _
  erw [simulateQ_bind, simulateQ_post_liftM]
  refine bind_congr fun r => ?_
  erw [simulateQ_bind, simulateQ_post_liftM]
  refine bind_congr fun kR => ?_
  erw [simulateQ_bind, mlPost_compose K₁ F g Key sk₁ st.2.1 (c₁, r • g) k]
  refine bind_congr fun z => ?_
  exact simulateQ_pure _ _

theorem indccaExp_ml (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (b : Bool) :
    indccaExp K₁.toScheme (redMLKEM K₁ F g Key A) b = mlExp K₁ F g Key A b := by
  unfold indccaExp
  simp only [redPre_run, redPost_run]
  simp only [mlExp, KEM.toScheme, bind_assoc, pure_bind]
  refine bind_congr fun kc => ?_
  erw [bind_assoc]
  refine bind_congr fun x => ?_
  erw [bind_assoc]
  refine bind_congr fun z₁ => ?_
  erw [pure_bind]

theorem mlExp_true (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    mlExp K₁ F g Key A true = do
      let kc ← $ᵗ K₁.Coins
      let x ← $ᵗ F
      let z₁ ← (simulateQ (preR K₁ F g Key (K₁.keygen kc).2 x)
        (A.preChallenge ((K₁.keygen kc).1, x • g))).run ∅
      let e ← $ᵗ K₁.Coins
      let _ ← $ᵗ K₁.SS
      let r ← $ᵗ F
      let kR ← $ᵗ Key
      let z ← (simulateQ (postK K₁ F g Key (K₁.keygen kc).2 x (cSt K₁ F g kc e r)
          (K₁.encaps (K₁.keygen kc).1 e).1)
        (A.postChallenge z₁.1 (cSt K₁ F g kc e r) kR)).run z₁.2
      return (z.2 ((K₁.encaps (K₁.keygen kc).1 e).1, r • (x • g), r • g, x • g)).isSome := rfl

/-- **The real world.** With the first half's own shared secret as the challenge key, the
reduction's game is the middle game of `XWingROM.lean`: it outputs `true` exactly when the
challenge's combiner input is in the table. The first half's correctness makes its answers to
queries that reuse `c₁*` the game's. -/
theorem ml_real (hK₁ : K₁.Correct) (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    Pr{let w ← midRun K₁ F g Key A}[w.2 ≠ none]
      = Pr{let b ← mlExp K₁ F g Key A true}[b = true] := by
  rw [mlExp_true]
  simp only [midRun, map_bind, bind_pure_comp, Functor.map_map]
  refine prEvent_bind_congr_of_support _ _ _ fun kc _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun x _ => ?_
  rw [preRun, pre_compose]
  refine prEvent_bind_congr_of_support _ _ _ fun z₁ _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun e _ => ?_
  rw [OracleComp.prEvent_bind_const]
  refine prEvent_bind_congr_of_support _ _ _ fun r _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun kR _ => ?_
  have hk : K₁.decaps (K₁.keygen kc).2 (cSt K₁ F g kc e r).1 = (K₁.encaps (K₁.keygen kc).1 e).1 :=
    hK₁ kc e
  rw [postP, post_compose, ← postK_real, hk]
  simp only [Option.ne_none_iff_isSome, tSt]

/-! ## The random world: the challenge key as a hidden seed -/

/-- The uniform challenge key `u` as a hidden seed: a combiner input whose first component is `u`
is a derivation, read at the rest of the input. -/
def seedEnc : SecretEncoding (roSpec K₁ (G := G) Key) K₁.SS (G × G × G) Key where
  enc u p := (u, p)
  range_eq _ _ := rfl
  injective _ _ _ h := (Prod.ext_iff.1 h).2

/-- The random oracle with derivations under a hidden seed (VCVio's `withDerivations`). -/
abbrev wdSpec := (roSpec K₁ (G := G) Key).withDerivations (G × G × G) Key

/-- The first phase's oracles in the derivation world: the random oracle is the public oracle,
and a decapsulation query asks it at the combiner input. -/
noncomputable def hsPre (sk₁ : K₁.SK) (x : F) :
    QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec) (OracleComp (wdSpec K₁ (G := G) Key)) :=
  QueryImpl.add (fun t => (query (spec := wdSpec K₁ (G := G) Key) (.inl t) : OracleComp (wdSpec K₁ (G := G) Key) _))
    fun c => some <$> (query (spec := wdSpec K₁ (G := G) Key)
      (.inl (.inr (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g))) : OracleComp (wdSpec K₁ (G := G) Key) Key)

/-- The second phase's oracles in the derivation world: a query that reuses the challenge's first
ciphertext is a derivation query, at the rest of its combiner input. -/
noncomputable def hsPost (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) :
    QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec) (OracleComp (wdSpec K₁ (G := G) Key)) :=
  QueryImpl.add (fun t => (query (spec := wdSpec K₁ (G := G) Key) (.inl t) : OracleComp (wdSpec K₁ (G := G) Key) _))
    fun c => if c = cS then pure none
      else if c.1 = cS.1 then some <$> (query (spec := wdSpec K₁ (G := G) Key)
        (.inr (x • c.2, c.2, x • g)) : OracleComp (wdSpec K₁ (G := G) Key) Key)
      else some <$> (query (spec := wdSpec K₁ (G := G) Key)
        (.inl (.inr (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g))) : OracleComp (wdSpec K₁ (G := G) Key) Key)

/-- The random world as one program in the derivation world. It returns the rest of the
challenge's combiner input, `(r • X, r • g, X)`. -/
noncomputable def hsGame (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    OracleComp (wdSpec K₁ (G := G) Key) (G × G × G) := do
  let kc ← (liftM ($ᵗ K₁.Coins) : OracleComp (wdSpec K₁ (G := G) Key) K₁.Coins)
  let x ← (liftM ($ᵗ F) : OracleComp (wdSpec K₁ (G := G) Key) F)
  let st ← simulateQ (hsPre K₁ F g Key (K₁.keygen kc).2 x) (A.preChallenge ((K₁.keygen kc).1, x • g))
  let e ← (liftM ($ᵗ K₁.Coins) : OracleComp (wdSpec K₁ (G := G) Key) K₁.Coins)
  let r ← (liftM ($ᵗ F) : OracleComp (wdSpec K₁ (G := G) Key) F)
  let kR ← (liftM ($ᵗ Key) : OracleComp (wdSpec K₁ (G := G) Key) Key)
  let _ ← simulateQ (hsPost K₁ F g Key (K₁.keygen kc).2 x (cSt K₁ F g kc e r))
    (A.postChallenge st (cSt K₁ F g kc e r) kR)
  return (r • (x • g), r • g, x • g)

omit [DecidableEq K₁.CT] [SampleableType K₁.SS] in
theorem hsPre_real (u : K₁.SS) (sk₁ : K₁.SK) (x : F) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec α) :
    simulateQ ((seedEnc K₁ (G := G) Key).realImpl u) (simulateQ (hsPre K₁ F g Key sk₁ x) oa)
      = simulateQ (preR K₁ F g Key sk₁ x) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | c)
  · dsimp only [hsPre, preR, QueryImpl.add]
    erw [simulateQ_spec_query]
    exact simulateQ_spec_query _ _
  · dsimp only [hsPre, preR, QueryImpl.add]
    erw [simulateQ_map, simulateQ_spec_query]
    exact congrArg (some <$> ·) (simulateQ_spec_query _ _)

omit [SampleableType K₁.SS] in
theorem hsPost_real (u : K₁.SS) (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec α) :
    simulateQ ((seedEnc K₁ (G := G) Key).realImpl u) (simulateQ (hsPost K₁ F g Key sk₁ x cS) oa)
      = simulateQ (postK K₁ F g Key sk₁ x cS u) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | c)
  · dsimp only [hsPost, postK, QueryImpl.add]
    erw [simulateQ_spec_query]
    exact simulateQ_spec_query _ _
  · dsimp only [hsPost, postK, QueryImpl.add]
    by_cases h : c = cS
    · simp only [h, ↓reduceIte]
      exact simulateQ_pure _ _
    · by_cases h₁ : c.1 = cS.1
      · simp only [h, h₁, ↓reduceIte]
        erw [simulateQ_map, simulateQ_spec_query]
        simp only [SecretEncoding.realImpl, QueryImpl.apply_compose, SecretEncoding.deriveImpl,
          simulateQ_map, simulateQ_spec_query]
        exact congrArg (some <$> ·) (id_map _)
      · simp only [h, h₁, ↓reduceIte]
        erw [simulateQ_map, simulateQ_spec_query]
        exact congrArg (some <$> ·) (simulateQ_spec_query _ _)

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [AddCommGroup G] [SampleableType K₁.SS] in
theorem real_liftM (u : K₁.SS) {α : Type} (oa : ProbComp α)
    (s : (roSpec K₁ (G := G) Key).QueryCache) :
    (simulateQ ((seedEnc K₁ (G := G) Key).realImpl u)
        (liftM oa : OracleComp (wdSpec K₁ (G := G) Key) α)).run s = (·, s) <$> oa := by
  rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose, SecretEncoding.simulateQ_deriveImpl_liftM,
    OracleSpec.simulateQ_romImpl_liftM_run]

omit [SampleableType K₁.SS] in
theorem hs_run (u : K₁.SS) (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    (simulateQ ((seedEnc K₁ (G := G) Key).realImpl u) (hsGame K₁ F g Key A)).run ∅ = do
      let kc ← $ᵗ K₁.Coins
      let x ← $ᵗ F
      let z₁ ← (simulateQ (preR K₁ F g Key (K₁.keygen kc).2 x)
        (A.preChallenge ((K₁.keygen kc).1, x • g))).run ∅
      let e ← $ᵗ K₁.Coins
      let r ← $ᵗ F
      let kR ← $ᵗ Key
      let z ← (simulateQ (postK K₁ F g Key (K₁.keygen kc).2 x (cSt K₁ F g kc e r) u)
        (A.postChallenge z₁.1 (cSt K₁ F g kc e r) kR)).run z₁.2
      return ((r • (x • g), r • g, x • g), z.2) := by
  simp only [hsGame, simulateQ_bind, StateT.run_bind, real_liftM, simulateQ_pure, StateT.run_pure,
    bind_map_left]
  refine bind_congr fun kc => bind_congr fun x => ?_
  rw [hsPre_real]
  refine bind_congr fun z₁ => bind_congr fun e => bind_congr fun r => bind_congr fun kR => ?_
  rw [hsPost_real]

theorem mlExp_false (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    mlExp K₁ F g Key A false = do
      let kc ← $ᵗ K₁.Coins
      let x ← $ᵗ F
      let z₁ ← (simulateQ (preR K₁ F g Key (K₁.keygen kc).2 x)
        (A.preChallenge ((K₁.keygen kc).1, x • g))).run ∅
      let e ← $ᵗ K₁.Coins
      let u ← $ᵗ K₁.SS
      let r ← $ᵗ F
      let kR ← $ᵗ Key
      let z ← (simulateQ (postK K₁ F g Key (K₁.keygen kc).2 x (cSt K₁ F g kc e r) u)
        (A.postChallenge z₁.1 (cSt K₁ F g kc e r) kR)).run z₁.2
      return (z.2 (u, r • (x • g), r • g, x • g)).isSome := rfl

/-- The guessing term: the probability that the reduction outputs `true` when its challenge key
is uniform, that is, that the challenge's combiner input with a uniform first component is in
the table when the adversary stops. -/
noncomputable def mlHit (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) : ℝ≥0∞ :=
  Pr{let b ← mlExp K₁ F g Key A false}[b = true]

/-- The random world is the real game of VCVio's hidden-seed lemma, with the uniform challenge key
drawn first: the reduction outputs `true` when the table holds the challenge's combiner input,
which is the encoding of `(r • X, r • g, X)` under the seed `u`. -/
theorem ml_rand_eq (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    Pr{let b ← mlExp K₁ F g Key A false}[b = true]
      = Pr{
          let u ← $ᵗ K₁.SS
          let z ← (simulateQ ((seedEnc K₁ (G := G) Key).realImpl u) (hsGame K₁ F g Key A)).run ∅}[
          (z.2 ((seedEnc K₁ (G := G) Key).enc u z.1)).isSome = true] := by
  rw [mlExp_false]
  simp only [hs_run, map_bind, bind_pure_comp, Functor.map_map]
  refine ((prEvent_bind_congr_of_support _ _ _ fun kc _ =>
    (prEvent_bind_congr_of_support _ _ _ fun x _ =>
      (prEvent_bind_congr_of_support _ _ _ fun z₁ _ =>
        prEvent_bind_bind_swap_of_uniform _ _ _).trans
      (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
    (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
    (prEvent_bind_bind_swap_of_uniform _ _ _)).trans rfl

/-! ### The query budget -/

/-- The queries the hidden-seed lemma charges: the public random oracle's. -/
def pubQ {ι₁ ι₂ : Type} : (ℕ ⊕ ι₁) ⊕ ι₂ → Bool
  | .inl (.inr _) => true
  | _ => false

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [DecidableEq G] [SampleableType Key]
  [SampleableType K₁.SS] in
theorem hsPre_step (sk₁ : K₁.SK) (x : F) (t : ((xwingRO K₁ F g Key).IND_CCA_oracleSpec).Domain) :
    IsQueryBoundP (hsPre K₁ F g Key sk₁ x t) (fun t => pubQ t = true)
      (if counted t then 1 else 0) := by
  rcases t with (n | pt) | c
  · change IsQueryBoundP (liftM ((wdSpec K₁ (G := G) Key).query (.inl (.inl n))) :
      OracleComp (wdSpec K₁ (G := G) Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [pubQ] at h
  · change IsQueryBoundP (liftM ((wdSpec K₁ (G := G) Key).query (.inl (.inr pt))) :
      OracleComp (wdSpec K₁ (G := G) Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [counted]
  · change IsQueryBoundP (some <$> (liftM ((wdSpec K₁ (G := G) Key).query
      (.inl (.inr (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)))) :
      OracleComp (wdSpec K₁ (G := G) Key) _)) _ _
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [counted]

omit [DecidableEq K₁.SS] [SampleableType Key] [SampleableType K₁.SS] in
theorem hsPost_step (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G)
    (t : ((xwingRO K₁ F g Key).IND_CCA_oracleSpec).Domain) :
    IsQueryBoundP (hsPost K₁ F g Key sk₁ x cS t) (fun t => pubQ t = true)
      (if counted t then 1 else 0) := by
  rcases t with (n | pt) | c
  · change IsQueryBoundP (liftM ((wdSpec K₁ (G := G) Key).query (.inl (.inl n))) :
      OracleComp (wdSpec K₁ (G := G) Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [pubQ] at h
  · change IsQueryBoundP (liftM ((wdSpec K₁ (G := G) Key).query (.inl (.inr pt))) :
      OracleComp (wdSpec K₁ (G := G) Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [counted]
  · simp only [counted, ↓reduceIte]
    change IsQueryBoundP (if c = cS then pure none
      else if c.1 = cS.1 then some <$> (liftM ((wdSpec K₁ (G := G) Key).query
        (.inr (x • c.2, c.2, x • g))) : OracleComp (wdSpec K₁ (G := G) Key) _)
      else some <$> (liftM ((wdSpec K₁ (G := G) Key).query
        (.inl (.inr (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)))) :
          OracleComp (wdSpec K₁ (G := G) Key) _)) _ _
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [pubQ] at h
    · rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

omit [DecidableEq K₁.SS] [SampleableType K₁.SS] in
/-- If the adversary's phases make at most `q₁` and `q₂` queries to the random oracle and to
decapsulation, the random world asks the public oracle at most `q₁ + q₂` times. -/
theorem hsGame_bound (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q₁)
    (hpost : ∀ st c k, IsQueryBoundP (A.postChallenge st c k) (fun t => counted t = true) q₂) :
    IsQueryBoundP (hsGame K₁ F g Key A) (fun t => pubQ t = true) (q₁ + q₂) := by
  have hl : ∀ {β : Type} (m : ProbComp β), IsQueryBoundP
      (liftM m : OracleComp (wdSpec K₁ (G := G) Key) β) (fun t => pubQ t = true) 0 :=
    fun m => isQueryBoundP_liftM_withDerivations (fun n => by simp [pubQ]) m
  have hsim : ∀ {β : Type} (impl : QueryImpl ((xwingRO K₁ F g Key).IND_CCA_oracleSpec)
      (OracleComp (wdSpec K₁ (G := G) Key)))
      (_ : ∀ t, IsQueryBoundP (impl t) (fun t => pubQ t = true) (if counted t then 1 else 0))
      (oa : OracleComp (xwingRO K₁ F g Key).IND_CCA_oracleSpec β) (n : ℕ)
      (_ : IsQueryBoundP oa (fun t => counted t = true) n),
      IsQueryBoundP (simulateQ impl oa) (fun t => pubQ t = true) n := by
    intro β impl himpl oa n hn
    have := hn.simulateQ_of_step_le (cost := 1) (fun t ht => by simpa [ht] using himpl t)
      (fun t ht => by simpa [ht] using himpl t)
    simpa using this
  refine (isQueryBoundP_bind (hl _) fun kc _ => isQueryBoundP_bind (hl _) fun x _ =>
    isQueryBoundP_bind (hsim _ (hsPre_step K₁ F g Key _ _) _ q₁ (hpre _)) fun st _ =>
    isQueryBoundP_bind (hl _) fun e _ => isQueryBoundP_bind (hl _) fun r _ =>
    isQueryBoundP_bind (hl _) fun kR _ =>
    isQueryBoundP_bind (hsim _ (hsPost_step K₁ F g Key _ _ _) _ q₂ (hpost _ _ _)) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by omega)

/-! ### The ideal game never holds the challenge point -/

/-- Derivation queries at points where `Q` holds. -/
def derivQ {ι₁ X : Type} (Q : X → Bool) : (ℕ ⊕ ι₁) ⊕ X → Bool
  | .inr p => Q p
  | _ => false

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [AddCommGroup G] [SampleableType K₁.SS] in
/-- In VCVio's ideal game, a program that makes no derivation query at a `Q`-point leaves the
derivation table empty at every `Q`-point where it was empty. -/
theorem ideal_none (Q : G × G × G → Bool) {α : Type} (oa : OracleComp (wdSpec K₁ (G := G) Key) α)
    (h : IsQueryBoundP oa (fun t => derivQ Q t = true) 0)
    (st : SecretEncoding.SplitCache (roSpec K₁ (G := G) Key) (G × G × G) Key)
    (hst : ∀ p, Q p = true → st.2 p = none)
    (z : α × SecretEncoding.SplitCache (roSpec K₁ (G := G) Key) (G × G × G) Key)
    (hz : z ∈ support ((simulateQ (SecretEncoding.idealImpl (roSpec K₁ (G := G) Key)
      (G × G × G) Key) oa).run st)) :
    ∀ p, Q p = true → z.2.2 p = none := by
  induction oa using OracleComp.inductionOn generalizing st z with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hst
  | query_bind t mx ih =>
    have h' := (isQueryBoundP_query_bind_iff _ t mx 0).1 h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have ht : ¬ derivQ Q t = true := by
      rcases h'.1 with h1 | h1
      · exact h1
      · exact absurd h1 (lt_irrefl 0)
    have hb := h'.2 w.1
    rw [ite_eq_right ht] at hb
    refine ih w.1 hb w.2 (fun p hp => ?_) z hz
    have hiff := SecretEncoding.isSome_snd_apply_iff_of_mem_support_idealImpl hw p
    rcases hw2 : w.2.2 p with _ | v
    · rfl
    · exfalso
      rcases hiff.1 (by simp [hw2]) with h1 | h1
      · simp [hst p hp] at h1
      · subst h1
        exact ht (by simp [derivQ, hp])

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [DecidableEq G] [SampleableType Key]
  [SampleableType K₁.SS] in
theorem hsPre_noDeriv (sk₁ : K₁.SK) (x : F) (t : ((xwingRO K₁ F g Key).IND_CCA_oracleSpec).Domain) :
    IsQueryBoundP (hsPre K₁ F g Key sk₁ x t) (fun t => derivQ (fun _ => true) t = true) 0 := by
  rcases t with (n | pt) | c
  · change IsQueryBoundP (liftM ((wdSpec K₁ (G := G) Key).query (.inl (.inl n))) :
      OracleComp (wdSpec K₁ (G := G) Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [derivQ] at h
  · change IsQueryBoundP (liftM ((wdSpec K₁ (G := G) Key).query (.inl (.inr pt))) :
      OracleComp (wdSpec K₁ (G := G) Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [derivQ] at h
  · change IsQueryBoundP (some <$> (liftM ((wdSpec K₁ (G := G) Key).query
      (.inl (.inr (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)))) :
      OracleComp (wdSpec K₁ (G := G) Key) _)) _ _
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [derivQ] at h

omit [DecidableEq K₁.SS] [SampleableType Key] [SampleableType K₁.SS] in
/-- After the challenge, the only derivation queries are at `(x • c₂, c₂, X)` with `c₂ ≠ c₂*`,
so never at a point whose middle component is `c₂*`. -/
theorem hsPost_noDeriv (sk₁ : K₁.SK) (x : F) (cS : K₁.CT × G) (pS : G × G × G)
    (hpS : pS.2.1 = cS.2) (t : ((xwingRO K₁ F g Key).IND_CCA_oracleSpec).Domain) :
    IsQueryBoundP (hsPost K₁ F g Key sk₁ x cS t)
      (fun t => derivQ (fun p => decide (p = pS)) t = true) 0 := by
  rcases t with (n | pt) | c
  · change IsQueryBoundP (liftM ((wdSpec K₁ (G := G) Key).query (.inl (.inl n))) :
      OracleComp (wdSpec K₁ (G := G) Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [derivQ] at h
  · change IsQueryBoundP (liftM ((wdSpec K₁ (G := G) Key).query (.inl (.inr pt))) :
      OracleComp (wdSpec K₁ (G := G) Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [derivQ] at h
  · change IsQueryBoundP (if c = cS then pure none
      else if c.1 = cS.1 then some <$> (liftM ((wdSpec K₁ (G := G) Key).query
        (.inr (x • c.2, c.2, x • g))) : OracleComp (wdSpec K₁ (G := G) Key) _)
      else some <$> (liftM ((wdSpec K₁ (G := G) Key).query
        (.inl (.inr (K₁.decaps sk₁ c.1, x • c.2, c.2, x • g)))) :
          OracleComp (wdSpec K₁ (G := G) Key) _)) _ _
    split_ifs with h h₁
    · exact isQueryBoundP_pure _ _ _
    · rw [isQueryBoundP_map_iff]
      refine (isQueryBoundP_query_iff _ _ _).2 fun hq => ?_
      simp only [derivQ, decide_eq_true_eq] at hq
      exact absurd (Prod.ext h₁ ((congrArg (fun p => p.2.1) hq).trans hpS)) h
    · rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [derivQ] at h

/-- Every program makes no query of the empty predicate. -/
theorem isQueryBoundP_false {ι : Type} {spec : OracleSpec ι} {α : Type} (oa : OracleComp spec α) :
    IsQueryBoundP oa (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t mx ih =>
    exact (isQueryBoundP_query_bind_iff _ t mx 0).2 ⟨Or.inl not_false, fun u => by simp [ih u]⟩

omit [SampleableType K₁.SS] in
/-- In the ideal game, the derivation table never holds the rest of the challenge's combiner
input `(r • X, r • g, X)`, which `hsGame` returns. -/
theorem hs_ideal (A : (xwingRO K₁ F g Key).IND_CCA_Adversary)
    (z : (G × G × G) × SecretEncoding.SplitCache (roSpec K₁ (G := G) Key) (G × G × G) Key)
    (hz : z ∈ support ((simulateQ (SecretEncoding.idealImpl (roSpec K₁ (G := G) Key)
      (G × G × G) Key) (hsGame K₁ F g Key A)).run (∅, ∅))) :
    z.2.2 z.1 = none := by
  simp only [hsGame, simulateQ_bind, StateT.run_bind, SecretEncoding.run_simulateQ_idealImpl_liftM,
    simulateQ_pure, StateT.run_pure, bind_map_left, support_bind, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff, exists_prop] at hz
  obtain ⟨kc, -, x, -, z₁, hz₁, e, -, r, -, kR, -, z₂, hz₂, rfl⟩ := hz
  have h₁ := ideal_none K₁ Key (fun _ => true) _
    ((isQueryBoundP_false _).simulateQ_of_step_le (cost := 0) (fun _ h => h.elim)
      fun t _ => hsPre_noDeriv K₁ F g Key _ _ t) _ (fun _ _ => rfl) _ hz₁
  have h₂ := ideal_none K₁ Key (fun p => decide (p = (r • (x • g), r • g, x • g))) _
    ((isQueryBoundP_false _).simulateQ_of_step_le (cost := 0) (fun _ h => h.elim)
      fun t _ => hsPost_noDeriv K₁ F g Key _ _ _ _ rfl t) z₁.2 (fun p _ => h₁ p rfl) _ hz₂
  exact h₂ _ (decide_eq_true rfl)

/-- **The random world.** With a uniform challenge key, the reduction outputs `true` with
probability at most `(q₁ + q₂) / |SS|`: by VCVio's hidden-seed lemma
(`SecretEncoding.prEvent_realImpl_le_add_mul`) its game is the ideal one, where the table never
holds the challenge point, up to a public query whose first component is the key. -/
theorem ml_rand_le [Fintype K₁.SS] (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q₁)
    (hpost : ∀ st c k, IsQueryBoundP (A.postChallenge st c k) (fun t => counted t = true) q₂) :
    Pr{let b ← mlExp K₁ F g Key A false}[b = true]
      ≤ (q₁ + q₂ : ℕ) * (Fintype.card K₁.SS : ℝ≥0∞)⁻¹ := by
  rw [ml_rand_eq]
  have hε : ∀ t : K₁.SS × G × G × G,
      Pr{let u ← $ᵗ K₁.SS}[t ∈ Set.range ((seedEnc K₁ (G := G) Key).enc u)]
        ≤ (Fintype.card K₁.SS : ℝ≥0∞)⁻¹ := by
    intro t
    refine le_of_eq_of_le (prEvent_congr _ _ (fun u => u ∈ [t.1]) fun u => ?_)
      ((SampleableType.prEvent_uniformSample_mem_le [t.1]).trans_eq (by simp))
    constructor
    · rintro ⟨p, hp⟩
      exact List.mem_singleton.2 (congrArg Prod.fst hp)
    · intro hu
      exact ⟨t.2, Prod.ext (List.mem_singleton.1 hu) rfl⟩
  refine ((seedEnc K₁ (G := G) Key).prEvent_realImpl_le_add_mul hε
    (p := fun t => pubQ t = true) (fun _ _ => rfl)
    (hsGame_bound K₁ F g Key A q₁ q₂ hpre hpost)
    (fun u z => (z.2 ((seedEnc K₁ (G := G) Key).enc u z.1)).isSome = true)).trans
    (le_of_eq ((congrArg (· + _) ?_).trans (zero_add _)))
  let _ : MeasurableSpace K₁.SS := ⊤
  rw [prEvent_bind_bind_eq_lintegral_of_discrete]
  refine (lintegral_congr fun u => prEvent_eq_zero_of_forall_mem_support _ _
    fun z hz h => ?_).trans lintegral_zero
  dsimp only at h
  rw [SecretEncoding.merge_apply_enc, hs_ideal K₁ F g Key A z hz] at h
  simp at h

/-! ## The theorem -/

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType F]
  [AddCommGroup G] [Module F G] [DecidableEq G] [SampleableType Key] [SampleableType K₁.SS] in
/-- An output's probability in one game is at most its probability in another plus their
Boolean distance. -/
theorem pr_le_add_boolDist (p q : ProbComp Bool) :
    Pr{let b ← p}[b = true] ≤ Pr{let b ← q}[b = true] + 𝒟[p].boolDist 𝒟[q] := by
  have h : 𝒟[p].boolDist 𝒟[q] ≤ 𝒟[p].boolDist 𝒟[q] := le_rfl
  nth_rewrite 1 [Measure.boolDist] at h
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton, ENNReal.absDiff_le_iff] at h
  exact h.1

/-- **X-Wing is IND-CCA if its first half is, in the random oracle model.** For every IND-CCA
adversary `A` against `xwingRO`,

    Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redMLKEM A) + mlHit A.

The one hypothesis on `K₁` is its perfect correctness. Nothing is assumed of the second half. -/
theorem xwing_indcca_of_mlkem (hK₁ : K₁.Correct) (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redMLKEM K₁ F g Key A)
        + mlHit K₁ F g Key A := by
  rw [advantage_eq, indcca_advantage_eq, indccaExp_ml, indccaExp_ml, mlHit]
  refine (hop K₁ F g Key A).trans ?_
  rw [ml_real K₁ F g Key hK₁ A, add_comm]
  exact pr_le_add_boolDist _ _

/-- The guessing term is at most `(q₁ + q₂) / |SS₁|` for `q₁` and `q₂` queries to the random
oracle and to decapsulation in the adversary's two phases. -/
theorem mlHit_le [Fintype K₁.SS] (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q₁)
    (hpost : ∀ st c k, IsQueryBoundP (A.postChallenge st c k) (fun t => counted t = true) q₂) :
    mlHit K₁ F g Key A ≤ (q₁ + q₂ : ℕ) / Fintype.card K₁.SS := by
  rw [div_eq_mul_inv]
  exact ml_rand_le K₁ F g Key A q₁ q₂ hpre hpost

/-- The theorem with the guessing term bounded:

    Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redMLKEM A) + (q₁ + q₂) / |SS₁|. -/
theorem xwing_indcca_of_mlkem_bound [Fintype K₁.SS] (hK₁ : K₁.Correct)
    (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q₁)
    (hpost : ∀ st c k, IsQueryBoundP (A.postChallenge st c k) (fun t => counted t = true) q₂) :
    (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redMLKEM K₁ F g Key A)
        + (q₁ + q₂ : ℕ) / Fintype.card K₁.SS :=
  (xwing_indcca_of_mlkem K₁ F g Key hK₁ A).trans
    (add_le_add le_rfl (mlHit_le K₁ F g Key A q₁ q₂ hpre hpost))

end MLKEM

end XWingROM

end PQSAP
