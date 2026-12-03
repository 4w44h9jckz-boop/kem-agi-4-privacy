/-
Privacy/HybridINDCCASecond.lean -- the hybrid of `HybridINDCCA.lean` is IND-CCA if its second
half is, given the first half's ciphertext second-preimage resistance.

The hybrid is `hybridKEM` of `HybridINDCCA.lean`, X-Wing's shape: its key is
`F ss₁ (ss₂, c₂, pk₂)`. The first half's ciphertext is not an input of `F`.

PROVED, in the standard model (no random oracle; VCVio's `IND_CCA_Advantage` under
`ProbCompRuntime.probComp`):

  `hybrid_indcca_of_second`: for every IND-CCA adversary `A` against the hybrid,

    Adv(A) ≤ Adv₂(redSecond true A) + prfAdvantage (combSecond F) (redPRFSecond A)
             + c2priAdvantage K₁ (redC2PRI A) + Adv₂(redSecond false A),

  where `Adv₂` is the second half's IND-CCA advantage and the four reductions are VCVio programs
  below. The hypotheses are both halves' perfect correctness.

The assumptions:
* the second half's IND-CCA;
* `combSecond F`, the combiner keyed by the second half's shared secret, as a one-point PRF
  (`prfAdvantage` of `HybridINDCCA.lean`). This stands in for X-Wing's random oracle;
* the first half's ciphertext second-preimage resistance, C2PRI (`c2priExp`). Given both keys
  and an honest ciphertext `c₁*`, no adversary should find `c₁' ≠ c₁*` that decapsulates to the
  same secret.
Nothing is assumed of the first half's IND-CCA.

The proof:
  1. `hopSecond_real`: the hybrid's real experiment is the second half's real experiment against
     `redSecond true`. The reduction generates the first half itself and answers a query that
     reuses the challenge's second ciphertext with its challenge key.
  2. `hopSecond_prf_real`: the second half's random experiment against `redSecond true` is the PRF
     reduction's real experiment, with the PRF's point `x* = (D₁ c₁*, c₂*, pk₂)`.
  3. `prf_false_boolDist_le`: the PRF reduction's random experiment and the second half's random
     experiment against `redSecond false` differ only on a bad query: `(c₁', c₂*)` with
     `c₁' ≠ c₁*` and `D₁ c₁' = D₁ c₁*`. That query asks the PRF at `x*`. The first experiment
     answers it with the challenge value, and the second with `F` of the real secret. VCVio's
     identical-until-bad lemma bounds the distance by the probability of a bad query, and the
     C2PRI reduction, which knows `sk₁`, outputs that query's first ciphertext.
  4. `hopSecond_rand`: the second half's real experiment against `redSecond false` is the hybrid's
     random experiment.

NOT PROVED HERE, AND NOT IMPLIED FOR X-WING AS BUILT:
* X-Wing's X25519 is a raw Diffie-Hellman KEM (`dhKEM` in `XWing.lean`), and that is not
  IND-CCA: decapsulating `2 • c*` returns `2 • ss*`, which tests a candidate key. X-Wing's
  proof from X25519 instead uses the random oracle and the strong Diffie-Hellman assumption, with
  ML-KEM-768's C2PRI. That theorem is proved in `XWingROM.lean`. The theorem here covers a second
  half that is IND-CCA on its own, such as a hashed Diffie-Hellman KEM.
* As in `HybridINDCCA.lean`, perfect correctness stands in for decryption-failure bounds, and
  `xwingSuite` is built on `hybridFn` in the random oracle model, not on `hybridKEM`; its
  IND-CCA comes from `XWingROM.lean` and `XWingMLKEM.lean`.
-/
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import Privacy.HybridINDCCA

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

/-! ## Ciphertext second-preimage resistance -/

/-- An adversary against the ciphertext second-preimage resistance (C2PRI) of a core KEM: given
both keys and an honest ciphertext, it outputs a ciphertext. -/
structure C2PRIAdversary (K : KEM) where
  run : K.PK → K.SK → K.CT → ProbComp K.CT

section C2PRI

variable (K : KEM) [SampleableType K.Coins] [DecidableEq K.CT] [DecidableEq K.SS]

/-- The C2PRI experiment: the adversary wins if it outputs another ciphertext that decapsulates
to the same shared secret as the honest one. -/
noncomputable def c2priExp (C : C2PRIAdversary K) : ProbComp Bool := do
  let kc ← $ᵗ K.Coins
  let ec ← $ᵗ K.Coins
  let c' ← C.run (K.keygen kc).1 (K.keygen kc).2 (K.encaps (K.keygen kc).1 ec).2
  return decide (c' ≠ (K.encaps (K.keygen kc).1 ec).2 ∧
    K.decaps (K.keygen kc).2 c' = K.decaps (K.keygen kc).2 (K.encaps (K.keygen kc).1 ec).2)

/-- The C2PRI advantage: the probability that the adversary wins. -/
noncomputable def c2priAdvantage (C : C2PRIAdversary K) : ℝ≥0∞ :=
  Pr{let b ← c2priExp K C}[b = true]

end C2PRI

/-! ## A stateful simulation that only records -/

/-- A stateful oracle implementation whose answers, with the state dropped, are those of a
stateless one, simulates the same program. -/
theorem run'_simulateQ_of_fst {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (base : QueryImpl spec ProbComp)
    (h : ∀ t s, Prod.fst <$> (impl t).run s = base t) (oa : OracleComp spec α) (s : σ) :
    (simulateQ impl oa).run' s = simulateQ base oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run'_eq, StateT.run_bind, map_bind]
    rw [← h t s, bind_map_left]
    refine bind_congr fun x => ?_
    rw [← ih x.1 x.2, StateT.run'_eq]

/-- A step that returns a recorded state gives probability zero to every event away from one. -/
theorem prEvent_pure_and_not_some {R σ : Type} (a : R) (c : σ) (q : R × Option σ → Prop) :
    Pr{let z ← (pure (a, some c) : ProbComp (R × Option σ))}[q z ∧ ¬z.2.isSome = true] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hq => by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hq.2 rfl

/-- The state after a step that returns a pair. -/
theorem mem_support_pure_snd {R σ : Type} {a : R} {s : σ} {z : R × σ}
    (hz : z ∈ support (pure (a, s) : ProbComp (R × σ))) : z.2 = s := by
  rw [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  rfl

/-- A lifted step leaves the state unchanged. -/
theorem mem_support_lift_run_snd {R σ : Type} (oa : ProbComp R) (s : σ) (z : R × σ)
    (hz : z ∈ support ((StateT.lift oa : StateT σ ProbComp R).run s)) : z.2 = s := by
  rw [StateT.run_lift] at hz
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
  obtain ⟨a, _, rfl⟩ := hz
  rfl

/-- Drawing the second half's key coins first, or after the first half's key and encapsulation
coins, gives the same distribution. -/
theorem reorder_keys (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins]
    {S β : Type} [MeasurableSpace β] (pre : K₁.Coins → K₂.Coins → ProbComp S)
    (g : K₂.Coins → K₁.Coins → S → K₁.Coins → ProbComp β) :
    𝒟[($ᵗ K₂.Coins) >>= fun kc₂ => ($ᵗ K₁.Coins) >>= fun kc₁ => pre kc₁ kc₂ >>= fun st =>
        ($ᵗ K₁.Coins) >>= fun e₁ => g kc₂ kc₁ st e₁]
      = 𝒟[($ᵗ K₁.Coins) >>= fun kc₁ => ($ᵗ K₁.Coins) >>= fun e₁ => ($ᵗ K₂.Coins) >>= fun kc₂ =>
        pre kc₁ kc₂ >>= fun st => g kc₂ kc₁ st e₁] := by
  rw [evalDist_bind_bind_swap_of_uniform]
  refine evalDist_bind_congr_of_support _ _ _ fun kc₁ _ => ?_
  calc _ = 𝒟[($ᵗ K₂.Coins) >>= fun kc₂ => ($ᵗ K₁.Coins) >>= fun e₁ =>
        pre kc₁ kc₂ >>= fun st => g kc₂ kc₁ st e₁] :=
        evalDist_bind_congr_of_support _ _ _ fun kc₂ _ => evalDist_bind_bind_swap_of_uniform _ _ _
    _ = _ := evalDist_bind_bind_swap_of_uniform _ _ _

/-! ## The hybrid, from its second half -/

section Second

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins]
  [DecidableEq K₁.CT] [DecidableEq K₂.CT] [DecidableEq K₁.SS]
  {Key : Type} [SampleableType Key] (F : K₁.SS → K₂.SS × K₂.CT × K₂.PK → Key)

/-- The combiner keyed by the second half's shared secret, on the first half's shared secret
and the second half's ciphertext and public key. -/
def combSecond (k : K₂.SS) (x : K₁.SS × K₂.CT × K₂.PK) : Key := F x.1 (k, x.2.1, x.2.2)

/-- The hybrid's post-challenge decapsulation oracle with the second half's shared secret for
the challenge's second ciphertext replaced by `kb`. -/
def postWithSecond (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT)
    (kb : K₂.SS) : QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec) ProbComp :=
  QueryImpl.add unifSpec.passthrough fun c =>
    if c = cStar then pure none
    else if c.2 = cStar.2 then pure (some (F (K₁.decaps sk₁ c.1) (kb, c.2, pk₂)))
    else pure (some (F (K₁.decaps sk₁ c.1) (K₂.decaps sk₂ c.2, c.2, pk₂)))

/-- The same oracle, except on the bad queries: those that reuse the challenge's second
ciphertext with another first ciphertext that decapsulates to the same secret. These are
answered with `ans`. -/
def postBad (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) (kb : K₂.SS)
    (ans : Key) : QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec) ProbComp :=
  QueryImpl.add unifSpec.passthrough fun c =>
    if c = cStar then pure none
    else if c.2 = cStar.2 then
      (if K₁.decaps sk₁ c.1 = K₁.decaps sk₁ cStar.1 then pure (some ans)
        else pure (some (F (K₁.decaps sk₁ c.1) (kb, c.2, pk₂))))
    else pure (some (F (K₁.decaps sk₁ c.1) (K₂.decaps sk₂ c.2, c.2, pk₂)))

/-- `postBad`, recording the first ciphertext of the last bad query in its state. -/
def flagImpl (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) (kb : K₂.SS)
    (ans : Key) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec) (StateT (Option K₁.CT) ProbComp) :=
  QueryImpl.add (fun n => (StateT.lift (query (spec := unifSpec) n) :
      StateT (Option K₁.CT) ProbComp _)) fun c => StateT.mk fun s =>
    if c = cStar then pure (none, s)
    else if c.2 = cStar.2 then
      (if K₁.decaps sk₁ c.1 = K₁.decaps sk₁ cStar.1 then pure (some ans, some c.1)
        else pure (some (F (K₁.decaps sk₁ c.1) (kb, c.2, pk₂)), s))
    else pure (some (F (K₁.decaps sk₁ c.1) (K₂.decaps sk₂ c.2, c.2, pk₂)), s)

/-- The reduction's decapsulation oracle for the hybrid adversary before the challenge: the
second ciphertext goes to its own oracle, and it finishes with the first half's secret key. -/
def redPreImplSecond (sk₁ : K₁.SK) (pk₂ : K₂.PK) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec)
      (OracleComp K₂.toScheme.IND_CCA_oracleSpec) :=
  QueryImpl.add (fun n => (query (spec := unifSpec + (K₂.CT →ₒ Option K₂.SS)) (.inl n) :
      OracleComp (unifSpec + (K₂.CT →ₒ Option K₂.SS)) _))
    fun c => (fun r => r.map fun k₂ => F (K₁.decaps sk₁ c.1) (k₂, c.2, pk₂)) <$>
      (query (spec := unifSpec + (K₂.CT →ₒ Option K₂.SS)) (.inr c.2) :
        OracleComp (unifSpec + (K₂.CT →ₒ Option K₂.SS)) _)

/-- After the challenge: the challenge itself is refused, a query that reuses its second
ciphertext is answered with the reduction's challenge key `kb`, and every other query as
before. -/
def redPostImplSecond (sk₁ : K₁.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) (kb : K₂.SS) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec)
      (OracleComp K₂.toScheme.IND_CCA_oracleSpec) :=
  QueryImpl.add (fun n => (query (spec := unifSpec + (K₂.CT →ₒ Option K₂.SS)) (.inl n) :
      OracleComp (unifSpec + (K₂.CT →ₒ Option K₂.SS)) _))
    fun c => if c = cStar then pure none
      else if c.2 = cStar.2 then pure (some (F (K₁.decaps sk₁ c.1) (kb, c.2, pk₂)))
      else (fun r => r.map fun k₂ => F (K₁.decaps sk₁ c.1) (k₂, c.2, pk₂)) <$>
        (query (spec := unifSpec + (K₂.CT →ₒ Option K₂.SS)) (.inr c.2) :
          OracleComp (unifSpec + (K₂.CT →ₒ Option K₂.SS)) _)

/-- The reduction to the second half's IND-CCA. It generates the first half's keys and its part
of the challenge itself. With `real`, it gives the hybrid adversary `F` of the first half's
secret and of its own challenge key; otherwise a uniform key. Either way, queries that reuse the
challenge's second ciphertext are answered with its challenge key. -/
noncomputable def redSecond (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    K₂.toScheme.IND_CCA_Adversary where
  State := A.State × K₁.Coins × K₁.Coins × K₂.PK
  preChallenge pk₂ := do
    let kc₁ ← (liftM ($ᵗ K₁.Coins : ProbComp K₁.Coins) :
      OracleComp (unifSpec + (K₂.CT →ₒ Option K₂.SS)) K₁.Coins)
    let st ← simulateQ (redPreImplSecond K₁ K₂ F (K₁.keygen kc₁).2 pk₂)
      (A.preChallenge ((K₁.keygen kc₁).1, pk₂))
    let e₁ ← (liftM ($ᵗ K₁.Coins : ProbComp K₁.Coins) :
      OracleComp (unifSpec + (K₂.CT →ₒ Option K₂.SS)) K₁.Coins)
    return (st, kc₁, e₁, pk₂)
  postChallenge s c₂ kb := do
    let k ← if real then pure (F (K₁.encaps (K₁.keygen s.2.1).1 s.2.2.1).1 (kb, c₂, s.2.2.2))
      else (liftM ($ᵗ Key : ProbComp Key) : OracleComp (unifSpec + (K₂.CT →ₒ Option K₂.SS)) Key)
    simulateQ (redPostImplSecond K₁ K₂ F (K₁.keygen s.2.1).2 s.2.2.2
        ((K₁.encaps (K₁.keygen s.2.1).1 s.2.2.1).2, c₂) kb)
      (A.postChallenge s.1 ((K₁.encaps (K₁.keygen s.2.1).1 s.2.2.1).2, c₂) k)

/-- The PRF reduction's decapsulation oracle after the challenge: a query that reuses the
challenge's second ciphertext goes to the PRF oracle at the first half's point, unless that
point is the challenge's, a bad query, answered with the challenge value `y`. -/
def prfPostImplSecond (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT)
    (y : Key) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec)
      (OracleComp (unifSpec + ((K₁.SS × K₂.CT × K₂.PK) →ₒ Option Key))) :=
  QueryImpl.add (fun n => query (spec := unifSpec + ((K₁.SS × K₂.CT × K₂.PK) →ₒ Option Key)) (.inl n))
    fun c => if c = cStar then pure none
      else if c.2 = cStar.2 then
        (if K₁.decaps sk₁ c.1 = K₁.decaps sk₁ cStar.1 then pure (some y)
          else query (spec := unifSpec + ((K₁.SS × K₂.CT × K₂.PK) →ₒ Option Key))
            (.inr (K₁.decaps sk₁ c.1, c.2, pk₂)))
      else pure (some (F (K₁.decaps sk₁ c.1) (K₂.decaps sk₂ c.2, c.2, pk₂)))

/-- The reduction to the combiner's pseudorandomness, keyed by the second half's secret. It
plays the hybrid game with keys it generates, in the order the second half's game draws them,
chooses the point `x* = (D₁ c₁*, c₂*, pk₂)`, and answers queries that reuse the challenge's
second ciphertext through its oracle. -/
noncomputable def redPRFSecond (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    PRFAdversary K₂.SS (K₁.SS × K₂.CT × K₂.PK) Key where
  State := A.State × K₁.Coins × K₂.Coins × K₁.Coins × K₂.Coins
  choose := do
    let kc₂ ← $ᵗ K₂.Coins
    let kc₁ ← $ᵗ K₁.Coins
    let st ← simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl
        ((K₁.keygen kc₁).2, (K₂.keygen kc₂).2, (K₂.keygen kc₂).1))
      (A.preChallenge ((K₁.keygen kc₁).1, (K₂.keygen kc₂).1))
    let e₁ ← $ᵗ K₁.Coins
    let e₂ ← $ᵗ K₂.Coins
    return ((st, kc₁, kc₂, e₁, e₂),
      (K₁.decaps (K₁.keygen kc₁).2 (K₁.encaps (K₁.keygen kc₁).1 e₁).2,
        (K₂.encaps (K₂.keygen kc₂).1 e₂).2, (K₂.keygen kc₂).1))
  guess s y :=
    simulateQ (prfPostImplSecond K₁ K₂ F (K₁.keygen s.2.1).2 (K₂.keygen s.2.2.1).2
        (K₂.keygen s.2.2.1).1
        ((K₁.encaps (K₁.keygen s.2.1).1 s.2.2.2.1).2, (K₂.encaps (K₂.keygen s.2.2.1).1 s.2.2.2.2).2) y)
      (A.postChallenge s.1
        ((K₁.encaps (K₁.keygen s.2.1).1 s.2.2.2.1).2, (K₂.encaps (K₂.keygen s.2.2.1).1 s.2.2.2.2).2) y)

/-- The reduction to the first half's C2PRI. Given the first half's keys and an honest
ciphertext `c₁*`, it plays the PRF reduction's random experiment with the second half's keys it
generates, records a bad query, and outputs its first ciphertext (or `c₁*`, which loses). -/
noncomputable def redC2PRI [SampleableType K₂.SS] (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    C2PRIAdversary K₁ where
  run pk₁ sk₁ c₁ := do
    let kc₂ ← $ᵗ K₂.Coins
    let st ← simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl
        (sk₁, (K₂.keygen kc₂).2, (K₂.keygen kc₂).1)) (A.preChallenge (pk₁, (K₂.keygen kc₂).1))
    let e₂ ← $ᵗ K₂.Coins
    let k ← $ᵗ K₂.SS
    let y ← $ᵗ Key
    let z ← (simulateQ (flagImpl K₁ K₂ F sk₁ (K₂.keygen kc₂).2 (K₂.keygen kc₂).1
        (c₁, (K₂.encaps (K₂.keygen kc₂).1 e₂).2) k y)
      (A.postChallenge st (c₁, (K₂.encaps (K₂.keygen kc₂).1 e₂).2) y)).run none
    return z.2.getD c₁

/-! ### The oracles each hop reaches -/

omit [DecidableEq K₁.CT] [DecidableEq K₂.CT] [DecidableEq K₁.SS] [SampleableType Key] in
/-- The reduction's pre-challenge oracle, run under the second half's, is the hybrid's. -/
theorem redPreSecond_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) {α : Type}
    (oa : OracleComp (hybridKEM K₁ K₂ F).IND_CCA_oracleSpec α) :
    simulateQ (K₂.toScheme.IND_CCA_preChallengeImpl sk₂)
        (simulateQ (redPreImplSecond K₁ K₂ F sk₁ pk₂) oa)
      = simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl (sk₁, sk₂, pk₂)) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | c)
  · dsimp only [redPreImplSecond, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [redPreImplSecond, QueryImpl.add]
    erw [simulateQ_map, simulateQ_spec_query]
    rfl

omit [DecidableEq K₁.SS] [SampleableType Key] in
/-- The reduction's post-challenge oracle, run under the second half's, is
`postWithSecond kb`. -/
theorem redPostSecond_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (c₁ : K₁.CT)
    (c₂ : K₂.CT) (kb : K₂.SS) {α : Type}
    (oa : OracleComp (hybridKEM K₁ K₂ F).IND_CCA_oracleSpec α) :
    simulateQ (K₂.toScheme.IND_CCA_postChallengeImpl sk₂ c₂)
        (simulateQ (redPostImplSecond K₁ K₂ F sk₁ pk₂ (c₁, c₂) kb) oa)
      = simulateQ (postWithSecond K₁ K₂ F sk₁ sk₂ pk₂ (c₁, c₂) kb) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | c)
  · dsimp only [redPostImplSecond, postWithSecond, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [redPostImplSecond, postWithSecond, QueryImpl.add]
    by_cases h : c = (c₁, c₂)
    · simp only [h, ↓reduceIte]
      rfl
    · by_cases h2 : c.2 = c₂
      · simp only [h, h2, ↓reduceIte]
        rfl
      · simp only [h, h2, ↓reduceIte]
        erw [simulateQ_map, simulateQ_spec_query]
        dsimp only [KEMScheme.IND_CCA_postChallengeImpl, QueryImpl.add]
        simp only [h2, ↓reduceIte]
        rfl

omit [DecidableEq K₁.SS] [SampleableType Key] in
/-- The hybrid's own post-challenge oracle is `postWithSecond` at the second half's
decapsulation of the challenge's second ciphertext. -/
theorem hybPostSecond_eq (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) :
    (hybridKEM K₁ K₂ F).IND_CCA_postChallengeImpl (sk₁, sk₂, pk₂) cStar
      = postWithSecond K₁ K₂ F sk₁ sk₂ pk₂ cStar (K₂.decaps sk₂ cStar.2) := by
  funext t
  rcases t with n | c
  · rfl
  · dsimp only [postWithSecond, KEMScheme.IND_CCA_postChallengeImpl, QueryImpl.add]
    by_cases h : c = cStar
    · simp only [h, ↓reduceIte]
      rfl
    · by_cases h2 : c.2 = cStar.2
      · simp only [h, h2, ↓reduceIte]
        rfl
      · simp only [h, h2, ↓reduceIte]
        rfl

omit [SampleableType Key] in
/-- Answering the bad queries with the value the combiner gives them is `postWithSecond`. -/
theorem postBad_real (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT)
    (kb : K₂.SS) :
    postBad K₁ K₂ F sk₁ sk₂ pk₂ cStar kb (F (K₁.decaps sk₁ cStar.1) (kb, cStar.2, pk₂))
      = postWithSecond K₁ K₂ F sk₁ sk₂ pk₂ cStar kb := by
  funext t
  rcases t with n | c
  · rfl
  · dsimp only [postBad, postWithSecond, QueryImpl.add]
    by_cases h : c = cStar
    · simp only [h, ↓reduceIte]
      rfl
    · by_cases h2 : c.2 = cStar.2
      · by_cases h1 : K₁.decaps sk₁ c.1 = K₁.decaps sk₁ cStar.1
        · simp only [h, h2, h1, ↓reduceIte]
          rfl
        · simp only [h, h2, h1, ↓reduceIte]
          rfl
      · simp only [h, h2, ↓reduceIte]
        rfl

omit [SampleableType Key] in
/-- The PRF reduction's post-challenge oracle, run under the PRF oracle keyed by `k` at the
point `(D₁ c₁, c₂, pk₂)`, is `postBad k y`: a query that reuses `c₂` and is not bad asks the
oracle at another point. -/
theorem prfPostSecond_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (c₁ : K₁.CT)
    (c₂ : K₂.CT) (k : K₂.SS) (y : Key) [DecidableEq K₂.PK] {α : Type}
    (oa : OracleComp (hybridKEM K₁ K₂ F).IND_CCA_oracleSpec α) :
    simulateQ (prfOracle (combSecond K₁ K₂ F) k (K₁.decaps sk₁ c₁, c₂, pk₂))
        (simulateQ (prfPostImplSecond K₁ K₂ F sk₁ sk₂ pk₂ (c₁, c₂) y) oa)
      = simulateQ (postBad K₁ K₂ F sk₁ sk₂ pk₂ (c₁, c₂) k y) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | c)
  · dsimp only [prfPostImplSecond, postBad, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [prfPostImplSecond, postBad, QueryImpl.add]
    by_cases h : c = (c₁, c₂)
    · simp only [h, ↓reduceIte]
      rfl
    · by_cases h2 : c.2 = c₂
      · by_cases h1 : K₁.decaps sk₁ c.1 = K₁.decaps sk₁ c₁
        · simp only [h, h2, h1, ↓reduceIte]
          rfl
        · have hx : (K₁.decaps sk₁ c.1, c.2, pk₂) ≠ (K₁.decaps sk₁ c₁, c₂, pk₂) := fun hx =>
            h1 (congrArg Prod.fst hx)
          simp only [h, h2, h1, ↓reduceIte]
          erw [simulateQ_spec_query]
          dsimp only [prfOracle, QueryImpl.add]
          simp only [hx, ↓reduceIte]
          rw [h2]
          rfl
      · simp only [h, h2, ↓reduceIte]
        rfl

omit [SampleableType Key] in
/-- Dropping the recorded state of `flagImpl` leaves `postBad`. -/
theorem flagImpl_fst (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT)
    (kb : K₂.SS) (ans : Key) (t) (s : Option K₁.CT) :
    Prod.fst <$> (flagImpl K₁ K₂ F sk₁ sk₂ pk₂ cStar kb ans t).run s
      = postBad K₁ K₂ F sk₁ sk₂ pk₂ cStar kb ans t := by
  rcases t with n | c
  · dsimp only [flagImpl, postBad, QueryImpl.add]
    erw [StateT.run_lift]
    rfl
  · dsimp only [flagImpl, postBad, QueryImpl.add]
    erw [StateT.run_mk]
    by_cases h : c = cStar
    · simp only [h, ↓reduceIte]
      rfl
    · by_cases h2 : c.2 = cStar.2
      · by_cases h1 : K₁.decaps sk₁ c.1 = K₁.decaps sk₁ cStar.1
        · simp only [h, h2, h1, ↓reduceIte]
          rfl
        · simp only [h, h2, h1, ↓reduceIte]
          rfl
      · simp only [h, h2, ↓reduceIte]
        rfl

omit [SampleableType Key] in
/-- `postBad_real` at a challenge given as a pair. -/
theorem postBad_real' (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (c₁ : K₁.CT) (c₂ : K₂.CT)
    (kb : K₂.SS) :
    postBad K₁ K₂ F sk₁ sk₂ pk₂ (c₁, c₂) kb (F (K₁.decaps sk₁ c₁) (kb, c₂, pk₂))
      = postWithSecond K₁ K₂ F sk₁ sk₂ pk₂ (c₁, c₂) kb :=
  postBad_real K₁ K₂ F sk₁ sk₂ pk₂ (c₁, c₂) kb

omit [SampleableType Key] in
/-- Dropping the recorded state of a simulation by `flagImpl` leaves one by `postBad`. -/
theorem flagImpl_run' (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT)
    (kb : K₂.SS) (ans : Key) {α : Type}
    (oa : OracleComp (hybridKEM K₁ K₂ F).IND_CCA_oracleSpec α) (s : Option K₁.CT) :
    (simulateQ (flagImpl K₁ K₂ F sk₁ sk₂ pk₂ cStar kb ans) oa).run' s
      = simulateQ (postBad K₁ K₂ F sk₁ sk₂ pk₂ cStar kb ans) oa :=
  run'_simulateQ_of_fst _ _ (flagImpl_fst K₁ K₂ F sk₁ sk₂ pk₂ cStar kb ans) oa s

omit [DecidableEq K₁.SS] in
/-- The reduction's first phase, run under the second half's oracles: it draws the first half's
key coins, plays the hybrid's first phase, and draws the first half's encapsulation coins. -/
theorem redSecond_pre (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) (sk₂ : K₂.SK)
    (pk₂ : K₂.PK) :
    simulateQ (K₂.toScheme.IND_CCA_preChallengeImpl sk₂)
        ((redSecond K₁ K₂ F real A).preChallenge pk₂)
      = (do
        let kc₁ ← $ᵗ K₁.Coins
        let st ← simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl
            ((K₁.keygen kc₁).2, sk₂, pk₂)) (A.preChallenge ((K₁.keygen kc₁).1, pk₂))
        let e₁ ← $ᵗ K₁.Coins
        pure ((st, kc₁, e₁, pk₂) : (redSecond K₁ K₂ F real A).State)) := by
  erw [simulateQ_bind, simulateQ_pre_liftM]
  refine bind_congr fun kc₁ => ?_
  erw [simulateQ_bind, redPreSecond_compose]
  refine bind_congr fun st => ?_
  erw [simulateQ_bind, simulateQ_pre_liftM]
  refine bind_congr fun e₁ => ?_
  erw [simulateQ_pure]

omit [DecidableEq K₁.SS] in
/-- The reduction's second phase, run under the second half's oracles: it gives the hybrid
adversary `F` of the first half's secret and `kb` (with `real`) or a uniform key, and answers
through `postWithSecond kb`. -/
theorem redSecond_post (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) (sk₂ : K₂.SK)
    (s : (redSecond K₁ K₂ F real A).State) (c₂ : K₂.CT) (kb : K₂.SS) :
    simulateQ (K₂.toScheme.IND_CCA_postChallengeImpl sk₂ c₂)
        ((redSecond K₁ K₂ F real A).postChallenge s c₂ kb)
      = (do
        let k ← if real then pure (F (K₁.encaps (K₁.keygen s.2.1).1 s.2.2.1).1 (kb, c₂, s.2.2.2))
          else $ᵗ Key
        simulateQ (postWithSecond K₁ K₂ F (K₁.keygen s.2.1).2 sk₂ s.2.2.2
            ((K₁.encaps (K₁.keygen s.2.1).1 s.2.2.1).2, c₂) kb)
          (A.postChallenge s.1 ((K₁.encaps (K₁.keygen s.2.1).1 s.2.2.1).2, c₂) k)) := by
  cases real
  · erw [simulateQ_bind, simulateQ_post_liftM]
    refine bind_congr fun k => ?_
    exact redPostSecond_compose K₁ K₂ F _ _ _ _ _ _ _
  · erw [simulateQ_bind, simulateQ_pure]
    simp only [↓reduceIte, pure_bind]
    exact redPostSecond_compose K₁ K₂ F _ _ _ _ _ _ _

omit [DecidableEq K₁.SS] in
/-- `redSecond_pre`, followed by a continuation. -/
theorem redSecond_pre_bind (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary)
    (sk₂ : K₂.SK) (pk₂ : K₂.PK) {β : Type} (f : (redSecond K₁ K₂ F real A).State → ProbComp β) :
    (simulateQ (K₂.toScheme.IND_CCA_preChallengeImpl sk₂)
        ((redSecond K₁ K₂ F real A).preChallenge pk₂) >>= f)
      = (do
        let kc₁ ← $ᵗ K₁.Coins
        let st ← simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl
            ((K₁.keygen kc₁).2, sk₂, pk₂)) (A.preChallenge ((K₁.keygen kc₁).1, pk₂))
        let e₁ ← $ᵗ K₁.Coins
        f (st, kc₁, e₁, pk₂)) := by
  rw [redSecond_pre]
  simp only [bind_assoc]
  rfl

/-! ### The recording oracle -/

omit [SampleableType Key] in
/-- From a state with nothing recorded, the recording oracles for two answers to the bad
queries give every event the same probability away from a recorded state. -/
theorem flagImpl_agree (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT)
    (kb : K₂.SS) (ans ans' : Key) (t) (s : Option K₁.CT) (_hs : ¬s.isSome = true)
    (q : _ × Option K₁.CT → Prop) :
    Pr{let z ← (flagImpl K₁ K₂ F sk₁ sk₂ pk₂ cStar kb ans t).run s}[q z ∧ ¬z.2.isSome = true]
      = Pr{let z ← (flagImpl K₁ K₂ F sk₁ sk₂ pk₂ cStar kb ans' t).run s}[q z ∧ ¬z.2.isSome = true] := by
  rcases t with n | c
  · rfl
  · dsimp only [flagImpl, QueryImpl.add]
    erw [StateT.run_mk, StateT.run_mk]
    by_cases h : c = cStar
    · simp only [h, ↓reduceIte]
    · by_cases h2 : c.2 = cStar.2
      · by_cases h1 : K₁.decaps sk₁ c.1 = K₁.decaps sk₁ cStar.1
        · simp only [h, h2, h1, ↓reduceIte]
          exact (prEvent_pure_and_not_some _ _ _).trans (prEvent_pure_and_not_some _ _ _).symm
        · simp only [h, h2, h1, ↓reduceIte]
      · simp only [h, h2, ↓reduceIte]

omit [SampleableType Key] in
/-- Once something is recorded, it stays recorded. -/
theorem flagImpl_mono (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT)
    (kb : K₂.SS) (ans : Key) (t) (s : Option K₁.CT) (hs : s.isSome = true)
    (z) (hz : z ∈ support ((flagImpl K₁ K₂ F sk₁ sk₂ pk₂ cStar kb ans t).run s)) :
    z.2.isSome = true := by
  rcases t with n | c
  · dsimp only [flagImpl, QueryImpl.add] at hz
    rw [mem_support_lift_run_snd _ _ z hz]
    exact hs
  · dsimp only [flagImpl, QueryImpl.add] at hz
    erw [StateT.run_mk] at hz
    split_ifs at hz <;> rw [mem_support_pure_snd hz] <;> first | exact hs | rfl

omit [SampleableType Key] in
/-- A recorded ciphertext is always a second preimage of the challenge's first ciphertext. -/
theorem flagImpl_inv (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT)
    (kb : K₂.SS) (ans : Key) (t) (s : Option K₁.CT)
    (hs : ∀ c, s = some c → c ≠ cStar.1 ∧ K₁.decaps sk₁ c = K₁.decaps sk₁ cStar.1)
    (z) (hz : z ∈ support ((flagImpl K₁ K₂ F sk₁ sk₂ pk₂ cStar kb ans t).run s)) :
    ∀ c, z.2 = some c → c ≠ cStar.1 ∧ K₁.decaps sk₁ c = K₁.decaps sk₁ cStar.1 := by
  rcases t with n | c
  · dsimp only [flagImpl, QueryImpl.add] at hz
    rw [mem_support_lift_run_snd _ _ z hz]
    exact hs
  · dsimp only [flagImpl, QueryImpl.add] at hz
    erw [StateT.run_mk] at hz
    by_cases h : c = cStar
    · simp only [h, ↓reduceIte] at hz
      rw [mem_support_pure_snd hz]
      exact hs
    · by_cases h2 : c.2 = cStar.2
      · by_cases h1 : K₁.decaps sk₁ c.1 = K₁.decaps sk₁ cStar.1
        · simp only [h, h2, h1, ↓reduceIte] at hz
          rw [mem_support_pure_snd hz]
          intro c' hc'
          cases hc'
          exact ⟨fun h1' => h (Prod.ext h1' h2), h1⟩
        · simp only [h, h2, h1, ↓reduceIte] at hz
          rw [mem_support_pure_snd hz]
          exact hs
      · simp only [h, h2, ↓reduceIte] at hz
        rw [mem_support_pure_snd hz]
        exact hs

/-! ### The exact hops -/

variable [SampleableType K₂.SS]

omit [DecidableEq K₁.SS] in
/-- Hop 1: the hybrid's real experiment is the second half's real experiment against the
reduction that gives `F` of its challenge key. -/
theorem hopSecond_real (hK₂ : K₂.Correct) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[indccaExp (hybridKEM K₁ K₂ F) A true]
      = 𝒟[indccaExp K₂.toScheme (redSecond K₁ K₂ F true A) true] := by
  rw [indccaExp_true, indccaExp_true]
  simp only [redSecond_pre_bind, redSecond_post, ↓reduceIte, bind_assoc, pure_bind]
  simp only [hybridKEM, hybPostSecond_eq, hK₂]
  refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
  rfl

omit [DecidableEq K₁.SS] in
/-- Hop 4: the second half's real experiment against the reduction that gives a uniform key is
the hybrid's random experiment. -/
theorem hopSecond_rand (hK₂ : K₂.Correct) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[indccaExp K₂.toScheme (redSecond K₁ K₂ F false A) true]
      = 𝒟[indccaExp (hybridKEM K₁ K₂ F) A false] := by
  rw [indccaExp_true]
  unfold indccaExp
  simp only [redSecond_pre_bind, redSecond_post, ↓reduceIte, Bool.false_eq_true, bind_assoc,
    pure_bind]
  simp only [hybridKEM, hybPostSecond_eq, hK₂]
  refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
  rfl

/-- Hop 2: the second half's random experiment against the reduction that gives `F` of its
challenge key is the PRF reduction's real experiment. -/
theorem hopSecond_prf_real (hK₁ : K₁.Correct) [DecidableEq K₂.PK]
    (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[indccaExp K₂.toScheme (redSecond K₁ K₂ F true A) false]
      = 𝒟[prfExp (combSecond K₁ K₂ F) (redPRFSecond K₁ K₂ F A) true] := by
  rw [prfExp_true]
  unfold indccaExp
  simp only [redSecond_pre_bind, redSecond_post, ↓reduceIte, Bool.false_eq_true, bind_assoc,
    pure_bind]
  simp only [redPRFSecond, bind_assoc, pure_bind, prfPostSecond_compose]
  simp only [combSecond, postBad_real']
  simp only [hK₁]

/-! ### Identical until a bad query -/

/-- The PRF reduction's random experiment (`real = false`), or the second half's random
experiment against the reduction that gives a uniform key (`real = true`), with the draws in
the order of the C2PRI experiment and the bad queries recorded. The two differ only in the
answer to a bad query: the challenge value `y`, or `F` of the challenge's first secret and `k`. -/
noncomputable def flagGame (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    ProbComp (Bool × Option K₁.CT) := do
  let kc₁ ← $ᵗ K₁.Coins
  let e₁ ← $ᵗ K₁.Coins
  let kc₂ ← $ᵗ K₂.Coins
  let st ← simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl
      ((K₁.keygen kc₁).2, (K₂.keygen kc₂).2, (K₂.keygen kc₂).1))
    (A.preChallenge ((K₁.keygen kc₁).1, (K₂.keygen kc₂).1))
  let e₂ ← $ᵗ K₂.Coins
  let k ← $ᵗ K₂.SS
  let y ← $ᵗ Key
  (simulateQ (flagImpl K₁ K₂ F (K₁.keygen kc₁).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1
      ((K₁.encaps (K₁.keygen kc₁).1 e₁).2, (K₂.encaps (K₂.keygen kc₂).1 e₂).2) k
      (if real then F (K₁.decaps (K₁.keygen kc₁).2 (K₁.encaps (K₁.keygen kc₁).1 e₁).2)
        (k, (K₂.encaps (K₂.keygen kc₂).1 e₂).2, (K₂.keygen kc₂).1) else y))
    (A.postChallenge st
      ((K₁.encaps (K₁.keygen kc₁).1 e₁).2, (K₂.encaps (K₂.keygen kc₂).1 e₂).2) y)).run none

/-- Dropping the record. -/
theorem flagGame_fst (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    Prod.fst <$> flagGame K₁ K₂ F real A = (do
      let kc₁ ← $ᵗ K₁.Coins
      let e₁ ← $ᵗ K₁.Coins
      let kc₂ ← $ᵗ K₂.Coins
      let st ← simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl
          ((K₁.keygen kc₁).2, (K₂.keygen kc₂).2, (K₂.keygen kc₂).1))
        (A.preChallenge ((K₁.keygen kc₁).1, (K₂.keygen kc₂).1))
      let e₂ ← $ᵗ K₂.Coins
      let k ← $ᵗ K₂.SS
      let y ← $ᵗ Key
      simulateQ (postBad K₁ K₂ F (K₁.keygen kc₁).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1
          ((K₁.encaps (K₁.keygen kc₁).1 e₁).2, (K₂.encaps (K₂.keygen kc₂).1 e₂).2) k
          (if real then F (K₁.decaps (K₁.keygen kc₁).2 (K₁.encaps (K₁.keygen kc₁).1 e₁).2)
            (k, (K₂.encaps (K₂.keygen kc₂).1 e₂).2, (K₂.keygen kc₂).1) else y))
        (A.postChallenge st
          ((K₁.encaps (K₁.keygen kc₁).1 e₁).2, (K₂.encaps (K₂.keygen kc₂).1 e₂).2) y)) := by
  unfold flagGame
  simp only [map_bind, ← StateT.run'_eq, flagImpl_run']

/-- Without the record, `flagGame false` is the PRF reduction's random experiment. -/
theorem prfExp_false_eq_flagGame [DecidableEq K₂.PK] (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[prfExp (combSecond K₁ K₂ F) (redPRFSecond K₁ K₂ F A) false]
      = 𝒟[Prod.fst <$> flagGame K₁ K₂ F false A] := by
  rw [flagGame_fst]
  unfold prfExp
  simp only [redPRFSecond, bind_assoc, pure_bind, prfPostSecond_compose, ↓reduceIte,
    Bool.false_eq_true]
  exact reorder_keys K₁ K₂ _ _

/-- Without the record, `flagGame true` is the second half's random experiment against the
reduction that gives a uniform key. -/
theorem indccaExp_false_eq_flagGame (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[indccaExp K₂.toScheme (redSecond K₁ K₂ F false A) false]
      = 𝒟[Prod.fst <$> flagGame K₁ K₂ F true A] := by
  rw [flagGame_fst]
  unfold indccaExp
  simp only [redSecond_pre_bind, redSecond_post, ↓reduceIte, Bool.false_eq_true, bind_assoc,
    pure_bind, postBad_real']
  exact reorder_keys K₁ K₂ _ _

/-- Away from a recorded bad query, the two flagged games give every event the same
probability. -/
theorem flagGame_agree (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary)
    (q : Bool × Option K₁.CT → Prop) :
    Pr{let z ← flagGame K₁ K₂ F false A}[q z ∧ ¬z.2.isSome = true]
      = Pr{let z ← flagGame K₁ K₂ F true A}[q z ∧ ¬z.2.isSome = true] := by
  unfold flagGame
  simp only [map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun kc₁ _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun e₁ _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun kc₂ _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun st _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun e₂ _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun k _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
  exact ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq _ _
    (fun s => s.isSome = true)
    (fun t s hs q => flagImpl_agree K₁ K₂ F _ _ _ _ _ _ _ t s hs q)
    (fun t s hs z hz => flagImpl_mono K₁ K₂ F _ _ _ _ _ _ t s hs z hz)
    (fun t s hs z hz => flagImpl_mono K₁ K₂ F _ _ _ _ _ _ t s hs z hz) _ _ _

/-- The two flagged games record a bad query with the same probability. -/
theorem flagGame_bad_eq (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    Pr{let z ← flagGame K₁ K₂ F false A}[z.2.isSome = true]
      = Pr{let z ← flagGame K₁ K₂ F true A}[z.2.isSome = true] := by
  unfold flagGame
  simp only [map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun kc₁ _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun e₁ _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun kc₂ _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun st _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun e₂ _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun k _ => ?_
  refine prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
  exact ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq _ _
    (fun s => s.isSome = true)
    (fun t s hs q => flagImpl_agree K₁ K₂ F _ _ _ _ _ _ _ t s hs q)
    (fun t s hs z hz => flagImpl_mono K₁ K₂ F _ _ _ _ _ _ t s hs z hz)
    (fun t s hs z hz => flagImpl_mono K₁ K₂ F _ _ _ _ _ _ t s hs z hz) _ _

/-- A recorded bad query is a second preimage of the challenge's first ciphertext, so the
probability of one is at most the C2PRI reduction's advantage. -/
theorem flagGame_bad_le (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    Pr{let z ← flagGame K₁ K₂ F false A}[z.2.isSome = true]
      ≤ c2priAdvantage K₁ (redC2PRI K₁ K₂ F A) := by
  unfold c2priAdvantage c2priExp redC2PRI flagGame
  simp only [map_bind, bind_pure_comp, Functor.map_map, ↓reduceIte, Bool.false_eq_true]
  refine prEvent_bind_mono_of_support _ _ _ fun kc₁ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e₁ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun kc₂ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun st _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e₂ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun k _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun y _ => ?_
  refine prEvent_mono_of_support _ _ _ fun z hz hbad => ?_
  have hinv := ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad _
    (fun s => ∀ c, s = some c → c ≠ (K₁.encaps (K₁.keygen kc₁).1 e₁).2 ∧
      K₁.decaps (K₁.keygen kc₁).2 c
        = K₁.decaps (K₁.keygen kc₁).2 (K₁.encaps (K₁.keygen kc₁).1 e₁).2)
    (fun t s hs z hz => flagImpl_inv K₁ K₂ F _ _ _ _ _ _ t s hs z hz) _
    (by simp) z hz
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hbad
  obtain ⟨hne, heq⟩ := hinv c hc
  simp [hc, hne, heq]

/-- **Identical until a bad query.** The PRF reduction's random experiment and the second
half's random experiment against the reduction that gives a uniform key differ by at most the
C2PRI reduction's advantage. -/
theorem prf_false_boolDist_le [DecidableEq K₂.PK] (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[prfExp (combSecond K₁ K₂ F) (redPRFSecond K₁ K₂ F A) false].boolDist
        𝒟[indccaExp K₂.toScheme (redSecond K₁ K₂ F false A) false]
      ≤ c2priAdvantage K₁ (redC2PRI K₁ K₂ F A) := by
  rw [prfExp_false_eq_flagGame, indccaExp_false_eq_flagGame]
  calc _ ≤ measureETVDist (Prod.fst <$> flagGame K₁ K₂ F false A)
          (Prod.fst <$> flagGame K₁ K₂ F true A) :=
        measure_absDiff_apply_le_measureETVDist _ _ (measurableSet_singleton true)
    _ ≤ Pr{let z ← flagGame K₁ K₂ F false A}[z.2.isSome = true] :=
        measureETVDist_map_le_prEvent_of_agree _ _ Prod.fst
          (fun z : Bool × Option K₁.CT => z.2.isSome = true)
          (flagGame_agree K₁ K₂ F A) (flagGame_bad_eq K₁ K₂ F A).ge
    _ ≤ _ := flagGame_bad_le K₁ K₂ F A

/-! ### The theorem -/

/-- **The hybrid is IND-CCA if its second half is, given its first half's C2PRI.** For every
IND-CCA adversary `A` against the hybrid, its advantage is at most the second half's IND-CCA
advantage against two named reductions, plus the combiner's one-point PRF advantage, keyed by
the second half's secret, against a third, plus the first half's C2PRI advantage against a
fourth. Both halves' correctness is assumed. -/
theorem hybrid_indcca_of_second (hK₁ : K₁.Correct) (hK₂ : K₂.Correct) [DecidableEq K₂.PK]
    (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    (hybridKEM K₁ K₂ F).IND_CCA_Advantage ProbCompRuntime.probComp A
      ≤ K₂.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redSecond K₁ K₂ F true A)
        + prfAdvantage (combSecond K₁ K₂ F) (redPRFSecond K₁ K₂ F A)
        + c2priAdvantage K₁ (redC2PRI K₁ K₂ F A)
        + K₂.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redSecond K₁ K₂ F false A) := by
  rw [indcca_advantage_eq, indcca_advantage_eq, indcca_advantage_eq]
  unfold prfAdvantage
  rw [hopSecond_real K₁ K₂ F hK₂, ← hopSecond_rand K₁ K₂ F hK₂, hopSecond_prf_real K₁ K₂ F hK₁]
  have hub := prf_false_boolDist_le K₁ K₂ F A
  set a := 𝒟[indccaExp K₂.toScheme (redSecond K₁ K₂ F true A) true]
  set pt := 𝒟[prfExp (combSecond K₁ K₂ F) (redPRFSecond K₁ K₂ F A) true]
  set pf := 𝒟[prfExp (combSecond K₁ K₂ F) (redPRFSecond K₁ K₂ F A) false]
  set q := 𝒟[indccaExp K₂.toScheme (redSecond K₁ K₂ F false A) false]
  set d := 𝒟[indccaExp K₂.toScheme (redSecond K₁ K₂ F false A) true]
  calc a.boolDist d ≤ a.boolDist pt + pt.boolDist d := Measure.boolDist_triangle a pt d
    _ ≤ a.boolDist pt + (pt.boolDist pf + pf.boolDist d) := by
        gcongr
        exact Measure.boolDist_triangle pt pf d
    _ ≤ a.boolDist pt + (pt.boolDist pf + (pf.boolDist q + q.boolDist d)) := by
        gcongr
        exact Measure.boolDist_triangle pf q d
    _ ≤ a.boolDist pt + (pt.boolDist pf + (c2priAdvantage K₁ (redC2PRI K₁ K₂ F A)
          + d.boolDist q)) := by
        gcongr
        exact (Measure.boolDist_comm q d).le
    _ = a.boolDist pt + pt.boolDist pf + c2priAdvantage K₁ (redC2PRI K₁ K₂ F A)
          + d.boolDist q := by
        simp only [add_assoc]

end Second

end PQSAP
