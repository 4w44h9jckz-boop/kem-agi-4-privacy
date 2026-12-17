/-
Privacy/XWingErr.lean -- the route from the first half's IND-CCA to the hybrid's IND-CCA, in the
random oracle model, for any second KEM and for a first KEM with a correctness error.

`XWingMLKEM.lean` proves this route for `xwingRO`: `hybridRO` with a perfectly correct first half
`K₁` and the Diffie-Hellman KEM `dhKEM F g` as its second. Here the second half is any core KEM
`K₂` (X25519 on bytes, as RFC 7748 writes it, included), and the first half's correctness is
replaced by its correctness error.

DEFINED: `KEM.corrErr K`, the probability that decapsulating an honest encapsulation under an
honest key pair, coins uniform, does not return the encapsulated secret. It is the probability that
VCVio's correctness experiment of `K.toScheme` outputs `false` (`KEM.corrErr_eq`), and it is `0`
for a perfectly correct KEM (`KEM.corrErr_eq_zero`). `hybRO K₁ K₂ Key` is `hybridRO` at `K₁` and
`K₂`; `xwingRO K₁ F g Key` is `hybRO K₁ (dhKEM F g) Key` by definition.

PROVED (`hyb_indcca_of_first`): for every IND-CCA adversary `A` against `hybRO K₁ K₂ Key`, with no
hypothesis on `K₁` or `K₂`,

    Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redFirst A) + mlHit A + K₁.corrErr,

with `redFirst` a VCVio program and `mlHit A` the guessing term of `XWingMLKEM.lean` for this
hybrid. If the adversary's two phases make at most `q₁` and `q₂` queries to the random oracle and
to decapsulation (`IsQueryBoundP` with `XWingROM.counted`), `mlHit A ≤ (q₁ + q₂) / |SS₁|`
(`mlHit_le`, `hyb_indcca_of_first_bound`). The correctness error enters once, with factor 1 and
no factor for the number of queries: the only place the proof uses the first half's correctness is
the reduction's answer to decapsulation queries that reuse the challenge's first ciphertext `c₁*`,
which it answers with its challenge key. All of them read one value, the first half's
decapsulation of `c₁*`, and that value is the challenge key unless the correctness experiment at
the game's own coins fails (`ml_real_le`).

The proof is `XWingMLKEM.lean`'s with the X25519 half replaced by `K₂`: the reduction draws `K₂`'s
key coins and the challenge's `K₂` coins itself, and answers the second half's decapsulation with
`K₂.decaps`. Nothing is assumed of `K₂`, neither its correctness nor its group structure: the
hidden-seed step only uses that a query reusing `c₁*` differs from the challenge in its second
ciphertext, which is part of the combiner's input.

PROVED, the instances: `hyb_indcca_of_first_correct`, the case of a perfectly correct first half
(`corrErr = 0`); `xwing_indcca_of_mlkem_err`, the theorem at `xwingRO` (second half `dhKEM F g`)
with a first half that need not be correct; and `xwing_indcca_of_mlkem'`, which derives the
statement of `XWingROM.xwing_indcca_of_mlkem` from `hyb_indcca_of_first`: at `dhKEM F g` the
reduction and the guessing term here have the experiments of `redMLKEM` and `XWingROM.mlHit`
(`mlExp_dh`).

NOT PROVED HERE:
* The route through X25519's strong Diffie-Hellman (`XWingROM.xwing_indcca_of_x25519`) stays over
  a prime-order group with a perfectly correct first half.
* The random oracle is classical, as in `XWingMLKEM.lean`.
-/
import Privacy.XWingMLKEM

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

/-! ## The correctness error of a core KEM -/

section CorrErr

variable (K : KEM) [SampleableType K.Coins]

/-- The correctness error: the probability, over uniform key-generation and encapsulation coins,
that decapsulation does not return the encapsulated secret. -/
noncomputable def KEM.corrErr : ℝ≥0∞ :=
  Pr{let kc ← $ᵗ K.Coins; let ec ← $ᵗ K.Coins}[
    K.decaps (K.keygen kc).2 (K.encaps (K.keygen kc).1 ec).2 ≠ (K.encaps (K.keygen kc).1 ec).1]

/-- The correctness error is the probability that VCVio's correctness experiment of the bridged
KEM fails. -/
theorem KEM.corrErr_eq [DecidableEq K.SS] :
    K.corrErr = Pr{let b ← K.toScheme.correctnessExperiment}[b = false] := by
  simp only [KEM.corrErr, KEMScheme.correctnessExperiment, bind_assoc, pure_bind,
    map_bind, map_pure]
  refine prEvent_bind_congr_of_support _ _ _ fun kc _ => ?_
  rw [map_eq_bind_pure_comp]
  refine prEvent_bind_congr_of_support _ _ _ fun ec _ => ?_
  simp

/-- A perfectly correct KEM has correctness error `0`. -/
theorem KEM.corrErr_eq_zero (h : K.Correct) : K.corrErr = 0 := by
  unfold KEM.corrErr
  refine le_antisymm ?_ bot_le
  refine (prEvent_bind_mono_of_support _ _ (fun _ => pure False) fun kc _ => ?_).trans ?_
  · rw [(prEvent_eq_zero_iff _ _).2 fun ec _ => not_not.2 (h kc ec)]
    exact bot_le
  · rw [OracleComp.prEvent_bind_const]
    simp

end CorrErr

namespace XWingErr

/-! ## The hybrid with any second KEM, in the random oracle model -/

section Defs

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins] [DecidableEq K₁.CT]
  [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT] [DecidableEq K₂.PK]
  (Key : Type) [SampleableType Key]

/-- The random oracle's interface: the combiner input `(ss₁, ss₂, c₂, pk₂)`. -/
abbrev roSpec : OracleSpec (K₁.SS × K₂.SS × K₂.CT × K₂.PK) :=
  combinerSpec K₁.SS K₂.SS K₂.CT K₂.PK Key

/-- The hybrid in the random oracle model with the core KEMs `K₁` and `K₂` as its halves.
`XWingROM.xwingRO K₁ F g Key` is `hybRO K₁ (dhKEM F g) Key`. -/
noncomputable abbrev hybRO :=
  hybridRO (Key := Key) K₁.toScheme K₂.toScheme

/-- The random oracle model's handler for the combiner. -/
noncomputable abbrev romI : QueryImpl (unifSpec + roSpec K₁ K₂ Key)
    (StateT (roSpec K₁ K₂ Key).QueryCache ProbComp) :=
  (roSpec K₁ K₂ Key).romImpl

/-- The pre-challenge oracles of the IND-CCA game, run in the random oracle model, for the secret
key `(sk₁, sk₂, pk₂)`: decapsulation asks the random oracle at the combiner input. -/
noncomputable def preR (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) :
    QueryImpl ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec)
      (StateT (roSpec K₁ K₂ Key).QueryCache ProbComp) :=
  QueryImpl.add (romI K₁ K₂ Key) fun c =>
    some <$> (roSpec K₁ K₂ Key).randomOracle (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂)

/-- The post-challenge oracles, which refuse the challenge ciphertext. -/
noncomputable def postR (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) :
    QueryImpl ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec)
      (StateT (roSpec K₁ K₂ Key).QueryCache ProbComp) :=
  QueryImpl.add (romI K₁ K₂ Key) fun c =>
    if c = cStar then pure none
    else some <$> (roSpec K₁ K₂ Key).randomOracle (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂)

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT]
  [DecidableEq K₂.PK] [SampleableType Key] in
theorem decaps_eq (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (c : K₁.CT × K₂.CT) :
    (hybRO K₁ K₂ Key).decaps (sk₁, sk₂, pk₂) c
      = some <$> (query (spec := unifSpec + roSpec K₁ K₂ Key)
          (.inr (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂)) : OracleComp _ Key) := by
  simp [hybridRO]

omit [DecidableEq K₁.CT] in
theorem pre_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) {α : Type}
    (oa : OracleComp (hybRO K₁ K₂ Key).IND_CCA_oracleSpec α) :
    simulateQ (romI K₁ K₂ Key)
        (simulateQ ((hybRO K₁ K₂ Key).IND_CCA_preChallengeImpl (sk₁, sk₂, pk₂)) oa)
      = simulateQ (preR K₁ K₂ Key sk₁ sk₂ pk₂) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | c)
  · dsimp only [preR, KEMScheme.IND_CCA_preChallengeImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
  · dsimp only [preR, KEMScheme.IND_CCA_preChallengeImpl, QueryImpl.add]
    erw [decaps_eq, simulateQ_map, simulateQ_spec_query]
    rfl

theorem post_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cS : K₁.CT × K₂.CT) {α : Type}
    (oa : OracleComp (hybRO K₁ K₂ Key).IND_CCA_oracleSpec α) :
    simulateQ (romI K₁ K₂ Key)
        (simulateQ ((hybRO K₁ K₂ Key).IND_CCA_postChallengeImpl (sk₁, sk₂, pk₂) cS) oa)
      = simulateQ (postR K₁ K₂ Key sk₁ sk₂ pk₂ cS) oa := by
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

end Defs

/-! ## The game with its bit fixed, and the challenge step -/

section Bridge

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins] [DecidableEq K₁.CT]
  [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT] [DecidableEq K₂.PK]
  (Key : Type) [SampleableType Key]

/-- The challenge ciphertext: the first half's encapsulation under coins `e` and the second
half's under coins `e₂`, for the key pairs from `kc` and `kc₂`. -/
def cSt (kc e : K₁.Coins) (kc₂ e₂ : K₂.Coins) : K₁.CT × K₂.CT :=
  ((K₁.encaps (K₁.keygen kc).1 e).2, (K₂.encaps (K₂.keygen kc₂).1 e₂).2)

/-- The challenge's combiner input. -/
def tSt (kc e : K₁.Coins) (kc₂ e₂ : K₂.Coins) : K₁.SS × K₂.SS × K₂.CT × K₂.PK :=
  ((K₁.encaps (K₁.keygen kc).1 e).1, (K₂.encaps (K₂.keygen kc₂).1 e₂).1,
    (K₂.encaps (K₂.keygen kc₂).1 e₂).2, (K₂.keygen kc₂).1)

/-- The adversary's second phase with its decapsulation oracle, at the random oracle's
interface. -/
noncomputable def postP (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (kc : K₁.Coins)
    (kc₂ : K₂.Coins) (st : A.State) (e : K₁.Coins) (e₂ : K₂.Coins) (k : Key) :
    OracleComp (unifSpec + roSpec K₁ K₂ Key) Bool :=
  simulateQ ((hybRO K₁ K₂ Key).IND_CCA_postChallengeImpl
      ((K₁.keygen kc).2, (K₂.keygen kc₂).2, (K₂.keygen kc₂).1) (cSt K₁ K₂ kc e kc₂ e₂))
    (A.postChallenge st (cSt K₁ K₂ kc e kc₂ e₂) k)

/-- The adversary's first phase, run in the random oracle model from the empty cache. -/
noncomputable def preRun (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (kc : K₁.Coins)
    (kc₂ : K₂.Coins) : ProbComp (A.State × (roSpec K₁ K₂ Key).QueryCache) :=
  (simulateQ (romI K₁ K₂ Key) (simulateQ
    ((hybRO K₁ K₂ Key).IND_CCA_preChallengeImpl ((K₁.keygen kc).2, (K₂.keygen kc₂).2,
      (K₂.keygen kc₂).1))
    (A.preChallenge ((K₁.keygen kc).1, (K₂.keygen kc₂).1)))).run ∅

/-- The game after its first phase, with the hidden bit fixed. -/
noncomputable def xrBody (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (kc : K₁.Coins)
    (kc₂ : K₂.Coins) (z₁ : A.State × (roSpec K₁ K₂ Key).QueryCache) (b : Bool) :
    ProbComp Bool := do
  let e ← $ᵗ K₁.Coins
  let e₂ ← $ᵗ K₂.Coins
  let z₂ ← ((roSpec K₁ K₂ Key).randomOracle (tSt K₁ K₂ kc e kc₂ e₂)).run z₁.2
  let kR ← $ᵗ Key
  (simulateQ (romI K₁ K₂ Key)
    (postP K₁ K₂ Key A kc kc₂ z₁.1 e e₂ (if b then z₂.1 else kR))).run' z₂.2

/-- VCVio's IND-CCA game for the hybrid in the random oracle model, with the hidden bit fixed. -/
noncomputable def xrExp (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (b : Bool) :
    ProbComp Bool := do
  let kc ← $ᵗ K₁.Coins
  let kc₂ ← $ᵗ K₂.Coins
  let z₁ ← preRun K₁ K₂ Key A kc kc₂
  xrBody K₁ K₂ Key A kc kc₂ z₁ b

omit [SampleableType K₁.Coins] [SampleableType K₂.Coins] [DecidableEq K₁.CT] in
theorem rom_lift {T : Type} (oa : ProbComp T) :
    (ProbCompRuntime.rom (roSpec K₁ K₂ Key)).liftProbComp.toFun T oa = liftM oa := rfl

omit [DecidableEq K₁.CT] in
theorem keygen_run (s : (roSpec K₁ K₂ Key).QueryCache) :
    (simulateQ (romI K₁ K₂ Key) (hybRO K₁ K₂ Key).keygen).run s
      = do
        let kc ← $ᵗ K₁.Coins
        let kc₂ ← $ᵗ K₂.Coins
        return ((((K₁.keygen kc).1, (K₂.keygen kc₂).1),
          ((K₁.keygen kc).2, (K₂.keygen kc₂).2, (K₂.keygen kc₂).1)), s) := by
  simp [hybridRO, OracleSpec.simulateQ_romImpl_liftM_run]

omit [DecidableEq K₁.CT] in
theorem encaps_run (pk : K₁.PK × K₂.PK) (s : (roSpec K₁ K₂ Key).QueryCache) :
    (simulateQ (romI K₁ K₂ Key) ((hybRO K₁ K₂ Key).encaps pk)).run s
      = do
        let e ← $ᵗ K₁.Coins
        let e₂ ← $ᵗ K₂.Coins
        let z ← ((roSpec K₁ K₂ Key).randomOracle
          ((K₁.encaps pk.1 e).1, (K₂.encaps pk.2 e₂).1, (K₂.encaps pk.2 e₂).2, pk.2)).run s
        return ((((K₁.encaps pk.1 e).2, (K₂.encaps pk.2 e₂).2), z.1), z.2) := by
  simp [hybridRO, OracleSpec.simulateQ_romImpl_liftM_run]

theorem game_run (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    (simulateQ (romI K₁ K₂ Key)
        (KEMScheme.IND_CCA_Game (ProbCompRuntime.rom (roSpec K₁ K₂ Key)) A)).run' ∅
      = do
        let kc ← $ᵗ K₁.Coins
        let kc₂ ← $ᵗ K₂.Coins
        let z₁ ← preRun K₁ K₂ Key A kc kc₂
        let b ← $ᵗ Bool
        let b' ← xrBody K₁ K₂ Key A kc kc₂ z₁ b
        return (b == b') := by
  simp only [KEMScheme.IND_CCA_Game, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    rom_lift, OracleSpec.simulateQ_romImpl_liftM_run, simulateQ_pure, StateT.run_pure,
    bind_assoc, map_bind, map_pure, preRun, xrBody, bind_map_left]
  rw [keygen_run]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun kc => bind_congr fun kc₂ => bind_congr fun z₁ => bind_congr fun b => ?_
  rw [encaps_run]
  simp only [bind_assoc, pure_bind]
  rfl

/-- VCVio's IND-CCA advantage for the hybrid in the random oracle model is the distance between
the two fixed-bit experiments. -/
theorem advantage_eq (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    (hybRO K₁ K₂ Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ K₂ Key)) A
      = 𝒟[xrExp K₁ K₂ Key A true].boolDist 𝒟[xrExp K₁ K₂ Key A false] := by
  unfold KEMScheme.IND_CCA_Advantage
  rw [ProbCompRuntime.rom_evalDist]
  erw [game_run]
  have hswap : 𝒟[do
        let kc ← $ᵗ K₁.Coins
        let kc₂ ← $ᵗ K₂.Coins
        let z₁ ← preRun K₁ K₂ Key A kc kc₂
        let b ← $ᵗ Bool
        let b' ← xrBody K₁ K₂ Key A kc kc₂ z₁ b
        return (b == b')]
      = 𝒟[do
          let b ← $ᵗ Bool
          let z ← if b then xrExp K₁ K₂ Key A true else xrExp K₁ K₂ Key A false
          pure (b == z)] := by
    calc _ = 𝒟[($ᵗ K₁.Coins) >>= fun kc => ($ᵗ K₂.Coins) >>= fun kc₂ => ($ᵗ Bool) >>= fun b =>
          preRun K₁ K₂ Key A kc kc₂ >>= fun z₁ => xrBody K₁ K₂ Key A kc kc₂ z₁ b >>= fun b' =>
            pure (b == b')] :=
          evalDist_bind_congr_of_support _ _ _ fun kc _ => evalDist_bind_congr_of_support _ _ _
            fun kc₂ _ => evalDist_bind_bind_swap_of_uniform _ _ _
      _ = 𝒟[($ᵗ K₁.Coins) >>= fun kc => ($ᵗ Bool) >>= fun b => ($ᵗ K₂.Coins) >>= fun kc₂ =>
          preRun K₁ K₂ Key A kc kc₂ >>= fun z₁ => xrBody K₁ K₂ Key A kc kc₂ z₁ b >>= fun b' =>
            pure (b == b')] :=
          evalDist_bind_congr_of_support _ _ _ fun kc _ => evalDist_bind_bind_swap_of_uniform _ _ _
      _ = 𝒟[($ᵗ Bool) >>= fun b => ($ᵗ K₁.Coins) >>= fun kc => ($ᵗ K₂.Coins) >>= fun kc₂ =>
          preRun K₁ K₂ Key A kc kc₂ >>= fun z₁ => xrBody K₁ K₂ Key A kc kc₂ z₁ b >>= fun b' =>
            pure (b == b')] := evalDist_bind_bind_swap_of_uniform _ _ _
      _ = _ := by
          congr 1
          refine bind_congr fun b => ?_
          cases b <;> simp [xrExp]
  rw [hswap]
  exact evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (by simp) (by simp)

/-- The middle game: after the first phase, the adversary gets a uniform key independent of
everything, and the random oracle is not programmed at the challenge point. It returns the
adversary's guess and the cache's entry at the challenge point when the adversary stops. -/
noncomputable def midRun (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    ProbComp (Bool × Option Key) := do
  let kc ← $ᵗ K₁.Coins
  let kc₂ ← $ᵗ K₂.Coins
  let z₁ ← preRun K₁ K₂ Key A kc kc₂
  let e ← $ᵗ K₁.Coins
  let e₂ ← $ᵗ K₂.Coins
  let kR ← $ᵗ Key
  let z ← (simulateQ (romI K₁ K₂ Key) (postP K₁ K₂ Key A kc kc₂ z₁.1 e e₂ kR)).run z₁.2
  return (z.1, z.2 (tSt K₁ K₂ kc e kc₂ e₂))

theorem xr_lo (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (b : Bool) :
    Pr{let w ← midRun K₁ K₂ Key A}[w.1 = true ∧ w.2 = none]
      ≤ Pr{let b' ← xrExp K₁ K₂ Key A b}[b' = true] := by
  simp only [midRun, xrExp, xrBody, map_bind, bind_pure_comp, Functor.map_map]
  refine prEvent_bind_mono_of_support _ _ _ fun kc _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun kc₂ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun z₁ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e₂ _ => ?_
  exact XWingROM.hop_lo b (postP K₁ K₂ Key A kc kc₂ z₁.1 e e₂) (tSt K₁ K₂ kc e kc₂ e₂) z₁.2

theorem xr_up (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (b : Bool) :
    Pr{let b' ← xrExp K₁ K₂ Key A b}[b' = true]
      ≤ Pr{let w ← midRun K₁ K₂ Key A}[w.1 = true ∨ w.2 ≠ none] := by
  simp only [midRun, xrExp, xrBody, map_bind, bind_pure_comp, Functor.map_map]
  refine prEvent_bind_mono_of_support _ _ _ fun kc _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun kc₂ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun z₁ _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun e₂ _ => ?_
  exact XWingROM.hop_up b (postP K₁ K₂ Key A kc kc₂ z₁.1 e e₂) (tSt K₁ K₂ kc e kc₂ e₂) z₁.2

/-- **The challenge step.** The two fixed-bit experiments differ by at most the probability that,
in the middle game, the challenge point is in the cache when the adversary stops. -/
theorem hop (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    𝒟[xrExp K₁ K₂ Key A true].boolDist 𝒟[xrExp K₁ K₂ Key A false]
      ≤ Pr{let w ← midRun K₁ K₂ Key A}[w.2 ≠ none] := by
  unfold Measure.boolDist
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton, ENNReal.absDiff_le_iff]
  have hup : Pr{let w ← midRun K₁ K₂ Key A}[w.1 = true ∨ w.2 ≠ none]
      ≤ Pr{let w ← midRun K₁ K₂ Key A}[w.1 = true ∧ w.2 = none]
        + Pr{let w ← midRun K₁ K₂ Key A}[w.2 ≠ none] :=
    le_trans (prEvent_mono_of_support _ _ _ fun w _ h => by
        by_cases hw : w.2 = none
        · exact Or.inl ⟨h.resolve_right (not_not.2 hw), hw⟩
        · exact Or.inr hw)
      (prEvent_or_le _ _ _)
  constructor
  · exact (xr_up K₁ K₂ Key A true).trans
      (hup.trans (add_le_add (xr_lo K₁ K₂ Key A false) le_rfl))
  · exact (xr_up K₁ K₂ Key A false).trans
      (hup.trans (add_le_add (xr_lo K₁ K₂ Key A true) le_rfl))

end Bridge

/-! ## The reduction to the first half's IND-CCA -/

section First

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins] [DecidableEq K₁.CT]
  [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT] [DecidableEq K₂.PK]
  (Key : Type) [SampleableType Key]

/-- The first half's IND-CCA oracles: coin flips and its decapsulation. -/
abbrev k1Spec := unifSpec + (K₁.CT →ₒ Option K₁.SS)

/-- The reduction's answer to a decapsulation query `c` whose first ciphertext its own oracle
answers with `o`: the random oracle at the combiner input, the second half decapsulated with its
secret key `sk₂`. -/
noncomputable def onDec (sk₂ : K₂.SK) (pk₂ : K₂.PK) (c : K₁.CT × K₂.CT)
    (s : (roSpec K₁ K₂ Key).QueryCache) (o : Option K₁.SS) :
    OracleComp (k1Spec K₁) (Option Key × (roSpec K₁ K₂ Key).QueryCache) :=
  match o with
  | some k => liftM ((fun z => (some z.1, z.2)) <$>
      ((roSpec K₁ K₂ Key).randomOracle (k, K₂.decaps sk₂ c.2, c.2, pk₂)).run s)
  | none => pure (none, s)

/-- The reduction's oracles before the challenge: the random oracle on its own table, and a
decapsulation query `(c₁, c₂)` through its own decapsulation oracle at `c₁`. -/
noncomputable def mlPre (sk₂ : K₂.SK) (pk₂ : K₂.PK) :
    QueryImpl ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec)
      (StateT (roSpec K₁ K₂ Key).QueryCache (OracleComp (k1Spec K₁))) :=
  QueryImpl.add (fun t => StateT.mk fun s => liftM (((romI K₁ K₂ Key) t).run s))
    fun c => StateT.mk fun s =>
      (query (spec := k1Spec K₁) (.inr c.1) : OracleComp (k1Spec K₁) (Option K₁.SS)) >>=
        onDec K₁ K₂ Key sk₂ pk₂ c s

/-- After the challenge `cS`, with challenge key `k`: the challenge is refused, a query that
reuses its first ciphertext is answered with `k`, and every other query as before. -/
noncomputable def mlPost (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cS : K₁.CT × K₂.CT) (k : K₁.SS) :
    QueryImpl ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec)
      (StateT (roSpec K₁ K₂ Key).QueryCache (OracleComp (k1Spec K₁))) :=
  QueryImpl.add (fun t => StateT.mk fun s => liftM (((romI K₁ K₂ Key) t).run s))
    fun c => StateT.mk fun s =>
      if c = cS then pure (none, s)
      else if c.1 = cS.1 then onDec K₁ K₂ Key sk₂ pk₂ c s (some k)
      else (query (spec := k1Spec K₁) (.inr c.1) : OracleComp (k1Spec K₁) (Option K₁.SS)) >>=
        onDec K₁ K₂ Key sk₂ pk₂ c s

/-- **The reduction to the first half's IND-CCA.** It draws the second half's key coins `kc₂`
itself, keeps the random oracle's table, and answers decapsulation through its own oracle for the
first half and with `K₂.decaps` for the second. On its challenge `(c₁*, k)` it draws the second
half's coins `e₂`, gives the adversary `(c₁*, c₂*)` with `c₂*` the second half's encapsulation and
a uniform key, answers queries that reuse `c₁*` with `k`, and outputs whether the combiner input
`(k, ss₂*, c₂*, pk₂)` is in the table when the adversary stops. -/
noncomputable def redFirst (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    K₁.toScheme.IND_CCA_Adversary where
  State := A.State × K₂.Coins × (roSpec K₁ K₂ Key).QueryCache
  preChallenge pk₁ := do
    let kc₂ ← (liftM ($ᵗ K₂.Coins) : OracleComp (k1Spec K₁) K₂.Coins)
    let z ← (simulateQ (mlPre K₁ K₂ Key (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
      (A.preChallenge (pk₁, (K₂.keygen kc₂).1))).run ∅
    return (z.1, kc₂, z.2)
  postChallenge s c₁ k := do
    let e₂ ← (liftM ($ᵗ K₂.Coins) : OracleComp (k1Spec K₁) K₂.Coins)
    let kR ← (liftM ($ᵗ Key) : OracleComp (k1Spec K₁) Key)
    let z ← (simulateQ (mlPost K₁ K₂ Key (K₂.keygen s.2.1).2 (K₂.keygen s.2.1).1
        (c₁, (K₂.encaps (K₂.keygen s.2.1).1 e₂).2) k)
      (A.postChallenge s.1 (c₁, (K₂.encaps (K₂.keygen s.2.1).1 e₂).2) kR)).run s.2.2
    return (z.2 (k, (K₂.encaps (K₂.keygen s.2.1).1 e₂).1, (K₂.encaps (K₂.keygen s.2.1).1 e₂).2,
      (K₂.keygen s.2.1).1)).isSome

/-- The post-challenge oracles of the game in the random oracle model, with the first half's
shared secret for the challenge's first ciphertext replaced by `k`. -/
noncomputable def postK (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cS : K₁.CT × K₂.CT)
    (k : K₁.SS) :
    QueryImpl ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec)
      (StateT (roSpec K₁ K₂ Key).QueryCache ProbComp) :=
  QueryImpl.add (romI K₁ K₂ Key) fun c =>
    if c = cS then pure none
    else if c.1 = cS.1 then
      some <$> (roSpec K₁ K₂ Key).randomOracle (k, K₂.decaps sk₂ c.2, c.2, pk₂)
    else some <$> (roSpec K₁ K₂ Key).randomOracle
      (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂)

omit [DecidableEq K₁.CT] in
/-- The reduction's first phase, run under the first half's oracles, is the game's (`preR`). -/
theorem mlPre_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) {α : Type}
    (oa : OracleComp (hybRO K₁ K₂ Key).IND_CCA_oracleSpec α)
    (s : (roSpec K₁ K₂ Key).QueryCache) :
    simulateQ (K₁.toScheme.IND_CCA_preChallengeImpl sk₁)
        ((simulateQ (mlPre K₁ K₂ Key sk₂ pk₂) oa).run s)
      = (simulateQ (preR K₁ K₂ Key sk₁ sk₂ pk₂) oa).run s := by
  refine simulateQ_StateT_compose _ _ _ (fun t s => ?_) oa s
  rcases t with t | c
  · exact simulateQ_pre_liftM _ _ _
  · change simulateQ (K₁.toScheme.IND_CCA_preChallengeImpl sk₁)
        ((query (spec := k1Spec K₁) (.inr c.1) : OracleComp (k1Spec K₁) (Option K₁.SS)) >>=
          onDec K₁ K₂ Key sk₂ pk₂ c s)
      = (some <$> (roSpec K₁ K₂ Key).randomOracle
          (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂)).run s
    erw [simulateQ_bind, simulateQ_spec_query]
    change (pure (some (K₁.decaps sk₁ c.1)) : ProbComp _) >>= _ = _
    rw [pure_bind]
    dsimp only [onDec]
    rw [simulateQ_pre_liftM, StateT.run_map]

/-- The reduction's second phase, run under the first half's oracles, is `postK` with its
challenge key. -/
theorem mlPost_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cS : K₁.CT × K₂.CT)
    (k : K₁.SS) {α : Type} (oa : OracleComp (hybRO K₁ K₂ Key).IND_CCA_oracleSpec α)
    (s : (roSpec K₁ K₂ Key).QueryCache) :
    simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ cS.1)
        ((simulateQ (mlPost K₁ K₂ Key sk₂ pk₂ cS k) oa).run s)
      = (simulateQ (postK K₁ K₂ Key sk₁ sk₂ pk₂ cS k) oa).run s := by
  refine simulateQ_StateT_compose _ _ _ (fun t s => ?_) oa s
  rcases t with t | c
  · exact simulateQ_post_liftM _ _ _ _
  · by_cases h : c = cS
    · change simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ cS.1)
          (if c = cS then (pure (none, s) : OracleComp (k1Spec K₁) _) else _)
        = StateT.run (if c = cS then
            (pure none : StateT (roSpec K₁ K₂ Key).QueryCache ProbComp (Option Key))
            else _) s
      simp only [h, ↓reduceIte]
      rfl
    · by_cases h₁ : c.1 = cS.1
      · change simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ cS.1)
            (if c = cS then (pure (none, s) : OracleComp (k1Spec K₁) _)
              else if c.1 = cS.1 then onDec K₁ K₂ Key sk₂ pk₂ c s (some k) else _)
          = StateT.run (if c = cS then
              (pure none : StateT (roSpec K₁ K₂ Key).QueryCache ProbComp (Option Key))
              else if c.1 = cS.1 then
              some <$> (roSpec K₁ K₂ Key).randomOracle (k, K₂.decaps sk₂ c.2, c.2, pk₂)
              else _) s
        simp only [h, h₁, ↓reduceIte]
        dsimp only [onDec]
        rw [simulateQ_post_liftM, StateT.run_map]
      · change simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ cS.1)
            (if c = cS then (pure (none, s) : OracleComp (k1Spec K₁) _)
              else if c.1 = cS.1 then onDec K₁ K₂ Key sk₂ pk₂ c s (some k)
              else (query (spec := k1Spec K₁) (.inr c.1) : OracleComp (k1Spec K₁) (Option K₁.SS))
                >>= onDec K₁ K₂ Key sk₂ pk₂ c s)
          = StateT.run (if c = cS then
              (pure none : StateT (roSpec K₁ K₂ Key).QueryCache ProbComp (Option Key))
              else if c.1 = cS.1 then
              some <$> (roSpec K₁ K₂ Key).randomOracle (k, K₂.decaps sk₂ c.2, c.2, pk₂) else
              some <$> (roSpec K₁ K₂ Key).randomOracle
                (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂)) s
        simp only [h, h₁, ↓reduceIte]
        erw [simulateQ_bind, simulateQ_spec_query]
        change (if c.1 = cS.1 then (pure none : ProbComp _) else pure (some (K₁.decaps sk₁ c.1)))
          >>= _ = _
        rw [ite_eq_right h₁, pure_bind]
        dsimp only [onDec]
        rw [simulateQ_post_liftM, StateT.run_map]

/-- With the first half's own decapsulation of the challenge's first ciphertext, `postK` is the
game's post-challenge oracle. -/
theorem postK_real (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cS : K₁.CT × K₂.CT) :
    postK K₁ K₂ Key sk₁ sk₂ pk₂ cS (K₁.decaps sk₁ cS.1) = postR K₁ K₂ Key sk₁ sk₂ pk₂ cS := by
  funext t
  rcases t with t | c
  · rfl
  · change (if c = cS then
        (pure none : StateT (roSpec K₁ K₂ Key).QueryCache ProbComp (Option Key))
        else if c.1 = cS.1 then _ else _) =
      (if c = cS then
        (pure none : StateT (roSpec K₁ K₂ Key).QueryCache ProbComp (Option Key)) else _)
    by_cases h : c = cS
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases h₁ : c.1 = cS.1
      · rw [ite_eq_left h₁, h₁]
      · rw [ite_eq_right h₁]

/-! ### The reduction's game -/

variable [SampleableType K₁.SS]

/-- The first half's IND-CCA game against `redFirst A`, with the hidden bit fixed, written out:
the key the reduction gets for the challenge's first ciphertext is its shared secret or a uniform
`u`. -/
noncomputable def mlExp (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (b : Bool) :
    ProbComp Bool := do
  let kc ← $ᵗ K₁.Coins
  let kc₂ ← $ᵗ K₂.Coins
  let z₁ ← (simulateQ (preR K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
    (A.preChallenge ((K₁.keygen kc).1, (K₂.keygen kc₂).1))).run ∅
  let e ← $ᵗ K₁.Coins
  let u ← $ᵗ K₁.SS
  let e₂ ← $ᵗ K₂.Coins
  let kR ← $ᵗ Key
  let k := if b then (K₁.encaps (K₁.keygen kc).1 e).1 else u
  let z ← (simulateQ (postK K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1
      (cSt K₁ K₂ kc e kc₂ e₂) k)
    (A.postChallenge z₁.1 (cSt K₁ K₂ kc e kc₂ e₂) kR)).run z₁.2
  return (z.2 (k, (K₂.encaps (K₂.keygen kc₂).1 e₂).1, (K₂.encaps (K₂.keygen kc₂).1 e₂).2,
    (K₂.keygen kc₂).1)).isSome

omit [SampleableType K₁.SS] in
theorem redPre_run (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (pk₁ : K₁.PK) (sk₁ : K₁.SK) :
    simulateQ (K₁.toScheme.IND_CCA_preChallengeImpl sk₁) ((redFirst K₁ K₂ Key A).preChallenge pk₁)
      = do
        let kc₂ ← $ᵗ K₂.Coins
        let z ← (simulateQ (preR K₁ K₂ Key sk₁ (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
          (A.preChallenge (pk₁, (K₂.keygen kc₂).1))).run ∅
        return (z.1, kc₂, z.2) := by
  change simulateQ _ ((liftM ($ᵗ K₂.Coins) : OracleComp (k1Spec K₁) K₂.Coins) >>= fun kc₂ =>
    (simulateQ (mlPre K₁ K₂ Key (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
      (A.preChallenge (pk₁, (K₂.keygen kc₂).1))).run ∅ >>= fun z =>
      pure (z.1, kc₂, z.2)) = _
  erw [simulateQ_bind, simulateQ_pre_liftM]
  refine bind_congr fun kc₂ => ?_
  erw [simulateQ_bind, mlPre_compose]
  refine bind_congr fun z => ?_
  exact simulateQ_pure _ _

omit [SampleableType K₁.SS] in
theorem redPost_run (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (sk₁ : K₁.SK)
    (st : (redFirst K₁ K₂ Key A).State) (c₁ : K₁.CT) (k : K₁.SS) :
    simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ c₁)
        ((redFirst K₁ K₂ Key A).postChallenge st c₁ k)
      = do
        let e₂ ← $ᵗ K₂.Coins
        let kR ← $ᵗ Key
        let z ← (simulateQ (postK K₁ K₂ Key sk₁ (K₂.keygen st.2.1).2 (K₂.keygen st.2.1).1
            (c₁, (K₂.encaps (K₂.keygen st.2.1).1 e₂).2) k)
          (A.postChallenge st.1 (c₁, (K₂.encaps (K₂.keygen st.2.1).1 e₂).2) kR)).run st.2.2
        return (z.2 (k, (K₂.encaps (K₂.keygen st.2.1).1 e₂).1,
          (K₂.encaps (K₂.keygen st.2.1).1 e₂).2, (K₂.keygen st.2.1).1)).isSome := by
  change simulateQ _ ((liftM ($ᵗ K₂.Coins) : OracleComp (k1Spec K₁) K₂.Coins) >>= fun e₂ =>
    (liftM ($ᵗ Key) : OracleComp (k1Spec K₁) Key) >>= fun kR =>
    (simulateQ (mlPost K₁ K₂ Key (K₂.keygen st.2.1).2 (K₂.keygen st.2.1).1
        (c₁, (K₂.encaps (K₂.keygen st.2.1).1 e₂).2) k)
      (A.postChallenge st.1 (c₁, (K₂.encaps (K₂.keygen st.2.1).1 e₂).2) kR)).run st.2.2 >>= fun z =>
      pure (z.2 (k, (K₂.encaps (K₂.keygen st.2.1).1 e₂).1,
        (K₂.encaps (K₂.keygen st.2.1).1 e₂).2, (K₂.keygen st.2.1).1)).isSome) = _
  erw [simulateQ_bind, simulateQ_post_liftM]
  refine bind_congr fun e₂ => ?_
  erw [simulateQ_bind, simulateQ_post_liftM]
  refine bind_congr fun kR => ?_
  erw [simulateQ_bind, mlPost_compose K₁ K₂ Key sk₁ (K₂.keygen st.2.1).2 (K₂.keygen st.2.1).1
    (c₁, (K₂.encaps (K₂.keygen st.2.1).1 e₂).2) k]
  refine bind_congr fun z => ?_
  exact simulateQ_pure _ _

theorem indccaExp_ml (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (b : Bool) :
    indccaExp K₁.toScheme (redFirst K₁ K₂ Key A) b = mlExp K₁ K₂ Key A b := by
  unfold indccaExp
  simp only [redPre_run, redPost_run]
  simp only [mlExp, KEM.toScheme, bind_assoc, pure_bind]
  refine bind_congr fun kc => ?_
  erw [bind_assoc]
  refine bind_congr fun kc₂ => ?_
  erw [bind_assoc]
  refine bind_congr fun z₁ => ?_
  erw [pure_bind]

theorem mlExp_true (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    mlExp K₁ K₂ Key A true = do
      let kc ← $ᵗ K₁.Coins
      let kc₂ ← $ᵗ K₂.Coins
      let z₁ ← (simulateQ (preR K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
        (A.preChallenge ((K₁.keygen kc).1, (K₂.keygen kc₂).1))).run ∅
      let e ← $ᵗ K₁.Coins
      let _ ← $ᵗ K₁.SS
      let e₂ ← $ᵗ K₂.Coins
      let kR ← $ᵗ Key
      let z ← (simulateQ (postK K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1
          (cSt K₁ K₂ kc e kc₂ e₂) (K₁.encaps (K₁.keygen kc).1 e).1)
        (A.postChallenge z₁.1 (cSt K₁ K₂ kc e kc₂ e₂) kR)).run z₁.2
      return (z.2 ((K₁.encaps (K₁.keygen kc).1 e).1, (K₂.encaps (K₂.keygen kc₂).1 e₂).1,
        (K₂.encaps (K₂.keygen kc₂).1 e₂).2, (K₂.keygen kc₂).1)).isSome := rfl

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT]
  [DecidableEq K₂.PK] [SampleableType Key] [SampleableType K₁.SS] in
/-- Additive bounds on the continuations of a common computation, at its possible outputs, give
the same bound on the composed events. -/
theorem prEvent_bind_le_add_of_support {α : Type} (mx : ProbComp α) (f g h : α → ProbComp Prop)
    (hfg : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a) + prEvent (h a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + prEvent (mx >>= h) :=
  evalDist_bind_apply_le_add_of_support mx f g h (measurableSet_singleton True) hfg

/-- **The real world, with the correctness error.** With the first half's own shared secret as the
challenge key, the reduction's game is the middle game except when the first half's correctness
fails at the game's coins: the reduction answers queries that reuse `c₁*` with the encapsulated
secret, the game with the decapsulation of `c₁*`. Those queries all read this one value, so the
correctness error enters once. -/
theorem ml_real_le (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    Pr{let w ← midRun K₁ K₂ Key A}[w.2 ≠ none]
      ≤ Pr{let b ← mlExp K₁ K₂ Key A true}[b = true] + K₁.corrErr := by
  have hbad : prEvent (do
      let kc ← $ᵗ K₁.Coins
      let kc₂ ← $ᵗ K₂.Coins
      let z₁ ← (simulateQ (preR K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
        (A.preChallenge ((K₁.keygen kc).1, (K₂.keygen kc₂).1))).run ∅
      let e ← $ᵗ K₁.Coins
      pure (K₁.decaps (K₁.keygen kc).2 (K₁.encaps (K₁.keygen kc).1 e).2
        ≠ (K₁.encaps (K₁.keygen kc).1 e).1)) = K₁.corrErr := by
    unfold KEM.corrErr
    refine prEvent_bind_congr_of_support _ _ _ fun kc _ => ?_
    refine (prEvent_bind_congr_of_support _ _ (fun _ => (fun e =>
        K₁.decaps (K₁.keygen kc).2 (K₁.encaps (K₁.keygen kc).1 e).2
          ≠ (K₁.encaps (K₁.keygen kc).1 e).1) <$> ($ᵗ K₁.Coins)) fun kc₂ _ => ?_).trans
      (OracleComp.prEvent_bind_const _ _)
    rw [OracleComp.prEvent_bind_const, map_eq_bind_pure_comp]
    rfl
  rw [mlExp_true]
  simp only [midRun, map_bind, bind_pure_comp, Functor.map_map]
  rw [← hbad]
  refine prEvent_bind_le_add_of_support _ _ _ _ fun kc _ => ?_
  refine prEvent_bind_le_add_of_support _ _ _ _ fun kc₂ _ => ?_
  rw [preRun, pre_compose]
  refine prEvent_bind_le_add_of_support _ _ _ _ fun z₁ _ => ?_
  refine prEvent_bind_le_add_of_support _ _ _ _ fun e _ => ?_
  by_cases hb : K₁.decaps (K₁.keygen kc).2 (K₁.encaps (K₁.keygen kc).1 e).2
      = (K₁.encaps (K₁.keygen kc).1 e).1
  · refine le_trans (le_of_eq ?_) le_self_add
    rw [OracleComp.prEvent_bind_const]
    refine prEvent_bind_congr_of_support _ _ _ fun e₂ _ => ?_
    refine prEvent_bind_congr_of_support _ _ _ fun kR _ => ?_
    have hk : K₁.decaps (K₁.keygen kc).2 (cSt K₁ K₂ kc e kc₂ e₂).1
        = (K₁.encaps (K₁.keygen kc).1 e).1 := hb
    rw [postP, post_compose, ← postK_real, hk]
    simp only [Option.ne_none_iff_isSome, tSt]
  · refine le_trans (prEvent_le_one _) (le_trans (le_of_eq ?_) le_add_self)
    simp [hb]

/-! ### The random world: the challenge key as a hidden seed -/

/-- The uniform challenge key `u` as a hidden seed: a combiner input whose first component is `u`
is a derivation, read at the rest of the input. -/
def seedEnc : SecretEncoding (roSpec K₁ K₂ Key) K₁.SS (K₂.SS × K₂.CT × K₂.PK) Key where
  enc u p := (u, p)
  range_eq _ _ := rfl
  injective _ _ _ h := (Prod.ext_iff.1 h).2

/-- The random oracle with derivations under a hidden seed (VCVio's `withDerivations`). -/
abbrev wdSpec := (roSpec K₁ K₂ Key).withDerivations (K₂.SS × K₂.CT × K₂.PK) Key

/-- The first phase's oracles in the derivation world: the random oracle is the public oracle,
and a decapsulation query asks it at the combiner input. -/
noncomputable def hsPre (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) :
    QueryImpl ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec) (OracleComp (wdSpec K₁ K₂ Key)) :=
  QueryImpl.add (fun t => (query (spec := wdSpec K₁ K₂ Key) (.inl t) :
      OracleComp (wdSpec K₁ K₂ Key) _))
    fun c => some <$> (query (spec := wdSpec K₁ K₂ Key)
      (.inl (.inr (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂))) :
        OracleComp (wdSpec K₁ K₂ Key) Key)

/-- The second phase's oracles in the derivation world: a query that reuses the challenge's first
ciphertext is a derivation query, at the rest of its combiner input. -/
noncomputable def hsPost (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cS : K₁.CT × K₂.CT) :
    QueryImpl ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec) (OracleComp (wdSpec K₁ K₂ Key)) :=
  QueryImpl.add (fun t => (query (spec := wdSpec K₁ K₂ Key) (.inl t) :
      OracleComp (wdSpec K₁ K₂ Key) _))
    fun c => if c = cS then pure none
      else if c.1 = cS.1 then some <$> (query (spec := wdSpec K₁ K₂ Key)
        (.inr (K₂.decaps sk₂ c.2, c.2, pk₂)) : OracleComp (wdSpec K₁ K₂ Key) Key)
      else some <$> (query (spec := wdSpec K₁ K₂ Key)
        (.inl (.inr (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂))) :
          OracleComp (wdSpec K₁ K₂ Key) Key)

/-- The random world as one program in the derivation world. It returns the rest of the
challenge's combiner input, `(ss₂*, c₂*, pk₂)`. -/
noncomputable def hsGame (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    OracleComp (wdSpec K₁ K₂ Key) (K₂.SS × K₂.CT × K₂.PK) := do
  let kc ← (liftM ($ᵗ K₁.Coins) : OracleComp (wdSpec K₁ K₂ Key) K₁.Coins)
  let kc₂ ← (liftM ($ᵗ K₂.Coins) : OracleComp (wdSpec K₁ K₂ Key) K₂.Coins)
  let st ← simulateQ (hsPre K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
    (A.preChallenge ((K₁.keygen kc).1, (K₂.keygen kc₂).1))
  let e ← (liftM ($ᵗ K₁.Coins) : OracleComp (wdSpec K₁ K₂ Key) K₁.Coins)
  let e₂ ← (liftM ($ᵗ K₂.Coins) : OracleComp (wdSpec K₁ K₂ Key) K₂.Coins)
  let kR ← (liftM ($ᵗ Key) : OracleComp (wdSpec K₁ K₂ Key) Key)
  let _ ← simulateQ (hsPost K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1
      (cSt K₁ K₂ kc e kc₂ e₂))
    (A.postChallenge st (cSt K₁ K₂ kc e kc₂ e₂) kR)
  return ((K₂.encaps (K₂.keygen kc₂).1 e₂).1, (K₂.encaps (K₂.keygen kc₂).1 e₂).2,
    (K₂.keygen kc₂).1)

omit [DecidableEq K₁.CT] [SampleableType K₁.SS] in
theorem hsPre_real (u : K₁.SS) (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) {α : Type}
    (oa : OracleComp (hybRO K₁ K₂ Key).IND_CCA_oracleSpec α) :
    simulateQ ((seedEnc K₁ K₂ Key).realImpl u) (simulateQ (hsPre K₁ K₂ Key sk₁ sk₂ pk₂) oa)
      = simulateQ (preR K₁ K₂ Key sk₁ sk₂ pk₂) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | c)
  · dsimp only [hsPre, preR, QueryImpl.add]
    erw [simulateQ_spec_query]
    exact simulateQ_spec_query _ _
  · dsimp only [hsPre, preR, QueryImpl.add]
    erw [simulateQ_map, simulateQ_spec_query]
    exact congrArg (some <$> ·) (simulateQ_spec_query _ _)

omit [SampleableType K₁.SS] in
theorem hsPost_real (u : K₁.SS) (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cS : K₁.CT × K₂.CT)
    {α : Type} (oa : OracleComp (hybRO K₁ K₂ Key).IND_CCA_oracleSpec α) :
    simulateQ ((seedEnc K₁ K₂ Key).realImpl u) (simulateQ (hsPost K₁ K₂ Key sk₁ sk₂ pk₂ cS) oa)
      = simulateQ (postK K₁ K₂ Key sk₁ sk₂ pk₂ cS u) oa := by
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

omit [SampleableType K₁.Coins] [SampleableType K₂.Coins] [DecidableEq K₁.CT]
  [SampleableType K₁.SS] in
theorem real_liftM (u : K₁.SS) {α : Type} (oa : ProbComp α)
    (s : (roSpec K₁ K₂ Key).QueryCache) :
    (simulateQ ((seedEnc K₁ K₂ Key).realImpl u)
        (liftM oa : OracleComp (wdSpec K₁ K₂ Key) α)).run s = (·, s) <$> oa := by
  rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose,
    SecretEncoding.simulateQ_deriveImpl_liftM, OracleSpec.simulateQ_romImpl_liftM_run]

omit [SampleableType K₁.SS] in
theorem hs_run (u : K₁.SS) (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    (simulateQ ((seedEnc K₁ K₂ Key).realImpl u) (hsGame K₁ K₂ Key A)).run ∅ = do
      let kc ← $ᵗ K₁.Coins
      let kc₂ ← $ᵗ K₂.Coins
      let z₁ ← (simulateQ (preR K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
        (A.preChallenge ((K₁.keygen kc).1, (K₂.keygen kc₂).1))).run ∅
      let e ← $ᵗ K₁.Coins
      let e₂ ← $ᵗ K₂.Coins
      let kR ← $ᵗ Key
      let z ← (simulateQ (postK K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1
          (cSt K₁ K₂ kc e kc₂ e₂) u)
        (A.postChallenge z₁.1 (cSt K₁ K₂ kc e kc₂ e₂) kR)).run z₁.2
      return (((K₂.encaps (K₂.keygen kc₂).1 e₂).1, (K₂.encaps (K₂.keygen kc₂).1 e₂).2,
        (K₂.keygen kc₂).1), z.2) := by
  simp only [hsGame, simulateQ_bind, StateT.run_bind, real_liftM, simulateQ_pure, StateT.run_pure,
    bind_map_left]
  refine bind_congr fun kc => bind_congr fun kc₂ => ?_
  rw [hsPre_real]
  refine bind_congr fun z₁ => bind_congr fun e => bind_congr fun e₂ => bind_congr fun kR => ?_
  rw [hsPost_real]

theorem mlExp_false (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    mlExp K₁ K₂ Key A false = do
      let kc ← $ᵗ K₁.Coins
      let kc₂ ← $ᵗ K₂.Coins
      let z₁ ← (simulateQ (preR K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
        (A.preChallenge ((K₁.keygen kc).1, (K₂.keygen kc₂).1))).run ∅
      let e ← $ᵗ K₁.Coins
      let u ← $ᵗ K₁.SS
      let e₂ ← $ᵗ K₂.Coins
      let kR ← $ᵗ Key
      let z ← (simulateQ (postK K₁ K₂ Key (K₁.keygen kc).2 (K₂.keygen kc₂).2 (K₂.keygen kc₂).1
          (cSt K₁ K₂ kc e kc₂ e₂) u)
        (A.postChallenge z₁.1 (cSt K₁ K₂ kc e kc₂ e₂) kR)).run z₁.2
      return (z.2 (u, (K₂.encaps (K₂.keygen kc₂).1 e₂).1, (K₂.encaps (K₂.keygen kc₂).1 e₂).2,
        (K₂.keygen kc₂).1)).isSome := rfl

/-- The guessing term: the probability that the reduction outputs `true` when its challenge key
is uniform, that is, that the challenge's combiner input with a uniform first component is in
the table when the adversary stops. -/
noncomputable def mlHit (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) : ℝ≥0∞ :=
  Pr{let b ← mlExp K₁ K₂ Key A false}[b = true]

/-- The random world is the real game of VCVio's hidden-seed lemma, with the uniform challenge key
drawn first. -/
theorem ml_rand_eq (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    Pr{let b ← mlExp K₁ K₂ Key A false}[b = true]
      = Pr{
          let u ← $ᵗ K₁.SS
          let z ← (simulateQ ((seedEnc K₁ K₂ Key).realImpl u) (hsGame K₁ K₂ Key A)).run ∅}[
          (z.2 ((seedEnc K₁ K₂ Key).enc u z.1)).isSome = true] := by
  rw [mlExp_false]
  simp only [hs_run, map_bind, bind_pure_comp, Functor.map_map]
  refine ((prEvent_bind_congr_of_support _ _ _ fun kc _ =>
    (prEvent_bind_congr_of_support _ _ _ fun kc₂ _ =>
      (prEvent_bind_congr_of_support _ _ _ fun z₁ _ =>
        prEvent_bind_bind_swap_of_uniform _ _ _).trans
      (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
    (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
    (prEvent_bind_bind_swap_of_uniform _ _ _)).trans rfl

/-! ### The query budget -/

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT]
  [DecidableEq K₂.PK] [SampleableType Key] [SampleableType K₁.SS] in
theorem hsPre_step (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK)
    (t : ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec).Domain) :
    IsQueryBoundP (hsPre K₁ K₂ Key sk₁ sk₂ pk₂ t) (fun t => XWingROM.pubQ t = true)
      (if XWingROM.counted t then 1 else 0) := by
  rcases t with (n | pt) | c
  · change IsQueryBoundP (liftM ((wdSpec K₁ K₂ Key).query (.inl (.inl n))) :
      OracleComp (wdSpec K₁ K₂ Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.pubQ] at h
  · change IsQueryBoundP (liftM ((wdSpec K₁ K₂ Key).query (.inl (.inr pt))) :
      OracleComp (wdSpec K₁ K₂ Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [XWingROM.counted]
  · change IsQueryBoundP (some <$> (liftM ((wdSpec K₁ K₂ Key).query
      (.inl (.inr (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂)))) :
      OracleComp (wdSpec K₁ K₂ Key) _)) _ _
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [XWingROM.counted]

omit [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.PK] [SampleableType Key]
  [SampleableType K₁.SS] in
theorem hsPost_step (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cS : K₁.CT × K₂.CT)
    (t : ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec).Domain) :
    IsQueryBoundP (hsPost K₁ K₂ Key sk₁ sk₂ pk₂ cS t) (fun t => XWingROM.pubQ t = true)
      (if XWingROM.counted t then 1 else 0) := by
  rcases t with (n | pt) | c
  · change IsQueryBoundP (liftM ((wdSpec K₁ K₂ Key).query (.inl (.inl n))) :
      OracleComp (wdSpec K₁ K₂ Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.pubQ] at h
  · change IsQueryBoundP (liftM ((wdSpec K₁ K₂ Key).query (.inl (.inr pt))) :
      OracleComp (wdSpec K₁ K₂ Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [XWingROM.counted]
  · simp only [XWingROM.counted, ↓reduceIte]
    change IsQueryBoundP (if c = cS then pure none
      else if c.1 = cS.1 then some <$> (liftM ((wdSpec K₁ K₂ Key).query
        (.inr (K₂.decaps sk₂ c.2, c.2, pk₂))) : OracleComp (wdSpec K₁ K₂ Key) _)
      else some <$> (liftM ((wdSpec K₁ K₂ Key).query
        (.inl (.inr (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂)))) :
          OracleComp (wdSpec K₁ K₂ Key) _)) _ _
    split_ifs
    · exact isQueryBoundP_pure _ _ _
    · rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.pubQ] at h
    · rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

omit [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.PK] [SampleableType K₁.SS] in
/-- If the adversary's phases make at most `q₁` and `q₂` queries to the random oracle and to
decapsulation, the random world asks the public oracle at most `q₁ + q₂` times. -/
theorem hsGame_bound (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => XWingROM.counted t = true) q₁)
    (hpost : ∀ st c k,
      IsQueryBoundP (A.postChallenge st c k) (fun t => XWingROM.counted t = true) q₂) :
    IsQueryBoundP (hsGame K₁ K₂ Key A) (fun t => XWingROM.pubQ t = true) (q₁ + q₂) := by
  have hl : ∀ {β : Type} (m : ProbComp β), IsQueryBoundP
      (liftM m : OracleComp (wdSpec K₁ K₂ Key) β) (fun t => XWingROM.pubQ t = true) 0 :=
    fun m => isQueryBoundP_liftM_withDerivations (fun n => by simp [XWingROM.pubQ]) m
  have hsim : ∀ {β : Type} (impl : QueryImpl ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec)
      (OracleComp (wdSpec K₁ K₂ Key)))
      (_ : ∀ t, IsQueryBoundP (impl t) (fun t => XWingROM.pubQ t = true)
        (if XWingROM.counted t then 1 else 0))
      (oa : OracleComp (hybRO K₁ K₂ Key).IND_CCA_oracleSpec β) (n : ℕ)
      (_ : IsQueryBoundP oa (fun t => XWingROM.counted t = true) n),
      IsQueryBoundP (simulateQ impl oa) (fun t => XWingROM.pubQ t = true) n := by
    intro β impl himpl oa n hn
    have := hn.simulateQ_of_step_le (cost := 1) (fun t ht => by simpa [ht] using himpl t)
      (fun t ht => by simpa [ht] using himpl t)
    simpa using this
  refine (isQueryBoundP_bind (hl _) fun kc _ => isQueryBoundP_bind (hl _) fun kc₂ _ =>
    isQueryBoundP_bind (hsim _ (hsPre_step K₁ K₂ Key _ _ _) _ q₁ (hpre _)) fun st _ =>
    isQueryBoundP_bind (hl _) fun e _ => isQueryBoundP_bind (hl _) fun e₂ _ =>
    isQueryBoundP_bind (hl _) fun kR _ =>
    isQueryBoundP_bind (hsim _ (hsPost_step K₁ K₂ Key _ _ _ _) _ q₂ (hpost _ _ _)) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by omega)

/-! ### The ideal game never holds the challenge point -/

omit [SampleableType K₁.Coins] [SampleableType K₂.Coins] [DecidableEq K₁.CT]
  [SampleableType K₁.SS] in
/-- In VCVio's ideal game, a program that makes no derivation query at a `Q`-point leaves the
derivation table empty at every `Q`-point where it was empty. -/
theorem ideal_none (Q : K₂.SS × K₂.CT × K₂.PK → Bool) {α : Type}
    (oa : OracleComp (wdSpec K₁ K₂ Key) α)
    (h : IsQueryBoundP oa (fun t => XWingROM.derivQ Q t = true) 0)
    (st : SecretEncoding.SplitCache (roSpec K₁ K₂ Key) (K₂.SS × K₂.CT × K₂.PK) Key)
    (hst : ∀ p, Q p = true → st.2 p = none)
    (z : α × SecretEncoding.SplitCache (roSpec K₁ K₂ Key) (K₂.SS × K₂.CT × K₂.PK) Key)
    (hz : z ∈ support ((simulateQ (SecretEncoding.idealImpl (roSpec K₁ K₂ Key)
      (K₂.SS × K₂.CT × K₂.PK) Key) oa).run st)) :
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
    have ht : ¬ XWingROM.derivQ Q t = true := by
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
        exact ht (by simp [XWingROM.derivQ, hp])

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT]
  [DecidableEq K₂.PK] [SampleableType Key] [SampleableType K₁.SS] in
theorem hsPre_noDeriv (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK)
    (t : ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec).Domain) :
    IsQueryBoundP (hsPre K₁ K₂ Key sk₁ sk₂ pk₂ t)
      (fun t => XWingROM.derivQ (fun _ => true) t = true) 0 := by
  rcases t with (n | pt) | c
  · change IsQueryBoundP (liftM ((wdSpec K₁ K₂ Key).query (.inl (.inl n))) :
      OracleComp (wdSpec K₁ K₂ Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.derivQ] at h
  · change IsQueryBoundP (liftM ((wdSpec K₁ K₂ Key).query (.inl (.inr pt))) :
      OracleComp (wdSpec K₁ K₂ Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.derivQ] at h
  · change IsQueryBoundP (some <$> (liftM ((wdSpec K₁ K₂ Key).query
      (.inl (.inr (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂)))) :
      OracleComp (wdSpec K₁ K₂ Key) _)) _ _
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.derivQ] at h

omit [DecidableEq K₁.SS] [SampleableType Key] [SampleableType K₁.SS] in
/-- After the challenge, the only derivation queries are at `(D₂ c₂, c₂, pk₂)` with `c₂ ≠ c₂*`,
so never at a point whose middle component is `c₂*`. -/
theorem hsPost_noDeriv (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cS : K₁.CT × K₂.CT)
    (pS : K₂.SS × K₂.CT × K₂.PK) (hpS : pS.2.1 = cS.2)
    (t : ((hybRO K₁ K₂ Key).IND_CCA_oracleSpec).Domain) :
    IsQueryBoundP (hsPost K₁ K₂ Key sk₁ sk₂ pk₂ cS t)
      (fun t => XWingROM.derivQ (fun p => decide (p = pS)) t = true) 0 := by
  rcases t with (n | pt) | c
  · change IsQueryBoundP (liftM ((wdSpec K₁ K₂ Key).query (.inl (.inl n))) :
      OracleComp (wdSpec K₁ K₂ Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.derivQ] at h
  · change IsQueryBoundP (liftM ((wdSpec K₁ K₂ Key).query (.inl (.inr pt))) :
      OracleComp (wdSpec K₁ K₂ Key) _) _ _
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.derivQ] at h
  · change IsQueryBoundP (if c = cS then pure none
      else if c.1 = cS.1 then some <$> (liftM ((wdSpec K₁ K₂ Key).query
        (.inr (K₂.decaps sk₂ c.2, c.2, pk₂))) : OracleComp (wdSpec K₁ K₂ Key) _)
      else some <$> (liftM ((wdSpec K₁ K₂ Key).query
        (.inl (.inr (K₁.decaps sk₁ c.1, K₂.decaps sk₂ c.2, c.2, pk₂)))) :
          OracleComp (wdSpec K₁ K₂ Key) _)) _ _
    split_ifs with h h₁
    · exact isQueryBoundP_pure _ _ _
    · rw [isQueryBoundP_map_iff]
      refine (isQueryBoundP_query_iff _ _ _).2 fun hq => ?_
      simp only [XWingROM.derivQ, decide_eq_true_eq] at hq
      exact absurd (Prod.ext h₁ ((congrArg (fun p => p.2.1) hq).trans hpS)) h
    · rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [XWingROM.derivQ] at h

omit [SampleableType K₁.SS] in
/-- In the ideal game, the derivation table never holds the rest of the challenge's combiner
input `(ss₂*, c₂*, pk₂)`, which `hsGame` returns. -/
theorem hs_ideal (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary)
    (z : (K₂.SS × K₂.CT × K₂.PK) ×
      SecretEncoding.SplitCache (roSpec K₁ K₂ Key) (K₂.SS × K₂.CT × K₂.PK) Key)
    (hz : z ∈ support ((simulateQ (SecretEncoding.idealImpl (roSpec K₁ K₂ Key)
      (K₂.SS × K₂.CT × K₂.PK) Key) (hsGame K₁ K₂ Key A)).run (∅, ∅))) :
    z.2.2 z.1 = none := by
  simp only [hsGame, simulateQ_bind, StateT.run_bind, SecretEncoding.run_simulateQ_idealImpl_liftM,
    simulateQ_pure, StateT.run_pure, bind_map_left, support_bind, Set.mem_iUnion, support_pure,
    Set.mem_singleton_iff, exists_prop] at hz
  obtain ⟨kc, -, kc₂, -, z₁, hz₁, e, -, e₂, -, kR, -, z₂, hz₂, rfl⟩ := hz
  have h₁ := ideal_none K₁ K₂ Key (fun _ => true) _
    ((XWingROM.isQueryBoundP_false _).simulateQ_of_step_le (cost := 0) (fun _ h => h.elim)
      fun t _ => hsPre_noDeriv K₁ K₂ Key _ _ _ t) _ (fun _ _ => rfl) _ hz₁
  have h₂ := ideal_none K₁ K₂ Key (fun p => decide (p = ((K₂.encaps (K₂.keygen kc₂).1 e₂).1,
      (K₂.encaps (K₂.keygen kc₂).1 e₂).2, (K₂.keygen kc₂).1))) _
    ((XWingROM.isQueryBoundP_false _).simulateQ_of_step_le (cost := 0) (fun _ h => h.elim)
      fun t _ => hsPost_noDeriv K₁ K₂ Key _ _ _ _ _ rfl t) z₁.2 (fun p _ => h₁ p rfl) _ hz₂
  exact h₂ _ (decide_eq_true rfl)

/-- **The random world.** With a uniform challenge key, the reduction outputs `true` with
probability at most `(q₁ + q₂) / |SS₁|`, by VCVio's hidden-seed lemma. -/
theorem ml_rand_le [Fintype K₁.SS] (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => XWingROM.counted t = true) q₁)
    (hpost : ∀ st c k,
      IsQueryBoundP (A.postChallenge st c k) (fun t => XWingROM.counted t = true) q₂) :
    Pr{let b ← mlExp K₁ K₂ Key A false}[b = true]
      ≤ (q₁ + q₂ : ℕ) * (Fintype.card K₁.SS : ℝ≥0∞)⁻¹ := by
  rw [ml_rand_eq]
  have hε : ∀ t : K₁.SS × K₂.SS × K₂.CT × K₂.PK,
      Pr{let u ← $ᵗ K₁.SS}[t ∈ Set.range ((seedEnc K₁ K₂ Key).enc u)]
        ≤ (Fintype.card K₁.SS : ℝ≥0∞)⁻¹ := by
    intro t
    refine le_of_eq_of_le (prEvent_congr _ _ (fun u => u ∈ [t.1]) fun u => ?_)
      ((SampleableType.prEvent_uniformSample_mem_le [t.1]).trans_eq (by simp))
    constructor
    · rintro ⟨p, hp⟩
      exact List.mem_singleton.2 (congrArg Prod.fst hp)
    · intro hu
      exact ⟨t.2, Prod.ext (List.mem_singleton.1 hu) rfl⟩
  refine ((seedEnc K₁ K₂ Key).prEvent_realImpl_le_add_mul hε
    (p := fun t => XWingROM.pubQ t = true) (fun _ _ => rfl)
    (hsGame_bound K₁ K₂ Key A q₁ q₂ hpre hpost)
    (fun u z => (z.2 ((seedEnc K₁ K₂ Key).enc u z.1)).isSome = true)).trans
    (le_of_eq ((congrArg (· + _) ?_).trans (zero_add _)))
  let _ : MeasurableSpace K₁.SS := ⊤
  rw [prEvent_bind_bind_eq_lintegral_of_discrete]
  refine (lintegral_congr fun u => prEvent_eq_zero_of_forall_mem_support _ _
    fun z hz h => ?_).trans lintegral_zero
  dsimp only at h
  rw [SecretEncoding.merge_apply_enc, hs_ideal K₁ K₂ Key A z hz] at h
  simp at h

/-! ## The theorem -/

/-- **The hybrid is IND-CCA if its first half is, for any second half and a first half with a
correctness error, in the random oracle model.** For every IND-CCA adversary `A` against
`hybRO K₁ K₂ Key`,

    Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redFirst A) + mlHit A + K₁.corrErr.

No hypothesis on `K₁` or `K₂`. -/
theorem hyb_indcca_of_first (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    (hybRO K₁ K₂ Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ K₂ Key)) A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redFirst K₁ K₂ Key A)
        + mlHit K₁ K₂ Key A + K₁.corrErr := by
  rw [advantage_eq, indcca_advantage_eq, indccaExp_ml, indccaExp_ml, mlHit]
  refine (hop K₁ K₂ Key A).trans ((ml_real_le K₁ K₂ Key A).trans ?_)
  refine add_le_add ?_ le_rfl
  rw [add_comm]
  exact XWingROM.pr_le_add_boolDist _ _

/-- The guessing term is at most `(q₁ + q₂) / |SS₁|` for `q₁` and `q₂` queries to the random
oracle and to decapsulation in the adversary's two phases. -/
theorem mlHit_le [Fintype K₁.SS] (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => XWingROM.counted t = true) q₁)
    (hpost : ∀ st c k,
      IsQueryBoundP (A.postChallenge st c k) (fun t => XWingROM.counted t = true) q₂) :
    mlHit K₁ K₂ Key A ≤ (q₁ + q₂ : ℕ) / Fintype.card K₁.SS := by
  rw [div_eq_mul_inv]
  exact ml_rand_le K₁ K₂ Key A q₁ q₂ hpre hpost

/-- The theorem with the guessing term bounded:

    Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redFirst A) + (q₁ + q₂) / |SS₁| + K₁.corrErr. -/
theorem hyb_indcca_of_first_bound [Fintype K₁.SS] (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary)
    (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => XWingROM.counted t = true) q₁)
    (hpost : ∀ st c k,
      IsQueryBoundP (A.postChallenge st c k) (fun t => XWingROM.counted t = true) q₂) :
    (hybRO K₁ K₂ Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ K₂ Key)) A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redFirst K₁ K₂ Key A)
        + (q₁ + q₂ : ℕ) / Fintype.card K₁.SS + K₁.corrErr :=
  (hyb_indcca_of_first K₁ K₂ Key A).trans
    (add_le_add (add_le_add le_rfl (mlHit_le K₁ K₂ Key A q₁ q₂ hpre hpost)) le_rfl)

/-- The case of a perfectly correct first half: the correctness error is `0`. -/
theorem hyb_indcca_of_first_correct (hK₁ : K₁.Correct)
    (A : (hybRO K₁ K₂ Key).IND_CCA_Adversary) :
    (hybRO K₁ K₂ Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ K₂ Key)) A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redFirst K₁ K₂ Key A)
        + mlHit K₁ K₂ Key A := by
  simpa [KEM.corrErr_eq_zero K₁ hK₁] using hyb_indcca_of_first K₁ K₂ Key A

end First

/-! ## The instance at X-Wing's Diffie-Hellman half -/

section DH

variable (K₁ : KEM) [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS]
  (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [DecidableEq G] [SampleableType Key] in
/-- `xwingRO` is the hybrid at the Diffie-Hellman KEM. -/
theorem xwingRO_eq : XWingROM.xwingRO K₁ F g Key = hybRO K₁ (dhKEM F g) Key := rfl

variable [SampleableType K₁.SS]

/-- X-Wing's route from the first half, at `xwingRO`, with a first half that need not be
correct: `Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redFirst A) + mlHit A + K₁.corrErr`. -/
theorem xwing_indcca_of_mlkem_err (A : (XWingROM.xwingRO K₁ F g Key).IND_CCA_Adversary) :
    (XWingROM.xwingRO K₁ F g Key).IND_CCA_Advantage
        (ProbCompRuntime.rom (XWingROM.roSpec K₁ (G := G) Key)) A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redFirst K₁ (dhKEM F g) Key A)
        + mlHit K₁ (dhKEM F g) Key A + K₁.corrErr :=
  hyb_indcca_of_first K₁ (dhKEM F g) Key A

/-- At the Diffie-Hellman KEM, the reduction's game here is `XWingMLKEM.lean`'s, step for step. -/
theorem mlExp_dh (A : (XWingROM.xwingRO K₁ F g Key).IND_CCA_Adversary) (b : Bool) :
    mlExp K₁ (dhKEM F g) Key A b = XWingROM.mlExp K₁ F g Key A b := rfl

/-- `XWingROM.xwing_indcca_of_mlkem`'s statement, derived from `hyb_indcca_of_first`: at the
Diffie-Hellman KEM the reduction `redFirst` has `redMLKEM`'s advantage and the guessing term is
`XWingROM.mlHit`, and a perfectly correct first half has correctness error `0`. -/
theorem xwing_indcca_of_mlkem' (hK₁ : K₁.Correct)
    (A : (XWingROM.xwingRO K₁ F g Key).IND_CCA_Adversary) :
    (XWingROM.xwingRO K₁ F g Key).IND_CCA_Advantage
        (ProbCompRuntime.rom (XWingROM.roSpec K₁ (G := G) Key)) A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (XWingROM.redMLKEM K₁ F g Key A)
        + XWingROM.mlHit K₁ F g Key A := by
  have hadv : K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
        (redFirst K₁ (dhKEM F g) Key A)
      = K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
        (XWingROM.redMLKEM K₁ F g Key A) := by
    rw [indcca_advantage_eq, indcca_advantage_eq, indccaExp_ml, indccaExp_ml,
      XWingROM.indccaExp_ml, XWingROM.indccaExp_ml, mlExp_dh, mlExp_dh]
  have hhit : mlHit K₁ (dhKEM F g) Key A = XWingROM.mlHit K₁ F g Key A := by
    rw [mlHit, XWingROM.mlHit, mlExp_dh]
  simpa [hadv, hhit, KEM.corrErr_eq_zero K₁ hK₁] using xwing_indcca_of_mlkem_err K₁ F g Key A

end DH

end XWingErr

end PQSAP
