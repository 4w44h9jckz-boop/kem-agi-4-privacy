/-
Privacy/HybridINDCCA.lean -- a hybrid KEM in X-Wing's shape is IND-CCA if its first half is.

The hybrid (`hybridKEM`) runs two KEMs of the core model side by side. Its shared key is
`F ss₁ (ss₂, c₂, pk₂)`: a combiner keyed by the first half's shared secret, applied to the second
half's shared secret, ciphertext and public key. The first half's ciphertext is not an input.
This is X-Wing's shape, with ML-KEM-768 the first half, X25519 the second, and `F` its labelled
SHA3-256.

PROVED, in the standard model (no random oracle; VCVio's `IND_CCA_Advantage` under
`ProbCompRuntime.probComp`):

  `hybrid_indcca_of_first`: for every IND-CCA adversary `A` against the hybrid,

    Adv(A) ≤ Adv₁(redFirst true A) + prfAdvantage F (redPRF A) + Adv₁(redFirst false A),

  where `Adv₁` is the first half's IND-CCA advantage, and `redFirst true`, `redFirst false` and
  `redPRF` are reductions written out below as VCVio programs. The only hypothesis is the first
  half's perfect correctness (`K₁.Correct`).

The assumption on `F` is `prfAdvantage`: an adversary picks a point `x*`, then, with oracle
access to `F k` everywhere but at `x*`, cannot tell `F k x*` from a uniform key, for a uniform
`k`. A standard PRF assumption on `F` implies it. For X-Wing this is SHA3-256 as a PRF keyed by
ML-KEM-768's shared secret.

The proof is four exact hops (equalities of output distributions) and two triangle
inequalities:
  1. `hop_real`: the hybrid's real experiment is the first half's real experiment against
     `redFirst true`. The reduction generates the second half itself and answers decapsulation
     queries through its own oracle. A query that reuses the challenge's first ciphertext gets
     the challenge key, which is the first half's decapsulation of it by correctness.
  2. `hop_prf_real`: the first half's random experiment against `redFirst true`, where the
     reduction combines a uniform first-half secret, is the PRF reduction's real experiment.
  3. `hop_prf_rand`: the PRF reduction's random experiment is the first half's random experiment
     against `redFirst false`, which gives the adversary a uniform key.
  4. `hop_rand`: the first half's real experiment against `redFirst false` is the hybrid's
     random experiment.
The PRF's point is `x* = (ss₂*, c₂*, pk₂)`. A decapsulation query `(c₁*, c₂)` other than the
challenge has `c₂ ≠ c₂*`, so it asks the PRF oracle at a point other than `x*`. That is why the
second half's ciphertext is an input of `F`.

NOT PROVED HERE:
* The other direction, IND-CCA from the second half, does not hold for this shape without a
  condition on the first half. Since `c₁` is not an input of `F`, a first half in which two
  ciphertexts decapsulate to the same secret lets an adversary query `(c₁', c₂*)` and receive
  the challenge key. With the first half's ciphertext second-preimage resistance (C2PRI) it is
  proved in `HybridINDCCASecond.lean`, for a second half that is IND-CCA. X-Wing's X25519 is not
  IND-CCA on its own, and its side of X-Wing's proof, in the random oracle model, is proved in
  `XWingROM.lean`.
* ML-KEM is not perfectly correct: its decryption failure, about 2^-164 per encapsulation for
  ML-KEM-768, would add a term. `K₁.Correct` is the same hypothesis the rest of the package
  makes.
* X-Wing's suite (`xwingSuite` in `XWingSuite.lean`) is built on `hybridFn`, with its security
  in the random oracle model, where its IND-CCA field is `XWingROM.xwing_indcca_of_x25519`, from
  X25519. This theorem, the direction from ML-KEM-768 that holds against a quantum adversary,
  is about `hybridKEM`, whose combiner is a PRF keyed by the first half's secret, and does not
  reach that suite: the suite's combiner is a random oracle on X-Wing's combiner input.
-/
import VCVio.CryptoFoundations.KeyEncapMech
import Privacy.Suite

open OracleComp OracleSpec ENNReal MeasureTheory


namespace PQSAP

/-! ## VCVio's IND-CCA advantage as the distance between two fixed-bit experiments -/

section Experiments

variable {K PK SK C : Type} [DecidableEq C] [SampleableType K]

/-- VCVio's IND-CCA game for a KEM over `ProbComp`, with the hidden bit fixed to `b`: the
adversary gets the encapsulated key if `b` and a uniform key otherwise. -/
noncomputable def indccaExp (kem : KEMScheme ProbComp K PK SK C) (A : kem.IND_CCA_Adversary)
    (b : Bool) : ProbComp Bool := do
  let kp ← kem.keygen
  let st ← simulateQ (kem.IND_CCA_preChallengeImpl kp.2) (A.preChallenge kp.1)
  let e ← kem.encaps kp.1
  let kRand ← $ᵗ K
  simulateQ (kem.IND_CCA_postChallengeImpl kp.2 e.1)
    (A.postChallenge st e.1 (if b then e.2 else kRand))

/-- The IND-CCA game after its first phase, given the hidden bit. -/
noncomputable def indccaBody (kem : KEMScheme ProbComp K PK SK C) (A : kem.IND_CCA_Adversary)
    (pk : PK) (sk : SK) (st : A.State) (b : Bool) : ProbComp Bool := do
  let e ← kem.encaps pk
  let kRand ← $ᵗ K
  let b' ← simulateQ (kem.IND_CCA_postChallengeImpl sk e.1)
    (A.postChallenge st e.1 (if b then e.2 else kRand))
  return (b == b')

/-- VCVio's IND-CCA advantage (the Boolean bias of its single game, the bit drawn after the
first phase) is the distance between the two fixed-bit experiments. -/
theorem indcca_advantage_eq (kem : KEMScheme ProbComp K PK SK C) (A : kem.IND_CCA_Adversary) :
    kem.IND_CCA_Advantage ProbCompRuntime.probComp A
      = 𝒟[indccaExp kem A true].boolDist 𝒟[indccaExp kem A false] := by
  unfold KEMScheme.IND_CCA_Advantage
  rw [ProbCompRuntime.probComp_evalDist]
  have hgame : KEMScheme.IND_CCA_Game ProbCompRuntime.probComp A
      = kem.keygen >>= fun x => simulateQ (kem.IND_CCA_preChallengeImpl x.2) (A.preChallenge x.1)
          >>= fun st => $ᵗ Bool >>= fun b => indccaBody kem A x.1 x.2 st b := rfl
  have hswap : 𝒟[KEMScheme.IND_CCA_Game ProbCompRuntime.probComp A]
      = 𝒟[do
          let b ← $ᵗ Bool
          let z ← if b then indccaExp kem A true else indccaExp kem A false
          pure (b == z)] := by
    rw [hgame]
    calc _ = 𝒟[kem.keygen >>= fun x => $ᵗ Bool >>= fun b =>
              simulateQ (kem.IND_CCA_preChallengeImpl x.2) (A.preChallenge x.1)
                >>= fun st => indccaBody kem A x.1 x.2 st b] :=
          evalDist_bind_congr_of_support _ _ _ fun x _ => evalDist_bind_bind_swap_of_uniform _ _ _
      _ = 𝒟[$ᵗ Bool >>= fun b => kem.keygen >>= fun x =>
              simulateQ (kem.IND_CCA_preChallengeImpl x.2) (A.preChallenge x.1)
                >>= fun st => indccaBody kem A x.1 x.2 st b] :=
          evalDist_bind_bind_swap_of_uniform _ _ _
      _ = _ := by
          congr 1
          refine bind_congr fun b => ?_
          cases b <;> simp [indccaExp, indccaBody]
  rw [hswap]
  exact evalDist_boolBias_bind_coin ($ᵗ Bool) _ _ (by simp) (by simp)

/-- In the real experiment the uniform key is never used, so it can be left out. -/
theorem indccaExp_true (kem : KEMScheme ProbComp K PK SK C) (A : kem.IND_CCA_Adversary) :
    𝒟[indccaExp kem A true] = 𝒟[do
      let kp ← kem.keygen
      let st ← simulateQ (kem.IND_CCA_preChallengeImpl kp.2) (A.preChallenge kp.1)
      let e ← kem.encaps kp.1
      simulateQ (kem.IND_CCA_postChallengeImpl kp.2 e.1) (A.postChallenge st e.1 e.2)] := by
  unfold indccaExp
  refine evalDist_bind_congr_of_support _ _ _ fun kp _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
  simp

omit [DecidableEq C] [SampleableType K] in
/-- A uniform draw lifted into the adversary's oracles is itself under the game's
pre-challenge oracle. -/
theorem simulateQ_pre_liftM (kem : KEMScheme ProbComp K PK SK C) (sk : SK) {α : Type}
    (oa : ProbComp α) :
    simulateQ (kem.IND_CCA_preChallengeImpl sk)
        (liftM oa : OracleComp (unifSpec + (C →ₒ Option K)) α) = oa := by
  unfold KEMScheme.IND_CCA_preChallengeImpl KEMScheme.IND_CCA_oracleSpec
  rw [QueryImpl.add_eq_hAdd, QueryImpl.simulateQ_add_liftM_left]
  simp

omit [SampleableType K] in
/-- The same under the post-challenge oracle. -/
theorem simulateQ_post_liftM (kem : KEMScheme ProbComp K PK SK C) (sk : SK) (cStar : C) {α : Type}
    (oa : ProbComp α) :
    simulateQ (kem.IND_CCA_postChallengeImpl sk cStar)
        (liftM oa : OracleComp (unifSpec + (C →ₒ Option K)) α) = oa := by
  unfold KEMScheme.IND_CCA_postChallengeImpl KEMScheme.IND_CCA_oracleSpec
  rw [QueryImpl.add_eq_hAdd, QueryImpl.simulateQ_add_liftM_left]
  simp

end Experiments

/-! ## The hybrid, the pseudorandomness assumption and the reductions -/

/-- A one-point real-or-random adversary against a keyed function `f : Kf → X → Key`: it
chooses a point `x*` without seeing the key, then gets `f k x*` or a uniform value, with an
oracle for `f k` at every other point, and guesses which. -/
structure PRFAdversary (Kf X Key : Type) where
  State : Type
  choose : ProbComp (State × X)
  guess : State → Key → OracleComp (unifSpec + (X →ₒ Option Key)) Bool

section PRF

variable {Kf X Key : Type} [DecidableEq X] [SampleableType Kf] [SampleableType Key]

/-- The oracle for `f k` at every point but `x*`, where it answers `none`. -/
def prfOracle (f : Kf → X → Key) (k : Kf) (xStar : X) :
    QueryImpl (unifSpec + (X →ₒ Option Key)) ProbComp :=
  QueryImpl.add unifSpec.passthrough fun x => if x = xStar then pure none else pure (some (f k x))

/-- The one-point experiment with the bit fixed: `f k x*` if `b`, a uniform value otherwise. -/
noncomputable def prfExp (f : Kf → X → Key) (D : PRFAdversary Kf X Key) (b : Bool) :
    ProbComp Bool := do
  let cx ← D.choose
  let k ← $ᵗ Kf
  let y ← $ᵗ Key
  simulateQ (prfOracle f k cx.2) (D.guess cx.1 (if b then f k cx.2 else y))

/-- The assumption on the combiner: the distance between the two experiments. Standard PRF
security of `f` implies it (the value of a random function at an unqueried point is uniform). -/
noncomputable def prfAdvantage (f : Kf → X → Key) (D : PRFAdversary Kf X Key) : ℝ≥0∞ :=
  𝒟[prfExp f D true].boolDist 𝒟[prfExp f D false]

/-- In the real experiment the uniform value is never used. -/
theorem prfExp_true (f : Kf → X → Key) (D : PRFAdversary Kf X Key) :
    𝒟[prfExp f D true] = 𝒟[do
      let cx ← D.choose
      let k ← $ᵗ Kf
      simulateQ (prfOracle f k cx.2) (D.guess cx.1 (f k cx.2))] := by
  unfold prfExp
  refine evalDist_bind_congr_of_support _ _ _ fun cx _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun k _ => ?_
  simp

end PRF

section Hybrid

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins]
  [SampleableType K₁.SS] [DecidableEq K₁.CT] [DecidableEq K₂.CT]
  {Key : Type} [SampleableType Key] (F : K₁.SS → K₂.SS × K₂.CT × K₂.PK → Key)

/-- The hybrid of two KEMs in X-Wing's shape: its key is `F` of the first half's shared
secret and of the second half's shared secret, ciphertext and public key. The first half's
ciphertext is not an input of `F`. -/
@[reducible] noncomputable def hybridKEM :
    KEMScheme ProbComp Key (K₁.PK × K₂.PK) (K₁.SK × K₂.SK × K₂.PK) (K₁.CT × K₂.CT) where
  keygen := do
    let c₁ ← $ᵗ K₁.Coins
    let c₂ ← $ᵗ K₂.Coins
    return (((K₁.keygen c₁).1, (K₂.keygen c₂).1),
      ((K₁.keygen c₁).2, (K₂.keygen c₂).2, (K₂.keygen c₂).1))
  encaps pk := do
    let e₁ ← $ᵗ K₁.Coins
    let e₂ ← $ᵗ K₂.Coins
    return (((K₁.encaps pk.1 e₁).2, (K₂.encaps pk.2 e₂).2),
      F (K₁.encaps pk.1 e₁).1 ((K₂.encaps pk.2 e₂).1, (K₂.encaps pk.2 e₂).2, pk.2))
  decaps sk c := return some (F (K₁.decaps sk.1 c.1) (K₂.decaps sk.2.1 c.2, c.2, sk.2.2))

/-- The hybrid's post-challenge decapsulation oracle with the first half's shared secret for
the challenge's first ciphertext replaced by `kb`: every hop below reaches this oracle. -/
def postWith (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) (kb : K₁.SS) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec) ProbComp :=
  QueryImpl.add unifSpec.passthrough fun c =>
    if c = cStar then pure none
    else if c.1 = cStar.1 then pure (some (F kb (K₂.decaps sk₂ c.2, c.2, pk₂)))
    else pure (some (F (K₁.decaps sk₁ c.1) (K₂.decaps sk₂ c.2, c.2, pk₂)))

/-- The reduction's decapsulation oracle for the hybrid adversary before the challenge: the
first ciphertext goes to its own oracle, and it finishes with the second half's secret key. -/
def redPreImpl (sk₂ : K₂.SK) (pk₂ : K₂.PK) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec)
      (OracleComp K₁.toScheme.IND_CCA_oracleSpec) :=
  QueryImpl.add (fun n => (query (spec := unifSpec + (K₁.CT →ₒ Option K₁.SS)) (.inl n) :
      OracleComp (unifSpec + (K₁.CT →ₒ Option K₁.SS)) _))
    fun c => (fun r => r.map fun k₁ => F k₁ (K₂.decaps sk₂ c.2, c.2, pk₂)) <$>
      (query (spec := unifSpec + (K₁.CT →ₒ Option K₁.SS)) (.inr c.1) :
        OracleComp (unifSpec + (K₁.CT →ₒ Option K₁.SS)) _)

/-- After the challenge: the challenge itself is refused, a query that reuses its first
ciphertext is answered with the reduction's challenge key `kb`, and every other query as before. -/
def redPostImpl (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) (kb : K₁.SS) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec)
      (OracleComp K₁.toScheme.IND_CCA_oracleSpec) :=
  QueryImpl.add (fun n => (query (spec := unifSpec + (K₁.CT →ₒ Option K₁.SS)) (.inl n) :
      OracleComp (unifSpec + (K₁.CT →ₒ Option K₁.SS)) _))
    fun c => if c = cStar then pure none
      else if c.1 = cStar.1 then pure (some (F kb (K₂.decaps sk₂ c.2, c.2, pk₂)))
      else (fun r => r.map fun k₁ => F k₁ (K₂.decaps sk₂ c.2, c.2, pk₂)) <$>
        (query (spec := unifSpec + (K₁.CT →ₒ Option K₁.SS)) (.inr c.1) :
        OracleComp (unifSpec + (K₁.CT →ₒ Option K₁.SS)) _)

/-- The reduction to the first half's IND-CCA. It generates the second half's keys and its
part of the challenge itself. With `real`, it gives the hybrid adversary `F` of its own
challenge key; otherwise a uniform key. Either way, queries that reuse the challenge's first
ciphertext are answered with its challenge key. -/
noncomputable def redFirst (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    K₁.toScheme.IND_CCA_Adversary where
  State := A.State × K₂.Coins
  preChallenge pk₁ := do
    let kc₂ ← (liftM ($ᵗ K₂.Coins : ProbComp K₂.Coins) :
      OracleComp (unifSpec + (K₁.CT →ₒ Option K₁.SS)) K₂.Coins)
    let st ← simulateQ (redPreImpl K₁ K₂ F (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
      (A.preChallenge (pk₁, (K₂.keygen kc₂).1))
    return (st, kc₂)
  postChallenge s c₁ kb := do
    let e₂ ← (liftM ($ᵗ K₂.Coins : ProbComp K₂.Coins) :
      OracleComp (unifSpec + (K₁.CT →ₒ Option K₁.SS)) K₂.Coins)
    let k ← if real then pure (F kb ((K₂.encaps (K₂.keygen s.2).1 e₂).1,
          (K₂.encaps (K₂.keygen s.2).1 e₂).2, (K₂.keygen s.2).1))
      else (liftM ($ᵗ Key : ProbComp Key) : OracleComp (unifSpec + (K₁.CT →ₒ Option K₁.SS)) Key)
    simulateQ (redPostImpl K₁ K₂ F (K₂.keygen s.2).2 (K₂.keygen s.2).1
        (c₁, (K₂.encaps (K₂.keygen s.2).1 e₂).2) kb)
      (A.postChallenge s.1 (c₁, (K₂.encaps (K₂.keygen s.2).1 e₂).2) k)

/-- The PRF reduction's decapsulation oracle after the challenge: a query that reuses the
challenge's first ciphertext goes to the PRF oracle at the second half's point. -/
def prfPostImpl (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec)
      (OracleComp (unifSpec + ((K₂.SS × K₂.CT × K₂.PK) →ₒ Option Key))) :=
  QueryImpl.add (fun n => query (spec := unifSpec + ((K₂.SS × K₂.CT × K₂.PK) →ₒ Option Key)) (.inl n))
    fun c => if c = cStar then pure none
      else if c.1 = cStar.1 then
        query (spec := unifSpec + ((K₂.SS × K₂.CT × K₂.PK) →ₒ Option Key))
          (.inr (K₂.decaps sk₂ c.2, c.2, pk₂))
      else pure (some (F (K₁.decaps sk₁ c.1) (K₂.decaps sk₂ c.2, c.2, pk₂)))

/-- The reduction to the combiner's pseudorandomness. It plays the whole hybrid game with real
keys, chooses the point `x* = (k₂*, c₂*, pk₂)` of the challenge's second half, and answers
queries that reuse the challenge's first ciphertext through its oracle. -/
noncomputable def redPRF (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    PRFAdversary K₁.SS (K₂.SS × K₂.CT × K₂.PK) Key where
  State := A.State × K₁.Coins × K₂.Coins × K₁.Coins × K₂.Coins
  choose := do
    let kc₁ ← $ᵗ K₁.Coins
    let kc₂ ← $ᵗ K₂.Coins
    let st ← simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl
        ((K₁.keygen kc₁).2, (K₂.keygen kc₂).2, (K₂.keygen kc₂).1))
      (A.preChallenge ((K₁.keygen kc₁).1, (K₂.keygen kc₂).1))
    let e₁ ← $ᵗ K₁.Coins
    let e₂ ← $ᵗ K₂.Coins
    return ((st, kc₁, kc₂, e₁, e₂),
      ((K₂.encaps (K₂.keygen kc₂).1 e₂).1, (K₂.encaps (K₂.keygen kc₂).1 e₂).2, (K₂.keygen kc₂).1))
  guess s y :=
    simulateQ (prfPostImpl K₁ K₂ F (K₁.keygen s.2.1).2 (K₂.keygen s.2.2.1).2 (K₂.keygen s.2.2.1).1
        ((K₁.encaps (K₁.keygen s.2.1).1 s.2.2.2.1).2, (K₂.encaps (K₂.keygen s.2.2.1).1 s.2.2.2.2).2))
      (A.postChallenge s.1
        ((K₁.encaps (K₁.keygen s.2.1).1 s.2.2.2.1).2, (K₂.encaps (K₂.keygen s.2.2.1).1 s.2.2.2.2).2) y)

/-! ### The oracles each hop reaches -/

omit [SampleableType K₁.SS] [DecidableEq K₁.CT] [DecidableEq K₂.CT] [SampleableType Key] in
/-- The reduction's pre-challenge oracle, run under the first half's, is the hybrid's. -/
theorem redPre_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) {α : Type}
    (oa : OracleComp (hybridKEM K₁ K₂ F).IND_CCA_oracleSpec α) :
    simulateQ (K₁.toScheme.IND_CCA_preChallengeImpl sk₁) (simulateQ (redPreImpl K₁ K₂ F sk₂ pk₂) oa)
      = simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl (sk₁, sk₂, pk₂)) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | c)
  · dsimp only [redPreImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [redPreImpl, QueryImpl.add]
    erw [simulateQ_map, simulateQ_spec_query]
    rfl

omit [SampleableType K₁.SS] [SampleableType Key] in
/-- The reduction's post-challenge oracle, run under the first half's, is `postWith kb`. -/
theorem redPost_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (c₁ : K₁.CT) (c₂ : K₂.CT)
    (kb : K₁.SS) {α : Type} (oa : OracleComp (hybridKEM K₁ K₂ F).IND_CCA_oracleSpec α) :
    simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ c₁)
        (simulateQ (redPostImpl K₁ K₂ F sk₂ pk₂ (c₁, c₂) kb) oa)
      = simulateQ (postWith K₁ K₂ F sk₁ sk₂ pk₂ (c₁, c₂) kb) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | c)
  · dsimp only [redPostImpl, postWith, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [redPostImpl, postWith, QueryImpl.add]
    by_cases h : c = (c₁, c₂)
    · simp only [h, ↓reduceIte]
      rfl
    · by_cases h1 : c.1 = c₁
      · simp only [h, h1, ↓reduceIte]
        rfl
      · simp only [h, h1, ↓reduceIte]
        erw [simulateQ_map, simulateQ_spec_query]
        dsimp only [KEMScheme.IND_CCA_postChallengeImpl, QueryImpl.add]
        simp only [h1, ↓reduceIte]
        rfl

omit [SampleableType K₁.SS] [SampleableType Key] in
/-- The hybrid's own post-challenge oracle is `postWith` at the first half's decapsulation of
the challenge's first ciphertext. -/
theorem hybPost_eq (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) :
    (hybridKEM K₁ K₂ F).IND_CCA_postChallengeImpl (sk₁, sk₂, pk₂) cStar
      = postWith K₁ K₂ F sk₁ sk₂ pk₂ cStar (K₁.decaps sk₁ cStar.1) := by
  funext t
  rcases t with n | c
  · rfl
  · dsimp only [postWith, KEMScheme.IND_CCA_postChallengeImpl, QueryImpl.add]
    by_cases h : c = cStar
    · simp only [h, ↓reduceIte]
      rfl
    · by_cases h1 : c.1 = cStar.1
      · simp only [h, h1, ↓reduceIte]
        rfl
      · simp only [h, h1, ↓reduceIte]
        rfl

omit [SampleableType K₁.SS] [SampleableType Key] in
/-- The PRF reduction's post-challenge oracle, run under the PRF oracle keyed by `k` with the
point `x*` of the challenge's second half, is `postWith k`: a query that reuses the challenge's
first ciphertext differs from it in the second, so its point is not `x*`. -/
theorem prfPost_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (c₁ : K₁.CT) (c₂ : K₂.CT)
    (k₂Star : K₂.SS) (k : K₁.SS) [DecidableEq K₂.SS] [DecidableEq K₂.PK] {α : Type}
    (oa : OracleComp (hybridKEM K₁ K₂ F).IND_CCA_oracleSpec α) :
    simulateQ (prfOracle F k (k₂Star, c₂, pk₂))
        (simulateQ (prfPostImpl K₁ K₂ F sk₁ sk₂ pk₂ (c₁, c₂)) oa)
      = simulateQ (postWith K₁ K₂ F sk₁ sk₂ pk₂ (c₁, c₂) k) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | c)
  · dsimp only [prfPostImpl, postWith, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [prfPostImpl, postWith, QueryImpl.add]
    by_cases h : c = (c₁, c₂)
    · simp only [h, ↓reduceIte]
      rfl
    · by_cases h1 : c.1 = c₁
      · have h2 : c.2 ≠ c₂ := fun h2 => h (Prod.ext h1 h2)
        have hx : (K₂.decaps sk₂ c.2, c.2, pk₂) ≠ (k₂Star, c₂, pk₂) := fun hx =>
          h2 (congrArg (fun x => x.2.1) hx)
        simp only [h, h1, ↓reduceIte]
        erw [simulateQ_spec_query]
        dsimp only [prfOracle, QueryImpl.add]
        simp only [hx, ↓reduceIte]
        rfl
      · simp only [h, h1, ↓reduceIte]
        rfl

omit [SampleableType K₁.SS] in
/-- The reduction's first phase, run under the first half's oracles: it draws the second
half's key coins and plays the hybrid's first phase. -/
theorem redFirst_pre (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) (sk₁ : K₁.SK)
    (pk₁ : K₁.PK) :
    simulateQ (K₁.toScheme.IND_CCA_preChallengeImpl sk₁) ((redFirst K₁ K₂ F real A).preChallenge pk₁)
      = (do
        let kc₂ ← $ᵗ K₂.Coins
        let st ← simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl
            (sk₁, (K₂.keygen kc₂).2, (K₂.keygen kc₂).1)) (A.preChallenge (pk₁, (K₂.keygen kc₂).1))
        pure ((st, kc₂) : (redFirst K₁ K₂ F real A).State)) := by
  erw [simulateQ_bind, simulateQ_pre_liftM]
  refine bind_congr fun kc₂ => ?_
  erw [simulateQ_bind, redPre_compose]
  refine bind_congr fun st => ?_
  erw [simulateQ_pure]

omit [SampleableType K₁.SS] in
/-- The reduction's second phase, run under the first half's oracles: it draws the second
half's encapsulation coins, gives the hybrid adversary `F kb x*` (with `real`) or a uniform
key, and answers through `postWith kb`. -/
theorem redFirst_post (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) (sk₁ : K₁.SK)
    (s : (redFirst K₁ K₂ F real A).State) (c₁ : K₁.CT) (kb : K₁.SS) :
    simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ c₁)
        ((redFirst K₁ K₂ F real A).postChallenge s c₁ kb)
      = (do
        let e₂ ← $ᵗ K₂.Coins
        let k ← if real then pure (F kb ((K₂.encaps (K₂.keygen s.2).1 e₂).1,
              (K₂.encaps (K₂.keygen s.2).1 e₂).2, (K₂.keygen s.2).1))
          else $ᵗ Key
        simulateQ (postWith K₁ K₂ F sk₁ (K₂.keygen s.2).2 (K₂.keygen s.2).1
            (c₁, (K₂.encaps (K₂.keygen s.2).1 e₂).2) kb)
          (A.postChallenge s.1 (c₁, (K₂.encaps (K₂.keygen s.2).1 e₂).2) k)) := by
  erw [simulateQ_bind, simulateQ_post_liftM]
  refine bind_congr fun e₂ => ?_
  cases real
  · erw [simulateQ_bind, simulateQ_post_liftM]
    refine bind_congr fun k => ?_
    exact redPost_compose K₁ K₂ F _ _ _ _ _ _ _
  · erw [simulateQ_bind, simulateQ_pure]
    simp only [↓reduceIte, pure_bind]
    exact redPost_compose K₁ K₂ F _ _ _ _ _ _ _

omit [SampleableType K₁.SS] in
/-- `redFirst_pre` followed by a continuation. -/
theorem redFirst_pre_bind (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary)
    (sk₁ : K₁.SK) (pk₁ : K₁.PK) {β : Type} (f : (redFirst K₁ K₂ F real A).State → ProbComp β) :
    (simulateQ (K₁.toScheme.IND_CCA_preChallengeImpl sk₁) ((redFirst K₁ K₂ F real A).preChallenge pk₁)
        >>= f)
      = (do
        let kc₂ ← $ᵗ K₂.Coins
        let st ← simulateQ ((hybridKEM K₁ K₂ F).IND_CCA_preChallengeImpl
            (sk₁, (K₂.keygen kc₂).2, (K₂.keygen kc₂).1)) (A.preChallenge (pk₁, (K₂.keygen kc₂).1))
        f (st, kc₂)) := by
  rw [redFirst_pre]
  simp only [bind_assoc]
  rfl

/-! ### The four hops -/

/-- Hop 1: the hybrid's real experiment is the first half's real experiment against the
reduction that gives `F` of its challenge key. -/
theorem hop_real (hK₁ : K₁.Correct) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[indccaExp (hybridKEM K₁ K₂ F) A true]
      = 𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F true A) true] := by
  rw [indccaExp_true, indccaExp_true]
  simp only [redFirst_pre, redFirst_post, ↓reduceIte, bind_assoc, pure_bind]
  simp only [hybridKEM, KEM.toScheme, hybPost_eq, hK₁]
  rfl

/-- Hop 4: the first half's real experiment against the reduction that gives a uniform key
is the hybrid's random experiment. -/
theorem hop_rand (hK₁ : K₁.Correct) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F false A) true]
      = 𝒟[indccaExp (hybridKEM K₁ K₂ F) A false] := by
  rw [indccaExp_true]
  unfold indccaExp
  simp only [redFirst_pre_bind, redFirst_post, ↓reduceIte, Bool.false_eq_true, bind_assoc,
    pure_bind]
  simp only [hybridKEM, hybPost_eq, hK₁]

variable [DecidableEq K₂.SS] [DecidableEq K₂.PK]

/-- Hop 2: the first half's random experiment against the reduction that gives `F` of its
challenge key is the PRF reduction's real experiment. -/
theorem hop_prf_real (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F true A) false]
      = 𝒟[prfExp F (redPRF K₁ K₂ F A) true] := by
  rw [prfExp_true]
  unfold indccaExp
  simp only [redFirst_pre_bind, redFirst_post, ↓reduceIte, Bool.false_eq_true, bind_assoc,
    pure_bind]
  simp only [redPRF, bind_assoc, pure_bind, prfPost_compose]
  refine evalDist_bind_congr_of_support _ _ _ fun kc₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc₂ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e₁ _ => ?_
  exact evalDist_bind_bind_swap_of_uniform _ _ _

/-- Hop 3: the PRF reduction's random experiment is the first half's random experiment against
the reduction that gives a uniform key. -/
theorem hop_prf_rand (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[prfExp F (redPRF K₁ K₂ F A) false]
      = 𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F false A) false] := by
  unfold indccaExp prfExp
  simp only [redFirst_pre_bind, redFirst_post, ↓reduceIte, Bool.false_eq_true, bind_assoc,
    pure_bind]
  simp only [redPRF, bind_assoc, pure_bind, prfPost_compose]
  refine evalDist_bind_congr_of_support _ _ _ fun kc₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc₂ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e₁ _ => ?_
  exact (evalDist_bind_bind_swap_of_uniform _ _ _).symm

/-- **The hybrid is IND-CCA if its first half is.** For every IND-CCA adversary `A` against the
hybrid, its advantage is at most the first half's IND-CCA advantage against two named
reductions plus the combiner's one-point PRF advantage against a third. Only the first half's
correctness is assumed. -/
theorem hybrid_indcca_of_first (hK₁ : K₁.Correct) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    (hybridKEM K₁ K₂ F).IND_CCA_Advantage ProbCompRuntime.probComp A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redFirst K₁ K₂ F true A)
        + prfAdvantage F (redPRF K₁ K₂ F A)
        + K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redFirst K₁ K₂ F false A) := by
  rw [indcca_advantage_eq, indcca_advantage_eq, indcca_advantage_eq]
  unfold prfAdvantage
  rw [hop_real K₁ K₂ F hK₁, ← hop_rand K₁ K₂ F hK₁, hop_prf_real, ← hop_prf_rand,
    Measure.boolDist_comm 𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F false A) true]]
  set a := 𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F true A) true]
  set pt := 𝒟[prfExp F (redPRF K₁ K₂ F A) true]
  set pf := 𝒟[prfExp F (redPRF K₁ K₂ F A) false]
  set d := 𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F false A) true]
  calc a.boolDist d ≤ a.boolDist pt + pt.boolDist d := Measure.boolDist_triangle a pt d
    _ ≤ a.boolDist pt + (pt.boolDist pf + pf.boolDist d) := by
        gcongr
        exact Measure.boolDist_triangle pt pf d
    _ = a.boolDist pt + pt.boolDist pf + pf.boolDist d := (add_assoc _ _ _).symm

end Hybrid

end PQSAP
