/-
Privacy/XWingANO.lean -- X-Wing's ANO-CCA in the random oracle model, from its IND-CCA and its
first half's anonymity.

X-Wing's ciphertext is `(c₁, r • g)`, and `r • g` does not depend on the receiver's key. So from
the ciphertext alone only `c₁` can tell the two keys apart, and the reduction `redOpen` plays the
first half's anonymity game: it draws both X25519 keys itself, keeps the random oracle as a lazily
sampled cache, and answers X-Wing's decapsulation query `(j, (c₁, c₂))` by asking its own oracle
for the first half's decapsulation of `c₁` under key `j`, then the cache at the combiner input.

The query `(j, (c₁*, c₂))`, with the challenge's first ciphertext and another second one, needs
the first half's decapsulation of `c₁*` under both keys, which its anonymity game (VCVio's
`ANO_CCA_postChallengeImpl`) refuses. So the first half's assumption here is `openAnoAdvantage`:
its anonymity from the ciphertext alone, with the challenge ciphertext also decapsulated under
both keys (`openExp`). Plain anonymity of the halves does not suffice. With a first half that
answers every invalid ciphertext with one fixed secret `ss₀`, the adversary asks `(j, (c₁*, s • g))`
for an `s` of its own and compares the answer with the oracle at `(ss₀, s • X_j, s • g, X_j)`,
which it can query, so it learns which key encapsulated `c₁*`. ML-KEM's implicit rejection makes
a wrong-key decapsulation look random instead. `OpenAno.lean` bounds `openAnoAdvantage` by the
first half's IND-CCA, its ANO-CCA and its rejection pseudorandomness (`OpenAno.openAno_le`); the
last is a named term there. Bao and Pan (ePrint 2026/396, full version, Theorem 4) bound the same
quantity for ML-KEM-768 on paper, as wANO-CCA*: decapsulation of the challenge under both keys
is allowed. Their game has one stage, and with nothing refused a one-stage adversary runs both
of `A`'s stages without loss; their advantage is half the distance used here. Their Lemma 3 asks
less of the first half: wANO-PCA, a plaintext-checking oracle at `c₁*` in place of decapsulation.
`XWingPCA.lean` proves X-Wing's anonymity from that, with a decapsulation-collision term, and
`MLKEMCollision.lean` bounds that term for ML-KEM.

PROVED (`xwing_anocca`): for every ANO-CCA adversary `A` against `xwingRO`,

  ANO-CCA(A) ≤ IND-CCA(redANOR true A) + openAnoAdvantage (redOpen A) + IND-CCA(redANOR false A).

The two IND-CCA terms are X-Wing's own, which `XWingSuite.lean` bounds from either half. The
proof is `AnoROM.ano_of_ind_wanoR`, then X-Wing's ciphertext-only experiment equals the first
half's open experiment against `redOpen` in distribution (`wano_eq`). Unfolded, the two differ
by the order of independent samples and by the oracle query of encapsulation, whose answer the
adversary never sees (`rom_eq`, `AnoROM.evalDist_ro_dummy`). Nothing is assumed of X25519.

NOT PROVED: the quantum random oracle model; the oracle is classical.
-/
import Privacy.XWingMLKEM
import Privacy.AnoROM

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

/-! ## Anonymity from the ciphertext alone, with the challenge decapsulable -/

section Open

variable {K PK SK C : Type} [SampleableType K]

/-- The ciphertext-only anonymity experiment of `anoExp` with the hidden bit fixed to `b`, except
that the decapsulation oracle answers the challenge ciphertext too, under both keys. -/
noncomputable def openExp (kem : KEMScheme ProbComp K PK SK C) (A : kem.ANO_CCA_Adversary)
    (b : Bool) : ProbComp Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let st ← simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2) (A.preChallenge kp0.1 kp1.1)
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let kRand ← $ᵗ K
  simulateQ (kem.ANO_CCA_preChallengeImpl kp0.2 kp1.2) (A.postChallenge st e.1 kRand)

/-- Anonymity from the ciphertext alone, with the challenge decapsulable: the distance between
the two experiments of `openExp`. -/
noncomputable def openAnoAdvantage (kem : KEMScheme ProbComp K PK SK C)
    (A : kem.ANO_CCA_Adversary) : ℝ≥0∞ :=
  𝒟[openExp kem A true].boolDist 𝒟[openExp kem A false]

end Open

namespace XWingROM

section Ano

variable (K₁ : KEM) [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS]
  [SampleableType K₁.SS]
  (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]

/-- X-Wing's anonymity oracles in the random oracle model, for the first-half secret keys `sk0`
and `sk1` and the X25519 scalars `x0` and `x1`: the random oracle and coins, and decapsulation
under the key the query names. With `cS = some c`, the ciphertext `c` is refused. -/
noncomputable def anoR (sk0 sk1 : K₁.SK) (x0 x1 : F) (cS : Option (K₁.CT × G)) :
    QueryImpl ((xwingRO K₁ F g Key).ANO_CCA_oracleSpec)
      (StateT (roSpec K₁ (G := G) Key).QueryCache ProbComp) :=
  QueryImpl.add (romI K₁ Key) fun bc =>
    if cS = some bc.2 then pure none
    else some <$> (roSpec K₁ (G := G) Key).randomOracle
      (K₁.decaps (if bc.1 then sk1 else sk0) bc.2.1, (if bc.1 then x1 else x0) • bc.2.2, bc.2.2,
        (if bc.1 then x1 else x0) • g)

omit [SampleableType K₁.SS] in
theorem anoR_pre (sk0 sk1 : K₁.SK) (x0 x1 : F) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).ANO_CCA_oracleSpec α) :
    simulateQ (romI K₁ Key) (simulateQ ((xwingRO K₁ F g Key).ANO_CCA_preChallengeImpl
        (sk0, x0, x0 • g) (sk1, x1, x1 • g)) oa)
      = simulateQ (anoR K₁ F g Key sk0 sk1 x0 x1 none) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | ⟨j, c⟩)
  · dsimp only [anoR, KEMScheme.ANO_CCA_preChallengeImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
  · dsimp only [anoR, KEMScheme.ANO_CCA_preChallengeImpl, QueryImpl.add]
    cases j
    · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
      erw [decaps_eq, simulateQ_map, simulateQ_spec_query]
      rfl
    · simp only [↓reduceIte, reduceCtorEq]
      erw [decaps_eq, simulateQ_map, simulateQ_spec_query]
      rfl

omit [SampleableType K₁.SS] in
theorem anoR_post (sk0 sk1 : K₁.SK) (x0 x1 : F) (cS : K₁.CT × G) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).ANO_CCA_oracleSpec α) :
    simulateQ (romI K₁ Key) (simulateQ ((xwingRO K₁ F g Key).ANO_CCA_postChallengeImpl
        (sk0, x0, x0 • g) (sk1, x1, x1 • g) cS) oa)
      = simulateQ (anoR K₁ F g Key sk0 sk1 x0 x1 (some cS)) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | ⟨j, c⟩)
  · dsimp only [anoR, KEMScheme.ANO_CCA_postChallengeImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
  · dsimp only [anoR, KEMScheme.ANO_CCA_postChallengeImpl, QueryImpl.add]
    by_cases h : c = cS
    · subst h
      simp only [↓reduceIte]
      exact simulateQ_pure _ _
    · have h' : ¬ (some cS = some c) := fun e => h (Option.some_injective _ e).symm
      simp only [h, h', ↓reduceIte]
      cases j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        erw [decaps_eq, simulateQ_map, simulateQ_spec_query]
        rfl
      · simp only [↓reduceIte]
        erw [decaps_eq, simulateQ_map, simulateQ_spec_query]
        rfl

/-- The reduction's oracles, as a VCVio program against the first half's anonymity game. It runs
X-Wing's random oracle itself, lazily, on its own cache, and answers a decapsulation query
`(c₁, c₂)` for key `j` by asking its own oracle for the first half's secret under key `j` at `c₁`
and computing the X25519 half with its own scalar. With `cS = some c`, it refuses `c`. -/
noncomputable def cImpl (x0 x1 : F) (cS : Option (K₁.CT × G)) :
    QueryImpl ((xwingRO K₁ F g Key).ANO_CCA_oracleSpec)
      (StateT (roSpec K₁ (G := G) Key).QueryCache
        (OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)))) :=
  QueryImpl.add
    (QueryImpl.add (fun n => StateT.lift (liftM (unifSpec.query n : ProbComp (Fin (n + 1)))))
      fun pt => StateT.mk fun s => liftM (((roSpec K₁ (G := G) Key).randomOracle pt).run s))
    fun bc => StateT.mk fun s =>
      if cS = some bc.2 then pure (none, s)
      else (query (spec := unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) (.inr (bc.1, bc.2.1)) :
          OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) (Option K₁.SS)) >>= fun o =>
        match o with
        | some k₁ => liftM ((fun z => (some z.1, z.2)) <$> ((roSpec K₁ (G := G) Key).randomOracle
            (k₁, (if bc.1 then x1 else x0) • bc.2.2, bc.2.2, (if bc.1 then x1 else x0) • g)).run s)
        | none => pure (none, s)

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType K₁.SS] in
/-- Coin flips lifted into the first half's anonymity oracles are themselves under its handler. -/
theorem ano₁_liftM (sk0 sk1 : K₁.SK) {α : Type} (oa : ProbComp α) :
    simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        (liftM oa : OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) α) = oa := by
  unfold KEMScheme.ANO_CCA_preChallengeImpl KEMScheme.ANO_CCA_oracleSpec
  rw [QueryImpl.add_eq_hAdd, QueryImpl.simulateQ_add_liftM_left]
  simp

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType K₁.SS] in
/-- A coin flip lifted into a stateful step keeps the state. -/
theorem ano₁_lift_run (sk0 sk1 : K₁.SK) {α σ : Type} (q : ProbComp α) (s : σ) :
    simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((StateT.lift (liftM q) :
          StateT σ (OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS))) α).run s)
      = (fun u => (u, s)) <$> q := by
  rw [StateT.run_lift]
  erw [simulateQ_bind, ano₁_liftM]
  rw [map_eq_bind_pure_comp]
  exact bind_congr fun x => simulateQ_pure _ _

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType K₁.SS] in
/-- The first half's decapsulation oracle answers by decapsulating under the key the query
names. -/
theorem ano₁_query (sk0 sk1 : K₁.SK) (j : Bool) (c : K₁.CT) :
    K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1 (.inr (j, c))
      = pure (some (K₁.decaps (if j then sk1 else sk0) c)) := by
  cases j <;> rfl

omit [SampleableType K₁.SS] in
/-- Each of the reduction's answers, under the first half's decapsulation oracles, is the
answer of X-Wing's oracles in the random oracle model. -/
theorem c_bridge (sk0 sk1 : K₁.SK) (x0 x1 : F) (cS : Option (K₁.CT × G))
    (q : ((xwingRO K₁ F g Key).ANO_CCA_oracleSpec).Domain)
    (s : (roSpec K₁ (G := G) Key).QueryCache) :
    simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((cImpl K₁ F g Key x0 x1 cS q).run s)
      = (anoR K₁ F g Key sk0 sk1 x0 x1 cS q).run s := by
  rcases q with (n | pt) | ⟨j, c⟩
  · dsimp only [cImpl, anoR, QueryImpl.add]
    erw [roSim.run_apply_inl]
    exact ano₁_lift_run K₁ sk0 sk1 _ s
  · dsimp only [cImpl, anoR, QueryImpl.add]
    erw [ano₁_liftM]
    rfl
  · dsimp only [cImpl, anoR, QueryImpl.add]
    by_cases h : cS = some c
    · simp only [h, ↓reduceIte]
      erw [simulateQ_pure]
      rfl
    · simp only [h, ↓reduceIte]
      erw [simulateQ_bind, simulateQ_spec_query, ano₁_query, pure_bind]
      dsimp only
      erw [ano₁_liftM, StateT.run_map]
      rfl

omit [SampleableType K₁.SS] in
/-- The reduction's whole phase, under the first half's decapsulation oracles, runs as X-Wing's
in the random oracle model. -/
theorem c_run (sk0 sk1 : K₁.SK) (x0 x1 : F) (cS : Option (K₁.CT × G)) {α : Type}
    (oa : OracleComp (xwingRO K₁ F g Key).ANO_CCA_oracleSpec α)
    (s : (roSpec K₁ (G := G) Key).QueryCache) :
    simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((simulateQ (cImpl K₁ F g Key x0 x1 cS) oa).run s)
      = (simulateQ (anoR K₁ F g Key sk0 sk1 x0 x1 cS) oa).run s :=
  simulateQ_StateT_compose _ _ _ (c_bridge K₁ F g Key sk0 sk1 x0 x1 cS) oa s

/-- The reduction from X-Wing's ciphertext-only anonymity to its first half's anonymity with the
challenge decapsulable, as a VCVio program. It draws both X25519 scalars itself and runs the
X-Wing adversary on `cImpl`, carrying the random oracle's cache across the challenge. Given the
first half's challenge ciphertext `c₁`, it draws `r` and passes `(c₁, r • g)` with a uniform
key; it ignores the first half's key. -/
noncomputable def redOpen (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) :
    K₁.toScheme.ANO_CCA_Adversary where
  State := A.State × F × F × (roSpec K₁ (G := G) Key).QueryCache
  preChallenge pk0 pk1 := (do
    let x0 ← (liftM ($ᵗ F) : OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) F)
    let x1 ← (liftM ($ᵗ F) : OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) F)
    let z ← (simulateQ (cImpl K₁ F g Key x0 x1 none)
      (A.preChallenge (pk0, x0 • g) (pk1, x1 • g))).run ∅
    return (z.1, x0, x1, z.2) :
      OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS))
        (A.State × F × F × (roSpec K₁ (G := G) Key).QueryCache))
  postChallenge st c₁ _ := (do
    let r ← (liftM ($ᵗ F) : OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) F)
    let kR ← (liftM ($ᵗ Key) : OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) Key)
    (simulateQ (cImpl K₁ F g Key st.2.1 st.2.2.1 (some (c₁, r • g)))
      (A.postChallenge st.1 (c₁, r • g) kR)).run' st.2.2.2 :
      OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) Bool)

omit [SampleableType K₁.SS] in
theorem redOpen_pre (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (sk0 sk1 : K₁.SK)
    (pk0 pk1 : K₁.PK) :
    simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((redOpen K₁ F g Key A).preChallenge pk0 pk1)
      = (do
        let x0 ← $ᵗ F
        let x1 ← $ᵗ F
        let z ← (simulateQ (anoR K₁ F g Key sk0 sk1 x0 x1 none)
          (A.preChallenge (pk0, x0 • g) (pk1, x1 • g))).run ∅
        return ((z.1, x0, x1, z.2) : (redOpen K₁ F g Key A).State)) := by
  erw [simulateQ_bind, ano₁_liftM]
  refine bind_congr fun x0 => ?_
  erw [simulateQ_bind, ano₁_liftM]
  refine bind_congr fun x1 => ?_
  erw [simulateQ_bind, c_run]
  refine bind_congr fun z => ?_
  exact simulateQ_pure _ _

omit [SampleableType K₁.SS] in
theorem redOpen_pre_bind (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (sk0 sk1 : K₁.SK)
    (pk0 pk1 : K₁.PK) {β : Type} (f : (redOpen K₁ F g Key A).State → ProbComp β) :
    (simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((redOpen K₁ F g Key A).preChallenge pk0 pk1) >>= f)
      = (do
        let x0 ← $ᵗ F
        let x1 ← $ᵗ F
        let z ← (simulateQ (anoR K₁ F g Key sk0 sk1 x0 x1 none)
          (A.preChallenge (pk0, x0 • g) (pk1, x1 • g))).run ∅
        f (z.1, x0, x1, z.2)) := by
  rw [redOpen_pre]
  exact (bind_assoc _ _ _).trans (bind_congr fun x0 => (bind_assoc _ _ _).trans
    (bind_congr fun x1 => (bind_assoc _ _ _).trans (bind_congr fun z => pure_bind _ _)))

omit [SampleableType K₁.SS] in
theorem redOpen_post (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (sk0 sk1 : K₁.SK)
    (st : (redOpen K₁ F g Key A).State) (c₁ : K₁.CT) (k : K₁.SS) :
    simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((redOpen K₁ F g Key A).postChallenge st c₁ k)
      = (do
        let r ← $ᵗ F
        let kR ← $ᵗ Key
        (simulateQ (anoR K₁ F g Key sk0 sk1 st.2.1 st.2.2.1 (some (c₁, r • g)))
          (A.postChallenge st.1 (c₁, r • g) kR)).run' st.2.2.2) := by
  erw [simulateQ_bind, ano₁_liftM]
  refine bind_congr fun r => ?_
  erw [simulateQ_bind, ano₁_liftM]
  refine bind_congr fun kR => ?_
  erw [StateT.run'_eq, simulateQ_map, c_run]
  rfl

/-- X-Wing's ciphertext-only anonymity experiment with the bit fixed to `b`, in the random oracle
model, after removing the oracle query whose answer the adversary never sees. -/
noncomputable def wanoX (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    ProbComp Bool := do
  let kc0 ← $ᵗ K₁.Coins
  let kc1 ← $ᵗ K₁.Coins
  let x0 ← $ᵗ F
  let x1 ← $ᵗ F
  let z₁ ← (simulateQ (anoR K₁ F g Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1 none)
    (A.preChallenge ((K₁.keygen kc0).1, x0 • g) ((K₁.keygen kc1).1, x1 • g))).run ∅
  let e ← $ᵗ K₁.Coins
  let r ← $ᵗ F
  let kR ← $ᵗ Key
  (simulateQ (anoR K₁ F g Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1
      (some ((K₁.encaps (if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1) e).2, r • g)))
    (A.postChallenge z₁.1
      ((K₁.encaps (if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1) e).2, r • g) kR)).run' z₁.2

/-- The first half's experiment against the reduction is X-Wing's experiment, with the first
half's unused key drawn and dropped. -/
theorem open_eq (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    𝒟[openExp K₁.toScheme (redOpen K₁ F g Key A) b] = 𝒟[wanoX K₁ F g Key A b] := by
  unfold openExp wanoX
  simp only [KEM.toScheme, bind_assoc, pure_bind, redOpen_pre_bind, redOpen_post]
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun x0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun x1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
  exact OracleComp.evalDist_bind_const _ _

omit [SampleableType K₁.SS] in
/-- X-Wing's ciphertext-only anonymity experiment, run in the random oracle model, is `wanoX`
with the oracle query of encapsulation still in it. -/
theorem rom_run (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    (simulateQ (romI K₁ Key) (AnoROM.anoExpR (xwingRO K₁ F g Key) A false b)).run' ∅
      = (do
        let kc0 ← $ᵗ K₁.Coins
        let x0 ← $ᵗ F
        let kc1 ← $ᵗ K₁.Coins
        let x1 ← $ᵗ F
        let z₁ ← (simulateQ (anoR K₁ F g Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1 none)
          (A.preChallenge ((K₁.keygen kc0).1, x0 • g) ((K₁.keygen kc1).1, x1 • g))).run ∅
        let e ← $ᵗ K₁.Coins
        let r ← $ᵗ F
        let pk := if b then ((K₁.keygen kc1).1, x1 • g) else ((K₁.keygen kc0).1, x0 • g)
        let z ← ((roSpec K₁ (G := G) Key).randomOracle
          ((K₁.encaps pk.1 e).1, r • pk.2, r • g, pk.2)).run z₁.2
        let kR ← $ᵗ Key
        (simulateQ (anoR K₁ F g Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1
            (some ((K₁.encaps pk.1 e).2, r • g)))
          (A.postChallenge z₁.1 ((K₁.encaps pk.1 e).2, r • g) kR)).run' z.2) := by
  simp only [AnoROM.anoExpR, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, map_bind, bind_map_left]
  rw [keygen_run K₁ F g Key]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun kc0 => bind_congr fun x0 => ?_
  rw [keygen_run K₁ F g Key]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun kc1 => bind_congr fun x1 => ?_
  rw [anoR_pre]
  refine bind_congr fun z₁ => ?_
  rw [encaps_run K₁ F g Key]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun e => bind_congr fun r => bind_congr fun z => bind_congr fun kR => ?_
  rw [anoR_post]
  rfl

omit [SampleableType K₁.SS] in
/-- In distribution, the oracle query of encapsulation drops out: its answer is never seen. -/
theorem rom_eq (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)).evalDist
        (AnoROM.anoExpR (xwingRO K₁ F g Key) A false b)
      = 𝒟[wanoX K₁ F g Key A b] := by
  rw [ProbCompRuntime.rom_evalDist, rom_run]
  unfold wanoX
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun x0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun x1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
  refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kR _ => ?_
  have hpk : (if b then ((K₁.keygen kc1).1, x1 • g) else ((K₁.keygen kc0).1, x0 • g)).1
      = if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1 := by cases b <;> rfl
  simp only [hpk]
  rw [← anoR_post]
  exact AnoROM.evalDist_ro_dummy _ _ _

/-- X-Wing's anonymity from the ciphertext alone, in the random oracle model, is the first
half's open anonymity against `redOpen`. -/
theorem wano_eq (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) :
    AnoROM.wanoAdvantageR (xwingRO K₁ F g Key) A
      = openAnoAdvantage K₁.toScheme (redOpen K₁ F g Key A) := by
  unfold AnoROM.wanoAdvantageR openAnoAdvantage
  rw [rom_eq, rom_eq, open_eq, open_eq]

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType K₁.SS] [DecidableEq G]
  [SampleableType Key] in
/-- X-Wing's key generation makes no oracle query. -/
theorem keygen_lift :
    (xwingRO K₁ F g Key).keygen = liftM (do
      let kp₁ ← K₁.toScheme.keygen
      let kp₂ ← (dhKEM F g).toScheme.keygen
      return ((kp₁.1, kp₂.1), (kp₁.2, kp₂.2, kp₂.1)) : ProbComp _) := by
  simp [hybridRO]

/-- X-Wing's ANO-CCA in the random oracle model, from its IND-CCA (twice) and the first half's
open anonymity. -/
theorem xwing_anocca (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) :
    (xwingRO K₁ F g Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A
      ≤ (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key))
          (AnoROM.redANOR (xwingRO K₁ F g Key) true A)
        + openAnoAdvantage K₁.toScheme (redOpen K₁ F g Key A)
        + (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key))
          (AnoROM.redANOR (xwingRO K₁ F g Key) false A) := by
  rw [← wano_eq]
  exact AnoROM.ano_of_ind_wanoR _ _ (keygen_lift K₁ F g Key) A

end Ano

end XWingROM

end PQSAP
