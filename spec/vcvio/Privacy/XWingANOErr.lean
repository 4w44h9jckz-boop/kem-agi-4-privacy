/-
Privacy/XWingANOErr.lean -- the hybrid's ANO-CCA in the random oracle model, for a second KEM
whose ciphertext does not depend on the public key and a first KEM with a correctness error.

`XWingANO.lean` proves X-Wing's ANO-CCA (`XWingROM.xwing_anocca`) for `xwingRO`, whose second half
is the Diffie-Hellman KEM. Here the second half is any core KEM `K₂` whose ciphertext is a function
of its encapsulation coins alone (`KEM.CtIndep`). X25519 on bytes is such a KEM: its ciphertext is
`X25519(r, 9)` for the ephemeral scalar `r`, whatever the receiver's key; so is `dhKEM F g`
(`dhKEM_ctIndep`).

PROVED (`hyb_anocca`): for every ANO-CCA adversary `A` against `hybRO K₁ K₂ Key`, if `K₂.CtIndep`,

  ANO-CCA(A) ≤ IND-CCA(redANOR true A) + openAnoAdvantage (redOpenG A) + IND-CCA(redANOR false A),

the proof of `XWingROM.xwing_anocca` with `K₂` in place of the Diffie-Hellman KEM: the reduction
`redOpenG` draws both second-half key pairs itself, and the challenge's second ciphertext from its
own coins under either key (`wano_eq`). Nothing else is assumed of `K₂`, and nothing of `K₁`.

PROVED (`hyb_anocca_of_first`): with the two IND-CCA terms bounded by `hyb_indcca_of_first`
(`XWingErr.lean`), the route from the first half,

  ANO-CCA(A) ≤ (Adv₁(redFirst A₁) + mlHit A₁ + K₁.corrErr) + openAnoAdvantage (redOpenG A)
               + (Adv₁(redFirst A₀) + mlHit A₀ + K₁.corrErr),

for `A₁ = redANOR true A` and `A₀ = redANOR false A`: the first half's IND-CCA, its open anonymity,
twice its correctness error (once for each IND-CCA term) and the guessing terms.

PROVED, the instances at the Diffie-Hellman KEM: `openAno_dh`, the open-anonymity term of
`redOpenG` at `dhKEM F g` is that of `XWingANO.lean`'s `redOpen`; `xwing_anocca'`, the statement
of `XWingROM.xwing_anocca` derived from `hyb_anocca`; and `xwing_anocca_err`, the bound of
`hyb_anocca_of_first` at `xwingRO`, with `redOpen`, for a first half that need not be correct.

WHY THE HYPOTHESIS ON `K₂`: without it the statement is false. If `K₂`'s ciphertext contains its
public key (encapsulation returns `pk` as the ciphertext, say), the adversary that compares the
challenge's second ciphertext with the two public keys has ANO-CCA advantage `1`, whatever `K₁`
is, while the right-hand side above does not depend on `K₂`'s ciphertexts. So for an arbitrary
second KEM the bound needs a term for the second half's anonymity; `KEM.CtIndep` makes that term
`0`, and holds for X25519.

NOT PROVED: the quantum random oracle model; the oracle is classical.
-/
import Privacy.XWingErr
import Privacy.XWingANO

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

/-- A KEM whose ciphertext is a function of the encapsulation coins alone, whatever the public
key: X25519's ciphertext `r • g`, for instance. -/
def KEM.CtIndep (K : KEM) : Prop :=
  ∀ (pk pk' : K.PK) (e : K.Coins), (K.encaps pk e).2 = (K.encaps pk' e).2

/-- The Diffie-Hellman KEM's ciphertext does not depend on the public key. -/
theorem dhKEM_ctIndep (F : Type) [CommRing F] {G : Type} [AddCommGroup G] [Module F G] (g : G) :
    (dhKEM F g).CtIndep :=
  fun _ _ _ => rfl

namespace XWingErr

section Ano

variable (K₁ K₂ : KEM) [SampleableType K₁.Coins] [SampleableType K₂.Coins] [DecidableEq K₁.CT]
  [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT] [DecidableEq K₂.PK]
  [SampleableType K₁.SS] (Key : Type) [SampleableType Key]

/-- The hybrid's anonymity oracles in the random oracle model, for the first-half secret keys
`sk0` and `sk1` and the second-half key coins `d0` and `d1`: the random oracle and coins, and
decapsulation under the key the query names. With `cS = some c`, the ciphertext `c` is
refused. -/
noncomputable def anoR (sk0 sk1 : K₁.SK) (d0 d1 : K₂.Coins) (cS : Option (K₁.CT × K₂.CT)) :
    QueryImpl ((hybRO K₁ K₂ Key).ANO_CCA_oracleSpec)
      (StateT (roSpec K₁ K₂ Key).QueryCache ProbComp) :=
  QueryImpl.add (romI K₁ K₂ Key) fun bc =>
    if cS = some bc.2 then pure none
    else some <$> (roSpec K₁ K₂ Key).randomOracle
      (K₁.decaps (if bc.1 then sk1 else sk0) bc.2.1,
        K₂.decaps (K₂.keygen (if bc.1 then d1 else d0)).2 bc.2.2, bc.2.2,
        (K₂.keygen (if bc.1 then d1 else d0)).1)

omit [SampleableType K₁.SS] in
theorem anoR_pre (sk0 sk1 : K₁.SK) (d0 d1 : K₂.Coins) {α : Type}
    (oa : OracleComp (hybRO K₁ K₂ Key).ANO_CCA_oracleSpec α) :
    simulateQ (romI K₁ K₂ Key) (simulateQ ((hybRO K₁ K₂ Key).ANO_CCA_preChallengeImpl
        (sk0, (K₂.keygen d0).2, (K₂.keygen d0).1) (sk1, (K₂.keygen d1).2, (K₂.keygen d1).1)) oa)
      = simulateQ (anoR K₁ K₂ Key sk0 sk1 d0 d1 none) oa := by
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
theorem anoR_post (sk0 sk1 : K₁.SK) (d0 d1 : K₂.Coins) (cS : K₁.CT × K₂.CT) {α : Type}
    (oa : OracleComp (hybRO K₁ K₂ Key).ANO_CCA_oracleSpec α) :
    simulateQ (romI K₁ K₂ Key) (simulateQ ((hybRO K₁ K₂ Key).ANO_CCA_postChallengeImpl
        (sk0, (K₂.keygen d0).2, (K₂.keygen d0).1) (sk1, (K₂.keygen d1).2, (K₂.keygen d1).1) cS)
        oa)
      = simulateQ (anoR K₁ K₂ Key sk0 sk1 d0 d1 (some cS)) oa := by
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

/-- The reduction's oracles, against the first half's anonymity game. It runs the random oracle
itself, lazily, on its own cache, and answers a decapsulation query `(c₁, c₂)` for key `j` by
asking its own oracle for the first half's secret under key `j` at `c₁` and decapsulating `c₂`
with the second half's key `j`, which it generated. With `cS = some c`, it refuses `c`. -/
noncomputable def cImpl (d0 d1 : K₂.Coins) (cS : Option (K₁.CT × K₂.CT)) :
    QueryImpl ((hybRO K₁ K₂ Key).ANO_CCA_oracleSpec)
      (StateT (roSpec K₁ K₂ Key).QueryCache
        (OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)))) :=
  QueryImpl.add
    (QueryImpl.add (fun n => StateT.lift (liftM (unifSpec.query n : ProbComp (Fin (n + 1)))))
      fun pt => StateT.mk fun s => liftM (((roSpec K₁ K₂ Key).randomOracle pt).run s))
    fun bc => StateT.mk fun s =>
      if cS = some bc.2 then pure (none, s)
      else (query (spec := unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) (.inr (bc.1, bc.2.1)) :
          OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) (Option K₁.SS)) >>= fun o =>
        match o with
        | some k₁ => liftM ((fun z => (some z.1, z.2)) <$> ((roSpec K₁ K₂ Key).randomOracle
            (k₁, K₂.decaps (K₂.keygen (if bc.1 then d1 else d0)).2 bc.2.2, bc.2.2,
              (K₂.keygen (if bc.1 then d1 else d0)).1)).run s)
        | none => pure (none, s)

omit [SampleableType K₁.SS] in
/-- Each of the reduction's answers, under the first half's decapsulation oracles, is the
answer of the hybrid's oracles in the random oracle model. -/
theorem c_bridge (sk0 sk1 : K₁.SK) (d0 d1 : K₂.Coins) (cS : Option (K₁.CT × K₂.CT))
    (q : ((hybRO K₁ K₂ Key).ANO_CCA_oracleSpec).Domain)
    (s : (roSpec K₁ K₂ Key).QueryCache) :
    simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((cImpl K₁ K₂ Key d0 d1 cS q).run s)
      = (anoR K₁ K₂ Key sk0 sk1 d0 d1 cS q).run s := by
  rcases q with (n | pt) | ⟨j, c⟩
  · dsimp only [cImpl, anoR, QueryImpl.add]
    erw [roSim.run_apply_inl]
    exact XWingROM.ano₁_lift_run K₁ sk0 sk1 _ s
  · dsimp only [cImpl, anoR, QueryImpl.add]
    erw [XWingROM.ano₁_liftM]
    rfl
  · dsimp only [cImpl, anoR, QueryImpl.add]
    by_cases h : cS = some c
    · simp only [h, ↓reduceIte]
      erw [simulateQ_pure]
      rfl
    · simp only [h, ↓reduceIte]
      erw [simulateQ_bind, simulateQ_spec_query, XWingROM.ano₁_query, pure_bind]
      dsimp only
      erw [XWingROM.ano₁_liftM, StateT.run_map]
      rfl

omit [SampleableType K₁.SS] in
/-- The reduction's whole phase, under the first half's decapsulation oracles, runs as the
hybrid's in the random oracle model. -/
theorem c_run (sk0 sk1 : K₁.SK) (d0 d1 : K₂.Coins) (cS : Option (K₁.CT × K₂.CT)) {α : Type}
    (oa : OracleComp (hybRO K₁ K₂ Key).ANO_CCA_oracleSpec α)
    (s : (roSpec K₁ K₂ Key).QueryCache) :
    simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((simulateQ (cImpl K₁ K₂ Key d0 d1 cS) oa).run s)
      = (simulateQ (anoR K₁ K₂ Key sk0 sk1 d0 d1 cS) oa).run s :=
  simulateQ_StateT_compose _ _ _ (c_bridge K₁ K₂ Key sk0 sk1 d0 d1 cS) oa s

/-- **The reduction to the first half's open anonymity.** It draws both second-half key coins
itself and runs the hybrid's adversary on `cImpl`, carrying the random oracle's cache across the
challenge. Given the first half's challenge ciphertext `c₁`, it draws the second half's coins
`e₂`, encapsulates under key `0`'s second-half public key, and passes `(c₁, c₂)` with a uniform key;
when the second half's ciphertext does not depend on the key (`KEM.CtIndep`), `c₂` is distributed
as the challenge's under either key. It ignores the first half's key. -/
noncomputable def redOpenG (A : (hybRO K₁ K₂ Key).ANO_CCA_Adversary) :
    K₁.toScheme.ANO_CCA_Adversary where
  State := A.State × K₂.Coins × K₂.Coins × (roSpec K₁ K₂ Key).QueryCache
  preChallenge pk0 pk1 := (do
    let d0 ← (liftM ($ᵗ K₂.Coins) :
      OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) K₂.Coins)
    let d1 ← (liftM ($ᵗ K₂.Coins) :
      OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) K₂.Coins)
    let z ← (simulateQ (cImpl K₁ K₂ Key d0 d1 none)
      (A.preChallenge (pk0, (K₂.keygen d0).1) (pk1, (K₂.keygen d1).1))).run ∅
    return (z.1, d0, d1, z.2) :
      OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS))
        (A.State × K₂.Coins × K₂.Coins × (roSpec K₁ K₂ Key).QueryCache))
  postChallenge st c₁ _ := (do
    let e₂ ← (liftM ($ᵗ K₂.Coins) :
      OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) K₂.Coins)
    let kR ← (liftM ($ᵗ Key) : OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) Key)
    (simulateQ (cImpl K₁ K₂ Key st.2.1 st.2.2.1
        (some (c₁, (K₂.encaps (K₂.keygen st.2.1).1 e₂).2)))
      (A.postChallenge st.1 (c₁, (K₂.encaps (K₂.keygen st.2.1).1 e₂).2) kR)).run' st.2.2.2 :
      OracleComp (unifSpec + ((Bool × K₁.CT) →ₒ Option K₁.SS)) Bool)

omit [SampleableType K₁.SS] in
theorem redOpenG_pre_bind (A : (hybRO K₁ K₂ Key).ANO_CCA_Adversary) (sk0 sk1 : K₁.SK)
    (pk0 pk1 : K₁.PK) {β : Type} (f : (redOpenG K₁ K₂ Key A).State → ProbComp β) :
    (simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((redOpenG K₁ K₂ Key A).preChallenge pk0 pk1) >>= f)
      = (do
        let d0 ← $ᵗ K₂.Coins
        let d1 ← $ᵗ K₂.Coins
        let z ← (simulateQ (anoR K₁ K₂ Key sk0 sk1 d0 d1 none)
          (A.preChallenge (pk0, (K₂.keygen d0).1) (pk1, (K₂.keygen d1).1))).run ∅
        f (z.1, d0, d1, z.2)) := by
  have h : simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((redOpenG K₁ K₂ Key A).preChallenge pk0 pk1)
      = (do
        let d0 ← $ᵗ K₂.Coins
        let d1 ← $ᵗ K₂.Coins
        let z ← (simulateQ (anoR K₁ K₂ Key sk0 sk1 d0 d1 none)
          (A.preChallenge (pk0, (K₂.keygen d0).1) (pk1, (K₂.keygen d1).1))).run ∅
        return ((z.1, d0, d1, z.2) : (redOpenG K₁ K₂ Key A).State)) := by
    erw [simulateQ_bind, XWingROM.ano₁_liftM]
    refine bind_congr fun d0 => ?_
    erw [simulateQ_bind, XWingROM.ano₁_liftM]
    refine bind_congr fun d1 => ?_
    erw [simulateQ_bind, c_run]
    refine bind_congr fun z => ?_
    exact simulateQ_pure _ _
  rw [h]
  exact (bind_assoc _ _ _).trans (bind_congr fun d0 => (bind_assoc _ _ _).trans
    (bind_congr fun d1 => (bind_assoc _ _ _).trans (bind_congr fun z => pure_bind _ _)))

omit [SampleableType K₁.SS] in
theorem redOpenG_post (A : (hybRO K₁ K₂ Key).ANO_CCA_Adversary) (sk0 sk1 : K₁.SK)
    (st : (redOpenG K₁ K₂ Key A).State) (c₁ : K₁.CT) (k : K₁.SS) :
    simulateQ (K₁.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((redOpenG K₁ K₂ Key A).postChallenge st c₁ k)
      = (do
        let e₂ ← $ᵗ K₂.Coins
        let kR ← $ᵗ Key
        (simulateQ (anoR K₁ K₂ Key sk0 sk1 st.2.1 st.2.2.1
            (some (c₁, (K₂.encaps (K₂.keygen st.2.1).1 e₂).2)))
          (A.postChallenge st.1 (c₁, (K₂.encaps (K₂.keygen st.2.1).1 e₂).2) kR)).run'
          st.2.2.2) := by
  erw [simulateQ_bind, XWingROM.ano₁_liftM]
  refine bind_congr fun e₂ => ?_
  erw [simulateQ_bind, XWingROM.ano₁_liftM]
  refine bind_congr fun kR => ?_
  erw [StateT.run'_eq, simulateQ_map, c_run]
  rfl

/-- The hybrid's ciphertext-only anonymity experiment with the bit fixed to `b`, in the random
oracle model, after removing the oracle query whose answer the adversary never sees, with the
challenge's second ciphertext encapsulated under key `0`'s second-half public key. -/
noncomputable def wanoX (A : (hybRO K₁ K₂ Key).ANO_CCA_Adversary) (b : Bool) :
    ProbComp Bool := do
  let kc0 ← $ᵗ K₁.Coins
  let kc1 ← $ᵗ K₁.Coins
  let d0 ← $ᵗ K₂.Coins
  let d1 ← $ᵗ K₂.Coins
  let z₁ ← (simulateQ (anoR K₁ K₂ Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 d0 d1 none)
    (A.preChallenge ((K₁.keygen kc0).1, (K₂.keygen d0).1)
      ((K₁.keygen kc1).1, (K₂.keygen d1).1))).run ∅
  let e ← $ᵗ K₁.Coins
  let e₂ ← $ᵗ K₂.Coins
  let kR ← $ᵗ Key
  (simulateQ (anoR K₁ K₂ Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 d0 d1
      (some ((K₁.encaps (if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1) e).2,
        (K₂.encaps (K₂.keygen d0).1 e₂).2)))
    (A.postChallenge z₁.1
      ((K₁.encaps (if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1) e).2,
        (K₂.encaps (K₂.keygen d0).1 e₂).2) kR)).run' z₁.2

/-- The first half's experiment against the reduction is the hybrid's experiment, with the first
half's unused key drawn and dropped. -/
theorem open_eq (A : (hybRO K₁ K₂ Key).ANO_CCA_Adversary) (b : Bool) :
    𝒟[openExp K₁.toScheme (redOpenG K₁ K₂ Key A) b] = 𝒟[wanoX K₁ K₂ Key A b] := by
  unfold openExp wanoX
  simp only [KEM.toScheme, bind_assoc, pure_bind, redOpenG_pre_bind, redOpenG_post]
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun d0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun d1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
  exact OracleComp.evalDist_bind_const _ _

omit [SampleableType K₁.SS] in
/-- The hybrid's ciphertext-only anonymity experiment, run in the random oracle model, with the
oracle query of encapsulation still in it. -/
theorem rom_run (A : (hybRO K₁ K₂ Key).ANO_CCA_Adversary) (b : Bool) :
    (simulateQ (romI K₁ K₂ Key) (AnoROM.anoExpR (hybRO K₁ K₂ Key) A false b)).run' ∅
      = (do
        let kc0 ← $ᵗ K₁.Coins
        let d0 ← $ᵗ K₂.Coins
        let kc1 ← $ᵗ K₁.Coins
        let d1 ← $ᵗ K₂.Coins
        let z₁ ← (simulateQ (anoR K₁ K₂ Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 d0 d1 none)
          (A.preChallenge ((K₁.keygen kc0).1, (K₂.keygen d0).1)
            ((K₁.keygen kc1).1, (K₂.keygen d1).1))).run ∅
        let e ← $ᵗ K₁.Coins
        let e₂ ← $ᵗ K₂.Coins
        let pk := if b then ((K₁.keygen kc1).1, (K₂.keygen d1).1)
          else ((K₁.keygen kc0).1, (K₂.keygen d0).1)
        let z ← ((roSpec K₁ K₂ Key).randomOracle
          ((K₁.encaps pk.1 e).1, (K₂.encaps pk.2 e₂).1, (K₂.encaps pk.2 e₂).2, pk.2)).run z₁.2
        let kR ← $ᵗ Key
        (simulateQ (anoR K₁ K₂ Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 d0 d1
            (some ((K₁.encaps pk.1 e).2, (K₂.encaps pk.2 e₂).2)))
          (A.postChallenge z₁.1 ((K₁.encaps pk.1 e).2, (K₂.encaps pk.2 e₂).2) kR)).run' z.2) := by
  simp only [AnoROM.anoExpR, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, map_bind, bind_map_left]
  rw [keygen_run K₁ K₂ Key]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun kc0 => bind_congr fun d0 => ?_
  rw [keygen_run K₁ K₂ Key]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun kc1 => bind_congr fun d1 => ?_
  rw [anoR_pre]
  refine bind_congr fun z₁ => ?_
  rw [encaps_run K₁ K₂ Key]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun e => bind_congr fun e₂ => bind_congr fun z => bind_congr fun kR => ?_
  rw [anoR_post]
  rfl

omit [SampleableType K₁.SS] in
/-- In distribution, the oracle query of encapsulation drops out, and with `K₂.CtIndep` the
challenge's second ciphertext is the one under key `0`. -/
theorem rom_eq (hct : K₂.CtIndep) (A : (hybRO K₁ K₂ Key).ANO_CCA_Adversary) (b : Bool) :
    (ProbCompRuntime.rom (roSpec K₁ K₂ Key)).evalDist
        (AnoROM.anoExpR (hybRO K₁ K₂ Key) A false b)
      = 𝒟[wanoX K₁ K₂ Key A b] := by
  rw [ProbCompRuntime.rom_evalDist, rom_run]
  unfold wanoX
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun d0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun d1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e₂ _ => ?_
  refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kR _ => ?_
  have hpk : (if b then ((K₁.keygen kc1).1, (K₂.keygen d1).1)
      else ((K₁.keygen kc0).1, (K₂.keygen d0).1)).1
      = if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1 := by cases b <;> rfl
  have hc : (K₂.encaps (if b then ((K₁.keygen kc1).1, (K₂.keygen d1).1)
      else ((K₁.keygen kc0).1, (K₂.keygen d0).1)).2 e₂).2 = (K₂.encaps (K₂.keygen d0).1 e₂).2 :=
    hct _ _ _
  simp only [hpk, hc]
  rw [← anoR_post]
  exact AnoROM.evalDist_ro_dummy _ _ _

/-- The hybrid's anonymity from the ciphertext alone, in the random oracle model, is the first
half's open anonymity against `redOpenG`, if the second half's ciphertext does not depend on the
key. -/
theorem wano_eq (hct : K₂.CtIndep) (A : (hybRO K₁ K₂ Key).ANO_CCA_Adversary) :
    AnoROM.wanoAdvantageR (hybRO K₁ K₂ Key) A
      = openAnoAdvantage K₁.toScheme (redOpenG K₁ K₂ Key A) := by
  unfold AnoROM.wanoAdvantageR openAnoAdvantage
  rw [rom_eq K₁ K₂ Key hct, rom_eq K₁ K₂ Key hct, open_eq, open_eq]

omit [DecidableEq K₁.CT] [DecidableEq K₁.SS] [DecidableEq K₂.SS] [DecidableEq K₂.CT]
  [DecidableEq K₂.PK] [SampleableType K₁.SS] [SampleableType Key] in
/-- The hybrid's key generation makes no oracle query. -/
theorem keygen_lift :
    (hybRO K₁ K₂ Key).keygen = liftM (do
      let kp₁ ← K₁.toScheme.keygen
      let kp₂ ← K₂.toScheme.keygen
      return ((kp₁.1, kp₂.1), (kp₁.2, kp₂.2, kp₂.1)) : ProbComp _) := by
  simp [hybridRO]

/-- **The hybrid's ANO-CCA in the random oracle model**, from its IND-CCA (twice) and the first
half's open anonymity, for a second half whose ciphertext does not depend on the key. -/
theorem hyb_anocca (hct : K₂.CtIndep) (A : (hybRO K₁ K₂ Key).ANO_CCA_Adversary) :
    (hybRO K₁ K₂ Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ K₂ Key)) A
      ≤ (hybRO K₁ K₂ Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ K₂ Key))
          (AnoROM.redANOR (hybRO K₁ K₂ Key) true A)
        + openAnoAdvantage K₁.toScheme (redOpenG K₁ K₂ Key A)
        + (hybRO K₁ K₂ Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ K₂ Key))
          (AnoROM.redANOR (hybRO K₁ K₂ Key) false A) := by
  rw [← wano_eq K₁ K₂ Key hct]
  exact AnoROM.ano_of_ind_wanoR _ _ (keygen_lift K₁ K₂ Key) A

/-- **The hybrid's ANO-CCA from the route through the first half**, for any second half whose
ciphertext does not depend on the key and a first half with a correctness error:

    ANO-CCA(A) ≤ (Adv₁(redFirst A₁) + mlHit A₁ + K₁.corrErr) + openAnoAdvantage (redOpenG A)
                 + (Adv₁(redFirst A₀) + mlHit A₀ + K₁.corrErr),

with `A₁ = redANOR true A` and `A₀ = redANOR false A`. -/
theorem hyb_anocca_of_first (hct : K₂.CtIndep) (A : (hybRO K₁ K₂ Key).ANO_CCA_Adversary) :
    (hybRO K₁ K₂ Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ K₂ Key)) A
      ≤ (K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (redFirst K₁ K₂ Key (AnoROM.redANOR (hybRO K₁ K₂ Key) true A))
          + mlHit K₁ K₂ Key (AnoROM.redANOR (hybRO K₁ K₂ Key) true A) + K₁.corrErr)
        + openAnoAdvantage K₁.toScheme (redOpenG K₁ K₂ Key A)
        + (K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (redFirst K₁ K₂ Key (AnoROM.redANOR (hybRO K₁ K₂ Key) false A))
          + mlHit K₁ K₂ Key (AnoROM.redANOR (hybRO K₁ K₂ Key) false A) + K₁.corrErr) :=
  (hyb_anocca K₁ K₂ Key hct A).trans (add_le_add (add_le_add
    (hyb_indcca_of_first K₁ K₂ Key _) le_rfl) (hyb_indcca_of_first K₁ K₂ Key _))

end Ano

/-! ## The instance at X-Wing's Diffie-Hellman half -/

section DH

variable (K₁ : KEM) [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS]
  [SampleableType K₁.SS]
  (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]

/-- At the Diffie-Hellman KEM, the reduction's open-anonymity experiments are those of
`XWingANO.lean`'s `redOpen`. -/
theorem openAno_dh (A : (XWingROM.xwingRO K₁ F g Key).ANO_CCA_Adversary) :
    openAnoAdvantage K₁.toScheme (redOpenG K₁ (dhKEM F g) Key A)
      = openAnoAdvantage K₁.toScheme (XWingROM.redOpen K₁ F g Key A) := by
  unfold openAnoAdvantage
  rw [open_eq, open_eq, XWingROM.open_eq, XWingROM.open_eq]
  rfl

/-- `XWingROM.xwing_anocca`'s statement, derived from `hyb_anocca` at the Diffie-Hellman KEM. -/
theorem xwing_anocca' (A : (XWingROM.xwingRO K₁ F g Key).ANO_CCA_Adversary) :
    (XWingROM.xwingRO K₁ F g Key).ANO_CCA_Advantage
        (ProbCompRuntime.rom (XWingROM.roSpec K₁ (G := G) Key)) A
      ≤ (XWingROM.xwingRO K₁ F g Key).IND_CCA_Advantage
          (ProbCompRuntime.rom (XWingROM.roSpec K₁ (G := G) Key))
          (AnoROM.redANOR (XWingROM.xwingRO K₁ F g Key) true A)
        + openAnoAdvantage K₁.toScheme (XWingROM.redOpen K₁ F g Key A)
        + (XWingROM.xwingRO K₁ F g Key).IND_CCA_Advantage
          (ProbCompRuntime.rom (XWingROM.roSpec K₁ (G := G) Key))
          (AnoROM.redANOR (XWingROM.xwingRO K₁ F g Key) false A) := by
  rw [← openAno_dh]
  exact hyb_anocca K₁ (dhKEM F g) Key (dhKEM_ctIndep F g) A

/-- X-Wing's ANO-CCA at `xwingRO`, from the route through the first half, with a first half that
need not be correct. -/
theorem xwing_anocca_err (A : (XWingROM.xwingRO K₁ F g Key).ANO_CCA_Adversary) :
    (XWingROM.xwingRO K₁ F g Key).ANO_CCA_Advantage
        (ProbCompRuntime.rom (XWingROM.roSpec K₁ (G := G) Key)) A
      ≤ (K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (redFirst K₁ (dhKEM F g) Key (AnoROM.redANOR (XWingROM.xwingRO K₁ F g Key) true A))
          + mlHit K₁ (dhKEM F g) Key (AnoROM.redANOR (XWingROM.xwingRO K₁ F g Key) true A)
          + K₁.corrErr)
        + openAnoAdvantage K₁.toScheme (XWingROM.redOpen K₁ F g Key A)
        + (K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
            (redFirst K₁ (dhKEM F g) Key (AnoROM.redANOR (XWingROM.xwingRO K₁ F g Key) false A))
          + mlHit K₁ (dhKEM F g) Key (AnoROM.redANOR (XWingROM.xwingRO K₁ F g Key) false A)
          + K₁.corrErr) := by
  rw [← openAno_dh]
  exact hyb_anocca_of_first K₁ (dhKEM F g) Key (dhKEM_ctIndep F g) A

end DH

end XWingErr

end PQSAP
