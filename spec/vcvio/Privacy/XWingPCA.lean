/-
Privacy/XWingPCA.lean -- X-Wing's ANO-CCA in the random oracle model, from its IND-CCA, its first
half's anonymity with a plaintext-checking oracle, and a decapsulation-collision term.

`XWingANO.lean` reduces X-Wing's ciphertext-only anonymity to the first half's anonymity with the
challenge decapsulable (`openAnoAdvantage`). Here the first half only answers plaintext checks.
`pcaExp` gives the adversary both public keys, then a ciphertext encapsulated to key `b`, and an
oracle that says whether a ciphertext decapsulates to a given secret under either key, with no
query refused. This is wANO-PCA of Bao and Pan (ePrint 2026/396), with two stages in place of
one, which is equivalent when nothing is refused, and with the distance in place of their
advantage, which is half of it.

The reduction `redPCA` draws both X25519 scalars and keeps two tables: the oracle points it has
answered and the decapsulation queries it has answered. A new oracle point is matched against
the recorded decapsulation queries by plaintext checks. A decapsulation query is matched against
the answered oracle points by plaintext checks, and against earlier decapsulation queries only
when it is the same query. So two different queries `(j, (c₁, c₂))` and `(j', (c₁', c₂'))` with
one oracle point, and no answered point there, get independent answers from the reduction, where
X-Wing's oracle gives one answer. Equal oracle points have equal `c₂` and equal first-half
secrets, so the first-half pairs `(j, c₁)` and `(j', c₁')` differ and decapsulate to one secret:
a decapsulation collision of the first half. `redDC` runs the same simulation, with the challenge
encapsulated to key `b` by itself, and outputs every decapsulation query's first-half pair.
`dcAdvantage` is the probability that this list holds two distinct pairs with one
decapsulation, each under the key it names.

PROVED (`xwing_anocca_pca`): for every ANO-CCA adversary `A` against `xwingRO`,

  ANO-CCA(A) ≤ IND-CCA(redANOR true A)
    + (DC(redDC A true) + wANO-PCA(redPCA A) + DC(redDC A false))
    + IND-CCA(redANOR false A),

with DC = `dcAdvantage` and wANO-PCA = `pcaAdvantage`. The middle term bounds X-Wing's
ciphertext-only anonymity (`xwing_wano_pca`): with the bit fixed, X-Wing's experiment and the
first half's experiment against `redPCA` differ by at most the collision term (`hop_pca`). X-Wing's
oracles on the two tables (`realT`) are its oracles on one cache (`real_proj`, `joint_real_eq`).
The oracles that match decapsulation queries only exactly (`midT`) agree with them until two
recorded decapsulation queries share an oracle point (`agree`, VCVio's `AgreeUntilBad`), and that
event is a collision (`bad_coll`). Under the plaintext-checking oracle the reduction's run is
`midT`'s (`sim_run`). Nothing is assumed of X25519.

Bao and Pan's Lemma 3 states a bound of this shape for a hybrid KEM from wANO-PCA of both halves.
The bound here keeps X25519 out of the assumption, as `XWingANO.lean` does, and has the collision
term, which this reduction needs.

The collision term counts pairs under either key. A pair under key 0 and a pair under key 1 reach
one oracle point only if also `x0 • g = x1 • g`; the term does not use that, so it also charges
cross-key collisions.

`MLKEMCollision.lean` bounds the collision term for ML-KEM by the collision resistance of its
shared-secret derivation.

NOT PROVED here: a bound on the collision term (`MLKEMCollision.lean` has ML-KEM's); the quantum
random oracle model (the oracle is classical).
-/
import Privacy.XWingANO

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

/-! ## Plaintext-checking anonymity and decapsulation collisions -/

section PCA

variable (K : KEM) [SampleableType K.Coins] [DecidableEq K.SS]

/-- The plaintext-checking oracle: `(j, k, c)` asks whether `c` decapsulates to `k` under key
`j`. -/
abbrev pcoSpec := (Bool × K.SS × K.CT) →ₒ Bool

/-- Coins, and plaintext checks answered with the secret keys `sk0` and `sk1`. -/
noncomputable def pcoImpl (sk0 sk1 : K.SK) : QueryImpl (unifSpec + pcoSpec K) ProbComp :=
  QueryImpl.add unifSpec.passthrough fun q =>
    pure (decide (q.2.1 = K.decaps (if q.1 then sk1 else sk0) q.2.2))

/-- A two-stage adversary against anonymity with a plaintext-checking oracle. -/
structure PCAAdversary where
  State : Type
  preChallenge : K.PK → K.PK → OracleComp (unifSpec + pcoSpec K) State
  postChallenge : State → K.CT → OracleComp (unifSpec + pcoSpec K) Bool

/-- Anonymity with a plaintext-checking oracle and the bit fixed to `b`: the adversary sees both
public keys, then a ciphertext encapsulated to key `b`, and may check any plaintext against any
ciphertext under either key throughout. -/
noncomputable def pcaExp (B : PCAAdversary K) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ K.Coins
  let kc1 ← $ᵗ K.Coins
  let st ← simulateQ (pcoImpl K (K.keygen kc0).2 (K.keygen kc1).2)
    (B.preChallenge (K.keygen kc0).1 (K.keygen kc1).1)
  let e ← $ᵗ K.Coins
  simulateQ (pcoImpl K (K.keygen kc0).2 (K.keygen kc1).2)
    (B.postChallenge st (K.encaps (if b then (K.keygen kc1).1 else (K.keygen kc0).1) e).2)

/-- wANO-PCA as a distance: the two experiments of `pcaExp`. -/
noncomputable def pcaAdvantage (B : PCAAdversary K) : ℝ≥0∞ :=
  𝒟[pcaExp K B true].boolDist 𝒟[pcaExp K B false]

/-- An adversary that looks for a decapsulation collision: given both public keys and the
plaintext-checking oracle, it outputs a list of key-ciphertext pairs. -/
structure DCAdversary where
  run : K.PK → K.PK → OracleComp (unifSpec + pcoSpec K) (List (Bool × K.CT))

/-- Two distinct pairs of the list decapsulate, each under the key it names, to the same secret. -/
def Collides (sk0 sk1 : K.SK) (l : List (Bool × K.CT)) : Prop :=
  ∃ u ∈ l, ∃ v ∈ l, u ≠ v ∧
    K.decaps (if u.1 then sk1 else sk0) u.2 = K.decaps (if v.1 then sk1 else sk0) v.2

/-- The probability that the adversary's list holds a decapsulation collision. -/
noncomputable def dcAdvantage (B : DCAdversary K) : ℝ≥0∞ :=
  Pr{let kc0 ← $ᵗ K.Coins
     let kc1 ← $ᵗ K.Coins
     let l ← simulateQ (pcoImpl K (K.keygen kc0).2 (K.keygen kc1).2)
       (B.run (K.keygen kc0).1 (K.keygen kc1).1)}[Collides K (K.keygen kc0).2 (K.keygen kc1).2 l]

omit [SampleableType K.Coins] in
theorem pco_liftM (sk0 sk1 : K.SK) {α : Type} (oa : ProbComp α) :
    simulateQ (pcoImpl K sk0 sk1) (liftM oa : OracleComp (unifSpec + pcoSpec K) α) = oa := by
  unfold pcoImpl
  rw [QueryImpl.add_eq_hAdd, QueryImpl.simulateQ_add_liftM_left]
  simp

end PCA

/-- A monadic `List.find?`. -/
def findM {m : Type → Type} [Monad m] {α : Type} (p : α → m Bool) : List α → m (Option α)
  | [] => pure none
  | a :: l => p a >>= fun b => if b then pure (some a) else findM p l

theorem simulateQ_findM {ι : Type} {spec : OracleSpec ι} {α : Type}
    (impl : QueryImpl spec ProbComp) (p : α → OracleComp spec Bool) (q : α → Bool)
    (h : ∀ a, simulateQ impl (p a) = pure (q a)) (l : List α) :
    simulateQ impl (findM p l) = pure (l.find? q) := by
  induction l with
  | nil => exact simulateQ_pure _ _
  | cons a l ih =>
    simp only [findM, simulateQ_bind, h, pure_bind, List.find?_cons]
    cases q a
    · simpa using ih
    · simp

/-- A pointwise bound on three event computations after a common draw survives the draw. -/
theorem prEvent_bind_prop_le_add {α : Type} (mx : ProbComp α) (f g k : α → ProbComp Prop)
    (h : ∀ a, prEvent (f a) ≤ prEvent (g a) + prEvent (k a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + prEvent (mx >>= k) := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete, prEvent_bind_of_discrete,
    ← lintegral_add_left Measurable.of_discrete]
  exact lintegral_mono h

namespace XWingROM

/-- The reduction's tables: the oracle points it has answered, and the decapsulation queries it
has answered, each with its answer. -/
abbrev Tab (K₁ : KEM) (G Key : Type) :=
  List ((K₁.SS × G × G × G) × Key) × List ((Bool × (K₁.CT × G)) × Key)

section PCAX

variable (K₁ : KEM) [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS]
  (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]

/-- X-Wing's anonymity oracles. -/
abbrev xspec := (xwingRO K₁ F g Key).ANO_CCA_oracleSpec

variable (sk0 sk1 : K₁.SK) (x0 x1 : F)

/-- The oracle point at which X-Wing decapsulates the query `jc`. -/
def vp (jc : Bool × (K₁.CT × G)) : K₁.SS × G × G × G :=
  (K₁.decaps (if jc.1 then sk1 else sk0) jc.2.1, (if jc.1 then x1 else x0) • jc.2.2, jc.2.2,
    (if jc.1 then x1 else x0) • g)

/-- The oracle's value at `pt` read off the tables: an answered point, else an answered
decapsulation query at that point. -/
def roLook (s : Tab K₁ G Key) (pt : K₁.SS × G × G × G) : Option Key :=
  ((s.1.find? fun e => e.1 = pt).map Prod.snd).or
    ((s.2.find? fun e => pt = vp K₁ F g sk0 sk1 x0 x1 e.1).map Prod.snd)

/-- The answer the reduction can give to the decapsulation query `jc`: an answered point equal
to its decapsulation point, else the same query answered before. -/
def midLook (s : Tab K₁ G Key) (jc : Bool × (K₁.CT × G)) : Option Key :=
  ((s.1.find? fun e => e.1 = vp K₁ F g sk0 sk1 x0 x1 jc).map Prod.snd).or
    ((s.2.find? fun e => e.1 = jc).map Prod.snd)

/-- Coins, on any state. -/
def unifT {σ : Type} : QueryImpl unifSpec (StateT σ ProbComp) :=
  fun n => StateT.lift (unifSpec.query n : ProbComp (Fin (n + 1)))

/-- The random oracle on the tables. -/
noncomputable def roT : QueryImpl (roSpec K₁ (G := G) Key) (StateT (Tab K₁ G Key) ProbComp) :=
  fun pt => StateT.mk fun s =>
    match roLook K₁ F g Key sk0 sk1 x0 x1 s pt with
    | some v => pure (v, s)
    | none => (fun v => (v, (s.1 ++ [(pt, v)], s.2))) <$> ($ᵗ Key)

/-- Decapsulation on the tables, answering from `look` or else with a fresh key, and recording
the query. -/
noncomputable def decT (look : Tab K₁ G Key → Bool × (K₁.CT × G) → Option Key) :
    QueryImpl ((Bool × (K₁.CT × G)) →ₒ Option Key) (StateT (Tab K₁ G Key) ProbComp) :=
  fun jc => StateT.mk fun s =>
    (fun v => (some v, (s.1, s.2 ++ [(jc, v)]))) <$>
      (match look s jc with
       | some v => pure v
       | none => $ᵗ Key)

/-- X-Wing's oracles on the tables, consistent with one random oracle. -/
noncomputable def realT : QueryImpl (xspec K₁ F g Key) (StateT (Tab K₁ G Key) ProbComp) :=
  QueryImpl.add (QueryImpl.add unifT (roT K₁ F g Key sk0 sk1 x0 x1))
    (decT K₁ Key fun s jc => roLook K₁ F g Key sk0 sk1 x0 x1 s (vp K₁ F g sk0 sk1 x0 x1 jc))

/-- X-Wing's oracles as the reduction answers them: a decapsulation query matches an earlier
decapsulation query only exactly. -/
noncomputable def midT : QueryImpl (xspec K₁ F g Key) (StateT (Tab K₁ G Key) ProbComp) :=
  QueryImpl.add (QueryImpl.add unifT (roT K₁ F g Key sk0 sk1 x0 x1))
    (decT K₁ Key (midLook K₁ F g Key sk0 sk1 x0 x1))

/-- Two distinct recorded decapsulation queries at the same oracle point. -/
def bad (s : Tab K₁ G Key) : Prop :=
  ∃ e ∈ s.2, ∃ e' ∈ s.2, e.1 ≠ e'.1 ∧
    vp K₁ F g sk0 sk1 x0 x1 e.1 = vp K₁ F g sk0 sk1 x0 x1 e'.1

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType F]
  [AddCommGroup G] [DecidableEq G] in
theorem decT_run (look : Tab K₁ G Key → Bool × (K₁.CT × G) → Option Key)
    (jc : Bool × (K₁.CT × G)) (s : Tab K₁ G Key) :
    (decT K₁ Key look jc).run s = (fun v => (some v, (s.1, s.2 ++ [(jc, v)]))) <$>
      (match look s jc with
       | some v => pure v
       | none => $ᵗ Key) := rfl

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] in
theorem roT_run (pt : K₁.SS × G × G × G) (s : Tab K₁ G Key) :
    (roT K₁ F g Key sk0 sk1 x0 x1 pt).run s =
      match roLook K₁ F g Key sk0 sk1 x0 x1 s pt with
      | some v => pure (v, s)
      | none => (fun v => (v, (s.1 ++ [(pt, v)], s.2))) <$> ($ᵗ Key) := rfl

theorem unifT_run {σ : Type} (n : ℕ) (s : σ) :
    (unifT n).run s = (unifSpec.query n : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s) := rfl

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType F]
  [DecidableEq G] [SampleableType Key] in
theorem bad_mono {s s' : Tab K₁ G Key} (hs : bad K₁ F g Key sk0 sk1 x0 x1 s)
    (h : ∀ e ∈ s.2, e ∈ s'.2) : bad K₁ F g Key sk0 sk1 x0 x1 s' := by
  obtain ⟨e, he, e', he', hne, hv⟩ := hs
  exact ⟨e, h e he, e', h e' he', hne, hv⟩

theorem find?_congr {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem a hb)]

omit [SampleableType K₁.Coins] [SampleableType F] [SampleableType Key] in
/-- Outside the bad event, the oracle point of a decapsulation query is read off the tables as
the reduction reads it, unless an earlier, different query has the same point. -/
theorem look_eq_or (s : Tab K₁ G Key) (hs : ¬ bad K₁ F g Key sk0 sk1 x0 x1 s)
    (jc : Bool × (K₁.CT × G)) :
    roLook K₁ F g Key sk0 sk1 x0 x1 s (vp K₁ F g sk0 sk1 x0 x1 jc)
        = midLook K₁ F g Key sk0 sk1 x0 x1 s jc ∨
      ∃ e ∈ s.2, e.1 ≠ jc ∧ vp K₁ F g sk0 sk1 x0 x1 e.1 = vp K₁ F g sk0 sk1 x0 x1 jc := by
  unfold roLook midLook
  by_cases hex : ∃ e ∈ s.2, e.1 = jc
  · left
    obtain ⟨e₀, he₀, rfl⟩ := hex
    rw [find?_congr s.2 (fun e => decide (vp K₁ F g sk0 sk1 x0 x1 e₀.1
        = vp K₁ F g sk0 sk1 x0 x1 e.1)) (fun e => decide (e.1 = e₀.1)) fun e he => ?_]
    by_cases h : e.1 = e₀.1
    · simp [h]
    · simp only [h, decide_false, decide_eq_false_iff_not]
      exact fun hv => hs ⟨e₀, he₀, e, he, fun h' => h h'.symm, hv⟩
  · have hn : s.2.find? (fun e => decide (e.1 = jc)) = none :=
      List.find?_eq_none.2 fun e he h => hex ⟨e, he, by simpa using h⟩
    rw [hn]
    rcases hd : s.2.find? (fun e => decide (vp K₁ F g sk0 sk1 x0 x1 jc
        = vp K₁ F g sk0 sk1 x0 x1 e.1)) with _ | e
    · left; rw [hd]
    · right
      refine ⟨e, List.mem_of_find?_eq_some hd, fun h => hex ⟨e, List.mem_of_find?_eq_some hd, h⟩,
        ?_⟩
      have h1 := List.find?_some hd
      simp only [decide_eq_true_eq] at h1
      exact h1.symm

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS] [AddCommGroup G]
  [DecidableEq G] in
theorem decT_support (look : Tab K₁ G Key → Bool × (K₁.CT × G) → Option Key)
    (jc : Bool × (K₁.CT × G)) (s : Tab K₁ G Key) :
    ∀ z ∈ support ((decT K₁ Key look jc).run s), ∃ v, z = (some v, (s.1, s.2 ++ [(jc, v)])) := by
  intro z hz
  rw [decT_run] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨v, _, rfl⟩ := hz
  exact ⟨v, rfl⟩

/-- The two handlers agree until two recorded decapsulation queries share an oracle point. -/
theorem agree : QueryImpl.AgreeUntilBad (realT K₁ F g Key sk0 sk1 x0 x1)
    (midT K₁ F g Key sk0 sk1 x0 x1) (bad K₁ F g Key sk0 sk1 x0 x1) := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad fun t s hs => ?_
  rcases t with (n | pt) | jc
  · exact .inl rfl
  · exact .inl rfl
  · rcases look_eq_or K₁ F g Key sk0 sk1 x0 x1 s hs jc with h | ⟨e, he, hne, hv⟩
    · left
      dsimp only [realT, midT, QueryImpl.add]
      erw [decT_run, decT_run, h]
    · right
      dsimp only [realT, midT, QueryImpl.add]
      have hb : ∀ look, ∀ z ∈ support ((decT K₁ Key look jc).run s),
          bad K₁ F g Key sk0 sk1 x0 x1 z.2 := fun look z hz => by
        obtain ⟨v, rfl⟩ := decT_support K₁ Key look jc s z hz
        exact ⟨e, List.mem_append_left _ he, (jc, v),
          List.mem_append_right _ (List.mem_singleton.2 rfl), hne, hv⟩
      exact ⟨hb _, hb _⟩

/-- Once two recorded decapsulation queries share an oracle point, they still do. -/
theorem mid_preserves : QueryImpl.PreservesInv (midT K₁ F g Key sk0 sk1 x0 x1)
    (bad K₁ F g Key sk0 sk1 x0 x1) := by
  rintro ((n | pt) | jc) s hs z hz
  · dsimp only [midT, QueryImpl.add] at hz
    erw [unifT_run, mem_support_bind_iff] at hz
    obtain ⟨u, _, hu⟩ := hz
    erw [mem_support_pure_iff] at hu
    subst hu; exact hs
  · change z ∈ support ((roT K₁ F g Key sk0 sk1 x0 x1 pt).run s) at hz
    rw [roT_run] at hz
    split at hz
    · simp only [support_pure] at hz
      subst hz; exact hs
    · simp only [support_map] at hz
      obtain ⟨v, _, rfl⟩ := hz
      exact bad_mono K₁ F g Key sk0 sk1 x0 x1 hs fun e he => he
  · obtain ⟨v, rfl⟩ := decT_support K₁ Key _ jc s z hz
    exact bad_mono K₁ F g Key sk0 sk1 x0 x1 hs fun e he => List.mem_append_left _ he

/-! ### The tables hold the random oracle's cache -/

/-- The cache the tables stand for. -/
def cacheOf (s : Tab K₁ G Key) : (roSpec K₁ (G := G) Key).QueryCache :=
  QueryCache.ofFn fun pt => roLook K₁ F g Key sk0 sk1 x0 x1 s pt

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] [SampleableType Key] in
theorem roLook_appendD (s : Tab K₁ G Key) (jc : Bool × (K₁.CT × G)) (v : Key)
    (pt : K₁.SS × G × G × G) :
    roLook K₁ F g Key sk0 sk1 x0 x1 (s.1, s.2 ++ [(jc, v)]) pt
      = (roLook K₁ F g Key sk0 sk1 x0 x1 s pt).or
          (if pt = vp K₁ F g sk0 sk1 x0 x1 jc then some v else none) := by
  simp only [roLook, List.find?_append, List.find?_singleton, Option.map_or, Option.or_assoc]
  by_cases h : pt = vp K₁ F g sk0 sk1 x0 x1 jc <;> simp [h]

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] [SampleableType Key] in
theorem roLook_appendT (s : Tab K₁ G Key) (pt₀ : K₁.SS × G × G × G) (v : Key)
    (h₀ : roLook K₁ F g Key sk0 sk1 x0 x1 s pt₀ = none) (pt : K₁.SS × G × G × G) :
    roLook K₁ F g Key sk0 sk1 x0 x1 (s.1 ++ [(pt₀, v)], s.2) pt
      = if pt = pt₀ then some v else roLook K₁ F g Key sk0 sk1 x0 x1 s pt := by
  unfold roLook at h₀ ⊢
  rw [List.find?_append, List.find?_singleton, Option.map_or]
  by_cases h : pt = pt₀
  · subst h
    simp only [Option.or_eq_none_iff, Option.map_eq_none_iff] at h₀
    simp [h₀.1]
  · have h' : ¬ pt₀ = pt := fun e => h e.symm
    simp [h, h']

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] [SampleableType Key] in
theorem cacheOf_appendT (s : Tab K₁ G Key) (pt₀ : K₁.SS × G × G × G) (v : Key)
    (h₀ : roLook K₁ F g Key sk0 sk1 x0 x1 s pt₀ = none) :
    cacheOf K₁ F g Key sk0 sk1 x0 x1 (s.1 ++ [(pt₀, v)], s.2)
      = (cacheOf K₁ F g Key sk0 sk1 x0 x1 s).cacheQuery pt₀ v := by
  refine QueryCache.ext fun pt => ?_
  simp only [cacheOf, QueryCache.ofFn_apply, roLook_appendT K₁ F g Key sk0 sk1 x0 x1 s pt₀ v h₀]
  by_cases h : pt = pt₀
  · subst h; simp
  · simp only [h, ↓reduceIte]
    rw [QueryCache.cacheQuery_of_ne _ _ h]; rfl

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] [SampleableType Key] in
theorem cacheOf_appendD_some (s : Tab K₁ G Key) (jc : Bool × (K₁.CT × G)) (u v : Key)
    (h₀ : roLook K₁ F g Key sk0 sk1 x0 x1 s (vp K₁ F g sk0 sk1 x0 x1 jc) = some u) :
    cacheOf K₁ F g Key sk0 sk1 x0 x1 (s.1, s.2 ++ [(jc, v)])
      = cacheOf K₁ F g Key sk0 sk1 x0 x1 s := by
  refine QueryCache.ext fun pt => ?_
  simp only [cacheOf, QueryCache.ofFn_apply, roLook_appendD]
  by_cases h : pt = vp K₁ F g sk0 sk1 x0 x1 jc
  · subst h; simp [h₀]
  · simp [h, Option.or_none]

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] [SampleableType Key] in
theorem cacheOf_appendD_none (s : Tab K₁ G Key) (jc : Bool × (K₁.CT × G)) (v : Key)
    (h₀ : roLook K₁ F g Key sk0 sk1 x0 x1 s (vp K₁ F g sk0 sk1 x0 x1 jc) = none) :
    cacheOf K₁ F g Key sk0 sk1 x0 x1 (s.1, s.2 ++ [(jc, v)])
      = (cacheOf K₁ F g Key sk0 sk1 x0 x1 s).cacheQuery (vp K₁ F g sk0 sk1 x0 x1 jc) v := by
  refine QueryCache.ext fun pt => ?_
  simp only [cacheOf, QueryCache.ofFn_apply, roLook_appendD]
  by_cases h : pt = vp K₁ F g sk0 sk1 x0 x1 jc
  · subst h; simp [h₀]
  · simp only [h, ↓reduceIte, Option.or_none]
    rw [QueryCache.cacheQuery_of_ne _ _ h]; rfl

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] [SampleableType Key] in
theorem cacheOf_nil : cacheOf K₁ F g Key sk0 sk1 x0 x1 ([], []) = ∅ :=
  QueryCache.ext fun _ => rfl

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] in
theorem ro_proj (pt : K₁.SS × G × G × G) (s : Tab K₁ G Key) :
    Prod.map id (cacheOf K₁ F g Key sk0 sk1 x0 x1) <$> (roT K₁ F g Key sk0 sk1 x0 x1 pt).run s
      = ((roSpec K₁ (G := G) Key).randomOracle pt).run (cacheOf K₁ F g Key sk0 sk1 x0 x1 s) := by
  rw [roT_run, randomOracle.run_eq]
  have hc : (cacheOf K₁ F g Key sk0 sk1 x0 x1 s).toFn pt
      = roLook K₁ F g Key sk0 sk1 x0 x1 s pt := rfl
  rw [hc]
  rcases h : roLook K₁ F g Key sk0 sk1 x0 x1 s pt with _ | v
  · dsimp only
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id]
    refine bind_congr fun v => ?_
    rw [cacheOf_appendT K₁ F g Key sk0 sk1 x0 x1 s pt v h]
  · dsimp only
    simp only [map_pure, Prod.map, id]

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] in
theorem dec_proj (jc : Bool × (K₁.CT × G)) (s : Tab K₁ G Key) :
    Prod.map id (cacheOf K₁ F g Key sk0 sk1 x0 x1) <$>
        (decT K₁ Key (fun s jc => roLook K₁ F g Key sk0 sk1 x0 x1 s
          (vp K₁ F g sk0 sk1 x0 x1 jc)) jc).run s
      = (some <$> (roSpec K₁ (G := G) Key).randomOracle (vp K₁ F g sk0 sk1 x0 x1 jc)).run
          (cacheOf K₁ F g Key sk0 sk1 x0 x1 s) := by
  rw [decT_run, StateT.run_map, randomOracle.run_eq]
  have hc : (cacheOf K₁ F g Key sk0 sk1 x0 x1 s).toFn (vp K₁ F g sk0 sk1 x0 x1 jc)
      = roLook K₁ F g Key sk0 sk1 x0 x1 s (vp K₁ F g sk0 sk1 x0 x1 jc) := rfl
  rw [hc]
  rcases h : roLook K₁ F g Key sk0 sk1 x0 x1 s (vp K₁ F g sk0 sk1 x0 x1 jc) with _ | v
  · dsimp only
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id]
    refine bind_congr fun v => ?_
    rw [cacheOf_appendD_none K₁ F g Key sk0 sk1 x0 x1 s jc v h]
  · dsimp only
    simp only [map_pure, Prod.map, id]
    rw [cacheOf_appendD_some K₁ F g Key sk0 sk1 x0 x1 s jc v v h]

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] in
theorem unif_proj (n : ℕ) (s : Tab K₁ G Key) :
    Prod.map id (cacheOf K₁ F g Key sk0 sk1 x0 x1) <$> (unifT n).run s
      = (romI K₁ Key (.inl n)).run (cacheOf K₁ F g Key sk0 sk1 x0 x1 s) := by
  rw [unifT_run, roSim.run_apply_inl, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
  simp only [pure_bind, Function.comp_def, Prod.map, id]

/-- Each step on the tables is the random-oracle step on the cache they stand for. -/
theorem real_proj (t : (xspec K₁ F g Key).Domain) (s : Tab K₁ G Key) :
    Prod.map id (cacheOf K₁ F g Key sk0 sk1 x0 x1) <$> (realT K₁ F g Key sk0 sk1 x0 x1 t).run s
      = (anoR K₁ F g Key sk0 sk1 x0 x1 none t).run (cacheOf K₁ F g Key sk0 sk1 x0 x1 s) := by
  rcases t with (n | pt) | jc
  · exact unif_proj K₁ F g Key sk0 sk1 x0 x1 n s
  · exact ro_proj K₁ F g Key sk0 sk1 x0 x1 pt s
  · exact dec_proj K₁ F g Key sk0 sk1 x0 x1 jc s

/-- The decapsulation queries recorded in the tables, as first-half key-ciphertext pairs. -/
def decList (s : Tab K₁ G Key) : List (Bool × K₁.CT) :=
  s.2.map fun d => (d.1.1, d.1.2.1)

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS] [SampleableType F]
  [DecidableEq G] [SampleableType Key] in
/-- Two distinct recorded decapsulation queries at one oracle point are a decapsulation collision
of the first half. Equal points have equal X25519 ciphertexts, so the first-half pairs differ. -/
theorem bad_coll {s : Tab K₁ G Key} (hs : bad K₁ F g Key sk0 sk1 x0 x1 s) :
    Collides K₁ sk0 sk1 (decList K₁ Key s) := by
  obtain ⟨e, he, e', he', hne, hv⟩ := hs
  simp only [vp, Prod.mk.injEq] at hv
  refine ⟨(e.1.1, e.1.2.1), List.mem_map_of_mem he, (e'.1.1, e'.1.2.1),
    List.mem_map_of_mem he', fun h => hne ?_, hv.1⟩
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2 hv.2.2.1)

/-- The table-based handler consistent with one random oracle wins at most as often as the
exact-lookup handler, plus a decapsulation collision. -/
theorem real_step (oa : OracleComp (xspec K₁ F g Key) Bool) :
    prEvent ((fun z => z.1 = true) <$>
        (simulateQ (realT K₁ F g Key sk0 sk1 x0 x1) oa).run ([], []))
      ≤ prEvent ((fun z => z.1 = true) <$>
          (simulateQ (midT K₁ F g Key sk0 sk1 x0 x1) oa).run ([], []))
        + prEvent ((fun z => Collides K₁ sk0 sk1 (decList K₁ Key z.2)) <$>
          (simulateQ (midT K₁ F g Key sk0 sk1 x0 x1) oa).run ([], [])) :=
  ((agree K₁ F g Key sk0 sk1 x0 x1).prEvent_simulateQ_run_le_add_bad_right
    (mid_preserves K₁ F g Key sk0 sk1 x0 x1) oa ([], []) fun z => z.1 = true).trans
    (add_le_add le_rfl (prEvent_mono _ _ _ fun _ hz => bad_coll K₁ F g Key sk0 sk1 x0 x1 hz))

/-- The reverse: the exact-lookup handler wins at most as often as the consistent one, plus a
decapsulation collision. -/
theorem mid_step (oa : OracleComp (xspec K₁ F g Key) Bool) :
    prEvent ((fun z => z.1 = true) <$>
        (simulateQ (midT K₁ F g Key sk0 sk1 x0 x1) oa).run ([], []))
      ≤ prEvent ((fun z => z.1 = true) <$>
          (simulateQ (realT K₁ F g Key sk0 sk1 x0 x1) oa).run ([], []))
        + prEvent ((fun z => Collides K₁ sk0 sk1 (decList K₁ Key z.2)) <$>
          (simulateQ (midT K₁ F g Key sk0 sk1 x0 x1) oa).run ([], [])) :=
  ((agree K₁ F g Key sk0 sk1 x0 x1).symm.prEvent_simulateQ_run_le_add_bad_left
    (mid_preserves K₁ F g Key sk0 sk1 x0 x1) oa ([], []) fun z => z.1 = true).trans
    (add_le_add le_rfl (prEvent_mono _ _ _ fun _ hz => bad_coll K₁ F g Key sk0 sk1 x0 x1 hz))

end PCAX

section Games

variable (K₁ : KEM) [SampleableType K₁.Coins] [DecidableEq K₁.CT] [DecidableEq K₁.SS]
  (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]

/-- The decapsulation oracle with the ciphertext `cS` refused, as a rewriting of the program's
own queries. -/
noncomputable def refuse (cS : K₁.CT × G) :
    QueryImpl (xspec K₁ F g Key) (OracleComp (xspec K₁ F g Key)) :=
  QueryImpl.add (fun t => query (spec := xspec K₁ F g Key) (.inl t))
    fun jc => if cS = jc.2 then pure none else query (spec := xspec K₁ F g Key) (.inr jc)

theorem refuse_ano (sk0 sk1 : K₁.SK) (x0 x1 : F) (cS : K₁.CT × G) {α : Type}
    (oa : OracleComp (xspec K₁ F g Key) α) :
    simulateQ (anoR K₁ F g Key sk0 sk1 x0 x1 none) (simulateQ (refuse K₁ F g Key cS) oa)
      = simulateQ (anoR K₁ F g Key sk0 sk1 x0 x1 (some cS)) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | jc)
  · dsimp only [refuse, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [refuse, anoR, QueryImpl.add]
    by_cases h : cS = jc.2
    · simp only [h, ↓reduceIte]
      exact simulateQ_pure _ _
    · have h' : ¬ (some cS = some jc.2) := fun e => h (Option.some_injective _ e)
      simp only [h, h', ↓reduceIte, reduceCtorEq]
      erw [simulateQ_spec_query]
      rfl

/-- The adversary's two stages as one program, with the challenge ciphertext refused in the
second. -/
noncomputable def prog (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (pk0 pk1 : K₁.PK × G)
    (cS : K₁.CT × G) (kR : Key) : OracleComp (xspec K₁ F g Key) Bool :=
  A.preChallenge pk0 pk1 >>= fun st =>
    simulateQ (refuse K₁ F g Key cS) (A.postChallenge st cS kR)

omit [DecidableEq K₁.SS] [SampleableType Key] in
theorem prog_run {σ : Type} (H : QueryImpl (xspec K₁ F g Key) (StateT σ ProbComp))
    (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (pk0 pk1 : K₁.PK × G) (cS : K₁.CT × G)
    (kR : Key) (s0 : σ) :
    (simulateQ H (prog K₁ F g Key A pk0 pk1 cS kR)).run s0
      = (simulateQ H (A.preChallenge pk0 pk1)).run s0 >>= fun z =>
          (simulateQ H (simulateQ (refuse K₁ F g Key cS) (A.postChallenge z.1 cS kR))).run z.2 := by
  simp only [prog, simulateQ_bind, StateT.run_bind]

/-- The experiment for a family of handlers `H`, in the order of `wanoX`: the challenge and the
uniform key are drawn after the first stage. The result is `obs`, read off the final output and
state with the first half's secret keys. -/
noncomputable def seqG {σ β : Type}
    (H : K₁.SK → K₁.SK → F → F → QueryImpl (xspec K₁ F g Key) (StateT σ ProbComp)) (s0 : σ)
    (obs : K₁.SK → K₁.SK → Bool × σ → β) (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary)
    (b : Bool) : ProbComp β := do
  let kc0 ← $ᵗ K₁.Coins
  let kc1 ← $ᵗ K₁.Coins
  let x0 ← $ᵗ F
  let x1 ← $ᵗ F
  let z ← (simulateQ (H (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1)
    (A.preChallenge ((K₁.keygen kc0).1, x0 • g) ((K₁.keygen kc1).1, x1 • g))).run s0
  let e ← $ᵗ K₁.Coins
  let r ← $ᵗ F
  let kR ← $ᵗ Key
  obs (K₁.keygen kc0).2 (K₁.keygen kc1).2 <$>
    (simulateQ (H (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1)
      (simulateQ (refuse K₁ F g Key
          ((K₁.encaps (if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1) e).2, r • g))
        (A.postChallenge z.1
          ((K₁.encaps (if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1) e).2, r • g)
          kR))).run z.2

/-- The same experiment with every draw first. -/
noncomputable def jointG {σ β : Type}
    (H : K₁.SK → K₁.SK → F → F → QueryImpl (xspec K₁ F g Key) (StateT σ ProbComp)) (s0 : σ)
    (obs : K₁.SK → K₁.SK → Bool × σ → β) (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary)
    (b : Bool) : ProbComp β := do
  let kc0 ← $ᵗ K₁.Coins
  let kc1 ← $ᵗ K₁.Coins
  let x0 ← $ᵗ F
  let x1 ← $ᵗ F
  let e ← $ᵗ K₁.Coins
  let r ← $ᵗ F
  let kR ← $ᵗ Key
  obs (K₁.keygen kc0).2 (K₁.keygen kc1).2 <$>
    ((simulateQ (H (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1)
      (A.preChallenge ((K₁.keygen kc0).1, x0 • g) ((K₁.keygen kc1).1, x1 • g))).run s0 >>= fun z =>
    (simulateQ (H (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1)
      (simulateQ (refuse K₁ F g Key
          ((K₁.encaps (if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1) e).2, r • g))
        (A.postChallenge z.1
          ((K₁.encaps (if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1) e).2, r • g)
          kR))).run z.2)

omit [DecidableEq K₁.SS] in
/-- Drawing the challenge and the uniform key before the first stage changes nothing. -/
theorem seq_eq_joint {σ β : Type} [MeasurableSpace β]
    (H : K₁.SK → K₁.SK → F → F → QueryImpl (xspec K₁ F g Key) (StateT σ ProbComp)) (s0 : σ)
    (obs : K₁.SK → K₁.SK → Bool × σ → β) (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary)
    (b : Bool) :
    𝒟[seqG K₁ F g Key H s0 obs A b] = 𝒟[jointG K₁ F g Key H s0 obs A b] := by
  unfold seqG jointG
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun x0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun x1 _ => ?_
  simp only [map_bind]
  refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
  refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
  exact evalDist_bind_bind_swap_of_uniform _ _ _

/-- `wanoX` is the experiment for X-Wing's cache-based handler. -/
theorem wanoX_eq_seq (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    wanoX K₁ F g Key A b
      = seqG K₁ F g Key (fun sk0 sk1 x0 x1 => anoR K₁ F g Key sk0 sk1 x0 x1 none) ∅
          (fun _ _ z => z.1) A b := by
  unfold wanoX seqG
  refine bind_congr fun kc0 => bind_congr fun kc1 => bind_congr fun x0 => bind_congr fun x1 =>
    bind_congr fun z => bind_congr fun e => bind_congr fun r => bind_congr fun kR => ?_
  rw [refuse_ano, StateT.run'_eq]

/-- The table-based handler and X-Wing's cache-based handler give the same experiment. -/
theorem joint_real_eq (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    jointG K₁ F g Key (fun sk0 sk1 x0 x1 => anoR K₁ F g Key sk0 sk1 x0 x1 none) ∅
        (fun _ _ z => z.1) A b
      = jointG K₁ F g Key (fun sk0 sk1 x0 x1 => realT K₁ F g Key sk0 sk1 x0 x1) ([], [])
          (fun _ _ z => z.1) A b := by
  unfold jointG
  refine bind_congr fun kc0 => bind_congr fun kc1 => bind_congr fun x0 => bind_congr fun x1 =>
    bind_congr fun e => bind_congr fun r => bind_congr fun kR => ?_
  rw [← prog_run K₁ F g Key _ A, ← prog_run K₁ F g Key _ A]
  have h := run'_simulateQ_eq_of_query_map_eq (α := Bool)
    (realT K₁ F g Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1)
    (anoR K₁ F g Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1 none)
    (cacheOf K₁ F g Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1)
    (real_proj K₁ F g Key (K₁.keygen kc0).2 (K₁.keygen kc1).2 x0 x1)
    (prog K₁ F g Key A ((K₁.keygen kc0).1, x0 • g) ((K₁.keygen kc1).1, x1 • g)
      ((K₁.encaps (if b then (K₁.keygen kc1).1 else (K₁.keygen kc0).1) e).2, r • g) kR) ([], [])
  rw [StateT.run'_eq, StateT.run'_eq, cacheOf_nil] at h
  exact h.symm

/-! ### The reduction against the plaintext-checking oracle -/

/-- One plaintext check decides whether the oracle point `pt` is the decapsulation point of the
query `jc`; the X25519 half the reduction computes with its own scalars. -/
noncomputable def chk (x0 x1 : F) (jc : Bool × (K₁.CT × G)) (pt : K₁.SS × G × G × G) :
    OracleComp (unifSpec + pcoSpec K₁) Bool :=
  (query (spec := unifSpec + pcoSpec K₁) (.inr (jc.1, pt.1, jc.2.1))) >>= fun c =>
    pure (c && decide (pt.2 = ((if jc.1 then x1 else x0) • jc.2.2, jc.2.2,
      (if jc.1 then x1 else x0) • g)))

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] [SampleableType Key] in
theorem chk_pco (sk0 sk1 : K₁.SK) (x0 x1 : F) (jc : Bool × (K₁.CT × G))
    (pt : K₁.SS × G × G × G) :
    simulateQ (pcoImpl K₁ sk0 sk1) (chk K₁ F g x0 x1 jc pt)
      = pure (decide (pt = vp K₁ F g sk0 sk1 x0 x1 jc)) := by
  unfold chk
  erw [simulateQ_bind, simulateQ_spec_query]
  change (pure _ >>= fun c => simulateQ _ (pure _)) = _
  rw [pure_bind, simulateQ_pure]
  congr 1

/-- The reduction's random oracle on the tables: it reads an oracle point off a recorded
decapsulation query by plaintext checks. -/
noncomputable def simRO (x0 x1 : F) :
    QueryImpl (roSpec K₁ (G := G) Key)
      (StateT (Tab K₁ G Key) (OracleComp (unifSpec + pcoSpec K₁))) :=
  fun pt => StateT.mk fun s =>
    (Option.map Prod.snd <$> findM (fun e => chk K₁ F g x0 x1 e.1 pt) s.2) >>= fun o =>
      match ((s.1.find? fun e => e.1 = pt).map Prod.snd).or o with
      | some v => pure (v, s)
      | none => (fun v => (v, (s.1 ++ [(pt, v)], s.2))) <$>
          (liftM ($ᵗ Key) : OracleComp (unifSpec + pcoSpec K₁) Key)

/-- The reduction's decapsulation on the tables: it reads a decapsulation query off an answered
oracle point by plaintext checks, and matches it against earlier ones only exactly. -/
noncomputable def simDec (x0 x1 : F) :
    QueryImpl ((Bool × (K₁.CT × G)) →ₒ Option Key)
      (StateT (Tab K₁ G Key) (OracleComp (unifSpec + pcoSpec K₁))) :=
  fun jc => StateT.mk fun s =>
    (Option.map Prod.snd <$> findM (fun e => chk K₁ F g x0 x1 jc e.1) s.1) >>= fun o =>
      (fun v => (some v, (s.1, s.2 ++ [(jc, v)]))) <$>
        (match o.or ((s.2.find? fun e => e.1 = jc).map Prod.snd) with
         | some v => pure v
         | none => (liftM ($ᵗ Key) : OracleComp (unifSpec + pcoSpec K₁) Key))

/-- The reduction's oracles, as a VCVio program against the plaintext-checking game. -/
noncomputable def simImpl (x0 x1 : F) :
    QueryImpl (xspec K₁ F g Key) (StateT (Tab K₁ G Key) (OracleComp (unifSpec + pcoSpec K₁))) :=
  QueryImpl.add
    (QueryImpl.add (fun n => StateT.lift (liftM (unifSpec.query n : ProbComp (Fin (n + 1)))))
      (simRO K₁ F g Key x0 x1))
    (simDec K₁ F g Key x0 x1)

omit [SampleableType K₁.Coins] [DecidableEq K₁.CT] [SampleableType F] in
theorem simRO_bridge (sk0 sk1 : K₁.SK) (x0 x1 : F) (pt : K₁.SS × G × G × G)
    (s : Tab K₁ G Key) :
    simulateQ (pcoImpl K₁ sk0 sk1) ((simRO K₁ F g Key x0 x1 pt).run s)
      = (roT K₁ F g Key sk0 sk1 x0 x1 pt).run s := by
  rw [roT_run]
  change simulateQ _ ((Option.map Prod.snd <$> findM _ s.2) >>= _) = _
  rw [simulateQ_bind, simulateQ_map,
    simulateQ_findM (pcoImpl K₁ sk0 sk1)
      (fun e : (Bool × (K₁.CT × G)) × Key => chk K₁ F g x0 x1 e.1 pt)
      (fun e => decide (pt = vp K₁ F g sk0 sk1 x0 x1 e.1))
      (fun e => chk_pco K₁ F g sk0 sk1 x0 x1 e.1 pt), map_pure, pure_bind]
  unfold roLook
  split
  · next _ v h =>
    split
    · next _ v' h' => rw [h] at h'; cases h'; exact simulateQ_pure _ _
    · next _ h' => rw [h] at h'; cases h'
  · next _ h =>
    split
    · next _ v' h' => rw [h] at h'; cases h'
    · rw [simulateQ_map, pco_liftM]

omit [SampleableType K₁.Coins] [SampleableType F] in
theorem simDec_bridge (sk0 sk1 : K₁.SK) (x0 x1 : F) (jc : Bool × (K₁.CT × G))
    (s : Tab K₁ G Key) :
    simulateQ (pcoImpl K₁ sk0 sk1) ((simDec K₁ F g Key x0 x1 jc).run s)
      = (decT K₁ Key (midLook K₁ F g Key sk0 sk1 x0 x1) jc).run s := by
  rw [decT_run]
  change simulateQ _ ((Option.map Prod.snd <$> findM _ s.1) >>= _) = _
  rw [simulateQ_bind, simulateQ_map,
    simulateQ_findM (pcoImpl K₁ sk0 sk1)
      (fun e : (K₁.SS × G × G × G) × Key => chk K₁ F g x0 x1 jc e.1)
      (fun e => decide (e.1 = vp K₁ F g sk0 sk1 x0 x1 jc))
      (fun e => chk_pco K₁ F g sk0 sk1 x0 x1 jc e.1), map_pure, pure_bind,
    simulateQ_map]
  unfold midLook
  congr 1
  split
  · next _ v h =>
    split
    · next _ v' h' => rw [h] at h'; cases h'; exact simulateQ_pure _ _
    · next _ h' => rw [h] at h'; cases h'
  · next _ h =>
    split
    · next _ v' h' => rw [h] at h'; cases h'
    · rw [pco_liftM]

/-- Each of the reduction's answers, under the plaintext-checking oracle, is the exact-lookup
handler's answer. -/
theorem sim_bridge (sk0 sk1 : K₁.SK) (x0 x1 : F) (q : (xspec K₁ F g Key).Domain)
    (s : Tab K₁ G Key) :
    simulateQ (pcoImpl K₁ sk0 sk1) ((simImpl K₁ F g Key x0 x1 q).run s)
      = (midT K₁ F g Key sk0 sk1 x0 x1 q).run s := by
  rcases q with (n | pt) | jc
  · dsimp only [simImpl, midT, QueryImpl.add]
    erw [unifT_run, StateT.run_lift, simulateQ_bind, pco_liftM]
    exact bind_congr fun u => simulateQ_pure _ _
  · exact simRO_bridge K₁ F g Key sk0 sk1 x0 x1 pt s
  · exact simDec_bridge K₁ F g Key sk0 sk1 x0 x1 jc s

/-- The reduction's whole run, under the plaintext-checking oracle, is the exact-lookup
handler's. -/
theorem sim_run (sk0 sk1 : K₁.SK) (x0 x1 : F) {α : Type}
    (oa : OracleComp (xspec K₁ F g Key) α) (s : Tab K₁ G Key) :
    simulateQ (pcoImpl K₁ sk0 sk1) ((simulateQ (simImpl K₁ F g Key x0 x1) oa).run s)
      = (simulateQ (midT K₁ F g Key sk0 sk1 x0 x1) oa).run s :=
  simulateQ_StateT_compose _ _ _ (sim_bridge K₁ F g Key sk0 sk1 x0 x1) oa s

/-! ### The reductions -/

/-- The reduction to the first half's anonymity with a plaintext-checking oracle. It draws both
X25519 scalars, runs the X-Wing adversary on `simImpl` with the tables carried across the
challenge, and given the first half's challenge ciphertext `c₁` draws `r` and passes `(c₁, r • g)`
with a uniform key. -/
noncomputable def redPCA (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) : PCAAdversary K₁ where
  State := A.State × F × F × Tab K₁ G Key
  preChallenge pk0 pk1 := (do
    let x0 ← (liftM ($ᵗ F) : OracleComp (unifSpec + pcoSpec K₁) F)
    let x1 ← (liftM ($ᵗ F) : OracleComp (unifSpec + pcoSpec K₁) F)
    let z ← (simulateQ (simImpl K₁ F g Key x0 x1)
      (A.preChallenge (pk0, x0 • g) (pk1, x1 • g))).run ([], [])
    return (z.1, x0, x1, z.2) :
      OracleComp (unifSpec + pcoSpec K₁) (A.State × F × F × Tab K₁ G Key))
  postChallenge st c₁ := (do
    let r ← (liftM ($ᵗ F) : OracleComp (unifSpec + pcoSpec K₁) F)
    let kR ← (liftM ($ᵗ Key) : OracleComp (unifSpec + pcoSpec K₁) Key)
    (simulateQ (simImpl K₁ F g Key st.2.1 st.2.2.1)
      (simulateQ (refuse K₁ F g Key (c₁, r • g))
        (A.postChallenge st.1 (c₁, r • g) kR))).run' st.2.2.2 :
      OracleComp (unifSpec + pcoSpec K₁) Bool)

/-- The reduction's first stage, under the plaintext-checking oracle. -/
theorem redPCA_pre (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (sk0 sk1 : K₁.SK)
    (pk0 pk1 : K₁.PK) :
    simulateQ (pcoImpl K₁ sk0 sk1) ((redPCA K₁ F g Key A).preChallenge pk0 pk1)
      = (do
        let x0 ← $ᵗ F
        let x1 ← $ᵗ F
        let z ← (simulateQ (midT K₁ F g Key sk0 sk1 x0 x1)
          (A.preChallenge (pk0, x0 • g) (pk1, x1 • g))).run ([], [])
        return ((z.1, x0, x1, z.2) : (redPCA K₁ F g Key A).State)) := by
  erw [simulateQ_bind, pco_liftM]
  refine bind_congr fun x0 => ?_
  erw [simulateQ_bind, pco_liftM]
  refine bind_congr fun x1 => ?_
  erw [simulateQ_bind, sim_run]
  refine bind_congr fun z => ?_
  exact simulateQ_pure _ _

/-- The reduction's second stage, under the plaintext-checking oracle. -/
theorem redPCA_post (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (sk0 sk1 : K₁.SK)
    (st : (redPCA K₁ F g Key A).State) (c₁ : K₁.CT) :
    simulateQ (pcoImpl K₁ sk0 sk1) ((redPCA K₁ F g Key A).postChallenge st c₁)
      = (do
        let r ← $ᵗ F
        let kR ← $ᵗ Key
        Prod.fst <$> (simulateQ (midT K₁ F g Key sk0 sk1 st.2.1 st.2.2.1)
          (simulateQ (refuse K₁ F g Key (c₁, r • g))
            (A.postChallenge st.1 (c₁, r • g) kR))).run st.2.2.2) := by
  erw [simulateQ_bind, pco_liftM]
  refine bind_congr fun r => ?_
  erw [simulateQ_bind, pco_liftM]
  refine bind_congr fun kR => ?_
  erw [StateT.run'_eq, simulateQ_map, sim_run]

/-- The first half's plaintext-checking experiment against the reduction is the experiment for
the exact-lookup handler. -/
theorem pca_eq_seq (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    pcaExp K₁ (redPCA K₁ F g Key A) b
      = seqG K₁ F g Key (fun sk0 sk1 x0 x1 => midT K₁ F g Key sk0 sk1 x0 x1) ([], [])
          (fun _ _ z => z.1) A b := by
  unfold pcaExp seqG
  refine bind_congr fun kc0 => bind_congr fun kc1 => ?_
  rw [redPCA_pre]
  refine (bind_assoc _ _ _).trans (bind_congr fun x0 => (bind_assoc _ _ _).trans
    (bind_congr fun x1 => (bind_assoc _ _ _).trans (bind_congr fun z => ?_)))
  exact (pure_bind _ _).trans (bind_congr fun e =>
    redPCA_post K₁ F g Key A _ _ (z.1, x0, x1, z.2) _)

/-- The collision finder: it runs the X-Wing adversary as `redPCA` does, encapsulating the
challenge to key `b` itself, and outputs the first-half key-ciphertext pairs of every
decapsulation query. -/
noncomputable def redDC (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    DCAdversary K₁ where
  run pk0 pk1 := do
    let x0 ← (liftM ($ᵗ F) : OracleComp (unifSpec + pcoSpec K₁) F)
    let x1 ← (liftM ($ᵗ F) : OracleComp (unifSpec + pcoSpec K₁) F)
    let z ← (simulateQ (simImpl K₁ F g Key x0 x1)
      (A.preChallenge (pk0, x0 • g) (pk1, x1 • g))).run ([], [])
    let e ← (liftM ($ᵗ K₁.Coins) : OracleComp (unifSpec + pcoSpec K₁) K₁.Coins)
    let r ← (liftM ($ᵗ F) : OracleComp (unifSpec + pcoSpec K₁) F)
    let kR ← (liftM ($ᵗ Key) : OracleComp (unifSpec + pcoSpec K₁) Key)
    let z' ← (simulateQ (simImpl K₁ F g Key x0 x1)
      (simulateQ (refuse K₁ F g Key ((K₁.encaps (if b then pk1 else pk0) e).2, r • g))
        (A.postChallenge z.1 ((K₁.encaps (if b then pk1 else pk0) e).2, r • g) kR))).run z.2
    return decList K₁ Key z'.2

/-- The collision finder, under the plaintext-checking oracle. -/
theorem redDC_run (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) (sk0 sk1 : K₁.SK)
    (pk0 pk1 : K₁.PK) :
    simulateQ (pcoImpl K₁ sk0 sk1) ((redDC K₁ F g Key A b).run pk0 pk1)
      = (do
        let x0 ← $ᵗ F
        let x1 ← $ᵗ F
        let z ← (simulateQ (midT K₁ F g Key sk0 sk1 x0 x1)
          (A.preChallenge (pk0, x0 • g) (pk1, x1 • g))).run ([], [])
        let e ← $ᵗ K₁.Coins
        let r ← $ᵗ F
        let kR ← $ᵗ Key
        let z' ← (simulateQ (midT K₁ F g Key sk0 sk1 x0 x1)
          (simulateQ (refuse K₁ F g Key ((K₁.encaps (if b then pk1 else pk0) e).2, r • g))
            (A.postChallenge z.1 ((K₁.encaps (if b then pk1 else pk0) e).2, r • g) kR))).run z.2
        return decList K₁ Key z'.2) := by
  erw [simulateQ_bind, pco_liftM]
  refine bind_congr fun x0 => ?_
  erw [simulateQ_bind, pco_liftM]
  refine bind_congr fun x1 => ?_
  erw [simulateQ_bind, sim_run]
  refine bind_congr fun z => ?_
  erw [simulateQ_bind, pco_liftM]
  refine bind_congr fun e => ?_
  erw [simulateQ_bind, pco_liftM]
  refine bind_congr fun r => ?_
  erw [simulateQ_bind, pco_liftM]
  refine bind_congr fun kR => ?_
  erw [simulateQ_bind, sim_run]
  refine bind_congr fun z' => ?_
  exact simulateQ_pure _ _

/-- The collision term is an event of the experiment for the exact-lookup handler. -/
theorem dc_eq (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    dcAdvantage K₁ (redDC K₁ F g Key A b)
      = prEvent (seqG K₁ F g Key (fun sk0 sk1 x0 x1 => midT K₁ F g Key sk0 sk1 x0 x1) ([], [])
          (fun sk0 sk1 z => Collides K₁ sk0 sk1 (decList K₁ Key z.2)) A b) := by
  unfold dcAdvantage seqG
  congr 1
  refine bind_congr fun kc0 => bind_congr fun kc1 => ?_
  rw [redDC_run]
  simp only [map_bind, bind_pure_comp, Functor.map_map]

/-! ### The bound -/

omit [DecidableEq K₁.SS] in
/-- A map of the result is a map of the observation. -/
theorem map_jointG {σ β γ : Type}
    (H : K₁.SK → K₁.SK → F → F → QueryImpl (xspec K₁ F g Key) (StateT σ ProbComp)) (s0 : σ)
    (obs : K₁.SK → K₁.SK → Bool × σ → β) (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary)
    (b : Bool) (f : β → γ) :
    f <$> jointG K₁ F g Key H s0 obs A b
      = jointG K₁ F g Key H s0 (fun sk0 sk1 z => f (obs sk0 sk1 z)) A b := by
  simp only [jointG, map_bind, Functor.map_map]

omit [DecidableEq K₁.SS] in
/-- The adversary's win in the all-draws-first experiment, as an event. -/
theorem joint_win {σ : Type}
    (H : K₁.SK → K₁.SK → F → F → QueryImpl (xspec K₁ F g Key) (StateT σ ProbComp)) (s0 : σ)
    (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    𝒟[jointG K₁ F g Key H s0 (fun _ _ z => z.1) A b] {true}
      = prEvent (jointG K₁ F g Key H s0 (fun _ _ z => z.1 = true) A b) := by
  rw [← prEvent_eq_evalDist_singleton, map_jointG]

omit [DecidableEq K₁.SS] in
/-- A bound per draw on the runs of the two-stage program bounds the experiments. -/
theorem joint_le {σ₁ σ₂ σ₃ : Type}
    (H₁ : K₁.SK → K₁.SK → F → F → QueryImpl (xspec K₁ F g Key) (StateT σ₁ ProbComp)) (s₁ : σ₁)
    (o₁ : K₁.SK → K₁.SK → Bool × σ₁ → Prop)
    (H₂ : K₁.SK → K₁.SK → F → F → QueryImpl (xspec K₁ F g Key) (StateT σ₂ ProbComp)) (s₂ : σ₂)
    (o₂ : K₁.SK → K₁.SK → Bool × σ₂ → Prop)
    (H₃ : K₁.SK → K₁.SK → F → F → QueryImpl (xspec K₁ F g Key) (StateT σ₃ ProbComp)) (s₃ : σ₃)
    (o₃ : K₁.SK → K₁.SK → Bool × σ₃ → Prop)
    (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool)
    (h : ∀ (sk0 sk1 : K₁.SK) (x0 x1 : F) (oa : OracleComp (xspec K₁ F g Key) Bool),
      prEvent (o₁ sk0 sk1 <$> (simulateQ (H₁ sk0 sk1 x0 x1) oa).run s₁)
        ≤ prEvent (o₂ sk0 sk1 <$> (simulateQ (H₂ sk0 sk1 x0 x1) oa).run s₂)
          + prEvent (o₃ sk0 sk1 <$> (simulateQ (H₃ sk0 sk1 x0 x1) oa).run s₃)) :
    prEvent (jointG K₁ F g Key H₁ s₁ o₁ A b)
      ≤ prEvent (jointG K₁ F g Key H₂ s₂ o₂ A b) + prEvent (jointG K₁ F g Key H₃ s₃ o₃ A b) := by
  unfold jointG
  refine prEvent_bind_prop_le_add _ _ _ _ fun kc0 => ?_
  refine prEvent_bind_prop_le_add _ _ _ _ fun kc1 => ?_
  refine prEvent_bind_prop_le_add _ _ _ _ fun x0 => ?_
  refine prEvent_bind_prop_le_add _ _ _ _ fun x1 => ?_
  refine prEvent_bind_prop_le_add _ _ _ _ fun e => ?_
  refine prEvent_bind_prop_le_add _ _ _ _ fun r => ?_
  refine prEvent_bind_prop_le_add _ _ _ _ fun kR => ?_
  rw [← prog_run K₁ F g Key _ A, ← prog_run K₁ F g Key _ A, ← prog_run K₁ F g Key _ A]
  exact h _ _ _ _ _

/-- The collision term as an event of the all-draws-first experiment. -/
theorem coll_eq (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    dcAdvantage K₁ (redDC K₁ F g Key A b)
      = prEvent (jointG K₁ F g Key (fun sk0 sk1 x0 x1 => midT K₁ F g Key sk0 sk1 x0 x1) ([], [])
          (fun sk0 sk1 z => Collides K₁ sk0 sk1 (decList K₁ Key z.2)) A b) := by
  rw [dc_eq, prEvent_def, prEvent_def, seq_eq_joint]

/-- With the bit fixed, X-Wing's ciphertext-only experiment and the first half's
plaintext-checking experiment against `redPCA` differ by at most the collision term. -/
theorem hop_pca (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) (b : Bool) :
    𝒟[wanoX K₁ F g Key A b].boolDist 𝒟[pcaExp K₁ (redPCA K₁ F g Key A) b]
      ≤ dcAdvantage K₁ (redDC K₁ F g Key A b) := by
  unfold Measure.boolDist
  rw [wanoX_eq_seq, seq_eq_joint, joint_real_eq, joint_win, pca_eq_seq, seq_eq_joint, joint_win,
    coll_eq, ENNReal.absDiff_le_iff]
  exact ⟨joint_le K₁ F g Key _ _ _ _ _ _ _ _ _ A b fun sk0 sk1 x0 x1 oa =>
      real_step K₁ F g Key sk0 sk1 x0 x1 oa,
    joint_le K₁ F g Key _ _ _ _ _ _ _ _ _ A b fun sk0 sk1 x0 x1 oa =>
      mid_step K₁ F g Key sk0 sk1 x0 x1 oa⟩

/-- X-Wing's anonymity from the ciphertext alone, in the random oracle model, from the first
half's anonymity with a plaintext-checking oracle and two decapsulation-collision terms. -/
theorem xwing_wano_pca (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) :
    AnoROM.wanoAdvantageR (xwingRO K₁ F g Key) A
      ≤ dcAdvantage K₁ (redDC K₁ F g Key A true) + pcaAdvantage K₁ (redPCA K₁ F g Key A)
        + dcAdvantage K₁ (redDC K₁ F g Key A false) := by
  unfold AnoROM.wanoAdvantageR pcaAdvantage
  rw [rom_eq, rom_eq]
  refine (Measure.boolDist_triangle _ 𝒟[pcaExp K₁ (redPCA K₁ F g Key A) false] _).trans ?_
  refine add_le_add ((Measure.boolDist_triangle _ 𝒟[pcaExp K₁ (redPCA K₁ F g Key A) true] _).trans
    (add_le_add (hop_pca K₁ F g Key A true) le_rfl)) ?_
  rw [Measure.boolDist_comm]
  exact hop_pca K₁ F g Key A false

/-- X-Wing's ANO-CCA in the random oracle model, from its IND-CCA (twice), the first half's
anonymity with a plaintext-checking oracle, and two decapsulation-collision terms. -/
theorem xwing_anocca_pca (A : (xwingRO K₁ F g Key).ANO_CCA_Adversary) :
    (xwingRO K₁ F g Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A
      ≤ (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key))
          (AnoROM.redANOR (xwingRO K₁ F g Key) true A)
        + (dcAdvantage K₁ (redDC K₁ F g Key A true) + pcaAdvantage K₁ (redPCA K₁ F g Key A)
          + dcAdvantage K₁ (redDC K₁ F g Key A false))
        + (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key))
          (AnoROM.redANOR (xwingRO K₁ F g Key) false A) :=
  (AnoROM.ano_of_ind_wanoR _ _ (keygen_lift K₁ F g Key) A).trans
    (add_le_add (add_le_add le_rfl (xwing_wano_pca K₁ F g Key A)) le_rfl)

end Games

end XWingROM

end PQSAP
