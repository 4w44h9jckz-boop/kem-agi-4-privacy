/-
Privacy/SaltedFOSim.lean -- answering `saltedFO`'s decapsulation queries without the secret key,
in the classical random oracle model.

For a key pair `(pk, sk)` and rejection seed `s`, `realImpl` answers a program's queries to
uniform sampling, the random oracle and decapsulation as the IND-CCA game does. `simImpl`
answers decapsulation of `(c, salt)` from the oracle's table alone: it looks for an entry
`(pk, u, salt) ↦ (r, k, _)` with `enc pk u r = c` and keys with its `k`, and with `s` if there
is none. It does not use `sk`.

The decapsulation simulation theorem `decaps_sim` (Privacy/SaltedFODecaps.lean) bounds the
total variation between the outputs of the two runs, for every program making at most `qG`
queries to the first oracle (`(pk, u, salt)` points) and at most `qD` decapsulation queries, by

  δ * (qG + qD) + γ * qD

where `δ` bounds, for every message, the probability that decrypting its encryption under `pk`
with uniform coins fails, and `γ` bounds the probability that encrypting any message with
uniform coins gives any fixed ciphertext (the spread of `enc pk`).

This file holds the games and the steps that do not count probabilities, in the classical
random oracle model:

1. `xImpl true` is `realImpl` with two records: the points of the first oracle that the program
   itself queried (visible points), and a flag raised when a decapsulation query re-encrypts
   correctly at a point that is not visible (`x_real_run`). `xImpl false` answers decapsulation
   by the table search over visible points instead. The two agree until the flag is raised or
   the table has an entry at `pk` whose coins make decryption fail (`x_agree`, `x_mono`).
2. In `xImpl false` the values at points that are not visible are drawn but used only when the
   program queries them. `dImpl` draws them then, and keeps the pending re-encryption checks as
   constraints on the later draw: `xImpl false` from filled states is `dImpl` followed by a
   filling (`kernel_step`, `x_sim_fill`).
3. Forgetting the records of `dImpl` gives `simImpl` (`d_run`).
-/
import Privacy.FOTools

open OracleComp OracleSpec ENNReal MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PQSAP

namespace SaltedFO

section Sim

/-- The state of the deferred game: the table at visible points and at the second oracle, the
points drawn by a decapsulation query and not yet visible (`pts`), the re-encryption checks
pending at them (`cons`), the flag, and the number of queries to the first oracle. -/
structure DSt (PK Msg Salt C Seed Coins Key : Type) where
  /-- The table at visible points and at the second oracle. -/
  cache : (foSpec PK Msg Salt C Seed Coins Key).QueryCache
  /-- The pending points. -/
  pts : List (PK × Msg × Salt)
  /-- The pending checks: a point and the ciphertext its coins must not encrypt to. -/
  cons : List ((PK × Msg × Salt) × C)
  /-- Raised by a draw that meets a pending check. -/
  flag : Bool
  /-- The number of the program's queries to the first oracle. -/
  nG : ℕ

/-- The state of the joint games: the table, the visible points of the first oracle, and the
flag of a correct re-encryption at a point that is not visible. -/
structure XSt (PK Msg Salt C Seed Coins Key : Type) where
  /-- The random oracle's table. -/
  cache : (foSpec PK Msg Salt C Seed Coins Key).QueryCache
  /-- The points of the first oracle queried by the program. -/
  vis : PK × Msg × Salt → Bool
  /-- Raised by a decapsulation query that re-encrypts correctly at a point not visible. -/
  flag : Bool


variable {PK SK Msg Coins C Salt Seed Key : Type}
  [SampleableType Coins] [SampleableType Seed] [SampleableType Key]
  [DecidableEq PK] [DecidableEq Msg] [DecidableEq Salt] [DecidableEq C] [DecidableEq Seed]

/-- The adversary's oracles in the IND-CCA game of `saltedFO`. -/
abbrev advSpec (PK Msg Salt C Seed Coins Key : Type) :=
  (unifSpec + foSpec PK Msg Salt C Seed Coins Key) + (C × Salt →ₒ Option Key)

/-- The random oracle's table. -/
abbrev Cache (PK Msg Salt C Seed Coins Key : Type) :=
  (foSpec PK Msg Salt C Seed Coins Key).QueryCache

/-- The table search of the simulated decapsulation: the seed `k` of an entry
`(pk, u, salt) ↦ (r, k, _)` of `T` with `enc pk u r = c`, if there is one. -/
noncomputable def search (enc : PK → Msg → Coins → C) (pk : PK)
    (T : PK × Msg × Salt → Option (Coins × Seed × Key)) (c : C) (salt : Salt) : Option Seed :=
  open Classical in
  if h : ∃ uv : Msg × (Coins × Seed × Key), T (pk, uv.1, salt) = some uv.2 ∧ enc pk uv.1 uv.2.1 = c
  then some (Classical.choose h).2.2.1 else none

/-- The first oracle's part of a table. -/
def tabOf (c : Cache PK Msg Salt C Seed Coins Key) :
    PK × Msg × Salt → Option (Coins × Seed × Key) :=
  fun q => c (.inl q)

/-- The first oracle's part of a table, restricted to the points `vis` marks. -/
def visTab (vis : PK × Msg × Salt → Bool) (c : Cache PK Msg Salt C Seed Coins Key) :
    PK × Msg × Salt → Option (Coins × Seed × Key) :=
  fun q => if vis q then c (.inl q) else none

set_option hygiene false in
/-- The lazily sampled random oracle of `saltedFO`. -/
local notation "RO" => (foSpec PK Msg Salt C Seed Coins Key).randomOracle

/-- The oracles of the IND-CCA game, decapsulation with the secret key `sk`. -/
noncomputable def realImpl (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (s : Seed) : QueryImpl (advSpec PK Msg Salt C Seed Coins Key)
      (StateT (Cache PK Msg Salt C Seed Coins Key) ProbComp) :=
  QueryImpl.add (foSpec PK Msg Salt C Seed Coins Key).romImpl fun ct => do
    let g ← RO (.inl (pk, dec sk ct.1, ct.2))
    let h ← RO
      (.inr (ct.1, ct.2, if enc pk (dec sk ct.1) g.1 = ct.1 then g.2.1 else s))
    return some h.2.2

/-- The oracles with decapsulation simulated by table search, without the secret key. -/
noncomputable def simImpl (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) :
    QueryImpl (advSpec PK Msg Salt C Seed Coins Key)
      (StateT (Cache PK Msg Salt C Seed Coins Key) ProbComp) :=
  QueryImpl.add (foSpec PK Msg Salt C Seed Coins Key).romImpl fun ct => do
    let cache ← get
    let h ← RO
      (.inr (ct.1, ct.2, (search enc pk (tabOf cache) ct.1 ct.2).getD s))
    return some h.2.2

/-! ## The joint games -/

/-- A query of the program makes its point of the first oracle visible. -/
def visAdd (x : foDom PK Msg Salt C Seed) (vis : PK × Msg × Salt → Bool) :
    PK × Msg × Salt → Bool :=
  match x with
  | .inl p => fun q => vis q || decide (q = p)
  | .inr _ => vis

/-- The joint games: with `real`, decapsulation keys as `realImpl` does, otherwise by the table
search over visible points. Both draw the first oracle's value at the decrypted point. -/
noncomputable def xImpl (real : Bool) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK)
    (pk : PK) (s : Seed) : QueryImpl (advSpec PK Msg Salt C Seed Coins Key)
      (StateT (XSt PK Msg Salt C Seed Coins Key) ProbComp) :=
  QueryImpl.add
    (QueryImpl.add (fun n => (StateT.lift (query (spec := unifSpec) n) :
        StateT (XSt PK Msg Salt C Seed Coins Key) ProbComp _))
      fun x => StateT.mk fun st =>
        (fun z => (z.1, XSt.mk z.2 (visAdd x st.vis) st.flag)) <$>
          (RO x).run st.cache)
    fun ct => StateT.mk fun st => do
      let z ← (RO (.inl (pk, dec sk ct.1, ct.2))).run st.cache
      let w ← (RO (.inr (ct.1, ct.2,
        if real then (if enc pk (dec sk ct.1) z.1.1 = ct.1 then z.1.2.1 else s)
        else (search enc pk (visTab st.vis z.2) ct.1 ct.2).getD s))).run
          z.2
      pure (some w.1.2.2, XSt.mk w.2 st.vis (st.flag || (!st.vis (pk, dec sk ct.1, ct.2) &&
          decide (enc pk (dec sk ct.1) z.1.1 = ct.1))))

/-! ## The real joint game is the IND-CCA game's oracles -/

theorem x_real_proj (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (s : Seed) (t : (advSpec PK Msg Salt C Seed Coins Key).Domain)
    (st : XSt PK Msg Salt C Seed Coins Key) :
    Prod.map id XSt.cache <$> (xImpl true enc dec sk pk s t).run st
      = (realImpl enc dec sk pk s t).run st.cache := by
  rcases t with (n | x) | ct
  · dsimp only [xImpl, realImpl, QueryImpl.add]
    erw [roSim.run_apply_inl]
    simp [StateT.run_lift]
  · dsimp only [xImpl, realImpl, QueryImpl.add]
    simp [Functor.map_map]
  · dsimp only [xImpl, realImpl, QueryImpl.add]
    simp [map_bind, StateT.run_bind]

theorem x_real_run (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (s : Seed) {α : Type} (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α)
    (st : XSt PK Msg Salt C Seed Coins Key) :
    (simulateQ (realImpl enc dec sk pk s) oa).run st.cache
      = Prod.map id XSt.cache <$> (simulateQ (xImpl true enc dec sk pk s) oa).run st :=
  (OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ XSt.cache
    (x_real_proj enc dec sk pk s) oa st).symm

/-! ## The two joint games agree until bad -/

/-- A run of the oracle at `x` returns the table's value at `x` and only extends the table. -/
theorem ro_support {x : foDom PK Msg Salt C Seed} {c : Cache PK Msg Salt C Seed Coins Key}
    {z : (Coins × Seed × Key) × Cache PK Msg Salt C Seed Coins Key}
    (hz : z ∈ support ((RO x).run c)) :
    z.2 x = some z.1 ∧ ∀ y v, c y = some v → z.2 y = some v := by
  rw [randomOracle.run_eq] at hz
  cases hc : c x with
  | none =>
    rw [hc] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    refine ⟨QueryCache.cacheQuery_self _ _ _, fun y v hy => ?_⟩
    have hne : y ≠ x := by rintro rfl; rw [hc] at hy; cases hy
    rw [QueryCache.cacheQuery_of_ne _ _ hne, hy]
  | some u =>
    rw [hc] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hc, fun y v hy => hy⟩

/-- The table has an entry at `pk` whose coins make decryption fail. -/
def corrBad (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (c : Cache PK Msg Salt C Seed Coins Key) : Prop :=
  ∃ u salt v, c (.inl (pk, u, salt)) = some v ∧ dec sk (enc pk u v.1) ≠ u

theorem corrBad_mono {enc : PK → Msg → Coins → C} {dec : SK → C → Msg} {sk : SK} {pk : PK}
    {c c' : Cache PK Msg Salt C Seed Coins Key} (h : ∀ y v, c y = some v → c' y = some v)
    (hc : corrBad enc dec sk pk c) : corrBad enc dec sk pk c' := by
  obtain ⟨u, salt, v, hv, hne⟩ := hc
  exact ⟨u, salt, v, h _ _ hv, hne⟩

/-- The bad event of the joint games. -/
def badX (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (st : XSt PK Msg Salt C Seed Coins Key) : Prop :=
  st.flag = true ∨ corrBad enc dec sk pk st.cache

/-- Away from bad, the table search over visible points finds the decrypted point's seed
exactly when re-encryption there is correct. -/
theorem search_eq {enc : PK → Msg → Coins → C} {dec : SK → C → Msg} {sk : SK} {pk : PK}
    {c : C} {salt : Salt} {vis : PK × Msg × Salt → Bool} {T : Cache PK Msg Salt C Seed Coins Key}
    {g : Coins × Seed × Key} (hT : T (.inl (pk, dec sk c, salt)) = some g)
    (hcorr : ¬ corrBad enc dec sk pk T)
    (hvis : enc pk (dec sk c) g.1 = c → vis (pk, dec sk c, salt) = true) :
    search enc pk (visTab vis T) c salt
      = if enc pk (dec sk c) g.1 = c then some g.2.1 else none := by
  unfold search
  split_ifs with h hpass hpass
  · congr 1
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    set uv := Classical.choose h
    have hT' : T (.inl (pk, uv.1, salt)) = some uv.2 := by
      by_cases hv : vis (pk, uv.1, salt) = true
      · simpa [visTab, hv] using h1
      · simp [visTab, hv] at h1
    have hu : dec sk c = uv.1 := by
      by_contra hne
      exact hcorr ⟨uv.1, salt, uv.2, hT', by rw [h2]; exact hne⟩
    rw [hu, hT'] at hT
    rw [Option.some.inj hT]
  · exfalso
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    set uv := Classical.choose h
    have hT' : T (.inl (pk, uv.1, salt)) = some uv.2 := by
      by_cases hv : vis (pk, uv.1, salt) = true
      · simpa [visTab, hv] using h1
      · simp [visTab, hv] at h1
    have hu : dec sk c = uv.1 := by
      by_contra hne
      exact hcorr ⟨uv.1, salt, uv.2, hT', by rw [h2]; exact hne⟩
    rw [hu, hT'] at hT
    rw [hu, ← Option.some.inj hT] at hpass
    exact hpass h2
  · exact absurd ⟨(dec sk c, g), by simp [visTab, hvis hpass, hT], hpass⟩ h
  · rfl

theorem x_mono (real : Bool) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK)
    (pk : PK) (s : Seed) (t : (advSpec PK Msg Salt C Seed Coins Key).Domain)
    (st : XSt PK Msg Salt C Seed Coins Key) (hb : badX enc dec sk pk st)
    (z) (hz : z ∈ support ((xImpl real enc dec sk pk s t).run st)) :
    badX enc dec sk pk z.2 := by
  rcases t with (n | x) | ct
  · dsimp only [xImpl, QueryImpl.add] at hz
    simp only [StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hb
  · dsimp only [xImpl, QueryImpl.add] at hz
    simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rcases hb with hb | hb
    · exact Or.inl hb
    · exact Or.inr (corrBad_mono (ro_support hw).2 hb)
  · dsimp only [xImpl, QueryImpl.add] at hz
    simp only [StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hz
    rcases hb with hb | hb
    · left; simp [hb]
    · exact Or.inr (corrBad_mono (ro_support hw₂).2 (corrBad_mono (ro_support hw₁).2 hb))

/-- The two joint games agree on good-to-good steps. -/
theorem x_agree (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK) (s : Seed)
    (t : (advSpec PK Msg Salt C Seed Coins Key).Domain) (st : XSt PK Msg Salt C Seed Coins Key)
    (hst : ¬ badX enc dec sk pk st)
    (q : (advSpec PK Msg Salt C Seed Coins Key).Range t × XSt PK Msg Salt C Seed Coins Key → Prop) :
    Pr{let z ← (xImpl false enc dec sk pk s t).run st}[q z ∧ ¬ badX enc dec sk pk z.2] =
      Pr{let z ← (xImpl true enc dec sk pk s t).run st}[q z ∧ ¬ badX enc dec sk pk z.2] := by
  rcases t with (n | x) | ct
  · rfl
  · rfl
  · dsimp only [xImpl, QueryImpl.add]
    simp only [StateT.run_mk]
    refine FOTools.prEvent_bind_congr_support _ _ _ _ fun z hz => ?_
    have hfl : st.flag = false := by
      by_contra h; exact hst (Or.inl (by simpa using h))
    by_cases hG : (st.flag || (!st.vis (pk, dec sk ct.1, ct.2) &&
        decide (enc pk (dec sk ct.1) z.1.1 = ct.1))) = false ∧
        ¬ corrBad enc dec sk pk z.2
    · obtain ⟨hG1, hG2⟩ := hG
      have hvis : enc pk (dec sk ct.1) z.1.1 = ct.1 → st.vis (pk, dec sk ct.1, ct.2) = true := by
        intro hp
        by_contra hv
        simp [hfl, hp, hv] at hG1
      rw [search_eq (ro_support hz).1 hG2 hvis]
      have e : ((if enc pk (dec sk ct.1) z.1.1 = ct.1 then some z.1.2.1 else none).getD s)
          = (if enc pk (dec sk ct.1) z.1.1 = ct.1 then z.1.2.1 else s) := by split_ifs <;> rfl
      rw [e]
      rfl
    · have hbad : ∀ (b : Bool) (w : (Coins × Seed × Key) × Cache PK Msg Salt C Seed Coins Key)
          (y : Option Key × XSt PK Msg Salt C Seed Coins Key),
          y = (some w.1.2.2, XSt.mk w.2 st.vis (st.flag || (!st.vis (pk, dec sk ct.1, ct.2) &&
            decide (enc pk (dec sk ct.1) z.1.1 = ct.1)))) →
          (∀ y' v, z.2 y' = some v → w.2 y' = some v) → badX enc dec sk pk y.2 := by
        intro b w y hy hw
        subst hy
        rw [not_and_or, Bool.not_eq_false, not_not] at hG
        rcases hG with hG | hG
        · exact Or.inl hG
        · exact Or.inr (corrBad_mono hw hG)
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun y hy h => ?_,
        prEvent_eq_zero_of_forall_mem_support _ _ fun y hy h => ?_]
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
        obtain ⟨w, hw, hy⟩ := hy
        exact h.2 (hbad true w y hy (ro_support hw).2)
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
        obtain ⟨w, hw, hy⟩ := hy
        exact h.2 (hbad false w y hy (ro_support hw).2)

/-! ## The deferred game -/

/-- A value `v` drawn at `p` meets a pending check at `p`. -/
def hits (enc : PK → Msg → Coins → C) (cons : List ((PK × Msg × Salt) × C))
    (p : PK × Msg × Salt) (v : Coins × Seed × Key) : Bool :=
  cons.any fun q => decide (q.1 = p) && decide (enc q.1.1 q.1.2.1 v.1 = q.2)

/-- The deferred game: a decapsulation query at a point that is not visible draws nothing and
records the check; the program's query at a pending point draws its value then. -/
noncomputable def dImpl (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (s : Seed) : QueryImpl (advSpec PK Msg Salt C Seed Coins Key)
      (StateT (DSt PK Msg Salt C Seed Coins Key) ProbComp) :=
  QueryImpl.add
    (QueryImpl.add (fun n => (StateT.lift (query (spec := unifSpec) n) :
        StateT (DSt PK Msg Salt C Seed Coins Key) ProbComp _))
      fun x => StateT.mk fun d => match x with
        | .inl p => match d.cache (.inl p) with
          | some v => pure (v, DSt.mk d.cache d.pts d.cons d.flag (d.nG + 1))
          | none => (fun v => (v, DSt.mk (d.cache.cacheQuery (.inl p) v)
              (d.pts.filter fun q => decide (q ≠ p)) d.cons (d.flag || hits enc d.cons p v)
              (d.nG + 1))) <$> ($ᵗ (Coins × Seed × Key))
        | .inr y => (fun z => (z.1, DSt.mk z.2 d.pts d.cons d.flag d.nG)) <$>
            (RO (.inr y)).run d.cache)
    fun ct => StateT.mk fun d =>
      (fun w => (some w.1.2.2, if (d.cache (.inl (pk, dec sk ct.1, ct.2))).isSome
          then DSt.mk w.2 d.pts d.cons d.flag d.nG
          else DSt.mk w.2 (if (pk, dec sk ct.1, ct.2) ∈ d.pts then d.pts
              else (pk, dec sk ct.1, ct.2) :: d.pts)
            (((pk, dec sk ct.1, ct.2), ct.1) :: d.cons) d.flag d.nG)) <$>
        (RO (.inr (ct.1, ct.2, (search enc pk (tabOf d.cache) ct.1 ct.2).getD s))).run
          d.cache

/-- Draw a value at each point of a list. -/
noncomputable def fillFn : List (PK × Msg × Salt) →
    ProbComp (PK × Msg × Salt → Option (Coins × Seed × Key))
  | [] => pure fun _ => none
  | p :: ps => do
      let v ← $ᵗ (Coins × Seed × Key)
      let f ← fillFn ps
      pure (Function.update f p (some v))

/-- The table with drawn values at points it does not hold. -/
def mergeC (c : Cache PK Msg Salt C Seed Coins Key)
    (hv : PK × Msg × Salt → Option (Coins × Seed × Key)) : Cache PK Msg Salt C Seed Coins Key :=
  QueryCache.ofFn fun x => match x with
    | .inl p => (c (.inl p)).or (hv p)
    | .inr y => c (.inr y)

/-- Some pending check is met by the drawn values. -/
def pend (enc : PK → Msg → Coins → C) (cons : List ((PK × Msg × Salt) × C))
    (hv : PK × Msg × Salt → Option (Coins × Seed × Key)) : Bool :=
  cons.any fun q => match hv q.1 with
    | some v => decide (enc q.1.1 q.1.2.1 v.1 = q.2)
    | none => false

/-- The joint game's state that a deferred state and the deferred draws stand for. -/
def toX (enc : PK → Msg → Coins → C) (d : DSt PK Msg Salt C Seed Coins Key)
    (hv : PK × Msg × Salt → Option (Coins × Seed × Key)) : XSt PK Msg Salt C Seed Coins Key :=
  XSt.mk (mergeC d.cache hv) (fun p => (d.cache (.inl p)).isSome) (d.flag || pend enc d.cons hv)

/-- Draw the deferred values. -/
noncomputable def fill (enc : PK → Msg → Coins → C) (d : DSt PK Msg Salt C Seed Coins Key) :
    ProbComp (XSt PK Msg Salt C Seed Coins Key) :=
  toX enc d <$> fillFn d.pts

/-- Pending checks sit at pending or visible points. -/
def DInv (d : DSt PK Msg Salt C Seed Coins Key) : Prop :=
  ∀ q ∈ d.cons, q.1 ∈ d.pts ∨ (d.cache (.inl q.1)).isSome

/-! ### Lemmas on the oracle, the merged table and the drawn values -/

theorem ro_run_some {x : foDom PK Msg Salt C Seed} {c : Cache PK Msg Salt C Seed Coins Key}
    {v : Coins × Seed × Key} (h : c x = some v) : (RO x).run c = pure (v, c) := by
  rw [randomOracle.run_eq, h]

theorem ro_run_none {x : foDom PK Msg Salt C Seed} {c : Cache PK Msg Salt C Seed Coins Key}
    (h : c x = none) :
    (RO x).run c = ($ᵗ (Coins × Seed × Key)) >>= fun u => pure (u, c.cacheQuery x u) := by
  rw [randomOracle.run_eq, h]

theorem mergeC_cacheQuery (c : Cache PK Msg Salt C Seed Coins Key)
    (hv : PK × Msg × Salt → Option (Coins × Seed × Key)) (x : foDom PK Msg Salt C Seed)
    (u : Coins × Seed × Key) : (mergeC c hv).cacheQuery x u = mergeC (c.cacheQuery x u) hv := by
  ext y
  rcases y with p | y <;> rcases x with p' | y'
  · by_cases h : p = p'
    · subst h; simp [mergeC]
    · simp [mergeC, QueryCache.cacheQuery_of_ne _ _ (show (Sum.inl p : foDom PK Msg Salt C Seed)
        ≠ .inl p' from fun e => h (Sum.inl.inj e))]
  · simp [mergeC, QueryCache.cacheQuery_of_ne _ _ (show (Sum.inl p : foDom PK Msg Salt C Seed)
        ≠ .inr y' from Sum.inl_ne_inr)]
  · simp [mergeC, QueryCache.cacheQuery_of_ne _ _ (show (Sum.inr y : foDom PK Msg Salt C Seed)
        ≠ .inl p' from Sum.inr_ne_inl)]
  · by_cases h : y = y'
    · subst h; simp [mergeC]
    · simp [mergeC, QueryCache.cacheQuery_of_ne _ _ (show (Sum.inr y : foDom PK Msg Salt C Seed)
        ≠ .inr y' from fun e => h (Sum.inr.inj e))]

theorem mergeC_update {c : Cache PK Msg Salt C Seed Coins Key}
    {hv : PK × Msg × Salt → Option (Coins × Seed × Key)} {p : PK × Msg × Salt}
    (h : c (.inl p) = none) (u : Coins × Seed × Key) :
    mergeC c (Function.update hv p (some u)) = mergeC (c.cacheQuery (.inl p) u) hv := by
  ext y
  rcases y with q | y
  · by_cases hq : q = p
    · subst hq; simp [mergeC, h]
    · simp [mergeC, hq, QueryCache.cacheQuery_of_ne _ _ (show (Sum.inl q : foDom PK Msg Salt C Seed)
        ≠ .inl p from fun e => hq (Sum.inl.inj e))]
  · simp [mergeC, QueryCache.cacheQuery_of_ne _ _ (show (Sum.inr y : foDom PK Msg Salt C Seed)
        ≠ .inl p from Sum.inr_ne_inl)]

theorem ro_inr_merge (y : C × Salt × Seed) (c : Cache PK Msg Salt C Seed Coins Key)
    (hv : PK × Msg × Salt → Option (Coins × Seed × Key)) :
    (RO (.inr y)).run (mergeC c hv) = (fun z => (z.1, mergeC z.2 hv)) <$> (RO (.inr y)).run c := by
  cases h : c (.inr y) with
  | none =>
    rw [ro_run_none (show mergeC c hv (.inr y) = none from h), ro_run_none h]
    simp [map_bind, mergeC_cacheQuery]
  | some v =>
    rw [ro_run_some (show mergeC c hv (.inr y) = some v from h), ro_run_some h]
    simp

theorem ro_inr_inl {y : C × Salt × Seed} {c : Cache PK Msg Salt C Seed Coins Key}
    {z : (Coins × Seed × Key) × Cache PK Msg Salt C Seed Coins Key}
    (hz : z ∈ support ((RO (.inr y)).run c)) (q : PK × Msg × Salt) : z.2 (.inl q) = c (.inl q) := by
  rw [randomOracle.run_eq] at hz
  cases hc : c (.inr y) with
  | none =>
    rw [hc] at hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact QueryCache.cacheQuery_of_ne _ _ Sum.inl_ne_inr
  | some u =>
    rw [hc] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl

theorem ro_inr_congr {c : C} {salt : Salt} {k k' : Seed} (h : k = k')
    (cache : Cache PK Msg Salt C Seed Coins Key) :
    (RO (.inr (c, salt, k))).run cache = (RO (.inr (c, salt, k'))).run cache := by
  subst h; rfl

theorem visTab_eq {c c' : Cache PK Msg Salt C Seed Coins Key}
    (h : ∀ q, (c (.inl q)).isSome → c' (.inl q) = c (.inl q)) :
    visTab (fun q => (c (.inl q)).isSome) c' = tabOf c := by
  funext q
  unfold visTab tabOf
  cases hq : c (.inl q) with
  | none => simp [hq]
  | some v => simpa [hq] using h q (by simp [hq])

theorem visTab_merge (c : Cache PK Msg Salt C Seed Coins Key)
    (a : PK × Msg × Salt → Option (Coins × Seed × Key)) :
    visTab (fun q => (c (.inl q)).isSome) (mergeC c a) = tabOf c :=
  visTab_eq fun q hq => by
    cases h : c (.inl q) with
    | none => simp [h] at hq
    | some v => simp [mergeC, h]

theorem visTab_merge_cacheQuery {c : Cache PK Msg Salt C Seed Coins Key}
    (a : PK × Msg × Salt → Option (Coins × Seed × Key)) {p : PK × Msg × Salt}
    (hp : c (.inl p) = none) (g : Coins × Seed × Key) :
    visTab (fun q => (c (.inl q)).isSome) ((mergeC c a).cacheQuery (.inl p) g) = tabOf c :=
  visTab_eq fun q hq => by
    have hqp : q ≠ p := by rintro rfl; simp [hp] at hq
    rw [QueryCache.cacheQuery_of_ne _ _ (show (Sum.inl q : foDom PK Msg Salt C Seed) ≠ .inl p
      from fun e => hqp (Sum.inl.inj e))]
    cases h : c (.inl q) with
    | none => simp [h] at hq
    | some v => simp [mergeC, h]

theorem ro_search_merge (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed)
    (cache cache' : Cache PK Msg Salt C Seed Coins Key)
    (a : PK × Msg × Salt → Option (Coins × Seed × Key)) (c : C) (salt : Salt) :
    (RO (.inr (c, salt, (search enc pk (visTab (fun q => (cache (.inl q)).isSome)
      (mergeC cache a)) c salt).getD s))).run cache'
      = (RO (.inr (c, salt, (search enc pk (tabOf cache) c salt).getD s))).run cache' :=
  ro_inr_congr (by rw [visTab_merge]) cache'

theorem ro_search_mergeQ (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed)
    {cache : Cache PK Msg Salt C Seed Coins Key} (cache' : Cache PK Msg Salt C Seed Coins Key)
    (a : PK × Msg × Salt → Option (Coins × Seed × Key)) {p : PK × Msg × Salt}
    (hp : cache (.inl p) = none) (g : Coins × Seed × Key) (c : C) (salt : Salt) :
    (RO (.inr (c, salt, (search enc pk (visTab (fun q => (cache (.inl q)).isSome)
      ((mergeC cache a).cacheQuery (.inl p) g)) c salt).getD s))).run cache'
      = (RO (.inr (c, salt, (search enc pk (tabOf cache) c salt).getD s))).run cache' :=
  ro_inr_congr (by rw [visTab_merge_cacheQuery a hp]) cache'

theorem fillFn_none {L : List (PK × Msg × Salt)} {hv : PK × Msg × Salt → Option (Coins × Seed × Key)}
    (hhv : hv ∈ support (fillFn L)) {p : PK × Msg × Salt} (hp : p ∉ L) : hv p = none := by
  induction L generalizing hv with
  | nil =>
    simp only [fillFn, support_pure, Set.mem_singleton_iff] at hhv
    subst hhv; rfl
  | cons q L ih =>
    simp only [fillFn, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hhv
    obtain ⟨v, -, f, hf, rfl⟩ := hhv
    rw [List.mem_cons, not_or] at hp
    rw [Function.update_of_ne hp.1]
    exact ih hf hp.2

theorem fillFn_some {L : List (PK × Msg × Salt)} {hv : PK × Msg × Salt → Option (Coins × Seed × Key)}
    (hhv : hv ∈ support (fillFn L)) {p : PK × Msg × Salt} (hp : p ∈ L) : (hv p).isSome := by
  induction L generalizing hv with
  | nil => cases hp
  | cons q L ih =>
    simp only [fillFn, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hhv
    obtain ⟨v, -, f, hf, rfl⟩ := hhv
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [Function.update_of_ne hpq]
      exact ih hf ((List.mem_cons.mp hp).resolve_left hpq)

/-- The value at a pending point can be drawn first. -/
theorem fillFn_perm {L : List (PK × Msg × Salt)} {p : PK × Msg × Salt} (hp : p ∈ L) :
    fillFn (Coins := Coins) (Seed := Seed) (Key := Key) L =ᵈ
      (do
        let v ← $ᵗ (Coins × Seed × Key)
        let f ← fillFn (L.filter fun q => decide (q ≠ p))
        pure (Function.update f p (some v))) := by
  induction L with
  | nil => cases hp
  | cons q L ih =>
    by_cases hpq : q = p
    · subst hpq
      by_cases hL : q ∈ L
      · simp only [fillFn, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        refine FOTools.bindD_support _ fun v _ => ?_
        calc (fillFn L >>= fun f => pure (Function.update f q (some v)))
            =ᵈ ((do
              let v' ← $ᵗ (Coins × Seed × Key)
              let f ← fillFn (L.filter fun q' => decide (q' ≠ q))
              pure (Function.update f q (some v'))) >>= fun f =>
                pure (Function.update f q (some v))) := (ih hL).bind_left _
          _ = (($ᵗ (Coins × Seed × Key)) >>= fun _ =>
              fillFn (L.filter fun q' => decide (q' ≠ q)) >>= fun f =>
                pure (Function.update f q (some v))) := by
              simp [bind_assoc, Function.update_idem]
          _ =ᵈ (fillFn (L.filter fun q' => decide (q' ≠ q)) >>= fun f =>
                pure (Function.update f q (some v))) := by
              let : MeasurableSpace (PK × Msg × Salt → Option (Coins × Seed × Key)) := ⊤
              exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const _ _)
      · simp only [fillFn, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_self.mpr fun a ha => by
          simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact hL ha]
    · have hL : p ∈ L := (List.mem_cons.mp hp).resolve_left (Ne.symm hpq)
      simp only [fillFn, List.filter_cons, ne_eq, hpq, not_false_eq_true, decide_true,
        ↓reduceIte]
      calc (($ᵗ (Coins × Seed × Key)) >>= fun w => fillFn L >>= fun f =>
            pure (Function.update f q (some w)))
          =ᵈ (($ᵗ (Coins × Seed × Key)) >>= fun w => (do
              let v ← $ᵗ (Coins × Seed × Key)
              let f ← fillFn (L.filter fun q' => decide (q' ≠ p))
              pure (Function.update f p (some v))) >>= fun f =>
                pure (Function.update f q (some w))) :=
            FOTools.bindD_support _ fun w _ => (ih hL).bind_left _
        _ = (($ᵗ (Coins × Seed × Key)) >>= fun w => ($ᵗ (Coins × Seed × Key)) >>= fun v =>
              fillFn (L.filter fun q' => decide (q' ≠ p)) >>= fun f =>
                pure (Function.update (Function.update f p (some v)) q (some w))) := by
            simp [bind_assoc]
        _ =ᵈ (($ᵗ (Coins × Seed × Key)) >>= fun v => ($ᵗ (Coins × Seed × Key)) >>= fun w =>
              fillFn (L.filter fun q' => decide (q' ≠ p)) >>= fun f =>
                pure (Function.update (Function.update f p (some v)) q (some w))) :=
            FOTools.swapD _ _ _
        _ = _ := by
            simp only [bind_assoc, pure_bind]
            congr 1; funext v; congr 1; funext w; congr 1; funext f
            rw [Function.update_comm hpq]

theorem pend_update (enc : PK → Msg → Coins → C) (cons : List ((PK × Msg × Salt) × C))
    {f : PK × Msg × Salt → Option (Coins × Seed × Key)} {p : PK × Msg × Salt} (hf : f p = none)
    (v : Coins × Seed × Key) :
    pend enc cons (Function.update f p (some v)) = (hits enc cons p v || pend enc cons f) := by
  induction cons with
  | nil => rfl
  | cons q cs ih =>
    simp only [pend, hits, List.any_cons] at ih ⊢
    rw [ih]
    by_cases hq : q.1 = p
    · rw [hq, Function.update_self, hf]
      simp only [decide_true, Bool.true_and, Bool.or_false]
      cases decide (enc p.1 p.2.1 v.1 = q.2) <;> simp
    · rw [Function.update_of_ne hq]
      simp only [hq, decide_false, Bool.false_and, Bool.false_or]
      cases (match f q.1 with
        | some v => decide (enc q.1.1 q.1.2.1 v.1 = q.2)
        | none => false) <;> simp

theorem hits_eq_false {enc : PK → Msg → Coins → C} {cons : List ((PK × Msg × Salt) × C)}
    {p : PK × Msg × Salt} (h : ∀ q ∈ cons, q.1 ≠ p) (v : Coins × Seed × Key) :
    hits enc cons p v = false := by
  simp only [hits, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
  exact fun q hq h' => absurd h' (h q hq)

theorem pend_update_of_not {enc : PK → Msg → Coins → C} {cons : List ((PK × Msg × Salt) × C)}
    {p : PK × Msg × Salt} (h : ∀ q ∈ cons, q.1 ≠ p)
    (f : PK × Msg × Salt → Option (Coins × Seed × Key)) (v : Coins × Seed × Key) :
    pend enc cons (Function.update f p (some v)) = pend enc cons f := by
  induction cons with
  | nil => rfl
  | cons q cs ih =>
    simp only [pend, List.any_cons] at ih ⊢
    rw [ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq'),
      Function.update_of_ne (h q List.mem_cons_self)]

/-! ### One step of the joint game from filled states is one deferred step and a filling -/

theorem kernel_step (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (s : Seed) (t : (advSpec PK Msg Salt C Seed Coins Key).Domain)
    (d : DSt PK Msg Salt C Seed Coins Key) (hd : DInv d) :
    (fill enc d >>= fun x => (xImpl false enc dec sk pk s t).run x) =ᵈ
      ((dImpl enc dec sk pk s t).run d >>= fun z => (fun x => (z.1, x)) <$> fill enc z.2) := by
  rcases t with (n | x) | ct
  · dsimp only [xImpl, dImpl, QueryImpl.add, fill]
    simp only [StateT.run_lift, bind_map_left, map_bind, bind_assoc, pure_bind, Functor.map_map,
      map_eq_bind_pure_comp, Function.comp_def]
    exact FOTools.swapD _ _ _
  · dsimp only [xImpl, dImpl, QueryImpl.add, fill]
    rcases x with p | y
    · simp only [StateT.run_mk, bind_map_left, toX]
      cases hc : d.cache (.inl p) with
      | some v =>
        have hm : ∀ a : PK × Msg × Salt → Option (Coins × Seed × Key),
            mergeC d.cache a (.inl p) = some v := fun a => by simp [mergeC, hc]
        simp only [ro_run_some (hm _), map_pure, pure_bind, Functor.map_map, map_eq_bind_pure_comp,
          Function.comp_def, bind_assoc]
        have hvis : visAdd (Sum.inl p : foDom PK Msg Salt C Seed) (fun q => (d.cache (.inl q)).isSome) =
            fun q => (d.cache (.inl q)).isSome := by
          funext q
          by_cases hq : q = p
          · subst hq; simp [visAdd, hc]
          · simp [visAdd, hq]
        rw [hvis]
        simp only [toX]
        exact EvalDistEq.rfl
      | none =>
        by_cases hp : p ∈ d.pts
        · refine ((fillFn_perm hp).bind_left _).trans ?_
          simp only [bind_assoc, pure_bind, map_bind, Functor.map_map, map_eq_bind_pure_comp,
            Function.comp_def]
          refine FOTools.bindD_support _ fun v _ => FOTools.bindD_support _ fun f hf => ?_
          have hfp : f p = none := fillFn_none hf (by simp)
          have hm : mergeC d.cache (Function.update f p (some v)) (.inl p) = some v := by
            simp [mergeC, hc]
          rw [ro_run_some hm]
          simp only [map_pure, pure_bind]
          rw [mergeC_update hc, pend_update enc d.cons hfp]
          have hvis : visAdd (Sum.inl p : foDom PK Msg Salt C Seed) (fun q => (d.cache (.inl q)).isSome) =
              fun q => ((d.cache.cacheQuery (.inl p) v) (.inl q)).isSome := by
            funext q
            by_cases hq : q = p
            · subst hq; simp [visAdd]
            · simp [visAdd, hq, QueryCache.cacheQuery_of_ne _ _
                (show (Sum.inl q : foDom PK Msg Salt C Seed) ≠ .inl p from fun e => hq (Sum.inl.inj e))]
          rw [hvis]
          simp only [toX, Bool.or_assoc]
          exact EvalDistEq.rfl
        · have hnc : ∀ q ∈ d.cons, q.1 ≠ p := by
            intro q hq e
            rcases hd q hq with h | h
            · exact hp (e ▸ h)
            · rw [e, hc] at h; cases h
          rw [List.filter_eq_self.mpr fun a ha => by
            simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact hp ha]
          simp only [hits_eq_false hnc, Bool.or_false, map_bind, bind_assoc, Functor.map_map,
            map_eq_bind_pure_comp, Function.comp_def, pure_bind, toX]
          refine (FOTools.bindD_support _ fun a ha => ?_).trans (FOTools.swapD _ _ _)
          have hm : mergeC d.cache a (.inl p) = none := by
            simp [mergeC, hc, fillFn_none ha hp]
          rw [ro_run_none hm]
          simp only [map_bind, map_pure, bind_assoc, pure_bind, Functor.map_map,
            map_eq_bind_pure_comp, Function.comp_def, mergeC_cacheQuery]
          refine FOTools.bindD_support _ fun w _ => ?_
          have hvis : visAdd (Sum.inl p : foDom PK Msg Salt C Seed) (fun q => (d.cache (.inl q)).isSome) =
              fun q => ((d.cache.cacheQuery (.inl p) w) (.inl q)).isSome := by
            funext q
            by_cases hq : q = p
            · subst hq; simp [visAdd]
            · simp [visAdd, hq, QueryCache.cacheQuery_of_ne _ _
                (show (Sum.inl q : foDom PK Msg Salt C Seed) ≠ .inl p from fun e => hq (Sum.inl.inj e))]
          rw [hvis]
    · simp only [StateT.run_mk, bind_map_left, toX]
      simp only [ro_inr_merge, map_bind, bind_assoc, pure_bind, Functor.map_map,
        map_eq_bind_pure_comp, Function.comp_def]
      refine (FOTools.swapD _ _ _).trans (FOTools.bindD_support _ fun a ha => ?_)
      have hv : (fun p => (a.2 (.inl p)).isSome) = fun p => (d.cache (.inl p)).isSome :=
        funext fun p => by rw [ro_inr_inl ha]
      simp only [toX, hv]
      exact EvalDistEq.rfl
  · dsimp only [xImpl, dImpl, QueryImpl.add, fill]
    have e1 : ∀ (A B : Seed) (cache : Cache PK Msg Salt C Seed Coins Key),
        (RO (.inr (ct.1, ct.2, if (false = true) then A else B))).run cache
          = (RO (.inr (ct.1, ct.2, B))).run cache := fun _ _ _ => rfl
    simp only [StateT.run_mk, bind_map_left, toX, e1]
    cases hc : d.cache (.inl (pk, dec sk ct.1, ct.2)) with
    | some v =>
      have hm : ∀ a : PK × Msg × Salt → Option (Coins × Seed × Key),
          mergeC d.cache a (.inl (pk, dec sk ct.1, ct.2)) = some v := fun a => by simp [mergeC, hc]
      simp only [ro_run_some (hm _), pure_bind, ro_search_merge, ro_inr_merge, Option.isSome_some,
        Bool.not_true, Bool.false_and, Bool.or_false, ↓reduceIte, map_bind, bind_assoc,
        Functor.map_map, map_eq_bind_pure_comp, Function.comp_def, toX]
      refine EvalDistEq.trans ?_ (FOTools.swapD _ _ _).symm
      refine FOTools.bindD_support _ fun a _ => FOTools.bindD_support _ fun w hw => ?_
      have hv : (fun q => (w.2 (.inl q)).isSome) = fun q => (d.cache (.inl q)).isSome :=
        funext fun q => by rw [ro_inr_inl hw]
      simp only [hv]
      exact EvalDistEq.rfl
    | none =>
      by_cases hp : (pk, dec sk ct.1, ct.2) ∈ d.pts
      · simp only [hp, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, Bool.not_false,
          Bool.true_and, map_bind, bind_assoc, Functor.map_map, map_eq_bind_pure_comp,
          Function.comp_def, pure_bind]
        refine EvalDistEq.trans ?_ (FOTools.swapD _ _ _).symm
        refine FOTools.bindD_support _ fun a ha => ?_
        obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp (fillFn_some ha hp)
        have hm : mergeC d.cache a (.inl (pk, dec sk ct.1, ct.2)) = some vp := by
          simp [mergeC, hc, hvp]
        rw [ro_run_some hm]
        simp only [pure_bind, ro_search_merge, ro_inr_merge, map_bind, bind_assoc,
          Functor.map_map, map_eq_bind_pure_comp, Function.comp_def, toX]
        refine FOTools.bindD_support _ fun w hw => ?_
        have hv : (fun q => (w.2 (.inl q)).isSome) = fun q => (d.cache (.inl q)).isSome :=
          funext fun q => by rw [ro_inr_inl hw]
        simp only [hv, pend, List.any_cons, hvp, Bool.or_assoc]
        rw [Bool.or_comm (List.any _ _)]
      · have hnc : ∀ q ∈ d.cons, q.1 ≠ (pk, dec sk ct.1, ct.2) := by
          intro q hq e
          rcases hd q hq with h | h
          · exact hp (e ▸ h)
          · rw [e, hc] at h; cases h
        simp only [hp, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, Bool.not_false,
          Bool.true_and, map_bind, bind_assoc, Functor.map_map, map_eq_bind_pure_comp,
          Function.comp_def, pure_bind, fillFn, toX]
        refine EvalDistEq.trans ?_ (FOTools.swapD _ _ _).symm
        refine EvalDistEq.trans ?_ (FOTools.bindD_support _ fun _ _ => (FOTools.swapD _ _ _).symm)
        refine EvalDistEq.trans ?_ (FOTools.swapD _ _ _).symm
        refine FOTools.bindD_support _ fun a ha => ?_
        have hm : mergeC d.cache a (.inl (pk, dec sk ct.1, ct.2)) = none := by
          simp [mergeC, hc, fillFn_none ha hp]
        rw [ro_run_none hm]
        simp only [bind_assoc, pure_bind]
        simp only [ro_search_mergeQ _ _ _ _ a hc]
        simp only [mergeC_cacheQuery, ← mergeC_update hc, ro_inr_merge, map_bind, bind_assoc,
          Functor.map_map, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
        refine FOTools.bindD_support _ fun g _ => FOTools.bindD_support _ fun w hw => ?_
        have hv : (fun q => (w.2 (.inl q)).isSome) = fun q => (d.cache (.inl q)).isSome :=
          funext fun q => by rw [ro_inr_inl hw]
        have hpc : pend enc (((pk, dec sk ct.1, ct.2), ct.1) :: d.cons)
            (Function.update a (pk, dec sk ct.1, ct.2) (some g))
            = (decide (enc pk (dec sk ct.1) g.1 = ct.1) || pend enc d.cons a) := by
          rw [← pend_update_of_not hnc a g]
          simp only [pend, List.any_cons, Function.update_self]
        simp only [hv, hpc]
        rw [Bool.or_assoc, Bool.or_comm (pend enc d.cons a)]

/-- The invariant of the deferred game: pending checks sit at pending or visible points, all at
`pk`. -/
def DInv' (pk : PK) (d : DSt PK Msg Salt C Seed Coins Key) : Prop :=
  DInv d ∧ ∀ q ∈ d.cons, q.1.1 = pk

theorem d_inv (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK) (s : Seed)
    (t : (advSpec PK Msg Salt C Seed Coins Key).Domain) (d : DSt PK Msg Salt C Seed Coins Key)
    (hd : DInv' pk d) (z) (hz : z ∈ support ((dImpl enc dec sk pk s t).run d)) :
    DInv' pk z.2 := by
  rcases t with (n | x) | ct
  · dsimp only [dImpl, QueryImpl.add] at hz
    simp only [StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hd
  · dsimp only [dImpl, QueryImpl.add] at hz
    rcases x with p | y
    · simp only [StateT.run_mk] at hz
      cases hc : d.cache (.inl p) with
      | some v =>
        rw [hc] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hd
      | none =>
        rw [hc] at hz
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨v, -, rfl⟩ := hz
        refine ⟨fun q hq => ?_, hd.2⟩
        by_cases hqp : q.1 = p
        · right
          rw [hqp]
          simp
        · rcases hd.1 q hq with h | h
          · left
            simp [List.mem_filter, h, hqp]
          · right
            rwa [QueryCache.cacheQuery_of_ne _ _ (show (Sum.inl q.1 : foDom PK Msg Salt C Seed)
              ≠ .inl p from fun e => hqp (Sum.inl.inj e))]
    · simp only [StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      refine ⟨fun q hq => ?_, hd.2⟩
      rcases hd.1 q hq with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [ro_inr_inl hw]; exact h)
  · dsimp only [dImpl, QueryImpl.add] at hz
    simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    dsimp only
    by_cases h1 : (d.cache (.inl (pk, dec sk ct.1, ct.2))).isSome = true
    · simp only [h1, ↓reduceIte]
      refine ⟨fun q hq => ?_, hd.2⟩
      rcases hd.1 q hq with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [ro_inr_inl hw]; exact h)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · left
          split_ifs with h2
          · exact h2
          · exact List.mem_cons_self
        · rcases hd.1 q hq with h | h
          · left
            split_ifs
            · exact h
            · exact List.mem_cons_of_mem _ h
          · exact Or.inr (by rw [ro_inr_inl hw]; exact h)
      · rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · exact hd.2 q hq

/-- The joint game with search decapsulation, from filled states, is the deferred game followed
by a filling. -/
theorem x_sim_fill (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (s : Seed) {α : Type} (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α)
    (d : DSt PK Msg Salt C Seed Coins Key) (hd : DInv' pk d) :
    (fill enc d >>= fun x => (simulateQ (xImpl false enc dec sk pk s) oa).run x) =ᵈ
      ((simulateQ (dImpl enc dec sk pk s) oa).run d >>= fun z =>
        (fun x => (z.1, x)) <$> fill enc z.2) :=
  FOTools.kernel_sim _ _ (fill enc) (DInv' pk) (fun t d hd z hz => d_inv enc dec sk pk s t d hd z hz)
    (fun t d hd => kernel_step enc dec sk pk s t d hd.1) oa d hd

/-! ### Forgetting the records of the deferred game gives the simulation -/

theorem d_proj (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (s : Seed) (t : (advSpec PK Msg Salt C Seed Coins Key).Domain)
    (d : DSt PK Msg Salt C Seed Coins Key) :
    Prod.map id DSt.cache <$> (dImpl enc dec sk pk s t).run d
      = (simImpl enc pk s t).run d.cache := by
  rcases t with (n | x) | ct
  · dsimp only [dImpl, simImpl, QueryImpl.add]
    erw [roSim.run_apply_inl]
    simp [StateT.run_lift]
  · dsimp only [dImpl, simImpl, QueryImpl.add]
    rcases x with p | y
    · simp only [StateT.run_mk]
      cases hc : d.cache (.inl p) with
      | some v =>
        erw [ro_run_some hc]
        simp
      | none =>
        erw [ro_run_none hc]
        simp [map_eq_bind_pure_comp]
    · simp [Functor.map_map]
  · dsimp only [dImpl, simImpl, QueryImpl.add]
    simp only [StateT.run_mk, Functor.map_map]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, map_bind,
      map_pure, bind_pure_comp]
    rw [StateT.run_map]
    congr 1
    funext w
    split_ifs <;> rfl

theorem d_run (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (s : Seed) {α : Type} (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α)
    (d : DSt PK Msg Salt C Seed Coins Key) :
    (simulateQ (simImpl enc pk s) oa).run d.cache
      = Prod.map id DSt.cache <$> (simulateQ (dImpl enc dec sk pk s) oa).run d :=
  (OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ DSt.cache
    (d_proj enc dec sk pk s) oa d).symm

end Sim

end SaltedFO

end PQSAP
