/-
Privacy/SaltedFODecaps.lean -- the bound on the bad event of `SaltedFOSim`'s deferred game, and
the decapsulation simulation theorem for `saltedFO`, in the classical random oracle model.

PROVED (`decaps_sim`): for a key pair `(pk, sk)`, a rejection seed `s` and every program making
at most `qG` queries to the first oracle and at most `qD` decapsulation queries, the outputs of
the run with `realImpl` (decapsulation with `sk`) and of the run with `simImpl` (decapsulation by
table search, without `sk`) are within

  δ * (qG + qD) + γ * qD

in total variation, when every message's encryption under `pk` with uniform coins decrypts
wrongly with probability at most `δ` and hits any fixed ciphertext with probability at most `γ`.

PROVED (`decaps_sim_kg`): over a key generation `kg` that is `γ`-spread at every key pair it
outputs, with a uniform rejection seed, the same holds with `δ` replaced by `expCorrErr enc dec kg`,
the expected value over the key pair of the largest probability, over messages, that decryption
of an encryption with uniform coins fails (the `δ` of `δ`-correctness):

  expCorrErr enc dec kg * (qG + qD) + γ * qD

The bad event of the deferred game `dImpl` is bounded by a potential (`FOTools.prEvent_le_of_potential`):
the potential `δ * nG + γ * (checks at points no longer pending)` grows by at least the
probability that a step raises the flag or adds an entry with wrong decryption at `pk`, and at
the end the filling of pending points raises it with probability at most
`δ * (pending points) + γ * (checks at pending points)`.
-/
import Privacy.SaltedFOSim

open OracleComp OracleSpec ENNReal MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PQSAP

namespace SaltedFO

section Decaps

variable {PK SK Msg Coins C Salt Seed Key : Type} [SampleableType Coins] [SampleableType Seed]
  [SampleableType Key] [DecidableEq PK] [DecidableEq Msg] [DecidableEq Salt] [DecidableEq C]
  [DecidableEq Seed]

set_option hygiene false in
/-- The lazily sampled random oracle of `saltedFO`. -/
local notation "RO" => (foSpec PK Msg Salt C Seed Coins Key).randomOracle

/-! ## Probability tools -/

/-- Uniform values of the first oracle have uniform coins. -/
theorem prV_fst (R : Coins → Prop) :
    Pr{let v ← $ᵗ (Coins × Seed × Key)}[R v.1] = Pr{let r ← $ᵗ Coins}[R r] := by
  have h : (do let v ← $ᵗ (Coins × Seed × Key); pure v.1 : ProbComp Coins) =ᵈ $ᵗ Coins := by
    let : MeasurableSpace Coins := ⊤
    refine EvalDistEq.of_evalDist_eq ?_
    rw [SampleableType.evalDist_uniformSample_prod_bind_fst (fun a => (pure a : ProbComp Coins)),
      bind_pure]
  rw [← h.prEvent_eq]
  simp

/-- Union bound over a list. -/
theorem prEvent_list_le {α β : Type} (mx : ProbComp α) (l : List β) (E : β → α → Prop)
    (ε : ℝ≥0∞) (h : ∀ b ∈ l, Pr{let x ← mx}[E b x] ≤ ε) :
    Pr{let x ← mx}[∃ b ∈ l, E b x] ≤ l.length * ε := by
  induction l with
  | nil => simp
  | cons b l ih =>
    refine (prEvent_mono_of_support mx _ (fun x => E b x ∨ ∃ b' ∈ l, E b' x)
      fun x _ hx => by simpa using hx).trans ?_
    refine (prEvent_or_le mx _ _).trans ?_
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm (↑l.length * ε)]
    exact add_le_add (h b List.mem_cons_self) (ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

/-- A drawn value at a pending point meets a predicate with at most the predicate's probability
under a uniform draw. -/
theorem fillFn_marg {L : List (PK × Msg × Salt)} {p : PK × Msg × Salt} (hp : p ∈ L)
    (R : Coins × Seed × Key → Prop) :
    Pr{let hv ← fillFn (Coins := Coins) (Seed := Seed) (Key := Key) L}[∃ v, hv p = some v ∧ R v]
      ≤ Pr{let v ← $ᵗ (Coins × Seed × Key)}[R v] := by
  rw [(fillFn_perm hp).prEvent_eq]
  refine prEvent_bind_le_prEvent_of_support _ _ R _ fun v _ hR =>
    prEvent_eq_zero_of_forall_mem_support _ _ fun hv hhv h => ?_
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hhv
  obtain ⟨f, -, rfl⟩ := hhv
  obtain ⟨v', h1, h2⟩ := h
  rw [Function.update_self, Option.some.injEq] at h1
  exact hR (by rw [h1]; exact h2)

/-! ## Counting pending checks -/

/-- The checks at points that are no longer pending. -/
def cntOut (pts : List (PK × Msg × Salt)) (cons : List ((PK × Msg × Salt) × C)) : ℕ :=
  cons.countP fun q => decide (q.1 ∉ pts)

/-- The checks at pending points. -/
def cntIn (pts : List (PK × Msg × Salt)) (cons : List ((PK × Msg × Salt) × C)) : ℕ :=
  cons.countP fun q => decide (q.1 ∈ pts)

theorem cnt_split (pts : List (PK × Msg × Salt)) (cons : List ((PK × Msg × Salt) × C)) :
    cntIn pts cons + cntOut pts cons = cons.length := by
  induction cons with
  | nil => rfl
  | cons q cs ih =>
    simp only [cntIn, cntOut, List.countP_cons, List.length_cons] at ih ⊢
    by_cases h : q.1 ∈ pts
    · simp only [h, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      omega
    · simp only [h, decide_false, not_false_eq_true, decide_true, Bool.false_eq_true,
        ↓reduceIte]
      omega

theorem cnt_mono {pts pts' : List (PK × Msg × Salt)} (cons : List ((PK × Msg × Salt) × C))
    (h : ∀ q ∈ cons, q.1 ∉ pts → q.1 ∉ pts') : cntOut pts cons ≤ cntOut pts' cons :=
  List.countP_mono_left fun q hq hq' => by
    simp only [decide_eq_true_eq] at hq' ⊢
    exact h q hq hq'

theorem cnt_step {pts : List (PK × Msg × Salt)} {p : PK × Msg × Salt}
    (cons : List ((PK × Msg × Salt) × C)) (h : ∀ q ∈ cons, q.1 = p → p ∈ pts) :
    cntOut pts cons + cons.countP (fun q => decide (q.1 = p))
      ≤ cntOut (pts.filter fun q => decide (q ≠ p)) cons := by
  induction cons with
  | nil => simp [cntOut]
  | cons q cs ih =>
    have ih' := ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    simp only [cntOut, List.countP_cons] at ih' ⊢
    by_cases hq : q.1 = p
    · have h1 : p ∈ pts := h q List.mem_cons_self hq
      have h2 : p ∉ pts.filter fun q => decide (q ≠ p) := by simp
      simp only [hq, h1, h2, not_true_eq_false, not_false_eq_true, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte]
      omega
    · have h2 : q.1 ∈ pts.filter (fun q => decide (q ≠ p)) ↔ q.1 ∈ pts := by simp [hq]
      by_cases h1 : q.1 ∈ pts
      · simp only [h1, h2, hq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [h1, h2, hq, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        omega

/-! ## The potential and the bad event of the deferred game -/

/-- The bad event of the deferred game. -/
def badD (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (d : DSt PK Msg Salt C Seed Coins Key) : Prop :=
  d.flag = true ∨ corrBad enc dec sk pk d.cache

/-- The potential: the probability already spent. -/
noncomputable def potΦ (δ γ : ℝ≥0∞) (d : DSt PK Msg Salt C Seed Coins Key) : ℝ≥0∞ :=
  δ * d.nG + γ * cntOut d.pts d.cons

/-- The budget of a state: its potential and the cost of filling its pending points. -/
noncomputable def potΨ (δ γ : ℝ≥0∞) (d : DSt PK Msg Salt C Seed Coins Key) : ℝ≥0∞ :=
  δ * (d.nG + d.pts.length) + γ * d.cons.length

/-- The probability that one step raises the bad event. -/
noncomputable def wStep (δ γ : ℝ≥0∞) (t : (advSpec PK Msg Salt C Seed Coins Key).Domain)
    (d : DSt PK Msg Salt C Seed Coins Key) : ℝ≥0∞ :=
  match t with
  | .inl (.inr (.inl p)) => δ + γ * ((if (d.cache (.inl p)).isSome then 0
      else d.cons.countP fun q => decide (q.1 = p) : ℕ) : ℝ≥0∞)
  | _ => 0

/-- The first oracle's queries. -/
def isG : (ℕ ⊕ foDom PK Msg Salt C Seed) ⊕ (C × Salt) → Bool
  | .inl (.inr (.inl _)) => true
  | _ => false

/-- The decapsulation queries. -/
def isD : (ℕ ⊕ foDom PK Msg Salt C Seed) ⊕ (C × Salt) → Bool
  | .inr _ => true
  | _ => false

theorem corrBad_congr {enc : PK → Msg → Coins → C} {dec : SK → C → Msg} {sk : SK} {pk : PK}
    {c c' : Cache PK Msg Salt C Seed Coins Key} (h : ∀ q, c' (.inl q) = c (.inl q)) :
    corrBad enc dec sk pk c' ↔ corrBad enc dec sk pk c := by
  simp only [corrBad, h]

/-- Every step out of a state keeps the bad event as it is, except a fresh draw at the first
oracle. -/
theorem d_bad (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK) (s : Seed)
    (δ γ : ℝ≥0∞) (hδ : ∀ u, Pr{let r ← $ᵗ Coins}[dec sk (enc pk u r) ≠ u] ≤ δ)
    (hγ : ∀ u c, Pr{let r ← $ᵗ Coins}[enc pk u r = c] ≤ γ)
    (t : (advSpec PK Msg Salt C Seed Coins Key).Domain) (d : DSt PK Msg Salt C Seed Coins Key)
    (hd : DInv' pk d) (hP : ¬ badD enc dec sk pk d) :
    Pr{let z ← (dImpl enc dec sk pk s t).run d}[badD enc dec sk pk z.2] ≤ wStep δ γ t d := by
  rcases t with (n | x) | ct
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_) zero_le
    dsimp only [dImpl, QueryImpl.add] at hz
    simp only [StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hP
  · rcases x with p | y
    · cases hc : d.cache (.inl p) with
      | some v =>
        refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_) zero_le
        dsimp only [dImpl, QueryImpl.add] at hz
        simp only [StateT.run_mk] at hz
        rw [hc] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hP
      | none =>
        simp only [wStep, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        dsimp only [dImpl, QueryImpl.add]
        simp only [StateT.run_mk]
        rw [hc]
        simp only [prEvent_map]
        have hP' : d.flag = false ∧ ¬ corrBad enc dec sk pk d.cache := by
          simp only [badD, not_or, Bool.not_eq_true] at hP
          exact hP
        refine (prEvent_mono_of_support _ _
          (fun v => (∃ q ∈ d.cons.filter (fun q => decide (q.1 = p)),
              enc q.1.1 q.1.2.1 v.1 = q.2) ∨
            (p.1 = pk ∧ dec sk (enc pk p.2.1 v.1) ≠ p.2.1)) fun v _ hv => ?_).trans ?_
        · simp only [badD, hP'.1, Bool.false_or] at hv
          rcases hv with hv | hv
          · left
            simp only [hits, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
            obtain ⟨q, hq, h1, h2⟩ := hv
            exact ⟨q, by simp [hq, h1], h1 ▸ h2⟩
          · right
            obtain ⟨u, salt, v', h1, h2⟩ := hv
            by_cases hup : (pk, u, salt) = p
            · subst hup
              rw [QueryCache.cacheQuery_self] at h1
              cases h1
              exact ⟨rfl, h2⟩
            · rw [QueryCache.cacheQuery_of_ne _ _ (show (Sum.inl (pk, u, salt) :
                foDom PK Msg Salt C Seed) ≠ .inl p from fun e => hup (Sum.inl.inj e))] at h1
              exact absurd ⟨u, salt, v', h1, h2⟩ hP'.2
        · refine (prEvent_or_le _ _ _).trans ?_
          rw [add_comm δ]
          refine add_le_add ?_ ?_
          · refine (prEvent_list_le _ _ _ γ fun q hq => ?_).trans (le_of_eq ?_)
            · rw [prV_fst (fun r => enc q.1.1 q.1.2.1 r = q.2), hd.2 q (List.mem_filter.mp hq).1]
              exact hγ _ _
            · rw [List.countP_eq_length_filter, mul_comm]
          · by_cases hpk : p.1 = pk
            · refine (prEvent_mono_of_support _ _ (fun v => dec sk (enc pk p.2.1 v.1) ≠ p.2.1)
                fun v _ hv => hv.2).trans ?_
              rw [prV_fst (fun r => dec sk (enc pk p.2.1 r) ≠ p.2.1)]
              exact hδ _
            · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
                fun v _ hv => hpk hv.1) zero_le
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_) zero_le
      dsimp only [dImpl, QueryImpl.add] at hz
      simp only [StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simpa only [badD, corrBad_congr (ro_inr_inl hw)] using hP
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_) zero_le
    dsimp only [dImpl, QueryImpl.add] at hz
    simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    dsimp only
    split_ifs <;> simpa only [badD, corrBad_congr (ro_inr_inl hw)] using hP

/-- The potential grows by at least `wStep` at every step. -/
theorem d_pot (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK) (s : Seed)
    (δ γ : ℝ≥0∞) (t : (advSpec PK Msg Salt C Seed Coins Key).Domain)
    (d : DSt PK Msg Salt C Seed Coins Key) (hd : DInv' pk d) (z)
    (hz : z ∈ support ((dImpl enc dec sk pk s t).run d)) :
    wStep δ γ t d + potΦ δ γ d ≤ potΦ δ γ z.2 := by
  rcases t with (n | x) | ct
  · dsimp only [dImpl, QueryImpl.add] at hz
    simp only [StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp [wStep]
  · rcases x with p | y
    · dsimp only [dImpl, QueryImpl.add] at hz
      simp only [StateT.run_mk] at hz
      cases hc : d.cache (.inl p) with
      | some v =>
        rw [hc] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp only [wStep, hc, Option.isSome_some, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero,
          potΦ, Nat.cast_add, Nat.cast_one]
        exact le_of_eq (by ring)
      | none =>
        rw [hc] at hz
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨v, -, rfl⟩ := hz
        have hcnt := cnt_step (pts := d.pts) (p := p) d.cons fun q hq e => by
          rcases hd.1 q hq with h | h
          · exact e ▸ h
          · rw [e, hc] at h
            cases h
        have hcnt' : ((cntOut d.pts d.cons : ℕ) : ℝ≥0∞) + (d.cons.countP fun q => decide (q.1 = p) : ℕ)
            ≤ (cntOut (d.pts.filter fun q => decide (q ≠ p)) d.cons : ℕ) := by
          exact_mod_cast hcnt
        simp only [wStep, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, potΦ,
          Nat.cast_add, Nat.cast_one]
        calc _ = δ * ((d.nG : ℝ≥0∞) + 1) + γ * (((cntOut d.pts d.cons : ℕ) : ℝ≥0∞) +
              (d.cons.countP fun q => decide (q.1 = p) : ℕ)) := by ring
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_right hcnt' γ)
    · dsimp only [dImpl, QueryImpl.add] at hz
      simp only [StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simp [wStep, potΦ]
  · dsimp only [dImpl, QueryImpl.add] at hz
    simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    dsimp only
    simp only [wStep, zero_add]
    have hcons : ∀ (pts' : List (PK × Msg × Salt)) (x : (PK × Msg × Salt) × C),
        (∀ q ∈ d.cons, q.1 ∉ d.pts → q.1 ∉ pts') →
        potΦ δ γ d ≤ potΦ δ γ (DSt.mk w.2 pts' (x :: d.cons) d.flag d.nG) := by
      intro pts' x h
      have h1 := cnt_mono d.cons h
      have h2 : cntOut pts' d.cons ≤ cntOut pts' (x :: d.cons) := by
        simp only [cntOut, List.countP_cons]
        omega
      have h3 : ((cntOut d.pts d.cons : ℕ) : ℝ≥0∞) ≤ (cntOut pts' (x :: d.cons) : ℕ) := by
        exact_mod_cast h1.trans h2
      exact add_le_add le_rfl (mul_le_mul_right h3 γ)
    split_ifs with h1 h2
    · exact le_of_eq rfl
    · exact hcons _ _ fun q _ hq => hq
    · refine hcons _ _ fun q hq hn => ?_
      rw [List.mem_cons, not_or]
      refine ⟨fun e => ?_, hn⟩
      rcases hd.1 q hq with h | h
      · exact hn h
      · rw [e] at h
        exact h1 h

/-- Each step adds at most one query to the first oracle, one pending point and one check, and
only at queries of the matching kinds. -/
theorem d_res (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK) (s : Seed)
    (t : (advSpec PK Msg Salt C Seed Coins Key).Domain) (d : DSt PK Msg Salt C Seed Coins Key) (z)
    (hz : z ∈ support ((dImpl enc dec sk pk s t).run d)) :
    z.2.nG ≤ d.nG + (if isG t = true then 1 else 0) ∧
      z.2.pts.length ≤ d.pts.length + (if isD t = true then 1 else 0) ∧
      z.2.cons.length ≤ d.cons.length + (if isD t = true then 1 else 0) := by
  rcases t with (n | x) | ct
  · dsimp only [dImpl, QueryImpl.add] at hz
    simp only [StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp
  · rcases x with p | y
    · dsimp only [dImpl, QueryImpl.add] at hz
      simp only [StateT.run_mk] at hz
      cases hc : d.cache (.inl p) with
      | some v =>
        rw [hc] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp [isG, isD]
      | none =>
        rw [hc] at hz
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨v, -, rfl⟩ := hz
        simp only [isG, isD, ↓reduceIte, Bool.false_eq_true, add_zero, le_refl, and_true,
          true_and]
        exact List.length_filter_le _ _
    · dsimp only [dImpl, QueryImpl.add] at hz
      simp only [StateT.run_mk, support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simp [isG, isD]
  · dsimp only [dImpl, QueryImpl.add] at hz
    simp only [StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    dsimp only
    simp only [isG, isD, Bool.false_eq_true, ↓reduceIte, add_zero]
    split_ifs <;> simp

/-- The initial state of the deferred game. -/
def d0 : DSt PK Msg Salt C Seed Coins Key := DSt.mk ∅ [] [] false 0

/-- Continuations with the same event probabilities on the support of a draw give binds with
the same event probabilities. -/
theorem prEvent_bind_congr_support' {α β γ' : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ') (E : β → Prop) (E' : γ' → Prop)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[E y] = Pr{let y ← g a}[E' y]) :
    Pr{let y ← mx >>= f}[E y] = Pr{let y ← mx >>= g}[E' y] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  exact lintegral_congr_ae (evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete h)

/-- The filling of pending points raises the bad event with probability at most
`δ * (pending points) + γ * (checks at pending points)`. -/
theorem fill_bad_le (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (δ γ : ℝ≥0∞) (hδ : ∀ u, Pr{let r ← $ᵗ Coins}[dec sk (enc pk u r) ≠ u] ≤ δ)
    (hγ : ∀ u c, Pr{let r ← $ᵗ Coins}[enc pk u r = c] ≤ γ)
    (d : DSt PK Msg Salt C Seed Coins Key) (hd : DInv' pk d) (hP : ¬ badD enc dec sk pk d) :
    Pr{let x ← fill enc d}[badX enc dec sk pk x] ≤ δ * d.pts.length + γ * cntIn d.pts d.cons := by
  unfold fill
  rw [prEvent_map]
  have hP' : d.flag = false ∧ ¬ corrBad enc dec sk pk d.cache := by
    simp only [badD, not_or, Bool.not_eq_true] at hP
    exact hP
  refine (prEvent_mono_of_support _ _
    (fun hv => (∃ q ∈ d.cons.filter (fun q => decide (q.1 ∈ d.pts)),
        ∃ v, hv q.1 = some v ∧ enc q.1.1 q.1.2.1 v.1 = q.2) ∨
      (∃ p ∈ d.pts, ∃ v, hv p = some v ∧ (p.1 = pk ∧ dec sk (enc pk p.2.1 v.1) ≠ p.2.1)))
    fun hv hhv h => ?_).trans ?_
  · simp only [Function.comp_apply, badX, toX, hP'.1, Bool.false_or] at h
    rcases h with h | h
    · left
      simp only [pend, List.any_eq_true] at h
      obtain ⟨q, hq, h⟩ := h
      cases hvq : hv q.1 with
      | none =>
        rw [hvq] at h
        cases h
      | some v =>
        rw [hvq] at h
        have hin : q.1 ∈ d.pts := by
          by_contra hn
          rw [fillFn_none hhv hn] at hvq
          cases hvq
        exact ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hin⟩, v, hvq, by simpa using h⟩
    · right
      obtain ⟨u, salt, v, h1, h2⟩ := h
      cases hcu : d.cache (.inl (pk, u, salt)) with
      | some v' =>
        have hv' : v' = v := by simpa [mergeC, hcu] using h1
        exact absurd ⟨u, salt, v', hcu, hv' ▸ h2⟩ hP'.2
      | none =>
        have h1' : hv (pk, u, salt) = some v := by simpa [mergeC, hcu] using h1
        have hin : (pk, u, salt) ∈ d.pts := by
          by_contra hn
          rw [fillFn_none hhv hn] at h1'
          cases h1'
        exact ⟨(pk, u, salt), hin, v, h1', rfl, h2⟩
  · refine (prEvent_or_le _ _ _).trans ?_
    rw [add_comm (δ * _)]
    refine add_le_add ?_ ?_
    · refine (prEvent_list_le _ _ _ γ fun q hq => ?_).trans (le_of_eq ?_)
      · have hq' := List.mem_filter.mp hq
        refine (fillFn_marg (of_decide_eq_true hq'.2)
          (fun v => enc q.1.1 q.1.2.1 v.1 = q.2)).trans ?_
        rw [prV_fst (fun r => enc q.1.1 q.1.2.1 r = q.2), hd.2 q hq'.1]
        exact hγ _ _
      · rw [cntIn, List.countP_eq_length_filter, mul_comm]
    · refine (prEvent_list_le _ _ _ δ fun p hp => ?_).trans (le_of_eq (mul_comm _ _))
      refine (fillFn_marg hp (fun v => p.1 = pk ∧ dec sk (enc pk p.2.1 v.1) ≠ p.2.1)).trans ?_
      by_cases hpk : p.1 = pk
      · refine (prEvent_mono_of_support _ _ (fun v => dec sk (enc pk p.2.1 v.1) ≠ p.2.1)
          fun v _ hv => hv.2).trans ?_
        rw [prV_fst (fun r => dec sk (enc pk p.2.1 r) ≠ p.2.1)]
        exact hδ _
      · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
          fun v _ hv => hpk hv.1) zero_le

/-- **The bad event of the deferred game.** For a program making at most `qG` queries to the
first oracle and at most `qD` decapsulation queries, the deferred game followed by the filling
of its pending points ends in a bad state of the joint game with probability at most
`δ * (qG + qD) + γ * qD`. -/
theorem d_bad_le (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK) (s : Seed)
    (δ γ : ℝ≥0∞) (hδ : ∀ u, Pr{let r ← $ᵗ Coins}[dec sk (enc pk u r) ≠ u] ≤ δ)
    (hγ : ∀ u c, Pr{let r ← $ᵗ Coins}[enc pk u r = c] ≤ γ)
    {α : Type} (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α) (qG qD : ℕ)
    (hG : IsQueryBoundP oa (fun t => isG t = true) qG)
    (hD : IsQueryBoundP oa (fun t => isD t = true) qD) :
    Pr{let y ← (simulateQ (dImpl enc dec sk pk s) oa).run d0 >>= fun z => fill enc z.2}[
      badX enc dec sk pk y] ≤ δ * (qG + qD) + γ * qD := by
  by_cases hK : δ * (qG + qD) + γ * qD = ⊤
  · rw [hK]
    exact le_top
  have hres : ∀ z ∈ support ((simulateQ (dImpl enc dec sk pk s) oa).run d0),
      potΨ δ γ z.2 ≤ δ * (qG + qD) + γ * qD := by
    intro z hz
    have h1 := IsQueryBoundP.resource_le_add_of_mem_support_run_simulateQ
      (fun d : DSt PK Msg Salt C Seed Coins Key => (d.nG : ℕ∞))
      (fun t d w hw => by
        have := (d_res enc dec sk pk s t d w hw).1
        split_ifs at this ⊢ <;> exact_mod_cast this) hG hz
    have h2 := IsQueryBoundP.resource_le_add_of_mem_support_run_simulateQ
      (fun d : DSt PK Msg Salt C Seed Coins Key => (d.pts.length : ℕ∞))
      (fun t d w hw => by
        have := (d_res enc dec sk pk s t d w hw).2.1
        split_ifs at this ⊢ <;> exact_mod_cast this) hD hz
    have h3 := IsQueryBoundP.resource_le_add_of_mem_support_run_simulateQ
      (fun d : DSt PK Msg Salt C Seed Coins Key => (d.cons.length : ℕ∞))
      (fun t d w hw => by
        have := (d_res enc dec sk pk s t d w hw).2.2
        split_ifs at this ⊢ <;> exact_mod_cast this) hD hz
    simp only [d0, List.length_nil, Nat.cast_zero, zero_add] at h1 h2 h3
    have h1' : z.2.nG ≤ qG := by exact_mod_cast h1
    have h2' : z.2.pts.length ≤ qD := by exact_mod_cast h2
    have h3' : z.2.cons.length ≤ qD := by exact_mod_cast h3
    have h12 : ((z.2.nG : ℝ≥0∞) + z.2.pts.length) ≤ qG + qD := by
      exact_mod_cast Nat.add_le_add h1' h2'
    have h3'' : (z.2.cons.length : ℝ≥0∞) ≤ qD := by exact_mod_cast h3'
    exact add_le_add (mul_le_mul_right h12 δ) (mul_le_mul_right h3'' γ)
  have key := FOTools.prEvent_le_of_potential (dImpl enc dec sk pk s) (badD enc dec sk pk)
    (DInv' pk) (potΦ δ γ)
    (fun t d hd z hz => d_inv enc dec sk pk s t d hd z hz)
    (fun t d hd z hz => le_add_self.trans (d_pot enc dec sk pk s δ γ t d hd z hz))
    (fun t d hd hP => ⟨wStep δ γ t d, d_bad enc dec sk pk s δ γ hδ hγ t d hd hP,
      fun z hz => d_pot enc dec sk pk s δ γ t d hd z hz⟩)
    (fun z => (fun x => (x, z.2)) <$> fill enc z.2) (fun y => badX enc dec sk pk y.1)
    (fun y => potΨ δ γ y.2) _ hK
    (fun z _ y hy => by
      simp only [support_map, Set.mem_image] at hy
      obtain ⟨x, -, rfl⟩ := hy
      have hc : ((cntOut z.2.pts z.2.cons : ℕ) : ℝ≥0∞) ≤ z.2.cons.length := by
        unfold cntOut
        exact_mod_cast List.countP_le_length
      exact add_le_add (mul_le_mul_right le_self_add δ) (mul_le_mul_right hc γ))
    (fun z hz hPz => by
      rw [prEvent_map]
      by_cases hΨ : potΨ δ γ z.2 ≤ δ * (qG + qD) + γ * qD
      · simp only [Function.comp_apply, hΨ, and_true]
        refine (fill_bad_le enc dec sk pk δ γ hδ hγ z.2 hz hPz).trans ?_
        have hsplit : potΨ δ γ z.2
            = potΦ δ γ z.2 + (δ * z.2.pts.length + γ * cntIn z.2.pts z.2.cons) := by
          unfold potΨ potΦ
          rw [← cnt_split z.2.pts z.2.cons]
          push_cast
          ring
        have hΦ : potΦ δ γ z.2 ≠ ⊤ :=
          ne_top_of_le_ne_top hK (le_trans (by rw [hsplit]; exact le_self_add) hΨ)
        calc _ = potΨ δ γ z.2 - potΦ δ γ z.2 := by rw [hsplit, ENNReal.add_sub_cancel_left hΦ]
          _ ≤ _ := tsub_le_tsub_right hΨ _
      · simp only [Function.comp_apply, hΨ, and_false]
        simp)
    oa d0 ⟨fun q hq => by simp [d0] at hq, fun q hq => by simp [d0] at hq⟩
    (by simp [badD, d0, corrBad])
  refine le_of_eq_of_le (prEvent_bind_congr_support' _ _
    (fun z => (fun x => (x, z.2)) <$> fill enc z.2) _
    (fun y => badX enc dec sk pk y.1 ∧ potΨ δ γ y.2 ≤ δ * (qG + qD) + γ * qD) fun z hz => ?_)
    (key.trans (le_of_eq ?_))
  · rw [prEvent_map]
    simp only [Function.comp_apply, hres z hz, and_true]
  · simp [potΦ, d0, cntOut]

/-- The initial state of the joint games. -/
def x0 : XSt PK Msg Salt C Seed Coins Key := XSt.mk ∅ (fun _ => false) false

theorem fill_d0 (enc : PK → Msg → Coins → C) :
    fill enc (d0 : DSt PK Msg Salt C Seed Coins Key) = pure x0 := by
  unfold fill d0
  simp only [fillFn, map_pure]
  unfold toX x0
  congr 2
  · ext x
    rcases x with p | y <;> simp [mergeC]

/-- **Decapsulation without the secret key.** For a key pair `(pk, sk)` whose encryption with
uniform coins decrypts wrongly with probability at most `δ` and hits any fixed ciphertext with
probability at most `γ`, for every message, and for every program making at most `qG` queries
to the first oracle and at most `qD` decapsulation queries, the run with decapsulation by `sk`
and the run with decapsulation by table search are within `δ * (qG + qD) + γ * qD` in total
variation. -/
theorem decaps_sim (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (sk : SK) (pk : PK)
    (s : Seed) (δ γ : ℝ≥0∞) (hδ : ∀ u, Pr{let r ← $ᵗ Coins}[dec sk (enc pk u r) ≠ u] ≤ δ)
    (hγ : ∀ u c, Pr{let r ← $ᵗ Coins}[enc pk u r = c] ≤ γ)
    {α : Type} [MeasurableSpace α] (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α)
    (qG qD : ℕ) (hG : IsQueryBoundP oa (fun t => isG t = true) qG)
    (hD : IsQueryBoundP oa (fun t => isD t = true) qD) :
    measureETVDist ((simulateQ (realImpl enc dec sk pk s) oa).run' ∅)
      ((simulateQ (simImpl enc pk s) oa).run' ∅) ≤ δ * (qG + qD) + γ * qD := by
  have hreal : (simulateQ (realImpl enc dec sk pk s) oa).run' ∅
      = (simulateQ (xImpl true enc dec sk pk s) oa).run' x0 := by
    rw [StateT.run'_eq, show (∅ : Cache PK Msg Salt C Seed Coins Key)
      = (x0 : XSt PK Msg Salt C Seed Coins Key).cache from rfl, x_real_run, StateT.run'_eq,
      Functor.map_map]
    rfl
  have hsimD : (simulateQ (simImpl enc pk s) oa).run' ∅
      = Prod.fst <$> (simulateQ (dImpl enc dec sk pk s) oa).run d0 := by
    rw [StateT.run'_eq, show (∅ : Cache PK Msg Salt C Seed Coins Key)
      = (d0 : DSt PK Msg Salt C Seed Coins Key).cache from rfl, d_run enc dec sk pk s,
      Functor.map_map]
    rfl
  have hX : (simulateQ (xImpl false enc dec sk pk s) oa).run x0 =ᵈ
      ((simulateQ (dImpl enc dec sk pk s) oa).run d0 >>= fun z =>
        (fun x => (z.1, x)) <$> fill enc z.2) := by
    have h := x_sim_fill enc dec sk pk s oa d0
      ⟨fun q hq => by simp [d0] at hq, fun q hq => by simp [d0] at hq⟩
    rwa [fill_d0, pure_bind] at h
  have hsimX : (simulateQ (simImpl enc pk s) oa).run' ∅ =ᵈ
      (simulateQ (xImpl false enc dec sk pk s) oa).run' x0 := by
    rw [hsimD, StateT.run'_eq]
    refine EvalDistEq.trans ?_ (hX.map Prod.fst).symm
    simp only [map_bind, Functor.map_map]
    rw [map_eq_bind_pure_comp]
    refine FOTools.bindD_support _ fun z _ => ?_
    rw [map_eq_bind_pure_comp]
    exact (EvalDistEq.bind_const _ _).symm
  have hTV : measureETVDist ((simulateQ (realImpl enc dec sk pk s) oa).run' ∅)
      ((simulateQ (simImpl enc pk s) oa).run' ∅) = measureETVDist
      ((simulateQ (xImpl false enc dec sk pk s) oa).run' x0)
      ((simulateQ (xImpl true enc dec sk pk s) oa).run' x0) := by
    rw [hreal, measureETVDist_comm]
    unfold measureETVDist
    rw [hsimX.evalDist_eq]
  rw [hTV]
  have hUB := OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run'_le_prEvent_bad
    (xImpl false enc dec sk pk s) (xImpl true enc dec sk pk s) (badX enc dec sk pk)
    (fun t st hst q => x_agree enc dec sk pk s t st hst q)
    (fun t st hb z hz => x_mono false enc dec sk pk s t st hb z hz)
    (fun t st hb z hz => x_mono true enc dec sk pk s t st hb z hz) oa x0
  refine hUB.trans ?_
  have hPr : Pr{let z ← (simulateQ (xImpl false enc dec sk pk s) oa).run x0}[badX enc dec sk pk z.2]
      = Pr{let y ← (simulateQ (dImpl enc dec sk pk s) oa).run d0 >>= fun z => fill enc z.2}[
        badX enc dec sk pk y] := by
    rw [hX.prEvent_eq]
    refine prEvent_bind_congr_support' _ _
      (fun z : α × DSt PK Msg Salt C Seed Coins Key => fill enc z.2) _ (badX enc dec sk pk)
      fun z _ => ?_
    rw [prEvent_map]
  rw [hPr]
  exact d_bad_le enc dec sk pk s δ γ hδ hγ oa qG qD hG hD

/-- The correctness error at a key pair: the largest probability, over messages, that decrypting
an encryption with uniform coins fails. -/
noncomputable def corrErr (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (pk : PK) (sk : SK) :
    ℝ≥0∞ :=
  ⨆ u : Msg, Pr{let r ← $ᵗ Coins}[dec sk (enc pk u r) ≠ u]

/-- The expected correctness error of a key generation, the `δ` of `δ`-correctness. -/
noncomputable def expCorrErr (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (kg : ProbComp (PK × SK)) : ℝ≥0∞ :=
  let : MeasurableSpace (PK × SK) := ⊤
  ∫⁻ kp, corrErr enc dec kp.1 kp.2 ∂𝒟[kg]

/-- **Decapsulation without the secret key, over key generation.** For a key generation `kg`
whose encryption is `γ`-spread at every key pair it outputs, and a program `P pk` making at most
`qG` queries to the first oracle and `qD` decapsulation queries, with a uniform rejection seed,
decapsulation with the secret key and decapsulation from the table are within
`expCorrErr enc dec kg * (qG + qD) + γ * qD` in total variation. -/
theorem decaps_sim_kg (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (kg : ProbComp (PK × SK)) (γ : ℝ≥0∞)
    (hγ : ∀ kp ∈ support kg, ∀ u c, Pr{let r ← $ᵗ Coins}[enc kp.1 u r = c] ≤ γ)
    {α : Type} [MeasurableSpace α]
    (P : PK → OracleComp (advSpec PK Msg Salt C Seed Coins Key) α) (qG qD : ℕ)
    (hG : ∀ pk, IsQueryBoundP (P pk) (fun t => isG t = true) qG)
    (hD : ∀ pk, IsQueryBoundP (P pk) (fun t => isD t = true) qD) :
    measureETVDist
      (do let kp ← kg; let s ← $ᵗ Seed
          (simulateQ (realImpl enc dec kp.2 kp.1 s) (P kp.1)).run' ∅)
      (do let kp ← kg; let s ← $ᵗ Seed
          (simulateQ (simImpl enc kp.1 s) (P kp.1)).run' ∅)
      ≤ expCorrErr enc dec kg * (qG + qD) + γ * qD := by
  let : MeasurableSpace (PK × SK) := ⊤
  let : MeasurableSpace Seed := ⊤
  refine (measureETVDist_bind_bind_le_lintegral kg _ _ measurable_from_top measurable_from_top
    (fun kp => corrErr enc dec kp.1 kp.2 * (qG + qD) + γ * qD)
    (evalDist.ae_of_forall_mem_support kg _ MeasurableSet.of_discrete fun kp hkp => ?_)).trans ?_
  · refine (measureETVDist_bind_bind_le_lintegral ($ᵗ Seed) _ _ measurable_from_top
      measurable_from_top (fun _ => corrErr enc dec kp.1 kp.2 * (qG + qD) + γ * qD)
      (Filter.Eventually.of_forall fun s => ?_)).trans ?_
    · refine (decaps_sim enc dec kp.2 kp.1 s (corrErr enc dec kp.1 kp.2) γ
        (fun u => le_iSup (fun u => Pr{let r ← $ᵗ Coins}[dec kp.2 (enc kp.1 u r) ≠ u]) u)
        (hγ kp hkp) (P kp.1) qG qD (hG kp.1) (hD kp.1)).trans (le_of_eq ?_)
      ring
    · rw [lintegral_const]
      exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)
  · rw [lintegral_add_right _ measurable_const, lintegral_mul_const _ measurable_from_top,
      lintegral_const]
    exact add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))

end Decaps

end SaltedFO

end PQSAP
