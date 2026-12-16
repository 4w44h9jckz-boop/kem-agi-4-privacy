/-
Privacy/FOTools.lean -- generic tools for the classical random-oracle proofs about `saltedFO`:
swapping independent draws, simulating one stateful handler by another through a randomized
filling of its state, and a potential bound on a bad state predicate for handlers whose steps
need not have the one-draw shape of VCVio's `IsPotentialStep`.

PROVED:

* `kernel_sim`: if each step of `impl₁`, started from a filling `fill s` of a state `s` of
  `impl₂`, has the distribution of the step of `impl₂` from `s` followed by a filling of the new
  state, for every `s` in an invariant that `impl₂` keeps, then the same holds for whole runs.
* `prEvent_le_of_potential`: a run whose every step out of a state where the bad predicate `P`
  fails fires `P` with probability at most a weight `w` that it adds to a potential `Φ`, followed
  by a final draw charged by its own bound, fires the final event, with the final potential at
  most `K`, with probability at most `K - Φ s`.
-/
import Privacy.SaltedFO
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace FOTools

/-- Independent draws commute in distribution. -/
theorem swapD {α β γ : Type} (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ) :
    (mx >>= fun a => my >>= fun b => f a b) =ᵈ (my >>= fun b => mx >>= fun a => f a b) := by
  let : MeasurableSpace γ := ⊤
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap mx my f)

/-- Continuations equal in distribution on the support of a draw give equal binds. -/
theorem bindD_support {α β : Type} (mx : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a ∈ support mx, f a =ᵈ g a) : (mx >>= f) =ᵈ (mx >>= g) := by
  let : MeasurableSpace β := ⊤
  exact EvalDistEq.of_evalDist_eq
    (evalDist_bind_congr_of_support mx f g fun a ha => (h a ha).evalDist_eq)

/-- Continuations with the same event probability on the support of a draw give binds with the
same event probability. -/
theorem prEvent_bind_congr_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (E : β → Prop) (h : ∀ a ∈ support mx, Pr{let y ← f a}[E y] = Pr{let y ← g a}[E y]) :
    Pr{let y ← mx >>= f}[E y] = Pr{let y ← mx >>= g}[E y] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  exact lintegral_congr_ae (evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete h)

/-- Simulation of `impl₁` by `impl₂` through a randomized filling of `impl₂`'s state. -/
theorem kernel_sim {ι : Type} {spec : OracleSpec ι} {σ₁ σ₂ : Type}
    (impl₁ : QueryImpl spec (StateT σ₁ ProbComp)) (impl₂ : QueryImpl spec (StateT σ₂ ProbComp))
    (fill : σ₂ → ProbComp σ₁) (Inv : σ₂ → Prop)
    (hinv : ∀ t s, Inv s → ∀ z ∈ support ((impl₂ t).run s), Inv z.2)
    (hstep : ∀ t s, Inv s → (fill s >>= fun x => (impl₁ t).run x) =ᵈ
        ((impl₂ t).run s >>= fun z => (fun x => (z.1, x)) <$> fill z.2))
    {α : Type} (oa : OracleComp spec α) (s : σ₂) (hs : Inv s) :
    (fill s >>= fun x => (simulateQ impl₁ oa).run x) =ᵈ
      ((simulateQ impl₂ oa).run s >>= fun z => (fun x => (z.1, x)) <$> fill z.2) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    calc (fill s >>= fun x => (impl₁ t).run x >>= fun us => (simulateQ impl₁ (k us.1)).run us.2)
        = ((fill s >>= fun x => (impl₁ t).run x) >>= fun us =>
            (simulateQ impl₁ (k us.1)).run us.2) := by rw [bind_assoc]
      _ =ᵈ (((impl₂ t).run s >>= fun z => (fun x => (z.1, x)) <$> fill z.2) >>= fun us =>
            (simulateQ impl₁ (k us.1)).run us.2) := (hstep t s hs).bind_left _
      _ = ((impl₂ t).run s >>= fun z => fill z.2 >>= fun x =>
            (simulateQ impl₁ (k z.1)).run x) := by
          simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
      _ =ᵈ ((impl₂ t).run s >>= fun z => (simulateQ impl₂ (k z.1)).run z.2 >>= fun w =>
            (fun x => (w.1, x)) <$> fill w.2) :=
          bindD_support _ fun z hz => ih z.1 z.2 (hinv t s hs z hz)
      _ = _ := by rw [bind_assoc]

/-- A bad event of probability at most `ε₁` and a bound `ε₂` on the continuation away from it
bound a bind by `ε₁ + ε₂`. -/
theorem prEvent_bind_le_of_bad {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (B : α → Prop) (E : β → Prop) {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : Pr{let a ← mx}[B a] ≤ ε₁) (h₂ : ∀ a ∈ support mx, ¬ B a → Pr{let y ← f a}[E y] ≤ ε₂) :
    Pr{let y ← mx >>= f}[E y] ≤ ε₁ + ε₂ := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  rw [prEvent_eq_evalDist_of_discrete] at h₁ ⊢
  have hbad : 𝒟[mx] {a | B a ∨ a ∉ support mx} ≤ ε₁ := by
    have h0 : 𝒟[mx] {a | a ∉ support mx} = 0 :=
      evalDist.apply_eq_zero_of_disjoint_support mx MeasurableSet.of_discrete fun x hx h => h hx
    calc 𝒟[mx] {a | B a ∨ a ∉ support mx} = 𝒟[mx] ({a | B a} ∪ {a | a ∉ support mx}) := rfl
      _ ≤ 𝒟[mx] {a | B a} + 𝒟[mx] {a | a ∉ support mx} := measure_union_le _ _
      _ ≤ ε₁ := by rw [h0, add_zero]; exact h₁
  refine evalDist_bind_apply_le_add_of_bad mx f Measurable.of_discrete MeasurableSet.of_discrete
    MeasurableSet.of_discrete hbad fun a ha => ?_
  simp only [Set.mem_ofPred_eq, not_or, not_not] at ha
  rw [← prEvent_eq_evalDist_of_discrete]
  exact h₂ a ha.2 ha.1

/-- **Potential bound with an invariant and a terminal draw.** Every step out of a state of the
invariant where `P` fails fires `P` with probability at most a weight `w` that it adds to `Φ`,
and no step lowers `Φ`. The run is followed by `g`, which never yields a `Ψ` below the final `Φ`
and, from a final state of the invariant where `P` fails, fires `Q` with `Ψ ≤ K` with
probability at most `K - Φ`. Then the run followed by `g` fires `Q` with `Ψ ≤ K` with
probability at most `K - Φ s`. -/
theorem prEvent_le_of_potential {ι : Type} {spec : OracleSpec ι} {σ α τ : Type}
    (so : QueryImpl spec (StateT σ ProbComp)) (P Inv : σ → Prop) (Φ : σ → ℝ≥0∞)
    (hinv : ∀ t s, Inv s → ∀ z ∈ support ((so t).run s), Inv z.2)
    (hmono : ∀ t s, Inv s → ∀ z ∈ support ((so t).run s), Φ s ≤ Φ z.2)
    (hstep : ∀ t s, Inv s → ¬ P s → ∃ w, Pr{let z ← (so t).run s}[P z.2] ≤ w ∧
        ∀ z ∈ support ((so t).run s), w + Φ s ≤ Φ z.2)
    (g : α × σ → ProbComp τ) (Q : τ → Prop) (Ψ : τ → ℝ≥0∞) (K : ℝ≥0∞) (hK : K ≠ ⊤)
    (hgmono : ∀ z, Inv z.2 → ∀ y ∈ support (g z), Φ z.2 ≤ Ψ y)
    (hg : ∀ z, Inv z.2 → ¬ P z.2 → Pr{let y ← g z}[Q y ∧ Ψ y ≤ K] ≤ K - Φ z.2)
    (oa : OracleComp spec α) (s : σ) (hs : Inv s) (hP : ¬ P s) :
    Pr{let y ← (simulateQ so oa).run s >>= g}[Q y ∧ Ψ y ≤ K] ≤ K - Φ s := by
  -- the potential never decreases along a run
  have hrun : ∀ {β : Type} (ob : OracleComp spec β) (s : σ), Inv s →
      ∀ z ∈ support ((simulateQ so ob).run s), Inv z.2 ∧ Φ s ≤ Φ z.2 := by
    intro β ob
    induction ob using OracleComp.inductionOn with
    | pure a =>
      intro s hs z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨hs, le_rfl⟩
    | query_bind t k ih =>
      intro s hs z hz
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨us, hus, hz⟩ := hz
      obtain ⟨h1, h2⟩ := ih us.1 us.2 (hinv t s hs us hus) z hz
      exact ⟨h1, (hmono t s hs us hus).trans h2⟩
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hg (a, s) hs hP
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
    obtain ⟨w, hw, hΦ⟩ := hstep t s hs hP
    by_cases hK' : w + Φ s ≤ K
    · have hfin : K - (w + Φ s) ≠ ⊤ := ne_top_of_le_ne_top hK tsub_le_self
      calc _ ≤ w + (K - (w + Φ s)) := by
            refine prEvent_bind_le_of_bad _ _ (fun z => P z.2) _ hw fun z hz hPz => ?_
            exact (ih z.1 z.2 (hinv t s hs z hz) hPz).trans (tsub_le_tsub_left (hΦ z hz) K)
        _ = K - Φ s := by
            rw [tsub_add_eq_tsub_tsub_swap, add_tsub_cancel_of_le
              (ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hK (le_add_self.trans hK'))
                hK')]
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y hy h => ?_)
        zero_le
      simp only [mem_support_bind_iff] at hy
      obtain ⟨z, hz, z', hz', hy⟩ := hy
      obtain ⟨hinv', hle⟩ := hrun (k z.1) z.2 (hinv t s hs z hz) z' hz'
      exact hK' ((hΦ z hz).trans (hle.trans ((hgmono z' hinv' y hy).trans h.2)))

end FOTools

end PQSAP
