import WasmProof.L.Defs
import WasmProof.IR

/-!
# The second emitter: equal IR traces give equal Wasm traces

`STb L base s σ` depends on `σ` only through what the IR's trace (`exec .std s σ`) shows: the
indices of loads and stores, the branches, the bounds of loops and the operands of `/` and
`%`. So two states whose IR traces are equal have equal `STb`, the same `fits`
(`STb_congr`), and equal `STL` (`STL_congr`).
-/

namespace WasmProof

open Wasm WasmEmit CT

variable {L : Layout} {base : UInt32}

theorem ETL_congr {σ₁ σ₂ : CT.State} : ∀ (e : Exp),
    (evalE .std σ₁ e).2 = (evalE .std σ₂ e).2 → ETL σ₁ e = ETL σ₂ e
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .bin op a b, h => by
    obtain ⟨ha, hb, hop⟩ := evalE_obs_bin h
    have e : opE op (eval σ₁ a) (eval σ₁ b) = opE op (eval σ₂ a) (eval σ₂ b) := by
      cases op
      case div => obtain ⟨e1, e2⟩ := hop rfl; rw [e1, e2]
      case mod => obtain ⟨e1, e2⟩ := hop rfl; rw [e1, e2]
      all_goals rfl
    simp only [ETL, ETL_congr a ha, ETL_congr b hb, e]
  | .un _ a, h => ETL_congr a h

/-- The iterations of a `for` loop. -/
theorem loopL_congr {b : Stmt}
    (hb : ∀ σ₁ σ₂, (exec .std b σ₁).2 = (exec .std b σ₂).2 →
      fits L b σ₁ = fits L b σ₂ ∧ STb L base b σ₁ = STb L base b σ₂)
    (i : Var) (lo : Word) :
    ∀ (n k : Nat) (σ₁ σ₂ : CT.State),
    (execLoop (exec .std b) i lo n k σ₁).2 = (execLoop (exec .std b) i lo n k σ₂).2 →
    loopFits (fits L b) (run b) i lo n k σ₁ = loopFits (fits L b) (run b) i lo n k σ₂ ∧
    loopTrL (STb L base b) (fits L b) (run b) i lo n k σ₁ =
      loopTrL (STb L base b) (fits L b) (run b) i lo n k σ₂ := by
  intro n
  induction n with
  | zero => intro k σ₁ σ₂ _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro k σ₁ σ₂ h
    obtain ⟨h1, h2⟩ := execLoop_obs_succ h
    obtain ⟨f1, s1⟩ := hb _ _ h1
    obtain ⟨f2, s2⟩ := ih (k + 1) _ _ h2
    simp only [loopFits, loopTrL, f1, s1, f2, s2]
    all_goals trivial

/-- The rounds of a `while` loop. -/
theorem whlL_congr {b : Stmt}
    (hb : ∀ σ₁ σ₂, (exec .std b σ₁).2 = (exec .std b σ₂).2 →
      fits L b σ₁ = fits L b σ₂ ∧ STb L base b σ₁ = STb L base b σ₂)
    (c : Exp) :
    ∀ (n : Nat) (σ₁ σ₂ : CT.State),
    (execWhile .std c (exec .std b) n σ₁).2 = (execWhile .std c (exec .std b) n σ₂).2 →
    whileFits c (fits L b) (run b) n σ₁ = whileFits c (fits L b) (run b) n σ₂ ∧
    whileTrL c (STb L base b) (fits L b) (run b) n σ₁ =
      whileTrL c (STb L base b) (fits L b) (run b) n σ₂ := by
  intro n
  induction n with
  | zero => intro σ₁ σ₂ _; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro σ₁ σ₂ h
    obtain ⟨hc, hiff, hr⟩ := execWhile_obs_succ h
    have ec := ETL_congr c hc
    by_cases h1 : eval σ₁ c = 0
    · have h2 : eval σ₂ c = 0 := Classical.not_not.mp (mt hiff.2 (fun h => h h1))
      simp [whileFits, whileTrL, h1, h2, ec]
    · have h2 : eval σ₂ c ≠ 0 := hiff.1 h1
      obtain ⟨hb1, hw⟩ := hr h1
      obtain ⟨f1, s1⟩ := hb _ _ hb1
      obtain ⟨f2, s2⟩ := ih _ _ hw
      simp only [whileFits, whileTrL, h1, h2, ec, f1, s1, f2, s2, ne_eq, not_false_eq_true,
        ite_true]
      all_goals trivial

/-- Equal IR traces give equal events of the second emitter's code, and the same `fits`. -/
theorem STb_congr : ∀ (s : Stmt) (σ₁ σ₂ : CT.State),
    (exec .std s σ₁).2 = (exec .std s σ₂).2 →
    fits L s σ₁ = fits L s σ₂ ∧ STb L base s σ₁ = STb L base s σ₂
  | .skip, _, _, _ => ⟨rfl, rfl⟩
  | .assign _ e, _, _, h => by
    simp only [fits, STb, ETL_congr e (exec_obs_assign h)] <;> trivial
  | .declassify _ e, _, _, h => by
    simp only [fits, STb, ETL_congr e (exec_obs_declassify h)] <;> trivial
  | .load _ _ i, _, _, h => by
    obtain ⟨he, hi⟩ := exec_obs_load h
    simp only [fits, STb, ETL_congr i he, hi] <;> trivial
  | .store _ i e, _, _, h => by
    obtain ⟨hi, he, hiv⟩ := exec_obs_store h
    simp only [fits, STb, ETL_congr i hi, ETL_congr e he, hiv] <;> trivial
  | .seq s t, σ₁, σ₂, h => by
    obtain ⟨h1, h2⟩ := exec_obs_seq h
    obtain ⟨f1, s1⟩ := STb_congr s _ _ h1
    obtain ⟨f2, s2⟩ := STb_congr t _ _ h2
    simp only [fits, STb, f1, s1, f2, s2] <;> trivial
  | .ite c s t, σ₁, σ₂, h => by
    obtain ⟨hc, hiff, hs, ht⟩ := exec_obs_ite h
    have ec := ETL_congr c hc
    by_cases h1 : eval σ₁ c = 0
    · have h2 : eval σ₂ c = 0 := Classical.not_not.mp (mt hiff.2 (fun h => h h1))
      obtain ⟨f1, s1⟩ := STb_congr t _ _ (ht h1)
      simp [fits, STb, h1, h2, ec, f1, s1]
    · have h2 : eval σ₂ c ≠ 0 := hiff.1 h1
      obtain ⟨f1, s1⟩ := STb_congr s _ _ (hs h1)
      simp [fits, STb, h1, h2, ec, f1, s1]
  | .loop i lo hi b, σ₁, σ₂, h => by
    obtain ⟨hlo, hhi, el, eh, hl⟩ := exec_obs_loop h
    obtain ⟨f1, s1⟩ := loopL_congr (fun τ₁ τ₂ hτ => STb_congr b τ₁ τ₂ hτ) i (eval σ₁ lo) _ 0
      _ _ hl
    simp only [fits, STb, ETL_congr lo hlo, ETL_congr hi hhi, ← el, ← eh, f1, s1]
    all_goals trivial
  | .whl c fuel b, σ₁, σ₂, h => by
    obtain ⟨f1, s1⟩ := whlL_congr (fun τ₁ τ₂ hτ => STb_congr b τ₁ τ₂ hτ) c fuel _ _ h
    simp only [fits, STb, f1, s1]
    all_goals trivial

/-- Equal IR traces give equal events of `run(base)`, and the same `fits`. -/
theorem STL_congr (s : Stmt) (σ₁ σ₂ : CT.State) (h : (exec .std s σ₁).2 = (exec .std s σ₂).2) :
    fits L s σ₁ = fits L s σ₂ ∧ STL L base s σ₁ = STL L base s σ₂ := by
  obtain ⟨hf, hs⟩ := STb_congr (L := L) (base := base) s σ₁ σ₂ h
  exact ⟨hf, by simp only [STL, hf, hs]⟩

end WasmProof
