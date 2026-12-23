import KemImpl.Correct.X25519Finv

/-!
# X25519 correctness, part 4: the canonical form
-/

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

theorem wr_canon (pfx r : String) : Wr (canon pfx r) pfx [r] ["c"] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (wr_carry pfx r).mono (by simp) (by simp)
  · exact (Wr.assign pfx "c" _).mono (by simp) (by simp)
  · exact (Wr.assign pfx "c" _).mono (by simp) (by simp)
  · exact (Wr.assign pfx "c" _).mono (by simp) (by simp)
  · exact (Wr.assign pfx "c" _).mono (by simp) (by simp)
  · exact (Wr.assign pfx "c" _).mono (by simp) (by simp)
  · exact (Wr.assign pfx "c" _).mono (by simp) (by simp)
  · exact (Wr.assignL pfx r 0 _).mono (by simp) (by simp)
  · exact (wr_carryChain pfx r).mono (by simp) (by simp)
  · exact (Wr.assignL pfx r 4 _).mono (by simp) (by simp)

theorem wa_carryChain (pfx f : String) : (carryChain pfx f).wa = [] := by
  simp [carryChain, carryStep, Stmt.wa_block, List.flatMap_eq_nil_iff]
  intro x i _ h
  rcases h with rfl | rfl <;> rfl

@[simp] theorem wa_canon (pfx r : String) : (canon pfx r).wa = [] := by
  simp [canon, wa_carry, wa_carryChain, Stmt.wa_block, Stmt.wa]

/-- One step of the scalar chain: `c := e` leaves every limb. -/
theorem get_set_c {pfx r : String} (σ : State) (w : Word) (j : Nat) :
    (σ.set (V pfx "c") w).get (L pfx r j) = σ.get (L pfx r j) :=
  State.get_set_ne _ _ _ _ (fun e => L_ne_V (by decide : ND "c") pfx r j e.symm)

theorem toNat_chain (σ : State) (pfx r : String) (k : Nat)
    (h : lv σ pfx r k + (σ.get (V pfx "c")).toNat / 2 ^ 51 < 2 ^ 64) :
    (eval σ (v (L pfx r k) + (v (V pfx "c") >>> 51))).toNat =
      lv σ pfx r k + (σ.get (V pfx "c")).toNat / 2 ^ 51 := by
  show (σ.get (L pfx r k) + (σ.get (V pfx "c") >>> (51 : Word))).toNat = _
  have e := toNat_shr (σ.get (V pfx "c")) 51 (by decide)
  rw [show (51 : Word).toNat = 51 from rfl] at e
  rw [toNat_add_of_lt _ _ (by rw [e]; exact h), e]; rfl

/-- `canon` leaves the canonical limbs of a reduced element: limbs below `2^51` that stand for
its value in `[0, p)`. -/
theorem canon_ok (pfx r : String) {σ : State} {x : Nat} (h : EV σ pfx r x) :
    (∀ j < 5, lv (run (canon pfx r) σ) pfx r j < 2 ^ 51) ∧ fval (run (canon pfx r) σ) pfx r = x := by
  have b0 := h.1.lt 0 (by omega); have b1 := h.1.lt 1 (by omega); have b2 := h.1.lt 2 (by omega)
  have b3 := h.1.lt 3 (by omega); have b4 := h.1.lt 4 (by omega)
  have hx := h.2
  unfold val at hx
  -- 1. one carry pass
  rw [canon, CT.run_block_cons]
  obtain ⟨c1, _, hv1, hr1, hr10⟩ := carry_correct pfx r σ (fun j hj => by
    have := h.1.lt j hj; omega)
  have hc1 : c1 ≤ 1 := by unfold fval at hv1; rw [p_eq] at hv1; omega
  generalize run (carry pfx r) σ = σ1 at hv1 hr1 hr10
  have x1 := hr1 1 (by omega) (by omega); have x2 := hr1 2 (by omega) (by omega)
  have x3 := hr1 3 (by omega) (by omega); have x4 := hr1 4 (by omega) (by omega)
  -- 2. the carries of `r + 19`
  rw [CT.run_block_cons, run_assign]
  have g : (eval σ1 (v (L pfx r 0) + 19)).toNat = lv σ1 pfx r 0 + 19 := by
    have e0 : (eval σ1 (v (L pfx r 0))).toNat = lv σ1 pfx r 0 := rfl
    have e1 : (eval σ1 (19 : Exp)).toNat = 19 := rfl
    rw [show eval σ1 (v (L pfx r 0) + 19) = eval σ1 (v (L pfx r 0)) + eval σ1 (19 : Exp) from rfl,
      toNat_add_of_lt _ _ (by rw [e0, e1]; omega), e0, e1]
  have g1 : ((σ1.set (V pfx "c") (eval σ1 (v (L pfx r 0) + 19))).get (V pfx "c")).toNat =
      lv σ1 pfx r 0 + 19 := by rw [State.get_set_self, g]
  have l1 : ∀ j, lv (σ1.set (V pfx "c") (eval σ1 (v (L pfx r 0) + 19))) pfx r j = lv σ1 pfx r j :=
    fun j => by unfold lv; rw [get_set_c]
  generalize σ1.set (V pfx "c") (eval σ1 (v (L pfx r 0) + 19)) = σ2 at g1 l1
  rw [CT.run_block_cons, run_assign]
  have g2 : ((σ2.set (V pfx "c") (eval σ2 (v (L pfx r 1) + (v (V pfx "c") >>> 51)))).get
      (V pfx "c")).toNat = lv σ1 pfx r 1 + (lv σ1 pfx r 0 + 19) / 2 ^ 51 := by
    rw [State.get_set_self, toNat_chain σ2 pfx r 1 (by rw [l1, g1]; omega), l1, g1]
  have l2 : ∀ j, lv (σ2.set (V pfx "c") (eval σ2 (v (L pfx r 1) + (v (V pfx "c") >>> 51)))) pfx r j =
      lv σ1 pfx r j := fun j => by unfold lv at *; rw [get_set_c, l1]
  generalize σ2.set (V pfx "c") (eval σ2 (v (L pfx r 1) + (v (V pfx "c") >>> 51))) = σ3 at g2 l2
  rw [CT.run_block_cons, run_assign]
  have g3 : ((σ3.set (V pfx "c") (eval σ3 (v (L pfx r 2) + (v (V pfx "c") >>> 51)))).get
      (V pfx "c")).toNat =
      lv σ1 pfx r 2 + (lv σ1 pfx r 1 + (lv σ1 pfx r 0 + 19) / 2 ^ 51) / 2 ^ 51 := by
    rw [State.get_set_self, toNat_chain σ3 pfx r 2 (by rw [l2, g2]; omega), l2, g2]
  have l3 : ∀ j, lv (σ3.set (V pfx "c") (eval σ3 (v (L pfx r 2) + (v (V pfx "c") >>> 51)))) pfx r j =
      lv σ1 pfx r j := fun j => by unfold lv at *; rw [get_set_c, l2]
  generalize σ3.set (V pfx "c") (eval σ3 (v (L pfx r 2) + (v (V pfx "c") >>> 51))) = σ4 at g3 l3
  rw [CT.run_block_cons, run_assign]
  have g4 : ((σ4.set (V pfx "c") (eval σ4 (v (L pfx r 3) + (v (V pfx "c") >>> 51)))).get
      (V pfx "c")).toNat = lv σ1 pfx r 3 +
        (lv σ1 pfx r 2 + (lv σ1 pfx r 1 + (lv σ1 pfx r 0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 := by
    rw [State.get_set_self, toNat_chain σ4 pfx r 3 (by rw [l3, g3]; omega), l3, g3]
  have l4 : ∀ j, lv (σ4.set (V pfx "c") (eval σ4 (v (L pfx r 3) + (v (V pfx "c") >>> 51)))) pfx r j =
      lv σ1 pfx r j := fun j => by unfold lv at *; rw [get_set_c, l3]
  generalize σ4.set (V pfx "c") (eval σ4 (v (L pfx r 3) + (v (V pfx "c") >>> 51))) = σ5 at g4 l4
  rw [CT.run_block_cons, run_assign]
  have g5 : ((σ5.set (V pfx "c") (eval σ5 (v (L pfx r 4) + (v (V pfx "c") >>> 51)))).get
      (V pfx "c")).toNat = lv σ1 pfx r 4 + (lv σ1 pfx r 3 +
        (lv σ1 pfx r 2 + (lv σ1 pfx r 1 + (lv σ1 pfx r 0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) /
          2 ^ 51 := by
    rw [State.get_set_self, toNat_chain σ5 pfx r 4 (by rw [l4, g4]; omega), l4, g4]
  have l5 : ∀ j, lv (σ5.set (V pfx "c") (eval σ5 (v (L pfx r 4) + (v (V pfx "c") >>> 51)))) pfx r j =
      lv σ1 pfx r j := fun j => by unfold lv at *; rw [get_set_c, l4]
  generalize σ5.set (V pfx "c") (eval σ5 (v (L pfx r 4) + (v (V pfx "c") >>> 51))) = σ6 at g5 l5
  rw [CT.run_block_cons, run_assign]
  have g6 : ((σ6.set (V pfx "c") (eval σ6 (v (V pfx "c") >>> 51))).get (V pfx "c")).toNat =
      (fval σ1 pfx r + 19) / 2 ^ 255 := by
    rw [State.get_set_self]
    show (σ6.get (V pfx "c") >>> (51 : Word)).toNat = _
    rw [toNat_shr _ _ (by decide), show (51 : Word).toNat = 51 from rfl, g5]
    unfold fval
    omega
  have l6 : ∀ j, lv (σ6.set (V pfx "c") (eval σ6 (v (V pfx "c") >>> 51))) pfx r j =
      lv σ1 pfx r j := fun j => by unfold lv at *; rw [get_set_c, l5]
  generalize σ6.set (V pfx "c") (eval σ6 (v (V pfx "c") >>> 51)) = σ7 at g6 l6
  have hF : fval σ1 pfx r < 2 ^ 255 + 19 := by unfold fval; omega
  generalize hcv : (fval σ1 pfx r + 19) / 2 ^ 255 = cv at g6
  have hcv1 : cv ≤ 1 := by omega
  -- 3. r_0 += 19 c
  rw [CT.run_block_cons, run_assign]
  have e19 : (eval σ7 (19 * v (V pfx "c"))).toNat = 19 * cv := by
    show ((19 : Word) * σ7.get (V pfx "c")).toNat = _
    rw [toNat_mul_of_lt _ _ (by rw [g6, show (19 : Word).toNat = 19 from rfl]; omega), g6]; rfl
  have m0 : lv (σ7.set (L pfx r 0) (eval σ7 (v (L pfx r 0) + 19 * v (V pfx "c")))) pfx r 0 =
      lv σ1 pfx r 0 + 19 * cv := by
    unfold lv
    rw [State.get_set_self]
    show (σ7.get (L pfx r 0) + eval σ7 (19 * v (V pfx "c"))).toNat = _
    have e0 : (σ7.get (L pfx r 0)).toNat = lv σ1 pfx r 0 := l6 0
    rw [toNat_add_of_lt _ _ (by rw [e0, e19]; omega), e0, e19]; rfl
  have mj : ∀ j, j ≠ 0 → lv (σ7.set (L pfx r 0) (eval σ7 (v (L pfx r 0) + 19 * v (V pfx "c"))))
      pfx r j = lv σ1 pfx r j := by
    intro j hj
    unfold lv at *
    rw [State.get_set_ne _ _ _ _ (fun e => hj ((L_inj ..).1 e).symm), l6]
  generalize σ7.set (L pfx r 0) (eval σ7 (v (L pfx r 0) + 19 * v (V pfx "c"))) = σ8 at m0 mj
  clear g g1 g2 g3 g4 g5 g6 l1 l2 l3 l4 l5 l6 e19
  -- 4. the carry chain
  rw [CT.run_block_cons]
  obtain ⟨k0, k1, k2, k3, k4⟩ := carryChain_lv pfx r σ8 (fun j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · rw [m0]; omega
    · rw [mj 1 (by omega)]; omega
    · rw [mj 2 (by omega)]; omega
    · rw [mj 3 (by omega)]; omega
    · rw [mj 4 (by omega)]; omega)
  have mj1 := mj 1 (by omega); have mj2 := mj 2 (by omega); have mj3 := mj 3 (by omega)
  have mj4 := mj 4 (by omega)
  simp only [m0, mj1, mj2, mj3, mj4] at k0 k1 k2 k3 k4
  generalize run (carryChain pfx r) σ8 = σ9 at k0 k1 k2 k3 k4
  -- 5. drop bit 255
  rw [run_block_single, run_assign]
  have t4 : lv (σ9.set (L pfx r 4) (eval σ9 (v (L pfx r 4) &&& .const mask))) pfx r 4 =
      lv σ9 pfx r 4 % 2 ^ 51 := by
    unfold lv; rw [State.get_set_self]; exact toNat_and_mask _
  have tj : ∀ j, j ≠ 4 → lv (σ9.set (L pfx r 4) (eval σ9 (v (L pfx r 4) &&& .const mask))) pfx r j =
      lv σ9 pfx r j := by
    intro j hj
    unfold lv
    rw [State.get_set_ne _ _ _ _ (fun e => hj ((L_inj ..).1 e).symm)]
  have hfin : fval (σ9.set (L pfx r 4) (eval σ9 (v (L pfx r 4) &&& .const mask))) pfx r =
      lv σ9 pfx r 0 + 2 ^ 51 * lv σ9 pfx r 1 + 2 ^ 102 * lv σ9 pfx r 2 + 2 ^ 153 * lv σ9 pfx r 3 +
        2 ^ 204 * (lv σ9 pfx r 4 % 2 ^ 51) := by
    unfold fval; rw [t4, tj 0 (by omega), tj 1 (by omega), tj 2 (by omega), tj 3 (by omega)]
  refine ⟨fun j hj => ?_, ?_⟩
  · match j, hj with
    | 0, _ => rw [tj 0 (by omega), k0]; exact Nat.mod_lt _ (by decide)
    | 1, _ => rw [tj 1 (by omega), k1]; exact Nat.mod_lt _ (by decide)
    | 2, _ => rw [tj 2 (by omega), k2]; exact Nat.mod_lt _ (by decide)
    | 3, _ => rw [tj 3 (by omega), k3]; exact Nat.mod_lt _ (by decide)
    | 4, _ => rw [t4]; exact Nat.mod_lt _ (by decide)
  · rw [hfin, ← hx, ← hv1]
    have hS : lv σ9 pfx r 0 + 2 ^ 51 * lv σ9 pfx r 1 + 2 ^ 102 * lv σ9 pfx r 2 +
        2 ^ 153 * lv σ9 pfx r 3 + 2 ^ 204 * lv σ9 pfx r 4 = fval σ1 pfx r + 19 * cv := by
      rw [k0, k1, k2, k3, k4]; unfold fval; omega
    have d0 : lv σ9 pfx r 0 < 2 ^ 51 := by rw [k0]; exact Nat.mod_lt _ (by decide)
    have d1 : lv σ9 pfx r 1 < 2 ^ 51 := by rw [k1]; exact Nat.mod_lt _ (by decide)
    have d2 : lv σ9 pfx r 2 < 2 ^ 51 := by rw [k2]; exact Nat.mod_lt _ (by decide)
    have d3 : lv σ9 pfx r 3 < 2 ^ 51 := by rw [k3]; exact Nat.mod_lt _ (by decide)
    clear k0 k1 k2 k3 k4 hfin tj t4
    generalize fval σ1 pfx r = F at hS hcv hF ⊢
    generalize lv σ9 pfx r 0 = e0 at hS d0 ⊢
    generalize lv σ9 pfx r 1 = e1 at hS d1 ⊢
    generalize lv σ9 pfx r 2 = e2 at hS d2 ⊢
    generalize lv σ9 pfx r 3 = e3 at hS d3 ⊢
    generalize lv σ9 pfx r 4 = e4 at hS ⊢
    rw [p_eq]
    rcases (by omega : cv = 0 ∨ cv = 1) with rfl | rfl
    · have hFp : F < 2 ^ 255 - 19 := by omega
      have : e4 < 2 ^ 51 := by omega
      rw [Nat.mod_eq_of_lt this]
      omega
    · have hFp : 2 ^ 255 - 19 ≤ F := by omega
      omega

end KemImpl.Correct.X25519Proof
