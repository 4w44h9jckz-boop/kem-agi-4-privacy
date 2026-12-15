import KemImpl.Correct.X25519Finv

/-!
# X25519 correctness, part 4: the canonical form
-/

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

theorem sv_inj {x y : Word} (h : sv x = sv y) : x = y := by
  unfold sv at h; exact UInt64.toBitVec_inj.1 (BitVec.toInt_inj.1 h)

/-- The borrow: `sar(x, 16) & 1` is 1 exactly when `x < 0`, for `x ∈ [-2^16, 2^16)`. -/
theorem sv_borrow (x : Word) (h1 : -65536 ≤ sv x) (h2 : sv x < 65536) :
    sv (sarW x 16 &&& 1) = -(sv x / 65536) := by
  have hs := sv_sar16 x
  by_cases hneg : sv x < 0
  · have e : sv (sarW x 16) = -1 := by rw [hs]; omega
    have e2 : sarW x 16 = 0xFFFFFFFFFFFFFFFF := sv_inj (by rw [e]; decide)
    rw [e2, show sv x / 65536 = -1 by omega]; decide
  · have e : sv (sarW x 16) = 0 := by rw [hs]; omega
    have e2 : sarW x 16 = 0 := sv_inj (by rw [e]; decide)
    rw [e2, show sv x / 65536 = 0 by omega]; decide

/-- `run_limbwise` with scalar reads allowed. -/
theorem run_limbwise' (pfx dst : String) (hd : ND dst) (E : Nat → Exp) (σ : State)
    (hE : ∀ k < 16, ∀ y ∈ (E k).vars, (∃ g, ND g ∧ y = L pfx g k) ∨ (∃ x, ND x ∧ y = V pfx x)) :
    ∀ j < 16, (run (block (limbs.map fun i => L pfx dst i ::= E i)) σ).get (L pfx dst j) =
      eval σ (E j) := by
  have h := run_assigns (L pfx dst) E 16 (assignsOK_of _ _ _
    (fun i hi j hj hij => L_ne pfx dst i j hi hj hij)
    (fun k hk j hj y hy => by
      rcases hE k hk y hy with ⟨g, hg, rfl⟩ | ⟨x, hx, rfl⟩
      · exact L_ne_L' hd hg pfx (by omega) hk (Or.inr (by omega))
      · exact L_ne_V hx pfx dst j)) σ
  exact h.1

/-! ## Conditional subtraction of `p` -/

/-- Step `i` of the borrow chain of `condSubP`. -/
def csStep (pfx r : String) (i : Nat) : List Stmt :=
  if i = 0 then [L pfx "q" 0 ::= v (L pfx r 0) - .const (pLimb 0)]
  else [L pfx "q" i ::= v (L pfx r i) - .const (pLimb i) - (sar (v (L pfx "q" (i - 1))) 16 &&& 1),
        L pfx "q" (i - 1) ::= v (L pfx "q" (i - 1)) &&& 0xffff]

theorem condSubP_eq (pfx r : String) : condSubP pfx r = block [
    block ((List.range 16).flatMap (csStep pfx r)),
    V pfx "c" ::= sar (v (L pfx "q" 15)) 16 &&& 1,
    L pfx "q" 15 ::= v (L pfx "q" 15) &&& 0xffff,
    V pfx "c" ::= v (V pfx "c") - 1,
    block (limbs.map fun i => L pfx r i ::= select (v (V pfx "c")) (v (L pfx "q" i)) (v (L pfx r i)))] :=
  rfl

/-- Limb `i` of `p`, as an integer. -/
def pv (i : Nat) : Int := ((pLimb i).toNat : Int)

theorem sv_pLimb (i : Nat) : sv (pLimb i) = pv i := sv_of_lt _ (by unfold pLimb; split <;> (try split) <;> decide)

theorem pv_bounds (i : Nat) : 0 ≤ pv i ∧ pv i < 65536 := by
  unfold pv pLimb; split <;> (try split) <;> decide

theorem wsum_pv : wsum pv 16 = pInt := by decide

def csUpTo (pfx r : String) (k : Nat) (σ : State) : State :=
  run (block ((List.range k).flatMap (csStep pfx r))) σ

theorem cs_alg (W a b rk pk P : Int) (hb : a % 65536 = a + 65536 * b) :
    W + a % 65536 * P + (rk - pk - b) * (65536 * P) = (W + a * P) + (rk - pk) * (65536 * P) := by
  rw [hb]; grind

theorem csUpTo_spec (pfx r : String) (hr : ND r) (hrq : r ≠ "q") (σ : State)
    (h : ∀ j < 16, 0 ≤ sv (σ.get (L pfx r j)) ∧ sv (σ.get (L pfx r j)) < 65536) :
    ∀ k, 1 ≤ k → k ≤ 16 →
      (∀ j < 16, (csUpTo pfx r k σ).get (L pfx r j) = σ.get (L pfx r j)) ∧
      (∀ j, j + 1 < k → 0 ≤ sv ((csUpTo pfx r k σ).get (L pfx "q" j)) ∧
        sv ((csUpTo pfx r k σ).get (L pfx "q" j)) < 65536) ∧
      -65536 ≤ sv ((csUpTo pfx r k σ).get (L pfx "q" (k - 1))) ∧
      sv ((csUpTo pfx r k σ).get (L pfx "q" (k - 1))) < 65536 ∧
      wsum (fun j => sv ((csUpTo pfx r k σ).get (L pfx "q" j))) k =
        wsum (fun j => sv (σ.get (L pfx r j)) - pv j) k := by
  have hq : ND "q" := by decide
  have hrq' : ∀ i j, L pfx "q" i ≠ L pfx r j := fun i j => L_ne_L hq hr (Ne.symm hrq) pfx i j
  intro k hk1 hk2
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have e : csUpTo pfx r 1 σ = σ.set (L pfx "q" 0) (σ.get (L pfx r 0) - pLimb 0) := rfl
      rw [e]
      have h0 := h 0 (by omega)
      have hp := pv_bounds 0
      have hs : sv (σ.get (L pfx r 0) - pLimb 0) = sv (σ.get (L pfx r 0)) - pv 0 := by
        rw [sv_sub _ _ (by rw [sv_pLimb]; omega) (by rw [sv_pLimb]; omega), sv_pLimb]
      refine ⟨fun j _ => State.get_set_ne _ _ _ _ (hrq' 0 j), fun j hj => absurd hj (by omega),
        ?_, ?_, ?_⟩
      · rw [State.get_set_self, hs]; omega
      · rw [State.get_set_self, hs]; omega
      · simp only [wsum, State.get_set_self, hs]
    · obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega) (by omega)
      have hstep : csUpTo pfx r (k + 1) σ = run (block (csStep pfx r k)) (csUpTo pfx r k σ) :=
        run_flatMap_succ ..
      rw [hstep]
      generalize csUpTo pfx r k σ = τ at i1 i2 i3 i4 i5
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at i3 i4 ⊢
      have hne : L pfx "q" (k' + 1) ≠ L pfx "q" k' := L_ne pfx "q" _ _ (by omega) (by omega) (by omega)
      have e : run (block (csStep pfx r (k' + 1))) τ =
          (τ.set (L pfx "q" (k' + 1)) (τ.get (L pfx r (k' + 1)) - pLimb (k' + 1) -
            (sarW (τ.get (L pfx "q" k')) 16 &&& 1))).set (L pfx "q" k')
            (τ.get (L pfx "q" k') &&& 0xffff) := by
        simp only [csStep, show k' + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel]
        rw [CT.run_block_cons, run_block_single, run_assign, run_assign]
        congr 1
        show (τ.set _ _).get (L pfx "q" k') &&& 65535 = _
        rw [State.get_set_ne _ _ _ _ hne]
      rw [e]
      generalize ha : τ.get (L pfx "q" k') = a at i3 i4
      generalize hrk : τ.get (L pfx r (k' + 1)) = rk
      have hrk' : rk = σ.get (L pfx r (k' + 1)) := by rw [← hrk, i1 _ (by omega)]
      have hb := sv_borrow a i3 i4
      generalize sarW a 16 &&& 1 = b at hb
      have hrb := h (k' + 1) (by omega)
      rw [← hrk'] at hrb
      have hp := pv_bounds (k' + 1)
      have hin : sv (rk - pLimb (k' + 1)) = sv rk - pv (k' + 1) := by
        rw [sv_sub _ _ (by rw [sv_pLimb]; omega) (by rw [sv_pLimb]; omega), sv_pLimb]
      have hnew : sv (rk - pLimb (k' + 1) - b) = sv rk - pv (k' + 1) - sv b := by
        rw [sv_sub _ _ (by rw [hin]; omega) (by rw [hin]; omega), hin]
      have hmask := sv_and_ffff a
      have get_new : ∀ j < 16,
          ((τ.set (L pfx "q" (k' + 1)) (rk - pLimb (k' + 1) - b)).set (L pfx "q" k')
            (a &&& 0xffff)).get (L pfx "q" j) =
          if j = k' then a &&& 0xffff else if j = k' + 1 then rk - pLimb (k' + 1) - b
          else τ.get (L pfx "q" j) := by
        intro j hj
        simp only [State.get_set]
        by_cases hjk : j = k'
        · subst hjk; simp
        · have n1 : L pfx "q" k' ≠ L pfx "q" j := L_ne pfx "q" _ _ (by omega) hj (Ne.symm hjk)
          by_cases hjk1 : j = k' + 1
          · subst hjk1; simp [n1]
          · have n2 : L pfx "q" (k' + 1) ≠ L pfx "q" j :=
              L_ne pfx "q" _ _ (by omega) hj (Ne.symm hjk1)
            simp [n1, n2, hjk, hjk1]
      refine ⟨fun j _ => ?_, fun j hj => ?_, ?_, ?_, ?_⟩
      · rw [State.get_set_ne _ _ _ _ (hrq' _ j), State.get_set_ne _ _ _ _ (hrq' _ j)]
        exact i1 j (by omega)
      · rw [get_new j (by omega)]
        by_cases hjk : j = k'
        · simp only [hjk, ite_true, hmask]; omega
        · simp only [hjk, show j ≠ k' + 1 by omega, ite_false]
          exact i2 j (by omega)
      · rw [get_new _ (by omega), ite_eq_right (by omega), ite_eq_left rfl, hnew]; omega
      · rw [get_new _ (by omega), ite_eq_right (by omega), ite_eq_left rfl, hnew]; omega
      · -- the sum
        show wsum _ (k' + 1) + _ * 2 ^ (16 * (k' + 1)) = wsum _ (k' + 1) + _
        dsimp only
        rw [get_new _ (by omega), ite_eq_right (by omega), ite_eq_left rfl, hnew]
        have hlow : wsum (fun j => sv (((τ.set (L pfx "q" (k' + 1)) (rk - pLimb (k' + 1) - b)).set
            (L pfx "q" k') (a &&& 0xffff)).get (L pfx "q" j))) (k' + 1) =
            wsum (fun j => sv (τ.get (L pfx "q" j))) k' + sv (a &&& 0xffff) * 2 ^ (16 * k') := by
          show wsum _ k' + _ = _
          dsimp only
          rw [get_new _ (by omega), ite_eq_left rfl]
          congr 1
          exact wsum_congr _ _ k' (fun j hj => by
            rw [get_new j (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
        have hold : wsum (fun j => sv (τ.get (L pfx "q" j))) (k' + 1) =
            wsum (fun j => sv (τ.get (L pfx "q" j))) k' + sv a * 2 ^ (16 * k') := by
          show wsum _ k' + _ = _
          dsimp only
          rw [ha]
        rw [hlow, hmask, ← i5, hold]
        have hP : (2 : Int) ^ (16 * (k' + 1)) = 65536 * 2 ^ (16 * k') := by
          rw [Nat.mul_succ, Int.pow_add, Int.mul_comm]; rfl
        rw [hP]
        rw [← hrk']
        exact cs_alg _ (sv a) (sv b) (sv rk) (pv (k' + 1)) _ (by omega)

/-- `condSubP` on limbs in `[0, 2^16)`: subtracts `p` when the value is at least `p`. -/
theorem condSubP_ok (pfx r : String) (hr : ND r) (hrq : r ≠ "q") (σ : State)
    (h : ∀ j < 16, 0 ≤ sv (σ.get (L pfx r j)) ∧ sv (σ.get (L pfx r j)) < 65536) :
    (∀ j < 16, 0 ≤ sv ((run (condSubP pfx r) σ).get (L pfx r j)) ∧
      sv ((run (condSubP pfx r) σ).get (L pfx r j)) < 65536) ∧
    fval (run (condSubP pfx r) σ) pfx r =
      if pInt ≤ fval σ pfx r then fval σ pfx r - pInt else fval σ pfx r := by
  have hq : ND "q" := by decide
  have hc : ND "c" := by decide
  obtain ⟨i1, i2, i3, i4, i5⟩ := csUpTo_spec pfx r hr hrq σ h 16 (by omega) (by omega)
  rw [condSubP_eq, CT.run_block_cons]
  have e1 : run (block ((List.range 16).flatMap (csStep pfx r))) σ = csUpTo pfx r 16 σ := rfl
  rw [e1]
  generalize csUpTo pfx r 16 σ = σ1 at i1 i2 i3 i4 i5
  simp only [show 16 - 1 = 15 from rfl] at i3 i4
  -- c := borrow
  rw [CT.run_block_cons, run_assign]
  have hb := sv_borrow (σ1.get (L pfx "q" 15)) i3 i4
  have ec : eval σ1 (sar (v (L pfx "q" 15)) 16 &&& 1) = sarW (σ1.get (L pfx "q" 15)) 16 &&& 1 := rfl
  rw [ec]
  generalize hB : sarW (σ1.get (L pfx "q" 15)) 16 &&& 1 = b at hb
  -- q15 := q15 & 0xffff
  rw [CT.run_block_cons, run_assign]
  have eq15 : eval (σ1.set (V pfx "c") b) (v (L pfx "q" 15) &&& 0xffff) =
      σ1.get (L pfx "q" 15) &&& 0xffff := by
    show (σ1.set (V pfx "c") b).get (L pfx "q" 15) &&& 65535 = _
    rw [State.get_set_ne _ _ _ _ (fun e => L_ne_V hc pfx "q" 15 e.symm)]
  rw [eq15]
  -- c := c - 1
  rw [CT.run_block_cons, run_assign]
  have ec2 : eval ((σ1.set (V pfx "c") b).set (L pfx "q" 15) (σ1.get (L pfx "q" 15) &&& 0xffff))
      (v (V pfx "c") - 1) = b - 1 := by
    show ((σ1.set (V pfx "c") b).set (L pfx "q" 15) _).get (V pfx "c") - 1 = _
    rw [State.get_set_ne _ _ _ _ (L_ne_V hc pfx "q" 15), State.get_set_self]
  rw [ec2]
  generalize hσ4 : ((σ1.set (V pfx "c") b).set (L pfx "q" 15) (σ1.get (L pfx "q" 15) &&& 0xffff)).set
    (V pfx "c") (b - 1) = σ4
  have g4c : σ4.get (V pfx "c") = b - 1 := by rw [← hσ4, State.get_set_self]
  have g4r : ∀ j, σ4.get (L pfx r j) = σ.get (L pfx r j) ∨ j ≥ 16 := by
    intro j
    by_cases hj : j < 16
    · left
      rw [← hσ4, State.get_set_ne _ _ _ _ (fun e => L_ne_V hc pfx r j e.symm),
        State.get_set_ne _ _ _ _ (L_ne_L hq hr (Ne.symm hrq) pfx 15 j),
        State.get_set_ne _ _ _ _ (fun e => L_ne_V hc pfx r j e.symm), i1 j hj]
    · right; omega
  have g4q : ∀ j < 16, σ4.get (L pfx "q" j) =
      if j = 15 then σ1.get (L pfx "q" 15) &&& 0xffff else σ1.get (L pfx "q" j) := by
    intro j hj
    rw [← hσ4, State.get_set_ne _ _ _ _ (fun e => L_ne_V hc pfx "q" j e.symm)]
    by_cases hj15 : j = 15
    · subst hj15; rw [State.get_set_self, ite_eq_left rfl]
    · rw [State.get_set_ne _ _ _ _ (L_ne pfx "q" 15 j (by omega) hj (Ne.symm hj15)),
        State.get_set_ne _ _ _ _ (fun e => L_ne_V hc pfx "q" j e.symm), ite_eq_right hj15]
  -- the selection
  have hsel := run_limbwise' pfx r hr
    (fun i => select (v (V pfx "c")) (v (L pfx "q" i)) (v (L pfx r i))) σ4 (by
      intro k _ y hy
      simp only [select, Exp.xor_def, Exp.and_def, v_def, Exp.vars, List.mem_append,
        List.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr ⟨"c", hc, rfl⟩
      · exact Or.inl ⟨"q", hq, rfl⟩
      · exact Or.inl ⟨r, hr, rfl⟩)
  rw [run_block_single]
  generalize run (block (limbs.map fun i => L pfx r i ::= select (v (V pfx "c")) (v (L pfx "q" i))
    (v (L pfx r i)))) σ4 = σ5 at hsel
  -- the borrow is a bit
  have hb01 : b = 0 ∨ b = 1 := by
    by_cases hn : sv (σ1.get (L pfx "q" 15)) < 0
    · right; apply sv_inj; rw [hb, show sv (σ1.get (L pfx "q" 15)) / 65536 = -1 by omega]; decide
    · left; apply sv_inj; rw [hb, show sv (σ1.get (L pfx "q" 15)) / 65536 = 0 by omega]; decide
  have hsel' : ∀ j < 16, σ5.get (L pfx r j) =
      if b = 1 then σ.get (L pfx r j) else σ4.get (L pfx "q" j) := by
    intro j hj
    rw [hsel j hj]
    show σ4.get (L pfx r j) ^^^ (σ4.get (V pfx "c") &&& (σ4.get (L pfx "q" j) ^^^ σ4.get (L pfx r j))) = _
    have hm : σ4.get (V pfx "c") = 0 ∨ σ4.get (V pfx "c") = 0xFFFFFFFFFFFFFFFF := by
      rw [g4c]; rcases hb01 with rfl | rfl <;> decide
    rw [(cswap_word _ _ _ hm).2, g4c]
    rcases (g4r j) with e | e
    · rw [e]
      rcases hb01 with rfl | rfl
      · simp only [show (0 : Word) - 1 ≠ 0 by decide, ite_false]; rfl
      · simp only [show (1 : Word) - 1 = 0 by decide, ite_true]
    · omega
  -- values
  have hR := wsum_range (fun j => sv (σ.get (L pfx r j))) 16 h
  have hmask := sv_and_ffff (σ1.get (L pfx "q" 15))
  have hQ' : wsum (fun j => sv (σ4.get (L pfx "q" j))) 16 =
      wsum (fun j => sv (σ1.get (L pfx "q" j))) 15 +
        (sv (σ1.get (L pfx "q" 15)) % 65536) * 2 ^ 240 := by
    show wsum _ 15 + _ * 2 ^ (16 * 15) = _
    dsimp only
    rw [g4q 15 (by omega), ite_eq_left rfl, hmask]
    congr 1
    exact wsum_congr _ _ 15 (fun j hj => by rw [g4q j (by omega), ite_eq_right (by omega)])
  have hQ1 : wsum (fun j => sv (σ1.get (L pfx "q" j))) 16 =
      wsum (fun j => sv (σ1.get (L pfx "q" j))) 15 + sv (σ1.get (L pfx "q" 15)) * 2 ^ 240 := rfl
  have hRP : wsum (fun j => sv (σ.get (L pfx r j)) - pv j) 16 = fval σ pfx r - pInt := by
    rw [wsum_sub, wsum_pv]; rfl
  have hQr := wsum_range (fun j => sv (σ4.get (L pfx "q" j))) 16 (by
    intro j hj
    rw [g4q j hj]
    by_cases hj15 : j = 15
    · rw [ite_eq_left hj15, hmask]; omega
    · rw [ite_eq_right hj15]; exact i2 j (by omega))
  have hfR : fval σ pfx r = wsum (fun j => sv (σ.get (L pfx r j))) 16 := rfl
  rw [i5, hRP] at hQ1
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hsel' j hj]
    split
    · exact h j hj
    · have := hQr; rw [g4q j hj]
      by_cases hj15 : j = 15
      · rw [ite_eq_left hj15, hmask]; omega
      · rw [ite_eq_right hj15]; exact i2 j (by omega)
  · have hf5 : fval σ5 pfx r =
        if b = 1 then fval σ pfx r else wsum (fun j => sv (σ4.get (L pfx "q" j))) 16 := by
      unfold fval
      split
      · exact wsum_congr _ _ 16 (fun j hj => by rw [hsel' j hj, ite_eq_left (by assumption)])
      · exact wsum_congr _ _ 16 (fun j hj => by rw [hsel' j hj, ite_eq_right (by assumption)])
    rw [hf5, hQ']
    simp only [Nat.reduceMul] at hQr hR
    rw [← hfR] at hR
    rcases hb01 with rfl | rfl
    · have hb0 : sv (σ1.get (L pfx "q" 15)) / 65536 = 0 := by
        have : sv (0 : Word) = 0 := by decide
        omega
      simp only [show (0 : Word) ≠ 1 by decide, ite_false]
      rw [hQ'] at hQr
      by_cases hc : pInt ≤ fval σ pfx r
      · rw [ite_eq_left hc]; simp only [pInt] at *; omega
      · rw [ite_eq_right hc]; simp only [pInt] at *; omega
    · have hb1 : sv (σ1.get (L pfx "q" 15)) / 65536 = -1 := by
        have : sv (1 : Word) = 1 := by decide
        omega
      simp only [ite_true]
      rw [hQ'] at hQr
      by_cases hc : pInt ≤ fval σ pfx r
      · rw [ite_eq_left hc]; simp only [pInt] at *; omega
      · rw [ite_eq_right hc]

/-! ## Write sets -/

theorem wr_condSubP (pfx r : String) : Wr (condSubP pfx r) pfx ["q", r] ["c"] := by
  rw [condSubP_eq]
  apply Wr.blk
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · apply Wr.blk
    intro s hs
    simp only [List.mem_flatMap] at hs
    obtain ⟨i, _, hs⟩ := hs
    unfold csStep at hs
    split at hs
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      subst hs; exact (Wr.assignL pfx "q" _ _).mono (by simp) (by simp)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl <;> exact (Wr.assignL pfx "q" _ _).mono (by simp) (by simp)
  · exact (Wr.assign pfx "c" _).mono (by simp) (by simp)
  · exact (Wr.assignL pfx "q" _ _).mono (by simp) (by simp)
  · exact (Wr.assign pfx "c" _).mono (by simp) (by simp)
  · exact (Wr.limbsW pfx r _).mono (by simp) (by simp)

theorem wr_canon (pfx r : String) : Wr (canon pfx r) pfx ["q", r] ["c"] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact (wr_carry pfx r).mono (by simp) (by simp)
  · exact (wr_carry pfx r).mono (by simp) (by simp)
  · exact (wr_carry pfx r).mono (by simp) (by simp)
  · exact wr_condSubP pfx r
  · exact wr_condSubP pfx r

theorem wa_block_nil (l : List Stmt) (h : ∀ s ∈ l, s.wa = []) : (block l).wa = [] := by
  rw [Stmt.wa_block, List.flatMap_eq_nil_iff]; exact h

theorem wa_condSubP (pfx r : String) : (condSubP pfx r).wa = [] := by
  rw [condSubP_eq]
  apply wa_block_nil
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · apply wa_block_nil
    intro s hs
    simp only [List.mem_flatMap] at hs
    obtain ⟨i, _, hs⟩ := hs
    unfold csStep at hs
    split at hs
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; subst hs; rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> rfl
  · rfl
  · rfl
  · rfl
  · exact wa_limbs _ _ _

@[simp] theorem wa_canon (pfx r : String) : (canon pfx r).wa = [] := by
  simp [canon, Stmt.wa_block, wa_carry, wa_condSubP]

/-! ## `canon` -/

theorem wsum_split0 (g : Nat → Int) : ∀ n, 1 ≤ n →
    wsum g n = g 0 + wsum (fun j => if j = 0 then 0 else g j) n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [wsum]
    · simp only [wsum, ih (by omega), h0, ite_false]; omega

theorem fval_red_bounds {σ : State} {pfx f : String} (h : Red σ pfx f) :
    -38 ≤ fval σ pfx f ∧ fval σ pfx f < 2 ^ 256 + 65536 + 38 := by
  unfold fval
  rw [wsum_split0 _ 16 (by omega)]
  have hr := wsum_range (fun j => if j = 0 then 0 else sv (σ.get (L pfx f j))) 16 (by
    intro j hj
    by_cases h0 : j = 0
    · simp [h0]
    · simp only [h0, ite_false]; exact h.1 j (by omega) hj)
  have h0 := h.2
  simp only [Nat.reduceMul] at hr
  omega

theorem canon_ok (pfx r : String) (hr : ND r) (hrq : r ≠ "q") {σ : State} {x : Nat}
    (h : EV σ pfx r x) :
    (∀ j < 16, 0 ≤ sv ((run (canon pfx r) σ).get (L pfx r j)) ∧
      sv ((run (canon pfx r) σ).get (L pfx r j)) < 65536) ∧
    fval (run (canon pfx r) σ) pfx r = x := by
  have hV := fval_red_bounds h.1
  have hx : (x : Int) = fval σ pfx r % pInt := by rw [← h.2]; exact toNat_emod _
  rw [canon, CT.run_block_cons, CT.run_block_cons, CT.run_block_cons, CT.run_block_cons,
    run_block_single]
  -- pass 1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := carry_correct pfx r σ (fun j hj => by
    have := h.1.small j hj; omega)
  generalize run (carry pfx r r) σ = σ1 at a1 a4 a5 a6
  have hc1 : -1 ≤ fval σ pfx r / 2 ^ 256 ∧ fval σ pfx r / 2 ^ 256 ≤ 1 := by omega
  have hV1 : 0 ≤ fval σ1 pfx r ∧ fval σ1 pfx r < 2 ^ 256 := by
    rw [a1]
    rcases (show fval σ pfx r / 2 ^ 256 = -1 ∨ fval σ pfx r / 2 ^ 256 = 0 ∨
      fval σ pfx r / 2 ^ 256 = 1 by omega) with e | e | e <;> rw [e] <;> omega
  -- pass 2
  obtain ⟨b1, _, _, b4, b5, b6⟩ := carry_correct pfx r σ1 (fun j hj => by
    by_cases h0 : j = 0
    · subst h0; omega
    · have := a4 j (by omega) hj; omega)
  generalize run (carry pfx r r) σ1 = σ2 at b1 b4 b5 b6
  have hq2 : fval σ1 pfx r / 2 ^ 256 = 0 := by omega
  rw [hq2] at b1 b5 b6
  -- pass 3
  obtain ⟨c1, _, _, c4, c5, c6⟩ := carry_correct pfx r σ2 (fun j hj => by
    by_cases h0 : j = 0
    · subst h0; omega
    · have := b4 j (by omega) hj; omega)
  generalize run (carry pfx r r) σ2 = σ3 at c1 c4 c5 c6
  have hq3 : fval σ2 pfx r / 2 ^ 256 = 0 := by omega
  rw [hq3] at c1 c5 c6
  have hl3 : ∀ j < 16, 0 ≤ sv (σ3.get (L pfx r j)) ∧ sv (σ3.get (L pfx r j)) < 65536 := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; omega
    · exact c4 j (by omega) hj
  -- two conditional subtractions
  obtain ⟨d1, d2⟩ := condSubP_ok pfx r hr hrq σ3 hl3
  generalize run (condSubP pfx r) σ3 = σ4 at d1 d2
  obtain ⟨e1, e2⟩ := condSubP_ok pfx r hr hrq σ4 d1
  generalize run (condSubP pfx r) σ4 = σ5 at e1 e2
  refine ⟨e1, ?_⟩
  have h3 : fval σ3 pfx r = fval σ1 pfx r := by rw [c1, b1]; omega
  rw [h3] at d2
  have hpp : (2 : Int) ^ 256 - 38 = 2 * pInt := by decide
  rw [hpp] at a1
  rw [e2, hx]
  generalize fval σ1 pfx r = V1 at *
  generalize fval σ4 pfx r = V4 at *
  by_cases g1 : pInt ≤ V1
  · rw [ite_eq_left g1] at d2
    subst d2
    by_cases g2 : pInt ≤ V1 - pInt
    · rw [ite_eq_left g2]; simp only [pInt] at *; omega
    · rw [ite_eq_right g2]; simp only [pInt] at *; omega
  · rw [ite_eq_right g1] at d2
    subst d2
    rw [ite_eq_right g1]; simp only [pInt] at *; omega

end KemImpl.Correct.X25519Proof
