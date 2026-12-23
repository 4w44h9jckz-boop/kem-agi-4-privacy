import KemImpl.Correct.SpongeBytes

/-!
# The Keccak state in 25 variables

The pieces of `KemImpl/MLKEM/Hash.lean` that keep the Keccak state in the lane variables
`KemImpl.Keccak.lane q i`, read as the spec's state through `lanesV`: `run_tableS` (the
round-constant table), `run_permuteS` (Keccak-f on the lanes, from `run_round`),
`run_zeroLanesS`, `run_loadLanesS` and `run_storeLanesS` (the state set to zero, loaded from an
array and stored to it), `run_xorConstS` and `run_xorLanesS` (bytes XORed into the state,
`stepX` and `xorPrefix`) and `run_extractLanesS` (bytes of the state written to an array,
`byteAt`). Each also says what it leaves unchanged.
-/

namespace KemImpl.Correct.Sponge
open CT KemSpec KemSpec.Keccak
open KemImpl.Keccak (lane round)
open KemImpl.Correct.Keccak (lanesOf lanes_ext toNat_toUInt64_lt getElem!_ofFn25 RoundNames
  run_round wa_round roundL_congr rounds rounds_succ round_get keccakF_eq_rounds size_rounds
  idx_lt)
open KemImpl.MLKEM (cst addOff tableS permuteS zeroLanesS loadLanesS storeLanesS laneIdx
  laneBytes xorLanesS xorConstS extractLanesS permuteVars)

/-- The 25 lane variables as the spec's state. -/
def lanesV (σ : State) (q : String) : Lanes := Array.ofFn (n := 25) fun j => σ.get (lane q j)

theorem lanesV_get (σ : State) (q : String) (j : Nat) (hj : j < 25) :
    (lanesV σ q)[j]! = σ.get (lane q j) := getElem!_ofFn25 _ j hj

theorem size_lanesV (σ : State) (q : String) : (lanesV σ q).size = 25 := by simp [lanesV]

theorem lanesV_congr {σ τ : State} {q : String}
    (h : ∀ j < 25, τ.get (lane q j) = σ.get (lane q j)) : lanesV τ q = lanesV σ q := by
  unfold lanesV
  congr 1
  funext j
  exact h j.1 j.2

theorem lanesV_ext {σ : State} {q : String} {L : Lanes} (hL : L.size = 25)
    (h : ∀ j < 25, σ.get (lane q j) = L[j]!) : lanesV σ q = L :=
  lanes_ext _ _ (size_lanesV σ q) hL (fun j hj => by rw [lanesV_get _ _ _ hj, h j hj])

theorem lanesV_set (σ : State) (q : String) (y : Var) (w : Word) (hy : ∀ j < 25, lane q j ≠ y) :
    lanesV (σ.set y w) q = lanesV σ q :=
  lanesV_congr fun j hj => State.get_set_ne _ _ _ _ (Ne.symm (hy j hj))

theorem lanesV_store (σ : State) (q : String) (a : Arr) (i w : Word) :
    lanesV (σ.store a i w) q = lanesV σ q := rfl

/-! ## The round-constant table and the permutation -/

theorem tableS_eq (T : Arr) :
    tableS T = stores T (fun r => cst r) (fun r => .const (roundConstant r)) 24 := rfl

/-- `tableS T` writes the 24 round constants to `T[0 .. 24)` and changes nothing else. -/
theorem run_tableS (T : Arr) (σ : State) :
    (∀ r < 24, (run (tableS T) σ).cell T r = roundConstant r) ∧
    (∀ j, 24 ≤ j → (run (tableS T) σ).cell T j = σ.cell T j) ∧
    (∀ a, a ≠ T → (run (tableS T) σ).arr a = σ.arr a) ∧
    (∀ y, (run (tableS T) σ).get y = σ.get y) := by
  rw [tableS_eq]
  obtain ⟨t1, t2, t3, t4⟩ := run_stores T (fun r => cst r)
    (fun r => .const (roundConstant r)) 24 σ (fun i hi j hj hij => by
      simp only [cst, eval]
      rw [toNat_toUInt64_lt i (by omega), toNat_toUInt64_lt j (by omega)]; exact hij)
  refine ⟨fun r hr => ?_, fun j hj => ?_, t3, t4⟩
  · have := t1 r hr
    simp only [cst, eval] at this
    rwa [toNat_toUInt64_lt r (by omega)] at this
  · exact t2 j (fun k hk => by simp only [cst, eval]; rw [toNat_toUInt64_lt k (by omega)]; omega)

/-- Keccak-f[1600] on the lanes: given the round constants in `T`, the lanes become the spec's
permutation of the lanes before. No array changes. -/
theorem run_permuteS (q : String) (T : Arr) (hn : RoundNames q (q ++ "ir")) (σ : State)
    (hT : ∀ r < 24, σ.cell T r = roundConstant r) :
    lanesV (run (permuteS q T) σ) q = keccakF (lanesV σ q) ∧
    (∀ a, (run (permuteS q T) σ).arr a = σ.arr a) := by
  have inv : (∀ j < 25, (run (permuteS q T) σ).get (lane q j) = (rounds 24 (lanesV σ q))[j]!) ∧
      ∀ b, (run (permuteS q T) σ).arr b = σ.arr b := by
    simp only [permuteS, forR, run_loop]
    have hit : iters (eval σ 0) (eval σ 24) = 24 := rfl
    rw [hit]
    refine runLoop_inv0 _ _ _ (fun m τ => (∀ j < 25, τ.get (lane q j) =
        (rounds m (lanesV σ q))[j]!) ∧ ∀ b, τ.arr b = σ.arr b) 24 σ
      ⟨fun j hj => (lanesV_get σ q j hj).symm, fun _ => rfl⟩ ?_
    intro m hm τ ⟨hτl, hτa⟩
    refine ⟨fun j hj => ?_, fun b => ?_⟩
    · rw [run_round q _ _ hn _ j hj, rounds_succ, round_get m _ j hj]
      have hirv : ((τ.set (q ++ "ir") (eval σ 0 + m.toUInt64)).get (q ++ "ir")).toNat = m := by
        rw [State.get_set_self]
        show ((0 : UInt64) + m.toUInt64).toNat = m
        rw [UInt64.zero_add, toNat_toUInt64_lt m (by omega)]
      rw [hirv]
      have hcell : (τ.set (q ++ "ir") (eval σ 0 + m.toUInt64)).cell T m = roundConstant m := by
        rw [State.cell_set]; unfold State.cell; rw [hτa]; exact hT m hm
      rw [hcell]
      exact roundL_congr _ _ _ (fun j' hj' => by
        rw [State.get_set_ne _ _ _ _ (Ne.symm (hn.ai j' hj')), hτl j' hj']) j hj
    · rw [run_arr_of_not_mem _ _ (by rw [wa_round]; exact List.not_mem_nil), State.arr_set]
      exact hτa b
  refine ⟨?_, inv.2⟩
  rw [keccakF_eq_rounds]
  exact lanesV_ext (size_rounds 24 _ (size_lanesV σ q)) inv.1

/-- `permuteS q T` writes only the variables `permuteVars q`. -/
theorem mem_permuteVars (q : String) (T : Arr) (y : Var) (h : y ∈ (permuteS q T).wv) :
    y ∈ permuteVars q := by
  simp only [permuteS, forR, Stmt.wv, round, Stmt.wv_block, List.mem_cons, List.flatMap_append,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, ld, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at h
  simp only [permuteVars, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  rcases h with h | (((((⟨s, ⟨x, hx, rfl⟩, h⟩ | ⟨s, ⟨x, hx, rfl⟩, h⟩) | ⟨s, ⟨i, hi, rfl⟩, h⟩) |
    ⟨s, ⟨i, hi, rfl⟩, h⟩) | ⟨s, ⟨i, hi, rfl⟩, h⟩) | (h | h) | h | h)
  · exact Or.inr (Or.inr h)
  · simp only [Stmt.wv, List.mem_singleton] at h
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, h.symm⟩)))
  · simp only [Stmt.wv, List.mem_singleton] at h
    exact Or.inl (Or.inl (Or.inr ⟨x, hx, h.symm⟩))
  · simp only [Stmt.wv, List.mem_singleton] at h
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, h.symm⟩)))
  · simp only [Stmt.wv, List.mem_singleton] at h
    exact Or.inl (Or.inr ⟨_, idx_lt _ _, h.symm⟩)
  · simp only [Stmt.wv, List.mem_singleton] at h
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, h.symm⟩)))
  · exact Or.inr (Or.inl h)
  · exact absurd h List.not_mem_nil
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨0, by decide, h.symm⟩)))
  · exact absurd h List.not_mem_nil

theorem get_permuteS (q : String) (T : Arr) (y : Var) (hy : y ∉ permuteVars q) (σ : State) :
    (run (permuteS q T) σ).get y = σ.get y :=
  run_get_of_not_mem _ _ (fun h => hy (mem_permuteVars q T y h)) σ

theorem lane_mem_permuteVars (q : String) (j : Nat) (hj : j < 25) : lane q j ∈ permuteVars q := by
  simp only [permuteVars, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨j, hj, rfl⟩)))

/-! ## Zero, load and store -/

theorem toString_inj25 : ∀ i < 25, ∀ j < 25, toString i = toString j → i = j := by decide +kernel

/-- Distinct lanes are distinct variables. -/
theorem lane_ne (q : String) (i j : Nat) (hi : i < 25) (hj : j < 25) (h : i ≠ j) :
    lane q i ≠ lane q j := by
  intro he
  simp only [lane, String.append_assoc, String.append_right_inj] at he
  exact h (toString_inj25 i hi j hj he)

theorem zeroLanesS_eq (q : String) : zeroLanesS q = assigns (lane q) (fun _ => 0) 25 := rfl

/-- `zeroLanesS q` sets the lanes to zero and changes nothing else. -/
theorem run_zeroLanesS (q : String) (σ : State) :
    lanesV (run (zeroLanesS q) σ) q = Array.replicate 25 0 ∧
    (∀ y, (∀ j < 25, lane q j ≠ y) → (run (zeroLanesS q) σ).get y = σ.get y) ∧
    (∀ a, (run (zeroLanesS q) σ).arr a = σ.arr a) := by
  rw [zeroLanesS_eq]
  obtain ⟨z1, z2, z3⟩ := run_assigns (lane q) (fun _ => 0) 25
    ⟨fun i hi j hj hij => lane_ne q i j hi hj hij, fun _ _ _ _ h => by simp [Exp.vars] at h⟩ σ
  refine ⟨lanesV_ext (by simp) (fun j hj => ?_), z2, z3⟩
  rw [z1 j hj]
  simp [getElem!_pos (Array.replicate 25 (0 : UInt64)) j (by simpa using hj)]
  rfl

theorem loadLanesS_eq (q : String) (S : Arr) :
    loadLanesS q S = loads (lane q) S (fun i => cst i) 25 := rfl

/-- `loadLanesS q S` sets the lanes to `S[0 .. 25)` and changes nothing else. -/
theorem run_loadLanesS (q : String) (S : Arr) (σ : State) :
    lanesV (run (loadLanesS q S) σ) q = lanesOf σ S ∧
    (∀ y, (∀ j < 25, lane q j ≠ y) → (run (loadLanesS q S) σ).get y = σ.get y) ∧
    (∀ a, (run (loadLanesS q S) σ).arr a = σ.arr a) := by
  rw [loadLanesS_eq]
  obtain ⟨l1, l2, l3⟩ := run_loads (lane q) S (fun i => cst i) 25
    ⟨fun i hi j hj hij => lane_ne q i j hi hj hij, fun _ _ _ _ h => by simp [Exp.vars, cst] at h⟩ σ
  refine ⟨lanesV_ext (by simp [lanesOf]) (fun j hj => ?_), l2, l3⟩
  rw [l1 j hj]
  simp only [lanesOf, getElem!_ofFn25 _ j hj, cst, eval]
  rw [toNat_toUInt64_lt j (by omega)]

theorem storeLanesS_eq (q : String) (S : Arr) :
    storeLanesS q S = stores S (fun i => cst i) (fun i => v (lane q i)) 25 := rfl

/-- `storeLanesS q S` writes the lanes to `S[0 .. 25)` and changes nothing else. -/
theorem run_storeLanesS (q : String) (S : Arr) (σ : State) :
    lanesOf (run (storeLanesS q S) σ) S = lanesV σ q ∧
    (∀ j, 25 ≤ j → (run (storeLanesS q S) σ).cell S j = σ.cell S j) ∧
    (∀ a, a ≠ S → (run (storeLanesS q S) σ).arr a = σ.arr a) ∧
    (∀ y, (run (storeLanesS q S) σ).get y = σ.get y) := by
  rw [storeLanesS_eq]
  obtain ⟨t1, t2, t3, t4⟩ := run_stores S (fun i => cst i) (fun i => v (lane q i)) 25 σ
    (fun i hi j hj hij => by
      simp only [cst, eval]
      rw [toNat_toUInt64_lt i (by omega), toNat_toUInt64_lt j (by omega)]; exact hij)
  refine ⟨?_, fun j hj => t2 j (fun k hk => by
    simp only [cst, eval]; rw [toNat_toUInt64_lt k (by omega)]; omega), t3, t4⟩
  apply lanes_ext _ _ (by simp [lanesOf]) (size_lanesV σ q)
  intro j hj
  have := t1 j hj
  rw [show (eval σ (cst j)).toNat = j from toNat_toUInt64_lt j (by omega)] at this
  simp only [lanesOf, getElem!_ofFn25 _ j hj]
  rw [this, lanesV_get σ q j hj]
  rfl

/-! ## Bytes into the lanes -/

/-- `xorConstS q j b` XORs the byte `b` into byte `j` of the state. -/
theorem run_xorConstS (q : String) (j : Nat) (b : UInt64) (σ : State) (hj : j < 200)
    (hb : b.toNat < 256) :
    lanesV (run (xorConstS q j b) σ) q = stepX (lanesV σ q) b.toUInt8 j ∧
    (∀ y, y ≠ lane q (j / 8) → (run (xorConstS q j b) σ).get y = σ.get y) ∧
    (∀ a, (run (xorConstS q j b) σ).arr a = σ.arr a) := by
  have hrun : run (xorConstS q j b) σ = σ.set (lane q (j / 8))
      (σ.get (lane q (j / 8)) ^^^ (b <<< (8 * (j % 8)).toUInt64)) := by
    simp only [xorConstS, run, Exp.xor_def, v_def, eval, BinOp.apply]
  rw [hrun]
  refine ⟨?_, fun y hy => State.get_set_ne _ _ _ _ (Ne.symm hy), fun _ => rfl⟩
  apply lanesV_ext (by rw [size_stepX, size_lanesV])
  intro k hk
  rw [stepX_get _ _ _ _ (by rw [size_lanesV]; omega), toUInt8_toUInt64 _ hb]
  by_cases hkj : k = j / 8
  · subst hkj; rw [ite_eq_left rfl, State.get_set_self, lanesV_get _ _ _ (by omega)]
  · rw [ite_eq_right hkj, State.get_set_ne _ _ _ _ (lane_ne q _ _ (by omega) hk (Ne.symm hkj)),
      lanesV_get _ _ _ hk]

theorem shl3 : ∀ k < 8,
    (HShiftLeft.hShiftLeft (k.toUInt64) (3 : UInt64) : UInt64) = (8 * k).toUInt64 := by decide

theorem eval_laneIdx (τ : State) (i : Nat) (j : Var) (k : Nat) (hi : i < 25) (hk : k < 8)
    (hj : τ.get j = k.toUInt64) : (eval τ (laneIdx i j)).toNat = 8 * i + k := by
  unfold laneIdx
  split
  · rename_i h0
    subst h0
    simp only [v_def, eval, hj]
    rw [toNat_toUInt64_lt k (by omega)]
    omega
  · simp only [v_def, eval, BinOp.apply, hj, cst]
    rw [UInt64.toNat_add, toNat_toUInt64_lt _ (by omega), toNat_toUInt64_lt k (by omega)]
    omega

/-- Lane `i`'s loop of `xorLanesS`. -/
def xorLane (pfx q : String) (inA : Arr) (off : Exp) (n i : Nat) : Stmt :=
  forR (pfx ++ "j") 0 (cst (laneBytes n i)) (block [
    ld (pfx ++ "x") inA (addOff off (laneIdx i (pfx ++ "j"))),
    lane q i ::= v (lane q i) ^^^ (v (pfx ++ "x") <<< (v (pfx ++ "j") <<< 3))])

theorem xorLanesS_eq (pfx q : String) (inA : Arr) (off : Exp) (n : Nat) :
    xorLanesS pfx q inA off n =
      block ((List.range ((n + 7) / 8)).map (xorLane pfx q inA off n)) := rfl

/-- The loop of lane `i` XORs bytes `8 i .. 8 i + laneBytes n i` into the state. -/
theorem run_xorLane (pfx q : String) (inA : Arr) (off : Exp) (n i : Nat) (τ : State)
    (hn : n ≤ 200) (hi : 8 * i < n)
    (hjL : ∀ k < 25, lane q k ≠ pfx ++ "j") (hxL : ∀ k < 25, lane q k ≠ pfx ++ "x")
    (hoff : ∀ y ∈ off.vars, y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ y ≠ lane q i)
    (ho : (eval τ off).toNat + n < 2 ^ 64)
    (s0 : Lanes) (bytes : Nat → UInt8)
    (hl : lanesV τ q = xorPrefix s0 bytes (8 * i))
    (hb : ∀ k < laneBytes n i,
      τ.cell inA ((eval τ off).toNat + (8 * i + k)) = (bytes (8 * i + k)).toUInt64) :
    lanesV (run (xorLane pfx q inA off n i) τ) q = xorPrefix s0 bytes (8 * i + laneBytes n i) ∧
    (∀ a, (run (xorLane pfx q inA off n i) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "j" → y ≠ pfx ++ "x" → y ≠ lane q i →
      (run (xorLane pfx q inA off n i) τ).get y = τ.get y) := by
  have hi25 : i < 25 := by omega
  have hLB : laneBytes n i ≤ 8 := by unfold laneBytes; omega
  have hLB' : 8 * i + laneBytes n i ≤ n := by unfold laneBytes; omega
  have hjx : pfx ++ "j" ≠ pfx ++ "x" := by simp
  simp only [xorLane, forR, run_loop]
  have h0 : eval τ (0 : Exp) = 0 := rfl
  have hhi : eval τ (cst (laneBytes n i)) = (laneBytes n i).toUInt64 := rfl
  rw [h0, hhi, iters_const _ (by omega)]
  let P : Nat → State → Prop := fun k τ' =>
    lanesV τ' q = xorPrefix s0 bytes (8 * i + k) ∧ (∀ a, τ'.arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "j" → y ≠ pfx ++ "x" → y ≠ lane q i → τ'.get y = τ.get y)
  refine runLoop_inv0 _ (pfx ++ "j") 0 P (laneBytes n i) τ ⟨hl, fun _ => rfl, fun _ _ _ _ => rfl⟩ ?_
  intro k hk τ' ⟨hl', ha', hv'⟩
  generalize hτ1 : τ'.set (pfx ++ "j") (0 + k.toUInt64) = τ1
  have hτ1j : τ1.get (pfx ++ "j") = k.toUInt64 := by
    rw [← hτ1, State.get_set_self, UInt64.zero_add]
  have hτ1v : ∀ y ∈ off.vars, τ1.get y = τ.get y := fun y hy => by
    rw [← hτ1, State.get_set_ne _ _ _ _ (fun h => (hoff y hy).1 h.symm),
      hv' y (hoff y hy).1 (hoff y hy).2.1 (hoff y hy).2.2]
  have hoffv : eval τ1 off = eval τ off := eval_congr _ _ _ hτ1v
  have hidx : (eval τ1 (addOff off (laneIdx i (pfx ++ "j")))).toNat =
      (eval τ off).toNat + (8 * i + k) := by
    rw [toNat_eval_addOff _ _ _ (by rw [hoffv, eval_laneIdx τ1 i _ k hi25 (by omega) hτ1j]; omega),
      hoffv, eval_laneIdx τ1 i _ k hi25 (by omega) hτ1j]
  have hcell : τ1.cell inA ((eval τ off).toNat + (8 * i + k)) = (bytes (8 * i + k)).toUInt64 := by
    rw [← hτ1, State.cell_set]; unfold State.cell; rw [ha' inA]; exact hb k hk
  simp only [block, run, ld, State.load_eq_cell, hidx, hcell]
  generalize hτ2 : τ1.set (pfx ++ "x") (bytes (8 * i + k)).toUInt64 = τ2
  have hτ2j : τ2.get (pfx ++ "j") = k.toUInt64 := by
    rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hjx), hτ1j]
  have hτ2x : τ2.get (pfx ++ "x") = (bytes (8 * i + k)).toUInt64 := by
    rw [← hτ2, State.get_set_self]
  have hτ2l : ∀ l < 25, τ2.get (lane q l) = τ'.get (lane q l) := fun l hl => by
    rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm (hxL l hl)), ← hτ1,
      State.get_set_ne _ _ _ _ (Ne.symm (hjL l hl))]
  refine ⟨?_, fun a => ?_, fun y hyj hyx hyl => ?_⟩
  · simp only [Exp.xor_def, Exp.shl_def, Exp.ofNat_def, v_def, eval, BinOp.apply, hτ2j, hτ2x,
      hτ2l i hi25]
    rw [shl3 k (by omega), show 8 * i + (k + 1) = (8 * i + k) + 1 by omega, xorPrefix_succ,
      ← hl']
    apply lanesV_ext (by rw [size_stepX, size_lanesV])
    intro l hl
    rw [stepX_get _ _ _ _ (by rw [size_lanesV]; omega),
      show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]
    by_cases hli : l = i
    · subst hli; rw [ite_eq_left rfl, State.get_set_self, lanesV_get _ _ _ hi25]
    · rw [ite_eq_right hli, State.get_set_ne _ _ _ _ (lane_ne q _ _ hi25 hl (Ne.symm hli)),
        hτ2l l hl, lanesV_get _ _ _ hl]
  · rw [State.arr_set, ← hτ2, State.arr_set, ← hτ1, State.arr_set, ha' a]
  · rw [State.get_set_ne _ _ _ _ (Ne.symm hyl), ← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hyx),
      ← hτ1, State.get_set_ne _ _ _ _ (Ne.symm hyj), hv' y hyj hyx hyl]

/-- `xorLanesS pfx q inA off n` XORs bytes `0 .. n` of `inA[off ..]` into the state, and
changes no array and no variable but its counter, its byte and the lanes. -/
theorem run_xorLanesS (pfx q : String) (inA : Arr) (off : Exp) (n : Nat) (σ : State)
    (hn : n ≤ 200)
    (hjL : ∀ k < 25, lane q k ≠ pfx ++ "j") (hxL : ∀ k < 25, lane q k ≠ pfx ++ "x")
    (hoff : ∀ y ∈ off.vars, y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ ∀ k < 25, y ≠ lane q k)
    (ho : (eval σ off).toNat + n < 2 ^ 64)
    (hbytes : IsBytes σ inA (eval σ off).toNat n) :
    lanesV (run (xorLanesS pfx q inA off n) σ) q =
      xorPrefix (lanesV σ q) (fun i => (σ.cell inA ((eval σ off).toNat + i)).toUInt8) n ∧
    (∀ a, (run (xorLanesS pfx q inA off n) σ).arr a = σ.arr a) ∧
    (∀ y, y ≠ pfx ++ "j" → y ≠ pfx ++ "x" → (∀ k < 25, y ≠ lane q k) →
      (run (xorLanesS pfx q inA off n) σ).get y = σ.get y) := by
  rw [xorLanesS_eq]
  generalize hbt : (fun i => (σ.cell inA ((eval σ off).toNat + i)).toUInt8) = bytes
  have key : ∀ m ≤ (n + 7) / 8,
      lanesV (run (block ((List.range m).map (xorLane pfx q inA off n))) σ) q =
        xorPrefix (lanesV σ q) bytes (min n (8 * m)) ∧
      (∀ a, (run (block ((List.range m).map (xorLane pfx q inA off n))) σ).arr a = σ.arr a) ∧
      (∀ y, y ≠ pfx ++ "j" → y ≠ pfx ++ "x" → (∀ k < 25, y ≠ lane q k) →
        (run (block ((List.range m).map (xorLane pfx q inA off n))) σ).get y = σ.get y) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨by rw [show min n (8 * 0) = 0 by omega]; rfl, fun _ => rfl,
        fun _ _ _ _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      rw [run_block_map_succ]
      generalize run (block ((List.range m).map (xorLane pfx q inA off n))) σ = τ at i1 i2 i3 ⊢
      have hτoff : eval τ off = eval σ off :=
        eval_congr _ _ _ (fun y hy => i3 y (hoff y hy).1 (hoff y hy).2.1 (hoff y hy).2.2)
      have h8m : 8 * m < n := by omega
      obtain ⟨x1, x2, x3⟩ := run_xorLane pfx q inA off n m τ hn h8m hjL hxL
        (fun y hy => ⟨(hoff y hy).1, (hoff y hy).2.1, (hoff y hy).2.2 m (by omega)⟩)
        (by rw [hτoff]; exact ho) (lanesV σ q) bytes
        (by rw [i1, show min n (8 * m) = 8 * m by omega])
        (fun k hk => by
          have hk' : k < laneBytes n m := hk
          unfold laneBytes at hk'
          rw [hτoff, ← hbt]
          unfold State.cell; rw [i2 inA]
          exact (toUInt8_toUInt64 _ (hbytes _ (by omega))).symm)
      refine ⟨?_, fun a => by rw [x2 a, i2 a], fun y hyj hyx hyl => by
        rw [x3 y hyj hyx (hyl m (by omega)), i3 y hyj hyx hyl]⟩
      rw [x1]
      congr 1
      unfold laneBytes
      omega
  obtain ⟨k1, k2, k3⟩ := key _ (Nat.le_refl _)
  refine ⟨?_, k2, k3⟩
  rw [k1, show min n (8 * ((n + 7) / 8)) = n by omega]

/-! ## Bytes out of the lanes -/

/-- Lane `i`'s loop of `extractLanesS`. -/
def extractLane (pfx q : String) (outA : Arr) (off : Exp) (n i : Nat) : Stmt :=
  forR (pfx ++ "j") 0 (cst (laneBytes n i))
    (st outA (addOff off (laneIdx i (pfx ++ "j"))) ((v (lane q i) >>> (v (pfx ++ "j") <<< 3)) &&& 0xFF))

theorem extractLanesS_eq (pfx q : String) (outA : Arr) (off : Exp) (n : Nat) :
    extractLanesS pfx q outA off n =
      block ((List.range ((n + 7) / 8)).map (extractLane pfx q outA off n)) := rfl

/-- The loop of lane `i` writes bytes `8 i .. 8 i + laneBytes n i` of the state. -/
theorem run_extractLane (pfx q : String) (outA : Arr) (off : Exp) (n i : Nat) (τ : State)
    (hn : n ≤ 200) (hi : 8 * i < n) (hjL : lane q i ≠ pfx ++ "j")
    (hoff : ∀ y ∈ off.vars, y ≠ pfx ++ "j")
    (ho : (eval τ off).toNat + n < 2 ^ 64) :
    (∀ k < laneBytes n i, (run (extractLane pfx q outA off n i) τ).cell outA
      ((eval τ off).toNat + (8 * i + k)) = (byteAt (lanesV τ q) (8 * i + k)).toUInt64) ∧
    (∀ c, (c < (eval τ off).toNat + 8 * i ∨ (eval τ off).toNat + 8 * i + laneBytes n i ≤ c) →
      (run (extractLane pfx q outA off n i) τ).cell outA c = τ.cell outA c) ∧
    (∀ a, a ≠ outA → (run (extractLane pfx q outA off n i) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "j" → (run (extractLane pfx q outA off n i) τ).get y = τ.get y) := by
  have hi25 : i < 25 := by omega
  have hLB : laneBytes n i ≤ 8 := by unfold laneBytes; omega
  have hLB' : 8 * i + laneBytes n i ≤ n := by unfold laneBytes; omega
  simp only [extractLane, forR, run_loop]
  have h0 : eval τ (0 : Exp) = 0 := rfl
  have hhi : eval τ (cst (laneBytes n i)) = (laneBytes n i).toUInt64 := rfl
  rw [h0, hhi, iters_const _ (by omega)]
  generalize ho' : (eval τ off).toNat = o at *
  let P : Nat → State → Prop := fun k τ' =>
    (∀ k' < k, τ'.cell outA (o + (8 * i + k')) = (byteAt (lanesV τ q) (8 * i + k')).toUInt64) ∧
    (∀ c, (c < o + 8 * i ∨ o + 8 * i + k ≤ c) → τ'.cell outA c = τ.cell outA c) ∧
    (∀ a, a ≠ outA → τ'.arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "j" → τ'.get y = τ.get y)
  refine runLoop_inv0 _ (pfx ++ "j") 0 P (laneBytes n i) τ
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ ?_
  intro k hk τ' ⟨hw, hc, ha, hv⟩
  generalize hτ1 : τ'.set (pfx ++ "j") (0 + k.toUInt64) = τ1
  have hτ1j : τ1.get (pfx ++ "j") = k.toUInt64 := by
    rw [← hτ1, State.get_set_self, UInt64.zero_add]
  have hτ1v : ∀ y ∈ off.vars, τ1.get y = τ.get y := fun y hy => by
    rw [← hτ1, State.get_set_ne _ _ _ _ (fun h => hoff y hy h.symm), hv y (hoff y hy)]
  have hoffv : eval τ1 off = eval τ off := eval_congr _ _ _ hτ1v
  have hidx : (eval τ1 (addOff off (laneIdx i (pfx ++ "j")))).toNat = o + (8 * i + k) := by
    rw [toNat_eval_addOff _ _ _ (by rw [hoffv, eval_laneIdx τ1 i _ k hi25 (by omega) hτ1j]; omega),
      hoffv, ho', eval_laneIdx τ1 i _ k hi25 (by omega) hτ1j]
  have hval : eval τ1 ((v (lane q i) >>> (v (pfx ++ "j") <<< 3)) &&& 0xFF) =
      (byteAt (lanesV τ q) (8 * i + k)).toUInt64 := by
    simp only [Exp.and_def, Exp.shr_def, Exp.shl_def, Exp.ofNat_def, v_def, eval, BinOp.apply]
    rw [and_ff, hτ1j, shl3 k (by omega), ← hτ1, State.get_set_ne _ _ _ _ (Ne.symm hjL),
      hv _ hjL, byteAt, show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega,
      lanesV_get _ _ _ hi25]
  have harr : ∀ a, τ1.arr a = τ'.arr a := fun a => by rw [← hτ1]; rfl
  simp only [st, run]
  refine ⟨fun k' hk' => ?_, fun c hc' => ?_, fun a ha' => ?_, fun y hy => ?_⟩
  · rw [State.cell_store_self, hidx, hval]
    by_cases hkk : k' = k
    · subst hkk; rw [ite_eq_left rfl]
    · rw [ite_eq_right (by omega)]
      unfold State.cell; rw [harr]; exact hw k' (by omega)
  · rw [State.cell_store_self, hidx, ite_eq_right (by omega)]
    unfold State.cell; rw [harr]; exact hc c (by omega)
  · simp only [State.arr_store, Ne.symm ha', ite_false]
    rw [harr, ha a ha']
  · show τ1.get y = _
    rw [← hτ1, State.get_set_ne _ _ _ _ (Ne.symm hy), hv y hy]

/-- `extractLanesS pfx q outA off n` writes bytes `0 .. n` of the state to `outA[off ..]`, and
changes no other cell or array and no variable but its counter. -/
theorem run_extractLanesS (pfx q : String) (outA : Arr) (off : Exp) (n : Nat) (σ : State)
    (hn : n ≤ 200) (hjL : ∀ k < 25, lane q k ≠ pfx ++ "j")
    (hoff : ∀ y ∈ off.vars, y ≠ pfx ++ "j")
    (ho : (eval σ off).toNat + n < 2 ^ 64) :
    (∀ i < n, (run (extractLanesS pfx q outA off n) σ).cell outA ((eval σ off).toNat + i) =
      (byteAt (lanesV σ q) i).toUInt64) ∧
    (∀ c, (c < (eval σ off).toNat ∨ (eval σ off).toNat + n ≤ c) →
      (run (extractLanesS pfx q outA off n) σ).cell outA c = σ.cell outA c) ∧
    (∀ a, a ≠ outA → (run (extractLanesS pfx q outA off n) σ).arr a = σ.arr a) ∧
    (∀ y, y ≠ pfx ++ "j" → (run (extractLanesS pfx q outA off n) σ).get y = σ.get y) := by
  rw [extractLanesS_eq]
  generalize ho' : (eval σ off).toNat = o at *
  have key : ∀ m ≤ (n + 7) / 8,
      (∀ i < min n (8 * m), (run (block ((List.range m).map (extractLane pfx q outA off n))) σ).cell
        outA (o + i) = (byteAt (lanesV σ q) i).toUInt64) ∧
      (∀ c, (c < o ∨ o + min n (8 * m) ≤ c) →
        (run (block ((List.range m).map (extractLane pfx q outA off n))) σ).cell outA c =
          σ.cell outA c) ∧
      (∀ a, a ≠ outA →
        (run (block ((List.range m).map (extractLane pfx q outA off n))) σ).arr a = σ.arr a) ∧
      (∀ y, y ≠ pfx ++ "j" →
        (run (block ((List.range m).map (extractLane pfx q outA off n))) σ).get y = σ.get y) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun _ h => absurd h (by omega), fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      rw [run_block_map_succ]
      generalize run (block ((List.range m).map (extractLane pfx q outA off n))) σ = τ
        at i1 i2 i3 i4 ⊢
      have hτoff : eval τ off = eval σ off :=
        eval_congr _ _ _ (fun y hy => i4 y (hoff y hy))
      have hτl : lanesV τ q = lanesV σ q := lanesV_congr fun l hl => i4 _ (hjL l hl)
      have h8m : 8 * m < n := by omega
      obtain ⟨x1, x2, x3, x4⟩ := run_extractLane pfx q outA off n m τ hn h8m (hjL m (by omega))
        hoff (by rw [hτoff, ho']; omega)
      rw [hτoff, ho', hτl] at x1
      rw [hτoff, ho'] at x2
      have hLB : laneBytes n m = min n (8 * (m + 1)) - 8 * m := by unfold laneBytes; omega
      refine ⟨fun i hi => ?_, fun c hc => ?_, fun a ha => by rw [x3 a ha, i3 a ha],
        fun y hy => by rw [x4 y hy, i4 y hy]⟩
      · by_cases hold : i < 8 * m
        · rw [x2 _ (by omega), i1 i (by omega)]
        · have := x1 (i - 8 * m) (by omega)
          rw [show 8 * m + (i - 8 * m) = i by omega] at this
          exact this
      · rw [x2 _ (by omega), i2 c (by omega)]
  obtain ⟨k1, k2, k3, k4⟩ := key _ (Nat.le_refl _)
  rw [show min n (8 * ((n + 7) / 8)) = n by omega] at k1 k2
  exact ⟨k1, k2, k3, k4⟩

/-! ## The names for every prefix

The variables of `permuteS q` all start with `q`, and what follows `q` is the same for every
`q`; the name conditions therefore hold for every prefix (`roundNames_all`), and membership in
`permuteVars q` comes down to the suffixes (`permuteVars_pre`). -/

open KemImpl.Correct.Keccak (cN dN bN rcV X4 E1 E2 E3 E4 E5) in
theorem mem_vars_rotlE (e : Exp) (n : Nat) (x : Var) :
    x ∈ (KemImpl.Keccak.rotlE e n).vars ↔ x ∈ e.vars := by
  unfold KemImpl.Keccak.rotlE; split <;> simp [Exp.vars]

open KemImpl.Correct.Keccak (cN dN bN rcV X4 E1 E2 E3 E4 E5) in
/-- `RoundNames q (q ++ "ir")` holds whatever the prefix `q` is. -/
theorem roundNames_all (q : String) : RoundNames q (q ++ "ir") := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [cN, dN, bN, rcV, X4, E1, E2, E3, E4, E5, lane, Exp.vars, mem_vars_rotlE, v_def,
    Exp.xor_def, Exp.and_def, Exp.not_def, List.mem_append, List.mem_cons, List.not_mem_nil,
    String.append_assoc, String.append_right_inj, ne_eq, or_false] <;>
  decide +kernel

theorem permuteVars_pre (q : String) : permuteVars q = (permuteVars "").map (q ++ ·) := by
  simp [permuteVars, lane, List.map_append, List.map_map, Function.comp_def, String.append_assoc]

/-- A name `pfx ++ s` is no variable of `permuteS (pfx ++ "f")` when `s` is no `"f" ++ a` for a
suffix `a` of `permuteVars`; `decide` settles the condition. -/
theorem not_mem_permuteVars_f (pfx s : String) (h : ∀ a ∈ permuteVars "", "f" ++ a ≠ s) :
    pfx ++ s ∉ permuteVars (pfx ++ "f") := by
  rw [permuteVars_pre]
  simp only [List.mem_map, not_exists, not_and]
  intro a ha he
  simp only [String.append_assoc, String.append_right_inj] at he
  exact h a ha he

end KemImpl.Correct.Sponge
