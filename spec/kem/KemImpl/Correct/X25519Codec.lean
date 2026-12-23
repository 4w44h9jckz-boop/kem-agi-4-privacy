import KemImpl.Correct.X25519Bytes

/-!
# X25519 correctness, part 6: `decodeScalar`, `decodeU`, `encode`
-/

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

/-! ## Words and bits -/

theorem shr_mod_two (x t : Nat) : (x >>> t) % 2 = if x.testBit t then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ t % 2 = 1
  · simp [h]
  · simp [h]; omega

/-! ## `decodeU` -/

/-- `(a <<< k)` as a number: the shifted value modulo `2^64`. -/
theorem toNat_shl_mod (a k : Word) (hk : k.toNat < 64) :
    (a <<< k).toNat = a.toNat * 2 ^ k.toNat % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]

/-- Word `k` of `decodeU`: bytes `8 k` to `8 k + 7`, little-endian. -/
def qE (pfx : String) (k : Nat) : Exp :=
  sumE ((List.range 8).map fun j => v (L pfx "b" (8 * k + j)) <<< .const (8 * j).toUInt64)

/-- Limb `i` of `decodeU`, from the words. -/
def dlE (pfx : String) : Nat → Exp
  | 0 => v (L pfx "q" 0) &&& .const mask
  | 1 => ((v (L pfx "q" 0) >>> 51) + (v (L pfx "q" 1) <<< 13)) &&& .const mask
  | 2 => ((v (L pfx "q" 1) >>> 38) + (v (L pfx "q" 2) <<< 26)) &&& .const mask
  | 3 => ((v (L pfx "q" 2) >>> 25) + (v (L pfx "q" 3) <<< 39)) &&& .const mask
  | _ => v (L pfx "q" 3) >>> 12

theorem run_decodeU (pfx dst : String) (src : Arr) (σ : State) :
    run (decodeU pfx dst src) σ = run (assigns (L pfx dst) (dlE pfx) 5)
      (run (assigns (L pfx "q") (qE pfx) 4)
        (run (L pfx "b" 31 ::= v (L pfx "b" 31) &&& 127)
          (run (loads (L pfx "b") src (fun i => .const i.toUInt64) 32) σ))) := rfl

@[simp] theorem wa_decodeU (pfx dst : String) (src : Arr) : (decodeU pfx dst src).wa = [] := by
  simp [decodeU, loads, Stmt.wa_block, Stmt.wa, List.flatMap_eq_nil_iff]
  intro _ _; rfl

/-! The limbs from the words: limb `i` takes bits `51 i` to `51 i + 50`. -/

theorem dl1 (q0 q1 : Nat) (h0 : q0 < 2 ^ 64) :
    (q0 / 2 ^ 51 + q1 * 2 ^ 13 % 2 ^ 64) % 2 ^ 51 = q0 / 2 ^ 51 + q1 % 2 ^ 38 * 2 ^ 13 := by omega
theorem dl2 (q1 q2 : Nat) (h1 : q1 < 2 ^ 64) :
    (q1 / 2 ^ 38 + q2 * 2 ^ 26 % 2 ^ 64) % 2 ^ 51 = q1 / 2 ^ 38 + q2 % 2 ^ 25 * 2 ^ 26 := by omega
theorem dl3 (q2 q3 : Nat) (h2 : q2 < 2 ^ 64) :
    (q2 / 2 ^ 25 + q3 * 2 ^ 39 % 2 ^ 64) % 2 ^ 51 = q2 / 2 ^ 25 + q3 % 2 ^ 12 * 2 ^ 39 := by omega
theorem dl_sum (q0 q1 q2 q3 : Nat) :
    q0 % 2 ^ 51 + 2 ^ 51 * (q0 / 2 ^ 51 + q1 % 2 ^ 38 * 2 ^ 13) +
      2 ^ 102 * (q1 / 2 ^ 38 + q2 % 2 ^ 25 * 2 ^ 26) + 2 ^ 153 * (q2 / 2 ^ 25 + q3 % 2 ^ 12 * 2 ^ 39) +
      2 ^ 204 * (q3 / 2 ^ 12) = q0 + 2 ^ 64 * q1 + 2 ^ 128 * q2 + 2 ^ 192 * q3 := by omega

/-- Byte `i` of the u-coordinate with the top bit masked, as `decodeUCoordinate` reads it. -/
def dU (σ : State) (src : Arr) (i : Nat) : Nat :=
  if i = 31 then (σ.cell src 31).toNat &&& 127 else (σ.cell src i).toNat

theorem D_eight (b : Nat → Nat) :
    D b 8 = b 0 + 2 ^ 8 * b 1 + 2 ^ 16 * b 2 + 2 ^ 24 * b 3 + 2 ^ 32 * b 4 + 2 ^ 40 * b 5 +
      2 ^ 48 * b 6 + 2 ^ 56 * b 7 := by
  simp only [D]; omega

/-- A word of `decodeU` is the little-endian sum of its eight bytes. -/
theorem qword (pfx : String) (σ : State) (k : Nat) (b : Nat → Nat)
    (hb : ∀ j < 8, (σ.get (L pfx "b" (8 * k + j))).toNat = b j) (h256 : ∀ j < 8, b j < 256) :
    (eval σ (qE pfx k)).toNat = D b 8 := by
  have ht : ∀ j < 8, (eval σ (v (L pfx "b" (8 * k + j)) <<< .const (8 * j).toUInt64)).toNat =
      b j * 2 ^ (8 * j) := by
    intro j hj
    show (σ.get (L pfx "b" (8 * k + j)) <<< (8 * j).toUInt64).toNat = _
    have e : ((8 * j).toUInt64).toNat = 8 * j := by simp; omega
    have hlt : b j * 2 ^ (8 * j) < 2 ^ 64 :=
      calc b j * 2 ^ (8 * j) < 256 * 2 ^ (8 * j) :=
            Nat.mul_lt_mul_of_pos_right (h256 j hj) (Nat.two_pow_pos _)
        _ = 2 ^ (8 * j + 8) := by rw [Nat.pow_add, Nat.mul_comm]
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [toNat_shl _ _ (by rw [e]; omega) (by rw [e, hb j hj]; exact hlt), e, hb j hj]
  have hmap : (((List.range 8).map fun j => v (L pfx "b" (8 * k + j)) <<< .const (8 * j).toUInt64).map
      fun e => (eval σ e).toNat) = (List.range 8).map fun j => b j <<< (8 * j) := by
    rw [List.map_map]
    exact List.map_congr_left (fun j hj => by
      rw [Function.comp_apply, ht j (List.mem_range.1 hj), Nat.shiftLeft_eq])
  have hD : D b 8 < 2 ^ 64 := by
    rw [D_eight]
    have := h256 0 (by omega); have := h256 1 (by omega); have := h256 2 (by omega)
    have := h256 3 (by omega); have := h256 4 (by omega); have := h256 5 (by omega)
    have := h256 6 (by omega); have := h256 7 (by omega)
    omega
  unfold qE
  rw [toNat_sumE _ _ (by rw [hmap, sum_shl_D]; exact hD), hmap, sum_shl_D]

/-- `decodeU` decodes the u-coordinate into limbs below `2^51` whose value is
`decodeUCoordinate`, and it writes no array. -/
theorem decodeU_ok (pfx dst : String) (hd : ND dst) (hdq : dst ≠ "q") (src : Arr) (σ : State)
    (hb : KemImpl.Correct.IsBytes σ src 0 32) :
    (∀ j < 5, lv (run (decodeU pfx dst src) σ) pfx dst j < 2 ^ 51) ∧
    fval (run (decodeU pfx dst src) σ) pfx dst =
      KemSpec.X25519.decodeUCoordinate (KemImpl.Correct.bytesOf σ src 0 32) := by
  have hb' : ∀ i < 32, (σ.cell src i).toNat < 256 := fun i hi => by
    have := hb i hi; rwa [Nat.zero_add] at this
  have hd256 : ∀ i < 32, dU σ src i < 256 := by
    intro i hi; unfold dU
    split
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    · exact hb' i hi
  have hd31 : dU σ src 31 < 128 := by
    unfold dU; rw [ite_eq_left rfl]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hD : KemSpec.X25519.decodeUCoordinate (KemImpl.Correct.bytesOf σ src 0 32) =
      D (dU σ src) 32 := by
    rw [decodeU_spec _ (KemImpl.Correct.size_bytesOf ..)]
    apply D_congr
    intro i hi
    unfold dU
    rw [KemImpl.Correct.bytesOf_get _ _ _ _ _ (by omega : 31 < 32),
      KemImpl.Correct.bytesOf_get _ _ _ _ _ hi,
      UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, Nat.zero_add, Nat.zero_add,
      Nat.mod_eq_of_lt (hb' _ (by omega)), Nat.mod_eq_of_lt (hb' _ hi)]
  rw [hD, run_decodeU]
  -- 1. the bytes
  obtain ⟨l1, -, -⟩ := run_loads (L pfx "b") src (fun i => .const i.toUInt64) 32
    ⟨fun i _ j _ hij h => hij ((L_inj ..).1 h), fun _ _ _ _ => by simp [Exp.vars]⟩ σ
  have hidx : ∀ j < 32, (eval σ (.const j.toUInt64)).toNat = j := by
    intro j hj; show j.toUInt64.toNat = j; simp; omega
  generalize run (loads (L pfx "b") src (fun i => .const i.toUInt64) 32) σ = σ1 at l1
  rw [run_assign]
  have hb2 : ∀ j < 32, ((σ1.set (L pfx "b" 31) (eval σ1 (v (L pfx "b" 31) &&& 127))).get
      (L pfx "b" j)).toNat = dU σ src j := by
    intro j hj
    unfold dU
    by_cases h : j = 31
    · subst h
      rw [State.get_set_self, ite_eq_left rfl]
      show (σ1.get (L pfx "b" 31) &&& 127).toNat = _
      rw [UInt64.toNat_and, l1 31 (by omega), hidx 31 (by omega)]; rfl
    · rw [State.get_set_ne _ _ _ _ (fun e => h ((L_inj ..).1 e).symm), ite_eq_right h, l1 j hj,
        hidx j hj]
  generalize σ1.set (L pfx "b" 31) (eval σ1 (v (L pfx "b" 31) &&& 127)) = σ2 at hb2
  -- 2. the words
  have hqb : ∀ k j, L pfx "q" k ≠ L pfx "b" j := fun k j => L_ne_L (by decide) (by decide) (by decide) pfx k j
  obtain ⟨q1, -, -⟩ := run_assigns (L pfx "q") (qE pfx) 4
    ⟨fun i _ j _ hij h => hij ((L_inj ..).1 h), fun k _ j _ h => by
      obtain ⟨e, he, hy⟩ := vars_sumE _ _ h
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
      simp only [Exp.shl_def, v_def, Exp.vars, List.append_nil, List.mem_singleton] at hy
      exact hqb _ _ hy⟩ σ2
  have hq : ∀ k < 4, ((run (assigns (L pfx "q") (qE pfx) 4) σ2).get (L pfx "q" k)).toNat =
      D (fun j => dU σ src (8 * k + j)) 8 := fun k hk => by
    rw [q1 k hk]
    exact qword pfx σ2 k _ (fun j hj => hb2 _ (by omega)) (fun j hj => hd256 _ (by omega))
  generalize run (assigns (L pfx "q") (qE pfx) 4) σ2 = σ3 at hq
  -- 3. the limbs
  have hdq' : ∀ k j, L pfx dst k ≠ L pfx "q" j := fun k j => L_ne_L hd (by decide) hdq pfx k j
  obtain ⟨m1, -, -⟩ := run_assigns (L pfx dst) (dlE pfx) 5
    ⟨fun i _ j _ hij h => hij ((L_inj ..).1 h), fun k hk j _ h => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [dlE, Exp.and_def, Exp.add_def, Exp.shl_def, Exp.shr_def, Exp.ofNat_def, v_def,
          Exp.vars, List.append_nil, List.mem_append, List.mem_singleton] at h
        first
          | exact hdq' _ _ h
          | (rcases h with h | h <;> exact hdq' _ _ h)⟩ σ3
  have e : ∀ j < 5, lv (run (assigns (L pfx dst) (dlE pfx) 5) σ3) pfx dst j =
      (eval σ3 (dlE pfx j)).toNat := fun j hj => by unfold lv; rw [m1 j hj]
  generalize run (assigns (L pfx dst) (dlE pfx) 5) σ3 = σ4 at e
  have Q0 := hq 0 (by omega); have Q1 := hq 1 (by omega)
  have Q2 := hq 2 (by omega); have Q3 := hq 3 (by omega)
  have B0 := toNat_lt (σ3.get (L pfx "q" 0)); have B1 := toNat_lt (σ3.get (L pfx "q" 1))
  have B2 := toNat_lt (σ3.get (L pfx "q" 2))
  have v0 : (eval σ3 (dlE pfx 0)).toNat = (σ3.get (L pfx "q" 0)).toNat % 2 ^ 51 :=
    toNat_and_mask _
  have v1 : (eval σ3 (dlE pfx 1)).toNat = ((σ3.get (L pfx "q" 0)).toNat / 2 ^ 51 +
      (σ3.get (L pfx "q" 1)).toNat * 2 ^ 13 % 2 ^ 64) % 2 ^ 51 := by
    show (((σ3.get (L pfx "q" 0)) >>> (51 : Word) + (σ3.get (L pfx "q" 1) <<< (13 : Word))) &&&
      mask).toNat = _
    rw [toNat_and_mask, toNat_add_of_lt _ _ (by
      rw [toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]
      show _ / 2 ^ 51 + _ * 2 ^ 13 % 2 ^ 64 < _; omega),
      toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]; rfl
  have v2 : (eval σ3 (dlE pfx 2)).toNat = ((σ3.get (L pfx "q" 1)).toNat / 2 ^ 38 +
      (σ3.get (L pfx "q" 2)).toNat * 2 ^ 26 % 2 ^ 64) % 2 ^ 51 := by
    show (((σ3.get (L pfx "q" 1)) >>> (38 : Word) + (σ3.get (L pfx "q" 2) <<< (26 : Word))) &&&
      mask).toNat = _
    rw [toNat_and_mask, toNat_add_of_lt _ _ (by
      rw [toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]
      show _ / 2 ^ 38 + _ * 2 ^ 26 % 2 ^ 64 < _; omega),
      toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]; rfl
  have v3 : (eval σ3 (dlE pfx 3)).toNat = ((σ3.get (L pfx "q" 2)).toNat / 2 ^ 25 +
      (σ3.get (L pfx "q" 3)).toNat * 2 ^ 39 % 2 ^ 64) % 2 ^ 51 := by
    show (((σ3.get (L pfx "q" 2)) >>> (25 : Word) + (σ3.get (L pfx "q" 3) <<< (39 : Word))) &&&
      mask).toNat = _
    rw [toNat_and_mask, toNat_add_of_lt _ _ (by
      rw [toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]
      show _ / 2 ^ 25 + _ * 2 ^ 39 % 2 ^ 64 < _; omega),
      toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]; rfl
  have v4 : (eval σ3 (dlE pfx 4)).toNat = (σ3.get (L pfx "q" 3)).toNat / 2 ^ 12 := by
    show ((σ3.get (L pfx "q" 3)) >>> (12 : Word)).toNat = _
    rw [toNat_shr _ _ (by decide)]; rfl
  simp only [D_eight, Nat.reduceMul, Nat.reduceAdd] at Q0 Q1 Q2 Q3
  have h24 := hd256 24 (by omega); have h25 := hd256 25 (by omega)
  have h26 := hd256 26 (by omega); have h27 := hd256 27 (by omega)
  have h28 := hd256 28 (by omega); have h29 := hd256 29 (by omega)
  have h30 := hd256 30 (by omega)
  have B3 : (σ3.get (L pfx "q" 3)).toNat < 2 ^ 63 := by rw [Q3]; omega
  generalize (σ3.get (L pfx "q" 0)).toNat = q0 at *
  generalize (σ3.get (L pfx "q" 1)).toNat = q1 at *
  generalize (σ3.get (L pfx "q" 2)).toNat = q2 at *
  generalize (σ3.get (L pfx "q" 3)).toNat = q3 at *
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [e j hj]
    match j, hj with
    | 0, _ => rw [v0]; exact Nat.mod_lt _ (by decide)
    | 1, _ => rw [v1]; exact Nat.mod_lt _ (by decide)
    | 2, _ => rw [v2]; exact Nat.mod_lt _ (by decide)
    | 3, _ => rw [v3]; exact Nat.mod_lt _ (by decide)
    | 4, _ => rw [v4]; omega
  · have hval : fval σ4 pfx dst = q0 + 2 ^ 64 * q1 + 2 ^ 128 * q2 + 2 ^ 192 * q3 := by
      unfold fval
      rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), v0, v1,
        v2, v3, v4, dl1 _ _ B0, dl2 _ _ B1, dl3 _ _ B2, dl_sum]
    rw [hval, Q0, Q1, Q2, Q3]
    simp only [D, Nat.reduceMul, Nat.reducePow]
    omega

/-! ## `decodeScalar` -/

theorem run_ld (x : Var) (a : Arr) (i : Exp) (σ : State) :
    run (ld x a i) σ = σ.set x (σ.load a (eval σ i)) := rfl
theorem run_st (a : Arr) (i e : Exp) (σ : State) :
    run (st a i e) σ = σ.store a (eval σ i) (eval σ e) := rfl

/-- Cell `j` of `ks` after `decodeScalar`: the clamped scalar. -/
def ksw (σ : State) (k : Arr) (j : Nat) : Word :=
  if j = 31 then (σ.cell k 31 &&& 127) ||| 64 else if j = 0 then σ.cell k 0 &&& 248 else σ.cell k j

theorem copy_loop (pfx : String) (k : Arr) (hk : k ≠ V pfx "ks") (σ : State) :
    (∀ j < 32, (run (copyArr (V pfx "s_") (V pfx "ks") k 32) σ).cell (V pfx "ks") j = σ.cell k j) ∧
    (∀ a, a ≠ V pfx "ks" → (run (copyArr (V pfx "s_") (V pfx "ks") k 32) σ).arr a = σ.arr a) := by
  let I : Var := V pfx "s_" ++ "i"
  let X : Var := V pfx "s_" ++ "x"
  let body : Stmt := block [ld X k (v I + .const (0 : Nat).toUInt64),
    st (V pfx "ks") (v I + .const (0 : Nat).toUInt64) (v X)]
  have hIX : I ≠ X := V_ne_V (by decide) (V pfx "s_")
  let P : Nat → State → Prop := fun m τ =>
    (∀ j < m, τ.cell (V pfx "ks") j = σ.cell k j) ∧ (∀ a, a ≠ V pfx "ks" → τ.arr a = σ.arr a)
  have hP := runLoop_inv0 (run body) I 0 P 32 σ ⟨fun j hj => absurd hj (Nat.not_lt_zero j),
    fun _ _ => rfl⟩ (by
      intro m hm τ ⟨h1, h2⟩
      have hidx : ((0 : Word) + m.toUInt64 + (0 : Nat).toUInt64).toNat = m := by
        simp; omega
      have hr : run body (τ.set I (0 + m.toUInt64)) =
          ((τ.set I (0 + m.toUInt64)).set X ((τ.set I (0 + m.toUInt64)).load k
            (0 + m.toUInt64 + (0 : Nat).toUInt64))).store (V pfx "ks")
            (0 + m.toUInt64 + (0 : Nat).toUInt64)
            ((τ.set I (0 + m.toUInt64)).load k (0 + m.toUInt64 + (0 : Nat).toUInt64)) := by
        rw [show body = block [ld X k (v I + .const (0 : Nat).toUInt64),
          st (V pfx "ks") (v I + .const (0 : Nat).toUInt64) (v X)] from rfl, CT.run_block_cons,
          run_block_single, run_ld, run_st]
        simp only [eval, BinOp.apply, v_def, State.get_set_self,
          State.get_set_ne _ _ _ _ (Ne.symm hIX)]
      rw [hr]
      refine ⟨fun j hj => ?_, fun a ha => ?_⟩
      · rw [State.cell_store_self, hidx, State.cell_set]
        by_cases hjm : j = m
        · subst hjm
          rw [ite_eq_left rfl, State.load_eq_cell, hidx]
          unfold State.cell; rw [State.arr_set, h2 k hk]
        · rw [ite_eq_right hjm]; exact h1 j (by omega)
      · rw [State.arr_store, ite_eq_right (Ne.symm ha), State.arr_set, State.arr_set]
        exact h2 a ha)
  have hrun : run (copyArr (V pfx "s_") (V pfx "ks") k 32) σ =
      runLoop (run body) I 0 32 0 σ := by
    show runLoop (run body) I 0 (iters 0 (Nat.toUInt64 32)) 0 σ = _
    rw [iters_const 32 (by decide)]
  rw [hrun]
  exact hP

theorem decodeScalar_ok (pfx : String) (k : Arr) (hk : k ≠ V pfx "ks") (σ : State) :
    (∀ j < 32, (run (decodeScalar pfx k) σ).cell (V pfx "ks") j = ksw σ k j) ∧
    (∀ a, a ≠ V pfx "ks" → (run (decodeScalar pfx k) σ).arr a = σ.arr a) := by
  obtain ⟨h1, h2⟩ := copy_loop pfx k hk σ
  rw [decodeScalar, CT.run_block_cons, CT.run_block_cons, CT.run_block_cons, CT.run_block_cons,
    run_block_single, run_ld, run_st, run_ld, run_st]
  generalize run (copyArr (V pfx "s_") (V pfx "ks") k 32) σ = τ at h1 h2
  have hk0 : τ.cell k 0 = σ.cell k 0 := by unfold State.cell; rw [h2 k hk]
  have hk31 : τ.cell k 31 = σ.cell k 31 := by unfold State.cell; rw [h2 k hk]
  simp only [eval, BinOp.apply, Exp.and_def, Exp.or_def, Exp.ofNat_def, v_def,
    State.get_set_self, State.load_eq_cell]
  refine ⟨fun j hj => ?_, fun a ha => ?_⟩
  · rw [State.cell_store_self, State.cell_store_ne _ _ _ _ _ _ (Ne.symm hk)]
    have e31 : UInt64.toNat 31 = 31 := rfl
    have e0 : UInt64.toNat 0 = 0 := rfl
    rw [e31, e0]
    repeat rw [State.cell_set]
    rw [hk0, hk31, State.cell_store_self, e0, State.cell_set]
    unfold ksw
    by_cases h31 : j = 31
    · rw [ite_eq_left h31, ite_eq_left h31]
    · rw [ite_eq_right h31, ite_eq_right h31]
      by_cases h0 : j = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0]; exact h1 j hj
  · rw [State.arr_store, ite_eq_right (Ne.symm ha), State.arr_set, State.arr_store,
      ite_eq_right (Ne.symm ha), State.arr_set]
    exact h2 a ha

/-- The bits the ladder reads from `ks` are the bits of `decodeScalar25519`. -/
theorem ladder_bits (σ : State) (k : Arr) (hb : KemImpl.Correct.IsBytes σ k 0 32) (A0 : Array Word)
    (hA0 : ∀ j < 32, A0.getD j 0 = ksw σ k j) :
    ∀ t < 255, (A0.getD (t / 8) 0 >>> (t % 8).toUInt64) &&& 1 =
      ((KemSpec.X25519.decodeScalar25519 (KemImpl.Correct.bytesOf σ k 0 32) >>> t) &&& 1).toUInt64 := by
  intro t ht
  have hb' : ∀ i < 32, (σ.cell k i).toNat < 256 := fun i hi => by
    have := hb i hi; rwa [Nat.zero_add] at this
  have hkb : ∀ i < 32, (KemImpl.Correct.bytesOf σ k 0 32)[i]!.toNat = (σ.cell k i).toNat := by
    intro i hi
    rw [KemImpl.Correct.bytesOf_get _ _ _ _ _ hi, UInt64.toNat_toUInt8, Nat.zero_add,
      Nat.mod_eq_of_lt (hb' i hi)]
  have hu8 : ∀ x : UInt8, x.toNat < 256 := fun x => x.toNat_lt_size
  have he : ∀ i, (fun i => if i = 31 then ((KemImpl.Correct.bytesOf σ k 0 32)[31]!.toNat &&& 127) ||| 64
      else if i = 0 then (KemImpl.Correct.bytesOf σ k 0 32)[0]!.toNat &&& 248
      else (KemImpl.Correct.bytesOf σ k 0 32)[i]!.toNat) i < 256 := by
    intro i
    simp only
    split
    · exact Nat.or_lt_two_pow (n := 8) (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)
    · split
      · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      · exact hu8 _
  have hks : ∀ j < 32, (ksw σ k j).toNat = (fun i => if i = 31 then
      ((KemImpl.Correct.bytesOf σ k 0 32)[31]!.toNat &&& 127) ||| 64
      else if i = 0 then (KemImpl.Correct.bytesOf σ k 0 32)[0]!.toNat &&& 248
      else (KemImpl.Correct.bytesOf σ k 0 32)[i]!.toNat) j := by
    intro j hj
    unfold ksw
    simp only
    by_cases h31 : j = 31
    · rw [ite_eq_left h31, ite_eq_left h31, UInt64.toNat_or, UInt64.toNat_and, hkb 31 (by decide)]
      rfl
    · rw [ite_eq_right h31, ite_eq_right h31]
      by_cases h0 : j = 0
      · rw [ite_eq_left h0, ite_eq_left h0, UInt64.toNat_and, hkb 0 (by decide)]
        rfl
      · rw [ite_eq_right h0, ite_eq_right h0, hkb j hj]
  rw [decodeScalar_spec _ (KemImpl.Correct.size_bytesOf ..), hA0 _ (by omega)]
  apply UInt64.toNat_inj.mp
  have hs : ((t % 8).toUInt64).toNat % 64 = t % 8 := by simp; omega
  have hr : ∀ n : Nat, n < 2 → n.toUInt64.toNat = n := by intro n hn; simp; omega
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hks _ (by omega), hs,
    hr _ (by rw [Nat.and_one_is_mod]; omega)]
  show _ &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.and_one_is_mod, shr_mod_two, shr_mod_two, D_testBit _ he 32 t (by omega)]

/-! ## `encode` -/

/-- Word `k` of `encode`, from the canonical limbs. -/
def eqE (pfx r : String) : Nat → Exp
  | 0 => v (L pfx r 0) + (v (L pfx r 1) <<< 51)
  | 1 => (v (L pfx r 1) >>> 13) + (v (L pfx r 2) <<< 38)
  | 2 => (v (L pfx r 2) >>> 26) + (v (L pfx r 3) <<< 25)
  | _ => (v (L pfx r 3) >>> 39) + (v (L pfx r 4) <<< 12)

/-- The byte `encode` stores at index `i`. -/
def ebE (pfx : String) (i : Nat) : Exp :=
  (v (L pfx "q" (i / 8)) >>> .const (8 * (i % 8)).toUInt64) &&& 0xff

theorem run_encode (pfx r : String) (out : Arr) (σ : State) :
    run (encode pfx r out) σ = run (stores out (fun i => .const i.toUInt64) (ebE pfx) 32)
      (run (assigns (L pfx "q") (eqE pfx r) 4) σ) := rfl

theorem el0 (r0 r1 : Nat) :
    r0 + r1 * 2 ^ 51 % 2 ^ 64 = r0 + r1 % 2 ^ 13 * 2 ^ 51 := by omega
theorem el1 (r1 r2 : Nat) :
    r1 / 2 ^ 13 + r2 * 2 ^ 38 % 2 ^ 64 = r1 / 2 ^ 13 + r2 % 2 ^ 26 * 2 ^ 38 := by omega
theorem el2 (r2 r3 : Nat) :
    r2 / 2 ^ 26 + r3 * 2 ^ 25 % 2 ^ 64 = r2 / 2 ^ 26 + r3 % 2 ^ 39 * 2 ^ 25 := by omega
theorem el3 (r3 r4 : Nat) (h4 : r4 < 2 ^ 51) :
    r3 / 2 ^ 39 + r4 * 2 ^ 12 % 2 ^ 64 = r3 / 2 ^ 39 + r4 * 2 ^ 12 := by omega

/-- Byte `j` of word `k` of `x` is byte `8 k + j` of `x`. -/
theorem byte_of_word (x k j : Nat) (hj : j < 8) :
    x / 2 ^ (64 * k) % 2 ^ 64 / 2 ^ (8 * j) % 256 = x / 2 ^ (8 * (8 * k + j)) % 256 := by
  have e1 : 2 ^ 64 = 2 ^ (8 * j) * 2 ^ (64 - 8 * j) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e1, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show 64 * k + 8 * j = 8 * (8 * k + j) by omega]
  apply Nat.mod_mod_of_dvd
  rw [show 64 - 8 * j = 8 + (56 - 8 * j) by omega, Nat.pow_add]
  exact Nat.dvd_mul_right _ _

/-- `encode` writes the 32 bytes of `encodeUCoordinate x` to `out` and changes no other cell or
array. -/
theorem encode_ok (pfx r : String) (hr : ND r) (hrq : r ≠ "q") (out : Arr) (σ : State)
    (hl : ∀ j < 5, lv σ pfx r j < 2 ^ 51) (x : Nat)
    (hx : fval σ pfx r = x) (hxp : x < KemSpec.X25519.p) :
    KemImpl.Correct.bytesOf (run (encode pfx r out) σ) out 0 32 = KemSpec.X25519.encodeUCoordinate x ∧
    KemImpl.Correct.IsBytes (run (encode pfx r out) σ) out 0 32 ∧
    (∀ j, 32 ≤ j → (run (encode pfx r out) σ).cell out j = σ.cell out j) ∧
    (∀ b, b ≠ out → (run (encode pfx r out) σ).arr b = σ.arr b) := by
  rw [run_encode]
  -- 1. the words
  have hqr : ∀ k j, L pfx "q" k ≠ L pfx r j :=
    fun k j => L_ne_L (by decide) hr (Ne.symm hrq) pfx k j
  obtain ⟨q1, -, q3⟩ := run_assigns (L pfx "q") (eqE pfx r) 4
    ⟨fun i _ j _ hij h => hij ((L_inj ..).1 h), fun k hk j _ h => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      · simp only [eqE, Exp.add_def, Exp.shl_def, Exp.shr_def, Exp.ofNat_def, v_def,
          Exp.vars, List.append_nil, List.mem_append, List.mem_singleton] at h
        rcases h with h | h <;> exact hqr _ _ h⟩ σ
  have b0 := hl 0 (by omega); have b1 := hl 1 (by omega); have b2 := hl 2 (by omega)
  have b3 := hl 3 (by omega); have b4 := hl 4 (by omega)
  unfold lv at b0 b1 b2 b3 b4
  have w0 : (eval σ (eqE pfx r 0)).toNat = lv σ pfx r 0 + lv σ pfx r 1 % 2 ^ 13 * 2 ^ 51 := by
    show (σ.get (L pfx r 0) + (σ.get (L pfx r 1) <<< (51 : Word))).toNat = _
    rw [toNat_add_of_lt _ _ (by rw [toNat_shl_mod _ _ (by decide)]; show _ + _ * 2 ^ 51 % 2 ^ 64 < _; omega),
      toNat_shl_mod _ _ (by decide)]
    exact el0 _ _
  have w1 : (eval σ (eqE pfx r 1)).toNat = lv σ pfx r 1 / 2 ^ 13 + lv σ pfx r 2 % 2 ^ 26 * 2 ^ 38 := by
    show ((σ.get (L pfx r 1) >>> (13 : Word)) + (σ.get (L pfx r 2) <<< (38 : Word))).toNat = _
    rw [toNat_add_of_lt _ _ (by
        rw [toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]
        show _ / 2 ^ 13 + _ * 2 ^ 38 % 2 ^ 64 < _; omega),
      toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]
    exact el1 _ _
  have w2 : (eval σ (eqE pfx r 2)).toNat = lv σ pfx r 2 / 2 ^ 26 + lv σ pfx r 3 % 2 ^ 39 * 2 ^ 25 := by
    show ((σ.get (L pfx r 2) >>> (26 : Word)) + (σ.get (L pfx r 3) <<< (25 : Word))).toNat = _
    rw [toNat_add_of_lt _ _ (by
        rw [toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]
        show _ / 2 ^ 26 + _ * 2 ^ 25 % 2 ^ 64 < _; omega),
      toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]
    exact el2 _ _
  have w3 : (eval σ (eqE pfx r 3)).toNat = lv σ pfx r 3 / 2 ^ 39 + lv σ pfx r 4 * 2 ^ 12 := by
    show ((σ.get (L pfx r 3) >>> (39 : Word)) + (σ.get (L pfx r 4) <<< (12 : Word))).toNat = _
    rw [toNat_add_of_lt _ _ (by
        rw [toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]
        show _ / 2 ^ 39 + _ * 2 ^ 12 % 2 ^ 64 < _; omega),
      toNat_shr _ _ (by decide), toNat_shl_mod _ _ (by decide)]
    exact el3 _ _ b4
  have hw : ∀ k < 4, ((run (assigns (L pfx "q") (eqE pfx r) 4) σ).get (L pfx "q" k)).toNat =
      x / 2 ^ (64 * k) % 2 ^ 64 := by
    intro k hk
    rw [q1 k hk, ← hx]
    unfold fval
    unfold lv at w0 w1 w2 w3 ⊢
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · rw [w0]; omega
    · rw [w1]; omega
    · rw [w2]; omega
    · rw [w3]; omega
  generalize run (assigns (L pfx "q") (eqE pfx r) 4) σ = σ1 at hw q3
  -- 2. the bytes
  have hidx : ∀ i < 32, (eval σ1 (.const i.toUInt64)).toNat = i := by
    intro i hi; show i.toUInt64.toNat = i; simp; omega
  obtain ⟨r1, r2, r3, -⟩ := run_stores out (fun i => .const i.toUInt64) (ebE pfx) 32 σ1
    (fun i hi j hj hij => by rw [hidx i hi, hidx j hj]; exact hij)
  have hcell : ∀ i < 32, ((run (stores out (fun i => .const i.toUInt64) (ebE pfx) 32) σ1).cell out
      i).toNat = x / 2 ^ (8 * i) % 256 := by
    intro i hi
    have h := r1 i hi
    rw [hidx i hi] at h
    rw [h]
    show ((σ1.get (L pfx "q" (i / 8)) >>> (8 * (i % 8)).toUInt64) &&& 255).toNat = _
    have e : ((8 * (i % 8)).toUInt64).toNat = 8 * (i % 8) := by simp; omega
    rw [UInt64.toNat_and, toNat_shr _ _ (by rw [e]; omega), e, hw (i / 8) (by omega),
      show (UInt64.toNat 255) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      byte_of_word _ _ _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod]
  refine ⟨?_, fun i hi => ?_, fun j hj => by
      rw [r2 j (fun k hk => by rw [hidx k hk]; omega)]; unfold State.cell; rw [q3],
    fun b hb => by rw [r3 b hb, q3]⟩
  · rw [encode_spec x hxp]
    unfold KemImpl.Correct.bytesOf
    refine congrArg ByteArray.mk ?_
    apply Array.ext (by simp)
    intro i h1 _
    simp only [Array.size_ofFn] at h1
    simp only [Array.getElem_ofFn, Array.getElem_map, Array.getElem_range, Nat.zero_add]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, hcell i h1, UInt8.toNat_ofNat', Nat.mod_mod]
  · rw [Nat.zero_add, hcell i hi]
    exact Nat.mod_lt _ (by decide)

end KemImpl.Correct.X25519Proof
