import KemImpl.Correct.Sponge

/-!
# The XOF of SampleNTT computes SHAKE128

The programs `KemImpl.MLKEM.keccakTablesS`, `keccakLoopS`, `xofAbsorbS` and `xofBlockS`
(`KemImpl/MLKEM/Hash.lean`), which `genMatrixS` uses for XOF.Init, XOF.Absorb and XOF.Squeeze:

- `run_keccakTablesS`: the table `pfx ++ "K"` holds the 24 round constants;
- `run_keccakLoopS`: Keccak-f[1600] with loops computes `KemSpec.Keccak.keccakF` on the lanes in
  cells 0–24 of `S`, given that table. Each round is θ (two nested loops), ρ and π (25 blocks), χ
  (two nested loops) and ι, proved stage by stage on the lanes (`run_theta`, `run_rhoPi_lanes`,
  `run_chi_lanes`, `run_iota`) against the spec's `theta_get` … `iota_get`;
- `run_xofAbsorbS`: the lanes are `xofPre m` for the input bytes `m`, and
  `absorb_xofPre`: SHAKE128's absorbed state is `keccakF (xofPre m)`;
- `run_xofBlockS`, `run_xofBlockS_shake`: a block permutes the lanes and writes bytes
  `[168 t, 168 t + 168)` of `shake128 m n` to `outA[0 .. 168)` after `t` earlier blocks;
- `run_xofSeq`: absorbing and then `t + 1` blocks in a row;
- `genMatrix_xofNames`: the name conditions hold at the names `genMatrixS pfx` uses, for every
  `pfx`.

Names are passed as parameters (`RN`), and the name conditions on prefixed names are decidable
structures (`LoopNames`, `XofNames`).
-/

namespace KemImpl.Correct.Xof
open CT KemSpec KemSpec.Keccak
open KemImpl.MLKEM (cst addOff piDest keccakLoopS keccakTablesS xofAbsorbS xofBlockS keccakLoopVars
  xofVars extractS xorBytesS)
open KemImpl.Correct.Keccak (lanesOf lanes_ext getElem!_ofFn25 toNat_toUInt64_lt colC colD thetaL
  piSrc theta_get rho_get pi_get chi_get iota_get rounds rounds_succ keccakF_eq_rounds size_rounds
  X4_piSrc idx_lt piSrc_lt)

theorem tn (m : Nat) (h : m < 2 ^ 64) : (m.toUInt64).toNat = m := toNat_toUInt64_lt m h

theorem run_ld (x : Var) (A : Arr) (e : Exp) (σ : State) :
    run (ld x A e) σ = σ.set x (σ.cell A (eval σ e).toNat) := rfl
theorem run_st (A : Arr) (i e : Exp) (σ : State) :
    run (st A i e) σ = σ.store A (eval σ i) (eval σ e) := rfl
theorem run_asg (x : Var) (e : Exp) (σ : State) : run (x ::= e) σ = σ.set x (eval σ e) := rfl
theorem run_block_one (s : Stmt) (σ : State) : run (block [s]) σ = run s σ := rfl
theorem cell_eq_of_arr {τ σ : State} {a : Arr} (h : τ.arr a = σ.arr a) (j : Nat) :
    τ.cell a j = σ.cell a j := by unfold State.cell; rw [h]
theorem get_ctr (τ : State) (x : Var) (m : Nat) : (τ.set x (0 + m.toUInt64)).get x = m.toUInt64 := by
  rw [State.get_set_self, UInt64.zero_add]

def laneE (xe ye : Exp) : Exp := xe + ye * 5

/-! ## θ, the column parities -/

def thetaCBody (S C x t u : String) : Stmt := block <|
  [ld t S (v x)] ++
  (List.range 4).map (fun j => block [ld u S (v x + cst (5 * (j + 1))), t ::= v t ^^^ v u]) ++
  [st C (v x) (v t)]

def thetaCS (S C x t u : String) : Stmt := forR x 0 5 (thetaCBody S C x t u)

theorem step_xor (S : Arr) (x t u : Var) (k : Nat) (hxt : x ≠ t) (hxu : x ≠ u) (htu : t ≠ u)
    (τ : State) :
    (run (block [ld u S (v x + cst k), t ::= v t ^^^ v u]) τ).get t =
      τ.get t ^^^ τ.cell S (τ.get x + k.toUInt64).toNat ∧
    (run (block [ld u S (v x + cst k), t ::= v t ^^^ v u]) τ).get x = τ.get x ∧
    ∀ a, (run (block [ld u S (v x + cst k), t ::= v t ^^^ v u]) τ).arr a = τ.arr a := by
  show (run (t ::= v t ^^^ v u) (run (ld u S (v x + cst k)) τ)).get t = _ ∧
    (run (t ::= v t ^^^ v u) (run (ld u S (v x + cst k)) τ)).get x = _ ∧ _
  simp only [run_asg, run_ld, Exp.xor_def, Exp.add_def, v_def, eval, BinOp.apply, cst]
  refine ⟨?_, ?_, fun a => rfl⟩
  · rw [State.get_set_self, State.get_set_ne _ _ _ _ (Ne.symm htu), State.get_set_self]
  · rw [State.get_set_ne _ _ _ _ (Ne.symm hxt), State.get_set_ne _ _ _ _ (Ne.symm hxu)]

theorem toNat_add_lt (m k : Nat) (h : m + k < 2 ^ 64) : (m.toUInt64 + k.toUInt64).toNat = m + k := by
  rw [UInt64.toNat_add, tn m (by omega), tn k (by omega)]; exact Nat.mod_eq_of_lt h

theorem run_thetaCBody (S C x t u : String) (hxt : x ≠ t) (hxu : x ≠ u) (htu : t ≠ u)
    (τ : State) (m : Nat) (hm : m < 5) (hx : τ.get x = m.toUInt64) :
    (∀ j, (run (thetaCBody S C x t u) τ).cell C j =
      if j = m then colC (fun i => τ.cell S i) m else τ.cell C j) ∧
    (∀ a, a ≠ C → (run (thetaCBody S C x t u) τ).arr a = τ.arr a) := by
  have hb : thetaCBody S C x t u = block [ld t S (v x),
      block [ld u S (v x + cst (5 * (0 + 1))), t ::= v t ^^^ v u],
      block [ld u S (v x + cst (5 * (1 + 1))), t ::= v t ^^^ v u],
      block [ld u S (v x + cst (5 * (2 + 1))), t ::= v t ^^^ v u],
      block [ld u S (v x + cst (5 * (3 + 1))), t ::= v t ^^^ v u],
      st C (v x) (v t)] := rfl
  rw [hb, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_one]
  generalize hτ1 : run (ld t S (v x)) τ = τ1
  have h1t : τ1.get t = τ.cell S m := by
    rw [← hτ1, run_ld, State.get_set_self]; simp only [v_def, eval, hx, tn m (by omega)]
  have h1x : τ1.get x = m.toUInt64 := by rw [← hτ1, run_ld, State.get_set_ne _ _ _ _ (Ne.symm hxt), hx]
  have h1a : ∀ a, τ1.arr a = τ.arr a := fun a => by rw [← hτ1]; rfl
  obtain ⟨a2, b2, c2⟩ := step_xor S x t u (5 * (0 + 1)) hxt hxu htu τ1
  generalize run (block [ld u S (v x + cst (5 * (0 + 1))), t ::= v t ^^^ v u]) τ1 = τ2 at a2 b2 c2
  obtain ⟨a3, b3, c3⟩ := step_xor S x t u (5 * (1 + 1)) hxt hxu htu τ2
  generalize run (block [ld u S (v x + cst (5 * (1 + 1))), t ::= v t ^^^ v u]) τ2 = τ3 at a3 b3 c3
  obtain ⟨a4, b4, c4⟩ := step_xor S x t u (5 * (2 + 1)) hxt hxu htu τ3
  generalize run (block [ld u S (v x + cst (5 * (2 + 1))), t ::= v t ^^^ v u]) τ3 = τ4 at a4 b4 c4
  obtain ⟨a5, b5, c5⟩ := step_xor S x t u (5 * (3 + 1)) hxt hxu htu τ4
  generalize run (block [ld u S (v x + cst (5 * (3 + 1))), t ::= v t ^^^ v u]) τ4 = τ5 at a5 b5 c5
  have e1 : ∀ j, τ1.cell S j = τ.cell S j := cell_eq_of_arr (h1a S)
  have e2 : ∀ j, τ2.cell S j = τ.cell S j := fun j => by rw [cell_eq_of_arr (c2 S), e1]
  have e3 : ∀ j, τ3.cell S j = τ.cell S j := fun j => by rw [cell_eq_of_arr (c3 S), e2]
  have e4 : ∀ j, τ4.cell S j = τ.cell S j := fun j => by rw [cell_eq_of_arr (c4 S), e3]
  have hC : ∀ j, τ5.cell C j = τ.cell C j := fun j => by
    unfold State.cell; rw [c5, c4, c3, c2, h1a]
  have hx5 : τ5.get x = m.toUInt64 := by rw [b5, b4, b3, b2, h1x]
  have ht5 : τ5.get t = colC (fun i => τ.cell S i) m := by
    rw [a5, a4, a3, a2, h1t, b4, b3, b2, h1x, toNat_add_lt _ _ (by omega),
      toNat_add_lt _ _ (by omega), toNat_add_lt _ _ (by omega), toNat_add_lt _ _ (by omega)]
    simp only [e1, e2, e3, e4]
    rfl
  refine ⟨fun j => ?_, fun a ha => ?_⟩
  · rw [run_st, State.cell_store]
    simp only [v_def, eval, hx5, ht5, tn m (by omega)]
    by_cases hj : j = m
    · simp [hj]
    · simp [hj, hC]
  · rw [run_st, State.arr_store, ite_eq_right (Ne.symm ha), c5, c4, c3, c2, h1a]

theorem run_loop5 (x : Var) (b : Stmt) (σ : State) :
    run (forR x 0 5 b) σ = runLoop (run b) x 0 5 0 σ := rfl

theorem run_thetaC (S C x t u : String) (hCS : C ≠ S) (hxt : x ≠ t) (hxu : x ≠ u) (htu : t ≠ u)
    (σ : State) :
    (∀ i < 5, (run (thetaCS S C x t u) σ).cell C i = colC (fun j => σ.cell S j) i) ∧
    (∀ a, a ≠ C → (run (thetaCS S C x t u) σ).arr a = σ.arr a) := by
  rw [thetaCS, run_loop5]
  exact runLoop_inv0 (run (thetaCBody S C x t u)) x 0
    (fun m τ => (∀ i < m, τ.cell C i = colC (fun j => σ.cell S j) i) ∧
      (∀ a, a ≠ C → τ.arr a = σ.arr a)) 5 σ
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩ (by
      intro m hm τ ⟨hc, ha⟩
      obtain ⟨b1, b2⟩ := run_thetaCBody S C x t u hxt hxu htu _ m hm (get_ctr τ x m)
      have hS : ∀ j, (τ.set x (0 + m.toUInt64)).cell S j = σ.cell S j := fun j => by
        rw [State.cell_set]; exact cell_eq_of_arr (ha S (Ne.symm hCS)) j
      refine ⟨fun i hi => ?_, fun a h => ?_⟩
      · rw [b1 i]
        by_cases him : i = m
        · subst him; rw [ite_eq_left rfl]; simp only [hS]
        · rw [ite_eq_right him, State.cell_set]; exact hc i (by omega)
      · rw [b2 a h, State.arr_set, ha a h])

/-! ## θ, the update -/

def thetaDInner (S x y t w : String) : Stmt :=
  forR y 0 5 (block [ld w S (laneE (v x) (v y)), st S (laneE (v x) (v y)) (v w ^^^ v t)])

def thetaDBody (S C x y t u w : String) : Stmt := block [
  ld t C ((v x + 4) % 5),
  ld u C ((v x + 1) % 5),
  t ::= v t ^^^ ((v u <<< 1) ||| (v u >>> 63)),
  thetaDInner S x y t w]

def thetaDS (S C x y t u w : String) : Stmt := forR x 0 5 (thetaDBody S C x y t u w)

theorem lane_idx : ∀ m < 5, ∀ n < 5, (m.toUInt64 + n.toUInt64 * 5).toNat = m + n * 5 := by decide

theorem run_thetaDInner (S x y t w : String) (hyx : y ≠ x) (hwx : w ≠ x) (hwt : w ≠ t)
    (hyw : y ≠ w) (hyt : y ≠ t) (τ : State) (m : Nat) (hm : m < 5) (hx : τ.get x = m.toUInt64) :
    (∀ j, (run (thetaDInner S x y t w) τ).cell S j =
      if j < 25 ∧ j % 5 = m then τ.cell S j ^^^ τ.get t else τ.cell S j) ∧
    (∀ a, a ≠ S → (run (thetaDInner S x y t w) τ).arr a = τ.arr a) ∧
    (∀ z, z ≠ y → z ≠ w → (run (thetaDInner S x y t w) τ).get z = τ.get z) := by
  rw [thetaDInner, run_loop5]
  have := runLoop_inv0 (run (block [ld w S (laneE (v x) (v y)),
      st S (laneE (v x) (v y)) (v w ^^^ v t)])) y 0
    (fun n ρ => (∀ j, ρ.cell S j =
        if j % 5 = m ∧ j / 5 < n then τ.cell S j ^^^ τ.get t else τ.cell S j) ∧
      (∀ a, a ≠ S → ρ.arr a = τ.arr a) ∧ (∀ z, z ≠ y → z ≠ w → ρ.get z = τ.get z)) 5 τ
    ⟨fun j => by rw [ite_eq_right (by omega)], fun _ _ => rfl, fun _ _ _ => rfl⟩ (by
      intro n hn ρ ⟨hc, ha, hv⟩
      generalize hρ1 : ρ.set y (0 + n.toUInt64) = ρ1
      have h1y : ρ1.get y = n.toUInt64 := by rw [← hρ1, get_ctr]
      have h1v : ∀ z, z ≠ y → z ≠ w → ρ1.get z = τ.get z := fun z h1 h2 => by
        rw [← hρ1, State.get_set_ne _ _ _ _ (Ne.symm h1), hv z h1 h2]
      have h1c : ∀ j, ρ1.cell S j = ρ.cell S j := fun j => by rw [← hρ1, State.cell_set]
      have h1a : ∀ a, ρ1.arr a = ρ.arr a := fun a => by rw [← hρ1]; rfl
      have hidx : (eval ρ1 (laneE (v x) (v y))).toNat = m + n * 5 := by
        simp only [laneE, Exp.add_def, Exp.mul_def, Exp.ofNat_def, v_def, eval, BinOp.apply, h1y,
          h1v x (Ne.symm hyx) (Ne.symm hwx), hx]
        exact lane_idx m hm n hn
      rw [run_block_cons, run_block_one, run_ld, run_st]
      have hI : eval (ρ1.set w (ρ1.cell S (eval ρ1 (laneE (v x) (v y))).toNat)) (laneE (v x) (v y)) =
          eval ρ1 (laneE (v x) (v y)) :=
        eval_set_of_not_mem _ _ _ _ (by simp [laneE, Exp.vars, hwx, Ne.symm hyw])
      rw [hI]
      generalize eval ρ1 (laneE (v x) (v y)) = I at hidx ⊢
      have hV : eval (ρ1.set w (ρ1.cell S I.toNat)) (v w ^^^ v t) =
          ρ1.cell S (m + n * 5) ^^^ τ.get t := by
        simp only [Exp.xor_def, v_def, eval, BinOp.apply, State.get_set_self,
          State.get_set_ne _ _ _ _ hwt, h1v t (Ne.symm hyt) (Ne.symm hwt)]
        rw [hidx]
      rw [hV]
      refine ⟨fun j => ?_, fun a h => ?_, fun z h1 h2 => ?_⟩
      · rw [State.cell_store_self, hidx]
        by_cases hj : j = m + n * 5
        · rw [ite_eq_left hj, h1c, hc, hj,
            ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right hj, State.cell_set, h1c, hc]
          by_cases h1 : j % 5 = m ∧ j / 5 < n
          · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
          · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, by omega⟩)]
      · rw [State.arr_store, ite_eq_right (Ne.symm h), State.arr_set, h1a, ha a h]
      · rw [State.get_store, State.get_set_ne _ _ _ _ (Ne.symm h2), h1v z h1 h2])
  refine ⟨fun j => ?_, this.2.1, this.2.2⟩
  rw [this.1 j]
  by_cases h : j % 5 = m ∧ j / 5 < 5
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, by omega⟩)]

theorem rotl1 (w : UInt64) : (w <<< 1) ||| (w >>> 63) = rotl w 1 := rfl

theorem mod5_idx : ∀ m < 5, ((m.toUInt64 + 4) % 5).toNat = (m + 4) % 5 ∧
    ((m.toUInt64 + 1) % 5).toNat = (m + 1) % 5 := by decide

theorem run_thetaDBody (S C x y t u w : String) (hyx : y ≠ x) (hwx : w ≠ x) (hwt : w ≠ t)
    (hyw : y ≠ w) (hyt : y ≠ t) (hxt : x ≠ t) (hxu : x ≠ u) (htu : t ≠ u) (τ : State) (m : Nat)
    (hm : m < 5) (hx : τ.get x = m.toUInt64) :
    (∀ j, (run (thetaDBody S C x y t u w) τ).cell S j =
      if j < 25 ∧ j % 5 = m then
        τ.cell S j ^^^ (τ.cell C ((m + 4) % 5) ^^^ rotl (τ.cell C ((m + 1) % 5)) 1)
      else τ.cell S j) ∧
    (∀ a, a ≠ S → (run (thetaDBody S C x y t u w) τ).arr a = τ.arr a) := by
  rw [thetaDBody, run_block_cons, run_block_cons, run_block_cons, run_block_one, run_ld, run_ld,
    run_asg]
  have hA : (eval τ ((v x + 4) % 5)).toNat = (m + 4) % 5 := by
    simp only [v_def, eval, BinOp.apply, hx]
    exact (mod5_idx m hm).1
  rw [hA]
  generalize hτ1 : τ.set t (τ.cell C ((m + 4) % 5)) = τ1
  have h1x : τ1.get x = m.toUInt64 := by rw [← hτ1, State.get_set_ne _ _ _ _ (Ne.symm hxt), hx]
  have hB : (eval τ1 ((v x + 1) % 5)).toNat = (m + 1) % 5 := by
    simp only [v_def, eval, BinOp.apply, h1x]
    exact (mod5_idx m hm).2
  rw [hB]
  generalize hτ2 : τ1.set u (τ1.cell C ((m + 1) % 5)) = τ2
  have hD : eval τ2 (v t ^^^ ((v u <<< 1) ||| (v u >>> 63))) =
      τ.cell C ((m + 4) % 5) ^^^ rotl (τ.cell C ((m + 1) % 5)) 1 := by
    simp only [Exp.xor_def, Exp.or_def, Exp.shl_def, Exp.shr_def, Exp.ofNat_def, v_def, eval,
      BinOp.apply]
    rw [← hτ2, State.get_set_self, State.get_set_ne _ _ _ _ (Ne.symm htu), ← hτ1, State.get_set_self,
      State.cell_set, rotl1]
  rw [hD]
  generalize hτ3 : τ2.set t (τ.cell C ((m + 4) % 5) ^^^ rotl (τ.cell C ((m + 1) % 5)) 1) = τ3
  have h3x : τ3.get x = m.toUInt64 := by
    rw [← hτ3, State.get_set_ne _ _ _ _ (Ne.symm hxt), ← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hxu),
      h1x]
  have h3t : τ3.get t = τ.cell C ((m + 4) % 5) ^^^ rotl (τ.cell C ((m + 1) % 5)) 1 := by
    rw [← hτ3, State.get_set_self]
  have h3a : ∀ a, τ3.arr a = τ.arr a := fun a => by rw [← hτ3, ← hτ2, ← hτ1]; rfl
  obtain ⟨i1, i2, -⟩ := run_thetaDInner S x y t w hyx hwx hwt hyw hyt τ3 m hm h3x
  refine ⟨fun j => ?_, fun a h => ?_⟩
  · rw [i1 j, h3t, cell_eq_of_arr (h3a S)]
  · rw [i2 a h, h3a]

theorem run_thetaD (S C x y t u w : String) (hCS : C ≠ S) (hyx : y ≠ x) (hwx : w ≠ x)
    (hwt : w ≠ t) (hyw : y ≠ w) (hyt : y ≠ t) (hxt : x ≠ t) (hxu : x ≠ u) (htu : t ≠ u)
    (σ : State) (hC : ∀ i < 5, σ.cell C i = colC (fun j => σ.cell S j) i) :
    (∀ j, (run (thetaDS S C x y t u w) σ).cell S j =
      if j < 25 then thetaL (fun i => σ.cell S i) j else σ.cell S j) ∧
    (∀ a, a ≠ S → (run (thetaDS S C x y t u w) σ).arr a = σ.arr a) := by
  rw [thetaDS, run_loop5]
  have := runLoop_inv0 (run (thetaDBody S C x y t u w)) x 0
    (fun m ρ => (∀ j, ρ.cell S j =
        if j < 25 ∧ j % 5 < m then thetaL (fun i => σ.cell S i) j else σ.cell S j) ∧
      (∀ a, a ≠ S → ρ.arr a = σ.arr a)) 5 σ
    ⟨fun j => by rw [ite_eq_right (by omega)], fun _ _ => rfl⟩ (by
      intro m hm ρ ⟨hc, ha⟩
      obtain ⟨b1, b2⟩ := run_thetaDBody S C x y t u w hyx hwx hwt hyw hyt hxt hxu htu _ m hm
        (get_ctr ρ x m)
      have hCc : ∀ i < 5, (ρ.set x (0 + m.toUInt64)).cell C i = colC (fun j => σ.cell S j) i :=
        fun i hi => by rw [State.cell_set, cell_eq_of_arr (ha C hCS), hC i hi]
      refine ⟨fun j => ?_, fun a h => ?_⟩
      · rw [b1 j, State.cell_set, hc j]
        by_cases h1 : j < 25 ∧ j % 5 = m
        · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left ⟨h1.1, by omega⟩,
            hCc _ (Nat.mod_lt _ (by decide)), hCc _ (Nat.mod_lt _ (by decide))]
          simp only [thetaL, colD, h1.2]
        · rw [ite_eq_right h1]
          by_cases h2 : j < 25 ∧ j % 5 < m
          · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, by omega⟩]
          · rw [ite_eq_right h2, ite_eq_right (fun h => h1 ⟨h.1, by omega⟩)]
      · rw [b2 a h, State.arr_set, ha a h])
  refine ⟨fun j => ?_, this.2⟩
  rw [this.1 j]
  by_cases h : j < 25
  · rw [ite_eq_left ⟨h, Nat.mod_lt _ (by decide)⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h]

/-! ## ρ and π -/

def rpBody (S B t : String) (i : Nat) : Stmt :=
  block [ld t S (cst i), st B (cst (piDest i))
    ((v t <<< cst rhoOffsets[i]!) ||| (v t >>> cst ((64 - rhoOffsets[i]!) % 64)))]

def rhoPiS (S B t : String) : Stmt := block ((List.range 25).map (rpBody S B t))

set_option maxRecDepth 10000 in
theorem rho_lt : ∀ i < 25, rhoOffsets[i]! < 64 := by decide +kernel

theorem piDest_inj : ∀ i < 25, ∀ j < 25, i ≠ j → piDest i ≠ piDest j := by decide
theorem piDest_lt : ∀ i < 25, piDest i < 25 := by decide
theorem piDest_piSrc (j : Nat) (hj : j < 25) : piDest (piSrc j) = j := X4_piSrc j hj

theorem rot_eq (w : UInt64) (ro : Nat) (h : ro < 64) :
    (w <<< ro.toUInt64) ||| (w >>> ((64 - ro) % 64).toUInt64) = rotl w ro := by
  unfold rotl
  simp only [Nat.mod_eq_of_lt h]
  by_cases h0 : ro = 0
  · subst h0
    apply UInt64.toNat_inj.mp
    simp
  · rw [ite_eq_right h0, Nat.mod_eq_of_lt (by omega : 64 - ro < 64)]

theorem run_rhoPi (S B t : String) (hBS : B ≠ S) (σ : State) :
    (∀ j < 25, (run (rhoPiS S B t) σ).cell B j = rotl (σ.cell S (piSrc j)) rhoOffsets[piSrc j]!) ∧
    (∀ a, a ≠ B → (run (rhoPiS S B t) σ).arr a = σ.arr a) := by
  have key : ∀ n ≤ 25,
      (∀ i < n, (run (block ((List.range n).map (rpBody S B t))) σ).cell B (piDest i) =
        rotl (σ.cell S i) rhoOffsets[i]!) ∧
      (∀ a, a ≠ B → (run (block ((List.range n).map (rpBody S B t))) σ).arr a = σ.arr a) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [run_block_map_succ]
      generalize run (block ((List.range n).map (rpBody S B t))) σ = ρ at ih1 ih2
      have hS : ∀ j, ρ.cell S j = σ.cell S j := cell_eq_of_arr (ih2 S (Ne.symm hBS))
      rw [rpBody, run_block_cons, run_block_one, run_ld, run_st]
      have hv : eval (ρ.set t (ρ.cell S (eval ρ (cst n)).toNat))
          ((v t <<< cst rhoOffsets[n]!) ||| (v t >>> cst ((64 - rhoOffsets[n]!) % 64))) =
          rotl (σ.cell S n) rhoOffsets[n]! := by
        simp only [Exp.or_def, Exp.shl_def, Exp.shr_def, v_def, eval, BinOp.apply,
          State.get_set_self, cst]
        rw [tn n (by omega), hS, rot_eq _ _ (rho_lt n (by omega))]
      have hi : (eval (ρ.set t (ρ.cell S (eval ρ (cst n)).toNat)) (cst (piDest n))).toNat =
          piDest n := tn _ (by have := piDest_lt n (by omega); omega)
      rw [hv]
      refine ⟨fun i hi' => ?_, fun a h => ?_⟩
      · rw [State.cell_store_self, hi]
        by_cases hin : i = n
        · subst hin; rw [ite_eq_left rfl]
        · rw [ite_eq_right (piDest_inj i (by omega) n (by omega) hin), State.cell_set]
          exact ih1 i (by omega)
      · rw [State.arr_store, ite_eq_right (Ne.symm h), State.arr_set, ih2 a h]
  obtain ⟨k1, k2⟩ := key 25 (Nat.le_refl _)
  refine ⟨fun j hj => ?_, k2⟩
  have := k1 (piSrc j) (piSrc_lt j)
  rwa [piDest_piSrc j hj] at this

/-! ## χ -/

def chiBody (S B x y t u w : String) : Stmt := block [
  ld t B (laneE (v x) (v y)),
  ld u B (laneE ((v x + 1) % 5) (v y)),
  ld w B (laneE ((v x + 2) % 5) (v y)),
  st S (laneE (v x) (v y)) (v t ^^^ ((~~~v u) &&& v w))]
def chiInner (S B x y t u w : String) : Stmt := forR x 0 5 (chiBody S B x y t u w)
def chiS (S B x y t u w : String) : Stmt := forR y 0 5 (chiInner S B x y t u w)

def chiV (b : Nat → UInt64) (j : Nat) : UInt64 :=
  b j ^^^ ((~~~b (idx (j % 5 + 1) (j / 5))) &&& b (idx (j % 5 + 2) (j / 5)))

theorem chi_idx : ∀ m < 5, ∀ n < 5,
    ((m.toUInt64 + 1) % 5 + n.toUInt64 * 5).toNat = idx ((m + n * 5) % 5 + 1) ((m + n * 5) / 5) ∧
    ((m.toUInt64 + 2) % 5 + n.toUInt64 * 5).toNat = idx ((m + n * 5) % 5 + 2) ((m + n * 5) / 5) := by
  decide

theorem run_chiBody (S B x y t u w : String) (hxt : x ≠ t) (hxu : x ≠ u) (hxw : x ≠ w)
    (hyt : y ≠ t) (hyu : y ≠ u) (hyw : y ≠ w) (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (τ : State) (m n : Nat) (hm : m < 5) (hn : n < 5) (hx : τ.get x = m.toUInt64)
    (hy : τ.get y = n.toUInt64) :
    (∀ j, (run (chiBody S B x y t u w) τ).cell S j =
      if j = m + n * 5 then chiV (fun i => τ.cell B i) (m + n * 5) else τ.cell S j) ∧
    (∀ a, a ≠ S → (run (chiBody S B x y t u w) τ).arr a = τ.arr a) ∧
    (∀ z, z ≠ t → z ≠ u → z ≠ w → (run (chiBody S B x y t u w) τ).get z = τ.get z) := by
  rw [chiBody, run_block_cons, run_block_cons, run_block_cons, run_block_one, run_ld, run_ld, run_ld,
    run_st]
  have i0 : (eval τ (laneE (v x) (v y))).toNat = m + n * 5 := by
    simp only [laneE, Exp.add_def, Exp.mul_def, Exp.ofNat_def, v_def, eval, BinOp.apply, hx, hy]
    exact lane_idx m hm n hn
  rw [i0]
  generalize hτ1 : τ.set t (τ.cell B (m + n * 5)) = τ1
  have h1x : τ1.get x = m.toUInt64 := by rw [← hτ1, State.get_set_ne _ _ _ _ (Ne.symm hxt), hx]
  have h1y : τ1.get y = n.toUInt64 := by rw [← hτ1, State.get_set_ne _ _ _ _ (Ne.symm hyt), hy]
  have i1 : (eval τ1 (laneE ((v x + 1) % 5) (v y))).toNat =
      idx ((m + n * 5) % 5 + 1) ((m + n * 5) / 5) := by
    simp only [laneE, v_def, eval, BinOp.apply, h1x, h1y]
    exact (chi_idx m hm n hn).1
  rw [i1]
  generalize hτ2 : τ1.set u (τ1.cell B (idx ((m + n * 5) % 5 + 1) ((m + n * 5) / 5))) = τ2
  have h2x : τ2.get x = m.toUInt64 := by rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hxu), h1x]
  have h2y : τ2.get y = n.toUInt64 := by rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hyu), h1y]
  have i2 : (eval τ2 (laneE ((v x + 2) % 5) (v y))).toNat =
      idx ((m + n * 5) % 5 + 2) ((m + n * 5) / 5) := by
    simp only [laneE, v_def, eval, BinOp.apply, h2x, h2y]
    exact (chi_idx m hm n hn).2
  rw [i2]
  generalize hτ3 : τ2.set w (τ2.cell B (idx ((m + n * 5) % 5 + 2) ((m + n * 5) / 5))) = τ3
  have h3x : τ3.get x = m.toUInt64 := by rw [← hτ3, State.get_set_ne _ _ _ _ (Ne.symm hxw), h2x]
  have h3y : τ3.get y = n.toUInt64 := by rw [← hτ3, State.get_set_ne _ _ _ _ (Ne.symm hyw), h2y]
  have i3 : (eval τ3 (laneE (v x) (v y))).toNat = m + n * 5 := by
    simp only [laneE, Exp.add_def, Exp.mul_def, Exp.ofNat_def, v_def, eval, BinOp.apply, h3x, h3y]
    exact lane_idx m hm n hn
  have hval : eval τ3 (v t ^^^ ((~~~v u) &&& v w)) = chiV (fun i => τ.cell B i) (m + n * 5) := by
    simp only [Exp.xor_def, Exp.and_def, Exp.not_def, v_def, eval, BinOp.apply, UnOp.apply]
    rw [← hτ3, State.get_set_self, State.get_set_ne _ _ _ _ (Ne.symm huw),
      State.get_set_ne _ _ _ _ (Ne.symm htw), ← hτ2, State.get_set_self,
      State.get_set_ne _ _ _ _ (Ne.symm htu), ← hτ1, State.get_set_self]
    rfl
  have h3a : ∀ a, τ3.arr a = τ.arr a := fun a => by rw [← hτ3, ← hτ2, ← hτ1]; rfl
  rw [hval]
  refine ⟨fun j => ?_, fun a h => ?_, fun z h1 h2 h3 => ?_⟩
  · rw [State.cell_store_self, i3]
    by_cases hj : j = m + n * 5
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj, cell_eq_of_arr (h3a S)]
  · rw [State.arr_store, ite_eq_right (Ne.symm h), h3a]
  · rw [State.get_store, ← hτ3, State.get_set_ne _ _ _ _ (Ne.symm h3), ← hτ2,
      State.get_set_ne _ _ _ _ (Ne.symm h2), ← hτ1, State.get_set_ne _ _ _ _ (Ne.symm h1)]

theorem run_chiInner (S B x y t u w : String) (hBS : B ≠ S) (hxt : x ≠ t) (hxu : x ≠ u)
    (hxw : x ≠ w) (hyt : y ≠ t) (hyu : y ≠ u) (hyw : y ≠ w) (htu : t ≠ u) (htw : t ≠ w)
    (huw : u ≠ w) (hxy : x ≠ y) (τ : State) (n : Nat) (hn : n < 5) (hy : τ.get y = n.toUInt64) :
    (∀ j, (run (chiInner S B x y t u w) τ).cell S j =
      if 5 * n ≤ j ∧ j < 5 * n + 5 then chiV (fun i => τ.cell B i) j else τ.cell S j) ∧
    (∀ a, a ≠ S → (run (chiInner S B x y t u w) τ).arr a = τ.arr a) ∧
    (∀ z, z ≠ x → z ≠ t → z ≠ u → z ≠ w → (run (chiInner S B x y t u w) τ).get z = τ.get z) := by
  rw [chiInner, run_loop5]
  exact runLoop_inv0 (run (chiBody S B x y t u w)) x 0
    (fun m ρ => (∀ j, ρ.cell S j =
        if 5 * n ≤ j ∧ j < 5 * n + m then chiV (fun i => τ.cell B i) j else τ.cell S j) ∧
      (∀ a, a ≠ S → ρ.arr a = τ.arr a) ∧
      (∀ z, z ≠ x → z ≠ t → z ≠ u → z ≠ w → ρ.get z = τ.get z)) 5 τ
    ⟨fun j => by rw [ite_eq_right (by omega)], fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩ (by
      intro m hm ρ ⟨hc, ha, hv⟩
      have hy1 : (ρ.set x (0 + m.toUInt64)).get y = n.toUInt64 := by
        rw [State.get_set_ne _ _ _ _ hxy, hv y (Ne.symm hxy) hyt hyu hyw, hy]
      obtain ⟨b1, b2, b3⟩ := run_chiBody S B x y t u w hxt hxu hxw hyt hyu hyw htu htw huw _ m n hm
        hn (get_ctr ρ x m) hy1
      have hB : ∀ i, (ρ.set x (0 + m.toUInt64)).cell B i = τ.cell B i := fun i => by
        rw [State.cell_set, cell_eq_of_arr (ha B hBS)]
      refine ⟨fun j => ?_, fun a h => ?_, fun z h1 h2 h3 h4 => ?_⟩
      · rw [b1 j]
        by_cases hj : j = m + n * 5
        · rw [ite_eq_left hj, ite_eq_left (by omega), hj]
          simp only [hB]
        · rw [ite_eq_right hj, State.cell_set, hc j]
          by_cases h1 : 5 * n ≤ j ∧ j < 5 * n + m
          · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
          · rw [ite_eq_right h1, ite_eq_right (by omega)]
      · rw [b2 a h, State.arr_set, ha a h]
      · rw [b3 z h2 h3 h4, State.get_set_ne _ _ _ _ (Ne.symm h1), hv z h1 h2 h3 h4])

theorem run_chi (S B x y t u w : String) (hBS : B ≠ S) (hxt : x ≠ t) (hxu : x ≠ u)
    (hxw : x ≠ w) (hyt : y ≠ t) (hyu : y ≠ u) (hyw : y ≠ w) (htu : t ≠ u) (htw : t ≠ w)
    (huw : u ≠ w) (hxy : x ≠ y) (σ : State) :
    (∀ j, (run (chiS S B x y t u w) σ).cell S j =
      if j < 25 then chiV (fun i => σ.cell B i) j else σ.cell S j) ∧
    (∀ a, a ≠ S → (run (chiS S B x y t u w) σ).arr a = σ.arr a) := by
  rw [chiS, run_loop5]
  have := runLoop_inv0 (run (chiInner S B x y t u w)) y 0
    (fun n ρ => (∀ j, ρ.cell S j = if j < 5 * n then chiV (fun i => σ.cell B i) j else σ.cell S j) ∧
      (∀ a, a ≠ S → ρ.arr a = σ.arr a)) 5 σ
    ⟨fun j => by rw [ite_eq_right (by omega)], fun _ _ => rfl⟩ (by
      intro n hn ρ ⟨hc, ha⟩
      obtain ⟨b1, b2, -⟩ := run_chiInner S B x y t u w hBS hxt hxu hxw hyt hyu hyw htu htw huw hxy
        _ n hn (get_ctr ρ y n)
      have hB : ∀ i, (ρ.set y (0 + n.toUInt64)).cell B i = σ.cell B i := fun i => by
        rw [State.cell_set, cell_eq_of_arr (ha B hBS)]
      refine ⟨fun j => ?_, fun a h => ?_⟩
      · rw [b1 j]
        simp only [hB]
        by_cases hj : 5 * n ≤ j ∧ j < 5 * n + 5
        · rw [ite_eq_left hj, ite_eq_left (by omega)]
        · rw [ite_eq_right hj, State.cell_set, hc j]
          by_cases h1 : j < 5 * n
          · rw [ite_eq_left h1, ite_eq_left (by omega)]
          · rw [ite_eq_right h1, ite_eq_right (by omega)]
      · rw [b2 a h, State.arr_set, ha a h])
  exact this

/-! ## Write sets of the stages -/

theorem wv_thetaC (S C x t u : String) : ∀ z ∈ (thetaCS S C x t u).wv, z = x ∨ z = t ∨ z = u := by
  intro z hz
  simp [thetaCS, thetaCBody, forR, Stmt.wv, Stmt.wv_block, ld, st] at hz
  rcases hz with h | h | ⟨a, ⟨a1, -, rfl⟩, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · simp [Stmt.wv_block, Stmt.wv] at h
    rcases h with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

theorem wv_thetaD (S C x y t u w : String) :
    ∀ z ∈ (thetaDS S C x y t u w).wv, z = x ∨ z = y ∨ z = t ∨ z = u ∨ z = w := by
  intro z hz
  simp [thetaDS, thetaDBody, thetaDInner, forR, Stmt.wv, Stmt.wv_block, ld, st] at hz
  rcases hz with h | h | h | h | h | h <;> simp [h]

theorem wv_rhoPi (S B t : String) : ∀ z ∈ (rhoPiS S B t).wv, z = t := by
  intro z hz
  simp [rhoPiS, rpBody, Stmt.wv_block, ld, st] at hz
  obtain ⟨a, ⟨a1, -, rfl⟩, h⟩ := hz
  simpa [Stmt.wv_block, Stmt.wv] using h

theorem wv_chi (S B x y t u w : String) :
    ∀ z ∈ (chiS S B x y t u w).wv, z = x ∨ z = y ∨ z = t ∨ z = u ∨ z = w := by
  intro z hz
  simp [chiS, chiInner, chiBody, forR, Stmt.wv, Stmt.wv_block, ld, st] at hz
  rcases hz with h | h | h | h | h <;> simp [h]

/-! ## One round -/

def roundS (S C B K r x y t u w : String) : Stmt := block [
  thetaCS S C x t u, thetaDS S C x y t u w, rhoPiS S B t, chiS S B x y t u w,
  ld t K (v r), ld u S 0, st S 0 (v u ^^^ v t)]

theorem keccakLoopS_eq (pfx : String) (S : Arr) :
    keccakLoopS pfx S = forR (pfx ++ "r") 0 24 (roundS S (pfx ++ "C") (pfx ++ "B") (pfx ++ "K")
      (pfx ++ "r") (pfx ++ "x") (pfx ++ "y") (pfx ++ "t") (pfx ++ "u") (pfx ++ "w")) := rfl

/-- The names one round needs apart. -/
structure RN (S C B K r x y t u w : String) : Prop where
  cS : C ≠ S
  bS : B ≠ S
  kS : K ≠ S
  kC : K ≠ C
  kB : K ≠ B
  xt : x ≠ t
  xu : x ≠ u
  xw : x ≠ w
  xy : x ≠ y
  yt : y ≠ t
  yu : y ≠ u
  yw : y ≠ w
  tu : t ≠ u
  tw : t ≠ w
  uw : u ≠ w
  rX : r ≠ x
  rY : r ≠ y
  rT : r ≠ t
  rU : r ≠ u
  rW : r ≠ w

theorem thetaL_congr (a b : Nat → UInt64) (h : ∀ j < 25, a j = b j) (i : Nat) (hi : i < 25) :
    thetaL a i = thetaL b i := by
  have hC : ∀ x < 5, colC a x = colC b x := fun x hx => by
    simp only [colC]
    rw [h x (by omega), h (x + 5) (by omega), h (x + 10) (by omega), h (x + 15) (by omega),
      h (x + 20) (by omega)]
  simp only [thetaL, colD]
  rw [h i hi, hC _ (Nat.mod_lt _ (by decide)), hC _ (Nat.mod_lt _ (by decide))]

theorem lanes_get (σ : State) (S : Arr) (j : Nat) (hj : j < 25) : (lanesOf σ S)[j]! = σ.cell S j :=
  getElem!_ofFn25 _ j hj

theorem size_lanesOf (σ : State) (S : Arr) : (lanesOf σ S).size = 25 := by simp [lanesOf]

theorem run_theta (S C B K r x y t u w : String) (h : RN S C B K r x y t u w) (τ : State) :
    lanesOf (run (thetaDS S C x y t u w) (run (thetaCS S C x t u) τ)) S = theta (lanesOf τ S) ∧
    (∀ j, 25 ≤ j → (run (thetaDS S C x y t u w) (run (thetaCS S C x t u) τ)).cell S j = τ.cell S j) ∧
    (∀ a, a ≠ S → a ≠ C →
      (run (thetaDS S C x y t u w) (run (thetaCS S C x t u) τ)).arr a = τ.arr a) := by
  obtain ⟨c1, c2⟩ := run_thetaC S C x t u h.cS h.xt h.xu h.tu τ
  generalize run (thetaCS S C x t u) τ = τ1 at c1 c2
  have s1 : ∀ j, τ1.cell S j = τ.cell S j := cell_eq_of_arr (c2 S (Ne.symm h.cS))
  obtain ⟨d1, d2⟩ := run_thetaD S C x y t u w h.cS (Ne.symm h.xy) (Ne.symm h.xw) (Ne.symm h.tw)
    h.yw h.yt h.xt h.xu h.tu τ1 (fun i hi => by rw [c1 i hi]; simp only [s1])
  generalize run (thetaDS S C x y t u w) τ1 = τ2 at d1 d2
  refine ⟨?_, fun j hj => ?_, fun a h1 h2 => ?_⟩
  · apply lanes_ext _ _ (size_lanesOf _ _) (by simp [theta])
    intro j hj
    rw [theta_get _ _ hj, lanes_get _ _ _ hj, d1 j, ite_eq_left hj]
    exact thetaL_congr _ _ (fun i hi => by rw [s1, lanes_get _ _ _ hi]) j hj
  · rw [d1 j, ite_eq_right (by omega), s1]
  · rw [d2 a h1, c2 a h2]

theorem run_rhoPi_lanes (S B t : String) (hBS : B ≠ S) (τ : State) :
    lanesOf (run (rhoPiS S B t) τ) B = pi (rho (lanesOf τ S)) := by
  obtain ⟨p1, -⟩ := run_rhoPi S B t hBS τ
  apply lanes_ext _ _ (size_lanesOf _ _) (by simp [pi])
  intro j hj
  rw [pi_get _ _ hj, rho_get _ _ (piSrc_lt j), lanes_get _ _ _ hj, lanes_get _ _ _ (piSrc_lt j),
    p1 j hj]

theorem run_chi_lanes (S B x y t u w : String) (hBS : B ≠ S) (hxt : x ≠ t) (hxu : x ≠ u)
    (hxw : x ≠ w) (hyt : y ≠ t) (hyu : y ≠ u) (hyw : y ≠ w) (htu : t ≠ u) (htw : t ≠ w)
    (huw : u ≠ w) (hxy : x ≠ y) (τ : State) :
    lanesOf (run (chiS S B x y t u w) τ) S = chi (lanesOf τ B) := by
  obtain ⟨x1, -⟩ := run_chi S B x y t u w hBS hxt hxu hxw hyt hyu hyw htu htw huw hxy τ
  apply lanes_ext _ _ (size_lanesOf _ _) (by simp [chi])
  intro j hj
  rw [chi_get _ _ hj, lanes_get _ _ _ hj, lanes_get _ _ _ hj, lanes_get _ _ _ (idx_lt _ _),
    lanes_get _ _ _ (idx_lt _ _), x1 j, ite_eq_left hj]
  rfl

theorem run_iota (S K r t u : String) (htu : t ≠ u) (τ : State) (m : Nat) (hm : m < 24)
    (hr : τ.get r = m.toUInt64) (hK : τ.cell K m = roundConstant m) :
    lanesOf (run (st S 0 (v u ^^^ v t)) (run (ld u S 0) (run (ld t K (v r)) τ))) S =
      iota m (lanesOf τ S) ∧
    (∀ j, j ≠ 0 → (run (st S 0 (v u ^^^ v t)) (run (ld u S 0) (run (ld t K (v r)) τ))).cell S j =
      τ.cell S j) ∧
    (∀ a, a ≠ S → (run (st S 0 (v u ^^^ v t)) (run (ld u S 0) (run (ld t K (v r)) τ))).arr a =
      τ.arr a) := by
  rw [run_ld, run_ld, run_st]
  have i1 : (eval τ (v r)).toNat = m := by
    simp only [v_def, eval, hr]; exact tn m (by omega)
  rw [i1, hK]
  generalize hτ5 : τ.set t (roundConstant m) = τ5
  have i2 : (eval τ5 (0 : Exp)).toNat = 0 := rfl
  rw [i2]
  have i3 : eval (τ5.set u (τ5.cell S 0)) (v u ^^^ v t) = τ.cell S 0 ^^^ roundConstant m := by
    simp only [Exp.xor_def, v_def, eval, BinOp.apply]
    rw [State.get_set_self, State.get_set_ne _ _ _ _ (Ne.symm htu), ← hτ5, State.get_set_self,
      State.cell_set]
  rw [i3]
  have i4 : (eval (τ5.set u (τ5.cell S 0)) (0 : Exp)).toNat = 0 := rfl
  have c5 : ∀ j, (τ5.set u (τ5.cell S 0)).cell S j = τ.cell S j := fun j => by
    rw [← hτ5, State.cell_set, State.cell_set]
  have a5 : ∀ a, (τ5.set u (τ5.cell S 0)).arr a = τ.arr a := fun a => by
    rw [← hτ5, State.arr_set, State.arr_set]
  refine ⟨?_, fun j hj => ?_, fun a h1 => ?_⟩
  · apply lanes_ext _ _ (size_lanesOf _ _) (by simp [iota, size_lanesOf])
    intro j hj
    rw [iota_get _ _ (size_lanesOf _ _) j hj, lanes_get _ _ _ hj, State.cell_store_self, i4]
    by_cases h0 : j = 0
    · subst h0
      rw [ite_eq_left rfl, ite_eq_left rfl, lanes_get _ _ _ (by decide)]
    · rw [ite_eq_right h0, ite_eq_right h0, c5, lanes_get _ _ _ hj]
  · rw [State.cell_store_self, i4, ite_eq_right hj, c5]
  · rw [State.arr_store, ite_eq_right (Ne.symm h1), a5]

theorem wv_stages (S C B x y t u w : String) (z : String)
    (hz : z ∈ (thetaCS S C x t u).wv ∨ z ∈ (thetaDS S C x y t u w).wv ∨ z ∈ (rhoPiS S B t).wv ∨
      z ∈ (chiS S B x y t u w).wv) :
    z = x ∨ z = y ∨ z = t ∨ z = u ∨ z = w := by
  rcases hz with h | h | h | h
  · rcases wv_thetaC S C x t u z h with e | e | e <;> simp [e]
  · exact wv_thetaD S C x y t u w z h
  · simp [wv_rhoPi S B t z h]
  · exact wv_chi S B x y t u w z h

theorem run_roundS (S C B K r x y t u w : String) (h : RN S C B K r x y t u w) (τ : State) (m : Nat)
    (hr : τ.get r = m.toUInt64) (hm : m < 24) (hK : τ.cell K m = roundConstant m) :
    lanesOf (run (roundS S C B K r x y t u w) τ) S =
      iota m (chi (pi (rho (theta (lanesOf τ S))))) ∧
    (∀ j, 25 ≤ j → (run (roundS S C B K r x y t u w) τ).cell S j = τ.cell S j) ∧
    (∀ a, a ≠ S → a ≠ C → a ≠ B → (run (roundS S C B K r x y t u w) τ).arr a = τ.arr a) := by
  have hrz : ∀ z, z = x ∨ z = y ∨ z = t ∨ z = u ∨ z = w → r ≠ z := by
    intro z hz
    rcases hz with e | e | e | e | e <;> rw [e]
    · exact h.rX
    · exact h.rY
    · exact h.rT
    · exact h.rU
    · exact h.rW
  rw [roundS, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_one]
  obtain ⟨t1, t2, t3⟩ := run_theta S C B K r x y t u w h τ
  have r2 : (run (thetaDS S C x y t u w) (run (thetaCS S C x t u) τ)).get r = m.toUInt64 := by
    rw [run_get_of_not_mem _ _ (fun hz => hrz r (wv_stages S C B x y t u w r (Or.inr (Or.inl hz))) rfl),
      run_get_of_not_mem _ _ (fun hz => hrz r (wv_stages S C B x y t u w r (Or.inl hz)) rfl), hr]
  generalize run (thetaDS S C x y t u w) (run (thetaCS S C x t u) τ) = τ2 at t1 t2 t3 r2
  have L3 := run_rhoPi_lanes S B t h.bS τ2
  have a3 := (run_rhoPi S B t h.bS τ2).2
  have r3 : (run (rhoPiS S B t) τ2).get r = m.toUInt64 := by
    rw [run_get_of_not_mem _ _ (fun hz => hrz r (wv_stages S C B x y t u w r
      (Or.inr (Or.inr (Or.inl hz)))) rfl), r2]
  generalize run (rhoPiS S B t) τ2 = τ3 at L3 a3 r3
  have L4 := run_chi_lanes S B x y t u w h.bS h.xt h.xu h.xw h.yt h.yu h.yw h.tu h.tw h.uw h.xy τ3
  have c4 := (run_chi S B x y t u w h.bS h.xt h.xu h.xw h.yt h.yu h.yw h.tu h.tw h.uw h.xy τ3).1
  have a4 := (run_chi S B x y t u w h.bS h.xt h.xu h.xw h.yt h.yu h.yw h.tu h.tw h.uw h.xy τ3).2
  have r4 : (run (chiS S B x y t u w) τ3).get r = m.toUInt64 := by
    rw [run_get_of_not_mem _ _ (fun hz => hrz r (wv_stages S C B x y t u w r
      (Or.inr (Or.inr (Or.inr hz)))) rfl), r3]
  generalize run (chiS S B x y t u w) τ3 = τ4 at L4 c4 a4 r4
  have s3 : ∀ j, τ3.cell S j = τ2.cell S j := cell_eq_of_arr (a3 S (Ne.symm h.bS))
  have aa : ∀ a, a ≠ S → a ≠ C → a ≠ B → τ4.arr a = τ.arr a := fun a h1 h2 h3 => by
    rw [a4 a h1, a3 a h3, t3 a h1 h2]
  have k4 : τ4.cell K m = roundConstant m := by
    rw [cell_eq_of_arr (aa K h.kS h.kC h.kB), hK]
  obtain ⟨i1, i2, i3⟩ := run_iota S K r t u h.tu τ4 m hm r4 k4
  refine ⟨by rw [i1, L4, L3, t1], fun j hj => ?_, fun a h1 h2 h3 => ?_⟩
  · rw [i2 j (by omega), c4 j, ite_eq_right (by omega), s3, t2 j hj]
  · rw [i3 a h1, aa a h1 h2 h3]

/-! ## The permutation -/

theorem run_loop24 (x : Var) (b : Stmt) (σ : State) :
    run (forR x 0 24 b) σ = runLoop (run b) x 0 24 0 σ := rfl

theorem lanesOf_set (σ : State) (x : Var) (w : Word) (S : Arr) :
    lanesOf (σ.set x w) S = lanesOf σ S := rfl

theorem run_loopG (S C B K r x y t u w : String) (h : RN S C B K r x y t u w) (σ : State)
    (hK : ∀ i < 24, σ.cell K i = roundConstant i) :
    lanesOf (run (forR r 0 24 (roundS S C B K r x y t u w)) σ) S = keccakF (lanesOf σ S) ∧
    (∀ j, 25 ≤ j → (run (forR r 0 24 (roundS S C B K r x y t u w)) σ).cell S j = σ.cell S j) ∧
    (∀ a, a ≠ S → a ≠ C → a ≠ B →
      (run (forR r 0 24 (roundS S C B K r x y t u w)) σ).arr a = σ.arr a) := by
  rw [run_loop24]
  have := runLoop_inv0 (run (roundS S C B K r x y t u w)) r 0
    (fun m ρ => lanesOf ρ S = rounds m (lanesOf σ S) ∧ (∀ j, 25 ≤ j → ρ.cell S j = σ.cell S j) ∧
      (∀ a, a ≠ S → a ≠ C → a ≠ B → ρ.arr a = σ.arr a)) 24 σ
    ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ (by
      intro m hm ρ ⟨hl, hc, ha⟩
      obtain ⟨b1, b2, b3⟩ := run_roundS S C B K r x y t u w h (ρ.set r (0 + m.toUInt64)) m
        (get_ctr ρ r m) hm (by rw [State.cell_set, cell_eq_of_arr (ha K h.kS h.kC h.kB), hK m hm])
      refine ⟨?_, fun j hj => ?_, fun a h1 h2 h3 => ?_⟩
      · rw [b1, rounds_succ, lanesOf_set, hl]
      · rw [b2 j hj, State.cell_set, hc j hj]
      · rw [b3 a h1 h2 h3, State.arr_set, ha a h1 h2 h3])
  obtain ⟨l1, l2, l3⟩ := this
  exact ⟨by rw [l1, keccakF_eq_rounds], l2, l3⟩

theorem wv_roundS (S C B K r x y t u w : String) :
    ∀ z ∈ (roundS S C B K r x y t u w).wv, z = x ∨ z = y ∨ z = t ∨ z = u ∨ z = w := by
  intro z hz
  simp only [roundS, Stmt.wv_block, List.flatMap_cons, List.flatMap_nil, List.mem_append, ld, st,
    Stmt.wv, List.mem_singleton, List.append_nil] at hz
  rcases hz with h | h | h | h | h | h
  · exact wv_stages S C B x y t u w z (Or.inl h)
  · exact wv_stages S C B x y t u w z (Or.inr (Or.inl h))
  · exact wv_stages S C B x y t u w z (Or.inr (Or.inr (Or.inl h)))
  · exact wv_stages S C B x y t u w z (Or.inr (Or.inr (Or.inr h)))
  · simp [h]
  · simp [h]

/-- The names `keccakLoopS pfx S` needs apart: its arrays from the state. -/
structure LoopNames (pfx : String) (S : Arr) : Prop where
  cS : pfx ++ "C" ≠ S
  bS : pfx ++ "B" ≠ S
  kS : pfx ++ "K" ≠ S

theorem rn_of {pfx : String} {S : Arr} (h : LoopNames pfx S) :
    RN S (pfx ++ "C") (pfx ++ "B") (pfx ++ "K") (pfx ++ "r") (pfx ++ "x") (pfx ++ "y") (pfx ++ "t")
      (pfx ++ "u") (pfx ++ "w") :=
  ⟨h.cS, h.bS, h.kS, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Keccak-f[1600] with loops: the lanes in cells 0–24 of `S` become the spec's permutation of
the lanes there before, provided the round-constant table holds the round constants. -/
theorem run_keccakLoopS (pfx : String) (S : Arr) (hn : LoopNames pfx S) (σ : State)
    (hK : ∀ r < 24, σ.cell (pfx ++ "K") r = roundConstant r) :
    lanesOf (run (keccakLoopS pfx S) σ) S = keccakF (lanesOf σ S) ∧
    (∀ j, 25 ≤ j → (run (keccakLoopS pfx S) σ).cell S j = σ.cell S j) ∧
    (∀ a, a ≠ S → a ≠ pfx ++ "C" → a ≠ pfx ++ "B" → (run (keccakLoopS pfx S) σ).arr a = σ.arr a) ∧
    (∀ y, y ∉ keccakLoopVars pfx → (run (keccakLoopS pfx S) σ).get y = σ.get y) := by
  rw [keccakLoopS_eq]
  obtain ⟨l1, l2, l3⟩ := run_loopG _ _ _ _ _ _ _ _ _ _ (rn_of hn) σ hK
  refine ⟨l1, l2, l3, fun y hy => run_get_of_not_mem _ _ (fun hz => hy ?_) σ⟩
  simp only [forR, Stmt.wv, List.mem_cons] at hz
  rcases hz with e | hz
  · simp [keccakLoopVars, e]
  · rcases wv_roundS _ _ _ _ _ _ _ _ _ _ y hz with e | e | e | e | e <;> simp [keccakLoopVars, e]

/-! ## The round-constant table -/

theorem keccakTablesS_eq (pfx : String) :
    keccakTablesS pfx = stores (pfx ++ "K") (fun r => cst r)
      (fun r => .const (roundConstant r)) 24 := rfl

theorem run_keccakTablesS (pfx : String) (σ : State) :
    (∀ r < 24, (run (keccakTablesS pfx) σ).cell (pfx ++ "K") r = roundConstant r) ∧
    (∀ j, 24 ≤ j → (run (keccakTablesS pfx) σ).cell (pfx ++ "K") j = σ.cell (pfx ++ "K") j) ∧
    (∀ a, a ≠ pfx ++ "K" → (run (keccakTablesS pfx) σ).arr a = σ.arr a) ∧
    (∀ y, (run (keccakTablesS pfx) σ).get y = σ.get y) := by
  rw [keccakTablesS_eq]
  obtain ⟨t1, t2, t3, t4⟩ := run_stores (pfx ++ "K") (fun r => cst r)
    (fun r => .const (roundConstant r)) 24 σ (fun i hi j hj hij => by
      simp only [cst, eval]; rw [tn i (by omega), tn j (by omega)]; exact hij)
  refine ⟨fun r hr => ?_, fun j hj => ?_, t3, t4⟩
  · have := t1 r hr
    simp only [cst, eval] at this
    rwa [tn r (by omega)] at this
  · exact t2 j (fun k hk => by simp only [cst, eval]; rw [tn k (by omega)]; omega)

/-! ## XOF.Absorb -/

open KemImpl.Correct.Sponge (run_zero run_xorBytesS run_xorByte run_extractS xorPrefix padByte
  lastBlock stepX absorb_eq absorbA absorbA_succ xorPrefix_congr squeeze_eq sqOut iterF byteAt
  keccakF_iterF bget! eval_cst)

/-- The state after XOF.Init and XOF.Absorb of `m` (fewer than 168 bytes) and the SHAKE128
padding, before the permutation: the one padded block XORed into the zero state. -/
def xofPre (m : Bytes) : Lanes :=
  xorPrefix (Array.replicate 25 0) (fun i => padByte 168 0x1F m i) 168

/-- SHAKE128's absorbed state for a message of fewer than 168 bytes. -/
theorem absorb_xofPre (m : Bytes) (hm : m.size < 168) :
    absorb 168 0x1F m = keccakF (xofPre m) := by
  rw [absorb_eq 168 0x1F m (by decide), Nat.div_eq_of_lt hm, absorbA_succ]
  have h0 : absorbA 168 0x1F m 0 = Array.replicate 25 0 := rfl
  rw [h0]
  simp only [Nat.zero_mul, Nat.zero_add]
  rfl

theorem not_mem_xofVars (pfx : String) (y : Var) (hy : y ∉ xofVars pfx) :
    y ≠ pfx ++ "z" ∧ y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ y ≠ pfx ++ "l" ∧
      y ∉ keccakLoopVars (pfx ++ "f") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e; apply hy; simp [xofVars, e]
  · intro e; apply hy; simp [xofVars, e]
  · intro e; apply hy; simp [xofVars, e]
  · intro e; apply hy; simp [xofVars, e]
  · intro e; apply hy; simp only [xofVars, List.mem_append]; exact Or.inr e

theorem get_xorByte (pfx : String) (S : Arr) (j b : Exp) (y : Var) (hy : y ≠ pfx ++ "l")
    (σ : State) : (run (KemImpl.Keccak.xorByte pfx S j b) σ).get y = σ.get y :=
  run_get_of_not_mem _ _ (by simp [KemImpl.Keccak.xorByte, Stmt.wv_block, Stmt.wv, ld, st]; exact hy) σ

/-- XOF.Init and XOF.Absorb of `inLen < 168` bytes with the SHAKE128 padding: the lanes are
`xofPre` of the input bytes. -/
theorem run_xofAbsorbS (pfx : String) (S inA : Arr) (inOff : Exp) (inLen : Nat) (σ : State)
    (hS : inA ≠ S)
    (hoff : ∀ y ∈ inOff.vars, y ≠ pfx ++ "z" ∧ y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ y ≠ pfx ++ "l")
    (hlen : inLen < 168) (ho : (eval σ inOff).toNat + inLen < 2 ^ 64)
    (hbytes : IsBytes σ inA (eval σ inOff).toNat inLen) :
    lanesOf (run (xofAbsorbS pfx S inA inOff inLen) σ) S =
      xofPre (bytesOf σ inA (eval σ inOff).toNat inLen) ∧
    (∀ a, a ≠ S → (run (xofAbsorbS pfx S inA inOff inLen) σ).arr a = σ.arr a) ∧
    (∀ y, y ∉ xofVars pfx → (run (xofAbsorbS pfx S inA inOff inLen) σ).get y = σ.get y) := by
  rw [xofAbsorbS, run_block_cons, run_block_cons, run_block_cons, run_block_one]
  obtain ⟨z1, z2, z3⟩ := run_zero (pfx ++ "z") S σ
  generalize run (forR (pfx ++ "z") 0 25 (st S (v (pfx ++ "z")) 0)) σ = σ1 at z1 z2 z3
  have hio : eval σ1 inOff = eval σ inOff := eval_congr _ _ _ (fun y hy => z3 y (hoff y hy).1)
  have hb1 : IsBytes σ1 inA (eval σ inOff).toNat inLen := fun i hi => by
    rw [cell_eq_of_arr (z2 inA hS)]; exact hbytes i hi
  obtain ⟨x1, -, x3⟩ := run_xorBytesS pfx S inA inOff inLen σ1 (by omega) hS
    (fun y hy => (hoff y hy).2) (by rw [hio]; exact ho) (by rw [hio]; exact hb1)
  have xv : ∀ y, y ≠ pfx ++ "j" → y ≠ pfx ++ "x" → y ≠ pfx ++ "l" →
      (run (xorBytesS pfx S inA inOff inLen) σ1).get y = σ1.get y := fun y h1 h2 h3 =>
    run_get_of_not_mem _ _ (fun h => by
      simp [xorBytesS, forR, Stmt.wv, Stmt.wv_block, KemImpl.Keccak.xorByte, ld, st] at h
      rcases h with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h) σ1
  generalize run (xorBytesS pfx S inA inOff inLen) σ1 = σ2 at x1 x3 xv
  obtain ⟨y1, -, y3⟩ := run_xorByte pfx S (cst inLen) (0x1F : Exp) σ2 0x1F
    (by rw [eval_cst _ _ (by omega)]; omega) rfl (by simp [Exp.vars, cst]) (by simp [Exp.vars])
  have yv := fun y hy => get_xorByte pfx S (cst inLen) 0x1F y hy σ2
  generalize run (KemImpl.Keccak.xorByte pfx S (cst inLen) 0x1F) σ2 = σ3 at y1 y3 yv
  have h167 : (eval σ3 (167 : Exp)).toNat = 167 := rfl
  obtain ⟨w1, -, w3⟩ := run_xorByte pfx S (167 : Exp) (0x80 : Exp) σ3 0x80
    (by rw [h167]; decide) rfl (by simp [Exp.vars]) (by simp [Exp.vars])
  refine ⟨?_, fun a ha => ?_, fun y hy => ?_⟩
  · rw [w1, y1, x1, z1, eval_cst _ _ (by omega), hio, h167]
    have hM : (bytesOf σ inA (eval σ inOff).toNat inLen).size = inLen := size_bytesOf _ _ _ _
    have hlb := lastBlock (Array.replicate 25 0) 168 0x1F (bytesOf σ inA (eval σ inOff).toNat inLen)
      (by simp) (by decide) (by decide) (by decide)
    rw [hM, Nat.div_eq_of_lt hlen, Nat.mod_eq_of_lt hlen] at hlb
    simp only [Nat.zero_mul, Nat.zero_add] at hlb
    rw [xofPre, hlb, xorPrefix_congr _ (fun i => (bytesOf σ inA (eval σ inOff).toNat inLen)[i]!)
      (fun i => (σ1.cell inA ((eval σ inOff).toNat + i)).toUInt8)
      inLen (fun i hi => by rw [bytesOf_get _ _ _ _ _ hi, cell_eq_of_arr (z2 inA hS)])]
  · rw [w3 a ha, y3 a ha, x3 a ha, z2 a ha]
  · obtain ⟨hz, hj, hx, hl, -⟩ := not_mem_xofVars pfx y hy
    rw [get_xorByte _ _ _ _ _ hl, yv y hl, xv y hj hx hl, z3 y hz]

/-! ## One block of XOF.Squeeze -/

/-- The names `xofAbsorbS pfx S inA` and `xofBlockS pfx S outA` need apart. -/
structure XofNames (pfx : String) (S inA outA : Arr) : Prop where
  loop : LoopNames (pfx ++ "f") S
  iS : inA ≠ S
  oS : outA ≠ S
  oC : outA ≠ pfx ++ "f" ++ "C"
  oB : outA ≠ pfx ++ "f" ++ "B"
  oK : outA ≠ pfx ++ "f" ++ "K"

/-- One `xofBlockS`: the lanes are permuted, and the first 168 bytes of the permuted state go to
`outA[0 .. 168)`. -/
theorem run_xofBlockS (pfx : String) (S inA outA : Arr) (hn : XofNames pfx S inA outA) (σ : State)
    (hK : ∀ r < 24, σ.cell (pfx ++ "f" ++ "K") r = roundConstant r) :
    lanesOf (run (xofBlockS pfx S outA) σ) S = keccakF (lanesOf σ S) ∧
    (∀ i < 168, (run (xofBlockS pfx S outA) σ).cell outA i =
      (byteAt (keccakF (lanesOf σ S)) i).toUInt64) ∧
    (∀ c, 168 ≤ c → (run (xofBlockS pfx S outA) σ).cell outA c = σ.cell outA c) ∧
    (∀ j, 25 ≤ j → (run (xofBlockS pfx S outA) σ).cell S j = σ.cell S j) ∧
    (∀ a, a ≠ S → a ≠ outA → a ≠ pfx ++ "f" ++ "C" → a ≠ pfx ++ "f" ++ "B" →
      (run (xofBlockS pfx S outA) σ).arr a = σ.arr a) ∧
    (∀ y, y ∉ xofVars pfx → (run (xofBlockS pfx S outA) σ).get y = σ.get y) := by
  rw [xofBlockS, run_block_cons, run_block_one]
  obtain ⟨k1, k2, k3, k4⟩ := run_keccakLoopS (pfx ++ "f") S hn.loop σ hK
  generalize run (keccakLoopS (pfx ++ "f") S) σ = τ at k1 k2 k3 k4
  have h0 : (eval τ (0 : Exp)).toNat = 0 := rfl
  obtain ⟨e1, e2, e3⟩ := run_extractS pfx S outA 0 168 τ (by decide) hn.oS
    (fun y hy => by simp [Exp.vars] at hy) (by rw [h0]; decide)
  rw [h0] at e1 e2
  have ev : ∀ y, y ≠ pfx ++ "j" → y ≠ pfx ++ "l" →
      (run (extractS pfx S outA 0 168) τ).get y = τ.get y := fun y h1 h2 =>
    run_get_of_not_mem _ _ (fun h => by
      simp [extractS, forR, Stmt.wv, Stmt.wv_block, ld, st] at h
      rcases h with h | h
      · exact h1 h
      · exact h2 h) τ
  refine ⟨?_, fun i hi => ?_, fun c hc => ?_, fun j hj => ?_, fun a h1 h2 h3 h4 => ?_,
    fun y hy => ?_⟩
  · unfold lanesOf State.cell; rw [e3 S (Ne.symm hn.oS)]; exact k1
  · rw [← k1]; have := e1 i hi; rwa [Nat.zero_add] at this
  · rw [e2 c (Or.inr (by omega)), cell_eq_of_arr (k3 outA hn.oS hn.oC hn.oB)]
  · rw [cell_eq_of_arr (e3 S (Ne.symm hn.oS)), k2 j hj]
  · rw [e3 a h2, k3 a h1 h3 h4]
  · obtain ⟨-, hj, -, hl, hk⟩ := not_mem_xofVars pfx y hy
    rw [ev y hj hl, k4 y hk]

/-! ## SHAKE128 -/

/-- Byte `168 t + i` of SHAKE128 is byte `i` of the state after `t + 1` permutations of
`xofPre`. -/
theorem shake128_get (m : Bytes) (hm : m.size < 168) (n t i : Nat) (hi : i < 168)
    (hn : 168 * t + i < n) :
    (shake128 m n)[168 * t + i]! = byteAt (iterF (t + 1) (xofPre m)) i := by
  have hs : shake128 m n = sqOut 168 (absorb 168 0x1F m) n := squeeze_eq 168 _ n (by decide)
  rw [hs, absorb_xofPre m hm, bget!]
  simp only [sqOut]
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]
  have h1 : (168 * t + i) / 168 = t := by omega
  have h2 : (168 * t + i) % 168 = i := by omega
  simp only [h1, h2]
  rfl

/-- After `t` blocks the lanes are `iterF t (xofPre m)`; the next `xofBlockS` writes bytes
`[168 t, 168 t + 168)` of SHAKE128 of `m` to `outA[0 .. 168)`. -/
theorem run_xofBlockS_shake (pfx : String) (S inA outA : Arr) (hn : XofNames pfx S inA outA)
    (σ : State) (hK : ∀ r < 24, σ.cell (pfx ++ "f" ++ "K") r = roundConstant r)
    (m : Bytes) (hm : m.size < 168) (t : Nat) (hS : lanesOf σ S = iterF t (xofPre m)) :
    lanesOf (run (xofBlockS pfx S outA) σ) S = iterF (t + 1) (xofPre m) ∧
    ∀ n, 168 * (t + 1) ≤ n → ∀ i < 168,
      (run (xofBlockS pfx S outA) σ).cell outA i = ((shake128 m n)[168 * t + i]!).toUInt64 := by
  obtain ⟨b1, b2, -⟩ := run_xofBlockS pfx S inA outA hn σ hK
  rw [hS, keccakF_iterF] at b1 b2
  refine ⟨b1, fun n hn i hi => ?_⟩
  rw [b2 i hi, shake128_get m hm n t i hi (by omega)]

/-- XOF.Init and XOF.Absorb, then `t + 1` blocks of XOF.Squeeze in a row: the lanes are the
absorbed state permuted `t` more times, and `outA[0 .. 168)` holds bytes `[168 t, 168 t + 168)` of
SHAKE128 of the input, for any output length `n ≥ 168 (t + 1)`. -/
theorem run_xofSeq (pfx : String) (S inA outA : Arr) (inOff : Exp) (inLen : Nat) (σ : State)
    (hn : XofNames pfx S inA outA)
    (hoff : ∀ y ∈ inOff.vars, y ≠ pfx ++ "z" ∧ y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ y ≠ pfx ++ "l")
    (hlen : inLen < 168) (ho : (eval σ inOff).toNat + inLen < 2 ^ 64)
    (hbytes : IsBytes σ inA (eval σ inOff).toNat inLen)
    (hK : ∀ r < 24, σ.cell (pfx ++ "f" ++ "K") r = roundConstant r) (t : Nat) :
    lanesOf (run (block (xofAbsorbS pfx S inA inOff inLen ::
        List.replicate (t + 1) (xofBlockS pfx S outA))) σ) S =
      iterF (t + 1) (xofPre (bytesOf σ inA (eval σ inOff).toNat inLen)) ∧
    ∀ n, 168 * (t + 1) ≤ n → ∀ i < 168,
      (run (block (xofAbsorbS pfx S inA inOff inLen ::
        List.replicate (t + 1) (xofBlockS pfx S outA))) σ).cell outA i =
        ((shake128 (bytesOf σ inA (eval σ inOff).toNat inLen) n)[168 * t + i]!).toUInt64 := by
  rw [run_block_cons]
  obtain ⟨a1, a2, -⟩ := run_xofAbsorbS pfx S inA inOff inLen σ hn.iS hoff hlen ho hbytes
  have hM : (bytesOf σ inA (eval σ inOff).toNat inLen).size < 168 := by
    rw [size_bytesOf]; exact hlen
  generalize bytesOf σ inA (eval σ inOff).toNat inLen = M at a1 hM ⊢
  generalize run (xofAbsorbS pfx S inA inOff inLen) σ = ρ at a1 a2
  have hKC : pfx ++ "f" ++ "K" ≠ pfx ++ "f" ++ "C" := by simp
  have hKB : pfx ++ "f" ++ "K" ≠ pfx ++ "f" ++ "B" := by simp
  have claim : ∀ k, lanesOf (run (block (List.replicate k (xofBlockS pfx S outA))) ρ) S =
      iterF k (xofPre M) ∧ ∀ r < 24,
        (run (block (List.replicate k (xofBlockS pfx S outA))) ρ).cell (pfx ++ "f" ++ "K") r =
          roundConstant r := by
    intro k
    induction k with
    | zero =>
      refine ⟨a1, fun r hr => ?_⟩
      show ρ.cell _ r = _
      rw [cell_eq_of_arr (a2 _ hn.loop.kS), hK r hr]
    | succ k ih =>
      rw [List.replicate_succ', run_block_append, run_block_one]
      obtain ⟨b1, -, -, -, b5, -⟩ := run_xofBlockS pfx S inA outA hn _ ih.2
      refine ⟨by rw [b1, ih.1, keccakF_iterF], fun r hr => ?_⟩
      rw [cell_eq_of_arr (b5 _ hn.loop.kS (Ne.symm hn.oK) hKC hKB), ih.2 r hr]
  rw [List.replicate_succ', run_block_append, run_block_one]
  obtain ⟨c1, c2⟩ := run_xofBlockS_shake pfx S inA outA hn _ (claim t).2 M hM t (claim t).1
  exact ⟨c1, c2⟩

/-! ## The names at `genMatrixS` -/

/-- `genMatrixS pfx` absorbs from `pfx ++ "B"` and squeezes to `pfx ++ "C"` with prefix
`pfx ++ "h"` and state `pfx ++ "S"`: the names are apart whatever `pfx` is. -/
theorem genMatrix_xofNames (pfx : String) :
    XofNames (pfx ++ "h") (pfx ++ "S") (pfx ++ "B") (pfx ++ "C") := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [String.append_assoc, ne_eq, String.append_right_inj]; decide)

/-! The prefixes of `genMatrixS` in ML-KEM (`keyGenS`/`encapsS`/`decapsS` with prefix `"M"`) and
X-Wing (`"Mk"`, `"Me"`, `"Md"`). -/
example : XofNames ("MKa" ++ "h") ("MKa" ++ "S") ("MKa" ++ "B") ("MKa" ++ "C") := by names_ok
example : XofNames ("MEa" ++ "h") ("MEa" ++ "S") ("MEa" ++ "B") ("MEa" ++ "C") := by names_ok
example : XofNames ("MkKa" ++ "h") ("MkKa" ++ "S") ("MkKa" ++ "B") ("MkKa" ++ "C") := by names_ok
example : XofNames ("MeEa" ++ "h") ("MeEa" ++ "S") ("MeEa" ++ "B") ("MeEa" ++ "C") := by names_ok
example : XofNames ("MdEa" ++ "h") ("MdEa" ++ "S") ("MdEa" ++ "B") ("MdEa" ++ "C") := by names_ok

end KemImpl.Correct.Xof
