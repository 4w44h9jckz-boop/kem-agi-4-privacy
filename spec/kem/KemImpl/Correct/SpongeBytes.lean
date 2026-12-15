import KemImpl.Correct.SpongeSpec
import KemImpl.Correct.Keccak
import KemImpl.MLKEM.Hash

/-!
# The sponge's byte loops in the language

The pieces of `KemImpl.MLKEM.spongeS` that move bytes between the state and an array:
`run_xorByte` (one byte XORed into the state), `run_xorBytesS` (`n` bytes from an array XORed
into the state, `xorPrefix`) and `run_extractS` (`n` bytes of the state written to an array,
`byteAt`). `eval_ltBit` and `eval_eqBit` give the branch conditions' values without
`bv_decide`.
-/

namespace KemImpl.Correct.Sponge
open CT KemSpec KemSpec.Keccak
open KemImpl.Correct.Keccak (lanesOf lanes_ext toNat_toUInt64_lt)

theorem shr3 (x : UInt64) : (x >>> 3).toNat = x.toNat / 8 := by
  rw [UInt64.toNat_shiftRight]
  show x.toNat >>> 3 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem shamt (x : UInt64) (h : x.toNat < 200) :
    (x &&& 7) <<< 3 = (8 * (x.toNat % 8)).toUInt64 := by
  have hx : x = x.toNat.toUInt64 := by simp
  generalize x.toNat = n at h hx
  subst hx
  have : ∀ n : Nat, n < 200 → ((n.toUInt64 &&& 7) <<< 3 : UInt64) = (8 * (n % 8)).toUInt64 := by
    decide +kernel
  exact this n h

/-- `xorByte pfx S j byte`: byte `(eval j)` of the state gets the byte `byte` XORed in. -/
theorem run_xorByte (pfx : String) (S : Arr) (j byte : Exp) (σ : State) (b : UInt8)
    (hj : (eval σ j).toNat < 200) (hb : eval σ byte = b.toUInt64)
    (hlj : pfx ++ "l" ∉ j.vars) (hlb : pfx ++ "l" ∉ byte.vars) :
    lanesOf (run (KemImpl.Keccak.xorByte pfx S j byte) σ) S =
      stepX (lanesOf σ S) b (eval σ j).toNat ∧
    (∀ c, 25 ≤ c → (run (KemImpl.Keccak.xorByte pfx S j byte) σ).cell S c = σ.cell S c) ∧
    (∀ a, a ≠ S → (run (KemImpl.Keccak.xorByte pfx S j byte) σ).arr a = σ.arr a) := by
  have hrun : run (KemImpl.Keccak.xorByte pfx S j byte) σ =
      (σ.set (pfx ++ "l") (σ.cell S (eval σ j >>> 3).toNat)).store S
        (eval σ j >>> 3)
        (σ.cell S (eval σ j >>> 3).toNat ^^^ (eval σ byte <<< ((eval σ j &&& 7) <<< 3))) := by
    simp only [KemImpl.Keccak.xorByte, block, run, ld, st, State.load_eq_cell]
    simp only [Exp.xor_def, Exp.shl_def, Exp.shr_def, Exp.and_def, Exp.ofNat_def, v_def, eval,
      BinOp.apply, State.get_set_self, eval_set_of_not_mem _ _ _ _ hlj,
      eval_set_of_not_mem _ _ _ _ hlb]
  rw [hrun, shr3, shamt _ hj, hb]
  have hsz : (lanesOf σ S).size = 25 := by simp [lanesOf]
  refine ⟨?_, ?_, ?_⟩
  · apply lanes_ext _ _ (by simp [lanesOf]) (by rw [size_stepX, hsz])
    intro k hk
    rw [stepX_get _ _ _ _ (by rw [hsz]; omega)]
    simp only [lanesOf, KemImpl.Correct.Keccak.getElem!_ofFn25 _ k hk,
      KemImpl.Correct.Keccak.getElem!_ofFn25 _ _ (show (eval σ j).toNat / 8 < 25 by omega),
      State.cell_store_self, shr3, State.cell_set]
  · intro c hc
    rw [State.cell_store_self, ite_eq_right (by rw [shr3]; omega)]
    rfl
  · intro a ha
    simp [State.arr_store, Ne.symm ha]
    rfl

theorem toUInt8_toUInt64 (x : UInt64) (h : x.toNat < 256) : x.toUInt8.toUInt64 = x := by
  apply UInt64.toNat_inj.mp
  simp
  omega

open KemImpl.MLKEM (xorBytesS addOff cst)

/-- `xorBytesS pfx S inA off n`: bytes `0 .. n` of the state get the bytes at
`inA[off ..]` XORed in. -/
theorem run_xorBytesS (pfx : String) (S inA : Arr) (off : Exp) (n : Nat) (σ : State)
    (hn : n ≤ 200) (hS : inA ≠ S)
    (hoff : ∀ y ∈ off.vars, y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ y ≠ pfx ++ "l")
    (ho : (eval σ off).toNat + n < 2 ^ 64)
    (hbytes : IsBytes σ inA (eval σ off).toNat n) :
    lanesOf (run (xorBytesS pfx S inA off n) σ) S =
      xorPrefix (lanesOf σ S) (fun i => (σ.cell inA ((eval σ off).toNat + i)).toUInt8) n ∧
    (∀ c, 25 ≤ c → (run (xorBytesS pfx S inA off n) σ).cell S c = σ.cell S c) ∧
    (∀ a, a ≠ S → (run (xorBytesS pfx S inA off n) σ).arr a = σ.arr a) := by
  have hn64 : n < 2 ^ 64 := by omega
  simp only [xorBytesS, forR, run_loop]
  have h0 : eval σ (0 : Exp) = 0 := rfl
  have hhi : eval σ (cst n) = n.toUInt64 := rfl
  rw [h0, hhi, iters_const n hn64]
  let P : Nat → State → Prop := fun m τ =>
    lanesOf τ S = xorPrefix (lanesOf σ S) (fun i => (σ.cell inA ((eval σ off).toNat + i)).toUInt8) m ∧
    (∀ c, 25 ≤ c → τ.cell S c = σ.cell S c) ∧ (∀ a, a ≠ S → τ.arr a = σ.arr a) ∧
    (∀ y ∈ off.vars, τ.get y = σ.get y)
  have := runLoop_inv0 (run (block [ld (pfx ++ "x") inA (addOff off (v (pfx ++ "j"))),
      KemImpl.Keccak.xorByte pfx S (v (pfx ++ "j")) (v (pfx ++ "x"))])) (pfx ++ "j") 0 P n σ
      ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (by
    intro m hm τ ⟨hl, hc, ha, hv⟩
    have hjx : pfx ++ "j" ≠ pfx ++ "x" := by simp
    have hjl : pfx ++ "j" ≠ pfx ++ "l" := by simp
    have hxl : pfx ++ "x" ≠ pfx ++ "l" := by simp
    generalize hτ1 : τ.set (pfx ++ "j") (0 + m.toUInt64) = τ1
    have hτ1j : τ1.get (pfx ++ "j") = m.toUInt64 := by
      rw [← hτ1, State.get_set_self]; simp
    have hτ1v : ∀ y ∈ off.vars, τ1.get y = σ.get y := fun y hy => by
      rw [← hτ1, State.get_set_ne _ _ _ _ (fun h => (hoff y hy).1 h.symm), hv y hy]
    have hoffv : eval τ1 off = eval σ off := eval_congr _ _ _ hτ1v
    have hidx : (eval τ1 (addOff off (v (pfx ++ "j")))).toNat = (eval σ off).toNat + m := by
      rw [toNat_eval_addOff _ _ _ (by
        show _ + (τ1.get (pfx ++ "j")).toNat < _
        rw [hoffv, hτ1j, toNat_toUInt64_lt m (by omega)]; omega), hoffv]
      show _ + (τ1.get (pfx ++ "j")).toNat = _
      rw [hτ1j, toNat_toUInt64_lt m (by omega)]
    have hcell : τ1.cell inA ((eval σ off).toNat + m) = σ.cell inA ((eval σ off).toNat + m) := by
      rw [← hτ1]; unfold State.cell; rw [show (τ.set (pfx ++ "j") (0 + m.toUInt64)).arr inA = τ.arr inA from rfl, ha inA hS]
    have hb : (σ.cell inA ((eval σ off).toNat + m)).toUInt8.toUInt64 = σ.cell inA ((eval σ off).toNat + m) :=
      toUInt8_toUInt64 _ (hbytes m hm)
    simp only [block, run, ld, State.load_eq_cell, hidx, hcell]
    generalize hτ2 : τ1.set (pfx ++ "x") (σ.cell inA ((eval σ off).toNat + m)) = τ2
    have hxb := run_xorByte pfx S (v (pfx ++ "j")) (v (pfx ++ "x")) τ2
      (σ.cell inA ((eval σ off).toNat + m)).toUInt8
      (by show (τ2.get (pfx ++ "j")).toNat < 200
          rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hjx), hτ1j, toNat_toUInt64_lt m (by omega)]; omega)
      (by show τ2.get (pfx ++ "x") = _
          rw [← hτ2, State.get_set_self, hb])
      (by simp [Exp.vars, v_def])
      (by simp [Exp.vars, v_def])
    have hj2 : (eval τ2 (v (pfx ++ "j"))).toNat = m := by
      show (τ2.get (pfx ++ "j")).toNat = m
      rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hjx), hτ1j, toNat_toUInt64_lt m (by omega)]
    have hlan : lanesOf τ2 S = lanesOf τ S := by rw [← hτ2, ← hτ1]; rfl
    have harr : ∀ a, τ2.arr a = τ.arr a := fun a => by rw [← hτ2, ← hτ1]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hxb.1, hj2, hlan, hl, xorPrefix_succ]
    · intro c hc'
      rw [hxb.2.1 c hc']
      unfold State.cell; rw [harr]; exact hc c hc'
    · intro a ha'
      rw [hxb.2.2 a ha', harr, ha a ha']
    · intro y hy
      have hwv : y ∉ (KemImpl.Keccak.xorByte pfx S (v (pfx ++ "j")) (v (pfx ++ "x"))).wv := by
        simp [KemImpl.Keccak.xorByte, Stmt.wv_block, Stmt.wv, ld, st]
        exact (hoff y hy).2.2
      rw [run_get_of_not_mem _ _ hwv τ2]
      rw [← hτ2, State.get_set_ne _ _ _ _ (fun h => (hoff y hy).2.1 h.symm), hτ1v y hy])
  exact ⟨this.1, this.2.1, this.2.2.1⟩

open CT KemSpec

/-- `isZero` without `bv_decide`. -/
theorem eval_isZero' (σ : State) (e : Exp) :
    eval σ (isZero e) = if eval σ e = 0 then 1 else 0 := by
  simp only [isZero, Exp.sub_def, Exp.or_def, Exp.shr_def, Exp.ofNat_def, eval, BinOp.apply]
  generalize eval σ e = w
  split
  · subst_vars; decide
  · rename_i h
    have hw : 0 < w.toNat := by
      rcases Nat.eq_zero_or_pos w.toNat with h0 | h0
      · exact absurd (UInt64.toNat_inj.mp (by simpa using h0)) h
      · exact h0
    have hneg : ((0 : UInt64) - w).toNat = 2 ^ 64 - w.toNat := by
      rw [UInt64.toNat_sub, UInt64.toNat_zero]
      have := w.toNat_lt
      omega
    have h63 : (w ||| (0 - w)) >>> 63 = 1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight]
      have hor := UInt64.toNat_or w (0 - w)
      have h1 : w.toNat ≤ (w ||| (0 - w)).toNat := hor ▸ Nat.left_le_or
      have h2 : ((0 : UInt64) - w).toNat ≤ (w ||| (0 - w)).toNat := hor ▸ Nat.right_le_or
      have h3 := (w ||| (0 - w)).toNat_lt
      show (w ||| (0 - w)).toNat >>> (63 % 64) = 1
      rw [Nat.shiftRight_eq_div_pow]
      have := w.toNat_lt
      simp only [Nat.reduceMod, Nat.reducePow] at *
      omega
    rw [h63]; decide

theorem eval_ltBit (σ : State) (a b : Exp) (ha : (eval σ a).toNat < 2 ^ 63)
    (hb : (eval σ b).toNat < 2 ^ 63) :
    eval σ (ltBit a b) = if (eval σ a).toNat < (eval σ b).toNat then 1 else 0 := by
  simp only [ltBit, Exp.sub_def, Exp.shr_def, Exp.ofNat_def, eval, BinOp.apply]
  generalize eval σ a = x at *
  generalize eval σ b = y at *
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_sub]
  rw [show UInt64.toNat 63 % 64 = 63 from rfl, Nat.shiftRight_eq_div_pow]
  split <;> simp <;> omega

theorem eval_eqBit (σ : State) (a b : Exp) :
    eval σ (eqBit a b) = if eval σ a = eval σ b then 1 else 0 := by
  rw [eqBit, eval_isZero']
  simp only [Exp.xor_def, eval, BinOp.apply]
  congr 1
  apply propext
  constructor
  · intro h; exact (UInt64.xor_eq_zero_iff).mp h
  · intro h; rw [h]; exact UInt64.xor_self

open KemSpec.Keccak
open KemImpl.Correct.Keccak (lanesOf lanes_ext toNat_toUInt64_lt getElem!_ofFn25)
open KemImpl.MLKEM (extractS addOff cst)

theorem and_ff (x : UInt64) : x &&& 0xFF = x.toUInt8.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  simp only [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 8

/-- `extractS pfx S outA off n` writes bytes `0 .. n` of the state to `outA[off ..]`. -/
theorem run_extractS (pfx : String) (S outA : Arr) (off : Exp) (n : Nat) (σ : State)
    (hn : n ≤ 200) (hS : outA ≠ S)
    (hoff : ∀ y ∈ off.vars, y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "l")
    (ho : (eval σ off).toNat + n < 2 ^ 64) :
    (∀ i < n, (run (extractS pfx S outA off n) σ).cell outA ((eval σ off).toNat + i) =
      (byteAt (lanesOf σ S) i).toUInt64) ∧
    (∀ c, (c < (eval σ off).toNat ∨ (eval σ off).toNat + n ≤ c) →
      (run (extractS pfx S outA off n) σ).cell outA c = σ.cell outA c) ∧
    (∀ a, a ≠ outA → (run (extractS pfx S outA off n) σ).arr a = σ.arr a) := by
  have hn64 : n < 2 ^ 64 := by omega
  simp only [extractS, forR, run_loop]
  have h0 : eval σ (0 : Exp) = 0 := rfl
  have hhi : eval σ (cst n) = n.toUInt64 := rfl
  rw [h0, hhi, iters_const n hn64]
  generalize ho' : (eval σ off).toNat = o at *
  let P : Nat → State → Prop := fun m τ =>
    (∀ i < m, τ.cell outA (o + i) = (byteAt (lanesOf σ S) i).toUInt64) ∧
    (∀ c, (c < o ∨ o + m ≤ c) → τ.cell outA c = σ.cell outA c) ∧
    (∀ a, a ≠ outA → τ.arr a = σ.arr a) ∧
    (∀ y ∈ off.vars, τ.get y = σ.get y)
  have := runLoop_inv0 (run (block [ld (pfx ++ "l") S (v (pfx ++ "j") >>> 3),
      st outA (addOff off (v (pfx ++ "j")))
        ((v (pfx ++ "l") >>> ((v (pfx ++ "j") &&& 7) <<< 3)) &&& 0xFF)])) (pfx ++ "j") 0 P n σ
      ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (by
    intro m hm τ ⟨hw, hc, ha, hv⟩
    have hjl : pfx ++ "j" ≠ pfx ++ "l" := by simp
    generalize hτ1 : τ.set (pfx ++ "j") (0 + m.toUInt64) = τ1
    have hτ1j : τ1.get (pfx ++ "j") = m.toUInt64 := by
      rw [← hτ1, State.get_set_self]; simp
    have hm64 : (m.toUInt64).toNat = m := toNat_toUInt64_lt m (by omega)
    have hτ1v : ∀ y ∈ off.vars, τ1.get y = σ.get y := fun y hy => by
      rw [← hτ1, State.get_set_ne _ _ _ _ (fun h => (hoff y hy).1 h.symm), hv y hy]
    have hoffv : eval τ1 off = eval σ off := eval_congr _ _ _ hτ1v
    have hSc : ∀ k, τ1.cell S k = σ.cell S k := fun k => by
      rw [← hτ1]; unfold State.cell; exact congrArg (fun a => a.getD k 0) (ha S (Ne.symm hS))
    simp only [block, run, ld, st, State.load_eq_cell]
    generalize hτ2 : τ1.set (pfx ++ "l") (τ1.cell S (eval τ1 (v (pfx ++ "j") >>> 3)).toNat) = τ2
    have hτ2j : τ2.get (pfx ++ "j") = m.toUInt64 := by
      rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hjl), hτ1j]
    have hτ2v : ∀ y ∈ off.vars, τ2.get y = σ.get y := fun y hy => by
      rw [← hτ2, State.get_set_ne _ _ _ _ (fun h => (hoff y hy).2 h.symm), hτ1v y hy]
    have hoff2 : eval τ2 off = eval σ off := eval_congr _ _ _ hτ2v
    have hidx : (eval τ2 (addOff off (v (pfx ++ "j")))).toNat = o + m := by
      rw [toNat_eval_addOff _ _ _ (by
        show _ + (τ2.get (pfx ++ "j")).toNat < _
        rw [hoff2, hτ2j, hm64]; omega), hoff2]
      show _ + (τ2.get (pfx ++ "j")).toNat = _
      rw [hτ2j, hm64, ho']
    have hval : eval τ2 ((v (pfx ++ "l") >>> ((v (pfx ++ "j") &&& 7) <<< 3)) &&& 0xFF) =
        (byteAt (lanesOf σ S) m).toUInt64 := by
      simp only [Exp.and_def, Exp.shr_def, Exp.shl_def, Exp.ofNat_def, v_def, eval, BinOp.apply]
      rw [← hτ2, State.get_set_self, State.get_set_ne _ _ _ _ (Ne.symm hjl), hτ1j, and_ff]
      simp only [Exp.shr_def, Exp.ofNat_def, v_def, eval, BinOp.apply, hτ1j]
      rw [shamt _ (by rw [hm64]; omega), hm64, shr3, hm64, hSc, byteAt, lanesOf,
        getElem!_ofFn25 _ _ (by omega)]
    have harr : ∀ a, τ2.arr a = τ.arr a := fun a => by rw [← hτ2, ← hτ1]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [State.cell_store_self, hidx, hval]
      by_cases him : i = m
      · subst him; rw [ite_eq_left rfl]
      · rw [ite_eq_right (by omega)]
        unfold State.cell; rw [harr]; exact hw i (by omega)
    · intro c hc'
      rw [State.cell_store_self, hidx, ite_eq_right (by omega)]
      unfold State.cell; rw [harr]; exact hc c (by omega)
    · intro a ha'
      simp only [State.arr_store, Ne.symm ha', ite_false]
      rw [harr, ha a ha']
    · intro y hy
      exact hτ2v y hy)
  exact ⟨this.1, this.2.1, this.2.2.1⟩

end KemImpl.Correct.Sponge
