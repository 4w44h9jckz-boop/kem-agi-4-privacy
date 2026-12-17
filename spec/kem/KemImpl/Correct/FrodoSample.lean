import KemImpl.Correct.FrodoCodec

/-!
# FrodoKEM's sampling, copies and 16-bit words

`run_sampleMatrix`: the program's `SampleMatrix` writes `Sample(r^(off + k)) mod 2^16` into cell
`k` (Section 6.6), comparing `t` with every entry of `T_X` without branches (Section 6.5). Also
the copies (`CT.copyArr`) and the loops that convert between `S^T`'s entries and its bytes.
-/

namespace KemImpl.Correct.FrodoProof
open CT KemImpl.Frodo
open KemSpec.Frodo (Params)

/-! ## Sample -/

/-- The number of entries `T_X(i)`, `i < d`, below `t`. -/
def cnt (p : Params) (t : Nat) : Nat :=
  (List.range p.d).foldl (fun e i => if t > p.T[i]! then e + 1 else e) 0

theorem sample_eq (p : Params) (r : Nat) :
    KemSpec.Frodo.sample p r =
      if r % 2 = 1 then -((cnt p (r / 2) : Nat) : Int) else ((cnt p (r / 2) : Nat) : Int) := by
  unfold KemSpec.Frodo.sample cnt
  simp [Std.Legacy.Range.forIn_eq_forIn_range', ite_pure_yield, List.forIn_pure_yield_eq_foldl,
    List.range_eq_range']

theorem cnt_le (p : Params) (t : Nat) : cnt p t ≤ p.d := by
  unfold cnt
  suffices h : ∀ (l : List Nat) (a : Nat),
      l.foldl (fun e i => if t > p.T[i]! then e + 1 else e) a ≤ a + l.length by
    have := h (List.range p.d) 0; simpa using this
  intro l
  induction l with
  | nil => intro a; simp
  | cons i l ih =>
    intro a
    simp only [List.foldl_cons, List.length_cons]
    have := ih (if t > p.T[i]! then a + 1 else a)
    by_cases hc : t > p.T[i]! <;> simp only [hc, ↓reduceIte] at this ⊢ <;> omega

theorem eval_foldl_add (σ : State) (l : List Exp) (a : Exp) :
    eval σ (l.foldl (· + ·) a) = l.foldl (fun x e => x + eval σ e) (eval σ a) := by
  induction l generalizing a with
  | nil => rfl
  | cons e l ih => simp only [List.foldl_cons]; rw [ih]; rfl

theorem foldl_congr' {α β : Type} (f g : α → β → α) (l : List β) (a : α)
    (h : ∀ x, ∀ i ∈ l, f x i = g x i) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [h a i (by simp)]
    exact ih _ (fun x j hj => h x j (by simp [hj]))

/-- `[t > T] = (T - t) >> 63` for `t, T < 2^15`. -/
theorem ltBit (T t : Nat) (hT : T < 2 ^ 15) (ht : t < 2 ^ 15) :
    (T.toUInt64 - t.toUInt64) >>> (63 : UInt64) = if t > T then 1 else 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_sub, w_toNat' T (by omega), w_toNat' t (by omega)]
  rw [show UInt64.toNat 63 % 64 = 63 from rfl, Nat.shiftRight_eq_div_pow]
  split <;> simp only [UInt64.toNat_one, UInt64.toNat_zero] <;> omega

theorem toNat_foldl_bits (c : Nat → Prop) [DecidablePred c] (l : List Nat) (a : UInt64)
    (h : a.toNat + l.length < 2 ^ 64) :
    (l.foldl (fun x i => x + if c i then 1 else 0) a).toNat =
      l.foldl (fun n i => if c i then n + 1 else n) a.toNat := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, List.length_cons] at h ⊢
    have e1 : (a + if c i then 1 else 0).toNat = if c i then a.toNat + 1 else a.toNat := by
      split
      · rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      · rw [UInt64.add_zero]
    rw [ih _ (by rw [e1]; split <;> omega), e1]

theorem eval_const (σ : State) (w : Word) : eval σ (.const w) = w := rfl

theorem eval_foldl_add' (σ : State) (g : Nat → Exp) (l : List Nat) (a : Exp) :
    eval σ (l.foldl (fun x y => x + g y) a) = l.foldl (fun x y => x + eval σ (g y)) (eval σ a) := by
  induction l generalizing a with
  | nil => rfl
  | cons e l ih => simp only [List.foldl_cons]; rw [ih]; rfl

theorem negxor (e : UInt64) : ((0 - 1 : UInt64) ^^^ e) + 1 = 0 - e := by
  rw [UInt64.zero_sub, UInt64.zero_sub, UInt64.neg_eq_not_add e]
  congr 1

theorem toNat_and_ffff (x : UInt64) : (x &&& 0xFFFF).toNat = x.toNat % 65536 := by
  rw [UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- What `sampleE` leaves in `sa_e`, modulo `2^16`. -/
theorem sampleE_val (p : Params) (hT : ∀ i < p.d, p.T[i]! < 2 ^ 15) (hd : p.d < 2 ^ 8)
    (τ : State) (w : Nat) (hw : w < 2 ^ 16) (hr : τ.get "sa_r" = w.toUInt64) :
    ((run (sampleE p) τ).get "sa_e").toNat % 65536 =
      ((KemSpec.Frodo.sample p w) % 65536).toNat := by
  have hsh : w.toUInt64 >>> (1 : UInt64) = (w / 2).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, w_toNat' _ (by omega), w_toNat' _ (by omega),
      show UInt64.toNat 1 % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]
  have hand : w.toUInt64 &&& (1 : UInt64) = (w % 2).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, w_toNat' _ (by omega), w_toNat' _ (by omega), UInt64.toNat_one,
      Nat.and_one_is_mod]
  simp only [sampleE, run_block_cons, run_block_nil, run]
  simp (config := { decide := true }) only [State.get_set, eval_add, eval_xor, eval_sub, eval_var,
    Exp.ofNat_def, eval_const, eval_shr, eval_and, List.foldl_map, hr, ↓reduceIte,
    hsh, hand]
  generalize hE : eval (τ.set "sa_t" (w / 2).toUInt64)
    (List.foldl (fun x y => x + (cN p.T[y]! - v "sa_t") >>> 63) 0 (List.range p.d)) = E
  have hEv : E.toNat = cnt p (w / 2) := by
    rw [← hE, eval_foldl_add', foldl_congr' _ (fun x y => x + if w / 2 > p.T[y]! then 1 else 0) _ _
      (fun x y hy => by
        rw [eval_shr, eval_sub, eval_cN, eval_var, State.get_set_self, Exp.ofNat_def, eval_const,
          ltBit _ _ (hT y (List.mem_range.mp hy)) (by omega)])]
    rw [Exp.ofNat_def, eval_const, toNat_foldl_bits _ _ _ (by simp; omega)]
    rfl
  have hc := cnt_le p (w / 2)
  rw [sample_eq]
  rcases Nat.mod_two_eq_zero_or_one w with h | h
  · rw [h]
    simp only [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.sub_zero, UInt64.add_zero,
      UInt64.zero_xor, hEv, show ¬ (0 = 1) by decide, ↓reduceIte]
    omega
  · rw [h]
    simp only [show (1 : Nat).toUInt64 = 1 from rfl, negxor, ↓reduceIte]
    rw [UInt64.toNat_sub, hEv, UInt64.toNat_zero]
    omega

theorem words16_get (b : KemSpec.Bytes) (j : Nat) (hj : 2 * j + 1 < b.size) :
    (KemSpec.Frodo.words16 b)[j]! = b[2 * j]!.toNat + 256 * b[2 * j + 1]!.toNat := by
  unfold KemSpec.Frodo.words16
  rw [getElem!_pos _ j (by simp; omega), Array.getElem_ofFn]

theorem wv_sampleE (p : Params) : ∀ x ∈ (sampleE p).wv, x = "sa_t" ∨ x = "sa_e" ∨ x = "sa_s" := by
  intro x hx
  simp [sampleE, Stmt.wv_block, Stmt.wv] at hx
  rcases hx with h | h | h | h <;> simp [h]

theorem wa_sampleE (p : Params) : (sampleE p).wa = [] := by
  simp [sampleE, Stmt.wa_block, Stmt.wa]

theorem or_shift8 (a b : Nat) (ha : a < 256) : a ||| b * 256 = a + 256 * b := by
  rw [Nat.or_comm, show b * 256 = 2 ^ 8 * b by omega,
    ← Nat.two_pow_add_eq_or_of_lt (show a < 2 ^ 8 from ha)]; omega

theorem run_sampleMatrix (p : Params) (hT : ∀ i < p.d, p.T[i]! < 2 ^ 15) (hd : p.d < 2 ^ 8)
    (src : Arr) (off : Nat) (dst : Arr) (count : Nat) (hsd : src ≠ dst) (σ : State) (L : Nat)
    (hL : 2 * (off + count) ≤ L) (hbig : L < 2 ^ 32) (hb : IsBytes σ src 0 L) :
    (∀ k < count, ((run (KemImpl.Frodo.sampleMatrix p src off dst count) σ).cell dst k).toNat =
      ((KemSpec.Frodo.sample p (KemSpec.Frodo.words16 (bytesOf σ src 0 L))[off + k]!) % 65536).toNat) ∧
    (∀ j, count ≤ j → (run (KemImpl.Frodo.sampleMatrix p src off dst count) σ).cell dst j =
      σ.cell dst j) ∧
    (∀ a, a ≠ dst → (run (KemImpl.Frodo.sampleMatrix p src off dst count) σ).arr a = σ.arr a) := by
  unfold KemImpl.Frodo.sampleMatrix
  refine PolyProof.run_forR "i0" (cN count) _ σ count (by omega) rfl
    (fun m τ => (∀ k < m, (τ.cell dst k).toNat =
        ((KemSpec.Frodo.sample p (KemSpec.Frodo.words16 (bytesOf σ src 0 L))[off + k]!) % 65536).toNat) ∧
      (∀ j, m ≤ j → τ.cell dst j = σ.cell dst j) ∧
      (∀ a, a ≠ dst → τ.arr a = σ.arr a))
    ⟨fun k hk => by omega, fun _ _ => rfl, fun _ _ => rfl⟩ ?_
  intro m hm τ ⟨I1, I2, I3⟩
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  have hsrc : ∀ j, τ.cell src j = σ.cell src j := fun j => by unfold State.cell; rw [I3 src hsd]
  have hlo : (σ.cell src (2 * off + 2 * m)).toNat < 256 := by
    have := hb (2 * off + 2 * m) (by omega); rwa [Nat.zero_add] at this
  have hhi : (σ.cell src (2 * off + 1 + 2 * m)).toNat < 256 := by
    have := hb (2 * off + 1 + 2 * m) (by omega); rwa [Nat.zero_add] at this
  have hidx : ∀ (ρ : State) (c : Nat), c ≤ 2 * off + 1 → ρ.get "i0" = m.toUInt64 →
      (eval ρ (cN c + v "i0" <<< 1)).toNat = c + 2 * m := fun ρ c hc h => by
    rw [eval_add, eval_cN, eval_shl, eval_var, h, Exp.ofNat_def, eval_const, shl1, w_mul', w_add',
      w_toNat' _ (by omega)]; omega
  generalize hρ1 : run (ld "sa_lo" src (cN (2 * off) + v "i0" <<< 1)) (τ.set "i0" m.toUInt64) = ρ1
  have r1 : ρ1 = (τ.set "i0" m.toUInt64).set "sa_lo" (σ.cell src (2 * off + 2 * m)) := by
    rw [← hρ1]; show State.set _ _ (State.load _ _ _) = _
    rw [State.load_eq_cell, hidx _ _ (by omega) (State.get_set_self _ _ _), cell_set, hsrc]
  subst r1
  generalize hρ2 : run (ld "sa_hi" src (cN (2 * off + 1) + v "i0" <<< 1)) _ = ρ2
  have r2 : ρ2 = ((τ.set "i0" m.toUInt64).set "sa_lo" (σ.cell src (2 * off + 2 * m))).set "sa_hi"
      (σ.cell src (2 * off + 1 + 2 * m)) := by
    rw [← hρ2]; show State.set _ _ (State.load _ _ _) = _
    rw [State.load_eq_cell, hidx _ _ (by omega) (by rw [State.get_set_ne _ _ _ _ (by decide), State.get_set_self]),
      cell_set, cell_set, hsrc]
  subst r2
  generalize hw : (σ.cell src (2 * off + 2 * m)).toNat + 256 * (σ.cell src (2 * off + 1 + 2 * m)).toNat = w
  generalize hρ3 : run ("sa_r" ::= v "sa_lo" ||| v "sa_hi" <<< 8) _ = ρ3
  have r3r : ρ3.get "sa_r" = w.toUInt64 := by
    rw [← hρ3]
    show State.get (State.set _ _ (eval _ _)) _ = _
    rw [State.get_set_self, eval_or, eval_shl, eval_var, eval_var, Exp.ofNat_def, eval_const,
      State.get_set_ne _ _ _ _ (by decide), State.get_set_self, State.get_set_self, shl8]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, UInt64.toNat_mul, w_toNat' 256 (by decide), w_toNat' w (by omega), ← hw,
      Nat.mod_eq_of_lt (by omega), or_shift8 _ _ hlo]
  have r3i : ρ3.get "i0" = m.toUInt64 := by
    rw [← hρ3]; show State.get (State.set _ _ _) _ = _
    rw [State.get_set_ne _ _ _ _ (by decide), State.get_set_ne _ _ _ _ (by decide),
      State.get_set_ne _ _ _ _ (by decide), State.get_set_self]
  have r3a : ∀ a, ρ3.arr a = τ.arr a := fun a => by rw [← hρ3]; rfl
  generalize hρ4 : run (sampleE p) ρ3 = ρ4
  have r4e := sampleE_val p hT hd ρ3 w (by omega) r3r
  rw [hρ4] at r4e
  have r4i : ρ4.get "i0" = m.toUInt64 := by
    rw [← hρ4, run_get_of_not_mem _ _ (fun h => by
      rcases wv_sampleE p _ h with h | h | h <;> exact absurd h (by decide)), r3i]
  have r4a : ∀ a, ρ4.arr a = τ.arr a := fun a => by
    rw [← hρ4, run_arr_of_not_mem _ _ (by rw [wa_sampleE]; exact List.not_mem_nil), r3a]
  show (∀ k < m + 1, ((ρ4.store dst (eval ρ4 (v "i0")) (eval ρ4 (v "sa_e" &&& 65535))).cell dst k).toNat = _) ∧
    (∀ j, m + 1 ≤ j → (ρ4.store dst (eval ρ4 (v "i0")) (eval ρ4 (v "sa_e" &&& 65535))).cell dst j = _) ∧
    (∀ a, a ≠ dst → (ρ4.store dst (eval ρ4 (v "i0")) (eval ρ4 (v "sa_e" &&& 65535))).arr a = _)
  rw [eval_var, r4i]
  refine ⟨fun k hk => ?_, fun j hj => ?_, fun a ha => ?_⟩
  · rw [State.cell_store_self, w_toNat' _ (by omega)]
    by_cases hkm : k = m
    · subst hkm
      simp only [↓reduceIte]
      rw [eval_and, eval_var, Exp.ofNat_def, eval_const, toNat_and_ffff, r4e]
      rw [words16_get _ _ (by rw [size_bytesOf]; omega), cell_byte_toNat _ _ _ _ _ hb (by omega),
        cell_byte_toNat _ _ _ _ _ hb (by omega), Nat.zero_add, Nat.zero_add,
        show 2 * (off + k) = 2 * off + 2 * k by omega, show 2 * off + 2 * k + 1 = 2 * off + 1 + 2 * k by omega, hw]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hkm)]
      unfold State.cell; rw [r4a]; exact I1 k (by omega)
  · rw [State.cell_store_self, w_toNat' _ (by omega), ite_eq_right_iff.mpr (fun h => by omega)]
    unfold State.cell; rw [r4a]; exact I2 j (by omega)
  · rw [State.arr_store, ite_eq_right_iff.mpr (fun h => absurd h.symm ha), r4a]; exact I3 a ha

/-! ## Copies -/

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem run_copyArr (pfx : String) (dst src : Arr) (n dstOff srcOff : Nat) (hds : dst ≠ src)
    (hd : dstOff + n < 2 ^ 64) (hs : srcOff + n < 2 ^ 64) (σ : State) :
    (∀ k < n, (run (copyArr pfx dst src n dstOff srcOff) σ).cell dst (dstOff + k) =
      σ.cell src (srcOff + k)) ∧
    (∀ j, (j < dstOff ∨ dstOff + n ≤ j) →
      (run (copyArr pfx dst src n dstOff srcOff) σ).cell dst j = σ.cell dst j) ∧
    (∀ a, a ≠ dst → (run (copyArr pfx dst src n dstOff srcOff) σ).arr a = σ.arr a) := by
  have hxi : pfx ++ "x" ≠ pfx ++ "i" := by sne
  unfold copyArr
  refine PolyProof.run_forR (pfx ++ "i") _ _ σ n (by omega) rfl
    (fun m τ => (∀ k < m, τ.cell dst (dstOff + k) = σ.cell src (srcOff + k)) ∧
      (∀ j, (j < dstOff ∨ dstOff + m ≤ j) → τ.cell dst j = σ.cell dst j) ∧
      (∀ a, a ≠ dst → τ.arr a = σ.arr a))
    ⟨fun k hk => by omega, fun _ _ => rfl, fun _ _ => rfl⟩ ?_
  intro m hm τ ⟨I1, I2, I3⟩
  rw [run_block_cons, run_block_cons, run_block_nil]
  have hsrc : ∀ j, τ.cell src j = σ.cell src j := fun j => by unfold State.cell; rw [I3 src hds.symm]
  have r1 : run (ld (pfx ++ "x") src (v (pfx ++ "i") + .const srcOff.toUInt64))
      (τ.set (pfx ++ "i") m.toUInt64) =
      (τ.set (pfx ++ "i") m.toUInt64).set (pfx ++ "x") (σ.cell src (srcOff + m)) := by
    show State.set _ _ (State.load _ _ _) = _
    rw [State.load_eq_cell, eval_add, eval_var, State.get_set_self, eval_const, w_add',
      w_toNat' _ (by omega), cell_set, hsrc, Nat.add_comm]
  rw [r1]
  generalize hρ : (τ.set (pfx ++ "i") m.toUInt64).set (pfx ++ "x") (σ.cell src (srcOff + m)) = ρ
  have ev1 : eval ρ (v (pfx ++ "i") + .const dstOff.toUInt64) = (dstOff + m).toUInt64 := by
    rw [← hρ, eval_add, eval_var, State.get_set_ne _ _ _ _ hxi, State.get_set_self, eval_const,
      w_add', Nat.add_comm]
  have ev2 : eval ρ (v (pfx ++ "x")) = σ.cell src (srcOff + m) := by
    rw [← hρ, eval_var, State.get_set_self]
  have hρa : ∀ a, ρ.arr a = τ.arr a := fun a => by rw [← hρ]; rfl
  show (∀ k < m + 1, (ρ.store dst (eval ρ _) (eval ρ _)).cell dst (dstOff + k) = _) ∧
    (∀ j, (j < dstOff ∨ dstOff + (m + 1) ≤ j) → (ρ.store dst (eval ρ _) (eval ρ _)).cell dst j = _) ∧
    (∀ a, a ≠ dst → (ρ.store dst (eval ρ _) (eval ρ _)).arr a = _)
  rw [ev1, ev2]
  have ht : (dstOff + m).toUInt64.toNat = dstOff + m := w_toNat' _ (by omega)
  refine ⟨fun k hk => ?_, fun j hj => ?_, fun a ha => ?_⟩
  · rw [State.cell_store_self, ht]
    by_cases hkm : k = m
    · subst hkm; simp
    · rw [ite_neg' (by omega)]; unfold State.cell; rw [hρa]; exact I1 k (by omega)
  · rw [State.cell_store_self, ht, ite_neg' (by omega)]; unfold State.cell; rw [hρa]
    exact I2 j (by omega)
  · rw [State.arr_store, ite_neg' (fun h => ha h.symm), hρa]; exact I3 a ha

theorem wv_copyArr (pfx : String) (dst src : Arr) (n dstOff srcOff : Nat) (y : Var)
    (hy : y ∈ (copyArr pfx dst src n dstOff srcOff).wv) : y = pfx ++ "i" ∨ y = pfx ++ "x" := by
  simp [copyArr, forR, Stmt.wv, Stmt.wv_block, ld, st] at hy
  exact hy

/-- A copy in byte form. -/
theorem bytes_copyArr (pfx : String) (dst src : Arr) (n dstOff srcOff : Nat) (hds : dst ≠ src)
    (hd : dstOff + n < 2 ^ 64) (hs : srcOff + n < 2 ^ 64) (σ : State) :
    bytesOf (run (copyArr pfx dst src n dstOff srcOff) σ) dst dstOff n = bytesOf σ src srcOff n := by
  have h := (run_copyArr pfx dst src n dstOff srcOff hds hd hs σ).1
  unfold bytesOf; congr 1; apply Array.ext (by simp) (fun i h1 _ => ?_)
  simp only [Array.getElem_ofFn]; rw [h i (by simpa using h1)]

theorem isBytes_copyArr (pfx : String) (dst src : Arr) (n dstOff srcOff : Nat) (hds : dst ≠ src)
    (hd : dstOff + n < 2 ^ 64) (hs : srcOff + n < 2 ^ 64) (σ : State) (hb : IsBytes σ src srcOff n) :
    IsBytes (run (copyArr pfx dst src n dstOff srcOff) σ) dst dstOff n := by
  intro i hi; rw [(run_copyArr pfx dst src n dstOff srcOff hds hd hs σ).1 i hi]; exact hb i hi

end KemImpl.Correct.FrodoProof
