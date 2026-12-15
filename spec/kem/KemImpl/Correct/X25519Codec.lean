import KemImpl.Correct.X25519Bytes

/-!
# X25519 correctness, part 6: `decodeScalar`, `decodeU`, `encode`
-/

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

/-! ## Words and bits -/

theorem or_shl8 (w1 w2 : Word) (h1 : w1.toNat < 256) (h2 : w2.toNat < 256) :
    (w1 ||| (w2 <<< 8)).toNat = w1.toNat + 256 * w2.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  have e8 : (8 : Word).toNat % 64 = 8 := rfl
  rw [e8, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (show w1.toNat < 2 ^ 8 by omega)]
  omega

theorem shr_mod_two (x t : Nat) : (x >>> t) % 2 = if x.testBit t then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ t % 2 = 1
  · simp [h]
  · simp [h]; omega

/-! ## `decodeU` -/

/-- The statements of `decodeU` for limb `i`. -/
def duBody (pfx dst : String) (src : Arr) (i : Nat) : List Stmt := [
  ld (V pfx "c") src (.const (2 * i).toUInt64),
  ld (V pfx "kb") src (.const (2 * i + 1).toUInt64),
  L pfx dst i ::= v (V pfx "c") |||
    ((if i = 15 then v (V pfx "kb") &&& 127 else v (V pfx "kb")) <<< 8)]

theorem decodeU_eq (pfx dst : String) (src : Arr) :
    decodeU pfx dst src = block ((List.range 16).flatMap (duBody pfx dst src)) := rfl

/-- Limb `j` as `decodeU` computes it. -/
def uw (σ : State) (src : Arr) (j : Nat) : Word :=
  σ.cell src (2 * j) ||| ((if j = 15 then σ.cell src (2 * j + 1) &&& 127 else σ.cell src (2 * j + 1)) <<< 8)

theorem wa_duBlock (pfx dst : String) (src : Arr) (m : Nat) :
    (block ((List.range m).flatMap (duBody pfx dst src))).wa = [] := by
  simp only [Stmt.wa_block, List.flatMap_eq_nil_iff, List.mem_flatMap, List.mem_range]
  intro s ⟨i, _, hs⟩
  simp only [duBody, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rfl

@[simp] theorem wa_decodeU (pfx dst : String) (src : Arr) : (decodeU pfx dst src).wa = [] :=
  wa_duBlock pfx dst src 16

theorem duBody_run (pfx dst : String) (src : Arr) (m : Nat) (hm : m < 16) (σ τ : State)
    (hτ : ∀ a, τ.arr a = σ.arr a) :
    run (block (duBody pfx dst src m)) τ =
      ((τ.set (V pfx "c") (σ.cell src (2 * m))).set (V pfx "kb") (σ.cell src (2 * m + 1))).set
        (L pfx dst m) (uw σ src m) := by
  have e1 : τ.load src ((2 * m).toUInt64) = σ.cell src (2 * m) := by
    rw [State.load_eq_cell]; unfold State.cell; rw [hτ]
    congr 1; simp; omega
  have e2 : (τ.set (V pfx "c") (σ.cell src (2 * m))).load src ((2 * m + 1).toUInt64) =
      σ.cell src (2 * m + 1) := by
    rw [State.load_eq_cell]; unfold State.cell; rw [State.arr_set, hτ]
    congr 1; simp; omega
  have hck : V pfx "c" ≠ V pfx "kb" := V_ne_V (by decide) pfx
  have hrun : run (block (duBody pfx dst src m)) τ =
      ((τ.set (V pfx "c") (σ.cell src (2 * m))).set (V pfx "kb") (σ.cell src (2 * m + 1))).set
        (L pfx dst m) (eval ((τ.set (V pfx "c") (σ.cell src (2 * m))).set (V pfx "kb")
          (σ.cell src (2 * m + 1))) (v (V pfx "c") |||
            ((if m = 15 then v (V pfx "kb") &&& 127 else v (V pfx "kb")) <<< 8))) := by
    show ((τ.set (V pfx "c") (τ.load src ((2 * m).toUInt64))).set (V pfx "kb")
      ((τ.set (V pfx "c") (τ.load src ((2 * m).toUInt64))).load src ((2 * m + 1).toUInt64))).set
      (L pfx dst m) (eval ((τ.set (V pfx "c") (τ.load src ((2 * m).toUInt64))).set (V pfx "kb")
      ((τ.set (V pfx "c") (τ.load src ((2 * m).toUInt64))).load src ((2 * m + 1).toUInt64)))
        (v (V pfx "c") |||
        ((if m = 15 then v (V pfx "kb") &&& 127 else v (V pfx "kb")) <<< 8))) = _
    rw [e1, e2]
  rw [hrun]
  congr 1
  unfold uw
  by_cases h15 : m = 15
  · subst h15
    rw [ite_eq_left rfl, ite_eq_left rfl]
    show ((τ.set (V pfx "c") (σ.cell src (2 * 15))).set (V pfx "kb") (σ.cell src (2 * 15 + 1))).get
        (V pfx "c") ||| ((((τ.set (V pfx "c") (σ.cell src (2 * 15))).set (V pfx "kb")
        (σ.cell src (2 * 15 + 1))).get (V pfx "kb") &&& 127) <<< 8) = _
    rw [State.get_set_ne _ _ _ _ hck.symm, State.get_set_self, State.get_set_self]
  · rw [ite_eq_right h15, ite_eq_right h15]
    show ((τ.set (V pfx "c") (σ.cell src (2 * m))).set (V pfx "kb") (σ.cell src (2 * m + 1))).get
        (V pfx "c") ||| (((τ.set (V pfx "c") (σ.cell src (2 * m))).set (V pfx "kb")
        (σ.cell src (2 * m + 1))).get (V pfx "kb") <<< 8) = _
    rw [State.get_set_ne _ _ _ _ hck.symm, State.get_set_self, State.get_set_self]

theorem decodeU_get (pfx dst : String) (src : Arr) (σ : State) :
    ∀ m ≤ 16, (∀ j < m, (run (block ((List.range m).flatMap (duBody pfx dst src))) σ).get
      (L pfx dst j) = uw σ src j) := by
  intro m
  induction m with
  | zero => intro _ j hj; omega
  | succ m ih =>
    intro hm j hj
    rw [run_flatMap_succ, duBody_run pfx dst src m (by omega) σ _
      (fun a => run_arr_of_not_mem _ a (by rw [wa_duBlock]; simp) σ)]
    by_cases hjm : j = m
    · subst hjm; exact State.get_set_self _ _ _
    · rw [State.get_set_ne _ _ _ _ (fun h => hjm ((L_eq_L pfx dst dst m j).1 h |> fun h' =>
          (L_ne pfx dst m j (by omega) (by omega) (Ne.symm hjm) ((L_eq_L ..).2 h')).elim)),
        State.get_set_ne _ _ _ _ (Ne.symm (L_ne_V (by decide) pfx dst j)),
        State.get_set_ne _ _ _ _ (Ne.symm (L_ne_V (by decide) pfx dst j))]
      exact ih (by omega) j (by omega)

/-- `decodeU` decodes the u-coordinate: limbs in `[0, 2^16)` standing for
`decodeUCoordinate`, and it writes no array. -/
theorem decodeU_ok (pfx dst : String) (src : Arr) (σ : State)
    (hb : KemImpl.Correct.IsBytes σ src 0 32) :
    (∀ j < 16, 0 ≤ sv ((run (decodeU pfx dst src) σ).get (L pfx dst j)) ∧
      sv ((run (decodeU pfx dst src) σ).get (L pfx dst j)) < 65536) ∧
    fval (run (decodeU pfx dst src) σ) pfx dst =
      (KemSpec.X25519.decodeUCoordinate (KemImpl.Correct.bytesOf σ src 0 32) : Int) := by
  have hg := decodeU_get pfx dst src σ 16 (Nat.le_refl _)
  rw [← decodeU_eq] at hg
  have hb' : ∀ i < 32, (σ.cell src i).toNat < 256 := fun i hi => by
    have := hb i hi; rwa [Nat.zero_add] at this
  -- the bytes, masked
  let d : Nat → Nat := fun i => if i = 31 then (σ.cell src 31).toNat &&& 127 else (σ.cell src i).toNat
  have hlimb : ∀ j < 16, (uw σ src j).toNat = d (2 * j) + 256 * d (2 * j + 1) := by
    intro j hj
    unfold uw
    by_cases h15 : j = 15
    · subst h15
      rw [ite_eq_left rfl, or_shl8 _ _ (hb' _ (by omega))
        (by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]
      simp [d, UInt64.toNat_and]
    · rw [ite_eq_right h15, or_shl8 _ _ (hb' _ (by omega)) (hb' _ (by omega))]
      simp only [d]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hd256 : ∀ i < 32, d i < 256 := by
    intro i hi; simp only [d]
    split
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    · exact hb' i hi
  have hsv : ∀ j < 16, sv ((run (decodeU pfx dst src) σ).get (L pfx dst j)) =
      ((d (2 * j) + 256 * d (2 * j + 1) : Nat) : Int) := by
    intro j hj
    have := hd256 (2 * j) (by omega); have := hd256 (2 * j + 1) (by omega)
    rw [hg j hj, sv_of_lt _ (by rw [hlimb j hj]; omega), hlimb j hj]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hsv j hj]
    have := hd256 (2 * j) (by omega); have := hd256 (2 * j + 1) (by omega)
    omega
  · have hD : D d 32 = D (fun i => if i = 31 then
        (KemImpl.Correct.bytesOf σ src 0 32)[31]!.toNat &&& 127 else
        (KemImpl.Correct.bytesOf σ src 0 32)[i]!.toNat) 32 := by
      apply D_congr
      intro i hi
      simp only [d]
      rw [KemImpl.Correct.bytesOf_get _ _ _ _ _ (by omega : 31 < 32),
        KemImpl.Correct.bytesOf_get _ _ _ _ _ hi,
        UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, Nat.zero_add, Nat.zero_add,
        Nat.mod_eq_of_lt (hb' _ (by omega)), Nat.mod_eq_of_lt (hb' _ hi)]
    unfold fval
    rw [wsum_congr _ (fun j => ((d (2 * j) + 256 * d (2 * j + 1) : Nat) : Int)) 16 hsv,
      wsum_cast, W16_D, decodeU_spec _ (KemImpl.Correct.size_bytesOf ..), ← hD]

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

theorem encode_eq (pfx r : String) (out : Arr) :
    encode pfx r out = stores out (fun k => .const k.toUInt64)
      (fun k => if k % 2 = 0 then v (L pfx r (k / 2)) &&& 0xff else v (L pfx r (k / 2)) >>> 8) 32 := rfl

theorem toNat_of_sv (w : Word) (h0 : 0 ≤ sv w) (h1 : sv w < 65536) :
    w.toNat < 65536 ∧ sv w = w.toNat := by
  have hlt : w.toNat < 2 ^ 63 := by
    unfold sv at h0
    rw [BitVec.toInt_eq_toNat_cond] at h0
    have e : w.toBitVec.toNat = w.toNat := rfl
    rw [e] at h0
    split at h0
    · omega
    · have := w.toNat_lt_size
      simp [UInt64.size] at this
      omega
  have := sv_of_lt w hlt
  omega

theorem encode_ok (pfx r : String) (out : Arr) (σ : State)
    (hl : ∀ j < 16, 0 ≤ sv (σ.get (L pfx r j)) ∧ sv (σ.get (L pfx r j)) < 65536) (x : Nat)
    (hx : fval σ pfx r = x) (hxp : x < KemSpec.X25519.p) :
    KemImpl.Correct.bytesOf (run (encode pfx r out) σ) out 0 32 = KemSpec.X25519.encodeUCoordinate x ∧
    KemImpl.Correct.IsBytes (run (encode pfx r out) σ) out 0 32 ∧
    (∀ j, 32 ≤ j → (run (encode pfx r out) σ).cell out j = σ.cell out j) ∧
    (∀ b, b ≠ out → (run (encode pfx r out) σ).arr b = σ.arr b) ∧
    (∀ y, (run (encode pfx r out) σ).get y = σ.get y) := by
  let l : Nat → Nat := fun j => (σ.get (L pfx r j)).toNat
  have hl' : ∀ j < 16, l j < 65536 ∧ sv (σ.get (L pfx r j)) = l j :=
    fun j hj => toNat_of_sv _ (hl j hj).1 (hl j hj).2
  let d : Nat → Nat := fun i => if i % 2 = 0 then l (i / 2) % 256 else l (i / 2) / 256
  have hd : ∀ i < 32, d i < 256 := by
    intro i hi
    simp only [d]
    split
    · exact Nat.mod_lt _ (by decide)
    · have := (hl' (i / 2) (by omega)).1; omega
  have hd' : ∀ i, (fun i => if i < 32 then d i else 0) i < 256 := by
    intro i; simp only; split
    · exact hd i (by assumption)
    · decide
  have hxD : x = D (fun i => if i < 32 then d i else 0) 32 := by
    have h1 : fval σ pfx r = wsum (fun j => ((d (2 * j) + 256 * d (2 * j + 1) : Nat) : Int)) 16 := by
      unfold fval
      apply wsum_congr
      intro j hj
      rw [(hl' j hj).2]
      simp only [d]
      rw [ite_eq_left (by omega), ite_eq_right (by omega), show 2 * j / 2 = j by omega,
        show (2 * j + 1) / 2 = j by omega, Nat.mod_add_div]
    rw [wsum_cast, W16_D] at h1
    rw [hx] at h1
    have h2 := Int.ofNat.inj h1
    rw [h2]
    exact D_congr _ _ 32 (fun i hi => (ite_eq_left hi).symm)
  have hrs := run_stores out (fun k => .const k.toUInt64)
      (fun k => if k % 2 = 0 then v (L pfx r (k / 2)) &&& 0xff else v (L pfx r (k / 2)) >>> 8) 32 σ
      (by intro i hi j hj hij; show i.toUInt64.toNat ≠ j.toUInt64.toNat; simp; omega)
  rw [← encode_eq] at hrs
  obtain ⟨r1, r2, r3, r4⟩ := hrs
  have hidx : ∀ i < 32, (eval σ (.const i.toUInt64)).toNat = i := by
    intro i hi; show i.toUInt64.toNat = i; simp; omega
  have hcell : ∀ i < 32, ((run (encode pfx r out) σ).cell out i).toNat = d i := by
    intro i hi
    have := r1 i hi
    rw [hidx i hi] at this
    rw [this]
    simp only [d]
    by_cases h2 : i % 2 = 0
    · rw [ite_eq_left h2, ite_eq_left h2]
      show (σ.get (L pfx r (i / 2)) &&& 255).toNat = _
      rw [UInt64.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 8
    · rw [ite_eq_right h2, ite_eq_right h2]
      show (σ.get (L pfx r (i / 2)) >>> 8).toNat = _
      rw [UInt64.toNat_shiftRight]
      show l (i / 2) >>> 8 = _
      rw [Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_, fun j hj => r2 j (fun k hk => by rw [hidx k hk]; omega), r3, r4⟩
  · rw [encode_spec x hxp]
    unfold KemImpl.Correct.bytesOf
    refine congrArg ByteArray.mk ?_
    apply Array.ext (by simp)
    intro i h1 _
    simp only [Array.size_ofFn] at h1
    simp only [Array.getElem_ofFn, Array.getElem_map, Array.getElem_range, Nat.zero_add]
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, hcell i h1, UInt8.toNat_ofNat', hxD,
      D_byte _ hd' 32 i h1, ite_eq_left h1, Nat.mod_eq_of_lt (hd i h1)]
  · intro i hi
    rw [Nat.zero_add, hcell i hi]
    exact hd i hi

end KemImpl.Correct.X25519Proof
