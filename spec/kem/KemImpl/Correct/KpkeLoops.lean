import KemImpl.Correct.KpkePrf

/-!
# Loops over the polynomials of a vector

`run_polyLoop`: a `for i in [0, n)` loop whose iteration `m` writes polynomial `m` of the
vector in array `X` (cells `[256 m, 256 m + 256)`) and no other array. `run_nttLoop` and
`run_decode12Loop` are its two common instances.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt nttS decodeS)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base eval_addOff size_bytesOf
  bytesOf_get polyOf_get)

/-- The parameter sets' sizes. -/
structure ParamsOK (p : Params) : Prop where
  k1 : 1 ≤ p.k
  k4 : p.k ≤ 4
  du : p.du = 10 ∨ p.du = 11
  dv : p.dv = 4 ∨ p.dv = 5
  η₁ : p.η₁ = 2 ∨ p.η₁ = 3
  η₂ : p.η₂ = 2

theorem paramsOK_512 : ParamsOK mlkem512 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem paramsOK_768 : ParamsOK mlkem768 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem paramsOK_1024 : ParamsOK mlkem1024 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem ParamsOK.du_mem {p : Params} (h : ParamsOK p) : p.du ∈ [1, 4, 5, 10, 11] := by
  rcases h.du with e | e <;> simp [e]

theorem ParamsOK.dv_mem {p : Params} (h : ParamsOK p) : p.dv ∈ [1, 4, 5, 10, 11] := by
  rcases h.dv with e | e <;> simp [e]

/-- A polynomial whose cells are untouched. -/
theorem polyOf_keep {τ τ' : State} {X : Arr} {o o' : Nat}
    (h : ∀ j, (j < o' ∨ o' + 256 ≤ j) → τ'.cell X j = τ.cell X j)
    (hd : o + 256 ≤ o' ∨ o' + 256 ≤ o) :
    polyOf τ' X o = polyOf τ X o ∧ (IsCoeffs τ X o → IsCoeffs τ' X o) := by
  have hc : ∀ j, o ≤ j → j < o + 256 → τ'.cell X j = τ.cell X j :=
    fun j h1 h2 => h j (by omega)
  exact ⟨polyOf_congr_cells hc, isCoeffs_congr_cells hc⟩

/-- A loop whose iteration `m` writes polynomial `m` of `X` and nothing else in memory. -/
theorem run_polyLoop (i : Var) (body : Stmt) (X : Arr) (k : Nat) (hk : k < 2 ^ 56) (σ : State)
    (f : Nat → Poly)
    (hstep : ∀ m < k, ∀ τ : State, (∀ a, a ≠ X → τ.arr a = σ.arr a) →
      (∀ j, 256 * m ≤ j → τ.cell X j = σ.cell X j) →
      (∀ a, a ≠ X → (run body (τ.set i m.toUInt64)).arr a = τ.arr a) ∧
      polyOf (run body (τ.set i m.toUInt64)) X (256 * m) = f m ∧
      IsCoeffs (run body (τ.set i m.toUInt64)) X (256 * m) ∧
      (∀ j, (j < 256 * m ∨ 256 * m + 256 ≤ j) →
        (run body (τ.set i m.toUInt64)).cell X j = τ.cell X j)) :
    (∀ a, a ≠ X → (run (forR i 0 (cst k) body) σ).arr a = σ.arr a) ∧
    (∀ j < k, polyOf (run (forR i 0 (cst k) body) σ) X (256 * j) = f j ∧
      IsCoeffs (run (forR i 0 (cst k) body) σ) X (256 * j)) ∧
    (∀ j, 256 * k ≤ j → (run (forR i 0 (cst k) body) σ).cell X j = σ.cell X j) := by
  have key := PolyProof.run_forR i (cst k) body σ k (by omega) rfl
    (fun m τ => (∀ a, a ≠ X → τ.arr a = σ.arr a) ∧
      (∀ j < m, polyOf τ X (256 * j) = f j ∧ IsCoeffs τ X (256 * j)) ∧
      (∀ j, 256 * m ≤ j → τ.cell X j = σ.cell X j))
    ⟨fun _ _ => rfl, fun j hj => absurd hj (by omega), fun _ _ => rfl⟩
    (by
      intro m hm τ ⟨A, B, C⟩
      obtain ⟨s1, s2, s3, s4⟩ := hstep m hm τ A C
      refine ⟨fun a ha => by rw [s1 a ha, A a ha], fun j hj => ?_, fun j hj => ?_⟩
      · by_cases hjm : j < m
        · have hle : 256 * j + 256 ≤ 256 * m := by
            have := Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt hjm); rw [Nat.mul_succ] at this
            exact this
          obtain ⟨k1, k2⟩ := polyOf_keep (o := 256 * j) s4 (Or.inl hle)
          exact ⟨by rw [k1]; exact (B j hjm).1, k2 (B j hjm).2⟩
        · rw [show j = m by omega]; exact ⟨s2, s3⟩
      · rw [s4 j (by rw [Nat.mul_succ] at hj; omega)]
        exact C j (by rw [Nat.mul_succ] at hj; omega))
  exact key

/-- The NTT of each of `n` polynomials of `X`, in place. -/
theorem run_nttLoop (pfx i : String) (Z X : Arr) (n : Nat) (hn : n < 2 ^ 50)
    (hN : PolyProof.NttNames pfx Z (polyAt X (v i))) (σ : State) (hz : PolyProof.ZetaIn σ Z)
    (hc : ∀ j < n, IsCoeffs σ X (256 * j)) :
    (∀ a, a ≠ X → (run (forR i 0 (cst n) (nttS pfx Z (polyAt X (v i)))) σ).arr a = σ.arr a) ∧
    (∀ j < n, polyOf (run (forR i 0 (cst n) (nttS pfx Z (polyAt X (v i)))) σ) X (256 * j) =
        ntt (polyOf σ X (256 * j)) ∧
      IsCoeffs (run (forR i 0 (cst n) (nttS pfx Z (polyAt X (v i)))) σ) X (256 * j)) := by
  have hZX : Z ≠ X := hN.zA
  obtain ⟨r1, r2, -⟩ := run_polyLoop i (nttS pfx Z (polyAt X (v i))) X n (by omega) σ
    (fun j => ntt (polyOf σ X (256 * j))) (by
      intro m hm τ A C
      have hb : Loc.base (τ.set i m.toUInt64) (polyAt X (v i)) = 256 * m :=
        base_polyAt _ X (v i) m (State.get_set_self _ _ _) (by omega)
      have hc0 : ∀ j, 256 * m ≤ j → j < 256 * m + 256 →
          (τ.set i m.toUInt64).cell X j = σ.cell X j := fun j h1 _ => by
        rw [State.cell_set, C j h1]
      have hcm : IsCoeffs (τ.set i m.toUInt64) (polyAt X (v i)).arr
          (Loc.base (τ.set i m.toUInt64) (polyAt X (v i))) := by
        rw [hb]; exact isCoeffs_congr_cells hc0 (hc m hm)
      have hzm : PolyProof.ZetaIn (τ.set i m.toUInt64) Z := by
        intro j hj; rw [State.cell_set, cell_of_arr (A Z hZX)]; exact hz j hj
      obtain ⟨t1, t2, t3⟩ := PolyProof.run_nttS pfx Z (polyAt X (v i)) hN (τ.set i m.toUInt64)
        (by rw [hb]; omega) hcm hzm
      rw [hb] at t1 t2 t3
      simp only [polyAt_arr] at t1 t2 t3
      refine ⟨fun a ha => t3.arrs a ha, ?_, t2, fun j hj => t3.cells j hj⟩
      rw [t1, polyOf_congr_cells hc0])
  exact ⟨r1, r2⟩

/-- ByteDecode_12 of `n` consecutive 384-byte strings into the polynomials of `X`. -/
theorem run_decode12Loop (pfx i : String) (src : Loc) (X : Arr) (n : Nat) (hn : n ≤ 4)
    (hN : Codec.DecodeNames pfx 12 (src.plus (v i * 384)) (polyAt X (v i)))
    (hoff : src.off.vars = []) (σ : State) (hb : Loc.base σ src + 384 * n < 2 ^ 60)
    (hB : IsBytes σ src.arr (Loc.base σ src) (384 * n)) :
    (∀ a, a ≠ X →
      (run (forR i 0 (cst n) (decodeS pfx 12 (src.plus (v i * 384)) (polyAt X (v i)))) σ).arr a =
        σ.arr a) ∧
    (∀ j < n, polyOf (run (forR i 0 (cst n) (decodeS pfx 12 (src.plus (v i * 384))
        (polyAt X (v i)))) σ) X (256 * j) =
        byteDecode 12 (bytesOf σ src.arr (Loc.base σ src + 384 * j) 384) ∧
      IsCoeffs (run (forR i 0 (cst n) (decodeS pfx 12 (src.plus (v i * 384))
        (polyAt X (v i)))) σ) X (256 * j)) := by
  have hSX : src.arr ≠ X := hN.arrs
  obtain ⟨r1, r2, -⟩ := run_polyLoop i (decodeS pfx 12 (src.plus (v i * 384)) (polyAt X (v i)))
    X n (by omega) σ (fun j => byteDecode 12 (bytesOf σ src.arr (Loc.base σ src + 384 * j) 384))
    (by
      intro m hm τ A _
      have hb1 : Loc.base (τ.set i m.toUInt64) (polyAt X (v i)) = 256 * m :=
        base_polyAt _ X (v i) m (State.get_set_self _ _ _) (by omega)
      have hb2 : Loc.base (τ.set i m.toUInt64) (src.plus (v i * 384)) =
          Loc.base σ src + 384 * m := by
        rw [base_plus_mul _ src i m 384 384 rfl (State.get_set_self _ _ _)
          (by rw [base_const src hoff σ]; omega), base_const src hoff σ, Nat.mul_comm m]
      have hA : (τ.set i m.toUInt64).arr src.arr = σ.arr src.arr := A _ hSX
      obtain ⟨t1, t2, t3, t4⟩ := Codec.run_decodeS_12 pfx (src.plus (v i * 384))
        (polyAt X (v i)) hN (τ.set i m.toUInt64) (by rw [hb2]; omega) (by rw [hb1]; omega)
        (by
          rw [hb2]; simp only [loc_plus_arr]
          intro j hj
          rw [cell_of_arr hA, Nat.add_assoc]
          exact hB _ (by have := Nat.mul_le_mul_left 384 (Nat.succ_le_of_lt hm)
                         rw [Nat.mul_succ] at this; omega))
      rw [hb1, hb2] at *
      simp only [polyAt_arr, loc_plus_arr] at t1 t2 t3 t4
      refine ⟨t4, by rw [t1, bytesOf_of_arr hA], t2, t3⟩)
  exact ⟨r1, r2⟩

/-- `decodeVec` of bytes read from cells. -/
theorem decodeVec_bytesOf (σ : State) (A : Arr) (o d k n : Nat) (hn : 32 * d * k ≤ n) :
    decodeVec d k (bytesOf σ A o n) =
      Array.ofFn (n := k) fun j => byteDecode d (bytesOf σ A (o + 32 * d * j.val) (32 * d)) := by
  unfold decodeVec
  congr 1
  funext j
  have hj := j.isLt
  have h1 : 32 * d * (j.val + 1) ≤ n := Nat.le_trans (Nat.mul_le_mul_left _ hj) hn
  rw [bytesOf_extract _ _ _ _ _ _ (Nat.mul_le_mul_left _ (Nat.le_succ _)) h1, Nat.mul_succ,
    Nat.add_sub_cancel_left]

end KemImpl.Correct.KPKE
