import KemImpl.Correct.PolyCommon

/-!
# The constant tables, coefficient-wise maps and coefficient-wise sums

`run_tablesS`, `run_mapS` (then `run_compressS`, `run_decompressS`), `run_zipS` (then
`run_addS`, `run_subS`).
-/

namespace KemImpl.Correct.PolyProof
open CT KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst tablesS zetaTable gammaTable)
open KemImpl.Correct (polyOf IsCoeffs Loc.base polyOf_get)

/-! ## Tables -/

theorem zipIdx_map {β : Type} (l : List Nat) (g : Nat × Nat → β) :
    l.zipIdx.map g = (List.range l.length).map (fun k => g (l[k]!, k)) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]
  simp at h1
  rw [getElem!_pos l k h1]

theorem zetaPow_lt (e : Nat) : zetaPow e < q := by
  unfold zetaPow
  have : ∀ (l : List Nat) (acc : Nat), acc < q → l.foldl (fun acc _ => acc * ζ % q) acc < q := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc _; exact ih _ (Nat.mod_lt _ (by decide))
  exact this _ 1 (by decide)

theorem length_zetaTable : zetaTable.length = 128 := by simp [zetaTable]
theorem length_gammaTable : gammaTable.length = 128 := by simp [gammaTable]

theorem zetaTable_get (i : Nat) (h : i < 128) : zetaTable[i]! = zetaPow (bitRev7 i) := by
  simp [zetaTable, h]

theorem gammaTable_get (i : Nat) (h : i < 128) :
    gammaTable[i]! = zetaPow (2 * bitRev7 i + 1) := by
  simp [gammaTable, h]

/-- The zeta table is in cells 0–127 of `Z`. -/
def ZetaIn (σ : State) (Z : Arr) : Prop := ∀ i < 128, σ.cell Z i = (zetaTable[i]!).toUInt64

/-- The gamma table is in cells 0–127 of `Γ`. -/
def GammaIn (σ : State) (Γ : Arr) : Prop := ∀ i < 128, σ.cell Γ i = (gammaTable[i]!).toUInt64

theorem ZetaIn.get {σ : State} {Z : Arr} (h : ZetaIn σ Z) (i : Nat) (hi : i < 128) :
    σ.cell Z i = (zetaPow (bitRev7 i)).toUInt64 := by rw [h i hi, zetaTable_get i hi]

theorem GammaIn.get {σ : State} {Γ : Arr} (h : GammaIn σ Γ) (i : Nat) (hi : i < 128) :
    σ.cell Γ i = (zetaPow (2 * bitRev7 i + 1)).toUInt64 := by rw [h i hi, gammaTable_get i hi]

theorem tablesS_split (Z Γ : Arr) (σ : State) :
    run (tablesS Z Γ) σ =
      run (stores Γ (fun k => cst k) (fun k => cst gammaTable[k]!) 128)
        (run (stores Z (fun k => cst k) (fun k => cst zetaTable[k]!) 128) σ) := by
  simp only [tablesS, run_block_append, zipIdx_map, length_zetaTable, length_gammaTable]
  rfl

theorem cst_inj (i j : Nat) (hi : i < 128) (hj : j < 128) (h : i ≠ j) (σ : State) :
    (eval σ (cst i)).toNat ≠ (eval σ (cst j)).toNat := by
  rw [eval_cst, eval_cst, w_toNat i (by omega), w_toNat j (by omega)]; exact h

/-- **Target 1.** `tablesS Z Γ` writes the zeta table to cells 0–127 of `Z` and the gamma table
to cells 0–127 of `Γ`, and changes nothing else. -/
theorem run_tablesS (Z Γ : Arr) (h : Z ≠ Γ) (σ : State) :
    ZetaIn (run (tablesS Z Γ) σ) Z ∧ GammaIn (run (tablesS Z Γ) σ) Γ ∧
    (∀ j, 128 ≤ j → (run (tablesS Z Γ) σ).cell Z j = σ.cell Z j) ∧
    (∀ j, 128 ≤ j → (run (tablesS Z Γ) σ).cell Γ j = σ.cell Γ j) ∧
    (∀ c, c ≠ Z → c ≠ Γ → (run (tablesS Z Γ) σ).arr c = σ.arr c) ∧
    (∀ x, (run (tablesS Z Γ) σ).get x = σ.get x) := by
  rw [tablesS_split]
  generalize hσ1 : run (stores Z (fun k => cst k) (fun k => cst zetaTable[k]!) 128) σ = σ1
  obtain ⟨a1, a2, a3, a4⟩ := hσ1 ▸ run_stores Z (fun k => cst k) (fun k => cst zetaTable[k]!) 128 σ
    (fun i hi j hj hij => cst_inj i j hi hj hij σ)
  generalize hσ2 : run (stores Γ (fun k => cst k) (fun k => cst gammaTable[k]!) 128) σ1 = σ2
  obtain ⟨b1, b2, b3, b4⟩ := hσ2 ▸ run_stores Γ (fun k => cst k) (fun k => cst gammaTable[k]!) 128
    σ1 (fun i hi j hj hij => cst_inj i j hi hj hij σ1)
  have hc : ∀ (τ : State) (k : Nat), k < 128 → (eval τ (cst k)).toNat = k := fun τ k hk => by
    rw [eval_cst, w_toNat k (by omega)]
  have cZ : ∀ j, σ2.cell Z j = σ1.cell Z j := fun j => by
    unfold State.cell; rw [b3 Z h]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj => ?_, fun j hj => ?_, fun c h1 h2 => ?_,
    fun x => ?_⟩
  · have := a1 i hi; rw [hc σ i hi] at this; rw [cZ, this]; rfl
  · have := b1 i hi; rw [hc σ1 i hi] at this; rw [this]; rfl
  · rw [cZ, a2 j (fun k hk => by rw [hc σ k hk]; omega)]
  · rw [b2 j (fun k hk => by rw [hc σ1 k hk]; omega)]
    unfold State.cell; rw [a3 Γ (Ne.symm h)]
  · rw [b3 c h2, a3 c h1]
  · rw [b4, a4]

/-! ## Coefficient-wise maps -/

def mapVars (pfx : String) : List Var := [pfx ++ "i", pfx ++ "x"]

/-- The offset of the polynomial reads no variable `mapS` writes. -/
structure MapNames (pfx : String) (a : Loc) : Prop where
  off : ∀ x ∈ a.off.vars, x ∉ mapVars pfx

theorem run_mapS (pfx : String) (f : Exp → Exp) (F : Word → Word)
    (hf : ∀ τ e, eval τ (f e) = F (eval τ e)) (a : Loc) (hn : MapNames pfx a) (σ : State)
    (ho : Loc.base σ a + 256 < 2 ^ 64) :
    (∀ c < 256, (run (KemImpl.MLKEM.mapS pfx f a) σ).cell a.arr (Loc.base σ a + c) =
      F (σ.cell a.arr (Loc.base σ a + c))) ∧
    Frame σ (run (KemImpl.MLKEM.mapS pfx f a) σ) (mapVars pfx) a.arr (Loc.base σ a) := by
  generalize ho' : Loc.base σ a = o at ho
  have key := run_forR (pfx ++ "i") (cst 256)
    (block [ld (pfx ++ "x") a.arr (a.at (v (pfx ++ "i"))),
      st a.arr (a.at (v (pfx ++ "i"))) (f (v (pfx ++ "x")))]) σ 256 (by decide) rfl
    (fun m τ => Frame σ τ (mapVars pfx) a.arr o ∧
      (∀ c < m, τ.cell a.arr (o + c) = F (σ.cell a.arr (o + c))) ∧
      (∀ c, m ≤ c → c < 256 → τ.cell a.arr (o + c) = σ.cell a.arr (o + c)))
    ⟨Frame.refl _ _ _ _, fun c hc => absurd hc (Nat.not_lt_zero c), fun _ _ _ => rfl⟩
    (by
      intro m hm τ ⟨hF, hd, hr⟩
      generalize hτ0 : τ.set (pfx ++ "i") m.toUInt64 = τ0
      have hF0 : Frame σ τ0 (mapVars pfx) a.arr o :=
        hτ0 ▸ hF.trans (Frame.set_var _ _ _ _ _ _ (by simp [mapVars]))
      have hi0 : τ0.get (pfx ++ "i") = m.toUInt64 := by rw [← hτ0, State.get_set_self]
      have hidx0 : eval τ0 (a.at (v (pfx ++ "i"))) = (o + m).toUInt64 :=
        ho' ▸ eval_at_frame hF0 a hn.off (v (pfx ++ "i")) m hi0
      have hX : τ0.load a.arr (o + m).toUInt64 = σ.cell a.arr (o + m) := by
        rw [State.load_eq_cell, w_toNat _ (by omega), ← hτ0, State.cell_set]
        exact hr m (Nat.le_refl _) hm
      generalize hτ1 : τ0.set (pfx ++ "x") (σ.cell a.arr (o + m)) = τ1
      have hF1 : Frame σ τ1 (mapVars pfx) a.arr o :=
        hτ1 ▸ hF0.trans (Frame.set_var _ _ _ _ _ _ (by simp [mapVars]))
      have hi1 : τ1.get (pfx ++ "i") = m.toUInt64 := by
        rw [← hτ1, State.get_set_ne _ _ _ _ (by sne), hi0]
      have hidx1 : eval τ1 (a.at (v (pfx ++ "i"))) = (o + m).toUInt64 :=
        ho' ▸ eval_at_frame hF1 a hn.off (v (pfx ++ "i")) m hi1
      have hx1 : eval τ1 (f (v (pfx ++ "x"))) = F (σ.cell a.arr (o + m)) := by
        rw [hf]; show F (τ1.get _) = _; rw [← hτ1, State.get_set_self]
      have hrun : run (block [ld (pfx ++ "x") a.arr (a.at (v (pfx ++ "i"))),
          st a.arr (a.at (v (pfx ++ "i"))) (f (v (pfx ++ "x")))]) τ0 =
          τ1.store a.arr (o + m).toUInt64 (F (σ.cell a.arr (o + m))) := by
        rw [← hx1, ← hidx1, ← hτ1, ← hX, ← hidx0]; rfl
      rw [hrun]
      have hom : ((o + m).toUInt64).toNat = o + m := w_toNat _ (by omega)
      refine ⟨hF1.trans (Frame.store_in _ _ _ _ _ _ (by omega)), fun c hc => ?_,
        fun c hc1 hc2 => ?_⟩
      · rw [State.cell_store_self, hom]
        by_cases hcm : c = m
        · subst hcm; rw [ite_eq_left rfl]
        · rw [ite_eq_right (by omega), ← hτ1, State.cell_set, ← hτ0, State.cell_set]
          exact hd c (by omega)
      · rw [State.cell_store_self, hom, ite_eq_right (by omega), ← hτ1, State.cell_set, ← hτ0,
          State.cell_set]
        exact hr c (by omega) hc2)
  exact ⟨key.2.1, key.1⟩

theorem getElem!_map_nat (f : Poly) (g : Nat → Nat) (c : Nat) (hc : c < f.size) :
    (f.map g)[c]! = g f[c]! := by
  rw [getElem!_pos (f.map g) c (by simpa using hc), getElem!_pos f c hc]; simp

theorem polyOf_map {σ τ : State} {A : Arr} {o : Nat} (F : Word → Word) (g : Nat → Nat)
    (h : ∀ c < 256, τ.cell A (o + c) = F (σ.cell A (o + c)))
    (hg : ∀ c < 256, (F (σ.cell A (o + c))).toNat = g (σ.cell A (o + c)).toNat) :
    polyOf τ A o = (polyOf σ A o).map g := by
  apply poly_ext _ _ (size_polyOf _ _ _) (by simp [size_polyOf])
  intro c hc
  rw [getElem!_map_nat _ _ _ (by rw [size_polyOf]; exact hc), polyOf_get _ _ _ _ hc,
    polyOf_get _ _ _ _ hc, h c hc, hg c hc]

theorem compress_lt (d x : Nat) : compress d x < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)

theorem decompress_lt (d : Nat) (hd : d ∈ [1, 4, 5, 10, 11]) (y : Nat) (hy : y < 2 ^ d) :
    decompress d y < q := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  unfold decompress
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp only [q] at hy ⊢ <;> omega

/-- **Target 5a.** Compress_d on each coefficient, in place. -/
theorem run_compressS (pfx : String) (d : Nat) (hd : d ∈ [1, 4, 5, 10, 11]) (a : Loc)
    (hn : MapNames pfx a) (σ : State) (ho : Loc.base σ a + 256 < 2 ^ 64)
    (hcf : IsCoeffs σ a.arr (Loc.base σ a)) :
    polyOf (run (KemImpl.MLKEM.compressS pfx d a) σ) a.arr (Loc.base σ a) =
      (polyOf σ a.arr (Loc.base σ a)).map (compress d) ∧
    (∀ c < 256, ((run (KemImpl.MLKEM.compressS pfx d a) σ).cell a.arr (Loc.base σ a + c)).toNat
      < 2 ^ d) ∧
    Frame σ (run (KemImpl.MLKEM.compressS pfx d a) σ) (mapVars pfx) a.arr (Loc.base σ a) := by
  obtain ⟨h1, h2⟩ : (∀ c < 256, (run (KemImpl.MLKEM.compressS pfx d a) σ).cell a.arr
      (Loc.base σ a + c) = KemImpl.MLKEM.compressW d (σ.cell a.arr (Loc.base σ a + c))) ∧
      Frame σ (run (KemImpl.MLKEM.compressS pfx d a) σ) (mapVars pfx) a.arr (Loc.base σ a) :=
    run_mapS pfx (KemImpl.MLKEM.compressE d) (KemImpl.MLKEM.compressW d)
      (fun _ _ => rfl) a hn σ ho
  refine ⟨polyOf_map _ _ h1 (fun c hc => KemImpl.MLKEM.compressW_spec d hd _ (hcf c hc)),
    fun c hc => ?_, h2⟩
  rw [h1 c hc, KemImpl.MLKEM.compressW_spec d hd _ (hcf c hc)]
  exact compress_lt _ _

/-- **Target 5b.** Decompress_d on each coefficient, in place. -/
theorem run_decompressS (pfx : String) (d : Nat) (hd : d ∈ [1, 4, 5, 10, 11]) (a : Loc)
    (hn : MapNames pfx a) (σ : State) (ho : Loc.base σ a + 256 < 2 ^ 64)
    (hc : ∀ c < 256, (σ.cell a.arr (Loc.base σ a + c)).toNat < 2 ^ d) :
    polyOf (run (KemImpl.MLKEM.decompressS pfx d a) σ) a.arr (Loc.base σ a) =
      (polyOf σ a.arr (Loc.base σ a)).map (decompress d) ∧
    IsCoeffs (run (KemImpl.MLKEM.decompressS pfx d a) σ) a.arr (Loc.base σ a) ∧
    Frame σ (run (KemImpl.MLKEM.decompressS pfx d a) σ) (mapVars pfx) a.arr (Loc.base σ a) := by
  obtain ⟨h1, h2⟩ : (∀ c < 256, (run (KemImpl.MLKEM.decompressS pfx d a) σ).cell a.arr
      (Loc.base σ a + c) = KemImpl.MLKEM.decompressW d (σ.cell a.arr (Loc.base σ a + c))) ∧
      Frame σ (run (KemImpl.MLKEM.decompressS pfx d a) σ) (mapVars pfx) a.arr (Loc.base σ a) :=
    run_mapS pfx (KemImpl.MLKEM.decompressE d) (KemImpl.MLKEM.decompressW d)
      (fun _ _ => rfl) a hn σ ho
  refine ⟨polyOf_map _ _ h1 (fun c hc' => KemImpl.MLKEM.decompressW_spec d hd _ (hc c hc')),
    fun c hc' => ?_, h2⟩
  rw [h1 c hc', KemImpl.MLKEM.decompressW_spec d hd _ (hc c hc')]
  exact decompress_lt d hd _ (hc c hc')

/-! ## Coefficient-wise sums -/

def zipVars (pfx : String) : List Var := [pfx ++ "i", pfx ++ "x", pfx ++ "y", pfx ++ "u"]

/-- The offsets of the three polynomials read no variable `zipS` writes. -/
structure ZipNames (pfx : String) (a b dst : Loc) : Prop where
  offA : ∀ x ∈ a.off.vars, x ∉ zipVars pfx
  offB : ∀ x ∈ b.off.vars, x ∉ zipVars pfx
  offD : ∀ x ∈ dst.off.vars, x ∉ zipVars pfx

theorem run_zipS (pfx : String) (f : Exp → Exp → Exp) (F : Word → Word → Word)
    (hf : ∀ τ e₁ e₂, eval τ (f e₁ e₂) = F (eval τ e₁) (eval τ e₂)) (a b dst : Loc)
    (hn : ZipNames pfx a b dst) (σ : State)
    (hoa : Loc.base σ a + 256 < 2 ^ 64) (hob : Loc.base σ b + 256 < 2 ^ 64)
    (hod : Loc.base σ dst + 256 < 2 ^ 64)
    (hA : a.arr ≠ dst.arr ∨ Loc.base σ a = Loc.base σ dst)
    (hB : b.arr ≠ dst.arr ∨ Loc.base σ b = Loc.base σ dst) :
    (∀ c < 256, (run (KemImpl.MLKEM.zipS pfx f a b dst) σ).cell dst.arr (Loc.base σ dst + c) =
      KemImpl.MLKEM.csubqW
        (F (σ.cell a.arr (Loc.base σ a + c)) (σ.cell b.arr (Loc.base σ b + c)))) ∧
    Frame σ (run (KemImpl.MLKEM.zipS pfx f a b dst) σ) (zipVars pfx) dst.arr
      (Loc.base σ dst) := by
  generalize hoa' : Loc.base σ a = oa at hoa hA
  generalize hob' : Loc.base σ b = ob at hob hB
  generalize hod' : Loc.base σ dst = od at hod hA hB
  have key := run_forR (pfx ++ "i") (cst 256)
    (block [ld (pfx ++ "x") a.arr (a.at (v (pfx ++ "i"))),
      ld (pfx ++ "y") b.arr (b.at (v (pfx ++ "i"))),
      pfx ++ "u" ::= f (v (pfx ++ "x")) (v (pfx ++ "y")),
      st dst.arr (dst.at (v (pfx ++ "i"))) (KemImpl.MLKEM.csubqE (v (pfx ++ "u")))]) σ 256
    (by decide) rfl
    (fun m τ => Frame σ τ (zipVars pfx) dst.arr od ∧
      (∀ c < m, τ.cell dst.arr (od + c) =
        KemImpl.MLKEM.csubqW (F (σ.cell a.arr (oa + c)) (σ.cell b.arr (ob + c)))) ∧
      (∀ c, m ≤ c → c < 256 → τ.cell dst.arr (od + c) = σ.cell dst.arr (od + c)))
    ⟨Frame.refl _ _ _ _, fun c hc => absurd hc (Nat.not_lt_zero c), fun _ _ _ => rfl⟩
    (by
      intro m hm τ ⟨hF, hd, hr⟩
      have rd : ∀ (A : Arr) (o : Nat), (A ≠ dst.arr ∨ o = od) →
          τ.cell A (o + m) = σ.cell A (o + m) := by
        intro A o h
        rcases h with h | h
        · exact hF.cell_ne A h _
        · by_cases hA' : A = dst.arr
          · subst hA' h; exact hr m (Nat.le_refl _) hm
          · exact hF.cell_ne A hA' _
      generalize hτ0 : τ.set (pfx ++ "i") m.toUInt64 = τ0
      have hF0 : Frame σ τ0 (zipVars pfx) dst.arr od :=
        hτ0 ▸ hF.trans (Frame.set_var _ _ _ _ _ _ (by simp [zipVars]))
      have hi0 : τ0.get (pfx ++ "i") = m.toUInt64 := by rw [← hτ0, State.get_set_self]
      have ia0 : eval τ0 (a.at (v (pfx ++ "i"))) = (oa + m).toUInt64 :=
        hoa' ▸ eval_at_frame hF0 a hn.offA (v (pfx ++ "i")) m hi0
      have hX : τ0.load a.arr (oa + m).toUInt64 = σ.cell a.arr (oa + m) := by
        rw [State.load_eq_cell, w_toNat _ (by omega), ← hτ0, State.cell_set]
        exact rd _ _ hA
      generalize hτ1 : τ0.set (pfx ++ "x") (σ.cell a.arr (oa + m)) = τ1
      have hF1 : Frame σ τ1 (zipVars pfx) dst.arr od :=
        hτ1 ▸ hF0.trans (Frame.set_var _ _ _ _ _ _ (by simp [zipVars]))
      have hi1 : τ1.get (pfx ++ "i") = m.toUInt64 := by
        rw [← hτ1, State.get_set_ne _ _ _ _ (by sne), hi0]
      have ib1 : eval τ1 (b.at (v (pfx ++ "i"))) = (ob + m).toUInt64 :=
        hob' ▸ eval_at_frame hF1 b hn.offB (v (pfx ++ "i")) m hi1
      have hY : τ1.load b.arr (ob + m).toUInt64 = σ.cell b.arr (ob + m) := by
        rw [State.load_eq_cell, w_toNat _ (by omega), ← hτ1, State.cell_set, ← hτ0,
          State.cell_set]
        exact rd _ _ hB
      generalize hτ2 : τ1.set (pfx ++ "y") (σ.cell b.arr (ob + m)) = τ2
      have hF2 : Frame σ τ2 (zipVars pfx) dst.arr od :=
        hτ2 ▸ hF1.trans (Frame.set_var _ _ _ _ _ _ (by simp [zipVars]))
      have hU : eval τ2 (f (v (pfx ++ "x")) (v (pfx ++ "y"))) =
          F (σ.cell a.arr (oa + m)) (σ.cell b.arr (ob + m)) := by
        rw [hf]
        show F (τ2.get _) (τ2.get _) = _
        rw [← hτ2, State.get_set_self, State.get_set_ne _ _ _ _ (by sne), ← hτ1,
          State.get_set_self]
      generalize hτ3 : τ2.set (pfx ++ "u") (F (σ.cell a.arr (oa + m)) (σ.cell b.arr (ob + m)))
        = τ3
      have hF3 : Frame σ τ3 (zipVars pfx) dst.arr od :=
        hτ3 ▸ hF2.trans (Frame.set_var _ _ _ _ _ _ (by simp [zipVars]))
      have hi3 : τ3.get (pfx ++ "i") = m.toUInt64 := by
        rw [← hτ3, State.get_set_ne _ _ _ _ (by sne), ← hτ2, State.get_set_ne _ _ _ _ (by sne),
          hi1]
      have id3 : eval τ3 (dst.at (v (pfx ++ "i"))) = (od + m).toUInt64 :=
        hod' ▸ eval_at_frame hF3 dst hn.offD (v (pfx ++ "i")) m hi3
      have hV : eval τ3 (KemImpl.MLKEM.csubqE (v (pfx ++ "u"))) =
          KemImpl.MLKEM.csubqW (F (σ.cell a.arr (oa + m)) (σ.cell b.arr (ob + m))) := by
        rw [KemImpl.MLKEM.eval_csubqE]
        show KemImpl.MLKEM.csubqW (τ3.get _) = _
        rw [← hτ3, State.get_set_self]
      have hrun : run (block [ld (pfx ++ "x") a.arr (a.at (v (pfx ++ "i"))),
          ld (pfx ++ "y") b.arr (b.at (v (pfx ++ "i"))),
          pfx ++ "u" ::= f (v (pfx ++ "x")) (v (pfx ++ "y")),
          st dst.arr (dst.at (v (pfx ++ "i"))) (KemImpl.MLKEM.csubqE (v (pfx ++ "u")))]) τ0 =
          τ3.store dst.arr (od + m).toUInt64
            (KemImpl.MLKEM.csubqW (F (σ.cell a.arr (oa + m)) (σ.cell b.arr (ob + m)))) := by
        rw [← hV, ← id3, ← hτ3, ← hU, ← hτ2, ← hY, ← ib1, ← hτ1, ← hX, ← ia0]; rfl
      rw [hrun]
      have hom : ((od + m).toUInt64).toNat = od + m := w_toNat _ (by omega)
      have c3 : ∀ j, τ3.cell dst.arr j = τ.cell dst.arr j := fun j => by
        rw [← hτ3, State.cell_set, ← hτ2, State.cell_set, ← hτ1, State.cell_set, ← hτ0,
          State.cell_set]
      refine ⟨hF3.trans (Frame.store_in _ _ _ _ _ _ (by omega)), fun c hc => ?_,
        fun c hc1 hc2 => ?_⟩
      · rw [State.cell_store_self, hom]
        by_cases hcm : c = m
        · subst hcm; rw [ite_eq_left rfl]
        · rw [ite_eq_right (by omega), c3]
          exact hd c (by omega)
      · rw [State.cell_store_self, hom, ite_eq_right (by omega), c3]
        exact hr c (by omega) hc2)
  exact ⟨key.2.1, key.1⟩

theorem polyAdd_get (f g : Poly) (c : Nat) (hc : c < 256) :
    (polyAdd f g)[c]! = (f[c]! + g[c]!) % q := by
  unfold polyAdd
  rw [getElem!_pos _ c (by simpa using hc)]; simp

theorem polySub_get (f g : Poly) (c : Nat) (hc : c < 256) :
    (polySub f g)[c]! = (f[c]! + q - g[c]!) % q := by
  unfold polySub
  rw [getElem!_pos _ c (by simpa using hc)]; simp

theorem size_polyAdd (f g : Poly) : (polyAdd f g).size = 256 := by simp [polyAdd]
theorem size_polySub (f g : Poly) : (polySub f g).size = 256 := by simp [polySub]

/-- **Target 4a.** `dst := a + b`, for canonical inputs; each input is in a different array
from `dst` or at the same base. -/
theorem run_addS (pfx : String) (a b dst : Loc) (hn : ZipNames pfx a b dst) (σ : State)
    (hoa : Loc.base σ a + 256 < 2 ^ 64) (hob : Loc.base σ b + 256 < 2 ^ 64)
    (hod : Loc.base σ dst + 256 < 2 ^ 64)
    (hA : a.arr ≠ dst.arr ∨ Loc.base σ a = Loc.base σ dst)
    (hB : b.arr ≠ dst.arr ∨ Loc.base σ b = Loc.base σ dst)
    (ha : IsCoeffs σ a.arr (Loc.base σ a)) (hb : IsCoeffs σ b.arr (Loc.base σ b)) :
    polyOf (run (KemImpl.MLKEM.addS pfx a b dst) σ) dst.arr (Loc.base σ dst) =
      polyAdd (polyOf σ a.arr (Loc.base σ a)) (polyOf σ b.arr (Loc.base σ b)) ∧
    IsCoeffs (run (KemImpl.MLKEM.addS pfx a b dst) σ) dst.arr (Loc.base σ dst) ∧
    Frame σ (run (KemImpl.MLKEM.addS pfx a b dst) σ) (zipVars pfx) dst.arr (Loc.base σ dst) := by
  obtain ⟨h1, h2⟩ : (∀ c < 256, (run (KemImpl.MLKEM.addS pfx a b dst) σ).cell dst.arr
      (Loc.base σ dst + c) = KemImpl.MLKEM.csubqW
        (σ.cell a.arr (Loc.base σ a + c) + σ.cell b.arr (Loc.base σ b + c))) ∧
      Frame σ (run (KemImpl.MLKEM.addS pfx a b dst) σ) (zipVars pfx) dst.arr (Loc.base σ dst) :=
    run_zipS pfx (fun x y => x + y) (fun x y => x + y) (fun _ _ _ => rfl)
      a b dst hn σ hoa hob hod hA hB
  have hv : ∀ c < 256, ((run (KemImpl.MLKEM.addS pfx a b dst) σ).cell dst.arr
      (Loc.base σ dst + c)).toNat =
      ((σ.cell a.arr (Loc.base σ a + c)).toNat + (σ.cell b.arr (Loc.base σ b + c)).toNat) % q := by
    intro c hc
    have ea : (σ.cell a.arr (Loc.base σ a + c)).toNat < 3329 := ha c hc
    have eb : (σ.cell b.arr (Loc.base σ b + c)).toNat < 3329 := hb c hc
    rw [h1 c hc, csubqW_nat _ (by rw [toNat_add_lt _ _ (by omega)]; simp only [q]; omega),
      toNat_add_lt _ _ (by omega)]
  have hp : polyOf (run (KemImpl.MLKEM.addS pfx a b dst) σ) dst.arr (Loc.base σ dst) =
      polyAdd (polyOf σ a.arr (Loc.base σ a)) (polyOf σ b.arr (Loc.base σ b)) := by
    apply poly_ext _ _ (size_polyOf _ _ _) (size_polyAdd _ _)
    intro c hc
    rw [polyAdd_get _ _ _ hc, polyOf_get _ _ _ _ hc, polyOf_get _ _ _ _ hc,
      polyOf_get _ _ _ _ hc, hv c hc]
  exact ⟨hp, fun c hc => by rw [hv c hc]; exact Nat.mod_lt _ (by decide), h2⟩

/-- **Target 4b.** `dst := a − b`, for canonical inputs; each input is in a different array
from `dst` or at the same base. -/
theorem run_subS (pfx : String) (a b dst : Loc) (hn : ZipNames pfx a b dst) (σ : State)
    (hoa : Loc.base σ a + 256 < 2 ^ 64) (hob : Loc.base σ b + 256 < 2 ^ 64)
    (hod : Loc.base σ dst + 256 < 2 ^ 64)
    (hA : a.arr ≠ dst.arr ∨ Loc.base σ a = Loc.base σ dst)
    (hB : b.arr ≠ dst.arr ∨ Loc.base σ b = Loc.base σ dst)
    (ha : IsCoeffs σ a.arr (Loc.base σ a)) (hb : IsCoeffs σ b.arr (Loc.base σ b)) :
    polyOf (run (KemImpl.MLKEM.subS pfx a b dst) σ) dst.arr (Loc.base σ dst) =
      polySub (polyOf σ a.arr (Loc.base σ a)) (polyOf σ b.arr (Loc.base σ b)) ∧
    IsCoeffs (run (KemImpl.MLKEM.subS pfx a b dst) σ) dst.arr (Loc.base σ dst) ∧
    Frame σ (run (KemImpl.MLKEM.subS pfx a b dst) σ) (zipVars pfx) dst.arr (Loc.base σ dst) := by
  obtain ⟨h1, h2⟩ : (∀ c < 256, (run (KemImpl.MLKEM.subS pfx a b dst) σ).cell dst.arr
      (Loc.base σ dst + c) = KemImpl.MLKEM.csubqW
        (σ.cell a.arr (Loc.base σ a + c) + 3329 - σ.cell b.arr (Loc.base σ b + c))) ∧
      Frame σ (run (KemImpl.MLKEM.subS pfx a b dst) σ) (zipVars pfx) dst.arr (Loc.base σ dst) :=
    run_zipS pfx (fun x y => x + KemImpl.MLKEM.qE - y)
      (fun x y => x + 3329 - y) (fun _ _ _ => rfl) a b dst hn σ hoa hob hod hA hB
  have hv : ∀ c < 256, ((run (KemImpl.MLKEM.subS pfx a b dst) σ).cell dst.arr
      (Loc.base σ dst + c)).toNat =
      ((σ.cell a.arr (Loc.base σ a + c)).toNat + q - (σ.cell b.arr (Loc.base σ b + c)).toNat)
        % q := by
    intro c hc
    have ea : (σ.cell a.arr (Loc.base σ a + c)).toNat < 3329 := ha c hc
    have eb : (σ.cell b.arr (Loc.base σ b + c)).toNat < 3329 := hb c hc
    have e1 : ((σ.cell a.arr (Loc.base σ a + c)) + 3329).toNat =
        (σ.cell a.arr (Loc.base σ a + c)).toNat + 3329 := toNat_add_lt _ _ (by simp; omega)
    have e2 : ((σ.cell a.arr (Loc.base σ a + c)) + 3329 - σ.cell b.arr (Loc.base σ b + c)).toNat
        = (σ.cell a.arr (Loc.base σ a + c)).toNat + 3329 -
          (σ.cell b.arr (Loc.base σ b + c)).toNat := by
      rw [toNat_sub_le _ _ (by rw [e1]; omega), e1]
    rw [h1 c hc, csubqW_nat _ (by rw [e2]; simp only [q]; omega), e2]
    rfl
  have hp : polyOf (run (KemImpl.MLKEM.subS pfx a b dst) σ) dst.arr (Loc.base σ dst) =
      polySub (polyOf σ a.arr (Loc.base σ a)) (polyOf σ b.arr (Loc.base σ b)) := by
    apply poly_ext _ _ (size_polyOf _ _ _) (size_polySub _ _)
    intro c hc
    rw [polySub_get _ _ _ hc, polyOf_get _ _ _ _ hc, polyOf_get _ _ _ _ hc,
      polyOf_get _ _ _ _ hc, hv c hc]
  exact ⟨hp, fun c hc => by rw [hv c hc]; exact Nat.mod_lt _ (by decide), h2⟩

end KemImpl.Correct.PolyProof
