import KemImpl.Correct.KpkeKeyGen

/-!
# ML-KEM.KeyGen_internal (`keyGenS`)

`run_keyGenS`: for any prefix and any places `d z ek dk` with constant offsets, `keyGenS` writes
`(keyGenInternal p d z).1` at `ek` and `.2` at `dk`.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt kpkeKeyGenS keyGenS copyS sha3_512S sha3_256S tablesS
  sampleBlocks sampleFuel)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base GenMatrixOK)
open KemImpl.Correct.Sponge (SpongeNames run_sha3_512S run_sha3_256S)
open KemImpl.Correct.Codec (CopyNames run_copyS)

theorem G_fst (c : Bytes) : (G c).1 = (KemSpec.Keccak.sha3_512 c).extract 0 32 := rfl
theorem G_snd (c : Bytes) : (G c).2 = (KemSpec.Keccak.sha3_512 c).extract 32 64 := rfl

theorem keyGenInternal_eq (p : Params) (d z ρ s : Bytes) (hρ : (G (d.push p.k.toUInt8)).1 = ρ)
    (hs : (G (d.push p.k.toUInt8)).2 = s) :
    keyGenInternal p d z = (encodeVec 12 (kgVecs p ρ s).1 ++ ρ,
      encodeVec 12 (kgVecs p ρ s).2 ++ (encodeVec 12 (kgVecs p ρ s).1 ++ ρ) ++
        KemSpec.Keccak.sha3_256 (encodeVec 12 (kgVecs p ρ s).1 ++ ρ) ++ z) := by
  unfold keyGenInternal; rw [kpkeKeyGen_eq, hρ, hs] <;> rfl

/-- `64` bytes of `SHA3-512` output read as `G`'s two halves. -/
theorem G_halves (τ : State) (A : Arr) (c : Bytes) (h : bytesOf τ A 0 64 = KemSpec.Keccak.sha3_512 c) :
    (G c).1 = bytesOf τ A 0 32 ∧ (G c).2 = bytesOf τ A 32 32 := by
  have e1 := bytesOf_extract τ A 0 64 0 32 (by omega) (by omega)
  have e2 := bytesOf_extract τ A 0 64 32 64 (by omega) (by omega)
  rw [h] at e1 e2
  exact ⟨e1, e2⟩

theorem run_st' (A : Arr) (i e : Exp) (τ : State) :
    run (st A i e) τ = τ.store A (eval τ i) (eval τ e) := rfl

theorem arr_store_ne (τ : State) (a b : Arr) (i w : Word) (h : a ≠ b) :
    (τ.store a i w).arr b = τ.arr b := by
  rw [State.arr_store, ite_eq_right h]

/-- Names for `keyGenS p pfx d z ek dk`. -/
structure KeyGenNames (p : Params) (pfx : String) (d z ek dk : Loc) : Prop where
  c1 : CopyNames (pfx ++ "c") ⟨pfx ++ "gi", 0⟩ d
  h1 : SpongeNames (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") (pfx ++ "go") 0 0
  kg : KgNames p (pfx ++ "K") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G")
    ⟨pfx ++ "go", 0⟩ ⟨pfx ++ "go", 32⟩ ek dk
  c2 : CopyNames (pfx ++ "c") (ek.plusN (384 * p.k)) ⟨pfx ++ "go", 0⟩
  c3 : CopyNames (pfx ++ "c") (dk.plusN (384 * p.k)) ek
  h2 : SpongeNames (pfx ++ "H") (pfx ++ "HS") ek.arr dk.arr ek.off (dk.at (cst (768 * p.k + 32)))
  c4 : CopyNames (pfx ++ "c") (dk.plusN (768 * p.k + 64)) z
  dA : ∀ a ∈ [pfx ++ "Z", pfx ++ "G"], d.arr ≠ a
  zA : ∀ a ∈ [pfx ++ "Z", pfx ++ "G", pfx ++ "gi", pfx ++ "HS", pfx ++ "go",
    pfx ++ "H" ++ "f" ++ "RC", ek.arr], z.arr ≠ a
  zK : z.arr ∉ (kpkeKeyGenS p (pfx ++ "K") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G")
    ⟨pfx ++ "go", 0⟩ ⟨pfx ++ "go", 32⟩ ek dk).wa
  goK : pfx ++ "go" ∉ (kpkeKeyGenS p (pfx ++ "K") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z")
    (pfx ++ "G") ⟨pfx ++ "go", 0⟩ ⟨pfx ++ "go", 32⟩ ek dk).wa
  ZA : ∀ a ∈ [pfx ++ "gi", pfx ++ "HS", pfx ++ "go", pfx ++ "H" ++ "f" ++ "RC"], pfx ++ "Z" ≠ a
  ΓA : ∀ a ∈ [pfx ++ "gi", pfx ++ "HS", pfx ++ "go", pfx ++ "H" ++ "f" ++ "RC"], pfx ++ "G" ≠ a
  ekdk : ek.arr ≠ dk.arr
  dOff : d.off.vars = []
  zOff : z.off.vars = []
  ekOff : ek.off.vars = []
  dkOff : dk.off.vars = []

theorem keyGenS_eq (p : Params) (pfx : String) (d z ek dk : Loc) :
    keyGenS p pfx d z ek dk = block [
      tablesS (pfx ++ "Z") (pfx ++ "G"),
      copyS (pfx ++ "c") ⟨pfx ++ "gi", 0⟩ d 32,
      st (pfx ++ "gi") 32 (cst p.k),
      sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 33 (pfx ++ "go") 0,
      kpkeKeyGenS p (pfx ++ "K") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G")
        ⟨pfx ++ "go", 0⟩ ⟨pfx ++ "go", 32⟩ ek dk,
      copyS (pfx ++ "c") (ek.plusN (384 * p.k)) ⟨pfx ++ "go", 0⟩ 32,
      copyS (pfx ++ "c") (dk.plusN (384 * p.k)) ek (384 * p.k + 32),
      sha3_256S (pfx ++ "H") (pfx ++ "HS") ek.arr ek.off (384 * p.k + 32) dk.arr
        (dk.at (cst (768 * p.k + 32))),
      copyS (pfx ++ "c") (dk.plusN (768 * p.k + 64)) z 32] := rfl

/-- **ML-KEM.KeyGen_internal**: `keyGenS` writes `ek` (`384k + 32` bytes) and `dk`
(`768k + 96` bytes) of `keyGenInternal p d z`, for `d` and `z` the 32 bytes at `d` and `z`. -/
theorem run_keyGenS (p : Params) (hp : ParamsOK p) (pfx : String) (d z ek dk : Loc)
    (hn : KeyGenNames p pfx d z ek dk)
    (hG : GenMatrixOK (pfx ++ "K" ++ "a") p.k (pfx ++ "K" ++ "A")) (σ : State)
    (hbd : Loc.base σ d + 32 < 2 ^ 50) (hbz : Loc.base σ z + 32 < 2 ^ 50)
    (hbe : Loc.base σ ek + 384 * p.k + 32 < 2 ^ 50) (hbk : Loc.base σ dk + 768 * p.k + 96 < 2 ^ 50)
    (hd : IsBytes σ d.arr (Loc.base σ d) 32) (hz : IsBytes σ z.arr (Loc.base σ z) 32)
    (hW : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (G ((bytesOf σ d.arr (Loc.base σ d) 32).push p.k.toUInt8)).1) :
    bytesOf (run (keyGenS p pfx d z ek dk) σ) ek.arr (Loc.base σ ek) (384 * p.k + 32) =
      (keyGenInternal p (bytesOf σ d.arr (Loc.base σ d) 32) (bytesOf σ z.arr (Loc.base σ z) 32)).1 ∧
    bytesOf (run (keyGenS p pfx d z ek dk) σ) dk.arr (Loc.base σ dk) (768 * p.k + 96) =
      (keyGenInternal p (bytesOf σ d.arr (Loc.base σ d) 32) (bytesOf σ z.arr (Loc.base σ z) 32)).2 ∧
    IsBytes (run (keyGenS p pfx d z ek dk) σ) ek.arr (Loc.base σ ek) (384 * p.k + 32) ∧
    IsBytes (run (keyGenS p pfx d z ek dk) σ) dk.arr (Loc.base σ dk) (768 * p.k + 96) := by
  obtain ⟨c1, h1, kg, c2, c3, h2, c4, dA, zA, zK, goK, ZA, ΓA, ekdk, dOff, zOff, ekOff, dkOff⟩ := hn
  have hk4 := hp.k4
  have bD := fun τ => base_const d dOff σ τ
  have bE := fun τ => base_const ek ekOff σ τ
  have bK := fun τ => base_const dk dkOff σ τ
  have bZ := fun τ => base_const z zOff σ τ
  have hZG : pfx ++ "Z" ≠ pfx ++ "G" := by sne
  have zZ := zA (pfx ++ "Z") (by simp)
  have zG := zA (pfx ++ "G") (by simp)
  have zgi := zA (pfx ++ "gi") (by simp)
  have zHS := zA (pfx ++ "HS") (by simp)
  have zgo := zA (pfx ++ "go") (by simp)
  have zRC := zA (pfx ++ "H" ++ "f" ++ "RC") (by simp)
  have zek := zA ek.arr (by simp)
  have zdk : dk.arr ≠ z.arr := c4.arrs
  have ekgo : ek.arr ≠ pfx ++ "go" := c2.arrs
  have ekHS : ek.arr ≠ pfx ++ "HS" := h2.inS
  have ekRC : ek.arr ≠ pfx ++ "H" ++ "f" ++ "RC" := h2.inRC
  rw [keyGenS_eq]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  -- tables
  obtain ⟨T1, T2, -, -, T5, -⟩ := PolyProof.run_tablesS (pfx ++ "Z") (pfx ++ "G") hZG σ
  generalize run (tablesS (pfx ++ "Z") (pfx ++ "G")) σ = σ1 at T1 T2 T5
  have d1 : σ1.arr d.arr = σ.arr d.arr := T5 _ (dA _ (by simp)) (dA _ (by simp))
  have z1 : σ1.arr z.arr = σ.arr z.arr := T5 _ zZ zG
  -- d into Gi
  obtain ⟨C1, -, -, C4⟩ := run_copyS (pfx ++ "c") ⟨pfx ++ "gi", 0⟩ d 32 c1 σ1
    (by rw [bD]; omega) (by rw [base_zero]; omega)
  rw [base_zero, bD] at C1
  simp only [] at C1 C4
  generalize run (copyS (pfx ++ "c") ⟨pfx ++ "gi", 0⟩ d 32) σ1 = σ2 at C1 C4
  -- k into Gi[32]
  rw [run_st']
  have e32 : (eval σ2 (32 : Exp)).toNat = 32 := rfl
  have ekv : eval σ2 (cst p.k) = p.k.toUInt64 := rfl
  have S3c : ∀ j, (σ2.store (pfx ++ "gi") (eval σ2 32) (eval σ2 (cst p.k))).cell (pfx ++ "gi") j =
      if j = 32 then p.k.toUInt64 else σ2.cell (pfx ++ "gi") j := fun j => by
    rw [State.cell_store_self, e32, ekv]
  have S3a : ∀ a, a ≠ pfx ++ "gi" →
      (σ2.store (pfx ++ "gi") (eval σ2 32) (eval σ2 (cst p.k))).arr a = σ2.arr a :=
    fun a ha => arr_store_ne _ _ _ _ _ (Ne.symm ha)
  have G3a : bytesOf (σ2.store (pfx ++ "gi") (eval σ2 32) (eval σ2 (cst p.k))) (pfx ++ "gi") 0 33 =
      (bytesOf σ d.arr (Loc.base σ d) 32).push p.k.toUInt8 := by
    have e := bytesOf_push (σ2.store (pfx ++ "gi") (eval σ2 32) (eval σ2 (cst p.k))) (pfx ++ "gi") 0 32
    rw [show (32 + 1 : Nat) = 33 from rfl] at e
    have e2 : bytesOf (σ2.store (pfx ++ "gi") (eval σ2 32) (eval σ2 (cst p.k))) (pfx ++ "gi") 0 32 =
        bytesOf σ1 d.arr (Loc.base σ d) 32 := bytesOf_congr' fun i hi => by
      rw [S3c, ite_eq_right (show ¬ (0 + i = 32) by omega)]
      exact C1 i hi
    rw [e, S3c, ite_eq_left (show 0 + 32 = 32 from rfl), toUInt8_toUInt64, e2, bytesOf_of_arr d1]
  have G3b : IsBytes (σ2.store (pfx ++ "gi") (eval σ2 32) (eval σ2 (cst p.k))) (pfx ++ "gi") 0 33 := by
    intro i hi
    rw [S3c]
    by_cases h : 0 + i = 32
    · rw [ite_eq_left h, w_toNat p.k (by omega)]; omega
    · rw [ite_eq_right h, C1 i (by omega), cell_of_arr d1]
      exact hd i (by omega)
  generalize σ2.store (pfx ++ "gi") (eval σ2 32) (eval σ2 (cst p.k)) = σ3 at S3a G3a G3b
  -- G
  obtain ⟨S1, S2, -, S4, -⟩ := run_sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 33
    (pfx ++ "go") 0 σ3 h1 (by rw [eval_zero_toNat]; omega) (by rw [eval_zero_toNat]; omega)
    (by omega) G3b
  rw [eval_zero_toNat, G3a] at S1
  rw [eval_zero_toNat] at S2
  generalize run (sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 33 (pfx ++ "go") 0) σ3 = σ4
    at S1 S2 S4
  obtain ⟨hρ, hs⟩ := G_halves σ4 (pfx ++ "go") _ S1
  have hZ4 : σ4.arr (pfx ++ "Z") = σ1.arr (pfx ++ "Z") := by
    rw [S4 _ (ZA _ (by simp)) (ZA _ (by simp)) (ZA _ (by simp)), S3a _ (ZA _ (by simp)),
      C4 _ (ZA _ (by simp))]
  have hΓ4 : σ4.arr (pfx ++ "G") = σ1.arr (pfx ++ "G") := by
    rw [S4 _ (ΓA _ (by simp)) (ΓA _ (by simp)) (ΓA _ (by simp)), S3a _ (ΓA _ (by simp)),
      C4 _ (ΓA _ (by simp))]
  have z4 : σ4.arr z.arr = σ.arr z.arr := by
    rw [S4 _ zHS zgo zRC, S3a _ zgi, C4 _ zgi, z1]
  -- K-PKE.KeyGen
  obtain ⟨K1, K2, K3, K4⟩ := run_kpkeKeyGenS p hp (pfx ++ "K") (pfx ++ "H") (pfx ++ "HS")
    (pfx ++ "Z") (pfx ++ "G") ⟨pfx ++ "go", 0⟩ ⟨pfx ++ "go", 32⟩ ek dk kg hG σ4
    (fun i hi => by rw [cell_of_arr hZ4]; exact T1 i hi)
    (fun i hi => by rw [cell_of_arr hΓ4]; exact T2 i hi)
    (by rw [base_zero]; omega) (show 32 + 32 < 2 ^ 50 by omega)
    (by rw [bE]; omega) (by rw [bK]; omega)
    (fun i hi => S2 i (by omega))
    (fun i hi => by have := S2 (32 + i) (by omega); rw [Nat.zero_add] at this; exact this)
    (by show MatrixWithin _ p.k (bytesOf σ4 (pfx ++ "go") 0 32); rw [← hρ]; exact hW)
  have b32 : Loc.base σ4 ⟨pfx ++ "go", 32⟩ = 32 := rfl
  simp only [base_zero, b32, bE σ4, bK σ4] at K1 K2 K3 K4
  have go5 : (run (kpkeKeyGenS p (pfx ++ "K") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G")
      ⟨pfx ++ "go", 0⟩ ⟨pfx ++ "go", 32⟩ ek dk) σ4).arr (pfx ++ "go") = σ4.arr (pfx ++ "go") :=
    run_arr_of_not_mem _ _ goK σ4
  have z5 : (run (kpkeKeyGenS p (pfx ++ "K") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G")
      ⟨pfx ++ "go", 0⟩ ⟨pfx ++ "go", 32⟩ ek dk) σ4).arr z.arr = σ4.arr z.arr :=
    run_arr_of_not_mem _ _ zK σ4
  generalize run (kpkeKeyGenS p (pfx ++ "K") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G")
    ⟨pfx ++ "go", 0⟩ ⟨pfx ++ "go", 32⟩ ek dk) σ4 = σ5 at K1 K2 K3 K4 go5 z5
  generalize hρv : bytesOf σ4 (pfx ++ "go") 0 32 = ρ at hρ K1 K3
  generalize hsv : bytesOf σ4 (pfx ++ "go") 32 32 = sv at hs K1 K3
  -- ρ after t̂
  have hbEp : ∀ τ, Loc.base τ (ek.plusN (384 * p.k)) = Loc.base σ ek + 384 * p.k := fun τ => by
    rw [base_plusN _ _ _ (by rw [bE]; omega), bE]
  obtain ⟨E1, -, E3, E4⟩ := run_copyS (pfx ++ "c") (ek.plusN (384 * p.k)) ⟨pfx ++ "go", 0⟩ 32 c2 σ5
    (by rw [base_zero]; omega) (by rw [hbEp]; omega)
  rw [hbEp, base_zero] at E1
  rw [hbEp] at E3
  simp only [loc_plusN_arr] at E1 E3 E4
  generalize run (copyS (pfx ++ "c") (ek.plusN (384 * p.k)) ⟨pfx ++ "go", 0⟩ 32) σ5 = σ6 at E1 E3 E4
  have EK6 : bytesOf σ6 ek.arr (Loc.base σ ek) (384 * p.k + 32) =
      encodeVec 12 (kgVecs p ρ sv).1 ++ ρ := by
    have A1 : ∀ i < 384 * p.k, σ6.cell ek.arr (Loc.base σ ek + i) =
        σ5.cell ek.arr (Loc.base σ ek + i) := fun i hi => E3 _ (Or.inl (by omega))
    have A2 : ∀ i < 32, σ6.cell ek.arr (Loc.base σ ek + 384 * p.k + i) =
        σ5.cell (pfx ++ "go") (0 + i) := fun i hi => E1 i hi
    rw [bytesOf_append, bytesOf_congr' A1, K1, bytesOf_congr' A2, bytesOf_of_arr go5, hρv]
  have EK6b : IsBytes σ6 ek.arr (Loc.base σ ek) (384 * p.k + 32) := by
    refine isBytes_append' (fun i hi => ?_) (fun i hi => ?_)
    · rw [E3 _ (Or.inl (by omega))]; exact K2 i hi
    · rw [E1 i hi, cell_of_arr go5]; exact S2 i (by omega)
  have dk6 : σ6.arr dk.arr = σ5.arr dk.arr := E4 _ (Ne.symm ekdk)
  have z6 : σ6.arr z.arr = σ.arr z.arr := by rw [E4 _ zek, z5, z4]
  -- dk_PKE ‖ ek
  have hbKp : ∀ n, n ≤ 768 * p.k + 96 → ∀ τ, Loc.base τ (dk.plusN n) = Loc.base σ dk + n :=
    fun n hn τ => by rw [base_plusN _ _ _ (by rw [bK]; omega), bK]
  obtain ⟨F1, -, F3, F4⟩ := run_copyS (pfx ++ "c") (dk.plusN (384 * p.k)) ek (384 * p.k + 32) c3 σ6
    (by rw [bE]; omega) (by rw [hbKp (384 * p.k) (by omega)]; omega)
  rw [hbKp (384 * p.k) (by omega), bE] at F1
  rw [hbKp (384 * p.k) (by omega)] at F3
  simp only [loc_plusN_arr] at F1 F3 F4
  generalize run (copyS (pfx ++ "c") (dk.plusN (384 * p.k)) ek (384 * p.k + 32)) σ6 = σ7 at F1 F3 F4
  have ek7 : σ7.arr ek.arr = σ6.arr ek.arr := F4 _ ekdk
  have z7 : σ7.arr z.arr = σ.arr z.arr := by rw [F4 _ (Ne.symm zdk), z6]
  -- H(ek)
  have eI : (eval σ7 ek.off).toNat = Loc.base σ ek := bE σ7
  have eO : (eval σ7 (dk.at (cst (768 * p.k + 32)))).toNat = Loc.base σ dk + (768 * p.k + 32) :=
    hbKp (768 * p.k + 32) (by omega) σ7
  obtain ⟨H1, H2, H3, H4, -⟩ := run_sha3_256S (pfx ++ "H") (pfx ++ "HS") ek.arr ek.off
    (384 * p.k + 32) dk.arr (dk.at (cst (768 * p.k + 32))) σ7 h2 (by rw [eI]; omega)
    (by rw [eO]; omega) (by omega) (by rw [eI]; exact isBytes_of_arr ek7 EK6b)
  rw [eO, eI, bytesOf_of_arr ek7, EK6] at H1
  rw [eO] at H2 H3
  generalize run (sha3_256S (pfx ++ "H") (pfx ++ "HS") ek.arr ek.off (384 * p.k + 32) dk.arr
    (dk.at (cst (768 * p.k + 32)))) σ7 = σ8 at H1 H2 H3 H4
  have ek8 : σ8.arr ek.arr = σ6.arr ek.arr := by rw [H4 _ ekHS ekdk ekRC, ek7]
  have z8 : σ8.arr z.arr = σ.arr z.arr := by rw [H4 _ zHS (Ne.symm zdk) zRC, z7]
  -- z
  obtain ⟨Q1, -, Q3, Q4⟩ := run_copyS (pfx ++ "c") (dk.plusN (768 * p.k + 64)) z 32 c4 σ8
    (by rw [bZ]; omega) (by rw [hbKp (768 * p.k + 64) (by omega)]; omega)
  rw [hbKp (768 * p.k + 64) (by omega), bZ] at Q1
  rw [hbKp (768 * p.k + 64) (by omega)] at Q3
  simp only [loc_plusN_arr] at Q1 Q3 Q4
  generalize run (copyS (pfx ++ "c") (dk.plusN (768 * p.k + 64)) z 32) σ8 = σ9 at Q1 Q3 Q4
  have ek9 : σ9.arr ek.arr = σ6.arr ek.arr := by rw [Q4 _ ekdk, ek8]
  rw [keyGenInternal_eq p _ (bytesOf σ z.arr (Loc.base σ z) 32) ρ sv hρ hs]
  dsimp only
  -- the four parts of dk
  have P1 : ∀ i < 384 * p.k, σ9.cell dk.arr (Loc.base σ dk + i) = σ5.cell dk.arr (Loc.base σ dk + i) :=
    fun i hi => by
      rw [Q3 _ (Or.inl (by omega)), H3 _ (Or.inl (by omega)), F3 _ (Or.inl (by omega)),
        cell_of_arr dk6]
  have P2 : ∀ i < 384 * p.k + 32, σ9.cell dk.arr (Loc.base σ dk + 384 * p.k + i) =
      σ6.cell ek.arr (Loc.base σ ek + i) := fun i hi => by
    rw [Q3 _ (Or.inl (by omega)), H3 _ (Or.inl (by omega)), ← F1 i hi]
  have P3 : ∀ i < 32, σ9.cell dk.arr (Loc.base σ dk + (384 * p.k + (384 * p.k + 32)) + i) =
      σ8.cell dk.arr (Loc.base σ dk + (768 * p.k + 32) + i) := fun i hi => by
    rw [Q3 _ (Or.inl (by omega)),
      show Loc.base σ dk + (384 * p.k + (384 * p.k + 32)) + i = Loc.base σ dk + (768 * p.k + 32) + i
        by omega]
  have P4 : ∀ i < 32, σ9.cell dk.arr (Loc.base σ dk + (384 * p.k + (384 * p.k + 32) + 32) + i) =
      σ.cell z.arr (Loc.base σ z + i) := fun i hi => by
    rw [show Loc.base σ dk + (384 * p.k + (384 * p.k + 32) + 32) + i =
        Loc.base σ dk + (768 * p.k + 64) + i by omega, Q1 i hi, cell_of_arr z8]
  have e96 : 768 * p.k + 96 = 384 * p.k + (384 * p.k + 32) + 32 + 32 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bytesOf_of_arr ek9, EK6]
  · rw [e96, bytesOf_append, bytesOf_append, bytesOf_append, bytesOf_congr' P1, K3,
      bytesOf_congr' P2, EK6, bytesOf_congr' P3, H1, bytesOf_congr' P4]
  · exact isBytes_of_arr ek9 EK6b
  · rw [e96]
    refine isBytes_append' (isBytes_append' (isBytes_append' (fun i hi => ?_) (fun i hi => ?_))
      (fun i hi => ?_)) (fun i hi => ?_)
    · rw [P1 i hi]; exact K4 i hi
    · rw [P2 i hi]; exact EK6b i hi
    · rw [P3 i hi]; exact H2 i hi
    · rw [P4 i hi]; exact hz i hi

end KemImpl.Correct.KPKE
