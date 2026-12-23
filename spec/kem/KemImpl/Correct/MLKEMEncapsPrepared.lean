import KemImpl.Correct.MLKEMPrepared
import KemImpl.Correct.MLKEMEncaps
import KemImpl.MLKEMEncapsPrepared

/-!
# ML-KEM.Encaps_internal with `Â` given

`run_encapsAS` is `run_encapsS` for the program that reads `Â` from an array instead of sampling
it (`encapsAS`, `KemImpl/MLKEMEncapsPrepared.lean`). In place of the sampler's contract
`GenMatrixOK` and the domain condition `MatrixWithin`, it takes as a hypothesis that the array
holds `Â[i, j] = SampleNTT(ρ ‖ j ‖ i)` with coefficients below `q`, which is what `GenMatrixOK`
gives for the state `prepareEkProg` leaves, and that the steps before K-PKE.Encrypt do not write
it. The K-PKE step is `run_kpkeEncryptAS`.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt kpkeEncryptS kpkeEncryptAS encapsAS encapsHead copyS
  sha3_512S sha3_256S tablesS)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base)
open KemImpl.Correct.Sponge (SpongeNames run_sha3_512S run_sha3_256S)
open KemImpl.Correct.Codec (CopyNames run_copyS)

theorem encapsAS_eq (p : Params) (pfx : String) (ek m ct ss : Loc) :
    encapsAS p pfx ek m ct ss = block [
      tablesS (pfx ++ "Z") (pfx ++ "G"),
      copyS (pfx ++ "c") ⟨pfx ++ "gi", 0⟩ m 32,
      sha3_256S (pfx ++ "H") (pfx ++ "HS") ek.arr ek.off p.ekLen (pfx ++ "gi") 32,
      sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64 (pfx ++ "go") 0,
      kpkeEncryptAS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
        ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ct,
      copyS (pfx ++ "c") ss ⟨pfx ++ "go", 0⟩ 32] := rfl

/-- **ML-KEM.Encaps_internal with `Â` given**: `encapsAS` writes `K` (32 bytes) at `ss` and `c`
(`ctLen` bytes) at `ct` of `encapsInternal p ek m`, for `ek` the `384k + 32` bytes at `ek` and `m`
the 32 at `m`, when `pfx ++ "EA"` holds `Â` for the `ρ` in `ek` (as `prepareEkProg` leaves it) and
the steps before K-PKE.Encrypt do not write it. -/
theorem run_encapsAS (p : Params) (hp : ParamsOK p) (pfx : String) (ek m ct ss : Loc)
    (hn : EncapsNames p pfx ek m ct ss)
    (aW : ∀ s ∈ encapsHead p pfx ek m, pfx ++ "E" ++ "A" ∉ s.wa) (σ : State)
    (hbe : Loc.base σ ek + 384 * p.k + 32 < 2 ^ 50) (hbm : Loc.base σ m + 32 < 2 ^ 50)
    (hbc : Loc.base σ ct + p.ctLen < 2 ^ 50) (hbs : Loc.base σ ss + 32 < 2 ^ 50)
    (hek : IsBytes σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
    (hm : IsBytes σ m.arr (Loc.base σ m) 32)
    (hMat : ∀ i < p.k, ∀ j < p.k,
      polyOf σ (pfx ++ "E" ++ "A") (256 * (p.k * i + j)) =
        sampleNTT (((bytesOf σ ek.arr (Loc.base σ ek + 384 * p.k) 32).push j.toUInt8).push i.toUInt8) ∧
      IsCoeffs σ (pfx ++ "E" ++ "A") (256 * (p.k * i + j))) :
    bytesOf (run (encapsAS p pfx ek m ct ss) σ) ss.arr (Loc.base σ ss) 32 =
      (encapsInternal p (bytesOf σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
        (bytesOf σ m.arr (Loc.base σ m) 32)).1 ∧
    bytesOf (run (encapsAS p pfx ek m ct ss) σ) ct.arr (Loc.base σ ct) p.ctLen =
      (encapsInternal p (bytesOf σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
        (bytesOf σ m.arr (Loc.base σ m) 32)).2 ∧
    IsBytes (run (encapsAS p pfx ek m ct ss) σ) ss.arr (Loc.base σ ss) 32 ∧
    IsBytes (run (encapsAS p pfx ek m ct ss) σ) ct.arr (Loc.base σ ct) p.ctLen := by
  obtain ⟨c1, h1, h2, en, c2, mA, ekA, ZA, ΓA, goE, ctss, ekOff, mOff, ctOff, ssOff⟩ := hn
  have goE' : pfx ++ "go" ∉ (kpkeEncryptAS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z")
      (pfx ++ "G") ek ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ct).wa :=
    fun h => goE (wa_kpkeEncryptAS _ _ _ _ _ _ _ _ _ _ _ h)
  have bE := fun τ => base_const ek ekOff σ τ
  have bM := fun τ => base_const m mOff σ τ
  have bC := fun τ => base_const ct ctOff σ τ
  have bS := fun τ => base_const ss ssOff σ τ
  have hZG : pfx ++ "Z" ≠ pfx ++ "G" := by sne
  have hEL : p.ekLen = 384 * p.k + 32 := rfl
  have ekgi := ekA (pfx ++ "gi") (by simp)
  have ekgo := ekA (pfx ++ "go") (by simp)
  rw [encapsAS_eq]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_nil]
  -- tables
  obtain ⟨T1, T2, -, -, T5, -⟩ := PolyProof.run_tablesS (pfx ++ "Z") (pfx ++ "G") hZG σ
  have a1 : (run (tablesS (pfx ++ "Z") (pfx ++ "G")) σ).arr (pfx ++ "E" ++ "A") =
      σ.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp [encapsHead])) σ
  generalize run (tablesS (pfx ++ "Z") (pfx ++ "G")) σ = σ1 at T1 T2 T5 a1
  have m1 : σ1.arr m.arr = σ.arr m.arr := T5 _ (mA _ (by simp)) (mA _ (by simp))
  have ek1 : σ1.arr ek.arr = σ.arr ek.arr := T5 _ (ekA _ (by simp)) (ekA _ (by simp))
  -- m into Gi
  obtain ⟨C1, -, C3, C4⟩ := run_copyS (pfx ++ "c") ⟨pfx ++ "gi", 0⟩ m 32 c1 σ1
    (by rw [bM]; omega) (by rw [base_zero]; omega)
  rw [base_zero, bM] at C1
  rw [base_zero] at C3
  simp only [] at C1 C3 C4
  have a2 : (run (copyS (pfx ++ "c") ⟨pfx ++ "gi", 0⟩ m 32) σ1).arr (pfx ++ "E" ++ "A") =
      σ1.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp [encapsHead])) σ1
  generalize run (copyS (pfx ++ "c") ⟨pfx ++ "gi", 0⟩ m 32) σ1 = σ2 at C1 C3 C4 a2
  have ek2 : σ2.arr ek.arr = σ.arr ek.arr := by rw [C4 _ ekgi, ek1]
  -- H(ek) into Gi[32 ..)
  have eI : (eval σ2 ek.off).toNat = Loc.base σ ek := bE σ2
  have e32 : (eval σ2 (32 : Exp)).toNat = 32 := rfl
  obtain ⟨H1, H2, H3, H4, -⟩ := run_sha3_256S (pfx ++ "H") (pfx ++ "HS") ek.arr ek.off p.ekLen
    (pfx ++ "gi") 32 σ2 h1 (by rw [eI, hEL]; omega) (by rw [e32]; omega) (by rw [hEL]; omega)
    (by rw [eI, hEL]; exact isBytes_of_arr ek2 hek)
  rw [eI, e32] at H1
  rw [e32] at H2 H3
  have a3 : (run (sha3_256S (pfx ++ "H") (pfx ++ "HS") ek.arr ek.off p.ekLen (pfx ++ "gi") 32)
      σ2).arr (pfx ++ "E" ++ "A") = σ2.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp [encapsHead])) σ2
  generalize run (sha3_256S (pfx ++ "H") (pfx ++ "HS") ek.arr ek.off p.ekLen (pfx ++ "gi") 32) σ2
    = σ3 at H1 H2 H3 H4 a3
  rw [hEL, bytesOf_of_arr ek2] at H1
  have Gm : ∀ i < 32, σ3.cell (pfx ++ "gi") (0 + i) = σ.cell m.arr (Loc.base σ m + i) :=
    fun i hi => by rw [H3 _ (Or.inl (by omega)), C1 i hi, cell_of_arr m1]
  have G3 : bytesOf σ3 (pfx ++ "gi") 0 64 = bytesOf σ m.arr (Loc.base σ m) 32 ++
      KemSpec.Keccak.sha3_256 (bytesOf σ ek.arr (Loc.base σ ek) (384 * p.k + 32)) := by
    have e := bytesOf_append σ3 (pfx ++ "gi") 0 32 32
    rw [bytesOf_congr' Gm, Nat.zero_add, H1] at e
    exact e
  have G3b : IsBytes σ3 (pfx ++ "gi") 0 64 := by
    intro i hi
    by_cases h : i < 32
    · rw [Gm i h]; exact hm i h
    · have := H2 (i - 32) (by omega)
      rw [show 0 + i = 32 + (i - 32) by omega]; exact this
  -- G
  obtain ⟨S1, S2, -, S4, -⟩ := run_sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64
    (pfx ++ "go") 0 σ3 h2 (by rw [eval_zero_toNat]; omega) (by rw [eval_zero_toNat]; omega)
    (by omega) G3b
  rw [eval_zero_toNat, G3] at S1
  rw [eval_zero_toNat] at S2
  have a4 : (run (sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64 (pfx ++ "go") 0)
      σ3).arr (pfx ++ "E" ++ "A") = σ3.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp [encapsHead])) σ3
  generalize run (sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64 (pfx ++ "go") 0) σ3 = σ4
    at S1 S2 S4 a4
  obtain ⟨hK, hr⟩ := G_halves σ4 (pfx ++ "go") _ S1
  have hZ4 : σ4.arr (pfx ++ "Z") = σ1.arr (pfx ++ "Z") := by
    rw [S4 _ (ZA _ (by simp)) (ZA _ (by simp)) (ZA _ (by simp)),
      H4 _ (ZA _ (by simp)) (ZA _ (by simp)) (ZA _ (by simp)), C4 _ (ZA _ (by simp))]
  have hΓ4 : σ4.arr (pfx ++ "G") = σ1.arr (pfx ++ "G") := by
    rw [S4 _ (ΓA _ (by simp)) (ΓA _ (by simp)) (ΓA _ (by simp)),
      H4 _ (ΓA _ (by simp)) (ΓA _ (by simp)) (ΓA _ (by simp)), C4 _ (ΓA _ (by simp))]
  have ek4 : σ4.arr ek.arr = σ.arr ek.arr := by
    rw [S4 _ h1.inS ekgo h1.inRC, H4 _ h1.inS h1.inOut h1.inRC, ek2]
  have A4 : σ4.arr (pfx ++ "E" ++ "A") = σ.arr (pfx ++ "E" ++ "A") := by
    rw [a4, a3, a2, a1]
  have gi4 : σ4.arr (pfx ++ "gi") = σ3.arr (pfx ++ "gi") := S4 _ h2.inS h2.inOut h2.inRC
  have gB : IsBytes σ4 (pfx ++ "gi") 0 32 := fun i hi => by
    rw [cell_of_arr gi4]; exact G3b i (by omega)
  have gV : bytesOf σ4 (pfx ++ "gi") 0 32 = bytesOf σ m.arr (Loc.base σ m) 32 := by
    rw [bytesOf_of_arr gi4]; exact bytesOf_congr' Gm
  have rB : IsBytes σ4 (pfx ++ "go") 32 32 := fun i hi => by
    have := S2 (32 + i) (by omega); rw [Nat.zero_add] at this; exact this
  -- K-PKE.Encrypt with `Â` read from `pfx ++ "EA"`
  obtain ⟨E1, E2⟩ := run_kpkeEncryptAS p hp (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z")
    (pfx ++ "G") ek ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ct en σ4
    (fun i hi => by rw [cell_of_arr hZ4]; exact T1 i hi)
    (fun i hi => by rw [cell_of_arr hΓ4]; exact T2 i hi)
    (by rw [bE]; omega) (by rw [base_zero]; omega) (show 32 + 32 < 2 ^ 50 by omega)
    (by rw [bC]; omega) (by rw [bE]; exact isBytes_of_arr ek4 hek) gB rB
    (fun i hi j hj => by
      rw [polyOf_of_arr A4, bE σ4, bytesOf_of_arr ek4]
      exact ⟨(hMat i hi j hj).1, isCoeffs_of_arr A4 (hMat i hi j hj).2⟩)
  have b32 : Loc.base σ4 ⟨pfx ++ "go", 32⟩ = 32 := rfl
  simp only [base_zero, b32, bE σ4, bC σ4] at E1 E2
  rw [bytesOf_of_arr ek4, gV, ← hr] at E1
  have go5 : (run (kpkeEncryptAS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z")
      (pfx ++ "G") ek ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ct) σ4).arr (pfx ++ "go") =
      σ4.arr (pfx ++ "go") :=
    run_arr_of_not_mem _ _ goE' σ4
  generalize run (kpkeEncryptAS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z")
    (pfx ++ "G") ek ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ct) σ4 = σ5 at E1 E2 go5
  -- K into ss
  obtain ⟨D1, D2, -, D4⟩ := run_copyS (pfx ++ "c") ss ⟨pfx ++ "go", 0⟩ 32 c2 σ5
    (by rw [base_zero]; omega) (by rw [bS]; omega)
  simp only [base_zero, bS σ5] at D1 D2
  rw [bytesOf_of_arr go5, ← hK] at D2
  generalize run (copyS (pfx ++ "c") ss ⟨pfx ++ "go", 0⟩ 32) σ5 = σ6 at D1 D2 D4
  have ct6 : σ6.arr ct.arr = σ5.arr ct.arr := D4 _ (Ne.symm ctss)
  rw [encapsInternal_eq]
  refine ⟨D2, ?_, ?_, ?_⟩
  · rw [bytesOf_of_arr ct6]; exact E1
  · intro i hi; rw [D1 i hi, cell_of_arr go5]; exact S2 i (by omega)
  · exact isBytes_of_arr ct6 E2

end KemImpl.Correct.KPKE
