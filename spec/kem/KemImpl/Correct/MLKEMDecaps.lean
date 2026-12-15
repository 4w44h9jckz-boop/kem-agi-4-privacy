import KemImpl.Correct.MLKEMEncaps
import KemImpl.Correct.KpkeDecrypt

/-!
# ML-KEM.Decaps_internal (`decapsS`)

`run_decapsS`: for any prefix, places `dkPke ek h z` with constant offsets and arrays `ct ss`,
`decapsS` writes `decapsInternal p dk c` at `ss`, for any `dk` whose four parts are the bytes at
`dkPke`, `ek`, `h` and `z`.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt kpkeEncryptS kpkeDecryptS decapsS copyS sha3_512S
  shake256S tablesS sampleBlocks sampleFuel)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base GenMatrixOK)
open KemImpl.Correct.Sponge (SpongeNames run_sha3_512S run_shake256S)
open KemImpl.Correct.Codec (CopyNames run_copyS)

theorem decapsInternal_eq (p : Params) (dk c dkP ekP hB zB : Bytes)
    (e1 : dk.extract 0 (384 * p.k) = dkP) (e2 : dk.extract (384 * p.k) (768 * p.k + 32) = ekP)
    (e3 : dk.extract (768 * p.k + 32) (768 * p.k + 64) = hB)
    (e4 : dk.extract (768 * p.k + 64) (768 * p.k + 96) = zB) :
    decapsInternal p dk c =
      if c != kpkeEncrypt p ekP (kpkeDecrypt p dkP c) (G (kpkeDecrypt p dkP c ++ hB)).2 then
        KemSpec.Keccak.shake256 (zB ++ c) 32
      else (G (kpkeDecrypt p dkP c ++ hB)).1 := by
  unfold decapsInternal
  rw [e1, e2, e3, e4] <;> rfl

/-- Names for `decapsS p pfx dkPke ek h z ct ss`. -/
structure DecapsNames (p : Params) (pfx : String) (dkPke ek h z : Loc) (ct ss : Arr) : Prop where
  dn : DecNames p (pfx ++ "D") (pfx ++ "Z") (pfx ++ "G") dkPke ⟨ct, 0⟩ ⟨pfx ++ "gi", 0⟩
  dW : ∀ a ∈ [pfx ++ "Z", pfx ++ "G", ct, h.arr, z.arr, ek.arr],
    a ∉ (kpkeDecryptS p (pfx ++ "D") (pfx ++ "Z") (pfx ++ "G") dkPke ⟨ct, 0⟩ ⟨pfx ++ "gi", 0⟩).wa
  c1 : CopyNames (pfx ++ "c") ⟨pfx ++ "gi", 32⟩ h
  h1 : SpongeNames (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") (pfx ++ "go") 0 0
  c2 : CopyNames (pfx ++ "c") ⟨pfx ++ "ji", 0⟩ z
  c3 : CopyNames (pfx ++ "c") ⟨pfx ++ "ji", 32⟩ ⟨ct, 0⟩
  h2 : SpongeNames (pfx ++ "H") (pfx ++ "HS") (pfx ++ "ji") (pfx ++ "kb") 0 0
  en : EncNames p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
    ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩
  eW : ∀ a ∈ [pfx ++ "kb", pfx ++ "go", ct],
    a ∉ (kpkeEncryptS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
      ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩).wa
  c4 : CopyNames (pfx ++ "c") ⟨ss, 0⟩ ⟨pfx ++ "go", 0⟩
  eqC : pfx ++ "eq" ∉ (copyS (pfx ++ "c") ⟨ss, 0⟩ ⟨pfx ++ "go", 0⟩ 32).wv
  dkA : ∀ a ∈ [pfx ++ "Z", pfx ++ "G"], dkPke.arr ≠ a
  hA : ∀ a ∈ [pfx ++ "Z", pfx ++ "G"], h.arr ≠ a
  zA : ∀ a ∈ [pfx ++ "Z", pfx ++ "G", pfx ++ "gi", pfx ++ "HS", pfx ++ "go",
    pfx ++ "H" ++ "f" ++ "RC"], z.arr ≠ a
  ctA : ∀ a ∈ [pfx ++ "Z", pfx ++ "G", pfx ++ "gi", pfx ++ "HS", pfx ++ "go",
    pfx ++ "H" ++ "f" ++ "RC", pfx ++ "ji", pfx ++ "kb"], ct ≠ a
  ekA : ∀ a ∈ [pfx ++ "Z", pfx ++ "G", pfx ++ "gi", pfx ++ "HS", pfx ++ "go",
    pfx ++ "H" ++ "f" ++ "RC", pfx ++ "ji", pfx ++ "kb"], ek.arr ≠ a
  ZA : ∀ a ∈ [pfx ++ "gi", pfx ++ "HS", pfx ++ "go", pfx ++ "H" ++ "f" ++ "RC", pfx ++ "ji",
    pfx ++ "kb"], pfx ++ "Z" ≠ a
  ΓA : ∀ a ∈ [pfx ++ "gi", pfx ++ "HS", pfx ++ "go", pfx ++ "H" ++ "f" ++ "RC", pfx ++ "ji",
    pfx ++ "kb"], pfx ++ "G" ≠ a
  giA : ∀ a ∈ [pfx ++ "ji", pfx ++ "kb"], pfx ++ "gi" ≠ a
  goA : ∀ a ∈ [pfx ++ "ji", pfx ++ "kb"], pfx ++ "go" ≠ a
  kbS : ss ≠ pfx ++ "kb"
  ekOff : ek.off.vars = []
  hOff : h.off.vars = []
  zOff : z.off.vars = []

theorem decapsS_eq (p : Params) (pfx : String) (dkPke ek h z : Loc) (ct ss : Arr) :
    decapsS p pfx dkPke ek h z ct ss = block [
      tablesS (pfx ++ "Z") (pfx ++ "G"),
      kpkeDecryptS p (pfx ++ "D") (pfx ++ "Z") (pfx ++ "G") dkPke ⟨ct, 0⟩ ⟨pfx ++ "gi", 0⟩,
      copyS (pfx ++ "c") ⟨pfx ++ "gi", 32⟩ h 32,
      sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64 (pfx ++ "go") 0,
      copyS (pfx ++ "c") ⟨pfx ++ "ji", 0⟩ z 32,
      copyS (pfx ++ "c") ⟨pfx ++ "ji", 32⟩ ⟨ct, 0⟩ p.ctLen,
      shake256S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "ji") 0 (32 + p.ctLen) (pfx ++ "kb") 0 32,
      kpkeEncryptS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
        ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩,
      memEq (pfx ++ "q") (pfx ++ "eq") ct (pfx ++ "c2") p.ctLen,
      copyS (pfx ++ "c") ⟨ss, 0⟩ ⟨pfx ++ "go", 0⟩ 32,
      cmovArr (pfx ++ "v") ((1 : Exp) - v (pfx ++ "eq")) ss (pfx ++ "kb") 32] := rfl

theorem ctLen_le (p : Params) (hp : ParamsOK p) : p.ctLen ≤ 1568 := by
  have hk4 := hp.k4
  have hdu : p.du ≤ 11 := by rcases hp.du with e | e <;> omega
  have hdv : p.dv ≤ 5 := by rcases hp.dv with e | e <;> omega
  have : p.du * p.k ≤ 11 * 4 := Nat.mul_le_mul hdu hk4
  unfold Params.ctLen; omega

/-- **ML-KEM.Decaps_internal**: `decapsS` writes `decapsInternal p dk c` (32 bytes) at `ss`, for
`c` the `ctLen` bytes of `ct` and any `dk` whose parts `dk_PKE ‖ ek ‖ h ‖ z` are the bytes at
`dkPke`, `ek`, `h` and `z`. -/
theorem run_decapsS (p : Params) (hp : ParamsOK p) (pfx : String) (dkPke ek h z : Loc)
    (ct ss : Arr) (hn : DecapsNames p pfx dkPke ek h z ct ss)
    (hG : GenMatrixOK (pfx ++ "E" ++ "a") p.k (pfx ++ "E" ++ "A")) (σ : State)
    (hbd : Loc.base σ dkPke + 384 * p.k < 2 ^ 50) (hbe : Loc.base σ ek + 384 * p.k + 32 < 2 ^ 50)
    (hbh : Loc.base σ h + 32 < 2 ^ 50) (hbz : Loc.base σ z + 32 < 2 ^ 50)
    (hdk : IsBytes σ dkPke.arr (Loc.base σ dkPke) (384 * p.k))
    (hek : IsBytes σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
    (hh : IsBytes σ h.arr (Loc.base σ h) 32) (hz : IsBytes σ z.arr (Loc.base σ z) 32)
    (hc : IsBytes σ ct 0 p.ctLen)
    (hW : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (bytesOf σ ek.arr (Loc.base σ ek + 384 * p.k) 32))
    (dk : Bytes)
    (e1 : dk.extract 0 (384 * p.k) = bytesOf σ dkPke.arr (Loc.base σ dkPke) (384 * p.k))
    (e2 : dk.extract (384 * p.k) (768 * p.k + 32) =
      bytesOf σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
    (e3 : dk.extract (768 * p.k + 32) (768 * p.k + 64) = bytesOf σ h.arr (Loc.base σ h) 32)
    (e4 : dk.extract (768 * p.k + 64) (768 * p.k + 96) = bytesOf σ z.arr (Loc.base σ z) 32) :
    bytesOf (run (decapsS p pfx dkPke ek h z ct ss) σ) ss 0 32 =
      decapsInternal p dk (bytesOf σ ct 0 p.ctLen) ∧
    IsBytes (run (decapsS p pfx dkPke ek h z ct ss) σ) ss 0 32 := by
  obtain ⟨dn, dW, c1, h1, c2, c3, h2, en, eW, c4, eqC, dkA, hA, zA, ctA, ekA, ZA, ΓA, giA, goA,
    kbS, ekOff, hOff, zOff⟩ := hn
  have hcl := ctLen_le p hp
  have bD := fun τ => base_const dkPke dn.dkOff σ τ
  have bE := fun τ => base_const ek ekOff σ τ
  have bH := fun τ => base_const h hOff σ τ
  have bZ := fun τ => base_const z zOff σ τ
  have hZG : pfx ++ "Z" ≠ pfx ++ "G" := by sne
  have b32 : ∀ τ (A : Arr), Loc.base τ ⟨A, 32⟩ = 32 := fun _ _ => rfl
  rw [decapsInternal_eq p dk _ _ _ _ _ e1 e2 e3 e4]
  rw [decapsS_eq]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_nil]
  -- tables
  obtain ⟨T1, T2, -, -, T5, -⟩ := PolyProof.run_tablesS (pfx ++ "Z") (pfx ++ "G") hZG σ
  generalize run (tablesS (pfx ++ "Z") (pfx ++ "G")) σ = σ1 at T1 T2 T5
  have dk1 : σ1.arr dkPke.arr = σ.arr dkPke.arr := T5 _ (dkA _ (by simp)) (dkA _ (by simp))
  have ct1 : σ1.arr ct = σ.arr ct := T5 _ (ctA _ (by simp)) (ctA _ (by simp))
  have h1' : σ1.arr h.arr = σ.arr h.arr := T5 _ (hA _ (by simp)) (hA _ (by simp))
  have z1 : σ1.arr z.arr = σ.arr z.arr := T5 _ (zA _ (by simp)) (zA _ (by simp))
  have ek1 : σ1.arr ek.arr = σ.arr ek.arr := T5 _ (ekA _ (by simp)) (ekA _ (by simp))
  -- m'
  obtain ⟨D1, D2, D3⟩ := run_kpkeDecryptS p hp (pfx ++ "D") (pfx ++ "Z") (pfx ++ "G") dkPke
    ⟨ct, 0⟩ ⟨pfx ++ "gi", 0⟩ dn σ1 T1 T2 (by rw [bD]; omega)
    (by rw [base_zero]; omega) (by rw [base_zero]; omega) (by rw [bD]; exact isBytes_of_arr dk1 hdk)
    (by rw [base_zero]; exact isBytes_of_arr ct1 hc)
  simp only [base_zero, bD σ1] at D1 D2 D3
  rw [bytesOf_of_arr dk1, bytesOf_of_arr ct1] at D1
  have dW' : ∀ a ∈ [pfx ++ "Z", pfx ++ "G", ct, h.arr, z.arr, ek.arr],
      (run (kpkeDecryptS p (pfx ++ "D") (pfx ++ "Z") (pfx ++ "G") dkPke ⟨ct, 0⟩
        ⟨pfx ++ "gi", 0⟩) σ1).arr a = σ1.arr a := fun a ha => run_arr_of_not_mem _ a (dW a ha) σ1
  generalize run (kpkeDecryptS p (pfx ++ "D") (pfx ++ "Z") (pfx ++ "G") dkPke ⟨ct, 0⟩
    ⟨pfx ++ "gi", 0⟩) σ1 = σ2 at D1 D2 D3 dW'
  generalize hmv : kpkeDecrypt p (bytesOf σ dkPke.arr (Loc.base σ dkPke) (384 * p.k))
    (bytesOf σ ct 0 p.ctLen) = m' at D1 ⊢
  -- m' ‖ h
  obtain ⟨C1, -, C3, C4⟩ := run_copyS (pfx ++ "c") ⟨pfx ++ "gi", 32⟩ h 32 c1 σ2
    (by rw [bH]; omega) (by rw [b32]; omega)
  rw [b32, bH] at C1
  rw [b32] at C3
  simp only [] at C1 C3 C4
  generalize run (copyS (pfx ++ "c") ⟨pfx ++ "gi", 32⟩ h 32) σ2 = σ3 at C1 C3 C4
  have h2' : σ2.arr h.arr = σ.arr h.arr := by rw [dW' _ (by simp), h1']
  have G3a : ∀ i < 32, σ3.cell (pfx ++ "gi") (0 + i) = σ2.cell (pfx ++ "gi") (0 + i) :=
    fun i hi => C3 _ (Or.inl (by omega))
  have G3 : bytesOf σ3 (pfx ++ "gi") 0 64 = m' ++ bytesOf σ h.arr (Loc.base σ h) 32 := by
    have e := bytesOf_append σ3 (pfx ++ "gi") 0 32 32
    rw [bytesOf_congr' G3a, D1, Nat.zero_add,
      bytesOf_congr' (fun i hi => (C1 i hi).trans (cell_of_arr h2' _)) ] at e
    exact e
  have G3b : IsBytes σ3 (pfx ++ "gi") 0 64 := by
    intro i hi
    by_cases hi' : i < 32
    · rw [G3a i hi']; exact D2 i hi'
    · rw [show 0 + i = 32 + (i - 32) by omega, C1 _ (by omega), cell_of_arr h2']
      exact hh _ (by omega)
  -- G
  obtain ⟨S1, S2, -, S4, -⟩ := run_sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64
    (pfx ++ "go") 0 σ3 h1 (by rw [eval_zero_toNat]; omega) (by rw [eval_zero_toNat]; omega)
    (by omega) G3b
  rw [eval_zero_toNat, G3] at S1
  rw [eval_zero_toNat] at S2
  generalize run (sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64 (pfx ++ "go") 0) σ3 = σ4
    at S1 S2 S4
  obtain ⟨hK, hr⟩ := G_halves σ4 (pfx ++ "go") _ S1
  have zgi := zA (pfx ++ "gi") (by simp)
  have zHS := zA (pfx ++ "HS") (by simp)
  have zgo := zA (pfx ++ "go") (by simp)
  have zRC := zA (pfx ++ "H" ++ "f" ++ "RC") (by simp)
  have z4 : σ4.arr z.arr = σ.arr z.arr := by
    rw [S4 _ zHS zgo zRC, C4 _ zgi, dW' _ (by simp), z1]
  have ctgi := ctA (pfx ++ "gi") (by simp)
  have ctHS := ctA (pfx ++ "HS") (by simp)
  have ctgo := ctA (pfx ++ "go") (by simp)
  have ctRC := ctA (pfx ++ "H" ++ "f" ++ "RC") (by simp)
  have ctji := ctA (pfx ++ "ji") (by simp)
  have ctkb := ctA (pfx ++ "kb") (by simp)
  have ct4 : σ4.arr ct = σ.arr ct := by
    rw [S4 _ ctHS ctgo ctRC, C4 _ ctgi, dW' _ (by simp), ct1]
  -- z ‖ c
  obtain ⟨J1, -, -, J4⟩ := run_copyS (pfx ++ "c") ⟨pfx ++ "ji", 0⟩ z 32 c2 σ4
    (by rw [bZ]; omega) (by rw [base_zero]; omega)
  rw [base_zero, bZ] at J1
  simp only [] at J1 J4
  generalize run (copyS (pfx ++ "c") ⟨pfx ++ "ji", 0⟩ z 32) σ4 = σ5 at J1 J4
  have ct5 : σ5.arr ct = σ.arr ct := by rw [J4 _ ctji, ct4]
  obtain ⟨L1, -, L3, L4⟩ := run_copyS (pfx ++ "c") ⟨pfx ++ "ji", 32⟩ ⟨ct, 0⟩ p.ctLen c3 σ5
    (by rw [base_zero]; omega) (by rw [b32]; omega)
  rw [b32, base_zero] at L1
  rw [b32] at L3
  simp only [] at L1 L3 L4
  generalize run (copyS (pfx ++ "c") ⟨pfx ++ "ji", 32⟩ ⟨ct, 0⟩ p.ctLen) σ5 = σ6 at L1 L3 L4
  have Ja : ∀ i < 32, σ6.cell (pfx ++ "ji") (0 + i) = σ.cell z.arr (Loc.base σ z + i) :=
    fun i hi => by rw [L3 _ (Or.inl (by omega)), J1 i hi, cell_of_arr z4]
  have Jb : ∀ i < p.ctLen, σ6.cell (pfx ++ "ji") (0 + 32 + i) = σ.cell ct (0 + i) :=
    fun i hi => by rw [Nat.zero_add 32, L1 i hi, cell_of_arr ct5]
  have J6 : bytesOf σ6 (pfx ++ "ji") 0 (32 + p.ctLen) =
      bytesOf σ z.arr (Loc.base σ z) 32 ++ bytesOf σ ct 0 p.ctLen := by
    rw [bytesOf_append, bytesOf_congr' Ja, bytesOf_congr' Jb]
  have J6b : IsBytes σ6 (pfx ++ "ji") 0 (32 + p.ctLen) :=
    isBytes_append' (fun i hi => by rw [Ja i hi]; exact hz i hi)
      (fun i hi => by rw [Jb i hi]; exact hc i hi)
  -- K̄
  obtain ⟨K1, K2, -, K4, -⟩ := run_shake256S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "ji") 0
    (32 + p.ctLen) (pfx ++ "kb") 0 32 σ6 h2 (by omega) (by rw [eval_zero_toNat]; omega)
    (by rw [eval_zero_toNat]; omega) (by omega) J6b
  rw [eval_zero_toNat, J6] at K1
  rw [eval_zero_toNat] at K2
  generalize run (shake256S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "ji") 0 (32 + p.ctLen) (pfx ++ "kb")
    0 32) σ6 = σ7 at K1 K2 K4
  have K1' : bytesOf σ7 (pfx ++ "kb") 0 32 = KemSpec.Keccak.shake256
      (bytesOf σ z.arr (Loc.base σ z) 32 ++ bytesOf σ ct 0 p.ctLen) 32 := K1
  -- arrays at σ7
  have arr7 : ∀ a, a ≠ pfx ++ "gi" → a ≠ pfx ++ "HS" → a ≠ pfx ++ "go" →
      a ≠ pfx ++ "H" ++ "f" ++ "RC" → a ≠ pfx ++ "ji" → a ≠ pfx ++ "kb" →
      a ∈ [pfx ++ "Z", pfx ++ "G", ct, h.arr, z.arr, ek.arr] → σ7.arr a = σ1.arr a := by
    intro a agi aHS ago aRC aji akb ha
    rw [K4 _ aHS akb aRC, L4 _ aji, J4 _ aji, S4 _ aHS ago aRC, C4 _ agi, dW' _ ha]
  have giHS : pfx ++ "gi" ≠ pfx ++ "HS" := h1.inS
  have giRC : pfx ++ "gi" ≠ pfx ++ "H" ++ "f" ++ "RC" := h1.inRC
  have gigo : pfx ++ "gi" ≠ pfx ++ "go" := h1.inOut
  have goHS : pfx ++ "go" ≠ pfx ++ "HS" := h1.outS
  have goRC : pfx ++ "go" ≠ pfx ++ "H" ++ "f" ++ "RC" := h1.outRC
  have gi7 : σ7.arr (pfx ++ "gi") = σ3.arr (pfx ++ "gi") := by
    rw [K4 _ giHS (giA _ (by simp)) giRC, L4 _ (giA _ (by simp)), J4 _ (giA _ (by simp)),
      S4 _ giHS gigo giRC]
  have go7 : σ7.arr (pfx ++ "go") = σ4.arr (pfx ++ "go") := by
    rw [K4 _ goHS (goA _ (by simp)) goRC, L4 _ (goA _ (by simp)), J4 _ (goA _ (by simp))]
  have Z7 : σ7.arr (pfx ++ "Z") = σ1.arr (pfx ++ "Z") :=
    arr7 _ (ZA _ (by simp)) (ZA _ (by simp)) (ZA _ (by simp)) (ZA _ (by simp)) (ZA _ (by simp))
      (ZA _ (by simp)) (by simp)
  have Γ7 : σ7.arr (pfx ++ "G") = σ1.arr (pfx ++ "G") :=
    arr7 _ (ΓA _ (by simp)) (ΓA _ (by simp)) (ΓA _ (by simp)) (ΓA _ (by simp)) (ΓA _ (by simp))
      (ΓA _ (by simp)) (by simp)
  have ek7 : σ7.arr ek.arr = σ.arr ek.arr := by
    rw [arr7 _ (ekA _ (by simp)) (ekA _ (by simp)) (ekA _ (by simp)) (ekA _ (by simp))
      (ekA _ (by simp)) (ekA _ (by simp)) (by simp), ek1]
  have ct7 : σ7.arr ct = σ.arr ct := by
    rw [arr7 _ ctgi ctHS ctgo ctRC ctji ctkb (by simp), ct1]
  have gB : IsBytes σ7 (pfx ++ "gi") 0 32 := fun i hi => by
    rw [cell_of_arr gi7]; exact G3b i (by omega)
  have gV : bytesOf σ7 (pfx ++ "gi") 0 32 = m' := by
    rw [bytesOf_of_arr gi7, bytesOf_congr' G3a, D1]
  have rB : IsBytes σ7 (pfx ++ "go") 32 32 := fun i hi => by
    have := S2 (32 + i) (by omega); rw [Nat.zero_add] at this; rw [cell_of_arr go7]; exact this
  have rV : bytesOf σ7 (pfx ++ "go") 32 32 = (G (m' ++ bytesOf σ h.arr (Loc.base σ h) 32)).2 := by
    rw [bytesOf_of_arr go7, hr]
  -- c'
  obtain ⟨E1, E2⟩ := run_kpkeEncryptS p hp (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z")
    (pfx ++ "G") ek ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩ en hG σ7
    (fun i hi => by rw [cell_of_arr Z7]; exact T1 i hi)
    (fun i hi => by rw [cell_of_arr Γ7]; exact T2 i hi)
    (by rw [bE]; omega) (by rw [base_zero]; omega) (show 32 + 32 < 2 ^ 50 by omega)
    (by rw [base_zero]; omega) (by rw [bE]; exact isBytes_of_arr ek7 hek) gB rB
    (by rw [bE, bytesOf_of_arr ek7]; exact hW)
  simp only [base_zero, b32, bE σ7] at E1 E2
  rw [bytesOf_of_arr ek7, gV, rV] at E1
  have eW' : ∀ a ∈ [pfx ++ "kb", pfx ++ "go", ct],
      (run (kpkeEncryptS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
        ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩) σ7).arr a = σ7.arr a :=
    fun a ha => run_arr_of_not_mem _ a (eW a ha) σ7
  generalize run (kpkeEncryptS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G")
    ek ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩) σ7 = σ8 at E1 E2 eW'
  generalize hcv : kpkeEncrypt p (bytesOf σ ek.arr (Loc.base σ ek) (384 * p.k + 32)) m'
    (G (m' ++ bytesOf σ h.arr (Loc.base σ h) 32)).2 = c' at E1 ⊢
  -- c = c'?
  have ct8 : σ8.arr ct = σ.arr ct := by rw [eW' ct (by simp), ct7]
  have hiff := bytesOf_eq_iff σ8 ct (pfx ++ "c2") 0 0 p.ctLen (isBytes_of_arr ct8 hc) E2
  rw [bytesOf_of_arr ct8, E1] at hiff
  simp only [Nat.zero_add] at hiff
  have Q := run_memEq (pfx ++ "q") (pfx ++ "eq") ct (pfx ++ "c2") p.ctLen (by omega) σ8
  have mq : ∀ a, (run (memEq (pfx ++ "q") (pfx ++ "eq") ct (pfx ++ "c2") p.ctLen) σ8).arr a =
      σ8.arr a := fun a => run_arr_of_not_mem _ a (by rw [memEq_wa]; simp) σ8
  generalize run (memEq (pfx ++ "q") (pfx ++ "eq") ct (pfx ++ "c2") p.ctLen) σ8 = σ9 at Q mq
  -- K' into ss
  obtain ⟨W1, -, -, W4⟩ := run_copyS (pfx ++ "c") ⟨ss, 0⟩ ⟨pfx ++ "go", 0⟩ 32 c4 σ9
    (by rw [base_zero]; omega) (by rw [base_zero]; omega)
  simp only [base_zero] at W1 W4
  have eq10 : (run (copyS (pfx ++ "c") ⟨ss, 0⟩ ⟨pfx ++ "go", 0⟩ 32) σ9).get (pfx ++ "eq") =
      σ9.get (pfx ++ "eq") := run_get_of_not_mem _ _ eqC σ9
  generalize run (copyS (pfx ++ "c") ⟨ss, 0⟩ ⟨pfx ++ "go", 0⟩ 32) σ9 = σ10 at W1 W4 eq10
  have kb10 : σ10.arr (pfx ++ "kb") = σ7.arr (pfx ++ "kb") := by
    rw [W4 _ (Ne.symm kbS), mq, eW' _ (by simp)]
  have go9 : σ9.arr (pfx ++ "go") = σ4.arr (pfx ++ "go") := by
    rw [mq, eW' _ (by simp), go7]
  have ev : eval σ10 ((1 : Exp) - v (pfx ++ "eq")) = 1 - σ10.get (pfx ++ "eq") := rfl
  -- select
  by_cases hce : bytesOf σ ct 0 p.ctLen = c'
  · have hq : σ10.get (pfx ++ "eq") = 1 := by rw [eq10, Q, ite_eq_left (hiff.mp hce)]
    have hc0 : eval σ10 ((1 : Exp) - v (pfx ++ "eq")) = 0 := by rw [ev, hq]; rfl
    obtain ⟨V1, -, -⟩ := run_cmovArr (pfx ++ "v") ((1 : Exp) - v (pfx ++ "eq")) ss (pfx ++ "kb") 32
      (by omega) kbS σ10 (Or.inl hc0)
    have hb : (bytesOf σ ct 0 p.ctLen != c') = false := by rw [hce]; exact bne_self_eq_false c'
    rw [hb, ite_eq_right Bool.false_ne_true, hK]
    have V' : ∀ i < 32, (run (cmovArr (pfx ++ "v") ((1 : Exp) - v (pfx ++ "eq")) ss (pfx ++ "kb")
        32) σ10).cell ss (0 + i) = σ4.cell (pfx ++ "go") (0 + i) := fun i hi => by
      rw [V1 (0 + i) (by omega), hc0, ite_eq_right (by decide), W1 i hi, cell_of_arr go9]
    exact ⟨bytesOf_congr' V', fun i hi => by rw [V' i hi]; exact S2 i (by omega)⟩
  · have hq : σ10.get (pfx ++ "eq") = 0 := by
      rw [eq10, Q, ite_eq_right (fun hh => hce (hiff.mpr hh))]
    have hc1 : eval σ10 ((1 : Exp) - v (pfx ++ "eq")) = 1 := by rw [ev, hq]; rfl
    obtain ⟨V1, -, -⟩ := run_cmovArr (pfx ++ "v") ((1 : Exp) - v (pfx ++ "eq")) ss (pfx ++ "kb") 32
      (by omega) kbS σ10 (Or.inr hc1)
    have hb : (bytesOf σ ct 0 p.ctLen != c') = true := bne_iff_ne.mpr hce
    rw [hb, ite_eq_left rfl, ← K1']
    have V' : ∀ i < 32, (run (cmovArr (pfx ++ "v") ((1 : Exp) - v (pfx ++ "eq")) ss (pfx ++ "kb")
        32) σ10).cell ss (0 + i) = σ7.cell (pfx ++ "kb") (0 + i) := fun i hi => by
      rw [V1 (0 + i) (by omega), hc1, ite_eq_left rfl, cell_of_arr kb10]
    exact ⟨bytesOf_congr' V', fun i hi => by rw [V' i hi]; exact K2 i hi⟩

end KemImpl.Correct.KPKE
