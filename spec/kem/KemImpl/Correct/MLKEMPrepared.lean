import KemImpl.Correct.MLKEMDecaps
import KemImpl.MLKEMPrepared

/-!
# K-PKE.Encrypt and ML-KEM.Decaps_internal with `Â` given

`run_kpkeEncryptAS` and `run_decapsAS` are `run_kpkeEncryptS` and `run_decapsS` for the programs
that read `Â` from an array instead of sampling it (`KemImpl/MLKEMPrepared.lean`). In place of
the sampler's contract `GenMatrixOK` and the domain condition `MatrixWithin`, they take as a
hypothesis that the array holds `Â[i, j] = SampleNTT(ρ ‖ j ‖ i)` with coefficients below `q`,
which is what `GenMatrixOK` gives for the state `prepareProg` leaves.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt kpkeEncryptS kpkeDecryptS decapsS copyS sha3_512S
  shake256S tablesS sampleBlocks sampleFuel decodeS decompressS nttS dotS invNttS addS compressS
  encodeS genMatrixS prfCbdS kpkeEncryptAS kpkeEncryptTail kpkeDecodeT kpkeEncryptS_split decapsAS)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base GenMatrixOK)
open KemImpl.Correct.Sponge (SpongeNames run_sha3_512S run_shake256S)
open KemImpl.Correct.Codec (CopyNames run_copyS)

theorem kpkeEncryptAS_eq (p : Params) (pfx hp : String) (hS Z Γ : Arr) (ek m r ct : Loc) :
    kpkeEncryptAS p pfx hp hS Z Γ ek m r ct = block [
      forR (pfx ++ "i") 0 (cst p.k) (decodeS (pfx ++ "d") 12 (ek.plus (v (pfx ++ "i") * 384))
        (polyAt (pfx ++ "T") (v (pfx ++ "i")))),
      prfCbdS (pfx ++ "r") hp hS p.η₁ r 0 p.k ⟨pfx ++ "Y", 0⟩,
      prfCbdS (pfx ++ "q") hp hS p.η₂ r p.k (p.k + 1) ⟨pfx ++ "E", 0⟩,
      forR (pfx ++ "i") 0 (cst p.k) (nttS (pfx ++ "n") Z (polyAt (pfx ++ "Y") (v (pfx ++ "i")))),
      forR (pfx ++ "i") 0 (cst p.k) (encBodyU p pfx Z Γ),
      decodeS (pfx ++ "d") 1 m ⟨pfx ++ "M", 0⟩,
      decompressS (pfx ++ "s") 1 ⟨pfx ++ "M", 0⟩,
      dotS (pfx ++ "m") Γ p.k (pfx ++ "T") (fun j => j <<< 8) (pfx ++ "Y") (fun j => j <<< 8)
        ⟨pfx ++ "W", 0⟩,
      invNttS (pfx ++ "n") Z ⟨pfx ++ "W", 0⟩,
      addS (pfx ++ "s") ⟨pfx ++ "W", 0⟩ (polyAt (pfx ++ "E") (cst p.k)) ⟨pfx ++ "W", 0⟩,
      addS (pfx ++ "s") ⟨pfx ++ "W", 0⟩ ⟨pfx ++ "M", 0⟩ ⟨pfx ++ "W", 0⟩,
      forR (pfx ++ "i") 0 (cst p.k) (encBodyC p pfx ct),
      compressS (pfx ++ "s") p.dv ⟨pfx ++ "W", 0⟩,
      encodeS (pfx ++ "e") p.dv ⟨pfx ++ "W", 0⟩ (ct.plusN (32 * p.du * p.k))] := rfl

/-- `kpkeEncryptAS` writes no array that `kpkeEncryptS` does not. -/
theorem wa_kpkeEncryptAS (p : Params) (pfx hp : String) (hS Z Γ : Arr) (ek m r ct : Loc) (a : Arr)
    (h : a ∈ (kpkeEncryptAS p pfx hp hS Z Γ ek m r ct).wa) :
    a ∈ (kpkeEncryptS p pfx hp hS Z Γ ek m r ct).wa := by
  rw [kpkeEncryptS_split, Stmt.wa_block]
  unfold kpkeEncryptAS at h
  rw [Stmt.wa_block] at h
  simp only [List.flatMap_cons, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem decapsAS_eq (p : Params) (pfx : String) (dkPke ek h z : Loc) (ct ss : Arr) :
    decapsAS p pfx dkPke ek h z ct ss = block [
      tablesS (pfx ++ "Z") (pfx ++ "G"),
      kpkeDecryptS p (pfx ++ "D") (pfx ++ "Z") (pfx ++ "G") dkPke ⟨ct, 0⟩ ⟨pfx ++ "gi", 0⟩,
      copyS (pfx ++ "c") ⟨pfx ++ "gi", 32⟩ h 32,
      sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64 (pfx ++ "go") 0,
      copyS (pfx ++ "c") ⟨pfx ++ "ji", 0⟩ z 32,
      copyS (pfx ++ "c") ⟨pfx ++ "ji", 32⟩ ⟨ct, 0⟩ p.ctLen,
      shake256S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "ji") 0 (32 + p.ctLen) (pfx ++ "kb") 0 32,
      kpkeEncryptAS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
        ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩,
      memEq (pfx ++ "q") (pfx ++ "eq") ct (pfx ++ "c2") p.ctLen,
      copyS (pfx ++ "c") ⟨ss, 0⟩ ⟨pfx ++ "go", 0⟩ 32,
      cmovArr (pfx ++ "v") ((1 : Exp) - v (pfx ++ "eq")) ss (pfx ++ "kb") 32] := rfl

set_option maxRecDepth 20000 in
/-- **K-PKE.Encrypt with `Â` given**: `kpkeEncryptAS` writes `K-PKE.Encrypt(ek_PKE, m, r)`
(`ctLen` bytes) at `ct`, where `ek_PKE` is the `384k + 32` bytes at `ek`, `m` and `r` the 32 bytes
at `m` and `r`, when `pfx ++ "A"` holds `Â[i, j] = SampleNTT(ρ ‖ j ‖ i)` at `256 (k i + j)` for the
`ρ` at `ek + 384k`, with coefficients below `q`. -/
theorem run_kpkeEncryptAS (p : Params) (hp : ParamsOK p) (pfx hpx : String) (hS Z Γ : Arr)
    (ek m r ct : Loc) (hn : EncNames p pfx hpx hS Z Γ ek m r ct)
    (σ : State)
    (hz : PolyProof.ZetaIn σ Z) (hg : PolyProof.GammaIn σ Γ)
    (hbe : Loc.base σ ek + 384 * p.k + 32 < 2 ^ 50) (hbm : Loc.base σ m + 32 < 2 ^ 50)
    (hbr : Loc.base σ r + 32 < 2 ^ 50) (hbc : Loc.base σ ct + p.ctLen < 2 ^ 50)
    (hek : IsBytes σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
    (hm : IsBytes σ m.arr (Loc.base σ m) 32) (hr : IsBytes σ r.arr (Loc.base σ r) 32)
    (hA : ∀ i < p.k, ∀ j < p.k,
      polyOf σ (pfx ++ "A") (256 * (p.k * i + j)) =
        sampleNTT (((bytesOf σ ek.arr (Loc.base σ ek + 384 * p.k) 32).push j.toUInt8).push i.toUInt8) ∧
      IsCoeffs σ (pfx ++ "A") (256 * (p.k * i + j))) :
    bytesOf (run (kpkeEncryptAS p pfx hpx hS Z Γ ek m r ct) σ) ct.arr (Loc.base σ ct) p.ctLen =
      kpkeEncrypt p (bytesOf σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
        (bytesOf σ m.arr (Loc.base σ m) 32) (bytesOf σ r.arr (Loc.base σ r) 32) ∧
    IsBytes (run (kpkeEncryptAS p pfx hpx hS Z Γ ek m r ct) σ) ct.arr (Loc.base σ ct) p.ctLen := by
  obtain ⟨d1, -, p1, p1W, p2, p2W, n1, m1, iD, n2, iI, s1, d2, s2, m2, n3, s3, s4, s5, iC, e1,
    s6, e2, mA, rT, ZA, ΓA, ekOff, mOff, rOff, ctOff⟩ := hn
  have hk4 := hp.k4
  have hk1 := hp.k1
  have hdv : p.dv ≤ 11 := by rcases hp.dv with e | e <;> omega
  have hdv1 : 1 ≤ p.dv := by rcases hp.dv with e | e <;> omega
  have hdu : p.du ≤ 11 := by rcases hp.du with e | e <;> omega
  have hη1 : 1 ≤ p.η₁ ∧ p.η₁ ≤ 3 := by rcases hp.η₁ with e | e <;> omega
  have hη2 : p.η₂ = 2 := hp.η₂
  have hcl : p.ctLen = 32 * p.du * p.k + 32 * p.dv := by
    unfold Params.ctLen; rw [Nat.mul_add, Nat.mul_assoc]
  have nTA : pfx ++ "T" ≠ pfx ++ "A" := by sne
  have nTY : pfx ++ "T" ≠ pfx ++ "Y" := by sne
  have nTU : pfx ++ "T" ≠ pfx ++ "U" := by sne
  have nTW : pfx ++ "T" ≠ pfx ++ "W" := by sne
  have nTM : pfx ++ "T" ≠ pfx ++ "M" := by sne
  have nAY : pfx ++ "A" ≠ pfx ++ "Y" := by sne
  have nAU : pfx ++ "A" ≠ pfx ++ "U" := by sne
  have nYE : pfx ++ "Y" ≠ pfx ++ "E" := by sne
  have nYU : pfx ++ "Y" ≠ pfx ++ "U" := by sne
  have nYW : pfx ++ "Y" ≠ pfx ++ "W" := by sne
  have nYM : pfx ++ "Y" ≠ pfx ++ "M" := by sne
  have nEU : pfx ++ "E" ≠ pfx ++ "U" := by sne
  have nEW : pfx ++ "E" ≠ pfx ++ "W" := by sne
  have nEM : pfx ++ "E" ≠ pfx ++ "M" := by sne
  have nUW : pfx ++ "U" ≠ pfx ++ "W" := by sne
  have nUM : pfx ++ "U" ≠ pfx ++ "M" := by sne
  have nMW : pfx ++ "M" ≠ pfx ++ "W" := by sne
  have hekT : ek.arr ≠ pfx ++ "T" := d1.arrs
  have hmT := mA (pfx ++ "T") (by simp)
  have hmY := mA (pfx ++ "Y") (by simp)
  have hmU := mA (pfx ++ "U") (by simp)
  have hZT := ZA (pfx ++ "T") (by simp)
  have hZY := ZA (pfx ++ "Y") (by simp)
  have hZU := ZA (pfx ++ "U") (by simp)
  have hZW := ZA (pfx ++ "W") (by simp)
  have hZM := ZA (pfx ++ "M") (by simp)
  have hΓT := ΓA (pfx ++ "T") (by simp)
  have hΓY := ΓA (pfx ++ "Y") (by simp)
  have hΓU := ΓA (pfx ++ "U") (by simp)
  have hΓM := ΓA (pfx ++ "M") (by simp)
  have hUc : pfx ++ "U" ≠ ct.arr := e1.arrs
  have hWc : pfx ++ "W" ≠ ct.arr := e2.arrs
  have bE := fun τ => base_const ek ekOff σ τ
  have bM := fun τ => base_const m mOff σ τ
  have bR := fun τ => base_const r rOff σ τ
  have bC := fun τ => base_const ct ctOff σ τ
  rw [kpkeEncryptAS_eq]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  -- 2: t̂
  obtain ⟨D1, D2⟩ := run_decode12Loop (pfx ++ "d") (pfx ++ "i") ek (pfx ++ "T") p.k hk4 d1 ekOff σ
    (by omega) (fun j hj => hek j (by omega))
  generalize run (forR (pfx ++ "i") 0 (cst p.k) (decodeS (pfx ++ "d") 12
    (ek.plus (v (pfx ++ "i") * 384)) (polyAt (pfx ++ "T") (v (pfx ++ "i"))))) σ = σ1 at D1 D2
  -- 3–8: Â, given
  have A1 : σ1.arr (pfx ++ "A") = σ.arr (pfx ++ "A") := D1 _ (Ne.symm nTA)
  have G : ∀ i < p.k, ∀ j < p.k,
      polyOf σ1 (pfx ++ "A") (256 * (p.k * i + j)) =
        sampleNTT (((bytesOf σ ek.arr (Loc.base σ ek + 384 * p.k) 32).push j.toUInt8).push i.toUInt8) ∧
      IsCoeffs σ1 (pfx ++ "A") (256 * (p.k * i + j)) := fun i hi j hj =>
    ⟨by rw [polyOf_of_arr A1]; exact (hA i hi j hj).1, isCoeffs_of_arr A1 (hA i hi j hj).2⟩
  -- 9–12: y
  have r2 : σ1.arr r.arr = σ.arr r.arr := D1 _ rT
  obtain ⟨P1, -⟩ := run_prfCbdS (pfx ++ "r") hpx hS p.η₁ hη1.1 hη1.2 r 0 p.k ⟨pfx ++ "Y", 0⟩ p1 σ1
    (by omega) (by rw [bR]; omega) (by rw [base_zero]; omega)
    (by rw [bR]; intro j hj; rw [cell_of_arr r2]; exact hr j hj)
  simp only [base_zero, Nat.zero_add, bR σ1, bytesOf_of_arr r2] at P1
  have q3 : ∀ a ∈ [pfx ++ "T", pfx ++ "A", m.arr, r.arr, Z, Γ],
      (run (prfCbdS (pfx ++ "r") hpx hS p.η₁ r 0 p.k ⟨pfx ++ "Y", 0⟩) σ1).arr a = σ1.arr a :=
    fun a ha => run_arr_of_not_mem _ a (p1W a ha) σ1
  generalize run (prfCbdS (pfx ++ "r") hpx hS p.η₁ r 0 p.k ⟨pfx ++ "Y", 0⟩) σ1 = σ3 at P1 q3
  -- 13–17: e₁, e₂
  have r3 : σ3.arr r.arr = σ.arr r.arr := by rw [q3 r.arr (by simp), r2]
  obtain ⟨P2, -⟩ := run_prfCbdS (pfx ++ "q") hpx hS p.η₂ (by omega) (by omega) r p.k (p.k + 1)
    ⟨pfx ++ "E", 0⟩ p2 σ3 (by omega) (by rw [bR]; omega) (by rw [base_zero]; omega)
    (by rw [bR]; intro j hj; rw [cell_of_arr r3]; exact hr j hj)
  simp only [base_zero, Nat.zero_add, bR σ3, bytesOf_of_arr r3] at P2
  have q4 : ∀ a ∈ [pfx ++ "T", pfx ++ "A", pfx ++ "Y", m.arr, Z, Γ],
      (run (prfCbdS (pfx ++ "q") hpx hS p.η₂ r p.k (p.k + 1) ⟨pfx ++ "E", 0⟩) σ3).arr a =
        σ3.arr a :=
    fun a ha => run_arr_of_not_mem _ a (p2W a ha) σ3
  generalize run (prfCbdS (pfx ++ "q") hpx hS p.η₂ r p.k (p.k + 1) ⟨pfx ++ "E", 0⟩) σ3 = σ4
    at P2 q4
  -- 18: ŷ
  have hZ4 : σ4.arr Z = σ.arr Z := by
    rw [q4 Z (by simp), q3 Z (by simp), D1 _ hZT]
  have hΓ4 : σ4.arr Γ = σ.arr Γ := by
    rw [q4 Γ (by simp), q3 Γ (by simp), D1 _ hΓT]
  have Y4 : σ4.arr (pfx ++ "Y") = σ3.arr (pfx ++ "Y") := q4 _ (by simp)
  obtain ⟨N1, N2⟩ := run_nttLoop (pfx ++ "n") (pfx ++ "i") Z (pfx ++ "Y") p.k (by omega) n1 σ4
    (fun j hj => by rw [cell_of_arr hZ4]; exact hz j hj)
    (fun j hj => isCoeffs_of_arr Y4 (P1 j hj).2)
  generalize run (forR (pfx ++ "i") 0 (cst p.k) (nttS (pfx ++ "n") Z
    (polyAt (pfx ++ "Y") (v (pfx ++ "i"))))) σ4 = σ5 at N1 N2
  have Yv : ∀ j < p.k, polyOf σ5 (pfx ++ "Y") (256 * j) =
      yHatF p (bytesOf σ r.arr (Loc.base σ r) 32) j := fun j hj => by
    rw [(N2 j hj).1, polyOf_of_arr Y4, (P1 j hj).1]; rfl
  have A5 : σ5.arr (pfx ++ "A") = σ1.arr (pfx ++ "A") := by
    rw [N1 _ nAY, q4 _ (by simp), q3 _ (by simp)]
  have E5 : σ5.arr (pfx ++ "E") = σ4.arr (pfx ++ "E") := N1 _ (Ne.symm nYE)
  -- 19: u
  obtain ⟨U1, U2⟩ := run_encU p hp pfx Z Γ m1 iD n2 iI s1 σ5
    (fun j hj => by rw [cell_of_arr (N1 _ hZY), cell_of_arr hZ4]; exact hz j hj)
    (fun j hj => by rw [cell_of_arr (N1 _ hΓY), cell_of_arr hΓ4]; exact hg j hj)
    (fun i hi j hj => isCoeffs_of_arr A5 (G i hi j hj).2)
    (fun j hj => (N2 j hj).2)
    (fun j hj => isCoeffs_of_arr E5 (P2 j (by omega)).2)
  generalize run (forR (pfx ++ "i") 0 (cst p.k) (encBodyU p pfx Z Γ)) σ5 = σ6 at U1 U2
  have hUj : ∀ j < p.k, polyOf σ6 (pfx ++ "U") (256 * j) =
      encUF p (bytesOf σ ek.arr (Loc.base σ ek + 384 * p.k) 32) (bytesOf σ r.arr (Loc.base σ r) 32)
        j := fun j hj => by
    have eA : (Array.ofFn (n := p.k) fun l => polyOf σ5 (pfx ++ "A") (256 * (p.k * l.val + j))) =
        Array.ofFn (n := p.k) fun l => sampleNTT
          (((bytesOf σ ek.arr (Loc.base σ ek + 384 * p.k) 32).push j.toUInt8).push l.val.toUInt8) :=
      congrArg (Array.ofFn (n := p.k)) (funext fun l => by
        rw [polyOf_of_arr A5, (G l.val l.isLt j hj).1])
    have eY : (Array.ofFn (n := p.k) fun l => polyOf σ5 (pfx ++ "Y") (256 * l.val)) =
        Array.ofFn (n := p.k) fun l => yHatF p (bytesOf σ r.arr (Loc.base σ r) 32) l.val :=
      congrArg (Array.ofFn (n := p.k)) (funext fun l => Yv l.val l.isLt)
    rw [(U2 j hj).1, eA, eY, polyOf_of_arr E5, (P2 j (by omega)).1]
    rfl
  -- 20: μ
  have m6 : σ6.arr m.arr = σ.arr m.arr := by
    rw [U1 _ hmU, N1 _ hmY, q4 m.arr (by simp), q3 m.arr (by simp), D1 _ hmT]
  obtain ⟨M1, M2, -, M4⟩ := Codec.run_decodeS (pfx ++ "d") 1 (Nat.le_refl _) (by omega) m
    ⟨pfx ++ "M", 0⟩ d2 σ6 (by rw [bM]; omega) (by rw [base_zero]; omega)
    (by rw [bM]; intro j hj; rw [cell_of_arr m6]; exact hm j (by omega))
  rw [bM, base_zero, bytesOf_of_arr m6, Nat.mul_one] at M1
  rw [base_zero] at M2
  simp only [ite_eq_left (show 1 < 12 by omega)] at M1 M2 M4
  generalize run (decodeS (pfx ++ "d") 1 m ⟨pfx ++ "M", 0⟩) σ6 = σ7 at M1 M2 M4
  obtain ⟨V1, V2, V3⟩ := PolyProof.run_decompressS (pfx ++ "s") 1 (by simp) ⟨pfx ++ "M", 0⟩ s2 σ7
    (by rw [base_zero]; omega) (by rw [base_zero]; exact M2)
  rw [base_zero, M1] at V1
  rw [base_zero] at V2 V3
  simp only [] at V1 V2 V3
  generalize run (decompressS (pfx ++ "s") 1 ⟨pfx ++ "M", 0⟩) σ7 = σ8 at V1 V2 V3
  -- 21: v
  have T8 : σ8.arr (pfx ++ "T") = σ1.arr (pfx ++ "T") := by
    rw [V3.arrs _ nTM, M4 _ nTM, U1 _ nTU, N1 _ nTY, q4 _ (by simp), q3 _ (by simp)]
  have Y8 : σ8.arr (pfx ++ "Y") = σ5.arr (pfx ++ "Y") := by
    rw [V3.arrs _ nYM, M4 _ nYM, U1 _ nYU]
  have hoff : ∀ j < p.k, ∀ τ : State,
      (∀ x, x ∉ PolyProof.dotVars (pfx ++ "m") → τ.get x = σ8.get x) →
      τ.get (pfx ++ "m" ++ "j") = j.toUInt64 →
      (eval τ ((fun (j : Exp) => j <<< 8) (v (pfx ++ "m" ++ "j")))).toNat = 256 * j := by
    intro j hj τ _ h2
    rw [eval_shl8 τ (v (pfx ++ "m" ++ "j")) j h2 (by omega), w_toNat _ (by omega)]
  obtain ⟨W1, W2, W3⟩ := PolyProof.run_dotS (pfx ++ "m") Γ p.k hk4 (pfx ++ "T") (fun j => j <<< 8)
    (pfx ++ "Y") (fun j => j <<< 8) ⟨pfx ++ "W", 0⟩ m2 σ8 (fun j => 256 * j) (fun j => 256 * j)
    hoff hoff (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj => isCoeffs_of_arr T8 (D2 j hj).2) (fun j hj => isCoeffs_of_arr Y8 (N2 j hj).2)
    (fun j hj => by
      rw [cell_of_arr (V3.arrs _ hΓM), cell_of_arr (M4 _ hΓM), cell_of_arr (U1 _ hΓU),
        cell_of_arr (N1 _ hΓY), cell_of_arr hΓ4]; exact hg j hj)
    (by rw [base_zero]; omega)
  rw [base_zero] at W1 W2 W3
  simp only [] at W1 W2 W3
  have hdot : (dot (Array.ofFn (n := p.k) fun j => polyOf σ8 (pfx ++ "T") (256 * j.val))
      (Array.ofFn (n := p.k) fun j => polyOf σ8 (pfx ++ "Y") (256 * j.val))) =
      dot (Array.ofFn (n := p.k) fun j => byteDecode 12
          (bytesOf σ ek.arr (Loc.base σ ek + 384 * j.val) 384))
        (Array.ofFn (n := p.k) fun j => yHatF p (bytesOf σ r.arr (Loc.base σ r) 32) j.val) := by
    have e1 : (Array.ofFn (n := p.k) fun j => polyOf σ8 (pfx ++ "T") (256 * j.val)) =
        Array.ofFn (n := p.k) fun j => byteDecode 12
          (bytesOf σ ek.arr (Loc.base σ ek + 384 * j.val) 384) :=
      congrArg (Array.ofFn (n := p.k)) (funext fun j => by
        rw [polyOf_of_arr T8]; exact (D2 j.val j.isLt).1)
    have e2 : (Array.ofFn (n := p.k) fun j => polyOf σ8 (pfx ++ "Y") (256 * j.val)) =
        Array.ofFn (n := p.k) fun j => yHatF p (bytesOf σ r.arr (Loc.base σ r) 32) j.val :=
      congrArg (Array.ofFn (n := p.k)) (funext fun j => by
        rw [polyOf_of_arr Y8]; exact Yv j.val j.isLt)
    rw [e1, e2]
  rw [hdot] at W1
  generalize run (dotS (pfx ++ "m") Γ p.k (pfx ++ "T") (fun j => j <<< 8) (pfx ++ "Y")
    (fun j => j <<< 8) ⟨pfx ++ "W", 0⟩) σ8 = σ9 at W1 W2 W3
  have hZ8 : σ9.arr Z = σ.arr Z := by
    rw [W3.arrs _ hZW, V3.arrs _ hZM, M4 _ hZM, U1 _ hZU, N1 _ hZY, hZ4]
  obtain ⟨X1, X2, X3⟩ := PolyProof.run_invNttS (pfx ++ "n") Z ⟨pfx ++ "W", 0⟩ n3 σ9
    (by rw [base_zero]; omega) (by rw [base_zero]; exact W2)
    (fun j hj => by rw [cell_of_arr hZ8]; exact hz j hj)
  rw [base_zero] at X1 X2 X3
  simp only [] at X1 X2 X3
  rw [W1] at X1
  generalize run (invNttS (pfx ++ "n") Z ⟨pfx ++ "W", 0⟩) σ9 = σ10 at X1 X2 X3
  have E10 : σ10.arr (pfx ++ "E") = σ4.arr (pfx ++ "E") := by
    rw [X3.arrs _ nEW, W3.arrs _ nEW, V3.arrs _ nEM, M4 _ nEM, U1 _ nEU, N1 _ (Ne.symm nYE)]
  have hbE : Loc.base σ10 (polyAt (pfx ++ "E") (cst p.k)) = 256 * p.k :=
    base_polyAt _ _ _ p.k rfl (by omega)
  obtain ⟨A1, A2, A3⟩ := PolyProof.run_addS (pfx ++ "s") ⟨pfx ++ "W", 0⟩
    (polyAt (pfx ++ "E") (cst p.k)) ⟨pfx ++ "W", 0⟩ s3 σ10 (by rw [base_zero]; omega)
    (by rw [hbE]; omega) (by rw [base_zero]; omega) (Or.inr rfl) (Or.inl nEW)
    (by rw [base_zero]; exact X2)
    (by rw [hbE]; exact isCoeffs_of_arr E10 (P2 p.k (by omega)).2)
  rw [hbE] at A1
  simp only [base_zero, polyAt_arr] at A1 A2 A3
  rw [X1, polyOf_of_arr E10, (P2 p.k (by omega)).1] at A1
  generalize run (addS (pfx ++ "s") ⟨pfx ++ "W", 0⟩ (polyAt (pfx ++ "E") (cst p.k))
    ⟨pfx ++ "W", 0⟩) σ10 = σ11 at A1 A2 A3
  have M11 : σ11.arr (pfx ++ "M") = σ8.arr (pfx ++ "M") := by
    rw [A3.arrs _ nMW, X3.arrs _ nMW, W3.arrs _ nMW]
  obtain ⟨B1, B2, B3⟩ := PolyProof.run_addS (pfx ++ "s") ⟨pfx ++ "W", 0⟩ ⟨pfx ++ "M", 0⟩
    ⟨pfx ++ "W", 0⟩ s4 σ11 (by rw [base_zero]; omega) (by rw [base_zero]; omega)
    (by rw [base_zero]; omega) (Or.inr rfl) (Or.inl nMW)
    (by rw [base_zero]; exact A2) (by rw [base_zero]; exact isCoeffs_of_arr M11 V2)
  simp only [base_zero] at B1 B2 B3
  rw [A1, polyOf_of_arr M11, V1] at B1
  generalize run (addS (pfx ++ "s") ⟨pfx ++ "W", 0⟩ ⟨pfx ++ "M", 0⟩ ⟨pfx ++ "W", 0⟩) σ11 = σ12
    at B1 B2 B3
  have hV : polyOf σ12 (pfx ++ "W") 0 = encVF p
      (Array.ofFn (n := p.k) fun j => byteDecode 12
        (bytesOf σ ek.arr (Loc.base σ ek + 384 * j.val) 384))
      (bytesOf σ r.arr (Loc.base σ r) 32)
      ((byteDecode 1 (bytesOf σ m.arr (Loc.base σ m) 32)).map (decompress 1)) := by
    rw [B1]; rfl
  -- 22: c₁
  have U12 : σ12.arr (pfx ++ "U") = σ6.arr (pfx ++ "U") := by
    rw [B3.arrs _ nUW, A3.arrs _ nUW, X3.arrs _ nUW, W3.arrs _ nUW, V3.arrs _ nUM, M4 _ nUM]
  obtain ⟨C1, C2⟩ := run_encC p hp pfx ct s5 iC e1 ctOff σ12 (by rw [bC]; omega)
    (fun j hj => isCoeffs_of_arr U12 (U2 j hj).2)
  rw [bC] at C2
  generalize run (forR (pfx ++ "i") 0 (cst p.k) (encBodyC p pfx ct)) σ12 = σ13 at C1 C2
  -- 23: c₂
  have W13 : σ13.arr (pfx ++ "W") = σ12.arr (pfx ++ "W") := C1 _ (Ne.symm nUW) hWc
  obtain ⟨K1, K2, K3⟩ := PolyProof.run_compressS (pfx ++ "s") p.dv hp.dv_mem ⟨pfx ++ "W", 0⟩ s6 σ13
    (by rw [base_zero]; omega) (by rw [base_zero]; exact isCoeffs_of_arr W13 B2)
  rw [base_zero] at K1 K2 K3
  simp only [] at K1 K2 K3
  rw [polyOf_of_arr W13, hV] at K1
  generalize run (compressS (pfx ++ "s") p.dv ⟨pfx ++ "W", 0⟩) σ13 = σ14 at K1 K2 K3
  have ct14 : σ14.arr ct.arr = σ13.arr ct.arr := K3.arrs _ (Ne.symm hWc)
  have hbd : Loc.base σ14 (ct.plusN (32 * p.du * p.k)) = Loc.base σ ct + 32 * p.du * p.k := by
    rw [base_plusN _ _ _ (by rw [bC]; omega), bC]
  obtain ⟨L1, L2, L3, -⟩ := Codec.run_encodeS (pfx ++ "e") p.dv hdv1 (by omega) ⟨pfx ++ "W", 0⟩
    (ct.plusN (32 * p.du * p.k)) e2 σ14 (by rw [base_zero]; omega) (by rw [hbd]; omega)
    (by rw [base_zero]; exact K2)
  rw [base_zero, hbd, K1] at L1
  rw [hbd] at L2 L3
  simp only [loc_plusN_arr] at L1 L2 L3
  generalize run (encodeS (pfx ++ "e") p.dv ⟨pfx ++ "W", 0⟩ (ct.plusN (32 * p.du * p.k))) σ14 = σ15
    at L1 L2 L3
  have hcell : ∀ i < 32 * p.du * p.k, σ15.cell ct.arr (Loc.base σ ct + i) =
      σ13.cell ct.arr (Loc.base σ ct + i) := fun i hi => by
    rw [L3 _ (Or.inl (by omega)), cell_of_arr ct14]
  have hfirst : bytesOf σ15 ct.arr (Loc.base σ ct) (32 * p.du * p.k) =
      encodeVec p.du (Array.ofFn (n := p.k) fun i =>
        (encUF p (bytesOf σ ek.arr (Loc.base σ ek + 384 * p.k) 32)
          (bytesOf σ r.arr (Loc.base σ r) 32) i.val).map (compress p.du)) := by
    rw [bytesOf_congr' hcell]
    exact bytesOf_encodeVec σ13 ct.arr _ p.du (fun j => (encUF p
      (bytesOf σ ek.arr (Loc.base σ ek + 384 * p.k) 32) (bytesOf σ r.arr (Loc.base σ r) 32)
        j).map (compress p.du)) p.k
      (fun j hj => by rw [(C2 j hj).1, polyOf_of_arr U12, hUj j hj])
  refine ⟨?_, ?_⟩
  · rw [hcl, bytesOf_append, hfirst, L1, kpkeEncrypt_cells]
  · rw [hcl]
    refine isBytes_append' ?_ L2
    exact isBytes_congr' hcell (isBytes_chunks p.k (fun j hj => (C2 j hj).2))


/-- **ML-KEM.Decaps_internal with `Â` given**: `decapsAS` writes `decapsInternal p dk c` (32
bytes) at `ss`, for `c` the `ctLen` bytes of `ct` and any `dk` whose parts `dk_PKE ‖ ek ‖ h ‖ z`
are the bytes at `dkPke`, `ek`, `h` and `z`, when `pfx ++ "EA"` holds `Â` for the `ρ` in `ek`
(as `prepareProg` leaves it) and the steps before the re-encryption do not write it. -/
theorem run_decapsAS (p : Params) (hp : ParamsOK p) (pfx : String) (dkPke ek h z : Loc)
    (ct ss : Arr) (hn : DecapsNames p pfx dkPke ek h z ct ss)
    (aW : ∀ s ∈ [tablesS (pfx ++ "Z") (pfx ++ "G"),
        kpkeDecryptS p (pfx ++ "D") (pfx ++ "Z") (pfx ++ "G") dkPke ⟨ct, 0⟩ ⟨pfx ++ "gi", 0⟩,
        copyS (pfx ++ "c") ⟨pfx ++ "gi", 32⟩ h 32,
        sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64 (pfx ++ "go") 0,
        copyS (pfx ++ "c") ⟨pfx ++ "ji", 0⟩ z 32,
        copyS (pfx ++ "c") ⟨pfx ++ "ji", 32⟩ ⟨ct, 0⟩ p.ctLen,
        shake256S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "ji") 0 (32 + p.ctLen) (pfx ++ "kb") 0 32],
      pfx ++ "E" ++ "A" ∉ s.wa) (σ : State)
    (hbd : Loc.base σ dkPke + 384 * p.k < 2 ^ 50) (hbe : Loc.base σ ek + 384 * p.k + 32 < 2 ^ 50)
    (hbh : Loc.base σ h + 32 < 2 ^ 50) (hbz : Loc.base σ z + 32 < 2 ^ 50)
    (hdk : IsBytes σ dkPke.arr (Loc.base σ dkPke) (384 * p.k))
    (hek : IsBytes σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
    (hh : IsBytes σ h.arr (Loc.base σ h) 32) (hz : IsBytes σ z.arr (Loc.base σ z) 32)
    (hc : IsBytes σ ct 0 p.ctLen)
    (hMat : ∀ i < p.k, ∀ j < p.k,
      polyOf σ (pfx ++ "E" ++ "A") (256 * (p.k * i + j)) =
        sampleNTT (((bytesOf σ ek.arr (Loc.base σ ek + 384 * p.k) 32).push j.toUInt8).push i.toUInt8) ∧
      IsCoeffs σ (pfx ++ "E" ++ "A") (256 * (p.k * i + j)))
    (dk : Bytes)
    (e1 : dk.extract 0 (384 * p.k) = bytesOf σ dkPke.arr (Loc.base σ dkPke) (384 * p.k))
    (e2 : dk.extract (384 * p.k) (768 * p.k + 32) =
      bytesOf σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
    (e3 : dk.extract (768 * p.k + 32) (768 * p.k + 64) = bytesOf σ h.arr (Loc.base σ h) 32)
    (e4 : dk.extract (768 * p.k + 64) (768 * p.k + 96) = bytesOf σ z.arr (Loc.base σ z) 32) :
    bytesOf (run (decapsAS p pfx dkPke ek h z ct ss) σ) ss 0 32 =
      decapsInternal p dk (bytesOf σ ct 0 p.ctLen) ∧
    IsBytes (run (decapsAS p pfx dkPke ek h z ct ss) σ) ss 0 32 := by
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
  rw [decapsAS_eq]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_nil]
  -- tables
  obtain ⟨T1, T2, -, -, T5, -⟩ := PolyProof.run_tablesS (pfx ++ "Z") (pfx ++ "G") hZG σ
  have a1 : (run (tablesS (pfx ++ "Z") (pfx ++ "G")) σ).arr (pfx ++ "E" ++ "A") =
      σ.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp)) σ
  generalize run (tablesS (pfx ++ "Z") (pfx ++ "G")) σ = σ1 at T1 T2 T5 a1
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
  have a2 : (run (kpkeDecryptS p (pfx ++ "D") (pfx ++ "Z") (pfx ++ "G") dkPke ⟨ct, 0⟩
        ⟨pfx ++ "gi", 0⟩) σ1).arr (pfx ++ "E" ++ "A") =
      σ1.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp)) σ1
  generalize run (kpkeDecryptS p (pfx ++ "D") (pfx ++ "Z") (pfx ++ "G") dkPke ⟨ct, 0⟩
    ⟨pfx ++ "gi", 0⟩) σ1 = σ2 at D1 D2 D3 dW' a2
  generalize hmv : kpkeDecrypt p (bytesOf σ dkPke.arr (Loc.base σ dkPke) (384 * p.k))
    (bytesOf σ ct 0 p.ctLen) = m' at D1 ⊢
  -- m' ‖ h
  obtain ⟨C1, -, C3, C4⟩ := run_copyS (pfx ++ "c") ⟨pfx ++ "gi", 32⟩ h 32 c1 σ2
    (by rw [bH]; omega) (by rw [b32]; omega)
  rw [b32, bH] at C1
  rw [b32] at C3
  simp only [] at C1 C3 C4
  have a3 : (run (copyS (pfx ++ "c") ⟨pfx ++ "gi", 32⟩ h 32) σ2).arr (pfx ++ "E" ++ "A") =
      σ2.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp)) σ2
  generalize run (copyS (pfx ++ "c") ⟨pfx ++ "gi", 32⟩ h 32) σ2 = σ3 at C1 C3 C4 a3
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
  have a4 : (run (sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64 (pfx ++ "go") 0) σ3).arr (pfx ++ "E" ++ "A") =
      σ3.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp)) σ3
  generalize run (sha3_512S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "gi") 0 64 (pfx ++ "go") 0) σ3 = σ4
    at S1 S2 S4 a4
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
  have a5 : (run (copyS (pfx ++ "c") ⟨pfx ++ "ji", 0⟩ z 32) σ4).arr (pfx ++ "E" ++ "A") =
      σ4.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp)) σ4
  generalize run (copyS (pfx ++ "c") ⟨pfx ++ "ji", 0⟩ z 32) σ4 = σ5 at J1 J4 a5
  have ct5 : σ5.arr ct = σ.arr ct := by rw [J4 _ ctji, ct4]
  obtain ⟨L1, -, L3, L4⟩ := run_copyS (pfx ++ "c") ⟨pfx ++ "ji", 32⟩ ⟨ct, 0⟩ p.ctLen c3 σ5
    (by rw [base_zero]; omega) (by rw [b32]; omega)
  rw [b32, base_zero] at L1
  rw [b32] at L3
  simp only [] at L1 L3 L4
  have a6 : (run (copyS (pfx ++ "c") ⟨pfx ++ "ji", 32⟩ ⟨ct, 0⟩ p.ctLen) σ5).arr (pfx ++ "E" ++ "A") =
      σ5.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp)) σ5
  generalize run (copyS (pfx ++ "c") ⟨pfx ++ "ji", 32⟩ ⟨ct, 0⟩ p.ctLen) σ5 = σ6 at L1 L3 L4 a6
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
  have a7 : (run (shake256S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "ji") 0 (32 + p.ctLen) (pfx ++ "kb")
        0 32) σ6).arr (pfx ++ "E" ++ "A") =
      σ6.arr (pfx ++ "E" ++ "A") :=
    run_arr_of_not_mem _ _ (aW _ (by simp)) σ6
  generalize run (shake256S (pfx ++ "H") (pfx ++ "HS") (pfx ++ "ji") 0 (32 + p.ctLen) (pfx ++ "kb")
    0 32) σ6 = σ7 at K1 K2 K4 a7
  have A7 : σ7.arr (pfx ++ "E" ++ "A") = σ.arr (pfx ++ "E" ++ "A") := by
    rw [a7, a6, a5, a4, a3, a2, a1]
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
  obtain ⟨E1, E2⟩ := run_kpkeEncryptAS p hp (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z")
    (pfx ++ "G") ek ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩ en σ7
    (fun i hi => by rw [cell_of_arr Z7]; exact T1 i hi)
    (fun i hi => by rw [cell_of_arr Γ7]; exact T2 i hi)
    (by rw [bE]; omega) (by rw [base_zero]; omega) (show 32 + 32 < 2 ^ 50 by omega)
    (by rw [base_zero]; omega) (by rw [bE]; exact isBytes_of_arr ek7 hek) gB rB
    (fun i hi j hj => by
      rw [bE, bytesOf_of_arr ek7, polyOf_of_arr A7]
      exact ⟨(hMat i hi j hj).1, isCoeffs_of_arr A7 (hMat i hi j hj).2⟩)
  simp only [base_zero, b32, bE σ7] at E1 E2
  rw [bytesOf_of_arr ek7, gV, rV] at E1
  have eW' : ∀ a ∈ [pfx ++ "kb", pfx ++ "go", ct],
      (run (kpkeEncryptAS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
        ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ⟨pfx ++ "c2", 0⟩) σ7).arr a = σ7.arr a :=
    fun a ha => run_arr_of_not_mem _ a (fun hm => eW a ha (wa_kpkeEncryptAS _ _ _ _ _ _ _ _ _ _ _ hm)) σ7
  generalize run (kpkeEncryptAS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G")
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
