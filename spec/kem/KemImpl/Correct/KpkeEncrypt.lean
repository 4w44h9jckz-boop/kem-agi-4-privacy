import KemImpl.Correct.KpkeEncryptLoops

/-!
# K-PKE.Encrypt

`run_kpkeEncryptS`: `kpkeEncryptS` writes `K-PKE.Encrypt(ek_PKE, m, r)` at `ct`.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt kpkeEncryptS decodeS decompressS nttS dotS invNttS
  addS compressS encodeS genMatrixS prfCbdS sampleBlocks sampleFuel)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base GenMatrixOK)

theorem plusN_vars (l : Loc) (n : Nat) (h : l.off.vars = []) : (l.plusN n).off.vars = [] := by
  show (addOff l.off (cst n)).vars = []
  unfold addOff
  split
  · rfl
  · show l.off.vars ++ (cst n).vars = []; rw [h]; rfl

theorem isBytes_append' {σ : State} {A : Arr} {o n m : Nat} (h1 : IsBytes σ A o n)
    (h2 : IsBytes σ A (o + n) m) : IsBytes σ A o (n + m) := fun i hi => by
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega); rwa [show o + n + (i - n) = o + i by omega] at this

theorem isBytes_chunks {σ : State} {A : Arr} {o c : Nat} :
    ∀ k, (∀ j < k, IsBytes σ A (o + c * j) c) → IsBytes σ A o (c * k)
  | 0, _ => fun i hi => absurd hi (by simp)
  | k + 1, h => by
    rw [Nat.mul_succ]
    exact isBytes_append' (isBytes_chunks k (fun j hj => h j (by omega))) (h k (by omega))

/-- The names `kpkeEncryptS p pfx hp hS Z Γ ek m r ct` needs apart. -/
structure EncNames (p : Params) (pfx hp : String) (hS Z Γ : Arr) (ek m r ct : Loc) : Prop where
  d1 : Codec.DecodeNames (pfx ++ "d") 12 (ek.plus (v (pfx ++ "i") * 384))
    (polyAt (pfx ++ "T") (v (pfx ++ "i")))
  gW : ∀ a ∈ [pfx ++ "T", ek.arr, m.arr, r.arr, Z, Γ],
    a ∉ (genMatrixS (pfx ++ "a") p.k (ek.plusN (384 * p.k)) (pfx ++ "A")).wa
  p1 : PrfNames (pfx ++ "r") hp hS p.η₁ r ⟨pfx ++ "Y", 0⟩
  p1W : ∀ a ∈ [pfx ++ "T", pfx ++ "A", m.arr, r.arr, Z, Γ],
    a ∉ (prfCbdS (pfx ++ "r") hp hS p.η₁ r 0 p.k ⟨pfx ++ "Y", 0⟩).wa
  p2 : PrfNames (pfx ++ "q") hp hS p.η₂ r ⟨pfx ++ "E", 0⟩
  p2W : ∀ a ∈ [pfx ++ "T", pfx ++ "A", pfx ++ "Y", m.arr, Z, Γ],
    a ∉ (prfCbdS (pfx ++ "q") hp hS p.η₂ r p.k (p.k + 1) ⟨pfx ++ "E", 0⟩).wa
  n1 : PolyProof.NttNames (pfx ++ "n") Z (polyAt (pfx ++ "Y") (v (pfx ++ "i")))
  m1 : PolyProof.DotNames (pfx ++ "m") Γ (pfx ++ "A") (pfx ++ "Y")
    (polyAt (pfx ++ "U") (v (pfx ++ "i")))
  iD : pfx ++ "i" ∉ PolyProof.dotVars (pfx ++ "m")
  n2 : PolyProof.InvNames (pfx ++ "n") Z (polyAt (pfx ++ "U") (v (pfx ++ "i")))
  iI : pfx ++ "i" ∉ PolyProof.invVars (pfx ++ "n")
  s1 : PolyProof.ZipNames (pfx ++ "s") (polyAt (pfx ++ "U") (v (pfx ++ "i")))
    (polyAt (pfx ++ "E") (v (pfx ++ "i"))) (polyAt (pfx ++ "U") (v (pfx ++ "i")))
  d2 : Codec.DecodeNames (pfx ++ "d") 1 m ⟨pfx ++ "M", 0⟩
  s2 : PolyProof.MapNames (pfx ++ "s") ⟨pfx ++ "M", 0⟩
  m2 : PolyProof.DotNames (pfx ++ "m") Γ (pfx ++ "T") (pfx ++ "Y") ⟨pfx ++ "W", 0⟩
  n3 : PolyProof.InvNames (pfx ++ "n") Z ⟨pfx ++ "W", 0⟩
  s3 : PolyProof.ZipNames (pfx ++ "s") ⟨pfx ++ "W", 0⟩ (polyAt (pfx ++ "E") (cst p.k))
    ⟨pfx ++ "W", 0⟩
  s4 : PolyProof.ZipNames (pfx ++ "s") ⟨pfx ++ "W", 0⟩ ⟨pfx ++ "M", 0⟩ ⟨pfx ++ "W", 0⟩
  s5 : PolyProof.MapNames (pfx ++ "s") (polyAt (pfx ++ "U") (v (pfx ++ "i")))
  iC : pfx ++ "i" ∉ PolyProof.mapVars (pfx ++ "s")
  e1 : Codec.EncodeNames (pfx ++ "e") (polyAt (pfx ++ "U") (v (pfx ++ "i")))
    (ct.plus (v (pfx ++ "i") * cst (32 * p.du)))
  s6 : PolyProof.MapNames (pfx ++ "s") ⟨pfx ++ "W", 0⟩
  e2 : Codec.EncodeNames (pfx ++ "e") ⟨pfx ++ "W", 0⟩ (ct.plusN (32 * p.du * p.k))
  mA : ∀ a ∈ [pfx ++ "T", pfx ++ "Y", pfx ++ "U"], m.arr ≠ a
  rT : r.arr ≠ pfx ++ "T"
  ZA : ∀ a ∈ [pfx ++ "T", pfx ++ "Y", pfx ++ "E", pfx ++ "U", pfx ++ "W", pfx ++ "M"], Z ≠ a
  ΓA : ∀ a ∈ [pfx ++ "T", pfx ++ "Y", pfx ++ "E", pfx ++ "U", pfx ++ "M"], Γ ≠ a
  ekOff : ek.off.vars = []
  mOff : m.off.vars = []
  rOff : r.off.vars = []
  ctOff : ct.off.vars = []

theorem kpkeEncryptS_eq (p : Params) (pfx hp : String) (hS Z Γ : Arr) (ek m r ct : Loc) :
    kpkeEncryptS p pfx hp hS Z Γ ek m r ct = block [
      forR (pfx ++ "i") 0 (cst p.k) (decodeS (pfx ++ "d") 12 (ek.plus (v (pfx ++ "i") * 384))
        (polyAt (pfx ++ "T") (v (pfx ++ "i")))),
      genMatrixS (pfx ++ "a") p.k (ek.plusN (384 * p.k)) (pfx ++ "A"),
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

set_option maxRecDepth 20000 in
/-- **K-PKE.Encrypt**: `kpkeEncryptS` writes `K-PKE.Encrypt(ek_PKE, m, r)` (`ctLen` bytes) at
`ct`, where `ek_PKE` is the `384k + 32` bytes at `ek`, `m` and `r` the 32 bytes at `m` and `r`.
Needs `GenMatrixOK` for its matrix sampler and `MatrixWithin` for `ρ`. -/
theorem run_kpkeEncryptS (p : Params) (hp : ParamsOK p) (pfx hpx : String) (hS Z Γ : Arr)
    (ek m r ct : Loc) (hn : EncNames p pfx hpx hS Z Γ ek m r ct)
    (hG : GenMatrixOK (pfx ++ "a") p.k (pfx ++ "A")) (σ : State)
    (hz : PolyProof.ZetaIn σ Z) (hg : PolyProof.GammaIn σ Γ)
    (hbe : Loc.base σ ek + 384 * p.k + 32 < 2 ^ 50) (hbm : Loc.base σ m + 32 < 2 ^ 50)
    (hbr : Loc.base σ r + 32 < 2 ^ 50) (hbc : Loc.base σ ct + p.ctLen < 2 ^ 50)
    (hek : IsBytes σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
    (hm : IsBytes σ m.arr (Loc.base σ m) 32) (hr : IsBytes σ r.arr (Loc.base σ r) 32)
    (hW : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (bytesOf σ ek.arr (Loc.base σ ek + 384 * p.k) 32)) :
    bytesOf (run (kpkeEncryptS p pfx hpx hS Z Γ ek m r ct) σ) ct.arr (Loc.base σ ct) p.ctLen =
      kpkeEncrypt p (bytesOf σ ek.arr (Loc.base σ ek) (384 * p.k + 32))
        (bytesOf σ m.arr (Loc.base σ m) 32) (bytesOf σ r.arr (Loc.base σ r) 32) ∧
    IsBytes (run (kpkeEncryptS p pfx hpx hS Z Γ ek m r ct) σ) ct.arr (Loc.base σ ct) p.ctLen := by
  obtain ⟨d1, gW, p1, p1W, p2, p2W, n1, m1, iD, n2, iI, s1, d2, s2, m2, n3, s3, s4, s5, iC, e1,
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
  rw [kpkeEncryptS_eq]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  -- 2: t̂
  obtain ⟨D1, D2⟩ := run_decode12Loop (pfx ++ "d") (pfx ++ "i") ek (pfx ++ "T") p.k hk4 d1 ekOff σ
    (by omega) (fun j hj => hek j (by omega))
  generalize run (forR (pfx ++ "i") 0 (cst p.k) (decodeS (pfx ++ "d") 12
    (ek.plus (v (pfx ++ "i") * 384)) (polyAt (pfx ++ "T") (v (pfx ++ "i"))))) σ = σ1 at D1 D2
  -- 3–8: Â
  have hρb : Loc.base σ1 (ek.plusN (384 * p.k)) = Loc.base σ ek + 384 * p.k := by
    rw [base_plusN _ _ _ (by rw [bE]; omega), bE]
  have ek1 : σ1.arr ek.arr = σ.arr ek.arr := D1 _ hekT
  have G := hG (ek.plusN (384 * p.k)) σ1 (gW ek.arr (by simp))
    (fun x hx => by rw [plusN_vars _ _ ekOff] at hx; cases hx) (by rw [hρb]; omega)
    (by rw [hρb]; intro j hj; simp only [loc_plusN_arr]; rw [cell_of_arr ek1, Nat.add_assoc]
        exact hek _ (by omega))
    (by rw [hρb]; exact (bytesOf_of_arr ek1 _ _).symm ▸ hW)
  rw [hρb] at G
  simp only [loc_plusN_arr] at G
  rw [bytesOf_of_arr ek1] at G
  have g2 : ∀ a ∈ [pfx ++ "T", ek.arr, m.arr, r.arr, Z, Γ],
      (run (genMatrixS (pfx ++ "a") p.k (ek.plusN (384 * p.k)) (pfx ++ "A")) σ1).arr a = σ1.arr a :=
    fun a ha => run_arr_of_not_mem _ a (gW a ha) σ1
  generalize run (genMatrixS (pfx ++ "a") p.k (ek.plusN (384 * p.k)) (pfx ++ "A")) σ1 = σ2 at G g2
  -- 9–12: y
  have r2 : σ2.arr r.arr = σ.arr r.arr := by rw [g2 r.arr (by simp), D1 _ rT]
  obtain ⟨P1, -⟩ := run_prfCbdS (pfx ++ "r") hpx hS p.η₁ hη1.1 hη1.2 r 0 p.k ⟨pfx ++ "Y", 0⟩ p1 σ2
    (by omega) (by rw [bR]; omega) (by rw [base_zero]; omega)
    (by rw [bR]; intro j hj; rw [cell_of_arr r2]; exact hr j hj)
  simp only [base_zero, Nat.zero_add, bR σ2, bytesOf_of_arr r2] at P1
  have q3 : ∀ a ∈ [pfx ++ "T", pfx ++ "A", m.arr, r.arr, Z, Γ],
      (run (prfCbdS (pfx ++ "r") hpx hS p.η₁ r 0 p.k ⟨pfx ++ "Y", 0⟩) σ2).arr a = σ2.arr a :=
    fun a ha => run_arr_of_not_mem _ a (p1W a ha) σ2
  generalize run (prfCbdS (pfx ++ "r") hpx hS p.η₁ r 0 p.k ⟨pfx ++ "Y", 0⟩) σ2 = σ3 at P1 q3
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
    rw [q4 Z (by simp), q3 Z (by simp), g2 Z (by simp), D1 _ hZT]
  have hΓ4 : σ4.arr Γ = σ.arr Γ := by
    rw [q4 Γ (by simp), q3 Γ (by simp), g2 Γ (by simp), D1 _ hΓT]
  have Y4 : σ4.arr (pfx ++ "Y") = σ3.arr (pfx ++ "Y") := q4 _ (by simp)
  obtain ⟨N1, N2⟩ := run_nttLoop (pfx ++ "n") (pfx ++ "i") Z (pfx ++ "Y") p.k (by omega) n1 σ4
    (fun j hj => by rw [cell_of_arr hZ4]; exact hz j hj)
    (fun j hj => isCoeffs_of_arr Y4 (P1 j hj).2)
  generalize run (forR (pfx ++ "i") 0 (cst p.k) (nttS (pfx ++ "n") Z
    (polyAt (pfx ++ "Y") (v (pfx ++ "i"))))) σ4 = σ5 at N1 N2
  have Yv : ∀ j < p.k, polyOf σ5 (pfx ++ "Y") (256 * j) =
      yHatF p (bytesOf σ r.arr (Loc.base σ r) 32) j := fun j hj => by
    rw [(N2 j hj).1, polyOf_of_arr Y4, (P1 j hj).1]; rfl
  have A5 : σ5.arr (pfx ++ "A") = σ2.arr (pfx ++ "A") := by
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
    rw [U1 _ hmU, N1 _ hmY, q4 m.arr (by simp), q3 m.arr (by simp), g2 m.arr (by simp), D1 _ hmT]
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
    rw [V3.arrs _ nTM, M4 _ nTM, U1 _ nTU, N1 _ nTY, q4 _ (by simp), q3 _ (by simp),
      g2 _ (by simp)]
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

end KemImpl.Correct.KPKE
