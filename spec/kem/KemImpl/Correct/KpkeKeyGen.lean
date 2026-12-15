import KemImpl.Correct.KpkeEncrypt

/-!
# K-PKE.KeyGen (after `G`)

`run_kpkeKeyGenS`: from `ρ` and `σ` in place, `kpkeKeyGenS` writes `ByteEncode_12(t̂)` at `ekT`
and `ByteEncode_12(ŝ)` at `dkPke` (`kgVecs`, `KpkeSpec.lean`).
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt kpkeKeyGenS nttS dotS addS encodeS genMatrixS prfCbdS
  sampleBlocks sampleFuel)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base GenMatrixOK)

theorem map_ofFn' {α β : Type} {n : Nat} (f : α → β) (g : Fin n → α) :
    (Array.ofFn g).map f = Array.ofFn fun i => f (g i) := by
  rw [Array.map_ofFn]; rfl

theorem kgVecs_fst (p : Params) (ρ S : Bytes) : (kgVecs p ρ S).1 = Array.ofFn (n := p.k) fun i =>
    polyAdd (dot (Array.ofFn (n := p.k) fun j => sampleNTT ((ρ.push j.val.toUInt8).push i.val.toUInt8))
      (Array.ofFn (n := p.k) fun j => yHatF p S j.val)) (yHatF p S (p.k + i.val)) := by
  unfold kgVecs
  simp only []
  rw [map_ofFn', map_ofFn', matVec_genMatrix, zipWith_ofFn]
  rfl

theorem kgVecs_snd (p : Params) (ρ S : Bytes) :
    (kgVecs p ρ S).2 = Array.ofFn (n := p.k) fun j => yHatF p S j.val := by
  unfold kgVecs
  simp only []
  rw [map_ofFn']
  rfl

theorem coeff_lt_4096 {σ : State} {A : Arr} {o : Nat} (h : IsCoeffs σ A o) :
    ∀ i < 256, (σ.cell A (o + i)).toNat < 2 ^ 12 := fun i hi =>
  Nat.lt_of_lt_of_le (h i hi) (by decide)

def kgBody (p : Params) (pfx : String) (Γ : Arr) (ekT dkPke : Loc) : Stmt := block [
  dotS (pfx ++ "m") Γ p.k (pfx ++ "A") (fun j => (v (pfx ++ "i") * cst p.k + j) <<< 8) (pfx ++ "V")
    (fun j => j <<< 8) (polyAt (pfx ++ "T") (v (pfx ++ "i"))),
  addS (pfx ++ "s") (polyAt (pfx ++ "T") (v (pfx ++ "i")))
    (polyAt (pfx ++ "V") (v (pfx ++ "i") + cst p.k)) (polyAt (pfx ++ "T") (v (pfx ++ "i"))),
  encodeS (pfx ++ "e") 12 (polyAt (pfx ++ "T") (v (pfx ++ "i"))) (ekT.plus (v (pfx ++ "i") * 384)),
  encodeS (pfx ++ "e") 12 (polyAt (pfx ++ "V") (v (pfx ++ "i"))) (dkPke.plus (v (pfx ++ "i") * 384))]

/-- Step 18–20 loop. -/
theorem run_kgLoop (p : Params) (hp : ParamsOK p) (pfx : String) (Γ : Arr) (ekT dkPke : Loc)
    (m1 : PolyProof.DotNames (pfx ++ "m") Γ (pfx ++ "A") (pfx ++ "V")
      (polyAt (pfx ++ "T") (v (pfx ++ "i"))))
    (iD : pfx ++ "i" ∉ PolyProof.dotVars (pfx ++ "m"))
    (s1 : PolyProof.ZipNames (pfx ++ "s") (polyAt (pfx ++ "T") (v (pfx ++ "i")))
      (polyAt (pfx ++ "V") (v (pfx ++ "i") + cst p.k)) (polyAt (pfx ++ "T") (v (pfx ++ "i"))))
    (iZ : pfx ++ "i" ∉ PolyProof.zipVars (pfx ++ "s"))
    (e1 : Codec.EncodeNames (pfx ++ "e") (polyAt (pfx ++ "T") (v (pfx ++ "i")))
      (ekT.plus (v (pfx ++ "i") * 384)))
    (iE : pfx ++ "i" ∉ (encodeS (pfx ++ "e") 12 (polyAt (pfx ++ "T") (v (pfx ++ "i")))
      (ekT.plus (v (pfx ++ "i") * 384))).wv)
    (e2 : Codec.EncodeNames (pfx ++ "e") (polyAt (pfx ++ "V") (v (pfx ++ "i")))
      (dkPke.plus (v (pfx ++ "i") * 384)))
    (ekA : ∀ a ∈ [pfx ++ "A", pfx ++ "V"], ekT.arr ≠ a)
    (dkA : ∀ a ∈ [pfx ++ "A", pfx ++ "T", ekT.arr], dkPke.arr ≠ a)
    (ΓA : ∀ a ∈ [ekT.arr, dkPke.arr], Γ ≠ a)
    (ekOff : ekT.off.vars = []) (dkOff : dkPke.off.vars = []) (σ : State)
    (hg : PolyProof.GammaIn σ Γ)
    (hbe : Loc.base σ ekT + 384 * p.k < 2 ^ 50) (hbd : Loc.base σ dkPke + 384 * p.k < 2 ^ 50)
    (hA : ∀ i < p.k, ∀ j < p.k, IsCoeffs σ (pfx ++ "A") (256 * (p.k * i + j)))
    (hV : ∀ j < 2 * p.k, IsCoeffs σ (pfx ++ "V") (256 * j)) :
    (∀ j < p.k, bytesOf (run (forR (pfx ++ "i") 0 (cst p.k) (kgBody p pfx Γ ekT dkPke)) σ) ekT.arr
        (Loc.base σ ekT + 384 * j) 384 =
        byteEncode 12 (polyAdd (dot
          (Array.ofFn (n := p.k) fun l => polyOf σ (pfx ++ "A") (256 * (p.k * j + l.val)))
          (Array.ofFn (n := p.k) fun l => polyOf σ (pfx ++ "V") (256 * l.val)))
          (polyOf σ (pfx ++ "V") (256 * (j + p.k)))) ∧
      IsBytes (run (forR (pfx ++ "i") 0 (cst p.k) (kgBody p pfx Γ ekT dkPke)) σ) ekT.arr
        (Loc.base σ ekT + 384 * j) 384) ∧
    (∀ j < p.k, bytesOf (run (forR (pfx ++ "i") 0 (cst p.k) (kgBody p pfx Γ ekT dkPke)) σ) dkPke.arr
        (Loc.base σ dkPke + 384 * j) 384 = byteEncode 12 (polyOf σ (pfx ++ "V") (256 * j)) ∧
      IsBytes (run (forR (pfx ++ "i") 0 (cst p.k) (kgBody p pfx Γ ekT dkPke)) σ) dkPke.arr
        (Loc.base σ dkPke + 384 * j) 384) := by
  have hk4 := hp.k4
  have nAT : pfx ++ "A" ≠ pfx ++ "T" := by sne
  have nVT : pfx ++ "V" ≠ pfx ++ "T" := by sne
  have hTe : pfx ++ "T" ≠ ekT.arr := e1.arrs
  have hVd : pfx ++ "V" ≠ dkPke.arr := e2.arrs
  have heA := ekA (pfx ++ "A") (by simp)
  have heV := ekA (pfx ++ "V") (by simp)
  have hdA := dkA (pfx ++ "A") (by simp)
  have hdT := dkA (pfx ++ "T") (by simp)
  have hde := dkA ekT.arr (by simp)
  have hΓT : Γ ≠ pfx ++ "T" := Ne.symm m1.hΓ
  have hΓe := ΓA ekT.arr (by simp)
  have hΓd := ΓA dkPke.arr (by simp)
  have bE := fun τ => base_const ekT ekOff σ τ
  have bD := fun τ => base_const dkPke dkOff σ τ
  have key := PolyProof.run_forR (pfx ++ "i") (cst p.k) (kgBody p pfx Γ ekT dkPke) σ p.k
    (by omega) rfl
    (fun m τ => (∀ a, a ≠ pfx ++ "T" → a ≠ ekT.arr → a ≠ dkPke.arr → τ.arr a = σ.arr a) ∧
      (∀ j < m, bytesOf τ ekT.arr (Loc.base σ ekT + 384 * j) 384 =
        byteEncode 12 (polyAdd (dot
          (Array.ofFn (n := p.k) fun l => polyOf σ (pfx ++ "A") (256 * (p.k * j + l.val)))
          (Array.ofFn (n := p.k) fun l => polyOf σ (pfx ++ "V") (256 * l.val)))
          (polyOf σ (pfx ++ "V") (256 * (j + p.k)))) ∧
        IsBytes τ ekT.arr (Loc.base σ ekT + 384 * j) 384) ∧
      (∀ j < m, bytesOf τ dkPke.arr (Loc.base σ dkPke + 384 * j) 384 =
          byteEncode 12 (polyOf σ (pfx ++ "V") (256 * j)) ∧
        IsBytes τ dkPke.arr (Loc.base σ dkPke + 384 * j) 384))
    ⟨fun _ _ _ _ => rfl, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
    (by
      intro m hm τ ⟨PA, PE, PD⟩
      have hmk : 384 * m + 384 ≤ 384 * p.k := by omega
      generalize hτ0 : τ.set (pfx ++ "i") m.toUInt64 = τ0
      have g0 : τ0.get (pfx ++ "i") = m.toUInt64 := by rw [← hτ0, State.get_set_self]
      have a0 : ∀ a, a ≠ pfx ++ "T" → a ≠ ekT.arr → a ≠ dkPke.arr → τ0.arr a = σ.arr a :=
        fun a h1 h2 h3 => by rw [← hτ0]; exact PA a h1 h2 h3
      have A0 : τ0.arr (pfx ++ "A") = σ.arr (pfx ++ "A") := a0 _ nAT (Ne.symm heA) (Ne.symm hdA)
      have V0 : τ0.arr (pfx ++ "V") = σ.arr (pfx ++ "V") := a0 _ nVT (Ne.symm heV) hVd
      have hbT0 : Loc.base τ0 (polyAt (pfx ++ "T") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g0 (by omega)
      have hoff : ∀ j < p.k, ∀ τ' : State,
          (∀ x, x ∉ PolyProof.dotVars (pfx ++ "m") → τ'.get x = τ0.get x) →
          τ'.get (pfx ++ "m" ++ "j") = j.toUInt64 →
          (eval τ' ((fun (e : Exp) => (v (pfx ++ "i") * cst p.k + e) <<< 8)
            (v (pfx ++ "m" ++ "j")))).toNat = 256 * (p.k * m + j) := by
        intro j hj τ' h1 h2
        have e1 : τ'.get (pfx ++ "i") = m.toUInt64 := by rw [h1 _ iD, g0]
        have hkm : p.k * m ≤ 4 * 4 := Nat.mul_le_mul hk4 (by omega)
        have ev : eval τ' (v (pfx ++ "i") * cst p.k + v (pfx ++ "m" ++ "j")) =
            (p.k * m + j).toUInt64 := by
          show τ'.get (pfx ++ "i") * p.k.toUInt64 + τ'.get (pfx ++ "m" ++ "j") = _
          rw [h2, e1, w_mul, w_add, Nat.mul_comm m]
        rw [eval_shl8 τ' _ _ ev (by omega), w_toNat _ (by omega)]
      have hoffV : ∀ j < p.k, ∀ τ' : State,
          (∀ x, x ∉ PolyProof.dotVars (pfx ++ "m") → τ'.get x = τ0.get x) →
          τ'.get (pfx ++ "m" ++ "j") = j.toUInt64 →
          (eval τ' ((fun (e : Exp) => e <<< 8) (v (pfx ++ "m" ++ "j")))).toNat = 256 * j := by
        intro j hj τ' _ h2
        rw [eval_shl8 τ' (v (pfx ++ "m" ++ "j")) j h2 (by omega), w_toNat _ (by omega)]
      obtain ⟨t1, t2, t3⟩ := PolyProof.run_dotS (pfx ++ "m") Γ p.k hk4 (pfx ++ "A")
        (fun j => (v (pfx ++ "i") * cst p.k + j) <<< 8) (pfx ++ "V") (fun j => j <<< 8)
        (polyAt (pfx ++ "T") (v (pfx ++ "i"))) m1 τ0 (fun j => 256 * (p.k * m + j))
        (fun j => 256 * j) hoff hoffV
        (fun j hj => by
          have hkm : p.k * m ≤ 4 * 4 := Nat.mul_le_mul hk4 (by omega)
          omega)
        (fun j hj => by omega)
        (fun j hj => isCoeffs_of_arr A0 (hA m hm j hj))
        (fun j hj => isCoeffs_of_arr V0 (hV j (by omega)))
        (fun j hj => by rw [cell_of_arr (a0 _ hΓT hΓe hΓd)]; exact hg j hj) (by rw [hbT0]; omega)
      rw [hbT0] at t1 t2 t3
      simp only [polyAt_arr] at t1 t2 t3
      unfold kgBody
      rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
      generalize run (dotS (pfx ++ "m") Γ p.k (pfx ++ "A")
        (fun j => (v (pfx ++ "i") * cst p.k + j) <<< 8) (pfx ++ "V") (fun j => j <<< 8)
        (polyAt (pfx ++ "T") (v (pfx ++ "i")))) τ0 = τ1 at t1 t2 t3
      have g1 : τ1.get (pfx ++ "i") = m.toUInt64 := by rw [t3.vars _ iD, g0]
      have hbT1 : Loc.base τ1 (polyAt (pfx ++ "T") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g1 (by omega)
      have hbV1 : Loc.base τ1 (polyAt (pfx ++ "V") (v (pfx ++ "i") + cst p.k)) = 256 * (m + p.k) :=
        base_polyAt _ _ _ (m + p.k) (by
          show τ1.get (pfx ++ "i") + p.k.toUInt64 = _
          rw [g1, w_add]) (by omega)
      have V1 : τ1.arr (pfx ++ "V") = σ.arr (pfx ++ "V") := by rw [t3.arrs _ nVT, V0]
      obtain ⟨w1, w2, w3⟩ := PolyProof.run_addS (pfx ++ "s") (polyAt (pfx ++ "T") (v (pfx ++ "i")))
        (polyAt (pfx ++ "V") (v (pfx ++ "i") + cst p.k)) (polyAt (pfx ++ "T") (v (pfx ++ "i"))) s1 τ1
        (by rw [hbT1]; omega) (by rw [hbV1]; omega) (by rw [hbT1]; omega) (Or.inr rfl)
        (Or.inl nVT) (by rw [hbT1]; exact t2)
        (by rw [hbV1]; exact isCoeffs_of_arr V1 (hV (m + p.k) (by omega)))
      rw [hbT1, hbV1] at w1
      rw [hbT1] at w2 w3
      simp only [polyAt_arr] at w1 w2 w3
      rw [t1, polyOf_of_arr V1] at w1
      generalize run (addS (pfx ++ "s") (polyAt (pfx ++ "T") (v (pfx ++ "i")))
        (polyAt (pfx ++ "V") (v (pfx ++ "i") + cst p.k)) (polyAt (pfx ++ "T") (v (pfx ++ "i")))) τ1
        = τ2 at w1 w2 w3
      have g2 : τ2.get (pfx ++ "i") = m.toUInt64 := by rw [w3.vars _ iZ, g1]
      have hbT2 : Loc.base τ2 (polyAt (pfx ++ "T") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g2 (by omega)
      have hbE2 : Loc.base τ2 (ekT.plus (v (pfx ++ "i") * 384)) = Loc.base σ ekT + 384 * m := by
        rw [base_plus_mul _ ekT _ m 384 384 rfl g2 (by rw [bE, Nat.mul_comm m]; omega), bE,
          Nat.mul_comm m]
      obtain ⟨f1, f2, f3, f4⟩ := Codec.run_encodeS (pfx ++ "e") 12 (by omega) (Nat.le_refl _)
        (polyAt (pfx ++ "T") (v (pfx ++ "i"))) (ekT.plus (v (pfx ++ "i") * 384)) e1 τ2
        (by rw [hbT2]; omega) (by rw [hbE2]; omega) (by rw [hbT2]; exact coeff_lt_4096 w2)
      rw [hbE2, hbT2] at f1
      rw [hbE2] at f2 f3
      simp only [polyAt_arr, loc_plus_arr, show (32 * 12 : Nat) = 384 from rfl] at f1 f2 f3 f4
      rw [w1] at f1
      have g3 : (run (encodeS (pfx ++ "e") 12 (polyAt (pfx ++ "T") (v (pfx ++ "i")))
          (ekT.plus (v (pfx ++ "i") * 384))) τ2).get (pfx ++ "i") = m.toUInt64 := by
        rw [run_get_of_not_mem _ _ iE, g2]
      generalize run (encodeS (pfx ++ "e") 12 (polyAt (pfx ++ "T") (v (pfx ++ "i")))
        (ekT.plus (v (pfx ++ "i") * 384))) τ2 = τ3 at f1 f2 f3 f4 g3
      have hbV3 : Loc.base τ3 (polyAt (pfx ++ "V") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g3 (by omega)
      have hbD3 : Loc.base τ3 (dkPke.plus (v (pfx ++ "i") * 384)) = Loc.base σ dkPke + 384 * m := by
        rw [base_plus_mul _ dkPke _ m 384 384 rfl g3 (by rw [bD, Nat.mul_comm m]; omega), bD,
          Nat.mul_comm m]
      have V3 : τ3.arr (pfx ++ "V") = σ.arr (pfx ++ "V") := by
        rw [f4 _ (Ne.symm heV), w3.arrs _ nVT, V1]
      obtain ⟨h1, h2, h3, h4⟩ := Codec.run_encodeS (pfx ++ "e") 12 (by omega) (Nat.le_refl _)
        (polyAt (pfx ++ "V") (v (pfx ++ "i"))) (dkPke.plus (v (pfx ++ "i") * 384)) e2 τ3
        (by rw [hbV3]; omega) (by rw [hbD3]; omega)
        (by rw [hbV3]; exact coeff_lt_4096 (isCoeffs_of_arr V3 (hV m (by omega))))
      rw [hbD3, hbV3] at h1
      rw [hbD3] at h2 h3
      simp only [polyAt_arr, loc_plus_arr, show (32 * 12 : Nat) = 384 from rfl] at h1 h2 h3 h4
      rw [polyOf_of_arr V3] at h1
      generalize run (encodeS (pfx ++ "e") 12 (polyAt (pfx ++ "V") (v (pfx ++ "i")))
        (dkPke.plus (v (pfx ++ "i") * 384))) τ3 = τ4 at h1 h2 h3 h4
      have e4 : τ4.arr ekT.arr = τ3.arr ekT.arr := h4 _ (Ne.symm hde)
      refine ⟨fun a hT he hd => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [h4 a hd, f4 a he, w3.arrs a hT, t3.arrs a hT]; exact a0 a hT he hd
      · by_cases hjm : j < m
        · have hcell : ∀ i < 384, τ4.cell ekT.arr (Loc.base σ ekT + 384 * j + i) =
              τ.cell ekT.arr (Loc.base σ ekT + 384 * j + i) := fun i hi => by
            rw [cell_of_arr e4, f3 _ (Or.inl (by omega)), cell_of_arr (w3.arrs _ (Ne.symm hTe)),
              cell_of_arr (t3.arrs _ (Ne.symm hTe)), ← hτ0, State.cell_set]
          obtain ⟨b1, b2⟩ := PE j hjm
          exact ⟨by rw [bytesOf_congr' hcell, b1], isBytes_congr' hcell b2⟩
        · rw [show j = m by omega]
          refine ⟨?_, isBytes_of_arr e4 f2⟩
          rw [bytesOf_of_arr e4, f1]
          simp only [polyOf_of_arr A0, polyOf_of_arr V0]
      · by_cases hjm : j < m
        · have hcell : ∀ i < 384, τ4.cell dkPke.arr (Loc.base σ dkPke + 384 * j + i) =
              τ.cell dkPke.arr (Loc.base σ dkPke + 384 * j + i) := fun i hi => by
            rw [h3 _ (Or.inl (by omega)), cell_of_arr (f4 _ hde), cell_of_arr (w3.arrs _ hdT),
              cell_of_arr (t3.arrs _ hdT), ← hτ0, State.cell_set]
          obtain ⟨b1, b2⟩ := PD j hjm
          exact ⟨by rw [bytesOf_congr' hcell, b1], isBytes_congr' hcell b2⟩
        · rw [show j = m by omega]
          exact ⟨h1, h2⟩)
  exact ⟨key.2.1, key.2.2⟩

/-- The names `kpkeKeyGenS p pfx hp hS Z Γ rho sigma ekT dkPke` needs apart. -/
structure KgNames (p : Params) (pfx hp : String) (hS Z Γ : Arr) (rho sigma ekT dkPke : Loc) :
    Prop where
  gW : ∀ a ∈ [rho.arr, sigma.arr, Z, Γ], a ∉ (genMatrixS (pfx ++ "a") p.k rho (pfx ++ "A")).wa
  p1 : PrfNames (pfx ++ "r") hp hS p.η₁ sigma ⟨pfx ++ "V", 0⟩
  p1W : ∀ a ∈ [pfx ++ "A", Z, Γ],
    a ∉ (prfCbdS (pfx ++ "r") hp hS p.η₁ sigma 0 (2 * p.k) ⟨pfx ++ "V", 0⟩).wa
  n1 : PolyProof.NttNames (pfx ++ "n") Z (polyAt (pfx ++ "V") (v (pfx ++ "i")))
  m1 : PolyProof.DotNames (pfx ++ "m") Γ (pfx ++ "A") (pfx ++ "V")
    (polyAt (pfx ++ "T") (v (pfx ++ "i")))
  iD : pfx ++ "i" ∉ PolyProof.dotVars (pfx ++ "m")
  s1 : PolyProof.ZipNames (pfx ++ "s") (polyAt (pfx ++ "T") (v (pfx ++ "i")))
    (polyAt (pfx ++ "V") (v (pfx ++ "i") + cst p.k)) (polyAt (pfx ++ "T") (v (pfx ++ "i")))
  iZ : pfx ++ "i" ∉ PolyProof.zipVars (pfx ++ "s")
  e1 : Codec.EncodeNames (pfx ++ "e") (polyAt (pfx ++ "T") (v (pfx ++ "i")))
    (ekT.plus (v (pfx ++ "i") * 384))
  iE : pfx ++ "i" ∉ (encodeS (pfx ++ "e") 12 (polyAt (pfx ++ "T") (v (pfx ++ "i")))
    (ekT.plus (v (pfx ++ "i") * 384))).wv
  e2 : Codec.EncodeNames (pfx ++ "e") (polyAt (pfx ++ "V") (v (pfx ++ "i")))
    (dkPke.plus (v (pfx ++ "i") * 384))
  ekA : ∀ a ∈ [pfx ++ "A", pfx ++ "V"], ekT.arr ≠ a
  dkA : ∀ a ∈ [pfx ++ "A", pfx ++ "T", ekT.arr], dkPke.arr ≠ a
  ΓA : ∀ a ∈ [ekT.arr, dkPke.arr], Γ ≠ a
  ΓV : Γ ≠ pfx ++ "V"
  rhoOff : rho.off.vars = []
  sigOff : sigma.off.vars = []
  ekOff : ekT.off.vars = []
  dkOff : dkPke.off.vars = []

theorem kpkeKeyGenS_eq (p : Params) (pfx hp : String) (hS Z Γ : Arr) (rho sigma ekT dkPke : Loc) :
    kpkeKeyGenS p pfx hp hS Z Γ rho sigma ekT dkPke = block [
      genMatrixS (pfx ++ "a") p.k rho (pfx ++ "A"),
      prfCbdS (pfx ++ "r") hp hS p.η₁ sigma 0 (2 * p.k) ⟨pfx ++ "V", 0⟩,
      forR (pfx ++ "i") 0 (cst (2 * p.k)) (nttS (pfx ++ "n") Z (polyAt (pfx ++ "V") (v (pfx ++ "i")))),
      forR (pfx ++ "i") 0 (cst p.k) (kgBody p pfx Γ ekT dkPke)] := rfl

/-- **K-PKE.KeyGen** from `ρ` and `σ`: `kpkeKeyGenS` writes `ByteEncode_12(t̂)` (`384k` bytes) at
`ekT` and `ByteEncode_12(ŝ)` at `dkPke`, for `ρ` the 32 bytes at `rho` and `σ` those at
`sigma`. -/
theorem run_kpkeKeyGenS (p : Params) (hp : ParamsOK p) (pfx hpx : String) (hS Z Γ : Arr)
    (rho sigma ekT dkPke : Loc) (hn : KgNames p pfx hpx hS Z Γ rho sigma ekT dkPke)
    (hG : GenMatrixOK (pfx ++ "a") p.k (pfx ++ "A")) (σ : State)
    (hz : PolyProof.ZetaIn σ Z) (hg : PolyProof.GammaIn σ Γ)
    (hbρ : Loc.base σ rho + 32 < 2 ^ 50) (hbs : Loc.base σ sigma + 32 < 2 ^ 50)
    (hbe : Loc.base σ ekT + 384 * p.k < 2 ^ 50) (hbd : Loc.base σ dkPke + 384 * p.k < 2 ^ 50)
    (hρ : IsBytes σ rho.arr (Loc.base σ rho) 32) (hs : IsBytes σ sigma.arr (Loc.base σ sigma) 32)
    (hW : MatrixWithin (sampleBlocks + sampleFuel) p.k (bytesOf σ rho.arr (Loc.base σ rho) 32)) :
    bytesOf (run (kpkeKeyGenS p pfx hpx hS Z Γ rho sigma ekT dkPke) σ) ekT.arr (Loc.base σ ekT)
        (384 * p.k) =
      encodeVec 12 (kgVecs p (bytesOf σ rho.arr (Loc.base σ rho) 32)
        (bytesOf σ sigma.arr (Loc.base σ sigma) 32)).1 ∧
    IsBytes (run (kpkeKeyGenS p pfx hpx hS Z Γ rho sigma ekT dkPke) σ) ekT.arr (Loc.base σ ekT)
      (384 * p.k) ∧
    bytesOf (run (kpkeKeyGenS p pfx hpx hS Z Γ rho sigma ekT dkPke) σ) dkPke.arr
        (Loc.base σ dkPke) (384 * p.k) =
      encodeVec 12 (kgVecs p (bytesOf σ rho.arr (Loc.base σ rho) 32)
        (bytesOf σ sigma.arr (Loc.base σ sigma) 32)).2 ∧
    IsBytes (run (kpkeKeyGenS p pfx hpx hS Z Γ rho sigma ekT dkPke) σ) dkPke.arr
      (Loc.base σ dkPke) (384 * p.k) := by
  obtain ⟨gW, p1, p1W, n1, m1, iD, s1, iZ, e1, iE, e2, ekA, dkA, ΓA, hΓV, rhoOff, sigOff, ekOff,
    dkOff⟩ := hn
  have hk4 := hp.k4
  have hη1 : 1 ≤ p.η₁ ∧ p.η₁ ≤ 3 := by rcases hp.η₁ with e | e <;> omega
  have nAV : pfx ++ "A" ≠ pfx ++ "V" := by sne
  have hZV : Z ≠ pfx ++ "V" := n1.zA
  have bS := fun τ => base_const sigma sigOff σ τ
  have bE := fun τ => base_const ekT ekOff σ τ
  have bD := fun τ => base_const dkPke dkOff σ τ
  rw [kpkeKeyGenS_eq, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  -- 3–7: Â
  have G := hG rho σ (gW rho.arr (by simp)) (fun x hx => by rw [rhoOff] at hx; cases hx)
    (by omega) hρ hW
  have g1 : ∀ a ∈ [rho.arr, sigma.arr, Z, Γ],
      (run (genMatrixS (pfx ++ "a") p.k rho (pfx ++ "A")) σ).arr a = σ.arr a :=
    fun a ha => run_arr_of_not_mem _ a (gW a ha) σ
  generalize run (genMatrixS (pfx ++ "a") p.k rho (pfx ++ "A")) σ = σ1 at G g1
  -- 8–15: s, e
  have s1' : σ1.arr sigma.arr = σ.arr sigma.arr := g1 _ (by simp)
  obtain ⟨P1, -⟩ := run_prfCbdS (pfx ++ "r") hpx hS p.η₁ hη1.1 hη1.2 sigma 0 (2 * p.k)
    ⟨pfx ++ "V", 0⟩ p1 σ1 (by omega) (by rw [bS]; omega) (by rw [base_zero]; omega)
    (by rw [bS]; intro j hj; rw [cell_of_arr s1']; exact hs j hj)
  simp only [base_zero, Nat.zero_add, bS σ1, bytesOf_of_arr s1'] at P1
  have q2 : ∀ a ∈ [pfx ++ "A", Z, Γ],
      (run (prfCbdS (pfx ++ "r") hpx hS p.η₁ sigma 0 (2 * p.k) ⟨pfx ++ "V", 0⟩) σ1).arr a =
        σ1.arr a :=
    fun a ha => run_arr_of_not_mem _ a (p1W a ha) σ1
  generalize run (prfCbdS (pfx ++ "r") hpx hS p.η₁ sigma 0 (2 * p.k) ⟨pfx ++ "V", 0⟩) σ1 = σ2
    at P1 q2
  -- 16–17: NTT
  obtain ⟨N1, N2⟩ := run_nttLoop (pfx ++ "n") (pfx ++ "i") Z (pfx ++ "V") (2 * p.k) (by omega) n1
    σ2 (fun j hj => by rw [cell_of_arr (q2 Z (by simp)), cell_of_arr (g1 Z (by simp))]; exact hz j hj)
    (fun j hj => (P1 j hj).2)
  generalize run (forR (pfx ++ "i") 0 (cst (2 * p.k)) (nttS (pfx ++ "n") Z
    (polyAt (pfx ++ "V") (v (pfx ++ "i"))))) σ2 = σ3 at N1 N2
  have Vv : ∀ j < 2 * p.k, polyOf σ3 (pfx ++ "V") (256 * j) =
      yHatF p (bytesOf σ sigma.arr (Loc.base σ sigma) 32) j := fun j hj => by
    rw [(N2 j hj).1, (P1 j hj).1]; rfl
  have A3 : σ3.arr (pfx ++ "A") = σ1.arr (pfx ++ "A") := by rw [N1 _ nAV, q2 _ (by simp)]
  -- 18–20
  obtain ⟨K1, K2⟩ := run_kgLoop p hp pfx Γ ekT dkPke m1 iD s1 iZ e1 iE e2 ekA dkA
    ΓA ekOff dkOff σ3
    (fun j hj => by
      rw [cell_of_arr (N1 _ hΓV), cell_of_arr (q2 Γ (by simp)), cell_of_arr (g1 Γ (by simp))]
      exact hg j hj)
    (by rw [bE]; omega) (by rw [bD]; omega)
    (fun i hi j hj => isCoeffs_of_arr A3 (G i hi j hj).2) (fun j hj => (N2 j hj).2)
  rw [bE] at K1
  rw [bD] at K2
  generalize run (forR (pfx ++ "i") 0 (cst p.k) (kgBody p pfx Γ ekT dkPke)) σ3 = σ4 at K1 K2
  refine ⟨?_, isBytes_chunks p.k (fun j hj => (K1 j hj).2), ?_,
    isBytes_chunks p.k (fun j hj => (K2 j hj).2)⟩
  · rw [kgVecs_fst]
    exact bytesOf_encodeVec σ4 ekT.arr _ 12 (fun i => polyAdd (dot
      (Array.ofFn (n := p.k) fun j => sampleNTT
        (((bytesOf σ rho.arr (Loc.base σ rho) 32).push j.val.toUInt8).push i.toUInt8))
      (Array.ofFn (n := p.k) fun j => yHatF p (bytesOf σ sigma.arr (Loc.base σ sigma) 32) j.val))
      (yHatF p (bytesOf σ sigma.arr (Loc.base σ sigma) 32) (p.k + i))) p.k (fun i hi => by
        rw [show (32 * 12 : Nat) = 384 from rfl, (K1 i hi).1]
        have eA : (Array.ofFn (n := p.k) fun l => polyOf σ3 (pfx ++ "A") (256 * (p.k * i + l.val))) =
            Array.ofFn (n := p.k) fun l => sampleNTT
              (((bytesOf σ rho.arr (Loc.base σ rho) 32).push l.val.toUInt8).push i.toUInt8) :=
          congrArg (Array.ofFn (n := p.k)) (funext fun l => by
            rw [polyOf_of_arr A3, (G i hi l.val l.isLt).1])
        have eV : (Array.ofFn (n := p.k) fun l => polyOf σ3 (pfx ++ "V") (256 * l.val)) =
            Array.ofFn (n := p.k) fun l =>
              yHatF p (bytesOf σ sigma.arr (Loc.base σ sigma) 32) l.val :=
          congrArg (Array.ofFn (n := p.k)) (funext fun l => Vv l.val (by omega))
        rw [eA, eV, Vv (i + p.k) (by omega), Nat.add_comm i])
  · rw [kgVecs_snd]
    exact bytesOf_encodeVec σ4 dkPke.arr _ 12
      (fun i => yHatF p (bytesOf σ sigma.arr (Loc.base σ sigma) 32) i) p.k (fun i hi => by
        rw [show (32 * 12 : Nat) = 384 from rfl, (K2 i hi).1, Vv i (by omega)])

end KemImpl.Correct.KPKE
