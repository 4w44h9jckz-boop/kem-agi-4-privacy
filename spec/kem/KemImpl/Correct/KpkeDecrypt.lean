import KemImpl.Correct.KpkeLoops

/-!
# K-PKE.Decrypt

`run_kpkeDecryptS`: `kpkeDecryptS` writes `K-PKE.Decrypt(dk_PKE, c)` (Algorithm 15) at `m`, for
`dk_PKE` and `c` read from their places.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt kpkeDecryptS decodeS decompressS nttS dotS invNttS
  subS compressS encodeS)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base eval_addOff size_bytesOf
  bytesOf_get polyOf_get)

/-- The names `kpkeDecryptS p pfx Z Γ dkPke c m` needs apart. -/
structure DecNames (p : Params) (pfx : String) (Z Γ : Arr) (dkPke c m : Loc) : Prop where
  d1 : Codec.DecodeNames (pfx ++ "d") p.du (c.plus (v (pfx ++ "i") * cst (32 * p.du)))
    (polyAt (pfx ++ "U") (v (pfx ++ "i")))
  i1 : pfx ++ "i" ∉ (decodeS (pfx ++ "d") p.du (c.plus (v (pfx ++ "i") * cst (32 * p.du)))
    (polyAt (pfx ++ "U") (v (pfx ++ "i")))).wv
  s1 : PolyProof.MapNames (pfx ++ "s") (polyAt (pfx ++ "U") (v (pfx ++ "i")))
  d2 : Codec.DecodeNames (pfx ++ "d") p.dv (c.plusN (32 * p.du * p.k)) ⟨pfx ++ "W", 0⟩
  s2 : PolyProof.MapNames (pfx ++ "s") ⟨pfx ++ "W", 0⟩
  d3 : Codec.DecodeNames (pfx ++ "d") 12 (dkPke.plus (v (pfx ++ "i") * 384))
    (polyAt (pfx ++ "S") (v (pfx ++ "i")))
  n1 : PolyProof.NttNames (pfx ++ "n") Z (polyAt (pfx ++ "U") (v (pfx ++ "i")))
  m1 : PolyProof.DotNames (pfx ++ "m") Γ (pfx ++ "S") (pfx ++ "U") ⟨pfx ++ "X", 0⟩
  n2 : PolyProof.InvNames (pfx ++ "n") Z ⟨pfx ++ "X", 0⟩
  s3 : PolyProof.ZipNames (pfx ++ "s") ⟨pfx ++ "W", 0⟩ ⟨pfx ++ "X", 0⟩ ⟨pfx ++ "X", 0⟩
  s4 : PolyProof.MapNames (pfx ++ "s") ⟨pfx ++ "X", 0⟩
  e1 : Codec.EncodeNames (pfx ++ "e") ⟨pfx ++ "X", 0⟩ m
  dkA : ∀ a ∈ [pfx ++ "U", pfx ++ "W"], dkPke.arr ≠ a
  ZA : ∀ a ∈ [pfx ++ "U", pfx ++ "W", pfx ++ "S", pfx ++ "X"], Z ≠ a
  ΓA : ∀ a ∈ [pfx ++ "U", pfx ++ "W", pfx ++ "S"], Γ ≠ a
  mA : ∀ a ∈ [pfx ++ "U", pfx ++ "W", pfx ++ "S", pfx ++ "X"], m.arr ≠ a
  dkOff : dkPke.off.vars = []
  cOff : c.off.vars = []
  mOff : m.off.vars = []

def decBody1 (p : Params) (pfx : String) (c : Loc) : Stmt := block [
  decodeS (pfx ++ "d") p.du (c.plus (v (pfx ++ "i") * cst (32 * p.du)))
    (polyAt (pfx ++ "U") (v (pfx ++ "i"))),
  decompressS (pfx ++ "s") p.du (polyAt (pfx ++ "U") (v (pfx ++ "i")))]

theorem kpkeDecryptS_eq (p : Params) (pfx : String) (Z Γ : Arr) (dkPke c m : Loc) :
    kpkeDecryptS p pfx Z Γ dkPke c m = block [
      forR (pfx ++ "i") 0 (cst p.k) (decBody1 p pfx c),
      decodeS (pfx ++ "d") p.dv (c.plusN (32 * p.du * p.k)) ⟨pfx ++ "W", 0⟩,
      decompressS (pfx ++ "s") p.dv ⟨pfx ++ "W", 0⟩,
      forR (pfx ++ "i") 0 (cst p.k) (decodeS (pfx ++ "d") 12 (dkPke.plus (v (pfx ++ "i") * 384))
        (polyAt (pfx ++ "S") (v (pfx ++ "i")))),
      forR (pfx ++ "i") 0 (cst p.k) (nttS (pfx ++ "n") Z (polyAt (pfx ++ "U") (v (pfx ++ "i")))),
      dotS (pfx ++ "m") Γ p.k (pfx ++ "S") (fun j => j <<< 8) (pfx ++ "U") (fun j => j <<< 8)
        ⟨pfx ++ "X", 0⟩,
      invNttS (pfx ++ "n") Z ⟨pfx ++ "X", 0⟩,
      subS (pfx ++ "s") ⟨pfx ++ "W", 0⟩ ⟨pfx ++ "X", 0⟩ ⟨pfx ++ "X", 0⟩,
      compressS (pfx ++ "s") 1 ⟨pfx ++ "X", 0⟩,
      encodeS (pfx ++ "e") 1 ⟨pfx ++ "X", 0⟩ m] := rfl

/-- Steps 1 and 3: `u'` in the polynomials of `U`. -/
theorem run_decA (p : Params) (hp : ParamsOK p) (pfx : String) (c : Loc)
    (d1 : Codec.DecodeNames (pfx ++ "d") p.du (c.plus (v (pfx ++ "i") * cst (32 * p.du)))
      (polyAt (pfx ++ "U") (v (pfx ++ "i"))))
    (i1 : pfx ++ "i" ∉ (decodeS (pfx ++ "d") p.du (c.plus (v (pfx ++ "i") * cst (32 * p.du)))
      (polyAt (pfx ++ "U") (v (pfx ++ "i")))).wv)
    (s1 : PolyProof.MapNames (pfx ++ "s") (polyAt (pfx ++ "U") (v (pfx ++ "i"))))
    (cOff : c.off.vars = []) (σ : State) (hbc : Loc.base σ c + p.ctLen < 2 ^ 50)
    (hc : IsBytes σ c.arr (Loc.base σ c) p.ctLen) :
    (∀ a, a ≠ pfx ++ "U" →
      (run (forR (pfx ++ "i") 0 (cst p.k) (decBody1 p pfx c)) σ).arr a = σ.arr a) ∧
    (∀ j < p.k, polyOf (run (forR (pfx ++ "i") 0 (cst p.k) (decBody1 p pfx c)) σ) (pfx ++ "U")
        (256 * j) = (byteDecode p.du (bytesOf σ c.arr (Loc.base σ c + 32 * p.du * j) (32 * p.du))).map
          (decompress p.du) ∧
      IsCoeffs (run (forR (pfx ++ "i") 0 (cst p.k) (decBody1 p pfx c)) σ) (pfx ++ "U") (256 * j)) := by
  have hk4 := hp.k4
  have hdu : p.du ≤ 11 := by rcases hp.du with e | e <;> omega
  have hdu1 : 1 ≤ p.du := by rcases hp.du with e | e <;> omega
  have hcl : 32 * p.du * p.k ≤ p.ctLen := by
    unfold Params.ctLen; rw [Nat.mul_add, Nat.mul_assoc]; omega
  have hcU : c.arr ≠ pfx ++ "U" := d1.arrs
  obtain ⟨r1, r2, -⟩ := run_polyLoop (pfx ++ "i") (decBody1 p pfx c) (pfx ++ "U") p.k (by omega) σ
    (fun j => (byteDecode p.du (bytesOf σ c.arr (Loc.base σ c + 32 * p.du * j) (32 * p.du))).map
      (decompress p.du)) (by
      intro m hm τ A _
      have hmk : 32 * p.du * m + 32 * p.du ≤ 32 * p.du * p.k := by
        have := Nat.mul_le_mul_left (32 * p.du) (Nat.succ_le_of_lt hm); rw [Nat.mul_succ] at this
        exact this
      generalize hτ0 : τ.set (pfx ++ "i") m.toUInt64 = τ0
      have g0 : τ0.get (pfx ++ "i") = m.toUInt64 := by rw [← hτ0, State.get_set_self]
      have hA0 : τ0.arr c.arr = σ.arr c.arr := by rw [← hτ0]; exact A _ hcU
      have hb1 : Loc.base τ0 (c.plus (v (pfx ++ "i") * cst (32 * p.du))) =
          Loc.base σ c + 32 * p.du * m := by
        rw [base_plus_mul _ c _ m _ (32 * p.du) rfl g0 (by rw [base_const c cOff σ, Nat.mul_comm m]; omega),
          base_const c cOff σ, Nat.mul_comm m]
      have hb2 : Loc.base τ0 (polyAt (pfx ++ "U") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g0 (by omega)
      simp only [decBody1, run_block_cons, run_block_nil]
      obtain ⟨t1, t2, t3, t4⟩ := Codec.run_decodeS (pfx ++ "d") p.du hdu1 (by omega)
        (c.plus (v (pfx ++ "i") * cst (32 * p.du))) (polyAt (pfx ++ "U") (v (pfx ++ "i"))) d1 τ0
        (by rw [hb1]; omega) (by rw [hb2]; omega)
        (by
          rw [hb1]; simp only [loc_plus_arr]
          intro j hj
          rw [cell_of_arr hA0, Nat.add_assoc]
          exact hc _ (by omega))
      rw [hb1, hb2] at t1
      rw [hb2] at t2 t3
      simp only [polyAt_arr, loc_plus_arr, ite_eq_left (show p.du < 12 by omega)] at t1 t2 t3 t4
      generalize hτ1 : run (decodeS (pfx ++ "d") p.du (c.plus (v (pfx ++ "i") * cst (32 * p.du)))
        (polyAt (pfx ++ "U") (v (pfx ++ "i")))) τ0 = τ1 at t1 t2 t3 t4
      have g1 : τ1.get (pfx ++ "i") = m.toUInt64 := by
        rw [← hτ1, run_get_of_not_mem _ _ i1, g0]
      have hb3 : Loc.base τ1 (polyAt (pfx ++ "U") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g1 (by omega)
      obtain ⟨u1, u2, u3⟩ := PolyProof.run_decompressS (pfx ++ "s") p.du hp.du_mem
        (polyAt (pfx ++ "U") (v (pfx ++ "i"))) s1 τ1 (by rw [hb3]; omega)
        (by rw [hb3]; exact t2)
      rw [hb3] at u1 u2 u3
      simp only [polyAt_arr] at u1 u2 u3
      refine ⟨fun a ha => by rw [u3.arrs a ha, t4 a ha, ← hτ0]; rfl, ?_, u2, fun j hj => ?_⟩
      · rw [u1, t1, bytesOf_of_arr hA0]
      · rw [u3.cells j hj, t3 j hj, ← hτ0, State.cell_set])
  exact ⟨r1, r2⟩

/-- K-PKE.Decrypt on bytes read from cells, in closed form. -/
theorem kpkeDecrypt_cells (p : Params) (σ : State) (dk c : Arr) (bk bc : Nat) :
    kpkeDecrypt p (bytesOf σ dk bk (384 * p.k)) (bytesOf σ c bc p.ctLen) =
      byteEncode 1 ((polySub
        ((byteDecode p.dv (bytesOf σ c (bc + 32 * p.du * p.k) (32 * p.dv))).map (decompress p.dv))
        (nttInv (dot (Array.ofFn (n := p.k) fun j => byteDecode 12 (bytesOf σ dk (bk + 384 * j.val) 384))
          (Array.ofFn (n := p.k) fun j => ntt ((byteDecode p.du
            (bytesOf σ c (bc + 32 * p.du * j.val) (32 * p.du))).map (decompress p.du)))))).map
        (compress 1)) := by
  have hcl : p.ctLen = 32 * (p.du * p.k + p.dv) := rfl
  unfold kpkeDecrypt
  simp only []
  rw [bytesOf_extract _ _ _ _ _ _ (Nat.zero_le _) (by rw [hcl, Nat.mul_add, Nat.mul_assoc]; omega),
    bytesOf_extract _ _ _ _ _ _ (by rw [Nat.mul_add, Nat.mul_assoc]; omega) (by rw [hcl]; exact Nat.le_refl _),
    decodeVec_bytesOf _ _ _ _ _ _ (by omega), decodeVec_bytesOf _ _ _ _ _ _ (by omega),
    Array.map_ofFn, Array.map_ofFn, Nat.add_zero,
    show 32 * (p.du * p.k + p.dv) - 32 * p.du * p.k = 32 * p.dv by
      rw [Nat.mul_add, Nat.mul_assoc]; omega]
  rfl

/-- **K-PKE.Decrypt**: `kpkeDecryptS` writes `K-PKE.Decrypt(dk_PKE, c)` (32 bytes) at `m`,
where `dk_PKE` is the `384k` bytes at `dkPke` and `c` the `ctLen` bytes at `c`; no other cell
of `m`'s array changes. -/
theorem run_kpkeDecryptS (p : Params) (hp : ParamsOK p) (pfx : String) (Z Γ : Arr)
    (dkPke c m : Loc) (hn : DecNames p pfx Z Γ dkPke c m) (σ : State)
    (hz : PolyProof.ZetaIn σ Z) (hg : PolyProof.GammaIn σ Γ)
    (hbk : Loc.base σ dkPke + 384 * p.k < 2 ^ 50) (hbc : Loc.base σ c + p.ctLen < 2 ^ 50)
    (hbm : Loc.base σ m + 32 < 2 ^ 50)
    (hdk : IsBytes σ dkPke.arr (Loc.base σ dkPke) (384 * p.k))
    (hc : IsBytes σ c.arr (Loc.base σ c) p.ctLen) :
    bytesOf (run (kpkeDecryptS p pfx Z Γ dkPke c m) σ) m.arr (Loc.base σ m) 32 =
      kpkeDecrypt p (bytesOf σ dkPke.arr (Loc.base σ dkPke) (384 * p.k))
        (bytesOf σ c.arr (Loc.base σ c) p.ctLen) ∧
    IsBytes (run (kpkeDecryptS p pfx Z Γ dkPke c m) σ) m.arr (Loc.base σ m) 32 ∧
    (∀ j, (j < Loc.base σ m ∨ Loc.base σ m + 32 ≤ j) →
      (run (kpkeDecryptS p pfx Z Γ dkPke c m) σ).cell m.arr j = σ.cell m.arr j) := by
  obtain ⟨d1, i1, s1, d2, s2, d3, n1, m1, n2, s3, s4, e1, dkA, ZA, ΓA, mA, dkOff, cOff, mOff⟩ := hn
  have hk4 := hp.k4
  have hk1 := hp.k1
  have hdv : p.dv ≤ 11 := by rcases hp.dv with e | e <;> omega
  have hdv1 : 1 ≤ p.dv := by rcases hp.dv with e | e <;> omega
  have hcl : p.ctLen = 32 * p.du * p.k + 32 * p.dv := by
    unfold Params.ctLen; rw [Nat.mul_add, Nat.mul_assoc]
  have nUW : pfx ++ "U" ≠ pfx ++ "W" := by sne
  have nUS : pfx ++ "U" ≠ pfx ++ "S" := by sne
  have nUX : pfx ++ "U" ≠ pfx ++ "X" := by sne
  have nWS : pfx ++ "W" ≠ pfx ++ "S" := by sne
  have nWX : pfx ++ "W" ≠ pfx ++ "X" := by sne
  have nSX : pfx ++ "S" ≠ pfx ++ "X" := by sne
  have hcU : c.arr ≠ pfx ++ "U" := d1.arrs
  have hcW : c.arr ≠ pfx ++ "W" := d2.arrs
  have hdkS : dkPke.arr ≠ pfx ++ "S" := d3.arrs
  have hdkU := dkA (pfx ++ "U") (by simp)
  have hdkW := dkA (pfx ++ "W") (by simp)
  have hZU := ZA (pfx ++ "U") (by simp)
  have hZW := ZA (pfx ++ "W") (by simp)
  have hZS := ZA (pfx ++ "S") (by simp)
  have hZX := ZA (pfx ++ "X") (by simp)
  have hΓU := ΓA (pfx ++ "U") (by simp)
  have hΓW := ΓA (pfx ++ "W") (by simp)
  have hΓS := ΓA (pfx ++ "S") (by simp)
  have hmU := mA (pfx ++ "U") (by simp)
  have hmW := mA (pfx ++ "W") (by simp)
  have hmS := mA (pfx ++ "S") (by simp)
  have hmX := mA (pfx ++ "X") (by simp)
  have bk := fun τ => base_const dkPke dkOff σ τ
  have bc := fun τ => base_const c cOff σ τ
  have bm := fun τ => base_const m mOff σ τ
  rw [kpkeDecryptS_eq]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  -- 1, 3: u'
  obtain ⟨A1, A2⟩ := run_decA p hp pfx c d1 i1 s1 cOff σ hbc hc
  generalize run (forR (pfx ++ "i") 0 (cst p.k) (decBody1 p pfx c)) σ = σ1 at A1 A2
  -- 2: decode v
  have hb2 : Loc.base σ1 (c.plusN (32 * p.du * p.k)) = Loc.base σ c + 32 * p.du * p.k := by
    rw [base_plusN _ _ _ (by rw [bc]; omega), bc]
  obtain ⟨B1, B2, -, B4⟩ := Codec.run_decodeS (pfx ++ "d") p.dv hdv1 (by omega)
    (c.plusN (32 * p.du * p.k)) ⟨pfx ++ "W", 0⟩ d2 σ1 (by rw [hb2]; omega) (by rw [base_zero]; omega)
    (by
      rw [hb2]; simp only [loc_plusN_arr]
      intro j hj
      rw [cell_of_arr (A1 _ hcU), Nat.add_assoc]
      exact hc _ (by omega))
  rw [hb2] at B1
  rw [base_zero] at B1 B2
  simp only [loc_plusN_arr, ite_eq_left (show p.dv < 12 by omega)] at B1 B2 B4
  rw [bytesOf_of_arr (A1 _ hcU)] at B1
  generalize run (decodeS (pfx ++ "d") p.dv (c.plusN (32 * p.du * p.k)) ⟨pfx ++ "W", 0⟩) σ1 = σ2
    at B1 B2 B4
  -- 2: decompress v
  obtain ⟨C1, C2, C3⟩ := PolyProof.run_decompressS (pfx ++ "s") p.dv hp.dv_mem ⟨pfx ++ "W", 0⟩ s2
    σ2 (by rw [base_zero]; omega) (by rw [base_zero]; exact B2)
  rw [base_zero, B1] at C1
  rw [base_zero] at C2 C3
  simp only [] at C1 C2 C3
  generalize run (decompressS (pfx ++ "s") p.dv ⟨pfx ++ "W", 0⟩) σ2 = σ3 at C1 C2 C3
  -- 5: ŝ
  have hA3 : ∀ a, a ≠ pfx ++ "U" → a ≠ pfx ++ "W" → σ3.arr a = σ.arr a := fun a h1 h2 => by
    rw [C3.arrs a h2, B4 a h2, A1 a h1]
  obtain ⟨D1, D2⟩ := run_decode12Loop (pfx ++ "d") (pfx ++ "i") dkPke (pfx ++ "S") p.k hk4 d3
    dkOff σ3 (by rw [bk]; omega)
    (by rw [bk]; intro j hj; rw [cell_of_arr (hA3 _ hdkU hdkW)]; exact hdk j hj)
  simp only [bk σ3, bytesOf_of_arr (hA3 _ hdkU hdkW)] at D2
  generalize run (forR (pfx ++ "i") 0 (cst p.k) (decodeS (pfx ++ "d") 12
    (dkPke.plus (v (pfx ++ "i") * 384)) (polyAt (pfx ++ "S") (v (pfx ++ "i"))))) σ3 = σ4 at D1 D2
  -- 6: NTT(u')
  have hU4 : σ4.arr (pfx ++ "U") = σ1.arr (pfx ++ "U") := by
    rw [D1 _ nUS, C3.arrs _ nUW, B4 _ nUW]
  have hZ4 : PolyProof.ZetaIn σ4 Z := fun j hj => by
    rw [cell_of_arr (D1 _ hZS), cell_of_arr (hA3 _ hZU hZW)]; exact hz j hj
  obtain ⟨E1, E2⟩ := run_nttLoop (pfx ++ "n") (pfx ++ "i") Z (pfx ++ "U") p.k (by omega) n1 σ4 hZ4
    (fun j hj => isCoeffs_of_arr hU4 (A2 j hj).2)
  generalize run (forR (pfx ++ "i") 0 (cst p.k) (nttS (pfx ++ "n") Z
    (polyAt (pfx ++ "U") (v (pfx ++ "i"))))) σ4 = σ5 at E1 E2
  -- 7: dot
  have hS5 : σ5.arr (pfx ++ "S") = σ4.arr (pfx ++ "S") := E1 _ (Ne.symm nUS)
  have hΓ5 : PolyProof.GammaIn σ5 Γ := fun j hj => by
    rw [cell_of_arr (E1 _ hΓU), cell_of_arr (D1 _ hΓS), cell_of_arr (hA3 _ hΓU hΓW)]; exact hg j hj
  have hoff : ∀ j < p.k, ∀ τ : State, (∀ x, x ∉ PolyProof.dotVars (pfx ++ "m") → τ.get x = σ5.get x) →
      τ.get (pfx ++ "m" ++ "j") = j.toUInt64 →
      (eval τ ((fun (j : Exp) => j <<< 8) (v (pfx ++ "m" ++ "j")))).toNat = 256 * j := by
    intro j hj τ _ h2
    rw [eval_shl8 τ (v (pfx ++ "m" ++ "j")) j h2 (by omega), w_toNat _ (by omega)]
  obtain ⟨F1, F2, F3⟩ := PolyProof.run_dotS (pfx ++ "m") Γ p.k hk4 (pfx ++ "S") (fun j => j <<< 8)
    (pfx ++ "U") (fun j => j <<< 8) ⟨pfx ++ "X", 0⟩ m1 σ5 (fun j => 256 * j) (fun j => 256 * j)
    hoff hoff (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj => isCoeffs_of_arr hS5 (D2 j hj).2) (fun j hj => (E2 j hj).2) hΓ5
    (by rw [base_zero]; omega)
  rw [base_zero] at F1 F2 F3
  simp only [] at F1 F2 F3
  have hdot : (dot (Array.ofFn (n := p.k) fun j => polyOf σ5 (pfx ++ "S") (256 * j.val))
      (Array.ofFn (n := p.k) fun j => polyOf σ5 (pfx ++ "U") (256 * j.val))) =
      dot (Array.ofFn (n := p.k) fun j => byteDecode 12
          (bytesOf σ dkPke.arr (Loc.base σ dkPke + 384 * j.val) 384))
        (Array.ofFn (n := p.k) fun j => ntt ((byteDecode p.du
          (bytesOf σ c.arr (Loc.base σ c + 32 * p.du * j.val) (32 * p.du))).map (decompress p.du))) := by
    have e1 : (Array.ofFn (n := p.k) fun j => polyOf σ5 (pfx ++ "S") (256 * j.val)) =
        Array.ofFn (n := p.k) fun j => byteDecode 12
          (bytesOf σ dkPke.arr (Loc.base σ dkPke + 384 * j.val) 384) :=
      congrArg (Array.ofFn (n := p.k)) (funext fun j => by
        rw [polyOf_of_arr hS5]; exact (D2 j.val j.isLt).1)
    have e2 : (Array.ofFn (n := p.k) fun j => polyOf σ5 (pfx ++ "U") (256 * j.val)) =
        Array.ofFn (n := p.k) fun j => ntt ((byteDecode p.du
          (bytesOf σ c.arr (Loc.base σ c + 32 * p.du * j.val) (32 * p.du))).map (decompress p.du)) :=
      congrArg (Array.ofFn (n := p.k)) (funext fun j => by
        rw [(E2 j.val j.isLt).1, polyOf_of_arr hU4, (A2 j.val j.isLt).1])
    rw [e1, e2]
  rw [hdot] at F1
  generalize run (dotS (pfx ++ "m") Γ p.k (pfx ++ "S") (fun j => j <<< 8) (pfx ++ "U")
    (fun j => j <<< 8) ⟨pfx ++ "X", 0⟩) σ5 = σ6 at F1 F2 F3
  -- 8: invNTT
  have hZ6 : PolyProof.ZetaIn σ6 Z := fun j hj => by
    rw [cell_of_arr (F3.arrs _ hZX), cell_of_arr (E1 _ hZU), cell_of_arr (D1 _ hZS),
      cell_of_arr (hA3 _ hZU hZW)]; exact hz j hj
  obtain ⟨G1, G2, G3⟩ := PolyProof.run_invNttS (pfx ++ "n") Z ⟨pfx ++ "X", 0⟩ n2 σ6
    (by rw [base_zero]; omega) (by rw [base_zero]; exact F2) hZ6
  rw [base_zero] at G1 G2 G3
  simp only [] at G1 G2 G3
  rw [F1] at G1
  generalize run (invNttS (pfx ++ "n") Z ⟨pfx ++ "X", 0⟩) σ6 = σ7 at G1 G2 G3
  -- 8: w = v' - NTT⁻¹(...)
  have hW7 : σ7.arr (pfx ++ "W") = σ3.arr (pfx ++ "W") := by
    rw [G3.arrs _ nWX, F3.arrs _ nWX, E1 _ (Ne.symm nUW), D1 _ nWS]
  obtain ⟨H1, H2, H3⟩ := PolyProof.run_subS (pfx ++ "s") ⟨pfx ++ "W", 0⟩ ⟨pfx ++ "X", 0⟩
    ⟨pfx ++ "X", 0⟩ s3 σ7 (by rw [base_zero]; omega) (by rw [base_zero]; omega)
    (by rw [base_zero]; omega) (Or.inl nWX) (Or.inr rfl)
    (by rw [base_zero]; exact isCoeffs_of_arr hW7 C2) (by rw [base_zero]; exact G2)
  simp only [base_zero] at H1 H2 H3
  rw [G1, polyOf_of_arr hW7, C1] at H1
  generalize run (subS (pfx ++ "s") ⟨pfx ++ "W", 0⟩ ⟨pfx ++ "X", 0⟩ ⟨pfx ++ "X", 0⟩) σ7 = σ8
    at H1 H2 H3
  -- 9: compress
  obtain ⟨K1, K2, K3⟩ := PolyProof.run_compressS (pfx ++ "s") 1 (by simp) ⟨pfx ++ "X", 0⟩ s4 σ8
    (by rw [base_zero]; omega) (by rw [base_zero]; exact H2)
  rw [base_zero] at K1 K2 K3
  simp only [] at K1 K2 K3
  rw [H1] at K1
  generalize run (compressS (pfx ++ "s") 1 ⟨pfx ++ "X", 0⟩) σ8 = σ9 at K1 K2 K3
  -- 9: encode
  have hm9 : σ9.arr m.arr = σ.arr m.arr := by
    rw [K3.arrs _ hmX, H3.arrs _ hmX, G3.arrs _ hmX, F3.arrs _ hmX, E1 _ hmU, D1 _ hmS,
      hA3 _ hmU hmW]
  obtain ⟨L1, L2, L3, -⟩ := Codec.run_encodeS (pfx ++ "e") 1 (by omega) (by omega) ⟨pfx ++ "X", 0⟩ m
    e1 σ9 (by rw [base_zero]; omega) (by rw [bm]; omega)
    (by rw [base_zero]; exact K2)
  rw [base_zero, K1, bm] at L1
  rw [bm] at L2 L3
  refine ⟨?_, L2, fun j hj => by rw [L3 j hj, cell_of_arr hm9]⟩
  rw [L1, kpkeDecrypt_cells]

end KemImpl.Correct.KPKE
