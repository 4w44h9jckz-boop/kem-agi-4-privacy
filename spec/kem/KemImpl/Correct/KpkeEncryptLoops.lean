import KemImpl.Correct.KpkeEncryptSpec

/-!
# The two loops of K-PKE.Encrypt over `u`

`run_encU` (step 19: `u[i] ← NTT⁻¹(Σ_j Â[j,i] ŷ[j]) + e₁[i]`) and `run_encC` (step 22: compress
and encode each `u[i]`).
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt dotS invNttS addS compressS encodeS)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base)

theorem isBytes_congr' {σ τ : State} {A B : Arr} {o p n : Nat}
    (h : ∀ i < n, τ.cell B (p + i) = σ.cell A (o + i)) (hb : IsBytes σ A o n) : IsBytes τ B p n :=
  fun i hi => by rw [h i hi]; exact hb i hi

def encBodyU (p : Params) (pfx : String) (Z Γ : Arr) : Stmt := block [
  dotS (pfx ++ "m") Γ p.k (pfx ++ "A") (fun j => (j * cst p.k + v (pfx ++ "i")) <<< 8) (pfx ++ "Y")
    (fun j => j <<< 8) (polyAt (pfx ++ "U") (v (pfx ++ "i"))),
  invNttS (pfx ++ "n") Z (polyAt (pfx ++ "U") (v (pfx ++ "i"))),
  addS (pfx ++ "s") (polyAt (pfx ++ "U") (v (pfx ++ "i"))) (polyAt (pfx ++ "E") (v (pfx ++ "i")))
    (polyAt (pfx ++ "U") (v (pfx ++ "i")))]

theorem run_encU (p : Params) (hp : ParamsOK p) (pfx : String) (Z Γ : Arr)
    (m1 : PolyProof.DotNames (pfx ++ "m") Γ (pfx ++ "A") (pfx ++ "Y")
      (polyAt (pfx ++ "U") (v (pfx ++ "i"))))
    (iD : pfx ++ "i" ∉ PolyProof.dotVars (pfx ++ "m"))
    (n2 : PolyProof.InvNames (pfx ++ "n") Z (polyAt (pfx ++ "U") (v (pfx ++ "i"))))
    (iI : pfx ++ "i" ∉ PolyProof.invVars (pfx ++ "n"))
    (s1 : PolyProof.ZipNames (pfx ++ "s") (polyAt (pfx ++ "U") (v (pfx ++ "i")))
      (polyAt (pfx ++ "E") (v (pfx ++ "i"))) (polyAt (pfx ++ "U") (v (pfx ++ "i"))))
    (σ : State) (hz : PolyProof.ZetaIn σ Z) (hg : PolyProof.GammaIn σ Γ)
    (hA : ∀ i < p.k, ∀ j < p.k, IsCoeffs σ (pfx ++ "A") (256 * (p.k * i + j)))
    (hY : ∀ j < p.k, IsCoeffs σ (pfx ++ "Y") (256 * j))
    (hE : ∀ j < p.k, IsCoeffs σ (pfx ++ "E") (256 * j)) :
    (∀ a, a ≠ pfx ++ "U" →
      (run (forR (pfx ++ "i") 0 (cst p.k) (encBodyU p pfx Z Γ)) σ).arr a = σ.arr a) ∧
    (∀ j < p.k, polyOf (run (forR (pfx ++ "i") 0 (cst p.k) (encBodyU p pfx Z Γ)) σ) (pfx ++ "U")
        (256 * j) =
        polyAdd (nttInv (dot
          (Array.ofFn (n := p.k) fun l => polyOf σ (pfx ++ "A") (256 * (p.k * l.val + j)))
          (Array.ofFn (n := p.k) fun l => polyOf σ (pfx ++ "Y") (256 * l.val))))
          (polyOf σ (pfx ++ "E") (256 * j)) ∧
      IsCoeffs (run (forR (pfx ++ "i") 0 (cst p.k) (encBodyU p pfx Z Γ)) σ) (pfx ++ "U")
        (256 * j)) := by
  have hk4 := hp.k4
  have nAU : pfx ++ "A" ≠ pfx ++ "U" := by sne
  have nYU : pfx ++ "Y" ≠ pfx ++ "U" := by sne
  have nEU : pfx ++ "E" ≠ pfx ++ "U" := by sne
  have hZU : Z ≠ pfx ++ "U" := n2.zA
  have hΓU : Γ ≠ pfx ++ "U" := Ne.symm m1.hΓ
  obtain ⟨r1, r2, -⟩ := run_polyLoop (pfx ++ "i") (encBodyU p pfx Z Γ) (pfx ++ "U") p.k
    (by omega) σ
    (fun j => polyAdd (nttInv (dot
          (Array.ofFn (n := p.k) fun l => polyOf σ (pfx ++ "A") (256 * (p.k * l.val + j)))
          (Array.ofFn (n := p.k) fun l => polyOf σ (pfx ++ "Y") (256 * l.val))))
          (polyOf σ (pfx ++ "E") (256 * j))) (by
      intro m hm τ hτA _
      generalize hτ0 : τ.set (pfx ++ "i") m.toUInt64 = τ0
      have g0 : τ0.get (pfx ++ "i") = m.toUInt64 := by rw [← hτ0, State.get_set_self]
      have a0 : ∀ a, a ≠ pfx ++ "U" → τ0.arr a = σ.arr a := fun a ha => by
        rw [← hτ0]; exact hτA a ha
      have hb0 : Loc.base τ0 (polyAt (pfx ++ "U") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g0 (by omega)
      have hoff : ∀ j < p.k, ∀ τ' : State,
          (∀ x, x ∉ PolyProof.dotVars (pfx ++ "m") → τ'.get x = τ0.get x) →
          τ'.get (pfx ++ "m" ++ "j") = j.toUInt64 →
          (eval τ' ((fun (e : Exp) => (e * cst p.k + v (pfx ++ "i")) <<< 8)
            (v (pfx ++ "m" ++ "j")))).toNat = 256 * (p.k * j + m) := by
        intro j hj τ' h1 h2
        have e1 : τ'.get (pfx ++ "i") = m.toUInt64 := by rw [h1 _ iD, g0]
        have hkj : p.k * j ≤ 4 * 4 := Nat.mul_le_mul hk4 (by omega)
        have ev : eval τ' (v (pfx ++ "m" ++ "j") * cst p.k + v (pfx ++ "i")) =
            (p.k * j + m).toUInt64 := by
          show τ'.get (pfx ++ "m" ++ "j") * p.k.toUInt64 + τ'.get (pfx ++ "i") = _
          rw [h2, e1, w_mul, w_add, Nat.mul_comm j]
        rw [eval_shl8 τ' _ _ ev (by omega), w_toNat _ (by omega)]
      have hoffY : ∀ j < p.k, ∀ τ' : State,
          (∀ x, x ∉ PolyProof.dotVars (pfx ++ "m") → τ'.get x = τ0.get x) →
          τ'.get (pfx ++ "m" ++ "j") = j.toUInt64 →
          (eval τ' ((fun (e : Exp) => e <<< 8) (v (pfx ++ "m" ++ "j")))).toNat = 256 * j := by
        intro j hj τ' _ h2
        rw [eval_shl8 τ' (v (pfx ++ "m" ++ "j")) j h2 (by omega), w_toNat _ (by omega)]
      obtain ⟨t1, t2, t3⟩ := PolyProof.run_dotS (pfx ++ "m") Γ p.k hk4 (pfx ++ "A")
        (fun j => (j * cst p.k + v (pfx ++ "i")) <<< 8) (pfx ++ "Y") (fun j => j <<< 8)
        (polyAt (pfx ++ "U") (v (pfx ++ "i"))) m1 τ0 (fun j => 256 * (p.k * j + m))
        (fun j => 256 * j) hoff hoffY
        (fun j hj => by
          have hkj : p.k * j ≤ 4 * 4 := Nat.mul_le_mul hk4 (by omega)
          omega)
        (fun j hj => by omega)
        (fun j hj => isCoeffs_of_arr (a0 _ nAU) (hA j hj m hm))
        (fun j hj => isCoeffs_of_arr (a0 _ nYU) (hY j hj))
        (fun j hj => by rw [cell_of_arr (a0 _ hΓU)]; exact hg j hj) (by rw [hb0]; omega)
      rw [hb0] at t1 t2 t3
      simp only [polyAt_arr] at t1 t2 t3
      unfold encBodyU
      rw [run_block_cons, run_block_cons, run_block_cons, run_block_nil]
      generalize run (dotS (pfx ++ "m") Γ p.k (pfx ++ "A") (fun j => (j * cst p.k + v (pfx ++ "i")) <<< 8)
        (pfx ++ "Y") (fun j => j <<< 8) (polyAt (pfx ++ "U") (v (pfx ++ "i")))) τ0 = τ1 at t1 t2 t3
      have g1 : τ1.get (pfx ++ "i") = m.toUInt64 := by rw [t3.vars _ iD, g0]
      have hb1 : Loc.base τ1 (polyAt (pfx ++ "U") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g1 (by omega)
      obtain ⟨u1, u2, u3⟩ := PolyProof.run_invNttS (pfx ++ "n") Z (polyAt (pfx ++ "U") (v (pfx ++ "i")))
        n2 τ1 (by rw [hb1]; omega) (by rw [hb1]; exact t2)
        (fun j hj => by rw [cell_of_arr (t3.arrs _ hZU), cell_of_arr (a0 _ hZU)]; exact hz j hj)
      rw [hb1] at u1 u2 u3
      simp only [polyAt_arr] at u1 u2 u3
      rw [t1] at u1
      generalize run (invNttS (pfx ++ "n") Z (polyAt (pfx ++ "U") (v (pfx ++ "i")))) τ1 = τ2
        at u1 u2 u3
      have g2 : τ2.get (pfx ++ "i") = m.toUInt64 := by rw [u3.vars _ iI, g1]
      have hbU : Loc.base τ2 (polyAt (pfx ++ "U") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g2 (by omega)
      have hbE : Loc.base τ2 (polyAt (pfx ++ "E") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g2 (by omega)
      have hE2 : τ2.arr (pfx ++ "E") = σ.arr (pfx ++ "E") := by
        rw [u3.arrs _ nEU, t3.arrs _ nEU, a0 _ nEU]
      obtain ⟨w1, w2, w3⟩ := PolyProof.run_addS (pfx ++ "s") (polyAt (pfx ++ "U") (v (pfx ++ "i")))
        (polyAt (pfx ++ "E") (v (pfx ++ "i"))) (polyAt (pfx ++ "U") (v (pfx ++ "i"))) s1 τ2
        (by rw [hbU]; omega) (by rw [hbE]; omega) (by rw [hbU]; omega) (Or.inr rfl)
        (Or.inl nEU) (by rw [hbU]; exact u2)
        (by rw [hbE]; exact isCoeffs_of_arr hE2 (hE m hm))
      rw [hbU, hbE] at w1
      rw [hbU] at w2 w3
      simp only [polyAt_arr] at w1 w2 w3
      rw [u1, polyOf_of_arr hE2] at w1
      generalize run (addS (pfx ++ "s") (polyAt (pfx ++ "U") (v (pfx ++ "i")))
        (polyAt (pfx ++ "E") (v (pfx ++ "i"))) (polyAt (pfx ++ "U") (v (pfx ++ "i")))) τ2 = τ3
        at w1 w2 w3
      refine ⟨fun a ha => ?_, ?_, w2, fun j hj => ?_⟩
      · rw [w3.arrs a ha, u3.arrs a ha, t3.arrs a ha, ← hτ0]; rfl
      · rw [w1]
        simp only [polyOf_of_arr (a0 _ nAU), polyOf_of_arr (a0 _ nYU)]
      · rw [w3.cells j hj, u3.cells j hj, t3.cells j hj, ← hτ0, State.cell_set])
  exact ⟨r1, r2⟩

def encBodyC (p : Params) (pfx : String) (ct : Loc) : Stmt := block [
  compressS (pfx ++ "s") p.du (polyAt (pfx ++ "U") (v (pfx ++ "i"))),
  encodeS (pfx ++ "e") p.du (polyAt (pfx ++ "U") (v (pfx ++ "i")))
    (ct.plus (v (pfx ++ "i") * cst (32 * p.du)))]

theorem run_encC (p : Params) (hp : ParamsOK p) (pfx : String) (ct : Loc)
    (s5 : PolyProof.MapNames (pfx ++ "s") (polyAt (pfx ++ "U") (v (pfx ++ "i"))))
    (iC : pfx ++ "i" ∉ PolyProof.mapVars (pfx ++ "s"))
    (e1 : Codec.EncodeNames (pfx ++ "e") (polyAt (pfx ++ "U") (v (pfx ++ "i")))
      (ct.plus (v (pfx ++ "i") * cst (32 * p.du))))
    (ctOff : ct.off.vars = []) (σ : State)
    (hbc : Loc.base σ ct + 32 * p.du * p.k < 2 ^ 50)
    (hU : ∀ j < p.k, IsCoeffs σ (pfx ++ "U") (256 * j)) :
    (∀ a, a ≠ pfx ++ "U" → a ≠ ct.arr →
      (run (forR (pfx ++ "i") 0 (cst p.k) (encBodyC p pfx ct)) σ).arr a = σ.arr a) ∧
    (∀ j < p.k, bytesOf (run (forR (pfx ++ "i") 0 (cst p.k) (encBodyC p pfx ct)) σ) ct.arr
        (Loc.base σ ct + 32 * p.du * j) (32 * p.du) =
        byteEncode p.du ((polyOf σ (pfx ++ "U") (256 * j)).map (compress p.du)) ∧
      IsBytes (run (forR (pfx ++ "i") 0 (cst p.k) (encBodyC p pfx ct)) σ) ct.arr
        (Loc.base σ ct + 32 * p.du * j) (32 * p.du)) := by
  have hk4 := hp.k4
  have hdu : p.du ≤ 11 := by rcases hp.du with e | e <;> omega
  have hdu1 : 1 ≤ p.du := by rcases hp.du with e | e <;> omega
  have hUc : pfx ++ "U" ≠ ct.arr := e1.arrs
  have key := PolyProof.run_forR (pfx ++ "i") (cst p.k) (encBodyC p pfx ct) σ p.k (by omega) rfl
    (fun m τ => (∀ a, a ≠ pfx ++ "U" → a ≠ ct.arr → τ.arr a = σ.arr a) ∧
      (∀ j, 256 * m ≤ j → τ.cell (pfx ++ "U") j = σ.cell (pfx ++ "U") j) ∧
      (∀ j < m, bytesOf τ ct.arr (Loc.base σ ct + 32 * p.du * j) (32 * p.du) =
          byteEncode p.du ((polyOf σ (pfx ++ "U") (256 * j)).map (compress p.du)) ∧
        IsBytes τ ct.arr (Loc.base σ ct + 32 * p.du * j) (32 * p.du)))
    ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun j hj => absurd hj (by omega)⟩
    (by
      intro m hm τ ⟨PA, PC, PB⟩
      have hmk : 32 * p.du * m + 32 * p.du ≤ 32 * p.du * p.k := by
        have := Nat.mul_le_mul_left (32 * p.du) (Nat.succ_le_of_lt hm); rw [Nat.mul_succ] at this
        exact this
      generalize hτ0 : τ.set (pfx ++ "i") m.toUInt64 = τ0
      have g0 : τ0.get (pfx ++ "i") = m.toUInt64 := by rw [← hτ0, State.get_set_self]
      have hb0 : Loc.base τ0 (polyAt (pfx ++ "U") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g0 (by omega)
      have hc0 : ∀ j, 256 * m ≤ j → j < 256 * m + 256 →
          τ0.cell (pfx ++ "U") j = σ.cell (pfx ++ "U") j := fun j h1 _ => by
        rw [← hτ0, State.cell_set, PC j h1]
      obtain ⟨c1, c2, c3⟩ := PolyProof.run_compressS (pfx ++ "s") p.du hp.du_mem
        (polyAt (pfx ++ "U") (v (pfx ++ "i"))) s5 τ0 (by rw [hb0]; omega)
        (by rw [hb0]; exact isCoeffs_congr_cells hc0 (hU m hm))
      rw [hb0] at c1 c2 c3
      simp only [polyAt_arr] at c1 c2 c3
      rw [polyOf_congr_cells hc0] at c1
      unfold encBodyC
      rw [run_block_cons, run_block_cons, run_block_nil]
      generalize run (compressS (pfx ++ "s") p.du (polyAt (pfx ++ "U") (v (pfx ++ "i")))) τ0 = τ1
        at c1 c2 c3
      have g1 : τ1.get (pfx ++ "i") = m.toUInt64 := by rw [c3.vars _ iC, g0]
      have hb1 : Loc.base τ1 (polyAt (pfx ++ "U") (v (pfx ++ "i"))) = 256 * m :=
        base_polyAt _ _ _ m g1 (by omega)
      have hbd : Loc.base τ1 (ct.plus (v (pfx ++ "i") * cst (32 * p.du))) =
          Loc.base σ ct + 32 * p.du * m := by
        rw [base_plus_mul _ ct _ m _ (32 * p.du) rfl g1
          (by rw [base_const ct ctOff σ, Nat.mul_comm m]; omega),
          base_const ct ctOff σ, Nat.mul_comm m]
      obtain ⟨f1, f2, f3, f4⟩ := Codec.run_encodeS (pfx ++ "e") p.du hdu1 (by omega)
        (polyAt (pfx ++ "U") (v (pfx ++ "i"))) (ct.plus (v (pfx ++ "i") * cst (32 * p.du))) e1 τ1
        (by rw [hb1]; omega) (by rw [hbd]; omega) (by rw [hb1]; exact c2)
      rw [hbd, hb1] at f1
      rw [hbd] at f2 f3
      simp only [polyAt_arr, loc_plus_arr] at f1 f2 f3 f4
      rw [c1] at f1
      generalize run (encodeS (pfx ++ "e") p.du (polyAt (pfx ++ "U") (v (pfx ++ "i")))
        (ct.plus (v (pfx ++ "i") * cst (32 * p.du)))) τ1 = τ2 at f1 f2 f3 f4
      have hct1 : τ1.arr ct.arr = τ.arr ct.arr := by
        rw [c3.arrs _ (Ne.symm hUc), ← hτ0]; rfl
      refine ⟨fun a ha hc => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [f4 a hc, c3.arrs a ha, ← hτ0]; exact PA a ha hc
      · rw [cell_of_arr (f4 _ hUc), c3.cells j (Or.inr (by rw [Nat.mul_succ] at hj; omega)), ← hτ0,
          State.cell_set, PC j (by rw [Nat.mul_succ] at hj; omega)]
      · by_cases hjm : j < m
        · have hle : 32 * p.du * j + 32 * p.du ≤ 32 * p.du * m := by
            have := Nat.mul_le_mul_left (32 * p.du) (Nat.succ_le_of_lt hjm)
            rw [Nat.mul_succ] at this; exact this
          have hcell : ∀ i < 32 * p.du, τ2.cell ct.arr (Loc.base σ ct + 32 * p.du * j + i) =
              τ.cell ct.arr (Loc.base σ ct + 32 * p.du * j + i) := fun i hi => by
            rw [f3 _ (Or.inl (by omega)), cell_of_arr hct1]
          obtain ⟨b1, b2⟩ := PB j hjm
          exact ⟨by rw [bytesOf_congr' hcell, b1], isBytes_congr' hcell b2⟩
        · rw [show j = m by omega]; exact ⟨f1, f2⟩)
  exact ⟨key.1, key.2.2⟩

end KemImpl.Correct.KPKE
