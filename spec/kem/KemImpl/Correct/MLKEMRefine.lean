import KemImpl.Correct.MLKEMDecaps

/-!
# ML-KEM's programs refine FIPS 203's internal algorithms

The instances of `run_keyGenS`, `run_encapsS` and `run_decapsS` for `keyGenProg`, `encapsProg`
and `decapsProg` (prefix `"M"`), and `mlkem_refines_of` for the three parameter sets, given the matrix sampler's contract.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc cst keyGenProg encapsProg decapsProg keyGenS encapsS decapsS
  sampleBlocks sampleFuel)
open KemImpl.Correct (bytesOf IsBytes Loc.base GenMatrixOK progInputs progOutput progMLKEM
  bytesOf_progInputs isBytes_progInputs progOutput_eq)

theorem paramsOK_of (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    ParamsOK p := by
  rcases hp with rfl | rfl | rfl
  · exact paramsOK_512
  · exact paramsOK_768
  · exact paramsOK_1024

theorem keyGenNames_M (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    KeyGenNames p "M" ⟨"d", 0⟩ ⟨"z", 0⟩ ⟨"ek", 0⟩ ⟨"dk", 0⟩ := by
  rcases hp with rfl | rfl | rfl <;> ((repeat' constructor) <;> decide +kernel)

theorem encapsNames_M (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    EncapsNames p "M" ⟨"ek", 0⟩ ⟨"m", 0⟩ ⟨"ct", 0⟩ ⟨"ss", 0⟩ := by
  rcases hp with rfl | rfl | rfl <;> ((repeat' constructor) <;> decide +kernel)

theorem decapsNames_M (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    DecapsNames p "M" ⟨"dk", 0⟩ ⟨"ek", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩
      ⟨"dk", cst (768 * p.k + 64)⟩ "ct" "ss" := by
  rcases hp with rfl | rfl | rfl <;> ((repeat' constructor) <;> decide +kernel)

theorem base_cst (τ : State) (A : Arr) (n : Nat) (hn : n < 2 ^ 64) :
    Loc.base τ ⟨A, cst n⟩ = n := w_toNat n hn

theorem isBytes_sub0' {σ : State} {A : Arr} {m : Nat} (h : IsBytes σ A 0 m) (a n : Nat)
    (hn : a + n ≤ m) : IsBytes σ A a n := fun i hi => by
  have := h (a + i) (by omega); rw [Nat.zero_add] at this; exact this

theorem bytesOf_extract' (σ : State) (A : Arr) (o n a b o' n' : Nat) (hab : a ≤ b) (hb : b ≤ n)
    (ho : o + a = o') (hn : b - a = n') : (bytesOf σ A o n).extract a b = bytesOf σ A o' n' := by
  subst ho hn; exact bytesOf_extract σ A o n a b hab hb

theorem nodup2 (a b : Arr) (x y : Bytes) (h : a ≠ b) : ([(a, x), (b, y)].map Prod.fst).Nodup := by
  simp [h]

theorem nodup3 (a b c : Arr) (x y z : Bytes) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    ([(a, x), (b, y), (c, z)].map Prod.fst).Nodup := by
  simp [h1, h2, h3]

/-- ML-KEM key generation (`keyGenProg`) agrees with `KeyGen_internal`. -/
theorem mlkem_keyGen (p : Params) (hp3 : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (hK : GenMatrixOK ("MK" ++ "a") p.k ("MK" ++ "A")) (c : Bytes) (hc : c.size = 64)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) p.k (keyGenRho p c)) :
    (progMLKEM p).keyGen c = (MLKEM.det p).keyGen c := by
  have hp := paramsOK_of p hp3
  have hk4 := hp.k4
  have s1 : (c.extract 0 32).size = 32 := by rw [ByteArray.size_extract, hc]; omega
  have s2 : (c.extract 32 64).size = 32 := by rw [ByteArray.size_extract, hc]; omega
  have hnd := nodup2 "d" "z" (c.extract 0 32) (c.extract 32 64) (by decide)
  have bd := bytesOf_progInputs _ "d" (c.extract 0 32) hnd (by simp)
  have bz := bytesOf_progInputs _ "z" (c.extract 32 64) hnd (by simp)
  have id := isBytes_progInputs _ "d" (c.extract 0 32) hnd (by simp)
  have iz := isBytes_progInputs _ "z" (c.extract 32 64) hnd (by simp)
  rw [s1] at bd id
  rw [s2] at bz iz
  have hK' : GenMatrixOK ("M" ++ "K" ++ "a") p.k ("M" ++ "K" ++ "A") := by
    rw [show ("M" ++ "K" ++ "a" : String) = "MK" ++ "a" by decide,
      show ("M" ++ "K" ++ "A" : String) = "MK" ++ "A" by decide]
    exact hK
  have R := run_keyGenS p hp "M" ⟨"d", 0⟩ ⟨"z", 0⟩ ⟨"ek", 0⟩ ⟨"dk", 0⟩ (keyGenNames_M p hp3) hK'
    (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)])
    (by rw [base_zero]; omega) (by rw [base_zero]; omega) (by rw [base_zero]; omega)
    (by rw [base_zero]; omega) id iz
    (by show MatrixWithin _ p.k (G ((bytesOf _ "d" 0 32).push p.k.toUInt8)).1; rw [bd]; exact hd)
  simp only [base_zero, bd, bz] at R
  show (progOutput (run (keyGenProg p) (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]))
      "ek" p.ekLen,
    progOutput (run (keyGenProg p) (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]))
      "dk" p.dkLen) = keyGenInternal p (c.extract 0 32) (c.extract 32 64)
  rw [progOutput_eq, progOutput_eq]
  exact Prod.ext R.1 R.2.1

/-- ML-KEM encapsulation (`encapsProg`) agrees with `Encaps_internal`. -/
theorem mlkem_encaps (p : Params) (hp3 : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (hE : GenMatrixOK ("ME" ++ "a") p.k ("ME" ++ "A")) (ek m : Bytes) (hek : ek.size = p.ekLen)
    (hm : m.size = 32) (hd : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (ek.extract (384 * p.k) (384 * p.k + 32))) :
    (progMLKEM p).encaps ek m = (MLKEM.det p).encaps ek m := by
  have hp := paramsOK_of p hp3
  have hk4 := hp.k4
  have hcl := ctLen_le p hp
  have hnd := nodup2 "ek" "m" ek m (by decide)
  have be := bytesOf_progInputs _ "ek" ek hnd (by simp)
  have bm := bytesOf_progInputs _ "m" m hnd (by simp)
  have ie := isBytes_progInputs _ "ek" ek hnd (by simp)
  have im := isBytes_progInputs _ "m" m hnd (by simp)
  rw [hek] at be ie
  rw [hm] at bm im
  have be' : bytesOf (progInputs [("ek", ek), ("m", m)]) "ek" 0 (384 * p.k + 32) = ek := be
  have hE' : GenMatrixOK ("M" ++ "E" ++ "a") p.k ("M" ++ "E" ++ "A") := by
    rw [show ("M" ++ "E" ++ "a" : String) = "ME" ++ "a" by decide,
      show ("M" ++ "E" ++ "A" : String) = "ME" ++ "A" by decide]
    exact hE
  have hW : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (bytesOf (progInputs [("ek", ek), ("m", m)]) "ek" (0 + 384 * p.k) 32) := by
    have e := bytesOf_extract (progInputs [("ek", ek), ("m", m)]) "ek" 0 (384 * p.k + 32)
      (384 * p.k) (384 * p.k + 32) (by omega) (by omega)
    rw [be', Nat.add_sub_cancel_left] at e
    rw [← e]; exact hd
  have R := run_encapsS p hp "M" ⟨"ek", 0⟩ ⟨"m", 0⟩ ⟨"ct", 0⟩ ⟨"ss", 0⟩ (encapsNames_M p hp3) hE'
    (progInputs [("ek", ek), ("m", m)])
    (by rw [base_zero]; omega) (by rw [base_zero]; omega) (by rw [base_zero]; omega)
    (by rw [base_zero]; omega) ie im hW
  simp only [base_zero, be', bm] at R
  show (progOutput (run (encapsProg p) (progInputs [("ek", ek), ("m", m)])) "ss" 32,
    progOutput (run (encapsProg p) (progInputs [("ek", ek), ("m", m)])) "ct" p.ctLen) =
      encapsInternal p ek m
  rw [progOutput_eq, progOutput_eq]
  exact Prod.ext R.1 R.2.1

/-- ML-KEM decapsulation (`decapsProg`, given the copy of `ek` inside `dk` as its own array)
agrees with `Decaps_internal`. -/
theorem mlkem_decaps (p : Params) (hp3 : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (hE : GenMatrixOK ("ME" ++ "a") p.k ("ME" ++ "A")) (dk c : Bytes) (hdk : dk.size = p.dkLen)
    (hc : c.size = p.ctLen) (hd : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (dk.extract (768 * p.k) (768 * p.k + 32))) :
    (progMLKEM p).decaps dk c = (MLKEM.det p).decaps dk c := by
  have hp := paramsOK_of p hp3
  have hk4 := hp.k4
  have hcl := ctLen_le p hp
  have hdl : p.dkLen = 768 * p.k + 96 := rfl
  have sE : (dk.extract (384 * p.k) (768 * p.k + 32)).size = 384 * p.k + 32 := by
    rw [ByteArray.size_extract, hdk, hdl]; omega
  have hnd := nodup3 "dk" "ek" "ct" dk (dk.extract (384 * p.k) (768 * p.k + 32)) c (by decide)
    (by decide) (by decide)
  have bD := bytesOf_progInputs _ "dk" dk hnd (by simp)
  have bE := bytesOf_progInputs _ "ek" (dk.extract (384 * p.k) (768 * p.k + 32)) hnd (by simp)
  have bC := bytesOf_progInputs _ "ct" c hnd (by simp)
  have iD := isBytes_progInputs _ "dk" dk hnd (by simp)
  have iE := isBytes_progInputs _ "ek" (dk.extract (384 * p.k) (768 * p.k + 32)) hnd (by simp)
  have iC := isBytes_progInputs _ "ct" c hnd (by simp)
  show progOutput (run (decapsProg p) (progInputs [("dk", dk),
    ("ek", dk.extract (384 * p.k) (768 * p.k + 32)), ("ct", c)])) "ss" 32 = decapsInternal p dk c
  generalize progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)),
    ("ct", c)] = σ0 at bD bE bC iD iE iC ⊢
  rw [hdk, hdl] at bD iD
  rw [sE] at bE iE
  rw [hc] at bC iC
  have hE' : GenMatrixOK ("M" ++ "E" ++ "a") p.k ("M" ++ "E" ++ "A") := by
    rw [show ("M" ++ "E" ++ "a" : String) = "ME" ++ "a" by decide,
      show ("M" ++ "E" ++ "A" : String) = "ME" ++ "A" by decide]
    exact hE
  -- the parts of dk
  have x1 : dk.extract 0 (384 * p.k) = bytesOf σ0 "dk" 0 (384 * p.k) := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x2 : dk.extract (768 * p.k + 32) (768 * p.k + 64) = bytesOf σ0 "dk" (768 * p.k + 32) 32 := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x3 : dk.extract (768 * p.k + 64) (768 * p.k + 96) = bytesOf σ0 "dk" (768 * p.k + 64) 32 := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x4 : (dk.extract (384 * p.k) (768 * p.k + 32)).extract (384 * p.k) (384 * p.k + 32) =
      bytesOf σ0 "ek" (0 + 384 * p.k) 32 := by
    rw [← bE]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) rfl (by omega)
  have x5 : dk.extract (384 * p.k) (768 * p.k + 32) = bytesOf σ0 "dk" (384 * p.k) (384 * p.k + 32) := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x6 : (bytesOf σ0 "dk" (384 * p.k) (384 * p.k + 32)).extract (384 * p.k) (384 * p.k + 32) =
      bytesOf σ0 "dk" (768 * p.k) 32 :=
    bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x7 : dk.extract (768 * p.k) (768 * p.k + 32) = bytesOf σ0 "dk" (768 * p.k) 32 := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have hW : MatrixWithin (sampleBlocks + sampleFuel) p.k (bytesOf σ0 "ek" (0 + 384 * p.k) 32) := by
    rw [← x4, x5, x6, ← x7]; exact hd
  have R := run_decapsS p hp "M" ⟨"dk", 0⟩ ⟨"ek", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩
    ⟨"dk", cst (768 * p.k + 64)⟩ "ct" "ss" (decapsNames_M p hp3) hE' σ0
    (by rw [base_zero]; omega) (by rw [base_zero]; omega)
    (by rw [base_cst _ _ (768 * p.k + 32) (by omega)]; omega)
    (by rw [base_cst _ _ (768 * p.k + 64) (by omega)]; omega)
    (fun i hi => iD i (by omega)) iE
    (by rw [base_cst _ _ (768 * p.k + 32) (by omega)]; exact isBytes_sub0' iD _ _ (by omega))
    (by rw [base_cst _ _ (768 * p.k + 64) (by omega)]; exact isBytes_sub0' iD _ _ (by omega))
    iC hW dk x1 bE.symm
    (by rw [base_cst _ _ (768 * p.k + 32) (by omega)]; exact x2)
    (by rw [base_cst _ _ (768 * p.k + 64) (by omega)]; exact x3)
  rw [bC] at R
  rw [progOutput_eq]
  exact R.1

/-- **ML-KEM refines FIPS 203** on the domain where SampleNTT finishes within
`sampleBlocks + sampleFuel` blocks, for ML-KEM-512, -768 and -1024. -/
theorem mlkem_refines_of (p : KemSpec.MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (hK : GenMatrixOK ("MK" ++ "a") p.k ("MK" ++ "A"))
    (hE : GenMatrixOK ("ME" ++ "a") p.k ("ME" ++ "A")) :
    KemSpec.RefinesOn (KemSpec.MLKEM.sizes p) (KemSpec.MLKEM.domain p (sampleBlocks + sampleFuel))
      (progMLKEM p) (KemSpec.MLKEM.det p) where
  keyGen c hc hd := mlkem_keyGen p hp hK c hc hd
  encaps ek m he hm hd := mlkem_encaps p hp hE ek m he hm hd
  decaps dk c hdk hc hd := mlkem_decaps p hp hE dk c hdk hc hd

end KemImpl.Correct.KPKE
