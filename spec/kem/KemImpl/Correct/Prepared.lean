import KemImpl.Correct.Main
import KemImpl.Correct.MLKEMPrepared
import KemImpl.XWingPrepared

/-!
# Decapsulation with a prepared key refines the specification

`progMLKEMPrepared p` and `progXWingPrepared` are `progMLKEM p` and `progXWing` with a
decapsulation that runs the preparation program on the key, then the prepared decapsulation on
the arrays the preparation left (`carryArrs`), fresh temporaries, and the ciphertext. Their key
generation and encapsulation are the current ones.

`mlkem_prepared_refines_prog` and `xwing_prepared_refines_prog` state that they agree with
`progMLKEM p` and `progXWing` on the current domain, `MLKEM.domain p (sampleBlocks + sampleFuel)`
and `XWing.domain (sampleBlocks + sampleFuel)`, with no further condition. Their decapsulation
cases are proved through the specification: the prepared decapsulation computes
`Decaps_internal` (`mlkem_decaps_prepared`, `xwing_decaps_prepared`), and so does the current
one (`mlkem_decaps`, `xwing_decaps`). `mlkem_prepared_refines` and `xwing_prepared_refines`
follow with `RefinesOn.trans` and `mlkem_refines`, `xwing_refines`.
-/

namespace KemImpl.Correct
open CT KemSpec

/-- The state `τ` with the arrays `keep` taken from `σ`: how a program starts from what an
earlier run left in those arrays. -/
def carryArrs (keep : List Arr) (σ τ : State) : State :=
  keep.foldl (fun τ a => τ.setArr a (σ.arr a)) τ

theorem arr_carryArrs (keep : List Arr) (σ : State) (a : Arr) :
    ∀ τ, (carryArrs keep σ τ).arr a = if a ∈ keep then σ.arr a else τ.arr a := by
  induction keep with
  | nil => intro τ; simp [carryArrs]
  | cons b l ih =>
    intro τ
    unfold carryArrs at ih ⊢
    rw [List.foldl_cons, ih, arr_setArr]
    by_cases hl : a ∈ l
    · simp [hl]
    · by_cases hb : b = a
      · subst hb; simp
      · simp [hl, hb, Ne.symm hb]

/-- ML-KEM with a prepared key. Decapsulation runs `prepareProg` on the encapsulation key inside
`dk`, then `decapsPreparedProg` on `dk`, that key, the ciphertext and the matrix `prepareProg`
left. Key generation and encapsulation are `progMLKEM`'s. -/
def progMLKEMPrepared (p : MLKEM.Params) : DetKEM where
  keyGen := (progMLKEM p).keyGen
  encaps := (progMLKEM p).encaps
  decaps dk c :=
    let ek := dk.extract (384 * p.k) (768 * p.k + 32)
    let σ := run (MLKEM.prepareProg p) (progInputs [("ek", ek)])
    progOutput (run (MLKEM.decapsPreparedProg p)
      (carryArrs MLKEM.preparedArrs σ (progInputs [("dk", dk), ("ek", ek), ("ct", c)]))) "ss" 32

/-- X-Wing with a prepared key. Decapsulation runs `prepareProg` on the seed, then
`decapsPreparedProg` on the five arrays it left and the ciphertext. Key generation and
encapsulation are `progXWing`'s. -/
def progXWingPrepared : DetKEM where
  keyGen := progXWing.keyGen
  encaps := progXWing.encaps
  decaps sk ct :=
    let σ := run XWing.prepareProg (progInputs [("sk", sk)])
    progOutput (run XWing.decapsPreparedProg
      (carryArrs XWing.preparedArrs σ (progInputs [("ct", ct)]))) "ss" 32

end KemImpl.Correct

/-! ## ML-KEM -/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc cst genMatrixS decapsPreparedProg preparedArrs sampleBlocks sampleFuel)
open KemImpl.Correct (bytesOf IsBytes IsCoeffs Loc.base GenMatrixOK progInputs progOutput
  progMLKEM progMLKEMPrepared carryArrs arr_carryArrs arr_progInputs bytesOf_progInputs
  isBytes_progInputs progOutput_eq)

/-- ML-KEM decapsulation with a prepared key agrees with `Decaps_internal`. -/
theorem mlkem_decaps_prepared (p : Params) (hp3 : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (hE : GenMatrixOK ("ME" ++ "a") p.k ("ME" ++ "A")) (dk c : Bytes) (hdk : dk.size = p.dkLen)
    (hc : c.size = p.ctLen) (hd : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (dk.extract (768 * p.k) (768 * p.k + 32))) :
    (progMLKEMPrepared p).decaps dk c = (MLKEM.det p).decaps dk c := by
  have hp := paramsOK_of p hp3
  have hk4 := hp.k4
  have hcl := ctLen_le p hp
  have hdl : p.dkLen = 768 * p.k + 96 := rfl
  have sE : (dk.extract (384 * p.k) (768 * p.k + 32)).size = 384 * p.k + 32 := by
    rw [ByteArray.size_extract, hdk, hdl]; omega
  have hE' : GenMatrixOK ("M" ++ "E" ++ "a") p.k ("M" ++ "E" ++ "A") := by
    rw [show ("M" ++ "E" ++ "a" : String) = "ME" ++ "a" by decide,
      show ("M" ++ "E" ++ "A" : String) = "ME" ++ "A" by decide]
    exact hE
  show progOutput (run (decapsPreparedProg p) (carryArrs preparedArrs
      (run (genMatrixS ("M" ++ "E" ++ "a") p.k (Loc.plusN ⟨"ek", 0⟩ (384 * p.k)) ("M" ++ "E" ++ "A"))
        (progInputs [("ek", dk.extract (384 * p.k) (768 * p.k + 32))]))
      (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)), ("ct", c)])))
      "ss" 32 = decapsInternal p dk c
  -- the inputs of the decapsulation
  have hnd := nodup3 "dk" "ek" "ct" dk (dk.extract (384 * p.k) (768 * p.k + 32)) c (by decide)
    (by decide) (by decide)
  have bD := bytesOf_progInputs _ "dk" dk hnd (by simp)
  have bE := bytesOf_progInputs _ "ek" (dk.extract (384 * p.k) (768 * p.k + 32)) hnd (by simp)
  have bC := bytesOf_progInputs _ "ct" c hnd (by simp)
  have iD := isBytes_progInputs _ "dk" dk hnd (by simp)
  have iE := isBytes_progInputs _ "ek" (dk.extract (384 * p.k) (768 * p.k + 32)) hnd (by simp)
  have iC := isBytes_progInputs _ "ct" c hnd (by simp)
  -- the input of the preparation holds the same `ek`
  have hnd1 : ([("ek", dk.extract (384 * p.k) (768 * p.k + 32))].map Prod.fst).Nodup := by simp
  have eEi : (progInputs [("ek", dk.extract (384 * p.k) (768 * p.k + 32))]).arr "ek" =
      (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)), ("ct", c)]).arr
        "ek" := by
    rw [arr_progInputs _ "ek" (dk.extract (384 * p.k) (768 * p.k + 32)) hnd1 (by simp),
      arr_progInputs _ "ek" (dk.extract (384 * p.k) (768 * p.k + 32)) hnd (by simp)]
  generalize progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)),
    ("ct", c)] = σi at bD bE bC iD iE iC eEi ⊢
  generalize progInputs [("ek", dk.extract (384 * p.k) (768 * p.k + 32))] = σe at eEi ⊢
  rw [hdk, hdl] at bD iD
  rw [sE] at bE iE
  rw [hc] at bC iC
  -- the parts of dk
  have x1 : dk.extract 0 (384 * p.k) = bytesOf σi "dk" 0 (384 * p.k) := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x2 : dk.extract (768 * p.k + 32) (768 * p.k + 64) = bytesOf σi "dk" (768 * p.k + 32) 32 := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x3 : dk.extract (768 * p.k + 64) (768 * p.k + 96) = bytesOf σi "dk" (768 * p.k + 64) 32 := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x4 : (dk.extract (384 * p.k) (768 * p.k + 32)).extract (384 * p.k) (384 * p.k + 32) =
      bytesOf σi "ek" (0 + 384 * p.k) 32 := by
    rw [← bE]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) rfl (by omega)
  have x5 : dk.extract (384 * p.k) (768 * p.k + 32) =
      bytesOf σi "dk" (384 * p.k) (384 * p.k + 32) := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x6 : (bytesOf σi "dk" (384 * p.k) (384 * p.k + 32)).extract (384 * p.k) (384 * p.k + 32) =
      bytesOf σi "dk" (768 * p.k) 32 :=
    bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x7 : dk.extract (768 * p.k) (768 * p.k + 32) = bytesOf σi "dk" (768 * p.k) 32 := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have hW : MatrixWithin (sampleBlocks + sampleFuel) p.k (bytesOf σi "ek" (0 + 384 * p.k) 32) := by
    rw [← x4, x5, x6, ← x7]; exact hd
  -- the preparation: `Â` from `ρ = ek[384k : 384k + 32]`
  have hb : Loc.base σe (Loc.plusN ⟨"ek", 0⟩ (384 * p.k)) = 0 + 384 * p.k := by
    rw [base_plusN _ _ _ (by rw [base_zero]; omega), base_zero]
  have G := hE' (Loc.plusN ⟨"ek", 0⟩ (384 * p.k)) σe
    (by rcases hp3 with rfl | rfl | rfl <;> decide +kernel)
    (fun x hx => by rw [plusN_vars _ _ rfl] at hx; cases hx) (by rw [hb]; omega)
    (by rw [hb]; exact isBytes_of_arr eEi (isBytes_sub0' iE _ _ (by omega)))
    (by rw [hb]; simp only [loc_plusN_arr]; rw [bytesOf_of_arr eEi]; exact hW)
  rw [hb] at G
  simp only [loc_plusN_arr] at G
  generalize run (genMatrixS ("M" ++ "E" ++ "a") p.k (Loc.plusN ⟨"ek", 0⟩ (384 * p.k))
    ("M" ++ "E" ++ "A")) σe = σp at G ⊢
  -- the state the prepared decapsulation starts from
  have aD : (carryArrs preparedArrs σp σi).arr "dk" = σi.arr "dk" := by
    rw [arr_carryArrs]; exact ite_eq_right (by decide)
  have aE : (carryArrs preparedArrs σp σi).arr "ek" = σi.arr "ek" := by
    rw [arr_carryArrs]; exact ite_eq_right (by decide)
  have aC : (carryArrs preparedArrs σp σi).arr "ct" = σi.arr "ct" := by
    rw [arr_carryArrs]; exact ite_eq_right (by decide)
  have aA : (carryArrs preparedArrs σp σi).arr ("M" ++ "E" ++ "A") = σp.arr ("M" ++ "E" ++ "A") := by
    rw [arr_carryArrs]; exact ite_eq_left (by decide)
  generalize carryArrs preparedArrs σp σi = σ0 at aD aE aC aA ⊢
  have eE0 : σ0.arr "ek" = σe.arr "ek" := aE.trans eEi.symm
  have R := run_decapsAS p hp "M" ⟨"dk", 0⟩ ⟨"ek", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩
    ⟨"dk", cst (768 * p.k + 64)⟩ "ct" "ss" (decapsNames_M p hp3)
    (by rcases hp3 with rfl | rfl | rfl <;> decide +kernel) σ0
    (by rw [base_zero]; omega) (by rw [base_zero]; omega)
    (by rw [base_cst _ _ (768 * p.k + 32) (by omega)]; omega)
    (by rw [base_cst _ _ (768 * p.k + 64) (by omega)]; omega)
    (isBytes_of_arr aD (fun i hi => iD i (by omega))) (isBytes_of_arr aE iE)
    (by rw [base_cst _ _ (768 * p.k + 32) (by omega)]
        exact isBytes_of_arr aD (isBytes_sub0' iD _ _ (by omega)))
    (by rw [base_cst _ _ (768 * p.k + 64) (by omega)]
        exact isBytes_of_arr aD (isBytes_sub0' iD _ _ (by omega)))
    (isBytes_of_arr aC iC)
    (fun i hi j hj => by
      simp only [base_zero]
      rw [polyOf_of_arr aA, bytesOf_of_arr eE0]
      exact ⟨(G i hi j hj).1, isCoeffs_of_arr aA (G i hi j hj).2⟩)
    dk (by rw [bytesOf_of_arr aD]; exact x1) (by rw [bytesOf_of_arr aE]; exact bE.symm)
    (by rw [base_cst _ _ (768 * p.k + 32) (by omega), bytesOf_of_arr aD]; exact x2)
    (by rw [base_cst _ _ (768 * p.k + 64) (by omega), bytesOf_of_arr aD]; exact x3)
  rw [bytesOf_of_arr aC, bC] at R
  rw [progOutput_eq]
  exact R.1

end KemImpl.Correct.KPKE

/-! ## X-Wing -/

namespace KemImpl.Correct.XWingProof
open CT KemSpec KemImpl.MLKEM
open KemImpl.Correct (bytesOf IsBytes IsCoeffs polyOf Loc.base bytesOf_congr size_bytesOf
  GenMatrixOK progInputs progOutput progXWingPrepared carryArrs arr_carryArrs bytesOf_progInputs
  isBytes_progInputs progOutput_eq)

/-- ML-KEM-768 decapsulation with `Â` given, as `decapsPreparedProg` runs it. -/
def deAS : Stmt :=
  decapsAS KemSpec.MLKEM.mlkem768 "Md" ⟨"WdkM", 0⟩ ⟨"WekM", 0⟩ ⟨"WdkM", cst (768 * 3 + 32)⟩
    ⟨"WdkM", cst (768 * 3 + 64)⟩ "WctM" "WssM"

/-- What `deAS` computes, when `WekM` holds the `ek` inside `WdkM` and `MdEA` holds `Â` for the
`ρ` in `WekM`. -/
theorem run_deAS (σ : State) (hdk : IsBytes σ "WdkM" 0 2400) (hek : IsBytes σ "WekM" 0 1184)
    (hct : IsBytes σ "WctM" 0 1088)
    (hE : bytesOf σ "WekM" 0 1184 = (bytesOf σ "WdkM" 0 2400).extract 1152 2336)
    (hA : ∀ i < KemSpec.MLKEM.mlkem768.k, ∀ j < KemSpec.MLKEM.mlkem768.k,
      polyOf σ ("Md" ++ "E" ++ "A") (256 * (KemSpec.MLKEM.mlkem768.k * i + j)) =
        KemSpec.MLKEM.sampleNTT (((bytesOf σ "WekM" 1152 32).push j.toUInt8).push i.toUInt8) ∧
      IsCoeffs σ ("Md" ++ "E" ++ "A") (256 * (KemSpec.MLKEM.mlkem768.k * i + j))) :
    bytesOf (run deAS σ) "WssM" 0 32 = KemSpec.MLKEM.decapsInternal KemSpec.MLKEM.mlkem768
      (bytesOf σ "WdkM" 0 2400) (bytesOf σ "WctM" 0 1088) ∧
    IsBytes (run deAS σ) "WssM" 0 32 := by
  have e1 : (bytesOf σ "WdkM" 0 2400).extract 0 1152 = bytesOf σ "WdkM" 0 1152 :=
    KPKE.bytesOf_extract' _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  have e3 : (bytesOf σ "WdkM" 0 2400).extract 2336 2368 = bytesOf σ "WdkM" 2336 32 :=
    KPKE.bytesOf_extract' _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  have e4 : (bytesOf σ "WdkM" 0 2400).extract 2368 2400 = bytesOf σ "WdkM" 2368 32 :=
    KPKE.bytesOf_extract' _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  exact KPKE.run_decapsAS KemSpec.MLKEM.mlkem768 KPKE.paramsOK_768 "Md" ⟨"WdkM", 0⟩ ⟨"WekM", 0⟩
    ⟨"WdkM", cst (768 * 3 + 32)⟩ ⟨"WdkM", cst (768 * 3 + 64)⟩ "WctM" "WssM" KPKE.decapsNames_Md
    (by decide +kernel) σ
    (by rw [KPKE.base_zero]; decide) (by rw [KPKE.base_zero]; decide)
    (by rw [KPKE.base_cst _ _ _ (by decide)]; decide) (by rw [KPKE.base_cst _ _ _ (by decide)]; decide)
    (isBytes_sub0 hdk 0 1152 (by decide)) hek (isBytes_sub0 hdk 2336 32 (by decide))
    (isBytes_sub0 hdk 2368 32 (by decide)) hct
    (fun i hi j hj => by rw [KPKE.base_zero]; exact hA i hi j hj)
    (bytesOf σ "WdkM" 0 2400) e1 hE.symm e3 e4

theorem prepareProg_eq : KemImpl.XWing.prepareProg = block [KemImpl.XWing.expandS,
    genMatrixS ("Md" ++ "E" ++ "a") KemSpec.MLKEM.mlkem768.k
      (Loc.plusN ⟨"WekM", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) ("Md" ++ "E" ++ "A")] := rfl

theorem decapsPreparedProg_eq : KemImpl.XWing.decapsPreparedProg = block [
    copyS "Wq" ⟨"WctM", 0⟩ ⟨"ct", 0⟩ 1088, copyS "Wq" ⟨"WctX", 0⟩ ⟨"ct", 1088⟩ 32, deAS,
    KemImpl.X25519.x25519 "Xd_" "WskX" "WctX" "WssX",
    KemImpl.XWing.combinerS "WssM" "WssX" "WctX" "WpkXs" "ss"] := rfl

/-- X-Wing decapsulation with a prepared key agrees with draft-06's `Decapsulate`. -/
theorem xwing_decaps_prepared (hK : KeyGenC) (sk ct : Bytes) (hs : sk.size = 32)
    (hc : ct.size = 1120) (hdom : (KemSpec.XWing.domain nbAll).decaps sk ct) :
    progXWingPrepared.decaps sk ct = KemSpec.XWing.det.decaps sk ct := by
  have hG : GenMatrixOK ("Md" ++ "E" ++ "a") KemSpec.MLKEM.mlkem768.k ("Md" ++ "E" ++ "A") :=
    KPKE.genOK ("Md" ++ "E") KemSpec.MLKEM.mlkem768 KPKE.paramsOK_768
      (by (repeat' constructor) <;> decide +kernel)
  have bS := bytesOf_progInputs [("sk", sk)] "sk" sk (nodup1 _ _) (by simp)
  have iS := isBytes_progInputs [("sk", sk)] "sk" sk (nodup1 _ _) (by simp)
  have bC := bytesOf_progInputs [("ct", ct)] "ct" ct (nodup1 _ _) (by simp)
  have iC := isBytes_progInputs [("ct", ct)] "ct" ct (nodup1 _ _) (by simp)
  rw [hs] at bS iS; rw [hc] at bC iC
  show progOutput (run KemImpl.XWing.decapsPreparedProg (carryArrs KemImpl.XWing.preparedArrs
      (run KemImpl.XWing.prepareProg (progInputs [("sk", sk)])) (progInputs [("ct", ct)]))) "ss" 32 =
    KemSpec.XWing.decapsulate KemSpec.XWing.spec ct sk
  rw [prepareProg_eq, run_block_cons, run_block_cons, run_block_nil]
  rw [decapsPreparedProg_eq, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_nil]
  generalize progInputs [("sk", sk)] = σs at bS iS ⊢
  generalize progInputs [("ct", ct)] = σc at bC iC ⊢
  -- the preparation, 1: the key expansion
  have h1 := run_expandS hK σs iS (by rw [bS]; exact hdom)
  rw [bS] at h1
  generalize run KemImpl.XWing.expandS σs = σ1 at h1 ⊢
  have hz : ((KemSpec.Keccak.shake256 sk 96).slice 32 32).size = 32 := by
    unfold KemSpec.Bytes.slice; rw [ByteArray.size_extract, size_shake256]; rfl
  have lay := keyGen768_layout _ _ hz (by rw [← h1.1]; exact size_bytesOf _ _ _ _)
    (by rw [← h1.2.1]; exact size_bytesOf _ _ _ _)
  have eR : KemSpec.MLKEM.keyGenRho KemSpec.MLKEM.mlkem768 (KemSpec.XWing.mlkemCoins sk) =
      (KemSpec.MLKEM.G (((KemSpec.Keccak.shake256 sk 96).slice 0 32).push
        KemSpec.MLKEM.mlkem768.k.toUInt8)).1 := by
    unfold KemSpec.MLKEM.keyGenRho KemSpec.XWing.mlkemCoins KemSpec.Bytes.slice
    rw [ByteArray.extract_extract]; rfl
  have xR : (bytesOf σ1 "WekM" 0 1184).extract 1152 1184 = bytesOf σ1 "WekM" 1152 32 :=
    KPKE.bytesOf_extract' _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  -- the preparation, 2: `Â`
  have hb : Loc.base σ1 (Loc.plusN ⟨"WekM", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) = 1152 := by
    rw [KPKE.base_plusN _ _ _ (by rw [KPKE.base_zero]; decide), KPKE.base_zero]; rfl
  have G := hG (Loc.plusN ⟨"WekM", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) σ1 (by decide +kernel)
    (fun x hx => by rw [KPKE.plusN_vars _ _ rfl] at hx; cases hx) (by rw [hb]; decide)
    (by rw [hb]; exact isBytes_sub0 h1.2.2.1 1152 32 (by decide))
    (by rw [hb]; simp only [KPKE.loc_plusN_arr]
        rw [← xR, h1.1, lay.2, ← eR]; exact hdom)
  rw [hb] at G
  simp only [KPKE.loc_plusN_arr] at G
  have pE : (run (genMatrixS ("Md" ++ "E" ++ "a") KemSpec.MLKEM.mlkem768.k
      (Loc.plusN ⟨"WekM", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) ("Md" ++ "E" ++ "A")) σ1).arr "WekM" =
      σ1.arr "WekM" := run_arr_of_not_mem _ _ (by decide +kernel) σ1
  have pD : (run (genMatrixS ("Md" ++ "E" ++ "a") KemSpec.MLKEM.mlkem768.k
      (Loc.plusN ⟨"WekM", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) ("Md" ++ "E" ++ "A")) σ1).arr "WdkM" =
      σ1.arr "WdkM" := run_arr_of_not_mem _ _ (by decide +kernel) σ1
  have pS : (run (genMatrixS ("Md" ++ "E" ++ "a") KemSpec.MLKEM.mlkem768.k
      (Loc.plusN ⟨"WekM", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) ("Md" ++ "E" ++ "A")) σ1).arr "WskX" =
      σ1.arr "WskX" := run_arr_of_not_mem _ _ (by decide +kernel) σ1
  have pP : (run (genMatrixS ("Md" ++ "E" ++ "a") KemSpec.MLKEM.mlkem768.k
      (Loc.plusN ⟨"WekM", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) ("Md" ++ "E" ++ "A")) σ1).arr "WpkXs" =
      σ1.arr "WpkXs" := run_arr_of_not_mem _ _ (by decide +kernel) σ1
  generalize run (genMatrixS ("Md" ++ "E" ++ "a") KemSpec.MLKEM.mlkem768.k
    (Loc.plusN ⟨"WekM", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) ("Md" ++ "E" ++ "A")) σ1 = σp
    at G pE pD pS pP ⊢
  -- the state the prepared decapsulation starts from
  have fE0 : (carryArrs KemImpl.XWing.preparedArrs σp σc).arr "WekM" = σ1.arr "WekM" := by
    rw [arr_carryArrs, ite_eq_left (show "WekM" ∈ KemImpl.XWing.preparedArrs by decide), pE]
  have fD0 : (carryArrs KemImpl.XWing.preparedArrs σp σc).arr "WdkM" = σ1.arr "WdkM" := by
    rw [arr_carryArrs, ite_eq_left (show "WdkM" ∈ KemImpl.XWing.preparedArrs by decide), pD]
  have fS0 : (carryArrs KemImpl.XWing.preparedArrs σp σc).arr "WskX" = σ1.arr "WskX" := by
    rw [arr_carryArrs, ite_eq_left (show "WskX" ∈ KemImpl.XWing.preparedArrs by decide), pS]
  have fP0 : (carryArrs KemImpl.XWing.preparedArrs σp σc).arr "WpkXs" = σ1.arr "WpkXs" := by
    rw [arr_carryArrs, ite_eq_left (show "WpkXs" ∈ KemImpl.XWing.preparedArrs by decide), pP]
  have fA0 : (carryArrs KemImpl.XWing.preparedArrs σp σc).arr ("Md" ++ "E" ++ "A") =
      σp.arr ("Md" ++ "E" ++ "A") := by
    rw [arr_carryArrs]; exact ite_eq_left (by decide)
  have fC0 : (carryArrs KemImpl.XWing.preparedArrs σp σc).arr "ct" = σc.arr "ct" := by
    rw [arr_carryArrs]; exact ite_eq_right (by decide)
  generalize carryArrs KemImpl.XWing.preparedArrs σp σc = σ0 at fE0 fD0 fS0 fP0 fA0 fC0 ⊢
  -- 2, 3: ct_M and ct_X
  have c2 := copyC "Wq" "WctM" "ct" 0 0 1088 (by decide) (by decide) (by decide) σ0
    (isBytes_of_arr fC0 (isBytes_prefix iC 1088 (by decide)))
  generalize run (copyS "Wq" ⟨"WctM", 0⟩ ⟨"ct", 0⟩ 1088) σ0 = σ2 at c2 ⊢
  have k2 : ∀ a, a ≠ "WctM" → σ2.arr a = σ0.arr a := c2.2.2.2
  have c3 := copyC "Wq" "WctX" "ct" 0 1088 32 (by decide) (by decide) (by decide) σ2
    (isBytes_of_arr ((k2 _ (by decide)).trans fC0) (isBytes_sub0 iC 1088 32 (by decide)))
  generalize run (copyS "Wq" ⟨"WctX", 0⟩ ⟨"ct", 1088⟩ 32) σ2 = σ3 at c3 ⊢
  have k3 : ∀ a, a ≠ "WctX" → σ3.arr a = σ2.arr a := c3.2.2.2
  have vCM : bytesOf σ3 "WctM" 0 1088 = ct.slice 0 1088 := by
    rw [bytesOf_of_arr (k3 _ (by decide)), c2.1, bytesOf_of_arr fC0]
    exact bytesOf_sub0 bC 0 1088 (by decide)
  have vCX : bytesOf σ3 "WctX" 0 32 = ct.slice 1088 32 := by
    rw [c3.1, bytesOf_of_arr ((k2 _ (by decide)).trans fC0)]
    exact bytesOf_sub0 bC 1088 32 (by decide)
  -- 4: ss_M := ML-KEM-768.Decaps_internal(sk_M, ct_M), with `Â` from the prepared key
  have fD : σ3.arr "WdkM" = σ1.arr "WdkM" := ((k3 _ (by decide)).trans (k2 _ (by decide))).trans fD0
  have fE : σ3.arr "WekM" = σ1.arr "WekM" := ((k3 _ (by decide)).trans (k2 _ (by decide))).trans fE0
  have fA : σ3.arr ("Md" ++ "E" ++ "A") = σp.arr ("Md" ++ "E" ++ "A") :=
    ((k3 _ (by decide)).trans (k2 _ (by decide))).trans fA0
  have h4 := run_deAS σ3 (isBytes_of_arr fD h1.2.2.2.1) (isBytes_of_arr fE h1.2.2.1)
    (isBytes_of_arr (k3 _ (by decide)) c2.2.1)
    (by rw [bytesOf_of_arr fE, bytesOf_of_arr fD, h1.1, h1.2.1]; exact lay.1.symm)
    (fun i hi j hj => by
      rw [KPKE.polyOf_of_arr fA, bytesOf_of_arr fE]
      exact ⟨(G i hi j hj).1, KPKE.isCoeffs_of_arr fA (G i hi j hj).2⟩)
  rw [bytesOf_of_arr fD, h1.2.1, vCM] at h4
  have k4 : ∀ a, a ∉ deAS.wa → (run deAS σ3).arr a = σ3.arr a :=
    fun a h => run_arr_of_not_mem _ a h σ3
  generalize run deAS σ3 = σ4 at h4 k4 ⊢
  -- 5: ss_X := X25519(sk_X, ct_X)
  have fSk : σ4.arr "WskX" = σ1.arr "WskX" := by
    rw [k4 _ (by decide +kernel), k3 _ (by decide), k2 _ (by decide), fS0]
  have fCx : σ4.arr "WctX" = σ3.arr "WctX" := k4 _ (by decide +kernel)
  have h5 := X25519Proof.run_x25519 "Xd_" "WskX" "WctX" "WssX" (by names_ok) σ4
    (isBytes_of_arr fSk h1.2.2.2.2.2.1) (isBytes_of_arr fCx c3.2.1)
  rw [bytesOf_of_arr fSk, bytesOf_of_arr fCx, h1.2.2.2.2.1, vCX] at h5
  have k5 : ∀ a, a ≠ "WssX" → a ≠ "Xd_" ++ "ks" →
      (run (KemImpl.X25519.x25519 "Xd_" "WskX" "WctX" "WssX") σ4).arr a = σ4.arr a := h5.2.2.1
  generalize run (KemImpl.X25519.x25519 "Xd_" "WskX" "WctX" "WssX") σ4 = σ5 at h5 k5 ⊢
  -- 6: ss := Combiner(ss_M, ss_X, ct_X, pk_X)
  have gM : σ5.arr "WssM" = σ4.arr "WssM" := k5 _ (by decide) (by decide)
  have gCx : σ5.arr "WctX" = σ3.arr "WctX" := (k5 _ (by decide) (by decide)).trans fCx
  have gPk : σ5.arr "WpkXs" = σ1.arr "WpkXs" := by
    rw [k5 _ (by decide) (by decide), k4 _ (by decide +kernel), k3 _ (by decide), k2 _ (by decide),
      fP0]
  have h6 := run_combinerS "WssM" "WssX" "WctX" "WpkXs" "ss" (by names_ok) σ5
    (isBytes_of_arr gM h4.2) h5.2.1 (isBytes_of_arr gCx c3.2.1)
    (isBytes_of_arr gPk h1.2.2.2.2.2.2.2)
  generalize run (KemImpl.XWing.combinerS "WssM" "WssX" "WctX" "WpkXs" "ss") σ5 = σ6 at h6 ⊢
  rw [progOutput_eq, h6.1, bytesOf_of_arr gM, bytesOf_of_arr gCx, bytesOf_of_arr gPk, h4.1, h5.1,
    vCX, h1.2.2.2.2.2.2.1]
  rfl

end KemImpl.Correct.XWingProof

/-! ## Refinement -/

namespace KemImpl.Correct
open KemImpl.MLKEM (sampleBlocks sampleFuel)
open KemSpec.MLKEM (mlkem512 mlkem768 mlkem1024)

/-- ML-KEM-512, -768 and -1024 with a prepared key agree with the current programs
(`progMLKEM`) on the current domain. -/
theorem mlkem_prepared_refines_prog (p : KemSpec.MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    KemSpec.RefinesOn (KemSpec.MLKEM.sizes p) (KemSpec.MLKEM.domain p (sampleBlocks + sampleFuel))
      (progMLKEMPrepared p) (progMLKEM p) where
  keyGen _ _ _ := rfl
  encaps _ _ _ _ _ := rfl
  decaps dk c hdk hc hd :=
    have hE := KPKE.genOK "ME" p (KPKE.paramsOK_of p hp) (by (repeat' constructor) <;> decide +kernel)
    (KPKE.mlkem_decaps_prepared p hp hE dk c hdk hc hd).trans
      (KPKE.mlkem_decaps p hp hE dk c hdk hc hd).symm

/-- ML-KEM-512, -768 and -1024 with a prepared key refine FIPS 203's `KeyGen_internal`,
`Encaps_internal` and `Decaps_internal` on the domain of `mlkem_refines`. -/
theorem mlkem_prepared_refines (p : KemSpec.MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    KemSpec.RefinesOn (KemSpec.MLKEM.sizes p) (KemSpec.MLKEM.domain p (sampleBlocks + sampleFuel))
      (progMLKEMPrepared p) (KemSpec.MLKEM.det p) :=
  (mlkem_prepared_refines_prog p hp).trans (mlkem_refines p hp)

/-- X-Wing with a prepared key agrees with the current programs (`progXWing`) on the current
domain. -/
theorem xwing_prepared_refines_prog :
    KemSpec.RefinesOn KemSpec.XWing.sizes (KemSpec.XWing.domain (sampleBlocks + sampleFuel))
      progXWingPrepared progXWing where
  keyGen _ _ _ := rfl
  encaps _ _ _ _ _ := rfl
  decaps sk ct hs hc hd :=
    (XWingProof.xwing_decaps_prepared KPKE.keyGenC sk ct hs hc hd).trans
      (XWingProof.xwing_decaps KPKE.keyGenC KPKE.decapsC sk ct hs hc hd).symm

/-- X-Wing with a prepared key refines draft-06's X-Wing on the domain of `xwing_refines`. -/
theorem xwing_prepared_refines :
    KemSpec.RefinesOn KemSpec.XWing.sizes (KemSpec.XWing.domain (sampleBlocks + sampleFuel))
      progXWingPrepared KemSpec.XWing.det :=
  xwing_prepared_refines_prog.trans xwing_refines

end KemImpl.Correct
