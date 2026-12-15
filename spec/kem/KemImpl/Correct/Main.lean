import KemImpl.Correct.MLKEMRefine
import KemImpl.Correct.GenMatrix
import KemImpl.Correct.XWingRun

/-!
# Without the `GenMatrixOK` hypotheses, and X-Wing's ML-KEM-768 contracts

`genMatrixOK` (`KemImpl.Correct.GenMatrix`) discharges the matrix sampler's contract, so
`mlkem_refines` holds for the three parameter sets outright. `keyGenC`, `encapsC` and `decapsC`
are X-Wing's contracts `KeyGenC`, `EncapsC`, `DecapsC` (`KemImpl.Correct.XWingRun`), instances
of `run_keyGenS`, `run_encapsS` and `run_decapsS`, and `xwing_refines` follows. The two
headline theorems are `KemImpl.Correct.mlkem_refines` and `KemImpl.Correct.xwing_refines`.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc cst keyGenS encapsS decapsS sampleBlocks sampleFuel)
open KemImpl.Correct (bytesOf IsBytes Loc.base GenMatrixOK GenMatrixNames genMatrixOK progMLKEM
  progXWing)

theorem genOK (pfx : String) (p : Params) (hp : ParamsOK p) (hn : GenMatrixNames (pfx ++ "a") (pfx ++ "A")) :
    GenMatrixOK (pfx ++ "a") p.k (pfx ++ "A") :=
  genMatrixOK _ _ _ ⟨hp.k1, hp.k4⟩ hn

/-! ## X-Wing's ML-KEM-768 runs -/

theorem keyGenNames_Mk :
    KeyGenNames mlkem768 "Mk" ⟨"Wexp", 0⟩ ⟨"Wexp", 32⟩ ⟨"WekM", 0⟩ ⟨"WdkM", 0⟩ := by
  (repeat' constructor) <;> decide +kernel

theorem encapsNames_Me : EncapsNames mlkem768 "Me" ⟨"pk", 0⟩ ⟨"eseed", 0⟩ ⟨"ct", 0⟩ ⟨"WssM", 0⟩ := by
  (repeat' constructor) <;> decide +kernel

theorem decapsNames_Md : DecapsNames mlkem768 "Md" ⟨"WdkM", 0⟩ ⟨"WekM", 0⟩
    ⟨"WdkM", cst (768 * 3 + 32)⟩ ⟨"WdkM", cst (768 * 3 + 64)⟩ "WctM" "WssM" := by
  (repeat' constructor) <;> decide +kernel

theorem keyGenC : XWingProof.KeyGenC := by
  intro σ hb hd
  have hG : GenMatrixOK ("Mk" ++ "K" ++ "a") mlkem768.k ("Mk" ++ "K" ++ "A") :=
    genOK ("Mk" ++ "K") mlkem768 paramsOK_768 (by (repeat' constructor) <;> decide +kernel)
  have x : (bytesOf σ "Wexp" 0 64).extract 0 32 = bytesOf σ "Wexp" 0 32 :=
    bytesOf_extract' _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  unfold keyGenRho at hd
  rw [x] at hd
  exact run_keyGenS mlkem768 paramsOK_768 "Mk" ⟨"Wexp", 0⟩ ⟨"Wexp", 32⟩ ⟨"WekM", 0⟩ ⟨"WdkM", 0⟩
    keyGenNames_Mk hG σ (by rw [base_zero]; decide) (show 32 + 32 < 2 ^ 50 by decide)
    (by rw [base_zero]; decide) (by rw [base_zero]; decide) (isBytes_sub0' hb 0 32 (by decide))
    (isBytes_sub0' hb 32 32 (by decide)) hd

theorem encapsC : XWingProof.EncapsC := by
  intro σ hpk he hd
  have hG : GenMatrixOK ("Me" ++ "E" ++ "a") mlkem768.k ("Me" ++ "E" ++ "A") :=
    genOK ("Me" ++ "E") mlkem768 paramsOK_768 (by (repeat' constructor) <;> decide +kernel)
  have x : (bytesOf σ "pk" 0 1184).extract 1152 1184 = bytesOf σ "pk" 1152 32 :=
    bytesOf_extract' _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  rw [x] at hd
  exact run_encapsS mlkem768 paramsOK_768 "Me" ⟨"pk", 0⟩ ⟨"eseed", 0⟩ ⟨"ct", 0⟩ ⟨"WssM", 0⟩
    encapsNames_Me hG σ (by rw [base_zero]; decide) (by rw [base_zero]; decide)
    (by rw [base_zero]; decide) (by rw [base_zero]; decide) hpk he hd

theorem decapsC : XWingProof.DecapsC := by
  intro σ hdk hek hct hE hd
  have hG : GenMatrixOK ("Md" ++ "E" ++ "a") mlkem768.k ("Md" ++ "E" ++ "A") :=
    genOK ("Md" ++ "E") mlkem768 paramsOK_768 (by (repeat' constructor) <;> decide +kernel)
  have x : (bytesOf σ "WekM" 0 1184).extract 1152 1184 = bytesOf σ "WekM" 1152 32 :=
    bytesOf_extract' _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  rw [x] at hd
  have e1 : (bytesOf σ "WdkM" 0 2400).extract 0 1152 = bytesOf σ "WdkM" 0 1152 :=
    bytesOf_extract' _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  have e3 : (bytesOf σ "WdkM" 0 2400).extract 2336 2368 = bytesOf σ "WdkM" 2336 32 :=
    bytesOf_extract' _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  have e4 : (bytesOf σ "WdkM" 0 2400).extract 2368 2400 = bytesOf σ "WdkM" 2368 32 :=
    bytesOf_extract' _ _ _ _ _ _ _ _ (by decide) (by decide) rfl rfl
  exact run_decapsS mlkem768 paramsOK_768 "Md" ⟨"WdkM", 0⟩ ⟨"WekM", 0⟩
    ⟨"WdkM", cst (768 * 3 + 32)⟩ ⟨"WdkM", cst (768 * 3 + 64)⟩ "WctM" "WssM" decapsNames_Md hG σ
    (by rw [base_zero]; decide) (by rw [base_zero]; decide)
    (by rw [base_cst _ _ _ (by decide)]; decide) (by rw [base_cst _ _ _ (by decide)]; decide)
    (isBytes_sub0' hdk 0 1152 (by decide)) hek (isBytes_sub0' hdk 2336 32 (by decide))
    (isBytes_sub0' hdk 2368 32 (by decide)) hct hd (bytesOf σ "WdkM" 0 2400) e1 hE.symm e3 e4

end KemImpl.Correct.KPKE

namespace KemImpl.Correct
open KemImpl.MLKEM (sampleBlocks sampleFuel)
open KemSpec.MLKEM (mlkem512 mlkem768 mlkem1024)

/-- ML-KEM-512, -768 and -1024: the programs refine FIPS 203's `KeyGen_internal`,
`Encaps_internal` and `Decaps_internal` on the domain where SampleNTT finishes within
`sampleBlocks + sampleFuel` blocks. -/
theorem mlkem_refines (p : KemSpec.MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    KemSpec.RefinesOn (KemSpec.MLKEM.sizes p) (KemSpec.MLKEM.domain p (sampleBlocks + sampleFuel))
      (progMLKEM p) (KemSpec.MLKEM.det p) :=
  KPKE.mlkem_refines_of p hp (KPKE.genOK "MK" p (KPKE.paramsOK_of p hp) (by (repeat' constructor) <;> decide +kernel))
    (KPKE.genOK "ME" p (KPKE.paramsOK_of p hp) (by (repeat' constructor) <;> decide +kernel))

/-- X-Wing: the programs refine draft-06's `GenerateKeyPairDerand`, `EncapsulateDerand` and
`Decapsulate` on the same domain for the ML-KEM-768 half. -/
theorem xwing_refines :
    KemSpec.RefinesOn KemSpec.XWing.sizes (KemSpec.XWing.domain (sampleBlocks + sampleFuel)) progXWing
      KemSpec.XWing.det :=
  XWingProof.xwing_refines_of KPKE.keyGenC KPKE.encapsC KPKE.decapsC

end KemImpl.Correct
