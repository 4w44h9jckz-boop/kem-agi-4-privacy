/-
Axioms.lean -- which axioms the privacy layer's theorems and suite values rest on.
Run with `lake build && lake env lean Axioms.lean` in spec/vcvio. Each line should list only
Lean's standard axioms (propext, Classical.choice, Quot.sound) or none.
-/
import Privacy

-- The bridge to VCVio and the suite type (Privacy/Suite.lean).
#print axioms PQSAP.KEM.toScheme_correctnessExperiment
#print axioms PQSAP.KEM.toScheme_perfectlyCorrect
#print axioms PQSAP.ERCSuite.perfectlyCorrect
#print axioms PQSAP.ERCSuite.ofCited
#print axioms PQSAP.erc_pay_found
#print axioms PQSAP.erc_pay_found_under_chosen
-- X-Wing (Privacy/XWing.lean).
#print axioms PQSAP.dhKEM_correct
#print axioms PQSAP.dhKEM_ciphertext_eq
#print axioms PQSAP.dhKEM_ciphertext_indep
#print axioms PQSAP.dhKEM_ano_experiment_ciphertextOnly
#print axioms PQSAP.hybridRO
#print axioms PQSAP.mlkem1024Suite
#print axioms PQSAP.xwingSuite
-- The hybrid's IND-CCA from its first half (Privacy/HybridINDCCA.lean).
#print axioms PQSAP.indcca_advantage_eq
#print axioms PQSAP.indccaExp_true
#print axioms PQSAP.prfExp_true
#print axioms PQSAP.redPre_compose
#print axioms PQSAP.redPost_compose
#print axioms PQSAP.hybPost_eq
#print axioms PQSAP.prfPost_compose
#print axioms PQSAP.hop_real
#print axioms PQSAP.hop_prf_real
#print axioms PQSAP.hop_prf_rand
#print axioms PQSAP.hop_rand
#print axioms PQSAP.hybrid_indcca_of_first
-- The hybrid's IND-CCA from its second half and the first half's C2PRI
-- (Privacy/HybridINDCCASecond.lean).
#print axioms PQSAP.run'_simulateQ_of_fst
#print axioms PQSAP.reorder_keys
#print axioms PQSAP.redPreSecond_compose
#print axioms PQSAP.redPostSecond_compose
#print axioms PQSAP.hybPostSecond_eq
#print axioms PQSAP.postBad_real
#print axioms PQSAP.prfPostSecond_compose
#print axioms PQSAP.flagImpl_fst
#print axioms PQSAP.flagImpl_agree
#print axioms PQSAP.flagImpl_mono
#print axioms PQSAP.flagImpl_inv
#print axioms PQSAP.hopSecond_real
#print axioms PQSAP.hopSecond_prf_real
#print axioms PQSAP.hopSecond_rand
#print axioms PQSAP.prfExp_false_eq_flagGame
#print axioms PQSAP.indccaExp_false_eq_flagGame
#print axioms PQSAP.flagGame_agree
#print axioms PQSAP.flagGame_bad_eq
#print axioms PQSAP.flagGame_bad_le
#print axioms PQSAP.prf_false_boolDist_le
#print axioms PQSAP.hybrid_indcca_of_second
-- Key-revealing ANO-CCA from IND-CCA and ciphertext-only anonymity (Privacy/HybridANOCCA.lean).
#print axioms PQSAP.ano_advantage_eq
#print axioms PQSAP.anoExp_true
#print axioms PQSAP.anoPre_compose
#print axioms PQSAP.anoPost_compose
#print axioms PQSAP.redANO_pre_bind
#print axioms PQSAP.hopANO_real
#print axioms PQSAP.hopANO_rand
#print axioms PQSAP.ano_of_ind_wano
#print axioms PQSAP.hybrid_anocca_of_first
-- The unlinkability game (Privacy/Unlinkability.lean).
#print axioms PQSAP.unlinkGame
#print axioms PQSAP.UnlinkabilityBound
-- The toy family (Privacy/Toy.lean).
#print axioms PQSAP.toyERC
#print axioms PQSAP.toy_erc_pay_found
#print axioms PQSAP.toy_erc_pay_found_under_chosen
#print axioms PQSAP.toy_erc_pay_noninterference
