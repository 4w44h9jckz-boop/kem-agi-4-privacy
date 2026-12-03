/-
Axioms.lean -- which axioms the privacy layer's theorems and suite values rest on.
Run with `lake build && lake env lean Axioms.lean` in spec/vcvio. Each line should list only
Lean's standard axioms (propext, Classical.choice, Quot.sound) or none.
-/
import Privacy

-- The bridge to VCVio and the suite type (Privacy/Suite.lean).
#print axioms PQSAP.KEM.toScheme_correctnessExperiment
#print axioms PQSAP.KEM.toScheme_perfectlyCorrect
#print axioms PQSAP.SecModel.standard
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
#print axioms PQSAP.hybridFn_correct
#print axioms PQSAP.fn_keygen
#print axioms PQSAP.fn_encaps
#print axioms PQSAP.fn_decaps
#print axioms PQSAP.mlkem1024Suite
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
-- X-Wing's X25519 side, in the random oracle model (Privacy/XWingROM.lean).
#print axioms PQSAP.XWingROM.xwingRO
#print axioms PQSAP.XWingROM.strongDHExp
#print axioms PQSAP.XWingROM.strongDHAdvantage
#print axioms PQSAP.XWingROM.preHit
#print axioms PQSAP.XWingROM.flagR
#print axioms PQSAP.XWingROM.redSDH
#print axioms PQSAP.XWingROM.redC2PRIrom
#print axioms PQSAP.XWingROM.advantage_eq
#print axioms PQSAP.XWingROM.hop
#print axioms PQSAP.XWingROM.mid_le_flag
#print axioms PQSAP.XWingROM.flag_pre_eq
#print axioms PQSAP.XWingROM.flag_inv
#print axioms PQSAP.XWingROM.rec_inv
#print axioms PQSAP.XWingROM.flag_dec_le
#print axioms PQSAP.XWingROM.merge_ro_P
#print axioms PQSAP.XWingROM.merge_ro_T
#print axioms PQSAP.XWingROM.simulateQ_lookup
#print axioms PQSAP.XWingROM.pre_proj
#print axioms PQSAP.XWingROM.post_proj
#print axioms PQSAP.XWingROM.pre_sim
#print axioms PQSAP.XWingROM.post_sim
#print axioms PQSAP.XWingROM.flag_ro_le
#print axioms PQSAP.XWingROM.xwing_indcca_of_x25519
#print axioms PQSAP.XWingROM.counted
#print axioms PQSAP.XWingROM.pre_step
#print axioms PQSAP.XWingROM.pre_keys
#print axioms PQSAP.XWingROM.hit_le
#print axioms PQSAP.XWingROM.preHit_le
#print axioms PQSAP.XWingROM.xwing_indcca_of_x25519_bound
-- X-Wing's ML-KEM side, in the random oracle model (Privacy/XWingMLKEM.lean).
#print axioms PQSAP.XWingROM.k1Spec
#print axioms PQSAP.XWingROM.onDec
#print axioms PQSAP.XWingROM.mlPre
#print axioms PQSAP.XWingROM.mlPost
#print axioms PQSAP.XWingROM.redMLKEM
#print axioms PQSAP.XWingROM.postK
#print axioms PQSAP.XWingROM.mlPre_compose
#print axioms PQSAP.XWingROM.mlPost_compose
#print axioms PQSAP.XWingROM.postK_real
#print axioms PQSAP.XWingROM.mlExp
#print axioms PQSAP.XWingROM.redPre_run
#print axioms PQSAP.XWingROM.redPost_run
#print axioms PQSAP.XWingROM.indccaExp_ml
#print axioms PQSAP.XWingROM.mlExp_true
#print axioms PQSAP.XWingROM.ml_real
#print axioms PQSAP.XWingROM.seedEnc
#print axioms PQSAP.XWingROM.hsPre
#print axioms PQSAP.XWingROM.hsPost
#print axioms PQSAP.XWingROM.hsGame
#print axioms PQSAP.XWingROM.hsPre_real
#print axioms PQSAP.XWingROM.hsPost_real
#print axioms PQSAP.XWingROM.real_liftM
#print axioms PQSAP.XWingROM.hs_run
#print axioms PQSAP.XWingROM.mlExp_false
#print axioms PQSAP.XWingROM.mlHit
#print axioms PQSAP.XWingROM.ml_rand_eq
#print axioms PQSAP.XWingROM.pubQ
#print axioms PQSAP.XWingROM.hsPre_step
#print axioms PQSAP.XWingROM.hsPost_step
#print axioms PQSAP.XWingROM.hsGame_bound
#print axioms PQSAP.XWingROM.derivQ
#print axioms PQSAP.XWingROM.ideal_none
#print axioms PQSAP.XWingROM.hsPre_noDeriv
#print axioms PQSAP.XWingROM.hsPost_noDeriv
#print axioms PQSAP.XWingROM.isQueryBoundP_false
#print axioms PQSAP.XWingROM.hs_ideal
#print axioms PQSAP.XWingROM.ml_rand_le
#print axioms PQSAP.XWingROM.pr_le_add_boolDist
#print axioms PQSAP.XWingROM.xwing_indcca_of_mlkem
#print axioms PQSAP.XWingROM.mlHit_le
#print axioms PQSAP.XWingROM.xwing_indcca_of_mlkem_bound
-- X-Wing's suite, its IND-CCA proved in the random oracle model (Privacy/XWingSuite.lean).
#print axioms PQSAP.min_add_le_add_max
#print axioms PQSAP.xwingModel
#print axioms PQSAP.xwingSuite
#print axioms PQSAP.xwingSuite_ind_bound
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
-- Key-revealing ANO-CCA in the random oracle model (Privacy/AnoROM.lean).
#print axioms PQSAP.AnoROM.evalDist_ro_dummy
#print axioms PQSAP.AnoROM.boolBias_coin
#print axioms PQSAP.AnoROM.anoExpR
#print axioms PQSAP.AnoROM.wanoAdvantageR
#print axioms PQSAP.AnoROM.ind_advantage_eqR
#print axioms PQSAP.AnoROM.ano_advantage_eqR
#print axioms PQSAP.AnoROM.redANOR
#print axioms PQSAP.AnoROM.anoPre_composeR
#print axioms PQSAP.AnoROM.anoPost_composeR
#print axioms PQSAP.AnoROM.hopR
#print axioms PQSAP.AnoROM.ano_of_ind_wanoR
-- X-Wing's ANO-CCA in the random oracle model (Privacy/XWingANO.lean).
#print axioms PQSAP.openExp
#print axioms PQSAP.openAnoAdvantage
#print axioms PQSAP.XWingROM.anoR
#print axioms PQSAP.XWingROM.anoR_pre
#print axioms PQSAP.XWingROM.anoR_post
#print axioms PQSAP.XWingROM.c_run
#print axioms PQSAP.XWingROM.redOpen
#print axioms PQSAP.XWingROM.open_eq
#print axioms PQSAP.XWingROM.rom_run
#print axioms PQSAP.XWingROM.rom_eq
#print axioms PQSAP.XWingROM.wano_eq
#print axioms PQSAP.XWingROM.keygen_lift
#print axioms PQSAP.XWingROM.xwing_anocca
-- X-Wing's suite, its ANO-CCA field (Privacy/XWingSuite.lean).
#print axioms PQSAP.xwing_ind_cca
#print axioms PQSAP.xwing_ano_cca
-- The unlinkability game (Privacy/Unlinkability.lean).
#print axioms PQSAP.unlinkGame
#print axioms PQSAP.UnlinkabilityBound
-- The toy family (Privacy/Toy.lean).
#print axioms PQSAP.toyERC
#print axioms PQSAP.toy_erc_pay_found
#print axioms PQSAP.toy_erc_pay_found_under_chosen
#print axioms PQSAP.toy_erc_pay_noninterference
