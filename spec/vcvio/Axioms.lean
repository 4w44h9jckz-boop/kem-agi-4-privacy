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
-- The unlinkability game (Privacy/Unlinkability.lean).
#print axioms PQSAP.unlinkGame
#print axioms PQSAP.UnlinkabilityBound
-- The toy family (Privacy/Toy.lean).
#print axioms PQSAP.toyERC
#print axioms PQSAP.toy_erc_pay_found
#print axioms PQSAP.toy_erc_pay_found_under_chosen
#print axioms PQSAP.toy_erc_pay_noninterference
