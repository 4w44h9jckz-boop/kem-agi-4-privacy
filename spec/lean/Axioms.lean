/-
Axioms.lean -- which axioms the specification's theorems rest on.
Run with `lake build && lake env lean Axioms.lean`. Each line should list only
Lean's standard axioms (propext, Classical.choice, Quot.sound) or none.
-/
import PQSAP
import Lists

#print axioms PQSAP.scan_correct
#print axioms PQSAP.spend_correct
#print axioms PQSAP.hybrid_correct
#print axioms PQSAP.agile_scan_correct
#print axioms PQSAP.pool_receive_correct
-- The instances the demonstration uses.
#print axioms PQSAP.toyA_correct
#print axioms PQSAP.toyB_correct
#print axioms PQSAP.toyAB_correct
#print axioms PQSAP.toyC_correct
#print axioms PQSAP.suites_correct
#print axioms PQSAP.toyAeadNat_correct
#print axioms PQSAP.toyAeadInt_correct
-- The ERC's lists (Lists.lean).
#print axioms PQSAP.ercSpending_separated
#print axioms PQSAP.chooseSuite_accepts
#print axioms PQSAP.chooseSpend_accepts
#print axioms PQSAP.pay_eq
#print axioms PQSAP.pay_not_denied
#print axioms PQSAP.no_payment_if_all_denied
#print axioms PQSAP.no_payment_if_all_spends_denied
#print axioms PQSAP.findSome_spec
#print axioms PQSAP.findSome_head
#print axioms PQSAP.pay_found
#print axioms PQSAP.pay_found_under_chosen
#print axioms PQSAP.pay_noninterference
#print axioms PQSAP.scan_noninterference
#print axioms PQSAP.scan_other_keys
#print axioms PQSAP.pause
#print axioms PQSAP.pause_resumes
#print axioms PQSAP.payCommitted_matches
#print axioms PQSAP.payCommitted_none_of_mismatch
#print axioms PQSAP.pay_found_committed
#print axioms PQSAP.pause_committed
#print axioms PQSAP.toySpending_separated
#print axioms PQSAP.toy_pay_found
#print axioms PQSAP.toy_pay_found_under_chosen
