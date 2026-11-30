/-
Axioms.lean -- which axioms the specification's theorems rest on.
Run with `lake build && lake env lean Axioms.lean`. Each line should list only
Lean's standard axioms (propext, Classical.choice, Quot.sound) or none.
-/
import PQSAP

#print axioms PQSAP.scan_correct
#print axioms PQSAP.spend_correct
#print axioms PQSAP.hybrid_correct
#print axioms PQSAP.agile_scan_correct
#print axioms PQSAP.pool_receive_correct
-- The instances the demonstration uses.
#print axioms PQSAP.toyA_correct
#print axioms PQSAP.toyB_correct
#print axioms PQSAP.toyAB_correct
#print axioms PQSAP.suites_correct
#print axioms PQSAP.toyAeadNat_correct
#print axioms PQSAP.toyAeadInt_correct
