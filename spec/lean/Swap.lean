/-
Swap.lean -- the fourth toy suite, `.c`, through the ERC's lists.

The suite was swapped in by one commit that adds, in PQSAP.lean only, its KEM `toyC`, its
correctness proof `toyC_correct`, its constructor and one case in each of `suites.kem`,
`suites.derive` and `suites_correct`. Lists.lean was not changed. This file is the check:
the list-level theorems apply to `.c` as they stand, and the sender and the scanner run
with it. `python3 spec/check_spec.py --swap <commit>` records the commit's diff, runs this
file and checks the axioms of `toyC_correct` (Axioms.lean).

Run with `lake build && lake env lean Swap.lean`.
-/
import PQSAP
import Lists

open PQSAP

/-- The new suite's correctness is the only proof it brings. -/
example : (suites.kem .c).Correct := suites_correct .c

/-- Every payment to a receiver listing `.c` first is found and spendable, and found under
the spending scheme the sender chose: the theorems of Lists.lean, unchanged. -/
example := toy_pay_found [Suite.c, Suite.a]
example := toy_pay_found_under_chosen [Suite.c, Suite.a]

/-- The general theorems, for the toy family that now includes `.c`. -/
example := pay_found suites toySpending toyAeadNat toyNoteKey [Suite.c]
  (fun s _ => suites_correct s) toyAeadNat_correct
example := pay_noninterference suites toySpending toyAeadNat toyNoteKey

/-- A meta-address listing `.c` then `.a`, and spending schemes `0x01` then `0x02`. -/
def metaC : Meta suites toySpending :=
  { spends := [(.eoa, toySpend.pub 11), (.account, toySpend.pub 11)]
    suites := [⟨.c, (toyC.keygen 4).1⟩, ⟨.a, (toyA.keygen 5).1⟩] }

def receiverC : Receiver suites toySpending :=
  { keys := fun s => match s with
      | .c => [(toyC.keygen 4).2]
      | _ => []
    spends := [(.eoa, 11), (.account, 11)] }

/-- A payment under `.c` and the first listed spending scheme, with note 42. -/
def paymentC : Payment suites toySpending toyAeadNat :=
  payUnder suites toySpending toyAeadNat toyNoteKey .c (toyC.keygen 4).1 .eoa
    (toySpend.pub 11) 42 (6 : Nat)

-- Expected: the sender picks `.c`; one that denies `.c` picks `.a`.
#eval (chooseSuite suites toySpending (demoSender [] []) metaC.suites).map (·.1)
#eval (chooseSuite suites toySpending (demoSender [.c] []) metaC.suites).map (·.1)
-- Expected: the scanner finds the payment under 0x01, with its one-time key and note 42.
#eval (scanAll suites toySpending toyAeadNat toyNoteKey receiverC paymentC).map
  (fun f => (f.spend, f.key, f.note))
