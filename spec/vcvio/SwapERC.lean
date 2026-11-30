/-
SwapERC.lean -- the toy suite `.c`, swapped into the family of `ERCSuite`s by one commit that adds,
in Privacy/Toy.lean only, its constructor, its `ERCSuite` value and its derivation. This file is the
check: the list-level theorems on `ERCSuite` families apply to `.c` as they stand.
`python3 spec/check_spec.py --erc-swap <commit>` records the commit's diff and runs this file.

Run with `lake build && lake env lean SwapERC.lean` in spec/vcvio.
-/
import Privacy

open PQSAP

/-- The new suite's correctness and its perfect correctness as a VCVio KEM. -/
example : (toyERC .c).kem.Correct := (toyERC .c).correct
example := @ERCSuite.perfectlyCorrect (toyERC .c) (inferInstanceAs (DecidableEq (ZMod 11)))

/-- Every payment to a receiver listing `.c` first is found and spendable, under the spending
scheme the sender chose. -/
example := toy_erc_pay_found [ToySuite.c, ToySuite.a]
example := toy_erc_pay_found_under_chosen [ToySuite.c, ToySuite.a]
example := toy_erc_pay_noninterference
