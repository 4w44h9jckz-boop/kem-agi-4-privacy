import KemImpl.McEliece.GF
import KemImpl.McEliece.Decap

/-!
# Classic McEliece in the constant-time language: theorems

Decapsulation leaks nothing beyond the ciphertext (and the lengths, which are part of the
program): `check` passes with the policy `decapPolicy` (public: the ciphertext and the loop
counters) and the program has no `declassify`.
-/

namespace KemImpl.McEliece
open CT KemSpec.McEliece

theorem mceliece348864_decaps_ct : ConstantTime .std decapPolicy (decap mceliece348864) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem mceliece348864f_decaps_ct : ConstantTime .std decapPolicy (decap mceliece348864f) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem mceliece460896_decaps_ct : ConstantTime .std decapPolicy (decap mceliece460896) :=
  .of_check (by decide +kernel) (by decide +kernel)

end KemImpl.McEliece
