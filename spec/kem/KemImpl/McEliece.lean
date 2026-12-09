import KemImpl.McEliece.GF
import KemImpl.McEliece.Decap
import KemImpl.McEliece.Encap
import KemImpl.McEliece.KeyGen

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

/-! Encapsulation declassifies the success bit of each FixedWeight attempt (see
`KemImpl.McEliece.Encap`), so its theorem is `ct_sound`'s: from states that agree on the public
key, the traces are equal or differ first at a published success bit. -/

theorem mceliece348864_encaps_ct (σ₁ σ₂ : State) (h : LowEq encapPolicy σ₁ σ₂) :
    Related encapPolicy (exec .std (encap mceliece348864) σ₁) (exec .std (encap mceliece348864) σ₂) :=
  ct_sound .std encapPolicy _ (by decide +kernel) σ₁ σ₂ h

theorem mceliece348864f_encaps_ct (σ₁ σ₂ : State) (h : LowEq encapPolicy σ₁ σ₂) :
    Related encapPolicy (exec .std (encap mceliece348864f) σ₁) (exec .std (encap mceliece348864f) σ₂) :=
  ct_sound .std encapPolicy _ (by decide +kernel) σ₁ σ₂ h

theorem mceliece460896_encaps_ct (σ₁ σ₂ : State) (h : LowEq encapPolicy σ₁ σ₂) :
    Related encapPolicy (exec .std (encap mceliece460896) σ₁) (exec .std (encap mceliece460896) σ₂) :=
  ct_sound .std encapPolicy _ (by decide +kernel) σ₁ σ₂ h

/-! Key generation declassifies the success bit of each attempt (see `KemImpl.McEliece.KeyGen`);
nothing else of the seed reaches the trace. -/

theorem mceliece348864_keygen_ct (σ₁ σ₂ : State) (h : LowEq keyGenPolicy σ₁ σ₂) :
    Related keyGenPolicy (exec .std (keyGen mceliece348864) σ₁) (exec .std (keyGen mceliece348864) σ₂) :=
  ct_sound .std keyGenPolicy _ (by decide +kernel) σ₁ σ₂ h

theorem mceliece348864f_keygen_ct (σ₁ σ₂ : State) (h : LowEq keyGenPolicy σ₁ σ₂) :
    Related keyGenPolicy (exec .std (keyGen mceliece348864f) σ₁) (exec .std (keyGen mceliece348864f) σ₂) :=
  ct_sound .std keyGenPolicy _ (by decide +kernel) σ₁ σ₂ h

theorem mceliece460896_keygen_ct (σ₁ σ₂ : State) (h : LowEq keyGenPolicy σ₁ σ₂) :
    Related keyGenPolicy (exec .std (keyGen mceliece460896) σ₁) (exec .std (keyGen mceliece460896) σ₂) :=
  ct_sound .std keyGenPolicy _ (by decide +kernel) σ₁ σ₂ h

end KemImpl.McEliece
