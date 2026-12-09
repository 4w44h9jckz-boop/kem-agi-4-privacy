import KemImpl.Frodo

/-!
# Constant-time theorems for FrodoKEM

One theorem per program and parameter set, under the leakage model `LeakModel.std`. The
checker runs in the kernel (`decide +kernel`), so each theorem rests on Lean's three standard
axioms only.

Policies (`KemImpl.Frodo`; besides the names below, loop counters are public):
- decapsulation, `decapsPolicy`: public are the ciphertext `ct`, the public-key fields of the
  secret key (`pk = seedA || b`, `pkh`), and what is computed from them alone: `B'` and `C`
  unpacked, `b` unpacked, and for AES the matrix `A` with the AES tables, key schedule and state
  that generate it. Secret: `s`, `S^T`, and everything computed from them (`M`, `u'`, `seedSE'`,
  `k'`, `S'`, `E'`, `E''`, `B''`, `C'`, the comparison bits, `kHat`, `ss`); for SHAKE also `A`.
- encapsulation, `encapsPolicy`: public are `pk`, `b` unpacked, and for AES `A` and its
  generator. Secret: the randomness `u || salt` and everything computed from it; for SHAKE
  also `A`.
- key generation with SHAKE128 for `A`: only loop counters are public; `A`, computed from the
  secret `z`, stays secret.
- key generation with AES for `A`: `seedA = SHAKE(z, 128)` is declassified (16 bytes, one
  `declassify` per byte), and `A` and its generator are public. The theorem is `ct_sound`: two
  runs from low-equivalent states give equal traces, or traces that differ first at a
  declassified byte of `seedA`. Publishing `seedA` is harmless: it is the first 16 bytes of the
  public key the same call outputs.

None of the programs passes `check .mulVar`: the matrix products multiply secret entries.
-/

namespace KemImpl.Frodo
open CT KemSpec.Frodo

/-! ### FrodoKEM-640-SHAKE -/

def frodo640shake : Params := frodo640 false .shake

theorem frodo640shake_decaps_ct : ConstantTime .std (decapsPolicy frodo640shake) (decaps frodo640shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem frodo640shake_encaps_ct : ConstantTime .std (encapsPolicy frodo640shake) (encaps frodo640shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem frodo640shake_keygen_ct : ConstantTime .std (keyGenPolicy frodo640shake) (keyGen frodo640shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-! ### FrodoKEM-640-AES -/

def frodo640aes : Params := frodo640 false .aes

theorem frodo640aes_decaps_ct : ConstantTime .std (decapsPolicy frodo640aes) (decaps frodo640aes) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem frodo640aes_encaps_ct : ConstantTime .std (encapsPolicy frodo640aes) (encaps frodo640aes) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-- Declassifies `seedA` (see the module comment). -/
theorem frodo640aes_keygen_ct : ∀ σ₁ σ₂, LowEq (keyGenPolicy frodo640aes) σ₁ σ₂ →
    Related (keyGenPolicy frodo640aes) (exec .std (keyGen frodo640aes) σ₁) (exec .std (keyGen frodo640aes) σ₂) :=
  ct_sound .std (keyGenPolicy frodo640aes) _ (by decide +kernel)

/-! ### FrodoKEM-976-SHAKE -/

def frodo976shake : Params := frodo976 false .shake

theorem frodo976shake_decaps_ct : ConstantTime .std (decapsPolicy frodo976shake) (decaps frodo976shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem frodo976shake_encaps_ct : ConstantTime .std (encapsPolicy frodo976shake) (encaps frodo976shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem frodo976shake_keygen_ct : ConstantTime .std (keyGenPolicy frodo976shake) (keyGen frodo976shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-! ### FrodoKEM-976-AES -/

def frodo976aes : Params := frodo976 false .aes

theorem frodo976aes_decaps_ct : ConstantTime .std (decapsPolicy frodo976aes) (decaps frodo976aes) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem frodo976aes_encaps_ct : ConstantTime .std (encapsPolicy frodo976aes) (encaps frodo976aes) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-- Declassifies `seedA` (see the module comment). -/
theorem frodo976aes_keygen_ct : ∀ σ₁ σ₂, LowEq (keyGenPolicy frodo976aes) σ₁ σ₂ →
    Related (keyGenPolicy frodo976aes) (exec .std (keyGen frodo976aes) σ₁) (exec .std (keyGen frodo976aes) σ₂) :=
  ct_sound .std (keyGenPolicy frodo976aes) _ (by decide +kernel)

/-! ### FrodoKEM-1344-SHAKE -/

def frodo1344shake : Params := frodo1344 false .shake

theorem frodo1344shake_decaps_ct : ConstantTime .std (decapsPolicy frodo1344shake) (decaps frodo1344shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem frodo1344shake_encaps_ct : ConstantTime .std (encapsPolicy frodo1344shake) (encaps frodo1344shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem frodo1344shake_keygen_ct : ConstantTime .std (keyGenPolicy frodo1344shake) (keyGen frodo1344shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-! ### FrodoKEM-1344-AES -/

def frodo1344aes : Params := frodo1344 false .aes

theorem frodo1344aes_decaps_ct : ConstantTime .std (decapsPolicy frodo1344aes) (decaps frodo1344aes) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem frodo1344aes_encaps_ct : ConstantTime .std (encapsPolicy frodo1344aes) (encaps frodo1344aes) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-- Declassifies `seedA` (see the module comment). -/
theorem frodo1344aes_keygen_ct : ∀ σ₁ σ₂, LowEq (keyGenPolicy frodo1344aes) σ₁ σ₂ →
    Related (keyGenPolicy frodo1344aes) (exec .std (keyGen frodo1344aes) σ₁) (exec .std (keyGen frodo1344aes) σ₂) :=
  ct_sound .std (keyGenPolicy frodo1344aes) _ (by decide +kernel)

/-! ### eFrodoKEM-640-SHAKE -/

def efrodo640shake : Params := frodo640 true .shake

theorem efrodo640shake_decaps_ct : ConstantTime .std (decapsPolicy efrodo640shake) (decaps efrodo640shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem efrodo640shake_encaps_ct : ConstantTime .std (encapsPolicy efrodo640shake) (encaps efrodo640shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem efrodo640shake_keygen_ct : ConstantTime .std (keyGenPolicy efrodo640shake) (keyGen efrodo640shake) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-! ### eFrodoKEM-640-AES -/

def efrodo640aes : Params := frodo640 true .aes

theorem efrodo640aes_decaps_ct : ConstantTime .std (decapsPolicy efrodo640aes) (decaps efrodo640aes) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem efrodo640aes_encaps_ct : ConstantTime .std (encapsPolicy efrodo640aes) (encaps efrodo640aes) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-- Declassifies `seedA` (see the module comment). -/
theorem efrodo640aes_keygen_ct : ∀ σ₁ σ₂, LowEq (keyGenPolicy efrodo640aes) σ₁ σ₂ →
    Related (keyGenPolicy efrodo640aes) (exec .std (keyGen efrodo640aes) σ₁) (exec .std (keyGen efrodo640aes) σ₂) :=
  ct_sound .std (keyGenPolicy efrodo640aes) _ (by decide +kernel)

/-! ### The stricter leakage model

With a variable-time multiplier every program fails the checker. -/

example : check .mulVar (decapsPolicy frodo640shake) (decaps frodo640shake) = false := by decide +kernel

end KemImpl.Frodo
