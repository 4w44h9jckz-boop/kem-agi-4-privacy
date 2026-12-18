import X86
import CT.Lang

/-!
# The model builds with spec/kem's toolchain

`X86` is x86lean's model library at the commit `model.lock.json` pins, patched for Lean v4.36.0
(`v4.36.patch`); `CT.Lang` is spec/kem's IR. This module only checks that both build together.
-/
