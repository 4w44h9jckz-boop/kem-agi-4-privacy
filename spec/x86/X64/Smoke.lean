import X86
import Isa.Run
import CT.Lang

/-!
# The models build with spec/kem's toolchain

`X86` is x86lean's model library at the commit `model.lock.json` pins, patched for Lean v4.36.0
(`v4.36.patch`). `Isa.Run` is the machine of note 000015's model at the commit `isa.lock.json`
pins, which builds unchanged with v4.36.0. `CT.Lang` is spec/kem's IR. This module only checks
that the three build together.
-/
