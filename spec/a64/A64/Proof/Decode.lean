import A64.Encode

/-!
# The model's decoder inverts `enc`

`decode_enc` says that every word `enc` produces decodes, under the model's trusted decoder, to
the instruction it encodes. With it, the bytes of the emitted code fetch back as `compile`'s
instructions (`A64.Proof.Frame.WF.of_bytes`).
-/

namespace A64.Proof

open Arm64

theorem decode_enc {i : Instr} {w : BitVec 32} (h : enc i = some w) : decode w = some i := by
  sorry

end A64.Proof
