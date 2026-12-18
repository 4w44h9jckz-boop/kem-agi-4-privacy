import Arm64

/-!
# The model decodes the instructions the emitter will use

Each word below is what `llvm-mc -triple=aarch64` (LLVM 18) assembles for the instruction in
its comment. The kernel checks that the model's trusted decoder accepts each one.
-/

namespace A64.Smoke

open Arm64

def words : List (BitVec 32) := [
  0x8b020020#32,  -- add   x0, x1, x2
  0xcb020020#32,  -- sub   x0, x1, x2
  0x9b027c20#32,  -- mul   x0, x1, x2
  0x9bc27c20#32,  -- umulh x0, x1, x2
  0x8a020020#32,  -- and   x0, x1, x2
  0xaa020020#32,  -- orr   x0, x1, x2
  0xca020020#32,  -- eor   x0, x1, x2
  0x9ac22020#32,  -- lsl   x0, x1, x2
  0x9ac22420#32,  -- lsr   x0, x1, x2
  0x9ac22820#32,  -- asr   x0, x1, x2
  0x9ac20820#32,  -- udiv  x0, x1, x2
  0x9b028460#32,  -- msub  x0, x3, x2, x1
  0xaa2103e0#32,  -- mvn   x0, x1
  0xcb0103e0#32,  -- neg   x0, x1
  0xf8627820#32,  -- ldr   x0, [x1, x2, lsl #3]
  0xf8227820#32,  -- str   x0, [x1, x2, lsl #3]
  0xb5ffffc0#32,  -- cbnz  x0, #-8
  0xd65f03c0#32]  -- ret

theorem decodes : words.all (fun w => (decode w).isSome) = true := by decide +kernel

end A64.Smoke
