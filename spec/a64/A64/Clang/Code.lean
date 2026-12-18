import CT.EmitC
import CT.Lib
import A64.Emit
import Arm64.Trusted.ISA.Decode

/-!
# One function as clang compiles it (PLAN 13.6)

`cmov32` is the IR library's `cmovArr` as a function of its own: `r := c ? x : r` on 32 words,
the last step of ML-KEM decapsulation (`KemImpl.MLKEM`, step 10, where `c = 1 - eq`).
`source` is the C file: `EmitC.function` prints the program with the value barrier, after
`stdint.h` and the barrier's definition from `EmitC.prelude` (the function needs nothing else
from the prelude).

`words` is what clang 18.1.3 gives for `source` with `-O2 -ffreestanding
--target=aarch64-linux-gnu`: the 15 words of `.text`, as `clang.py` checks. `insts` is how the
model decodes them (`decode_words`); `A64.Clang.Proof` runs them on the model.
-/

namespace A64.Clang

open CT Arm64 AsmCore

/-- `c` is loaded from a one-word array, then `cmovArr` as ML-KEM uses it. -/
def cmov32 : Stmt := .seq (.load "c" "c" (.const 0)) (cmovArr "" (.var "c") "r" "x" 32)

/-- The arrays in parameter order: `void cmov32(uint64_t *a_c, uint64_t *a_r, uint64_t *a_x)`. -/
def io : List (Arr × Nat) := [("c", 1), ("r", 32), ("x", 32)]

/-- The C file that clang compiles. -/
def source : String :=
  let barrier := (EmitC.prelude.splitOn "\n").filter (·.startsWith "static inline uint64_t ct_vb")
  "#include <stdint.h>\n" ++ "\n".intercalate barrier ++ "\n" ++
    EmitC.function "cmov32" cmov32 io [] true

/-- clang 18.1.3, `-O2 -ffreestanding --target=aarch64-linux-gnu`, `.text` of `source`. -/
def words : List (BitVec 32) :=
  [0xf9400009, 0xaa1f03e8, 0xcb0903e9, 0xaa0803ea, 0x91000508, 0xf100811f, 0xd37df14a,
   0xf86a684c, 0xf86a682b, 0xca0b018c, 0x8a09018c, 0xca0b018b, 0xf82a682b, 0x54fffec1,
   0xd65f03c0]

/-- The model's reading of `words`. Instruction 3 is the loop head. -/
def insts : Array Instr := #[
  .ldr .W64 .X64 false (x 9) (.Offset (x 0) 0),                  -- 0  ldr x9, [x0]
  .logicalShift .W64 .ORR (x 8) .xzr .xzr .LSL 0,                -- 1  mov x8, xzr
  .addSubShift .W64 .SUB (x 9) .xzr (x 9) .LSL 0,                -- 2  neg x9, x9
  .logicalShift .W64 .ORR (x 10) .xzr (x 8) .LSL 0,              -- 3  mov x10, x8
  .addSubImm .W64 .ADD (x 8) (x 8) 1 false,                      -- 4  add x8, x8, #1
  .addSubImm .W64 .SUBS .xzr (x 8) 32 false,                     -- 5  cmp x8, #32
  .bitfield .W64 .UBFM (x 10) (x 10) 61 60,                      -- 6  lsl x10, x10, #3
  .ldr .W64 .X64 false (x 12) (.RegOffset (x 2) (x 10) .UXTX 0), -- 7  ldr x12, [x2, x10]
  .ldr .W64 .X64 false (x 11) (.RegOffset (x 1) (x 10) .UXTX 0), -- 8  ldr x11, [x1, x10]
  .logicalShift .W64 .EOR (x 12) (x 12) (x 11) .LSL 0,           -- 9  eor x12, x12, x11
  .logicalShift .W64 .AND (x 12) (x 12) (x 9) .LSL 0,            -- 10 and x12, x12, x9
  .logicalShift .W64 .EOR (x 11) (x 12) (x 11) .LSL 0,           -- 11 eor x11, x12, x11
  .str .X64 (x 11) (.RegOffset (x 1) (x 10) .UXTX 0),            -- 12 str x11, [x1, x10]
  .bCond .NE 0xffffffffffffffd8#64,                               -- 13 b.ne 3
  .ret (x 30)]                                                    -- 14 ret

theorem decode_words : words.map decode = insts.toList.map some := by rfl

end A64.Clang
