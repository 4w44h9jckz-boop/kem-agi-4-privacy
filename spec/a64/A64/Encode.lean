import Arm64

/-!
# Encoding the instructions the emitter uses

`enc` turns an instruction of the model's syntax (`Arm64.Instr`) into its 32-bit word, and
`asm` prints it in the GNU syntax that `llvm-mc -triple=aarch64` reads. Both cover only the
64-bit forms the emitter produces and return `none` for anything else.

Neither is trusted. Each word the emitter writes is checked two ways: the model's decoder
(`Arm64.decode`, part of the trusted model) must give back the same instruction, and `llvm-mc`
must assemble the printed listing to the same bytes (`check.py`).
-/

namespace A64

open Arm64

/-- The 5-bit register field: `sp` and `xzr` are both 31; which one is meant depends on the
instruction, and the decoder check catches a mismatch. -/
def regBits : Reg → Nat
  | .gpr i => i.toNat
  | .sp => 31
  | .xzr => 31

def regName : Reg → String
  | .gpr i => s!"x{i.toNat}"
  | .sp => "sp"
  | .xzr => "xzr"

def condBits : CondCode → Nat
  | .EQ => 0 | .NE => 1 | .CS => 2 | .CC => 3 | .MI => 4 | .PL => 5 | .VS => 6 | .VC => 7
  | .HI => 8 | .LS => 9 | .GE => 10 | .LT => 11 | .GT => 12 | .LE => 13 | .AL => 14 | .NV => 15

def condName : CondCode → String
  | .EQ => "eq" | .NE => "ne" | .CS => "hs" | .CC => "lo" | .MI => "mi" | .PL => "pl"
  | .VS => "vs" | .VC => "vc" | .HI => "hi" | .LS => "ls" | .GE => "ge" | .LT => "lt"
  | .GT => "gt" | .LE => "le" | .AL => "al" | .NV => "nv"

def word (n : Nat) : BitVec 32 := BitVec.ofNat 32 n

/-- A branch offset in bytes as a signed field of `bits` bits counting instructions, if it is a
multiple of 4 and fits. -/
def branchField (off : BitVec 64) (bits : Nat) : Option Nat :=
  let i := off.toInt
  if i % 4 ≠ 0 then none
  else
    let q := i / 4
    if -(2 ^ (bits - 1) : Int) ≤ q ∧ q < 2 ^ (bits - 1) then some (q % 2 ^ bits).toNat else none

def addSubBase : AddSubOp → Nat
  | .ADD => 0x8B000000 | .ADDS => 0xAB000000 | .SUB => 0xCB000000 | .SUBS => 0xEB000000

def addSubName : AddSubOp → String
  | .ADD => "add" | .ADDS => "adds" | .SUB => "sub" | .SUBS => "subs"

def logicalBase : LogicalOp → Nat
  | .AND => 0x8A000000 | .BIC => 0x8A200000 | .ORR => 0xAA000000 | .ORN => 0xAA200000
  | .EOR => 0xCA000000 | .EON => 0xCA200000 | .ANDS => 0xEA000000 | .BICS => 0xEA200000

def logicalName : LogicalOp → String
  | .AND => "and" | .BIC => "bic" | .ORR => "orr" | .ORN => "orn"
  | .EOR => "eor" | .EON => "eon" | .ANDS => "ands" | .BICS => "bics"

def dp2Opcode : DataProc2Op → Nat
  | .UDIV => 2 | .SDIV => 3 | .LSLV => 8 | .LSRV => 9 | .ASRV => 10 | .RORV => 11

def dp2Name : DataProc2Op → String
  | .UDIV => "udiv" | .SDIV => "sdiv" | .LSLV => "lslv" | .LSRV => "lsrv" | .ASRV => "asrv"
  | .RORV => "rorv"

def moveWideBase : MoveWideOp → Nat
  | .MOVN => 0x92800000 | .MOVZ => 0xD2800000 | .MOVK => 0xF2800000

def moveWideName : MoveWideOp → String
  | .MOVN => "movn" | .MOVZ => "movz" | .MOVK => "movk"

/-- `ldr`/`str` of a doubleword: the unsigned scaled offset form and the register offset form
`[base, index, lsl #3]`. Returns the word with `rt` and the opcode bits `base` filled in. -/
def ldStAddr (regBase immBase : Nat) (rt : Reg) : AddrMode → Option Nat
  | .Offset rn off =>
    let o := off.toNat
    if o % 8 = 0 ∧ o / 8 < 4096 then
      some (immBase ||| ((o / 8) <<< 10) ||| (regBits rn <<< 5) ||| regBits rt)
    else none
  | .RegOffset rn rm .UXTX 3 =>
    some (regBase ||| (regBits rm <<< 16) ||| (3 <<< 13) ||| (1 <<< 12) ||| (regBits rn <<< 5) |||
      regBits rt)
  | _ => none

def addrText : AddrMode → Option String
  | .Offset rn off => some s!"[{regName rn}, #{off.toNat}]"
  | .RegOffset rn rm .UXTX 3 => some s!"[{regName rn}, {regName rm}, lsl #3]"
  | _ => none

/-- The word of an instruction, for the forms the emitter uses. -/
def enc : Instr → Option (BitVec 32)
  | .addSubImm .W64 op rd rn imm sh =>
    let base := match op with
      | .ADD => 0x91000000 | .ADDS => 0xB1000000 | .SUB => 0xD1000000 | .SUBS => 0xF1000000
    some (word (base ||| (if sh then 1 <<< 22 else 0) ||| (imm.toNat <<< 10) |||
      (regBits rn <<< 5) ||| regBits rd))
  | .addSubShift .W64 op rd rn rm .LSL amt =>
    if amt < 64 then
      some (word (addSubBase op ||| (regBits rm <<< 16) ||| (amt <<< 10) ||| (regBits rn <<< 5) |||
        regBits rd))
    else none
  | .logicalShift .W64 op rd rn rm .LSL amt =>
    if amt < 64 then
      some (word (logicalBase op ||| (regBits rm <<< 16) ||| (amt <<< 10) ||| (regBits rn <<< 5) |||
        regBits rd))
    else none
  | .dataProc2 .W64 op rd rn rm =>
    some (word (0x9AC00000 ||| (regBits rm <<< 16) ||| (dp2Opcode op <<< 10) ||| (regBits rn <<< 5) |||
      regBits rd))
  | .dataProc3 .W64 .MADD rd rn rm ra =>
    some (word (0x9B000000 ||| (regBits rm <<< 16) ||| (regBits ra <<< 10) ||| (regBits rn <<< 5) |||
      regBits rd))
  | .dataProc3 .W64 .MSUB rd rn rm ra =>
    some (word (0x9B008000 ||| (regBits rm <<< 16) ||| (regBits ra <<< 10) ||| (regBits rn <<< 5) |||
      regBits rd))
  | .dataProc3 .W64 .UMULH rd rn rm ra =>
    some (word (0x9BC00000 ||| (regBits rm <<< 16) ||| (regBits ra <<< 10) ||| (regBits rn <<< 5) |||
      regBits rd))
  | .moveWide .W64 op rd imm hw =>
    if hw % 16 = 0 ∧ hw < 64 then
      some (word (moveWideBase op ||| ((hw / 16) <<< 21) ||| (imm.toNat <<< 5) ||| regBits rd))
    else none
  | .condSelect .W64 .CSEL rd rn rm c =>
    some (word (0x9A800000 ||| (regBits rm <<< 16) ||| (condBits c <<< 12) ||| (regBits rn <<< 5) |||
      regBits rd))
  | .b off => (branchField off 26).map fun f => word (0x14000000 ||| f)
  | .bCond c off => (branchField off 19).map fun f => word (0x54000000 ||| (f <<< 5) ||| condBits c)
  | .cbz .W64 nz rt off =>
    (branchField off 19).map fun f =>
      word ((if nz then 0xB5000000 else 0xB4000000) ||| (f <<< 5) ||| regBits rt)
  | .ret rn => some (word (0xD65F0000 ||| (regBits rn <<< 5)))
  | .ldr .W64 .X64 false rt addr => (ldStAddr 0xF8600800 0xF9400000 rt addr).map word
  | .str .X64 rt addr => (ldStAddr 0xF8200800 0xF9000000 rt addr).map word
  | .system true imm => some (word (0xD4200000 ||| (imm.toNat <<< 5)))
  | _ => none

/-- A branch offset as `llvm-mc` prints and reads it. -/
def offText (off : BitVec 64) : String :=
  let i := off.toInt
  if i < 0 then s!"#-{(-i).toNat}" else s!"#{i.toNat}"

/-- The instruction in GNU syntax, for the forms `enc` covers. -/
def asm : Instr → Option String
  | .addSubImm .W64 op rd rn imm sh =>
    let name := match op with | .ADD => "add" | .ADDS => "adds" | .SUB => "sub" | .SUBS => "subs"
    some s!"{name} {regName rd}, {regName rn}, #{imm.toNat}{if sh then ", lsl #12" else ""}"
  | .addSubShift .W64 op rd rn rm .LSL amt =>
    some s!"{addSubName op} {regName rd}, {regName rn}, {regName rm}{if amt = 0 then "" else s!", lsl #{amt}"}"
  | .logicalShift .W64 op rd rn rm .LSL amt =>
    some s!"{logicalName op} {regName rd}, {regName rn}, {regName rm}{if amt = 0 then "" else s!", lsl #{amt}"}"
  | .dataProc2 .W64 op rd rn rm => some s!"{dp2Name op} {regName rd}, {regName rn}, {regName rm}"
  | .dataProc3 .W64 .MADD rd rn rm ra =>
    some s!"madd {regName rd}, {regName rn}, {regName rm}, {regName ra}"
  | .dataProc3 .W64 .MSUB rd rn rm ra =>
    some s!"msub {regName rd}, {regName rn}, {regName rm}, {regName ra}"
  | .dataProc3 .W64 .UMULH rd rn rm _ => some s!"umulh {regName rd}, {regName rn}, {regName rm}"
  | .moveWide .W64 op rd imm hw =>
    some s!"{moveWideName op} {regName rd}, #{imm.toNat}, lsl #{hw}"
  | .condSelect .W64 .CSEL rd rn rm c =>
    some s!"csel {regName rd}, {regName rn}, {regName rm}, {condName c}"
  | .b off => some s!"b {offText off}"
  | .bCond c off => some s!"b.{condName c} {offText off}"
  | .cbz .W64 nz rt off => some s!"{if nz then "cbnz" else "cbz"} {regName rt}, {offText off}"
  | .ret rn => some s!"ret {regName rn}"
  | .ldr .W64 .X64 false rt addr => (addrText addr).map fun a => s!"ldr {regName rt}, {a}"
  | .str .X64 rt addr => (addrText addr).map fun a => s!"str {regName rt}, {a}"
  | .system true imm => some s!"brk #{imm.toNat}"
  | _ => none

end A64
