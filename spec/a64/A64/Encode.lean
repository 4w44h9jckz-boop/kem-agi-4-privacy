import Arm64

/-!
# Encoding the instructions the emitter uses

`enc` turns an instruction of the model's syntax (`Arm64.Instr`) into its 32-bit word, and
`asm` prints it in the GNU syntax that `llvm-mc -triple=aarch64` reads. Both cover only the
64-bit forms the emitter produces and return `none` for anything else.

Neither is trusted. Each word the emitter writes is checked two ways: the model's decoder
(`Arm64.decode`, part of the trusted model) must give back the same instruction, and `llvm-mc`
must assemble the printed listing to the same bytes (`check.py`). The first check is also a
theorem: `A64.Proof.decode_enc` says that `decode` gives back every instruction `enc` encodes.
For that, `enc` returns `none` for any operand the decoder would read back as something else.
-/

namespace A64

open Arm64

/-- The 5-bit field of a register operand where 31 means `xzr`. Only `x0` to `x30` and `xzr`
have one: the decoder gives neither `sp` there nor `.gpr 31` anywhere. -/
def zrBits : Reg → Option (BitVec 5)
  | .gpr i => if i = 31#5 then none else some i
  | .xzr => some 31#5
  | .sp => none

/-- The 5-bit field of a register operand where 31 means `sp`. Only `x0` to `x30` and `sp` have
one. -/
def spBits : Reg → Option (BitVec 5)
  | .gpr i => if i = 31#5 then none else some i
  | .sp => some 31#5
  | .xzr => none

def regName : Reg → String
  | .gpr i => s!"x{i.toNat}"
  | .sp => "sp"
  | .xzr => "xzr"

def condBits : CondCode → BitVec 4
  | .EQ => 0 | .NE => 1 | .CS => 2 | .CC => 3 | .MI => 4 | .PL => 5 | .VS => 6 | .VC => 7
  | .HI => 8 | .LS => 9 | .GE => 10 | .LT => 11 | .GT => 12 | .LE => 13 | .AL => 14 | .NV => 15

def condName : CondCode → String
  | .EQ => "eq" | .NE => "ne" | .CS => "hs" | .CC => "lo" | .MI => "mi" | .PL => "pl"
  | .VS => "vs" | .VC => "vc" | .HI => "hi" | .LS => "ls" | .GE => "ge" | .LT => "lt"
  | .GT => "gt" | .LE => "le" | .AL => "al" | .NV => "nv"

/-- The destination of `add`, `adds`, `sub`, `subs` (immediate): 31 is `xzr` for `adds` and
`subs`, which set the flags, and `sp` for `add` and `sub`. -/
def addSubImmRd (op : AddSubOp) (rd : Reg) : Option (BitVec 5) :=
  if op.setsFlags then zrBits rd else spBits rd

/-- The field `v` at bit `pos` of a word. -/
def fld {n : Nat} (v : BitVec n) (pos : Nat) : BitVec 32 := v.setWidth 32 <<< pos

/-- A branch offset in bytes as a signed field of `n` bits counting instructions, if it is a
multiple of 4 and fits: the decoder reads the field `f` back as `f.signExtend 64 <<< 2`. -/
def branchField (off : BitVec 64) (n : Nat) : Option (BitVec n) :=
  let f := off.extractLsb' 2 n
  if f.signExtend 64 <<< 2 = off then some f else none

def addSubImmBase : AddSubOp → BitVec 32
  | .ADD => 0x91000000 | .ADDS => 0xB1000000 | .SUB => 0xD1000000 | .SUBS => 0xF1000000

def addSubBase : AddSubOp → BitVec 32
  | .ADD => 0x8B000000 | .ADDS => 0xAB000000 | .SUB => 0xCB000000 | .SUBS => 0xEB000000

def addSubName : AddSubOp → String
  | .ADD => "add" | .ADDS => "adds" | .SUB => "sub" | .SUBS => "subs"

def logicalBase : LogicalOp → BitVec 32
  | .AND => 0x8A000000 | .BIC => 0x8A200000 | .ORR => 0xAA000000 | .ORN => 0xAA200000
  | .EOR => 0xCA000000 | .EON => 0xCA200000 | .ANDS => 0xEA000000 | .BICS => 0xEA200000

def logicalName : LogicalOp → String
  | .AND => "and" | .BIC => "bic" | .ORR => "orr" | .ORN => "orn"
  | .EOR => "eor" | .EON => "eon" | .ANDS => "ands" | .BICS => "bics"

def dp2Opcode : DataProc2Op → BitVec 6
  | .UDIV => 2 | .SDIV => 3 | .LSLV => 8 | .LSRV => 9 | .ASRV => 10 | .RORV => 11

def dp2Name : DataProc2Op → String
  | .UDIV => "udiv" | .SDIV => "sdiv" | .LSLV => "lslv" | .LSRV => "lsrv" | .ASRV => "asrv"
  | .RORV => "rorv"

def moveWideBase : MoveWideOp → BitVec 32
  | .MOVN => 0x92800000 | .MOVZ => 0xD2800000 | .MOVK => 0xF2800000

def moveWideName : MoveWideOp → String
  | .MOVN => "movn" | .MOVZ => "movz" | .MOVK => "movk"

/-- `ldr`/`str` of a doubleword: the unsigned scaled offset form and the register offset form
`[base, index, lsl #3]`. Returns the word with the field `t` of `rt` and the opcode bits
`base` filled in; `regBase` holds the option `uxtx` and `S = 1`. -/
def ldStAddr (regBase immBase : BitVec 32) (t : BitVec 5) : AddrMode → Option (BitVec 32)
  | .Offset rn off => do
    let n ← spBits rn
    let f : BitVec 12 := off.extractLsb' 3 12
    if f.setWidth 64 <<< 3 = off then some (immBase ||| fld f 10 ||| fld n 5 ||| fld t 0)
    else none
  | .RegOffset rn rm .UXTX 3 => do
    let n ← spBits rn
    let m ← zrBits rm
    some (regBase ||| fld m 16 ||| fld n 5 ||| fld t 0)
  | _ => none

def addrText : AddrMode → Option String
  | .Offset rn off => some s!"[{regName rn}, #{off.toNat}]"
  | .RegOffset rn rm .UXTX 3 => some s!"[{regName rn}, {regName rm}, lsl #3]"
  | _ => none

/-- The word of an instruction, for the forms the emitter uses. Each register field takes the
registers the decoder gives for it (`zrBits` or `spBits`). -/
def enc : Instr → Option (BitVec 32)
  | .addSubImm .W64 op rd rn imm sh => do
    let d ← addSubImmRd op rd
    let n ← spBits rn
    some (addSubImmBase op ||| fld (BitVec.ofBool sh) 22 ||| fld imm 10 ||| fld n 5 ||| fld d 0)
  | .addSubShift .W64 op rd rn rm .LSL amt => do
    let d ← zrBits rd
    let n ← zrBits rn
    let m ← zrBits rm
    if amt < 64 then
      some (addSubBase op ||| fld m 16 ||| fld (BitVec.ofNat 6 amt) 10 ||| fld n 5 ||| fld d 0)
    else none
  | .logicalShift .W64 op rd rn rm .LSL amt => do
    let d ← zrBits rd
    let n ← zrBits rn
    let m ← zrBits rm
    if amt < 64 then
      some (logicalBase op ||| fld m 16 ||| fld (BitVec.ofNat 6 amt) 10 ||| fld n 5 ||| fld d 0)
    else none
  | .dataProc2 .W64 op rd rn rm => do
    let d ← zrBits rd
    let n ← zrBits rn
    let m ← zrBits rm
    some (0x9AC00000#32 ||| fld m 16 ||| fld (dp2Opcode op) 10 ||| fld n 5 ||| fld d 0)
  | .dataProc3 .W64 .MADD rd rn rm ra => do
    let d ← zrBits rd
    let n ← zrBits rn
    let m ← zrBits rm
    let a ← zrBits ra
    some (0x9B000000#32 ||| fld m 16 ||| fld a 10 ||| fld n 5 ||| fld d 0)
  | .dataProc3 .W64 .MSUB rd rn rm ra => do
    let d ← zrBits rd
    let n ← zrBits rn
    let m ← zrBits rm
    let a ← zrBits ra
    some (0x9B008000#32 ||| fld m 16 ||| fld a 10 ||| fld n 5 ||| fld d 0)
  -- `umulh` has `Ra = 31`, which the decoder reads as `xzr`
  | .dataProc3 .W64 .UMULH rd rn rm .xzr => do
    let d ← zrBits rd
    let n ← zrBits rn
    let m ← zrBits rm
    some (0x9BC07C00#32 ||| fld m 16 ||| fld n 5 ||| fld d 0)
  | .moveWide .W64 op rd imm hw => do
    let d ← zrBits rd
    if hw % 16 = 0 ∧ hw < 64 then
      some (moveWideBase op ||| fld (BitVec.ofNat 2 (hw / 16)) 21 ||| fld imm 5 ||| fld d 0)
    else none
  | .condSelect .W64 .CSEL rd rn rm c => do
    let d ← zrBits rd
    let n ← zrBits rn
    let m ← zrBits rm
    some (0x9A800000#32 ||| fld m 16 ||| fld (condBits c) 12 ||| fld n 5 ||| fld d 0)
  | .b off => (branchField off 26).map fun f => 0x14000000#32 ||| fld f 0
  | .bCond c off =>
    (branchField off 19).map fun f => 0x54000000#32 ||| fld f 5 ||| fld (condBits c) 0
  | .cbz .W64 nz rt off => do
    let t ← zrBits rt
    let f ← branchField off 19
    some ((if nz then 0xB5000000#32 else 0xB4000000#32) ||| fld f 5 ||| fld t 0)
  | .ret rn => do
    let n ← zrBits rn
    some (0xD65F0000#32 ||| fld n 5)
  | .ldr .W64 .X64 false rt addr => do
    let t ← zrBits rt
    ldStAddr 0xF8607800 0xF9400000 t addr
  | .str .X64 rt addr => do
    let t ← zrBits rt
    ldStAddr 0xF8207800 0xF9000000 t addr
  | .system true imm => some (0xD4200000#32 ||| fld imm 5)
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
