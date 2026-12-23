import X64.Encode
import Isa.X86.Decode

/-!
# The emitter's instructions in the syntax of note 000015's model

`isaOf` gives, for each form `enc` encodes, the instruction of note 000015's model
(`Isa.Core.Instr`) that the same bytes are: the same operation on the same registers, memory
operand and immediate, watched by the model's standard observer (`Observer.standard`, the
default of `Instr.sees`). `isaInstr` is the same with `ud` (no meaning, so the machine is stuck
on it) for any other form. The leakage theorem (`X64/Leak/`) is about the code `compile` returns
with each instruction read through `isaInstr`.

`decodeOk` checks one instruction against the bytes: the model's decoder (`Isa.X86.decode`),
which the note proves against sail-x86 for its patterns, reads the bytes `enc` gives as
`isaOf`'s instruction, with the encoding's length. The decoder has no row for `ud2`; it reads
nothing there, and the model has no step there either. It has no row for `sar` by `cl` either
(`undecoded`); the check asks that it read nothing there too, so a later decoder that reads
the form fails the check until the exception is removed. `emit-x64` runs the check on every
instruction of every program it emits.
-/

namespace X64

open X86

/-- A 64-bit register operand. -/
def isaR (r : GPR) : Isa.Core.Operand := .r (rnum r) 64

def scaleNum : Scale → Nat
  | .s1 => 1 | .s2 => 2 | .s4 => 4 | .s8 => 8

/-- A memory operand of 8 bytes: base, index and displacement; no segment, `rip` or `lock`. -/
def isaMem (ea : Ea) : Option Isa.Core.MemOp :=
  if ea.ripRel || ea.lock || ea.seg.isSome then none
  else some { base := ea.base.map rnum, index := ea.index.map fun r => (rnum r, scaleNum ea.scale),
              disp := ea.disp, size := 8 }

def isaCc : Cc → Option Isa.X86.CC
  | .o => some .o | .no => some .no | .b => some .b | .ae => some .ae | .e => some .e
  | .ne => some .ne | .be => some .be | .a => some .a | .s => some .s | .ns => some .ns
  | .l => some .l | .ge => some .ge | .le => some .le | .g => some .g
  | .p => none | .np => none

def isaBin : BinKind → Option Isa.X86.SMn
  | .add => some .add | .sub => some .sub | .and => some .and | .or => some .or
  | .xor => some .xor | .cmp => some .cmp | .test => some .test
  | _ => none

def isaShift : ShiftKind → Isa.X86.SMn
  | .shl => .shl | .shr => .shr | .sar => .sar

/-- A scalar instruction with the standard observer. -/
def sI (m : Isa.X86.SMn) (ops : List Isa.Core.Operand) : Isa.Core.Instr := { mn := .s m, ops }

/-- The instruction of note 000015's model for each form `enc` encodes. -/
def isaOf : Op → Option Isa.Core.Instr
  | .mov .q (.reg d false) (.reg s false) => some (sI .mov [isaR d, isaR s])
  | .mov .q (.reg d false) (.mem ea) => (isaMem ea).map fun m => sI .mov [isaR d, .mem m]
  | .mov .q (.mem ea) (.reg s false) => (isaMem ea).map fun m => sI .mov [.mem m, isaR s]
  | .mov .q (.reg d false) (.imm v) => some (sI .mov [isaR d, .imm v])
  | .bin k .q (.reg d false) (.reg s false) => (isaBin k).map fun m => sI m [isaR d, isaR s]
  | .bin k .q (.reg d false) (.imm v) => (isaBin k).map fun m => sI m [isaR d, .imm v]
  | .un .not .q (.reg d false) => some (sI .not [isaR d])
  | .un .neg .q (.reg d false) => some (sI .neg [isaR d])
  | .shift k .q (.reg d false) .cl => some (sI (isaShift k) [isaR d, .r 1 8])
  | .imulr .q d (.reg s false) none => some (sI .imul [isaR d, isaR s])
  | .muldiv .mul .q (.reg s false) => some (sI .mul [isaR s])
  | .muldiv .div .q (.reg s false) => some (sI .div [isaR s])
  | .cmov c .q d (.reg s false) => (isaCc c).map fun c => sI (.cmov c) [isaR d, isaR s]
  | .jcc c d => (isaCc c).map fun c => sI (.jcc c) [.rel d]
  | .jmp (.rel d) => some (sI .jmp [.rel d])
  | .push .q (.reg r false) => some (sI .push [isaR r])
  | .pop .q (.reg r false) => some (sI .pop [isaR r])
  | .ud2 => some (sI .ud [])
  | .ret => some (sI .ret [])
  | _ => none

/-- `isaOf`, with `ud` for a form it does not cover. -/
def isaInstr (o : Op) : Isa.Core.Instr := (isaOf o).getD (sI .ud [])

/-- The forms the model's decoder has no row for, besides `ud2`: at the pinned commit it reads
`D3 /4`, `D3 /5` and `D3 /0` (`shl`, `shr`, `rol` by `cl`) but not `D3 /7`, so `sar` by `cl`
is checked against llvm-mc and llvm-objdump only. -/
def undecoded : Op → Bool
  | .shift .sar .q (.reg _ false) .cl => true
  | _ => false

/-- The model's decoder reads `enc o` as `isaOf o`, with the encoding's length; for `ud2` and the
`undecoded` forms it reads nothing. -/
def decodeOk (o : Op) : Bool :=
  match enc o, isaOf o with
  | some bs, some i =>
    let d := Isa.X86.decode (bs.toList.map fun b => BitVec.ofNat 8 b.toNat)
    if i.mn = .s .ud || undecoded o then d.isNone else d == some (i, bs.size)
  | _, _ => false

end X64
