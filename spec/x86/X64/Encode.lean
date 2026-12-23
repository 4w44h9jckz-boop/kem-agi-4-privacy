import X86
import Std.Data.HashSet

/-!
# Encoding the instructions the emitter uses

`enc` turns an instruction of the model's syntax (`X86.Op`) into its bytes, and `asm` prints it
in the AT&T syntax that `llvm-mc -triple=x86_64` reads. Both cover only the 64-bit forms the
emitter produces and return `none` for anything else. The model has no decoder: an instruction
of its syntax carries its encoded length (`X86.Instr.len`), and `instr` takes that length from
`enc`.

The encodings are the ones `llvm-mc` picks for the printed listing:

- every form with a 64-bit operand has a REX prefix with `W` set (`push` and `pop` have no `W`,
  and a REX prefix only for `r8` to `r15`), a ModRM byte, and a SIB byte when there is an index;
  a memory operand with an index and no base (a load from a slot) has a four-byte displacement;
- a memory operand's displacement takes no byte when it is 0, one byte when it fits a signed
  byte, and four bytes otherwise, as `llvm-mc` chooses;
- `mov` of a constant is `C7 /0` with a sign-extended 32-bit immediate when the constant fits,
  and `movabs` (`B8+r`) with a 64-bit immediate otherwise;
- `add`, `sub` and `cmp` with a constant take the 8-bit immediate form (`83`) when the constant
  fits a signed byte, the short form for `rax` (`05`, `2D`, `3D`) otherwise, and `81` for any
  other register;
- every branch takes the 32-bit displacement form (`0F 8x`, `E9`); the listing writes
  `{disp32}` before it, so that `llvm-mc` does not pick the 8-bit form.

Neither function is trusted. `check.py` assembles each listing with `llvm-mc` and compares the
bytes, and disassembles them with `llvm-objdump` and compares the instructions with the listing.
-/

namespace X64

open X86

/-- The register's 4-bit number (`GPR.index`). -/
def rnum (r : GPR) : Nat := r.index.val

def regName : GPR → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx" | .rsp => "rsp"
  | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi" | .r8 => "r8" | .r9 => "r9" | .r10 => "r10"
  | .r11 => "r11" | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

def ccNum : Cc → Nat
  | .o => 0 | .no => 1 | .b => 2 | .ae => 3 | .e => 4 | .ne => 5 | .be => 6 | .a => 7
  | .s => 8 | .ns => 9 | .p => 10 | .np => 11 | .l => 12 | .ge => 13 | .le => 14 | .g => 15

/-- The condition's suffix as `llvm-objdump` prints it. -/
def ccName (c : Cc) : String := (c.mnemonic.drop 1).toString

/-- `n` as `k` little-endian bytes (two's complement for negative `n`). -/
def leBytes (k : Nat) (n : Int) : Array UInt8 :=
  let m := (n % (2 ^ (8 * k) : Int)).toNat
  (Array.range k).map fun i => ((m >>> (8 * i)) % 256).toUInt8

def fitsS8 (v : Val) : Bool := -128 ≤ v.toInt ∧ v.toInt < 128
def fitsS32 (v : Val) : Bool := -(2 ^ 31 : Int) ≤ v.toInt ∧ v.toInt < 2 ^ 31

/-- The REX prefix with `W` set and the high bits of the ModRM `reg`, SIB `index` and ModRM
`rm` (or SIB `base`) fields. -/
def rexW (reg idx rm : Nat) : UInt8 :=
  (0x48 ||| ((reg / 8) <<< 2) ||| ((idx / 8) <<< 1) ||| (rm / 8)).toUInt8

def modrm (md reg rm : Nat) : UInt8 := ((md <<< 6) ||| ((reg % 8) <<< 3) ||| (rm % 8)).toUInt8

def scaleBits : Scale → Nat
  | .s1 => 0 | .s2 => 1 | .s4 => 2 | .s8 => 3

/-- A form with a 64-bit operand: REX.W, the opcode bytes, then ModRM `reg` = `reg` (a register
number or an opcode extension) with the register `rm` as the other operand. -/
def encRR (opc : Array UInt8) (reg : Nat) (rm : GPR) : Array UInt8 :=
  #[rexW reg 0 (rnum rm)] ++ opc ++ #[modrm 3 reg (rnum rm)]

/-- The same with a memory operand: base and optional index, or an index and no base, no
segment, no `rip`, no `lock`, and a displacement that fits 32 bits. With no base the SIB byte's
base field is 5 and the displacement takes four bytes. -/
def encRM (opc : Array UInt8) (reg : Nat) (ea : Ea) : Option (Array UInt8) :=
  if ea.ripRel || ea.lock || ea.seg.isSome || !fitsS32 ea.disp then none else
  match ea.base with
  | none =>
    match ea.index with
    | none => none
    | some i =>
      if i = .rsp then none
      else
        let sib := ((scaleBits ea.scale <<< 6) ||| ((rnum i % 8) <<< 3) ||| 5).toUInt8
        some (#[rexW reg (rnum i) 0] ++ opc ++ #[modrm 0 reg 4, sib] ++ leBytes 4 ea.disp.toInt)
  | some b =>
    let bn := rnum b
    let disp : Array UInt8 :=
      if ea.disp = 0 ∧ bn % 8 ≠ 5 then #[]
      else if fitsS8 ea.disp then leBytes 1 ea.disp.toInt else leBytes 4 ea.disp.toInt
    let md := if disp.size = 0 then 0 else if disp.size = 1 then 1 else 2
    match ea.index with
    | none =>
      if bn % 8 = 4 then
        some (#[rexW reg 0 bn] ++ opc ++ #[modrm md reg 4, ((4 <<< 3) ||| (bn % 8)).toUInt8] ++ disp)
      else some (#[rexW reg 0 bn] ++ opc ++ #[modrm md reg bn] ++ disp)
    | some i =>
      if i = .rsp then none
      else
        let sib := ((scaleBits ea.scale <<< 6) ||| ((rnum i % 8) <<< 3) ||| (bn % 8)).toUInt8
        some (#[rexW reg (rnum i) bn] ++ opc ++ #[modrm md reg 4, sib] ++ disp)

/-- Opcode (register to register or memory, `MR` form) and `/n` extension of each
two-operand operation. -/
def binOpc : BinKind → Option (UInt8 × Nat)
  | .add => some (0x01, 0) | .or => some (0x09, 1) | .and => some (0x21, 4)
  | .sub => some (0x29, 5) | .xor => some (0x31, 6) | .cmp => some (0x39, 7)
  | .test => some (0x85, 0)
  | _ => none

def binName : BinKind → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor"
  | .cmp => "cmp" | .test => "test" | .adc => "adc" | .sbb => "sbb"

def shiftExt : ShiftKind → Nat
  | .shl => 4 | .shr => 5 | .sar => 7

def shiftName : ShiftKind → String
  | .shl => "shl" | .shr => "shr" | .sar => "sar"

/-- The bytes of an instruction, for the forms the emitter uses. -/
def enc : Op → Option (Array UInt8)
  | .mov .q (.reg d false) (.reg s false) => some (encRR #[0x89] (rnum s) d)
  | .mov .q (.reg d false) (.mem ea) => encRM #[0x8B] (rnum d) ea
  | .mov .q (.mem ea) (.reg s false) => encRM #[0x89] (rnum s) ea
  | .mov .q (.reg d false) (.imm v) =>
    if fitsS32 v then some (encRR #[0xC7] 0 d ++ leBytes 4 v.toInt)
    else some (#[rexW 0 0 (rnum d), (0xB8 + rnum d % 8).toUInt8] ++ leBytes 8 v.toNat)
  | .bin k .q (.reg d false) (.reg s false) =>
    (binOpc k).map fun (o, _) => encRR #[o] (rnum s) d
  | .bin k .q (.reg d false) (.imm v) =>
    if k ≠ .add ∧ k ≠ .sub ∧ k ≠ .cmp then none
    else if !fitsS32 v then none
    else (binOpc k).map fun (o, ext) =>
      if fitsS8 v then encRR #[0x83] ext d ++ leBytes 1 v.toInt
      else if d = .rax then #[0x48, o + 4] ++ leBytes 4 v.toInt
      else encRR #[0x81] ext d ++ leBytes 4 v.toInt
  | .un .not .q (.reg d false) => some (encRR #[0xF7] 2 d)
  | .un .neg .q (.reg d false) => some (encRR #[0xF7] 3 d)
  | .shift k .q (.reg d false) .cl => some (encRR #[0xD3] (shiftExt k) d)
  | .imulr .q d (.reg s false) none => some (encRR #[0x0F, 0xAF] (rnum d) s)
  | .muldiv .mul .q (.reg s false) => some (encRR #[0xF7] 4 s)
  | .muldiv .div .q (.reg s false) => some (encRR #[0xF7] 6 s)
  | .cmov c .q d (.reg s false) => some (encRR #[0x0F, (0x40 + ccNum c).toUInt8] (rnum d) s)
  | .jcc c d => if fitsS32 d then some (#[0x0F, (0x80 + ccNum c).toUInt8] ++ leBytes 4 d.toInt) else none
  | .jmp (.rel d) => if fitsS32 d then some (#[0xE9] ++ leBytes 4 d.toInt) else none
  | .push .q (.reg r false) =>
    some ((if rnum r ≥ 8 then #[(0x41 : UInt8)] else #[]) ++ #[(0x50 + rnum r % 8).toUInt8])
  | .pop .q (.reg r false) =>
    some ((if rnum r ≥ 8 then #[(0x41 : UInt8)] else #[]) ++ #[(0x58 + rnum r % 8).toUInt8])
  | .ud2 => some #[0x0F, 0x0B]
  | .ret => some #[0xC3]
  | _ => none

/-- The model's instruction: the operation and the length of its encoding. -/
def instr (o : Op) : Option Instr := (enc o).map fun b => { op := o, len := b.size }

/-! ## The listing -/

/-- A number as `llvm-objdump` prints it: hexadecimal, with a sign. -/
def hexInt (n : Int) : String :=
  let h (m : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 m)
  if n < 0 then "-" ++ h (-n).toNat else h n.toNat

def memText (ea : Ea) : Option String :=
  let d := if ea.disp = 0 then "" else hexInt ea.disp.toInt
  let sc := match ea.scale with | .s1 => "1" | .s2 => "2" | .s4 => "4" | .s8 => "8"
  match ea.base with
  | none => ea.index.map fun i => s!"{d}(,%{regName i},{sc})"
  | some b =>
    match ea.index with
    | none => some s!"{d}(%{regName b})"
    | some i => some s!"{d}(%{regName b},%{regName i},{sc})"

/-- The instruction in AT&T syntax, for the forms `enc` covers but the branches, which
`listing` prints with labels. -/
def asm : Op → Option String
  | .mov .q (.reg d false) (.reg s false) => some s!"movq %{regName s}, %{regName d}"
  | .mov .q (.reg d false) (.mem ea) => (memText ea).map fun m => s!"movq {m}, %{regName d}"
  | .mov .q (.mem ea) (.reg s false) => (memText ea).map fun m => s!"movq %{regName s}, {m}"
  | .mov .q (.reg d false) (.imm v) =>
    if fitsS32 v then some s!"movq ${hexInt v.toInt}, %{regName d}"
    else some s!"movabsq ${hexInt v.toNat}, %{regName d}"
  | .bin k .q (.reg d false) (.reg s false) => some s!"{binName k}q %{regName s}, %{regName d}"
  | .bin k .q (.reg d false) (.imm v) => some s!"{binName k}q ${hexInt v.toInt}, %{regName d}"
  | .un .not .q (.reg d false) => some s!"notq %{regName d}"
  | .un .neg .q (.reg d false) => some s!"negq %{regName d}"
  | .shift k .q (.reg d false) .cl => some s!"{shiftName k}q %cl, %{regName d}"
  | .imulr .q d (.reg s false) none => some s!"imulq %{regName s}, %{regName d}"
  | .muldiv .mul .q (.reg s false) => some s!"mulq %{regName s}"
  | .muldiv .div .q (.reg s false) => some s!"divq %{regName s}"
  | .cmov c .q d (.reg s false) => some s!"cmov{ccName c}q %{regName s}, %{regName d}"
  | .push .q (.reg r false) => some s!"pushq %{regName r}"
  | .pop .q (.reg r false) => some s!"popq %{regName r}"
  | .ud2 => some "ud2"
  | .ret => some "retq"
  | _ => none

/-- The displacement of a relative branch. -/
def branchDisp : Op → Option Val
  | .jcc _ d => some d
  | .jmp (.rel d) => some d
  | _ => none

/-- The listing of a function: each instruction on its own line, a label `.L<offset>` before
each branch target (the offset in bytes from the function's first byte), and `{disp32}` before
each branch. `none` if an instruction has no text or a branch target is not the start of an
instruction or the end of the code. -/
def listing (code : Array Instr) : Option String := Id.run do
  let mut offs : Array Nat := #[]
  let mut o := 0
  for i in code do
    offs := offs.push o
    o := o + i.len
  let total := o
  let starts : Std.HashSet Nat := (offs.push total).foldl (·.insert ·) {}
  let mut targets : Std.HashSet Nat := {}
  for (i, p) in code.zip offs do
    if let some d := branchDisp i.op then
      let t : Int := p + i.len + d.toInt
      if t < 0 ∨ !starts.contains t.toNat then return none
      targets := targets.insert t.toNat
  let mut out := ".text\n"
  for (i, p) in code.zip offs do
    if targets.contains p then out := out ++ s!".L{p}:\n"
    let text := match i.op with
      | .jcc c d => some s!"\{disp32} j{ccName c} .L{(p + i.len + d.toInt).toNat}"
      | .jmp (.rel d) => some s!"\{disp32} jmp .L{(p + i.len + d.toInt).toNat}"
      | op => asm op
    match text with
    | none => return none
    | some t => out := out ++ "  " ++ t ++ "\n"
  if targets.contains total then out := out ++ s!".L{total}:\n"
  return some out

end X64
