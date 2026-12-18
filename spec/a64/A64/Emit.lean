import A64.Encode
import CT.EmitC

/-!
# From the constant-time language to ARM64 instructions

`compile` turns a program of `spec/kem`'s language (`CT.Stmt`) into a list of instructions of
the model's syntax. The code is one function with no stack frame:

- `x0` points to a *context block*, the only memory the code touches. The block holds one
  8-byte slot per variable, then three hidden slots per loop nesting depth, then each array at
  a fixed offset with a fixed capacity (`Layout`). The caller zeroes the slots and the arrays
  and copies in the inputs.
- `x1` to `x15` hold the stack of intermediate values while an expression is evaluated: depth
  `d` uses `x(d+1)`. `x16` holds an array's address and `x17` is scratch. `x30` holds the return
  address. No other register is written.
- Branches are relative and computed from the lengths of the pieces, so the code is
  position independent and `compile` needs no labels.

How each construct is compiled, against `CT.run`:

- `x := e` evaluates `e` into `x1` and stores it in `x`'s slot. `declassify` is the same.
- `+ - * & | ^` are `add sub mul and orr eor`; `mulhi` is `umulh`; shifts are `lslv lsrv asrv`,
  which take the amount mod 64, as `UInt64` does; `/` is `udiv`, which returns 0 on division
  by zero, as Lean does; `%` is `udiv` then `msub`, which returns `a` when `b = 0`, as Lean does;
  `~~~` is `orn` from `xzr`; negation is `sub` from `xzr`.
- `x := a[i]` compares `i` with `a`'s capacity, loads `a[i]` if it is below, and gives 0
  otherwise (two `csel`s, no branch). The interpreter also gives 0 past an array's end, and the
  block holds zeros between an array's current size and its capacity.
- `a[i] := e` executes `brk #1` if `i` is not below `a`'s capacity. The interpreter grows the
  array instead; the capacities come from a run of the interpreter, as for the C printer.
- `if c then s else t` is `cbz` on `c`.
- `for i in [lo, hi)` evaluates both bounds once, keeps `lo`, the count `hi - lo` (0 if
  `hi < lo`) and the iteration number `k` in the hidden slots of its depth, and sets
  `i := lo + k` before each iteration, as `CT.run` does.
- `while c` with fuel keeps the remaining fuel in a hidden slot, checks it before `c`, and
  stops when either is zero, as `CT.run` does.

`compile` fails with a message, rather than emitting wrong code, when an expression needs more
than 15 registers, the block's slots do not fit the 12-bit load offset (4,096 slots), a branch
does not reach, a loop's fuel does not fit 64 bits, or an array has no capacity.
-/

namespace A64

open Arm64 CT

/-- Where each variable and array lives in the context block. -/
structure Layout where
  slots : Std.HashMap Var Nat
  /-- First hidden slot; the slots of nesting depth `d` are `hidden + 3 d` to `hidden + 3 d + 2`. -/
  hidden : Nat
  /-- Number of slots, variables and hidden. -/
  nslots : Nat
  /-- Each array's byte offset in the block and its capacity in words (at least 1). -/
  arrs : Std.HashMap Arr (Nat × Nat)
  /-- The arrays in block order, with offset and capacity. -/
  arrList : List (Arr × Nat × Nat)
  /-- Size of the block in bytes. -/
  size : Nat

/-- Nesting depth of loops and while loops. -/
def loopDepth : Stmt → Nat
  | .seq s t => max (loopDepth s) (loopDepth t)
  | .ite _ s t => max (loopDepth s) (loopDepth t)
  | .loop _ _ _ b => loopDepth b + 1
  | .whl _ _ b => loopDepth b + 1
  | _ => 0

/-- Arrays a program names. -/
def arrays : Stmt → List Arr
  | .load _ a _ => [a]
  | .store a _ _ => [a]
  | .seq s t => arrays s ++ arrays t
  | .ite _ s t => arrays s ++ arrays t
  | .loop _ _ _ b => arrays b
  | .whl _ _ b => arrays b
  | _ => []

/-- The layout for `s` with the capacities `caps` (in words). Variables come in the order the C
printer declares them; arrays come in the order of `caps`, then any other array `s` names, which
gets capacity 1. -/
def layout (s : Stmt) (caps : List (Arr × Nat)) : Layout :=
  let vs := EmitC.dedup (EmitC.vars s)
  let slots := (vs.zip (List.range vs.length)).foldl (fun m (x, i) => m.insert x i) {}
  let hidden := vs.length
  let nslots := hidden + 3 * loopDepth s
  let names := EmitC.dedup (caps.map (·.1) ++ arrays s)
  let capOf (a : Arr) : Nat := max 1 (((caps.find? (·.1 == a)).map (·.2)).getD 1)
  let (arrList, size) := names.foldl (fun (acc : List (Arr × Nat × Nat) × Nat) a =>
    (acc.1 ++ [(a, acc.2, capOf a)], acc.2 + 8 * capOf a)) ([], 8 * nslots)
  { slots, hidden, nslots, arrs := arrList.foldl (fun m (a, o, c) => m.insert a (o, c)) {},
    arrList, size }

abbrev M := Except String

def x (n : Nat) : Reg := .gpr (BitVec.ofNat 5 n)

/-- The register of expression depth `d`. -/
def stk (d : Nat) : M Reg :=
  if d < 15 then .ok (x (d + 1)) else .error "an expression needs more than 15 registers"

def slotAddr (slot : Nat) : M AddrMode :=
  if slot < 4096 then .ok (.Offset (x 0) (BitVec.ofNat 64 (8 * slot)))
  else .error s!"slot {slot} is past the 12-bit offset"

def varAddr (L : Layout) (v : Var) : M AddrMode :=
  match L.slots[v]? with
  | some i => slotAddr i
  | none => .error s!"variable {v} has no slot"

/-- `movz` and `movk`s that put `w` in `rd`. -/
def movImm (rd : Reg) (w : Nat) : Array Instr :=
  let chunk (h : Nat) : Nat := (w >>> (16 * h)) % 65536
  #[.moveWide .W64 .MOVZ rd (BitVec.ofNat 16 (chunk 0)) 0] ++
    ((List.range 3).map (· + 1) |>.filter (chunk · ≠ 0) |>.map fun h =>
      Instr.moveWide .W64 .MOVK rd (BitVec.ofNat 16 (chunk h)) (16 * h)).toArray

/-- `rd := rn op rm` -/
def binOp (op : BinOp) (rd rn rm : Reg) : Array Instr :=
  match op with
  | .add => #[.addSubShift .W64 .ADD rd rn rm .LSL 0]
  | .sub => #[.addSubShift .W64 .SUB rd rn rm .LSL 0]
  | .mul => #[.dataProc3 .W64 .MADD rd rn rm .xzr]
  | .mulhi => #[.dataProc3 .W64 .UMULH rd rn rm .xzr]
  | .and => #[.logicalShift .W64 .AND rd rn rm .LSL 0]
  | .or => #[.logicalShift .W64 .ORR rd rn rm .LSL 0]
  | .xor => #[.logicalShift .W64 .EOR rd rn rm .LSL 0]
  | .shl => #[.dataProc2 .W64 .LSLV rd rn rm]
  | .shr => #[.dataProc2 .W64 .LSRV rd rn rm]
  | .sar => #[.dataProc2 .W64 .ASRV rd rn rm]
  | .div => #[.dataProc2 .W64 .UDIV rd rn rm]
  | .mod => #[.dataProc2 .W64 .UDIV (x 17) rn rm, .dataProc3 .W64 .MSUB rd (x 17) rm rn]

def unOp (op : UnOp) (rd rn : Reg) : Instr :=
  match op with
  | .not => .logicalShift .W64 .ORN rd .xzr rn .LSL 0
  | .neg => .addSubShift .W64 .SUB rd .xzr rn .LSL 0

/-- Evaluate `e` into the register of depth `d`, using the registers of depths `d` and up. -/
def compileE (L : Layout) (d : Nat) : Exp → M (Array Instr)
  | .const w => return movImm (← stk d) w.toNat
  | .var v => return #[.ldr .W64 .X64 false (← stk d) (← varAddr L v)]
  | .bin op a b => do
    let ca ← compileE L d a
    let cb ← compileE L (d + 1) b
    return ca ++ cb ++ binOp op (← stk d) (← stk d) (← stk (d + 1))
  | .un op a => do
    let ca ← compileE L d a
    return ca.push (unOp op (← stk d) (← stk d))

/-- Registers an expression needs. -/
def depthE : Exp → Nat
  | .bin _ a b => max (depthE a) (depthE b + 1)
  | .un _ a => depthE a
  | _ => 1

/-- A branch offset of `n` instructions, if it fits `bits` bits. -/
def off (n : Int) (bits : Nat) : M (BitVec 64) :=
  if -(2 ^ (bits - 1) : Int) ≤ n ∧ n < 2 ^ (bits - 1) then .ok (BitVec.ofInt 64 (4 * n))
  else .error s!"a branch of {n} instructions does not fit {bits} bits"

/-- Set the flags from `r - n`, for an unsigned comparison of `r` with `n`. Uses `x17` when `n`
does not fit 12 bits. -/
def cmpImm (r : Reg) (n : Nat) : Array Instr :=
  if n < 4096 then #[.addSubImm .W64 .SUBS .xzr r (BitVec.ofNat 12 n) false]
  else movImm (x 17) n |>.push (.addSubShift .W64 .SUBS .xzr r (x 17) .LSL 0)

/-- `x16 := x0 + o` -/
def arrBase (o : Nat) : Array Instr :=
  if o < 4096 then #[.addSubImm .W64 .ADD (x 16) (x 0) (BitVec.ofNat 12 o) false]
  else if o % 4096 = 0 ∧ o / 4096 < 4096 then
    #[.addSubImm .W64 .ADD (x 16) (x 0) (BitVec.ofNat 12 (o / 4096)) true]
  else movImm (x 16) o |>.push (.addSubShift .W64 .ADD (x 16) (x 0) (x 16) .LSL 0)

def arrInfo (L : Layout) (a : Arr) : M (Nat × Nat) :=
  match L.arrs[a]? with
  | some oc => .ok oc
  | none => .error s!"array {a} is not in the layout"

def hiddenAddr (L : Layout) (depth k : Nat) : M AddrMode :=
  slotAddr (L.hidden + 3 * depth + k)

/-- The code of a statement at loop nesting depth `depth`. -/
def compileS (L : Layout) (depth : Nat) : Stmt → M (Array Instr)
  | .skip => return #[]
  | .assign v e => do
    return (← compileE L 0 e).push (.str .X64 (x 1) (← varAddr L v))
  | .declassify v e => do
    return (← compileE L 0 e).push (.str .X64 (x 1) (← varAddr L v))
  | .load v a i => do
    let (o, cap) ← arrInfo L a
    let ci ← compileE L 0 i
    return ci ++ cmpImm (x 1) cap ++
      #[.condSelect .W64 .CSEL (x 2) (x 1) .xzr .CC] ++ arrBase o ++
      #[.ldr .W64 .X64 false (x 2) (.RegOffset (x 16) (x 2) .UXTX 3),
        .condSelect .W64 .CSEL (x 1) (x 2) .xzr .CC,
        .str .X64 (x 1) (← varAddr L v)]
  | .store a i e => do
    let (o, cap) ← arrInfo L a
    let ci ← compileE L 0 i
    let ce ← compileE L 1 e
    return ci ++ ce ++ cmpImm (x 1) cap ++
      #[.bCond .CC (← off 2 19), .system true 1#16] ++ arrBase o ++
      #[.str .X64 (x 2) (.RegOffset (x 16) (x 1) .UXTX 3)]
  | .seq s t => return (← compileS L depth s) ++ (← compileS L depth t)
  | .ite c s t => do
    let cc ← compileE L 0 c
    let cs ← compileS L depth s
    let ct ← compileS L depth t
    return cc ++ #[.cbz .W64 false (x 1) (← off (cs.size + 2) 19)] ++ cs ++
      #[.b (← off (ct.size + 1) 26)] ++ ct
  | .loop i lo hi body => do
    let aLo ← hiddenAddr L depth 0
    let aN ← hiddenAddr L depth 1
    let aK ← hiddenAddr L depth 2
    let clo ← compileE L 0 lo
    let chi ← compileE L 1 hi
    let cb ← compileS L (depth + 1) body
    let init := clo ++ chi ++
      #[.addSubShift .W64 .SUBS (x 2) (x 2) (x 1) .LSL 0,
        .condSelect .W64 .CSEL (x 2) (x 2) .xzr .CS,
        .str .X64 (x 1) aLo, .str .X64 (x 2) aN, .str .X64 .xzr aK]
    -- top: 7 instructions, the exit branch at index 3; then the body; then 4 instructions
    let top := #[.ldr .W64 .X64 false (x 1) aK, .ldr .W64 .X64 false (x 2) aN,
      .addSubShift .W64 .SUBS .xzr (x 1) (x 2) .LSL 0,
      .bCond .CS (← off (4 + cb.size + 4) 19),
      .ldr .W64 .X64 false (x 2) aLo, .addSubShift .W64 .ADD (x 2) (x 2) (x 1) .LSL 0,
      .str .X64 (x 2) (← varAddr L i)]
    let next := #[.ldr .W64 .X64 false (x 1) aK, .addSubImm .W64 .ADD (x 1) (x 1) 1#12 false,
      .str .X64 (x 1) aK, .b (← off (-(7 + cb.size + 3 : Int)) 26)]
    return init ++ top ++ cb ++ next
  | .whl c fuel body => do
    if fuel ≥ 2 ^ 64 then throw s!"while fuel {fuel} does not fit 64 bits"
    let aF ← hiddenAddr L depth 0
    let cc ← compileE L 0 c
    let cb ← compileS L (depth + 1) body
    let init := (movImm (x 1) fuel).push (.str .X64 (x 1) aF)
    -- top: fuel check (4 instructions, exit at index 1), then `c`, then its exit branch
    let rest := cc.size + 1 + cb.size + 1
    let top := #[.ldr .W64 .X64 false (x 1) aF, .cbz .W64 false (x 1) (← off (3 + rest) 19),
      .addSubImm .W64 .SUB (x 1) (x 1) 1#12 false, .str .X64 (x 1) aF]
    let exitC := Instr.cbz .W64 false (x 1) (← off (cb.size + 2) 19)
    let back := Instr.b (← off (-(4 + cc.size + 1 + cb.size : Int)) 26)
    return init ++ top ++ cc ++ #[exitC] ++ cb ++ #[back]

/-- The function: the statement's code, then `ret`. -/
def compile (L : Layout) (s : Stmt) : M (Array Instr) := do
  if L.nslots > 4096 then throw s!"{L.nslots} slots do not fit the 12-bit offset"
  return (← compileS L 0 s).push (.ret (x 30))

/-! ## Measures for the record -/

def maxDepthE : Stmt → Nat
  | .assign _ e | .declassify _ e => depthE e
  | .load _ _ i => depthE i
  | .store _ i e => max (depthE i) (depthE e + 1)
  | .seq s t => max (maxDepthE s) (maxDepthE t)
  | .ite c s t => max (depthE c) (max (maxDepthE s) (maxDepthE t))
  | .loop _ lo hi b => max (max (depthE lo) (depthE hi + 1)) (maxDepthE b)
  | .whl c _ b => max (depthE c) (maxDepthE b)
  | .skip => 0

/-- Divisions and remainders in a program's expressions. -/
def divModsE : Exp → Nat
  | .bin op a b => divModsE a + divModsE b + (match op with | .div | .mod => 1 | _ => 0)
  | .un _ a => divModsE a
  | _ => 0

def divMods : Stmt → Nat
  | .assign _ e | .declassify _ e => divModsE e
  | .load _ _ i => divModsE i
  | .store _ i e => divModsE i + divModsE e
  | .seq s t => divMods s + divMods t
  | .ite c s t => divModsE c + divMods s + divMods t
  | .loop _ lo hi b => divModsE lo + divModsE hi + divMods b
  | .whl c _ b => divModsE c + divMods b
  | .skip => 0

/-- The instructions outside Arm's `FEAT_DIT` list (the model's `isDitCovered`) that the emitter
uses: `udiv`, for the IR's `/` and `%`, which `CT.LeakModel.std` already counts as variable-time,
so a program that `spec/kem`'s constant-time check accepts under that model divides only public
values; and the `brk #1` of a store's capacity check, which runs only on an index past the
capacity, and the check makes indices public. -/
def allowedNonDit : Instr → Bool
  | .dataProc2 _ .UDIV _ _ _ => true
  | .system true imm => imm == 1#16
  | _ => false

def isUdiv : Instr → Bool
  | .dataProc2 _ .UDIV _ _ _ => true
  | _ => false

/-- The largest branch distance in the code, in instructions. -/
def maxBranch (code : Array Instr) : Nat :=
  code.foldl (fun m i =>
    let d := match i with
      | .b o | .bCond _ o | .cbz _ _ _ o => (o.toInt / 4).natAbs
      | _ => 0
    max m d) 0

end A64
