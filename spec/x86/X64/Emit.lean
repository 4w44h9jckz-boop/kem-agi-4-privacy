import X64.Encode
import CT.EmitC

/-!
# From the constant-time language to x86-64 instructions

`compile` turns a program of `spec/kem`'s language (`CT.Stmt`) into a list of instructions of
the model's syntax (`X86.Instr`: an operation and its encoded length). The code is one function
with the System V calling convention and no stack frame:

- `rdi` (the first argument) points to a *context block*, the only memory the code touches
  besides the stack slots of the registers it saves. The block holds one 8-byte slot per
  variable, then three hidden slots per loop nesting depth, then each array at a fixed offset
  with a fixed capacity (`Layout`, the same as `spec/a64`'s). The caller zeroes the slots and
  the arrays and copies in the inputs. A slot is stored to as `[rdi + off]` and loaded from as
  `[rdi*1 + off]` (`loadAt`), with `rdi` as an index and no base, so that no load of the code
  is a plain load in the sense of note 000015's reload rule.
- `rsi`, `r8` to `r11`, `rbx`, `rbp` and `r12` to `r15` hold the stack of intermediate values
  while an expression is evaluated: depth `d` uses the `d`-th of these 11 (`stkRegs`). `rax`,
  `rcx` and `rdx` are scratch: `rcx` holds a shift's amount (`cl`), `rax` and `rdx` the operands
  and results of `mul` and `div`, and `rax` a zero for `cmov`. `rdi` is never written.
- the function pushes the callee-saved registers its code uses (`rbx`, `rbp`, `r12` to `r15`;
  only expressions that need more than 5 registers use them). Before `ret` it copies `rsp` to
  `rax`, loads each register back from `[rax*1 + 8 k]`, with `rax` as an index and no base, and
  adds the pushes' bytes to `rsp` (`epilogue`). A `pop` would be a plain load under the reload
  rule, and show the caller's word it loads.
- branches are relative and computed from the encoded lengths of the pieces, so the code is
  position independent and `compile` needs no labels.

How each construct is compiled, against `CT.run`:

- `x := e` evaluates `e` into the first register and stores it in `x`'s slot. `declassify` is
  the same.
- `+ - & | ^` are `add sub and or xor`; `*` is `imul` (the low half of the product is the same
  signed or unsigned); `mulhi` is `mul`, which leaves the high half of the unsigned product in
  `rdx`; shifts are `shl shr sar` by `cl`, which take the amount mod 64, as `UInt64` does;
  `~~~` is `not` and negation is `neg`.
- `/` and `%` are `div`, which faults on a zero divisor, so the code tests the divisor first and
  skips the `div` when it is zero: `a / 0` is then `0` (`rax` is zeroed before the test) and
  `a % 0` is `a`, as Lean gives. The branch depends on the divisor only, which `spec/kem`'s
  check makes public.
- `x := a[i]` compares `i` with `a`'s capacity; if it is not below, a `cmov` replaces the index
  with 0 before the load and the loaded word with 0 after it (no branch). The interpreter also
  gives 0 past an array's end, and the block holds zeros between an array's current size and
  its capacity.
- `a[i] := e` executes `ud2` if `i` is not below `a`'s capacity. The interpreter grows the
  array instead; the capacities come from a run of the interpreter, as for the C printer.
- `if c then s else t` is `test` and `jz` on `c`.
- `for i in [lo, hi)` evaluates both bounds once, keeps `lo`, the count `hi - lo` (0 if
  `hi < lo`) and the iteration number `k` in the hidden slots of its depth, and sets
  `i := lo + k` before each iteration, as `CT.run` does.
- `while c` with fuel keeps the remaining fuel in a hidden slot, checks it before `c`, and
  stops when either is zero, as `CT.run` does.

`compile` fails with a message, rather than emitting wrong code, when an expression needs more
than 11 registers, the block does not fit a 32-bit displacement, a capacity does not fit a
32-bit immediate, a loop's fuel does not fit 64 bits, or an array has no capacity.
-/

namespace X64

open X86 CT

/-! ## The layout of the context block

`Layout`, `loopDepth`, `arrays` and `layout` are copied from `spec/a64/A64/Emit.lean`, which
cannot be imported here without the ARM64 model; the block is the same on both targets. -/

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

/-! ## The emitter -/

abbrev M := Except String

/-- The registers of the expression stack, caller-saved first. -/
def stkRegs : Array GPR := #[.rsi, .r8, .r9, .r10, .r11, .rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The callee-saved registers of the System V ABI. -/
def calleeSaved : List GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The register of expression depth `d`. -/
def stk (d : Nat) : M GPR :=
  match stkRegs[d]? with
  | some r => .ok r
  | none => .error s!"an expression needs more than {stkRegs.size} registers"

def reg (r : GPR) : Operand := .reg r

/-- `[rdi + off]` -/
def blockAt (off : Nat) : Ea := { base := some .rdi, disp := BitVec.ofNat 64 off }

/-- `[rdi*1 + off]` for `ea = [rdi + off]`: the same address, with the register as an index and
no base. Every load from a slot takes this form. Under the reload rule of note 000015's
standard observer, a `mov` of 64 bits from a base register plus a constant shows the word it
loads, and a load with an index does not; the note bases the rule on measurements on Ice Lake. -/
def loadAt (ea : Ea) : Ea := { index := ea.base, disp := ea.disp }

/-- `[rax + 8 k]`: after `mov rax, rsp`, the `k`-th word above the pushed registers' top. -/
def savedAt (k : Nat) : Ea := { base := some .rax, disp := BitVec.ofNat 64 (8 * k) }

/-- `[rdi + 8 i + off]` -/
def arrayAt (off : Nat) (i : GPR) : Ea :=
  { base := some .rdi, index := some i, scale := .s8, disp := BitVec.ofNat 64 off }

/-- An instruction with its length, or the reason it has no encoding. -/
def ins (o : Op) : M Instr :=
  match instr o with
  | some i => .ok i
  | none => .error s!"no encoding for {reprStr o}"

def inss (os : List Op) : M (Array Instr) := os.toArray.mapM ins

/-- The length of a piece of code in bytes. -/
def bytes (c : Array Instr) : Nat := c.foldl (· + ·.len) 0

def rel (n : Int) : Val := BitVec.ofInt 64 n

def varAddr (L : Layout) (v : Var) : M Ea :=
  match L.slots[v]? with
  | some i => .ok (blockAt (8 * i))
  | none => .error s!"variable {v} has no slot"

def movImm (r : GPR) (w : Nat) : Op := .mov .q (reg r) (.imm (BitVec.ofNat 64 w))

/-- `rd := rd op rm`, using `rax`, `rcx` and `rdx` as scratch. -/
def binOp (op : BinOp) (rd rm : GPR) : M (Array Instr) :=
  match op with
  | .add => inss [.bin .add .q (reg rd) (reg rm)]
  | .sub => inss [.bin .sub .q (reg rd) (reg rm)]
  | .and => inss [.bin .and .q (reg rd) (reg rm)]
  | .or => inss [.bin .or .q (reg rd) (reg rm)]
  | .xor => inss [.bin .xor .q (reg rd) (reg rm)]
  | .mul => inss [.imulr .q rd (reg rm) none]
  | .mulhi => inss [.mov .q (reg .rax) (reg rd), .muldiv .mul .q (reg rm), .mov .q (reg rd) (reg .rdx)]
  | .shl => inss [.mov .q (reg .rcx) (reg rm), .shift .shl .q (reg rd) .cl]
  | .shr => inss [.mov .q (reg .rcx) (reg rm), .shift .shr .q (reg rd) .cl]
  | .sar => inss [.mov .q (reg .rcx) (reg rm), .shift .sar .q (reg rd) .cl]
  | .div => do
    -- rax := 0; if rm ≠ 0 then rax := rd / rm; rd := rax
    let dv ← inss [.mov .q (reg .rax) (reg rd), .bin .xor .q (reg .rdx) (reg .rdx),
      .muldiv .div .q (reg rm)]
    return (← inss [.bin .xor .q (reg .rax) (reg .rax), .bin .test .q (reg rm) (reg rm),
      .jcc .e (rel (bytes dv))]) ++ dv ++ (← inss [.mov .q (reg rd) (reg .rax)])
  | .mod => do
    -- if rm ≠ 0 then rd := rd % rm
    let dv ← inss [.mov .q (reg .rax) (reg rd), .bin .xor .q (reg .rdx) (reg .rdx),
      .muldiv .div .q (reg rm), .mov .q (reg rd) (reg .rdx)]
    return (← inss [.bin .test .q (reg rm) (reg rm), .jcc .e (rel (bytes dv))]) ++ dv

def unOp (op : UnOp) (rd : GPR) : M Instr :=
  match op with
  | .not => ins (.un .not .q (reg rd))
  | .neg => ins (.un .neg .q (reg rd))

/-- Evaluate `e` into the register of depth `d`, using the registers of depths `d` and up. -/
def compileE (L : Layout) (d : Nat) : Exp → M (Array Instr)
  | .const w => return #[← ins (movImm (← stk d) w.toNat)]
  | .var v => return #[← ins (.mov .q (reg (← stk d)) (.mem (loadAt (← varAddr L v))))]
  | .bin op a b => do
    let ca ← compileE L d a
    let cb ← compileE L (d + 1) b
    return ca ++ cb ++ (← binOp op (← stk d) (← stk (d + 1)))
  | .un op a => do
    let ca ← compileE L d a
    return ca.push (← unOp op (← stk d))

/-- Registers an expression needs. -/
def depthE : Exp → Nat
  | .bin _ a b => max (depthE a) (depthE b + 1)
  | .un _ a => depthE a
  | _ => 1

def arrInfo (L : Layout) (a : Arr) : M (Nat × Nat) :=
  match L.arrs[a]? with
  | some oc => .ok oc
  | none => .error s!"array {a} is not in the layout"

def hiddenAddr (L : Layout) (depth k : Nat) : M Ea :=
  .ok (blockAt (8 * (L.hidden + 3 * depth + k)))

/-- `cmp r, cap`, for an unsigned comparison of `r` with a capacity. -/
def cmpCap (r : GPR) (cap : Nat) : M Instr :=
  if cap < 2 ^ 31 then ins (.bin .cmp .q (reg r) (.imm (BitVec.ofNat 64 cap)))
  else .error s!"capacity {cap} does not fit a 32-bit immediate"

/-- The code of a statement at loop nesting depth `depth`. -/
def compileS (L : Layout) (depth : Nat) : Stmt → M (Array Instr)
  | .skip => return #[]
  | .assign v e => do
    return (← compileE L 0 e).push (← ins (.mov .q (.mem (← varAddr L v)) (reg (← stk 0))))
  | .declassify v e => do
    return (← compileE L 0 e).push (← ins (.mov .q (.mem (← varAddr L v)) (reg (← stk 0))))
  | .load v a i => do
    let (o, cap) ← arrInfo L a
    let r ← stk 0
    let ci ← compileE L 0 i
    return ci ++ #[← ins (.bin .xor .q (reg .rax) (reg .rax)), ← cmpCap r cap] ++
      (← inss [.cmov .ae .q r (reg .rax), .mov .q (reg r) (.mem (arrayAt o r)),
        .cmov .ae .q r (reg .rax), .mov .q (.mem (← varAddr L v)) (reg r)])
  | .store a i e => do
    let (o, cap) ← arrInfo L a
    let ci ← compileE L 0 i
    let ce ← compileE L 1 e
    let trap ← ins .ud2
    return ci ++ ce ++ #[← cmpCap (← stk 0) cap, ← ins (.jcc .b (rel trap.len)), trap,
      ← ins (.mov .q (.mem (arrayAt o (← stk 0))) (reg (← stk 1)))]
  | .seq s t => return (← compileS L depth s) ++ (← compileS L depth t)
  | .ite c s t => do
    let cc ← compileE L 0 c
    let cs ← compileS L depth s
    let ct ← compileS L depth t
    let skipT ← ins (.jmp (.rel (rel (bytes ct))))
    return cc ++ (← inss [.bin .test .q (reg (← stk 0)) (reg (← stk 0)),
      .jcc .e (rel (bytes cs + skipT.len))]) ++ cs ++ #[skipT] ++ ct
  | .loop i lo hi body => do
    let aLo ← hiddenAddr L depth 0
    let aN ← hiddenAddr L depth 1
    let aK ← hiddenAddr L depth 2
    let (r0, r1) := (← stk 0, ← stk 1)
    let clo ← compileE L 0 lo
    let chi ← compileE L 1 hi
    let cb ← compileS L (depth + 1) body
    let init := clo ++ chi ++ (← inss [.bin .xor .q (reg .rax) (reg .rax),
      .bin .sub .q (reg r1) (reg r0), .cmov .b .q r1 (reg .rax),
      .mov .q (.mem aLo) (reg r0), .mov .q (.mem aN) (reg r1), .mov .q (.mem aK) (reg .rax)])
    -- top: load k and the count, exit when k ≥ count, then i := lo + k
    let top1 ← inss [.mov .q (reg r0) (.mem (loadAt aK)), .mov .q (reg r1) (.mem (loadAt aN)),
      .bin .cmp .q (reg r0) (reg r1)]
    let top2 ← inss [.mov .q (reg r1) (.mem (loadAt aLo)), .bin .add .q (reg r1) (reg r0),
      .mov .q (.mem (← varAddr L i)) (reg r1)]
    let next1 ← inss [.mov .q (reg r0) (.mem (loadAt aK)), .bin .add .q (reg r0) (.imm 1),
      .mov .q (.mem aK) (reg r0)]
    -- the back branch has a fixed length, so its length is known before its displacement
    let backLen := (← ins (.jmp (.rel 0))).len
    let exit ← ins (.jcc .ae (rel (bytes top2 + bytes cb + bytes next1 + backLen)))
    let loopLen := bytes top1 + exit.len + bytes top2 + bytes cb + bytes next1 + backLen
    let back ← ins (.jmp (.rel (rel (-(loopLen : Int)))))
    return init ++ top1 ++ #[exit] ++ top2 ++ cb ++ next1 ++ #[back]
  | .whl c fuel body => do
    if fuel ≥ 2 ^ 64 then throw s!"while fuel {fuel} does not fit 64 bits"
    let aF ← hiddenAddr L depth 0
    let r0 ← stk 0
    let cc ← compileE L 0 c
    let cb ← compileS L (depth + 1) body
    let init ← inss [movImm r0 fuel, .mov .q (.mem aF) (reg r0)]
    let fuel1 ← inss [.mov .q (reg r0) (.mem (loadAt aF)), .bin .test .q (reg r0) (reg r0)]
    let fuel2 ← inss [.bin .sub .q (reg r0) (.imm 1), .mov .q (.mem aF) (reg r0)]
    let testC ← ins (.bin .test .q (reg r0) (reg r0))
    let backLen := (← ins (.jmp (.rel 0))).len
    let exitC ← ins (.jcc .e (rel (bytes cb + backLen)))
    let exitF ← ins (.jcc .e (rel (bytes fuel2 + bytes cc + testC.len + exitC.len + bytes cb +
      backLen)))
    let loopLen := bytes fuel1 + exitF.len + bytes fuel2 + bytes cc + testC.len + exitC.len +
      bytes cb + backLen
    let back ← ins (.jmp (.rel (rel (-(loopLen : Int)))))
    return init ++ fuel1 ++ #[exitF] ++ fuel2 ++ cc ++ #[testC, exitC] ++ cb ++ #[back]

/-- The registers an instruction names (not the implicit `rax`, `rcx`, `rdx`). -/
def opRegs : Op → List GPR
  | .mov _ a b | .bin _ _ a b => opndRegs a ++ opndRegs b
  | .un _ _ a | .shift _ _ a _ | .muldiv _ _ a | .push _ a | .pop _ a => opndRegs a
  | .imulr _ d a _ | .cmov _ _ d a => d :: opndRegs a
  | _ => []
where
  opndRegs : Operand → List GPR
    | .reg r _ => [r]
    | .mem ea => ea.base.toList ++ ea.index.toList
    | .imm _ => []

/-- The callee-saved registers the code names, in `calleeSaved` order. -/
def savedRegs (code : Array Instr) : List GPR :=
  let used := code.foldl (fun (s : Std.HashSet Nat) i => (opRegs i.op).foldl
    (fun s r => s.insert (rnum r)) s) {}
  calleeSaved.filter (used.contains <| rnum ·)

/-- Load `rs` back, the `k`-th from `[rax*1 + 8 k]`, then add `8 n` to `rsp`. -/
def restoreOps (n : Nat) : Nat → List GPR → List Op
  | _, [] => [.bin .add .q (reg .rsp) (.imm (BitVec.ofNat 64 (8 * n)))]
  | k, r :: rs => .mov .q (reg r) (.mem (loadAt (savedAt k))) :: restoreOps n (k + 1) rs

/-- The epilogue for the pushed registers `saved`: `rax := rsp`, then each register loaded back
from its word with `rax` as an index, the last pushed first, then `rsp += 8 n`. Nothing when
nothing was pushed. -/
def epilogue : List GPR → List Op
  | [] => []
  | r :: rs => .mov .q (reg .rax) (reg .rsp) ::
      restoreOps (r :: rs).length 0 (r :: rs).reverse

/-- The function: push the callee-saved registers the code names, the statement's code, load
them back, `ret`. -/
def compile (L : Layout) (s : Stmt) : M (Array Instr) := do
  if L.size ≥ 2 ^ 31 then throw s!"a block of {L.size} bytes does not fit a 32-bit displacement"
  let body ← compileS L 0 s
  let saved := savedRegs body
  let pro ← inss (saved.map fun r => .push .q (reg r))
  let epi ← inss (epilogue saved)
  return pro ++ body ++ epi ++ #[← ins .ret]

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

/-- Stores in a program. -/
def stores : Stmt → Nat
  | .store _ _ _ => 1
  | .seq s t | .ite _ s t => stores s + stores t
  | .loop _ _ _ b | .whl _ _ b => stores b
  | _ => 0

/-- The data instructions the emitter uses, all in Intel's list of instructions with data
operand independent timing (DOIT): `mov`, `add`, `sub`, `and`, `or`, `xor`, `cmp`, `test`,
`not`, `neg`, `shl`, `shr`, `sar`, two-operand `imul`, one-operand `mul`, and `cmov`. -/
def isDoitData : Op → Bool
  | .mov .q _ _ | .un .not .q _ | .un .neg .q _ | .shift _ .q _ .cl | .imulr .q _ _ none
  | .muldiv .mul .q _ | .cmov _ .q _ _ => true
  | .bin k .q _ _ => [BinKind.add, .sub, .and, .or, .xor, .cmp, .test].contains k
  | _ => false

/-- Control flow, on public values only: the branches of `if`, `for`, `while`, the guard of a
division and the capacity check of a store; `push` of the callee-saved registers; and `ret`. -/
def isControl : Op → Bool
  | .jcc _ _ | .jmp (.rel _) | .push .q (.reg _ _) | .ret => true
  | _ => false

def isDiv : Op → Bool
  | .muldiv .div _ _ => true
  | _ => false

def isUd2 : Op → Bool
  | .ud2 => true
  | _ => false

/-- The largest branch distance in the code, in bytes. -/
def maxBranch (code : Array Instr) : Nat :=
  code.foldl (fun m i => max m ((branchDisp i.op).map (·.toInt.natAbs) |>.getD 0)) 0

end X64
