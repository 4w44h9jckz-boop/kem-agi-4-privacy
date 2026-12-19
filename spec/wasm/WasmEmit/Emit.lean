import Wasm.Syntax
import WasmEmit.Layout

/-!
# From the constant-time language to WebAssembly

`compile` turns a program of `spec/kem`'s language (`CT.Stmt`) into a module of the Wasm subset
(`Wasm.Module`, `Wasm/Syntax.lean`): one function `run(base : i32)`, exported as `"run"`, and one
memory, exported as `"memory"`, with enough 64 KiB pages for the context block at `base = 0`.

- The *context block* lives in linear memory at `base`, the function's parameter (local 0). It
  is the block of `spec/a64` and `spec/x86` (`Layout`): one 8-byte slot per variable, then
  three hidden slots per loop nesting depth, then each array at a fixed offset with a fixed
  capacity. Variables stay in the block, not in Wasm locals: reading `x` is `local.get 0` and
  `i64.load` with `x`'s byte offset as the static offset; writing it is `local.get 0`, the
  value, and `i64.store` with that offset. The caller zeroes the slots and the arrays and
  copies in the inputs.
- Expressions are evaluated on Wasm's operand stack: no registers to allocate, and no limit on
  an expression's depth.
- Locals 1 to 4 are scratch, all `i64`: `idx`, the index of a load or store, and `opA`, `opB`
  and `tmp`, the operands of `/`, `%` and `mulhi`. `idx` lives within one statement (expressions
  do not touch it), and the other three within one operation, after both operands are on the
  stack, so one set serves the whole function.
- Control flow is structured (`block`, `loop`, `if`), so `compile` needs no labels or offsets.
  Branches only leave the innermost loop or restart it: every `br` and `br_if` has label 0 or
  1.

How each construct is compiled, against `CT.run`:

- `x := e` is `local.get 0`, `e`, `i64.store` at `x`'s slot. `declassify` is the same.
- `+ - * & | ^` are `i64.add sub mul and or xor`; shifts are `i64.shl shr_u shr_s`, which take
  the amount mod 64, as `UInt64` does; `~~~a` is `a xor -1`; `-a` is `0 - a`.
- `mulhi` is the high word of the 128-bit product, from 32-bit halves (`mulhiCode`): with
  `a = 2^32 ah + al` and `b = 2^32 bh + bl`, `u = ah bl + (al bl >> 32)` and the result is
  `ah bh + (u >> 32) + ((al bh + (u & (2^32 - 1))) >> 32)`; no sum overflows.
- `/` and `%` are `i64.div_u` and `i64.rem_u`, which trap on a zero divisor, so the operands go
  to `opA` and `opB` and an `if` on `opB = 0` gives `0` for `/` and `opA` for `%`, as Lean does,
  and divides otherwise. The branch depends on the divisor only, which `spec/kem`'s check makes
  public.
- `x := a[i]` puts `i` in `idx`; then, with no branch, `select` replaces the index by 0 when
  `idx` is not below `a`'s capacity, loads that word, and `select` replaces the loaded word by
  0 in the same case. The interpreter also gives 0 past an array's end, and the block holds
  zeros between an array's current size and its capacity.
- `a[i] := e` puts `i` in `idx`, pushes the address and `e`, then runs `unreachable` in an `if`
  on `idx ≥ cap`, and stores otherwise. The interpreter grows the array instead; the capacities
  come from a run of the interpreter, as for the C printer.
- `if c then s else t` is `c ≠ 0` and Wasm's `if`.
- `for i in [lo, hi)` evaluates both bounds once and keeps `lo`, the count `hi - lo` (0 if
  `hi < lo`) and the iteration number `k` in the hidden slots of its depth; then a `loop` in a
  `block` leaves when `k ≥ count`, sets `i := lo + k`, runs the body, adds 1 to `k` and
  restarts, as `CT.run` does.
- `while c` with fuel keeps the remaining fuel in a hidden slot; each round leaves when the
  fuel is 0, takes 1 from it, and leaves when `c = 0`, as `CT.run` does.

`compile` fails with a message, rather than emitting wrong code, when the block does not fit
the 32-bit address space (so that every static offset fits `u32` and no address wraps), a
while loop's fuel does not fit 64 bits, or a variable or an array has no place in the layout.
-/

namespace WasmEmit

open CT Wasm

abbrev M := Except String

/-! ## Locals and the block -/

/-- Local 0, `run`'s parameter: the address of the context block. -/
def base : Nat := 0
/-- Scratch local: the index of a load or a store. -/
def idx : Nat := 1
/-- Scratch locals: the operands of `/`, `%` and `mulhi`, and `mulhi`'s middle word. -/
def opA : Nat := 2
def opB : Nat := 3
def tmp : Nat := 4

/-- The function's locals beyond its parameter. -/
def scratchLocals : List ValType := [.i64, .i64, .i64, .i64]

/-- The type of `run`: `[i32] → []`. -/
def runType : FuncType := ⟨[.i32], []⟩

/-- An 8-byte access at static offset `off`, aligned to 8. -/
def word (off : Nat) : MemArg := { align := 3, offset := off }

def i64op (op : IBinOp) : Instr := .ibin .i64 op

/-- Read the slot at byte offset `off` of the block. -/
def getSlot (off : Nat) : List Instr := [.local_get base, .i64_load (word off)]

/-- Write the value `v` leaves on the stack to the slot at byte offset `off`. -/
def setSlot (off : Nat) (v : List Instr) : List Instr :=
  .local_get base :: v ++ [.i64_store (word off)]

/-- The byte offset of `x`'s slot. -/
def varOff (L : Layout) (x : Var) : M Nat :=
  match L.slots[x]? with
  | some k => .ok (8 * k)
  | none => .error s!"variable {x} has no slot"

/-- The byte offset of hidden slot `k` of loop nesting depth `depth`. -/
def hiddenOff (L : Layout) (depth k : Nat) : Nat := 8 * (L.hidden + 3 * depth + k)

def arrInfo (L : Layout) (a : Arr) : M (Nat × Nat) :=
  match L.arrs[a]? with
  | some oc => .ok oc
  | none => .error s!"array {a} is not in the layout"

/-! ## Expressions -/

/-- `/` (`op = div_u`) or `%` (`op = rem_u`) of the two words on the stack: `zero` is the
result when the divisor is 0. -/
def divGuard (zero : List Instr) (op : IBinOp) : List Instr :=
  [.local_set opB, .local_set opA, .local_get opB, .ieqz .i64,
   .if_ (.val .i64) zero [.local_get opA, .local_get opB, i64op op]]

def lo32 (x : Nat) : List Instr := [.local_get x, .i64_const 0xffffffff, i64op .and]
def hi32 (x : Nat) : List Instr := [.local_get x, .i64_const 32, i64op .shr_u]

/-- The high word of the 128-bit product of the two words on the stack, from 32-bit halves:
`tmp := ah bl + (al bl >> 32)`, then `ah bh + (tmp >> 32) + ((al bh + (tmp & (2^32-1))) >> 32)`. -/
def mulhiCode : List Instr :=
  [.local_set opB, .local_set opA] ++
  hi32 opA ++ lo32 opB ++ [i64op .mul] ++
  lo32 opA ++ lo32 opB ++ [i64op .mul, .i64_const 32, i64op .shr_u, i64op .add, .local_set tmp] ++
  hi32 opA ++ hi32 opB ++ [i64op .mul] ++
  hi32 tmp ++ [i64op .add] ++
  lo32 opA ++ hi32 opB ++ [i64op .mul] ++ lo32 tmp ++ [i64op .add, .i64_const 32, i64op .shr_u] ++
  [i64op .add]

/-- What replaces the operation of a binary expression, after both operands. -/
def binOp : BinOp → List Instr
  | .add => [i64op .add]
  | .sub => [i64op .sub]
  | .mul => [i64op .mul]
  | .mulhi => mulhiCode
  | .and => [i64op .and]
  | .or => [i64op .or]
  | .xor => [i64op .xor]
  | .shl => [i64op .shl]
  | .shr => [i64op .shr_u]
  | .sar => [i64op .shr_s]
  | .div => divGuard [.i64_const 0] .div_u
  | .mod => divGuard [.local_get opA] .rem_u

/-- Evaluate `e`, leaving its value on the operand stack. -/
def compileE (L : Layout) : Exp → M (List Instr)
  | .const w => return [.i64_const w]
  | .var x => return getSlot (← varOff L x)
  | .bin op a b => return (← compileE L a) ++ (← compileE L b) ++ binOp op
  | .un .not a => return (← compileE L a) ++ [.i64_const 0xffffffffffffffff, i64op .xor]
  | .un .neg a => return .i64_const 0 :: (← compileE L a) ++ [i64op .sub]

/-! ## Statements -/

/-- `idx < cap`, as an `i32`. -/
def inCap (cap : Nat) : List Instr := [.local_get idx, .i64_const cap.toUInt64, .irel .i64 .lt_u]

/-- `base + 8 j`, as an `i32`, for the index `j` the code `j` leaves on the stack. -/
def elemAddr (j : List Instr) : List Instr :=
  .local_get base :: j ++ [.i32_wrap_i64, .i32_const 3, .ibin .i32 .shl, .ibin .i32 .add]

/-- The word `idx` of the array at byte offset `o` with capacity `cap`, or 0 if `idx` is not
below `cap`: two `select`s, no branch. -/
def loadAt (o cap : Nat) : List Instr :=
  elemAddr (.local_get idx :: .i64_const 0 :: inCap cap ++ [.select]) ++
  [.i64_load (word o), .i64_const 0] ++ inCap cap ++ [.select]

/-- The code of a statement at loop nesting depth `depth`. -/
def compileS (L : Layout) (depth : Nat) : Stmt → M (List Instr)
  | .skip => return []
  | .assign x e => return setSlot (← varOff L x) (← compileE L e)
  | .declassify x e => return setSlot (← varOff L x) (← compileE L e)
  | .load x a i => do
    let (o, cap) ← arrInfo L a
    return (← compileE L i) ++ [.local_set idx] ++ setSlot (← varOff L x) (loadAt o cap)
  | .store a i e => do
    let (o, cap) ← arrInfo L a
    return (← compileE L i) ++ [.local_set idx] ++ elemAddr [.local_get idx] ++ (← compileE L e) ++
      [.local_get idx, .i64_const cap.toUInt64, .irel .i64 .ge_u, .if_ .none [.unreachable] [],
       .i64_store (word o)]
  | .seq s t => return (← compileS L depth s) ++ (← compileS L depth t)
  | .ite c s t => do
    return (← compileE L c) ++
      [.i64_const 0, .irel .i64 .ne, .if_ .none (← compileS L depth s) (← compileS L depth t)]
  | .loop i lo hi body => do
    let (aLo, aN, aK) := (hiddenOff L depth 0, hiddenOff L depth 1, hiddenOff L depth 2)
    let offI ← varOff L i
    let clo ← compileE L lo
    let chi ← compileE L hi
    let cb ← compileS L (depth + 1) body
    -- lo; hi; count := hi - lo if hi ≥ lo, else 0; k := 0
    let init := setSlot aLo clo ++ setSlot aN chi ++
      setSlot aN (getSlot aN ++ getSlot aLo ++ [i64op .sub, .i64_const 0] ++
        getSlot aN ++ getSlot aLo ++ [.irel .i64 .ge_u, .select]) ++
      setSlot aK [.i64_const 0]
    -- leave when k ≥ count; i := lo + k
    let top := getSlot aK ++ getSlot aN ++ [.irel .i64 .ge_u, .br_if 1] ++
      setSlot offI (getSlot aLo ++ getSlot aK ++ [i64op .add])
    -- k := k + 1; restart
    let next := setSlot aK (getSlot aK ++ [.i64_const 1, i64op .add]) ++ [.br 0]
    return init ++ [.block .none [.loop .none (top ++ cb ++ next)]]
  | .whl c fuel body => do
    if fuel ≥ 2 ^ 64 then throw s!"while fuel {fuel} does not fit 64 bits"
    let aF := hiddenOff L depth 0
    let cc ← compileE L c
    let cb ← compileS L (depth + 1) body
    -- leave when the fuel is 0; take 1 from it; leave when c = 0
    let top := getSlot aF ++ [.ieqz .i64, .br_if 1] ++
      setSlot aF (getSlot aF ++ [.i64_const 1, i64op .sub]) ++ cc ++ [.ieqz .i64, .br_if 1]
    return setSlot aF [.i64_const fuel.toUInt64] ++ [.block .none [.loop .none (top ++ cb ++ [.br 0])]]

/-- Pages of 64 KiB for `n` bytes (at least one). -/
def pagesFor (n : Nat) : Nat := max 1 ((n + pageSize - 1) / pageSize)

/-- The module: `run(base)` runs `s` on the block at `base`; the memory holds the block at
`base = 0`. -/
def compile (L : Layout) (s : Stmt) : M Module := do
  if L.size ≥ 2 ^ 32 then throw s!"a block of {L.size} bytes does not fit the 32-bit address space"
  let body ← compileS L 0 s
  return { types := [runType], funcs := [⟨0, scratchLocals, body⟩],
           mems := [⟨pagesFor L.size, none⟩],
           exports := [⟨"run", .func 0⟩, ⟨"memory", .mem 0⟩] }

/-! ## Measures for the record -/

mutual
/-- Instructions, counting a `block`, `loop` or `if` as one and its bodies' instructions. -/
def countI : Instr → Nat
  | .block _ b | .loop _ b => 1 + countL b
  | .if_ _ t e => 1 + countL t + countL e
  | _ => 1
def countL : List Instr → Nat
  | [] => 0
  | i :: is => countI i + countL is
end

mutual
/-- Instructions `p` accepts, counting inside bodies. -/
def countWhereI (p : Instr → Bool) : Instr → Nat
  | i@(.block _ b) | i@(.loop _ b) => (if p i then 1 else 0) + countWhereL p b
  | i@(.if_ _ t e) => (if p i then 1 else 0) + countWhereL p t + countWhereL p e
  | i => if p i then 1 else 0
def countWhereL (p : Instr → Bool) : List Instr → Nat
  | [] => 0
  | i :: is => countWhereI p i + countWhereL p is
end

def arity : BlockType → Nat
  | .none => 0
  | .val _ => 1

/-- Values an instruction pops and pushes, for the stack's height (structured instructions
are handled by `heightI`). -/
def popPush : Instr → Nat × Nat
  | .drop => (1, 0)
  | .select => (3, 1)
  | .br_if _ => (1, 0)
  | .local_get _ => (0, 1)
  | .local_set _ => (1, 0)
  | .local_tee _ => (1, 1)
  | .i32_load _ | .i64_load _ | .i64_load8_u _ | .i64_load32_u _ => (1, 1)
  | .i32_store _ | .i64_store _ | .i64_store8 _ | .i64_store32 _ => (2, 0)
  | .memory_size | .i32_const _ | .i64_const _ => (0, 1)
  | .iun _ _ | .ieqz _ | .i32_wrap_i64 | .i64_extend_i32_u | .i64_extend_i32_s => (1, 1)
  | .ibin _ _ | .irel _ _ => (2, 1)
  | _ => (0, 0)

mutual
/-- The height after `i` from height `h`, and the largest height on the way. -/
def heightI (h : Nat) : Instr → Nat × Nat
  | .block bt b | .loop bt b =>
    let r := heightL h b
    (h + arity bt, max r.2 (h + arity bt))
  | .if_ bt t e =>
    let rt := heightL (h - 1) t
    let re := heightL (h - 1) e
    (h - 1 + arity bt, max h (max rt.2 (max re.2 (h - 1 + arity bt))))
  | i =>
    let (po, pu) := popPush i
    (h - po + pu, max h (h - po + pu))
def heightL (h : Nat) : List Instr → Nat × Nat
  | [] => (h, h)
  | i :: is =>
    let r := heightI h i
    let r' := heightL r.1 is
    (r'.1, max r.2 r'.2)
end

/-- The largest height of the operand stack in a function body. -/
def maxStack (body : List Instr) : Nat := (heightL 0 body).2

def isDiv : Instr → Bool
  | .ibin _ .div_u | .ibin _ .rem_u | .ibin _ .div_s | .ibin _ .rem_s => true
  | _ => false

def isUnreachable : Instr → Bool
  | .unreachable => true
  | _ => false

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

/-- `mulhi`s in a program's expressions. -/
def mulhisE : Exp → Nat
  | .bin op a b => mulhisE a + mulhisE b + (match op with | .mulhi => 1 | _ => 0)
  | .un _ a => mulhisE a
  | _ => 0

def mulhis : Stmt → Nat
  | .assign _ e | .declassify _ e => mulhisE e
  | .load _ _ i => mulhisE i
  | .store _ i e => mulhisE i + mulhisE e
  | .seq s t => mulhis s + mulhis t
  | .ite c s t => mulhisE c + mulhis s + mulhis t
  | .loop _ lo hi b => mulhisE lo + mulhisE hi + mulhis b
  | .whl c _ b => mulhisE c + mulhis b
  | .skip => 0

/-- Stores in a program. -/
def stores : Stmt → Nat
  | .store _ _ _ => 1
  | .seq s t | .ite _ s t => stores s + stores t
  | .loop _ _ _ b | .whl _ _ b => stores b
  | _ => 0

end WasmEmit
