import WasmEmit.Emit

/-!
# A second emitter: the variables in Wasm locals (PLAN 14.8)

`compileL` turns a program of `spec/kem`'s language into a module of the same shape as
`compile` does (`WasmEmit/Emit.lean`): one function `run(base : i32)`, exported as `"run"`, and
one memory, exported as `"memory"`, with the same context block at `base`. The arrays stay in
the block, at the offsets and with the capacities of the layout, and are read and written as
`compile` does (`loadAt`, the store with its `unreachable`, the `/` and `%` guard, `mulhiCode`).
What changes is where the variables live while the function runs:

- Slot `k` of the block (a variable's slot, or a hidden slot of a loop) is the `i64` local
  `5 + k` (`slotLocal`). Locals 0 to 4 are as in `compile`: `base`, then `idx`, `opA`, `opB`
  and `tmp`. The function declares `4 + nslots` locals of type `i64` (`localsL`).
- The *prologue* loads each variable's slot from the block into its local
  (`local.get 0; i64.load 8k; local.set (5 + k)` for each `k` below `hidden`), and the
  *epilogue* stores each variable's local back to its slot (`local.get 0; local.get (5 + k);
  i64.store 8k`). So the block holds the IR state before and after the call as it does for
  `compile`, and the harness (`run.mjs`, `v8.py`) runs both kinds of module the same way. The
  hidden slots are neither loaded nor stored: each loop sets its own before it reads them.
- Reading `x` is `local.get`, writing it is `local.set`; the loop counters and the remaining
  fuel of a `while` loop are locals too. Between the prologue and the epilogue, the only memory
  accesses are the arrays' loads and stores.

`compileL` fails with a message when the block does not fit the 32-bit address space, as
`compile` does, and when the function would have more than 50,000 locals, V8's limit.
-/

namespace WasmEmit

open CT Wasm

/-- The local that holds slot `k` of the block. -/
def slotLocal (k : Nat) : Nat := 5 + k

/-- The local of a variable. -/
def varLocal (L : Layout) (x : Var) : M Nat :=
  match L.slots[x]? with
  | some k => .ok (slotLocal k)
  | none => .error s!"variable {x} has no slot"

/-- The local of hidden slot `k` of loop nesting depth `depth`. -/
def hiddenLocal (L : Layout) (depth k : Nat) : Nat := slotLocal (L.hidden + 3 * depth + k)

/-- The function's locals beyond its parameter: the four scratch locals and one per slot. -/
def localsL (L : Layout) : List ValType := List.replicate (4 + L.nslots) .i64

/-- The most locals `compileL` gives a function: V8 refuses a function with more than 50,000. -/
def maxLocals : Nat := 50000

/-! ## Expressions and statements -/

/-- Evaluate `e`, leaving its value on the operand stack. -/
def compileEL (L : Layout) : Exp → M (List Instr)
  | .const w => return [.i64_const w]
  | .var x => return [.local_get (← varLocal L x)]
  | .bin op a b => return (← compileEL L a) ++ (← compileEL L b) ++ binOp op
  | .un .not a => return (← compileEL L a) ++ [.i64_const 0xffffffffffffffff, i64op .xor]
  | .un .neg a => return .i64_const 0 :: (← compileEL L a) ++ [i64op .sub]

/-- The code of a `for` loop before its `block`, with its hidden locals `aLo`, `aN`, `aK`:
`lo`, `hi`, the count `hi - lo` (0 if `hi < lo`), and `k := 0`. -/
def loopInitL (aLo aN aK : Nat) (clo chi : List Instr) : List Instr :=
  clo ++ [.local_set aLo] ++ chi ++ [.local_set aN] ++
    [.local_get aN, .local_get aLo, i64op .sub, .i64_const 0, .local_get aN, .local_get aLo,
     .irel .i64 .ge_u, .select, .local_set aN, .i64_const 0, .local_set aK]

/-- The start of each iteration: leave when `k ≥ count`, then `i := lo + k`. -/
def loopTopL (aLo aN aK xi : Nat) : List Instr :=
  [.local_get aK, .local_get aN, .irel .i64 .ge_u, .br_if 1,
   .local_get aLo, .local_get aK, i64op .add, .local_set xi]

/-- The end of each iteration: `k := k + 1`, and back to the start. -/
def loopNextL (aK : Nat) : List Instr :=
  [.local_get aK, .i64_const 1, i64op .add, .local_set aK, .br 0]

/-- The start of each round of a `while` loop: leave when the fuel is 0, take 1 from it, and
leave when the condition is 0. -/
def whlTopL (aF : Nat) (cc : List Instr) : List Instr :=
  [.local_get aF, .ieqz .i64, .br_if 1, .local_get aF, .i64_const 1, i64op .sub,
   .local_set aF] ++ cc ++ [.ieqz .i64, .br_if 1]

/-- The code of a statement at loop nesting depth `depth`. -/
def compileSL (L : Layout) (depth : Nat) : Stmt → M (List Instr)
  | .skip => return []
  | .assign x e => return (← compileEL L e) ++ [.local_set (← varLocal L x)]
  | .declassify x e => return (← compileEL L e) ++ [.local_set (← varLocal L x)]
  | .load x a i => do
    let (o, cap) ← arrInfo L a
    return (← compileEL L i) ++ [.local_set idx] ++ loadAt o cap ++ [.local_set (← varLocal L x)]
  | .store a i e => do
    let (o, cap) ← arrInfo L a
    return (← compileEL L i) ++ [.local_set idx] ++ elemAddr [.local_get idx] ++
      (← compileEL L e) ++
      [.local_get idx, .i64_const cap.toUInt64, .irel .i64 .ge_u, .if_ .none [.unreachable] [],
       .i64_store (word o)]
  | .seq s t => return (← compileSL L depth s) ++ (← compileSL L depth t)
  | .ite c s t => do
    return (← compileEL L c) ++
      [.i64_const 0, .irel .i64 .ne, .if_ .none (← compileSL L depth s) (← compileSL L depth t)]
  | .loop i lo hi body => do
    let xi ← varLocal L i
    let clo ← compileEL L lo
    let chi ← compileEL L hi
    let cb ← compileSL L (depth + 1) body
    let (aLo, aN, aK) := (hiddenLocal L depth 0, hiddenLocal L depth 1, hiddenLocal L depth 2)
    return loopInitL aLo aN aK clo chi ++
      [.block .none [.loop .none (loopTopL aLo aN aK xi ++ cb ++ loopNextL aK)]]
  | .whl c fuel body => do
    if fuel ≥ 2 ^ 64 then throw s!"while fuel {fuel} does not fit 64 bits"
    let aF := hiddenLocal L depth 0
    let cc ← compileEL L c
    let cb ← compileSL L (depth + 1) body
    return [.i64_const fuel.toUInt64, .local_set aF,
      .block .none [.loop .none (whlTopL aF cc ++ cb ++ [.br 0])]]

/-! ## The prologue and the epilogue -/

/-- Load slot `k` of the block into its local. -/
def loadSlot (k : Nat) : List Instr :=
  [.local_get base, .i64_load (word (8 * k)), .local_set (slotLocal k)]

/-- Store the local of slot `k` into the block. -/
def storeSlot (k : Nat) : List Instr :=
  [.local_get base, .local_get (slotLocal k), .i64_store (word (8 * k))]

/-- The variables' slots into their locals, in slot order. -/
def prologue (L : Layout) : List Instr := (List.range L.hidden).flatMap loadSlot

/-- The variables' locals into their slots, in slot order. -/
def epilogue (L : Layout) : List Instr := (List.range L.hidden).flatMap storeSlot

/-- The module: `run(base)` loads the variables, runs `s` and stores the variables back. -/
def compileL (L : Layout) (s : Stmt) : M Module := do
  if L.size ≥ 2 ^ 32 then throw s!"a block of {L.size} bytes does not fit the 32-bit address space"
  if 4 + L.nslots > maxLocals then
    throw s!"{L.nslots} slots need {4 + L.nslots} locals, more than {maxLocals}"
  let body ← compileSL L 0 s
  return { types := [runType], funcs := [⟨0, localsL L, prologue L ++ body ++ epilogue L⟩],
           mems := [⟨pagesFor L.size, none⟩],
           exports := [⟨"run", .func 0⟩, ⟨"memory", .mem 0⟩] }

end WasmEmit
