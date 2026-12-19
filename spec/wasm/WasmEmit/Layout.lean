import CT.EmitC

/-!
# The layout of the context block

`Layout`, `loopDepth`, `arrays` and `layout` are copied from `spec/a64/A64/Emit.lean` (as
`spec/x86/X64/Emit.lean` copies them), which cannot be imported here: `spec/wasm` depends on
`spec/kem` only. The block is the same on all three targets, so that the invariant of PLAN
13.3's proof (`spec/a64/A64/Proof/Layout.lean`) carries over to the Wasm emitter's.

The block holds one 8-byte slot per variable, in the order the C printer declares them, then
three hidden slots per loop nesting depth, then each array at a fixed byte offset with a fixed
capacity in words.
-/

namespace WasmEmit

open CT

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

end WasmEmit
