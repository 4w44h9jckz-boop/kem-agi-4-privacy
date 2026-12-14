-- What the printer's helpers must compute, stated in the terms of the IR they serve.
--
-- spec/kem/CT/Lang.lean defines the IR's operations on `UInt64`:
--   BinOp.apply .div a b = a / b     (Lean: a / 0 = 0)
--   BinOp.apply .mod a b = a % b     (Lean: a % 0 = a)
-- and CT/EmitRust.lean prints them as `ct_div(a, b)` and `ct_mod(a, b)`, and prints every array
-- index `i` as `ix(i)`. This file states that the Rust helpers in spec/kem/rust/src/ct.rs compute
-- those values for every input, return normally and do not diverge; and that `ix` returns its
-- argument unchanged on x86-64, where `usize` has 64 bits.
--
-- Bodies are named by their capture identity, so the statement cannot silently attach to the
-- wrong function.
module
prelude
public import Trusted.MirSemantics
public import Init.Data.UInt.Basic

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- A Rust `u64` as the MIR model stores it: width 64, unsigned, the value in a 128-bit payload. -/
def u64 (x : UInt64) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 x.toNat⟩

/-- A Rust `usize` on x86-64. -/
def usz (x : UInt64) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 x.toNat⟩

/-- The capture identity of body `i`, if there is one. -/
noncomputable def identityAt (program : Program) (i : Nat) : Option String :=
  match Trusted.MirSemantics.getElem? program.bodies i with
  | some body => some body.identity
  | none => none

/-- Body `i` is the function `name`; called on `args` it returns `out` and does not diverge. -/
noncomputable def returns (program : Program) (i : Nat) (name : String) (args : List Val)
    (out : Val) : Prop :=
  let entry := entryProgForBody program i
  let call : Query := { args := args }
  identityAt program i = some name ∧
    Behavior entry call (.returned ⟨out, ⟨[]⟩⟩) ∧ ¬ Diverges entry call

noncomputable def property (program : Program) : Prop :=
  (∀ i : UInt64, returns program 0 "rust-path-v1::ct::ix" [u64 i] (usz i)) ∧
  (∀ a b : UInt64, returns program 1 "rust-path-v1::ct::ct_div" [u64 a, u64 b] (u64 (a / b))) ∧
  (∀ a b : UInt64, returns program 2 "rust-path-v1::ct::ct_mod" [u64 a, u64 b] (u64 (a % b)))

noncomputable def specs : Specs := ⟨fun _ _ => True, property⟩

end Spec

end
