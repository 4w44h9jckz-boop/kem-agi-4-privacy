import Lean
import Privacy

/-!
# A check: the axioms of every declaration

This file adds no declaration. It fails to build if any declaration of `Privacy.lean` or a module
under `Privacy/` depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`
(the `sorryAx` of `sorry`, for instance), or if the kernel's checking is turned off.
`Axioms.lean` prints the axioms of the named terms one by one; this covers every declaration.
`spec/lean/Checks/Axioms.lean` does the same for the core model.

The pattern follows the `AxiomsCheck.lean` of leanSPHINCS.
-/

open Lean

run_cmd do
  let env ← getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut n := 0
  for h : i in [0:env.header.moduleNames.size] do
    unless env.header.moduleNames[i].getRoot == `Privacy do continue
    for name in env.header.moduleData[i]!.constNames do
      n := n + 1
      for ax in ← collectAxioms name do
        unless std.contains ax do bad := bad.push (name, ax)
  if n == 0 then throwError "no declarations found: the module names have changed"
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
