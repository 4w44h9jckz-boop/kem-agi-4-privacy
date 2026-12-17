import Lean
import Descriptor

/-!
# A check: the axioms of every declaration

This file adds no declaration. It fails to build if any declaration of the `Descriptor` library
(the module `Descriptor` and every module under it) depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (the `sorryAx` of `sorry`, or the `Lean.ofReduceBool` of
`native_decide`, for instance), or if the kernel's checking is turned off.

The pattern follows `spec/lean/Checks/Axioms.lean`.
-/

open Lean

run_cmd do
  let env ← getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut n := 0
  let mut mods := 0
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m == `Descriptor || (`Descriptor).isPrefixOf m do continue
    mods := mods + 1
    for name in env.header.moduleData[i]!.constNames do
      n := n + 1
      for ax in ← collectAxioms name do
        unless std.contains ax do bad := bad.push (name, ax)
  if n == 0 || mods < 9 then
    throwError "too few declarations or modules found: the module names have changed"
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
