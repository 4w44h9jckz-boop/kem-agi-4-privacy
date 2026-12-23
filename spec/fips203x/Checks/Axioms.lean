import Lean
import Fips203x

/-!
# A check: the axioms of every declaration

This file adds no axiom and no declaration. It fails to build if any declaration of any module
under `Fips203x/` depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`
(for instance the `sorryAx` of `sorry`, or the `Lean.ofReduceBool` of `native_decide`). The scan
follows each proof into the modules of `spec/kem` and of note 000014 that it uses. It also fails if
one of the theorems the README names is missing, and if the kernel's type checking is turned off.
The pattern is that of `spec/kem/Checks/Axioms.lean`.
-/

open Lean

/-- The theorems the README names. -/
def headline : List Name :=
  [`Fips203x.agrees_512, `Fips203x.agrees_768, `Fips203x.agrees_1024,
   `Fips203x.refuses_512, `Fips203x.refuses_768, `Fips203x.refuses_1024,
   `Fips203x.params_512, `Fips203x.params_768, `Fips203x.params_1024,
   `Fips203x.KeyGen_internal_eq_some, `Fips203x.Encaps_internal_eq_some, `Fips203x.Decaps_internal_eq_some,
   `Fips203x.KeyGen_internal_eq_none, `Fips203x.Encaps_internal_eq_none, `Fips203x.Decaps_internal_eq_none]

run_cmd do
  let env ← getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut count := 0
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m.getRoot == `Fips203x do continue
    for name in env.header.moduleData[i]!.constNames do
      count := count + 1
      for ax in ← collectAxioms name do
        unless std.contains ax do bad := bad.push (name, ax)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice and Quot.sound: {bad.toList}"
  if count == 0 then
    throwError "no declaration found under Fips203x"
  let missing := headline.filter (!env.contains ·)
  unless missing.isEmpty do
    throwError m!"missing theorems: {missing}"

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
