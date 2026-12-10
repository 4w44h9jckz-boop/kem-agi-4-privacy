import Lean
import Kem

/-!
# A check: the axioms of every declaration

This file adds no axiom and no declaration. It fails to build if any declaration of any module
under `CT/`, `KemSpec/` or `KemImpl/` depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (for instance the `sorryAx` of `sorry`, or the
`Lean.ofReduceBool` of `native_decide`), with one listed exception: the lemmas below are proved
with `bv_decide`, which adds an axiom per proof stating that its compiled SAT check succeeded.
Each such lemma may depend on its own `bv_decide` axioms, and the theorems listed as built on
them may depend on those; nothing else may. The check also fails if a listed lemma no longer
needs `bv_decide`, so the list stays exact.

The pattern follows the `AxiomsCheck.lean` of leanSPHINCS.
-/

open Lean

/-- The lemmas proved with `bv_decide`. -/
def bvLemmas : List Name :=
  [`CT.eval_isZero, `CT.eval_select_ones, `CT.eval_select_zero, `CT.kyberslash_fix_correct,
   `KemImpl.BIKE.swar_eq, `KemImpl.CSIDH.borrowW_bv, `KemImpl.CSIDH.carryW_bv,
   `KemImpl.HQC.barrett_hqc1_bv, `KemImpl.HQC.barrett_hqc3_bv, `KemImpl.HQC.barrett_hqc5_bv,
   `KemImpl.HQC.gfMulW_bv, `KemImpl.McEliece.gfMul13_correct, `KemImpl.McEliece.gfMul_correct,
   `KemImpl.NTRUCommon.barrett_fix, `KemImpl.NTRUCommon.cswap_word]

/-- The theorems that use those lemmas, and so their axioms. -/
def onBvLemmas : List Name :=
  [`KemImpl.BIKE.popcount_eq, `KemImpl.CSIDH.borrowW_spec, `KemImpl.CSIDH.carryW_spec,
   `KemImpl.HQC.exec_gfMulS, `KemImpl.HQC.gfMulW_eq, `KemImpl.HQC.run_barrettE_hqc1,
   `KemImpl.HQC.run_barrettE_hqc3, `KemImpl.HQC.run_barrettE_hqc5,
   `KemImpl.NTRUCommon.barrett_word, `KemImpl.NTRUCommon.run_cswap,
   `KemImpl.NTRUCommon.run_divmodC, `KemImpl.NTRUCommon.run_freeze, `KemImpl.NTRUCommon.run_modC]

/-- The lemma a `bv_decide` axiom belongs to: `L` for `L._native.bv_decide.ax_…`. -/
def bvOwner? (ax : Name) : Option Name :=
  match ax with
  | .str (.str (.str l "_native") "bv_decide") s => if s.startsWith "ax_" then some l else none
  | _ => none

run_cmd do
  let env ← getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut usesBv : Array Name := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless [`CT, `KemSpec, `KemImpl].contains m.getRoot do continue
    for name in env.header.moduleData[i]!.constNames do
      -- `bv_decide`'s own axioms are declarations too: allowed for the listed lemmas only.
      if let some l := bvOwner? name then
        unless bvLemmas.contains l do bad := bad.push (name, name)
        continue
      for ax in ← collectAxioms name do
        if std.contains ax then continue
        match bvOwner? ax with
        | some l =>
          if (bvLemmas.contains name && l == name) || (onBvLemmas.contains name && bvLemmas.contains l) then
            usesBv := usesBv.push name
          else bad := bad.push (name, ax)
        | none => bad := bad.push (name, ax)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound and the listed bv_decide lemmas: {bad.toList}"
  let stale := (bvLemmas ++ onBvLemmas).filter (!usesBv.contains ·)
  unless stale.isEmpty do
    throwError m!"listed as using bv_decide, but do not (or do not exist): {stale}"

/-! ## The kernel checks every proof

The `check` of each program runs in the kernel (`decide +kernel`). This fails if the options of
the lakefile, or the command line, turn the kernel's type checking off. -/

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "debug.skipKernelTC is set: the kernel does not check the proofs"
