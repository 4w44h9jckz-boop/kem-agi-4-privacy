import Lean
-- inventory.py prepends an import of every module under CT/, KemSpec/ and KemImpl/.

/-!
Print, for every theorem in the `CT`, `KemSpec` and `KemImpl` modules, the axioms it rests on, as
JSON lines. `kind` is `constant_time` when the statement is `CT.ConstantTime …`, `relaxed` when it
is `ct_sound`'s `Related` form, and `other` otherwise.
-/

open Lean Meta Elab Command

def ourModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    let r := m.getRoot
    r == `CT || r == `KemSpec || r == `KemImpl
  | none => false

def kindOf (ty : Expr) : MetaM String := do
  forallTelescope ty fun _ body => do
    let body ← whnfR body
    match body.getAppFn.constName? with
    | some ``CT.ConstantTime => pure "constant_time"
    | some ``CT.Related => pure "relaxed"
    | _ => pure "other"

elab "#inventory" : command => do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if ourModule env n && !n.isInternal then names := names.push n
  names := names.qsort (·.toString < ·.toString)
  for n in names do
    let axs ← Lean.collectAxioms n
    let ci := (env.find? n).get!
    let k ← liftTermElabM (kindOf ci.type)
    let mod := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    let j := Json.mkObj [("theorem", toJson n.toString), ("module", toJson mod.toString),
      ("kind", toJson k), ("axioms", toJson ((axs.map (·.toString)).qsort (· < ·)))]
    logInfo j.compress

#inventory
