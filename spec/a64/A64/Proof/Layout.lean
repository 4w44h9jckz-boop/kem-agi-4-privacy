import A64.Proof.Basic

/-!
# The layout `compile`'s caller uses satisfies `Layout.WF`
-/

namespace A64.Proof

open Arm64 CT

theorem layout_wf (s : Stmt) (caps : List (Arr × Nat)) : (layout s caps).WF := by
  sorry

theorem layout_nslots (s : Stmt) (caps : List (Arr × Nat)) :
    (layout s caps).nslots = (layout s caps).hidden + 3 * loopDepth s := rfl

end A64.Proof
