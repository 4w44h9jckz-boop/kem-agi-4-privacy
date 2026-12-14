-- Probe only: a trivial contract (Profile v2), so that a run records what capture admits.
module
prelude
public import Trusted.MirSemantics
@[expose] public section
namespace Spec
open Trusted.MirAst Trusted.MirSemantics
def specs : SpecsV2 := ⟨fun _ _ => True, fun _ => True⟩
end Spec
end
