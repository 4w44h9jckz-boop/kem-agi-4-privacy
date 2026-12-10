import CT.Check

/-!
# Inferring a policy

`infer p s` starts from `p` and drops every public variable or array that receives data from
something not public, until nothing changes. Declassified variables stay public. It is used to
ask whether a program would still pass `check` with fewer inputs public (`check-recipient`),
and `analysis/recipient_policies.py` uses it to write the policies that `KemImpl/RecipientKey.lean`
passes to `check`. Nothing is proved about `infer`, and nothing needs to be: those theorems'
statements do not mention the policy, which only has to make `check` succeed.
-/

namespace CT.Infer

def varsE : Exp → List Var
  | .const _ => []
  | .var x => [x]
  | .bin _ a b => varsE a ++ varsE b
  | .un _ a => varsE a

/-- One pass of the inference: drop what receives non-public data. -/
def step (p : Policy) : Stmt → Policy
  | .assign x e => if p.pv x && !expPub p e then ⟨p.pubVars.erase x, p.pubArrs⟩ else p
  | .load x a i =>
    if p.pv x && !(p.pa a && expPub p i) then ⟨p.pubVars.erase x, p.pubArrs⟩ else p
  | .store a i e =>
    if p.pa a && !(expPub p i && expPub p e) then ⟨p.pubVars, p.pubArrs.erase a⟩ else p
  | .loop i lo hi b =>
    let p := if p.pv i && !(expPub p lo && expPub p hi) then ⟨p.pubVars.erase i, p.pubArrs⟩ else p
    step p b
  | .seq s t => step (step p s) t
  | .ite _ s t => step (step p s) t
  | .whl _ _ b => step p b
  | .skip | .declassify _ _ => p

def size (p : Policy) : Nat := p.pubVars.length + p.pubArrs.length

/-- Iterate `step` until nothing changes, at most `n` times. Structural recursion, so that the
kernel can evaluate it. -/
def inferN : Nat → Policy → Stmt → Policy
  | 0, p, _ => p
  | n + 1, p, s =>
    let q := step p s
    if size q == size p then q else inferN n q s

/-- Iterate `step` until nothing changes (each round drops at least one name). -/
def infer (p : Policy) (s : Stmt) : Policy := inferN (size p + 1) p s

end CT.Infer
