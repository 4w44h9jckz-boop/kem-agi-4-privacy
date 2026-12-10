import KemCheck.Progs

/-!
Run the checker on one parameter set of each family under both leakage models. Under
`LeakModel.std` every program must pass: these are the programs the constant-time theorems
are about, so a FAIL line means the theorem statements and this list disagree. Under
`LeakModel.mulVar` (a multiplier whose timing depends on its operands) the result is printed
as a NOTE: it says which programs would also be constant time on such a core.

The checker runs compiled here, not in the kernel; the theorems are the kernel's result.
-/

open CT

/-! ## `--review`: what a reviewer has to check by hand

`check` verifies everything that flows into a public variable or array, so a reviewer only needs
the arrays the policy calls public that the program never writes (its public inputs) and the
variables it declassifies. `--review` prints them as a markdown table (used in `REVIEW.md`). -/

def declassVars : Stmt → List Var
  | .seq s t | .ite _ s t => declassVars s ++ declassVars t
  | .loop _ _ _ b | .whl _ _ b => declassVars b
  | .declassify x _ => [x]
  | _ => []

def storedArrs : Stmt → List Arr
  | .seq s t | .ite _ s t => storedArrs s ++ storedArrs t
  | .loop _ _ _ b | .whl _ _ b => storedArrs b
  | .store a _ _ => [a]
  | _ => []

def codeList (l : List String) : String :=
  if l.isEmpty then "none" else ", ".intercalate (l.map fun x => s!"`{x}`")

def reviewTable : List String :=
  ["| Program | Public inputs | Public arrays it writes | Declassified |", "|---|---|---|---|"] ++
  progs.map fun (name, pol, s) =>
    let st := (storedArrs s).eraseDups
    s!"| {name} | {codeList (pol.pubArrs.filter (!st.contains ·))} | " ++
      s!"{codeList (pol.pubArrs.filter (st.contains ·))} | {codeList (declassVars s).eraseDups} |"

def main (args : List String) : IO UInt32 := do
  if args == ["--review"] then
    for l in reviewTable do IO.println l
    return 0
  let mut ok := true
  for (name, pol, s) in progs do
    let std := check .std pol s
    IO.println s!"{if std then "PASS" else "FAIL"} {name}: check .std accepts"
    IO.println s!"NOTE {name}: check .mulVar {if check .mulVar pol s then "accepts" else "rejects"}"
    (← IO.getStdout).flush
    ok := ok && std
  return if ok then 0 else 1
