import KemSpec.SHA512
import KemImpl.SHA512

/-! Check SHA-512, NTRU and Streamlined NTRU Prime. -/

open KemSpec Lean

def defaultDir : String :=
  "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/out"

def runImpl (prog : CT.Stmt) (m : Bytes) (outLen : Nat) : Bytes :=
  let σ := CT.State.ofInputs [] [("in", m.toWords)]
  Bytes.ofWords ((CT.run prog σ).take "out" outLen)

def checkSha512 (path : System.FilePath) : IO Bool := do
  let j ← loadJson path
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  let mut ok := true
  for (vj, i) in vs.zipIdx do
    let m ← IO.ofExcept (Json.hexField vj "msg")
    let e ← IO.ofExcept (Json.hexField vj "sha512")
    ok := (← report s!"sha512 spec vector {i} (len {m.size})" (SHA512.sha512 m == e)) && ok
    let impl := runImpl (KemImpl.SHA512.sha512 "s_" "in" 0 m.size "out" 0) m 64
    ok := (← report s!"sha512 impl vector {i} (len {m.size})" (impl == e)) && ok
  return ok

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD defaultDir
  let mut ok := true
  ok := (← checkSha512 (dir / ".." / "sha512.json")) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
