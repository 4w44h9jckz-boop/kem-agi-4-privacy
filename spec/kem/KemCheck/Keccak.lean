import KemSpec.Keccak
import KemImpl.Keccak

/-! Check the SHA-3/SHAKE spec and the constant-time implementation on `vectors/keccak.json`. -/

open KemSpec Lean

def runImpl (prog : Bytes → CT.Stmt) (m : Bytes) (outLen : Nat) : Bytes :=
  let σ := CT.State.ofInputs [] [("in", m.toWords)]
  Bytes.ofWords ((CT.run (prog m) σ).take "out" outLen)

def main (args : List String) : IO UInt32 := do
  let path := args.headD "vectors/keccak.json"
  let j ← loadJson path
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  let mut ok := true
  for (vj, i) in vs.zipIdx do
    let m ← IO.ofExcept (Json.hexField vj "msg")
    let e256 ← IO.ofExcept (Json.hexField vj "sha3_256")
    let e512 ← IO.ofExcept (Json.hexField vj "sha3_512")
    let e128 ← IO.ofExcept (Json.hexField vj "shake128_500")
    let es256 ← IO.ofExcept (Json.hexField vj "shake256_300")
    let n := m.size
    let specOk := Keccak.sha3_256 m == e256 && Keccak.sha3_512 m == e512 &&
      Keccak.shake128 m 500 == e128 && Keccak.shake256 m 300 == es256
    let implOk :=
      runImpl (fun _ => KemImpl.Keccak.sha3_256 "h_" "in" 0 n "out" 0) m 32 == e256 &&
      runImpl (fun _ => KemImpl.Keccak.sha3_512 "h_" "in" 0 n "out" 0) m 64 == e512 &&
      runImpl (fun _ => KemImpl.Keccak.shake128 "h_" "in" 0 n "out" 0 500) m 500 == e128 &&
      runImpl (fun _ => KemImpl.Keccak.shake256 "h_" "in" 0 n "out" 0 300) m 300 == es256
    ok := (← report s!"keccak spec vector {i} (len {n})" specOk) && ok
    ok := (← report s!"keccak impl vector {i} (len {n})" implOk) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
