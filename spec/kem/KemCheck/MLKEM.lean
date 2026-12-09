import KemSpec.MLKEM

/-! Check the ML-KEM specification against the liboqs vectors and, when given, the NIST ACVP
vectors. -/

open KemSpec Lean

namespace KemCheck.MLKEM
open KemSpec.MLKEM

def defaultDir : String :=
  "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/out"

/-- One liboqs vector: `keygen_rand` is the single 64-byte request `d ‖ z`, `encaps_rand` the
single 32-byte request `m`. -/
def checkSpecVector (p : Params) (vj : Json) (i : Nat) : IO Bool := do
  let kr ← IO.ofExcept (Json.hexList vj "keygen_rand")
  let er ← IO.ofExcept (Json.hexList vj "encaps_rand")
  let pk ← IO.ofExcept (Json.hexField vj "pk")
  let sk ← IO.ofExcept (Json.hexField vj "sk")
  let ct ← IO.ofExcept (Json.hexField vj "ct")
  let ss ← IO.ofExcept (Json.hexField vj "ss")
  let ctBad ← IO.ofExcept (Json.hexField vj "ct_bad")
  let ssBad ← IO.ofExcept (Json.hexField vj "ss_bad")
  let rnd := kr[0]!
  let d := rnd.extract 0 32
  let z := rnd.extract 32 64
  let m := er[0]!
  let mut ok := true
  ok := (← report s!"{p.name} spec vector {i}: randomness is d ‖ z (64 bytes) and m (32 bytes)"
    (kr.size == 1 && rnd.size == 64 && er.size == 1 && m.size == 32)) && ok
  let kg := keyGen p d z
  ok := (← report s!"{p.name} spec vector {i}: keygen" (kg == some (pk, sk))) && ok
  ok := (← report s!"{p.name} spec vector {i}: encaps" (encaps p pk m == some (ss, ct))) && ok
  ok := (← report s!"{p.name} spec vector {i}: decaps" (decaps p sk ct == some ss)) && ok
  ok := (← report s!"{p.name} spec vector {i}: decaps (implicit rejection)"
    (decaps p sk ctBad == some ssBad)) && ok
  return ok

def checkFile (p : Params) (dir : String) : IO Bool := do
  let j ← loadJson s!"{dir}/{p.name}.json"
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  let mut ok := true
  for (vj, i) in vs.zipIdx do
    ok := (← checkSpecVector p vj i) && ok
  return ok

/-! ## NIST ACVP vectors (`internalProjection.json` of ML-KEM-keyGen-FIPS203 and
ML-KEM-encapDecap-FIPS203) -/

def paramsByName (s : String) : Option Params := allParams.find? (·.name == s)

def checkAcvpKeyGen (path : String) : IO Bool := do
  let j ← loadJson path
  let groups ← IO.ofExcept (j.getObjValAs? (Array Json) "testGroups")
  let mut ok := true
  for g in groups do
    let ps ← IO.ofExcept (g.getObjValAs? String "parameterSet")
    let some p := paramsByName ps | throw (IO.userError s!"unknown parameter set {ps}")
    let tests ← IO.ofExcept (g.getObjValAs? (Array Json) "tests")
    let mut pass := 0
    for t in tests do
      let d ← IO.ofExcept (Json.hexField t "d")
      let z ← IO.ofExcept (Json.hexField t "z")
      let ek ← IO.ofExcept (Json.hexField t "ek")
      let dk ← IO.ofExcept (Json.hexField t "dk")
      if keyGenInternal p d z == (ek, dk) then pass := pass + 1
    ok := (← report s!"{p.name} spec ACVP keyGen: {pass}/{tests.size}" (pass == tests.size)) && ok
  return ok

def checkAcvpEncapDecap (path : String) : IO Bool := do
  let j ← loadJson path
  let groups ← IO.ofExcept (j.getObjValAs? (Array Json) "testGroups")
  let mut ok := true
  for g in groups do
    let ps ← IO.ofExcept (g.getObjValAs? String "parameterSet")
    let fn ← IO.ofExcept (g.getObjValAs? String "function")
    let some p := paramsByName ps | throw (IO.userError s!"unknown parameter set {ps}")
    let tests ← IO.ofExcept (g.getObjValAs? (Array Json) "tests")
    let mut pass := 0
    for t in tests do
      let good ← match fn with
        | "encapsulation" => do
          let ek ← IO.ofExcept (Json.hexField t "ek")
          let m ← IO.ofExcept (Json.hexField t "m")
          let c ← IO.ofExcept (Json.hexField t "c")
          let k ← IO.ofExcept (Json.hexField t "k")
          pure (encapsInternal p ek m == (k, c) && encaps p ek m == some (k, c))
        | "decapsulation" => do
          let dk ← IO.ofExcept (Json.hexField t "dk")
          let c ← IO.ofExcept (Json.hexField t "c")
          let k ← IO.ofExcept (Json.hexField t "k")
          pure (decapsInternal p dk c == k && decaps p dk c == some k)
        | "encapsulationKeyCheck" => do
          let ek ← IO.ofExcept (Json.hexField t "ek")
          let exp ← IO.ofExcept (t.getObjValAs? Bool "testPassed")
          pure (checkEncapsKey p ek == exp)
        | "decapsulationKeyCheck" => do
          let dk ← IO.ofExcept (Json.hexField t "dk")
          let exp ← IO.ofExcept (t.getObjValAs? Bool "testPassed")
          pure (checkDecapsInput p dk (ByteArray.mk (Array.replicate p.ctLen 0)) == exp)
        | _ => throw (IO.userError s!"unknown function {fn}")
      if good then pass := pass + 1
    ok := (← report s!"{p.name} spec ACVP {fn}: {pass}/{tests.size}" (pass == tests.size)) && ok
  return ok

end KemCheck.MLKEM

open KemCheck.MLKEM KemSpec.MLKEM in
/-- `check-mlkem [vector dir] [--acvp dir]` -/
def main (args : List String) : IO UInt32 := do
  let (acvp, rest) : Option String × List String :=
    match args with
    | "--acvp" :: d :: r => (some d, r)
    | a :: "--acvp" :: d :: r => (some d, a :: r)
    | _ => (none, args)
  let dir := rest.headD defaultDir
  let mut ok := true
  for p in allParams do
    ok := (← checkFile p dir) && ok
  if let some d := acvp then
    ok := (← checkAcvpKeyGen s!"{d}/keyGen.internalProjection.json") && ok
    ok := (← checkAcvpEncapDecap s!"{d}/encapDecap.internalProjection.json") && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
