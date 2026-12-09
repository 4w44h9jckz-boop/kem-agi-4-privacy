import KemSpec.SHA512
import KemSpec.NTRU
import KemSpec.NTRUPrime
import KemImpl.SHA512
import KemImpl.NTRUPrime
import KemImpl.NTRU

/-! Check SHA-512, NTRU and Streamlined NTRU Prime against their vectors. -/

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

/-- One KEM vector. -/
structure Vec where
  keygenRand : Array Bytes
  encapsRand : Array Bytes
  pk : Bytes
  sk : Bytes
  ct : Bytes
  ss : Bytes
  ctBad : Bytes
  ssBad : Bytes

def loadVecs (path : System.FilePath) : IO (Array Vec) := do
  let j ← loadJson path
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  vs.mapM fun vj => IO.ofExcept do
    pure {
      keygenRand := ← Json.hexList vj "keygen_rand", encapsRand := ← Json.hexList vj "encaps_rand",
      pk := ← Json.hexField vj "pk", sk := ← Json.hexField vj "sk", ct := ← Json.hexField vj "ct",
      ss := ← Json.hexField vj "ss", ctBad := ← Json.hexField vj "ct_bad",
      ssBad := ← Json.hexField vj "ss_bad" }

/-- The four checks for one vector, given keygen, encaps and decaps. -/
def checkKem (label : String) (v : Vec) (keygen : Option (Bytes × Bytes))
    (encaps : Bytes × Bytes) (decaps : Bytes → Bytes) : IO Bool := do
  let mut ok := true
  ok := (← report s!"{label} keygen" (keygen == some (v.pk, v.sk))) && ok
  ok := (← report s!"{label} encaps" (encaps == (v.ct, v.ss))) && ok
  ok := (← report s!"{label} decaps" (decaps v.ct == v.ss)) && ok
  ok := (← report s!"{label} decaps (implicit rejection)" (decaps v.ctBad == v.ssBad)) && ok
  return ok

def checkNtruSpec (dir : System.FilePath) (P : NTRU.Params) : IO Bool := do
  let vs ← loadVecs (dir / s!"{P.name}.json")
  let mut ok := true
  for (v, i) in vs.zipIdx do
    let kg := match v.keygenRand.toList with
      | [fg, prf] => some (NTRU.keyPair P fg prf)
      | _ => none
    ok := (← checkKem s!"{P.name} spec vector {i}" v kg (NTRU.encapsulate P v.pk v.encapsRand[0]!)
      (NTRU.decapsulate P v.sk)) && ok
  return ok

def checkNtruPrimeSpec (dir : System.FilePath) (P : NTRUPrime.Params) : IO Bool := do
  let vs ← loadVecs (dir / s!"{P.name}.json")
  let mut ok := true
  for (v, i) in vs.zipIdx do
    ok := (← checkKem s!"{P.name} spec vector {i}" v (NTRUPrime.keyGen P v.keygenRand.toList)
      (NTRUPrime.encap P v.pk v.encapsRand[0]!) (NTRUPrime.decap P v.sk)) && ok
  return ok

/-- Run a program on byte-array inputs and read byte-array outputs. -/
def runBytes (prog : CT.Stmt) (ins : List (String × Bytes)) (outs : List (String × Nat)) :
    List Bytes :=
  let σ := CT.run prog (CT.State.ofInputs [] (ins.map fun (a, b) => (a, b.toWords)))
  outs.map fun (a, n) => Bytes.ofWords (σ.take a n)

def pair : List Bytes → Option (Bytes × Bytes)
  | [a, b] => some (a, b)
  | _ => none

def concatAll (bs : Array Bytes) : Bytes := bs.foldl (· ++ ·) ByteArray.empty

def timed {α} (label : String) (x : Unit → IO α) : IO α := do
  let t0 ← IO.monoMsNow
  let r ← x ()
  let t1 ← IO.monoMsNow
  IO.println s!"  [{label}: {t1 - t0} ms]"
  return r

def checkNtruPrimeImpl (dir : System.FilePath) (P : NTRUPrime.Params) : IO Bool := do
  let vs ← loadVecs (dir / s!"{P.name}.json")
  let mut ok := true
  for (v, i) in vs.zipIdx do
    let kg ← timed "keygen" fun _ => pure <|
      pair (runBytes (KemImpl.NTRUPrime.keygen P) [("rand", concatAll v.keygenRand)]
        [("pk", KemImpl.NTRUPrime.pkBytes), ("sk", v.sk.size)])
    let en ← timed "encaps" fun _ => pure <|
      (pair (runBytes (KemImpl.NTRUPrime.encaps P) [("pk", v.pk), ("rand", v.encapsRand[0]!)]
        [("ct", KemImpl.NTRUPrime.ctBytes), ("ss", 32)])).getD (.empty, .empty)
    let de := fun ct =>
      (runBytes (KemImpl.NTRUPrime.decaps P) [("sk", v.sk), ("ct", ct)] [("ss", 32)]).headD .empty
    ok := (← checkKem s!"{P.name} impl vector {i}" v kg en de) && ok
  return ok

def checkNtruImpl (dir : System.FilePath) (P : NTRU.Params) : IO Bool := do
  let vs ← loadVecs (dir / s!"{P.name}.json")
  let mut ok := true
  for (v, i) in vs.zipIdx do
    let kg ← timed "keygen" fun _ => pure <|
      pair (runBytes (KemImpl.NTRU.keygen P) [("rand", concatAll v.keygenRand)]
        [("pk", P.kemPublicKeyBytes), ("sk", P.kemPrivateKeyBytes)])
    let en ← timed "encaps" fun _ => pure <|
      (pair (runBytes (KemImpl.NTRU.encaps P) [("pk", v.pk), ("rand", v.encapsRand[0]!)]
        [("ct", P.kemCiphertextBytes), ("ss", 32)])).getD (.empty, .empty)
    let de := fun ct =>
      (runBytes (KemImpl.NTRU.decaps P) [("sk", v.sk), ("ct", ct)] [("ss", 32)]).headD .empty
    ok := (← checkKem s!"{P.name} impl vector {i}" v kg en de) && ok
  return ok

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := (args.filter (!·.startsWith "--")).headD defaultDir
  let mut ok := true
  ok := (← checkSha512 (dir / ".." / "sha512.json")) && ok
  ok := (← checkNtruPrimeSpec dir NTRUPrime.sntrup761) && ok
  if !args.contains "--skip-sntrup" then
    ok := (← checkNtruPrimeImpl dir NTRUPrime.sntrup761) && ok
  for P in [NTRU.hps2048509, NTRU.hps2048677, NTRU.hps4096821, NTRU.hrss701] do
    ok := (← checkNtruSpec dir P) && ok
    ok := (← checkNtruImpl dir P) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
