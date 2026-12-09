import KemSpec.BIKE
import KemImpl.BIKE

/-! Check the BIKE specification (and the constant-time implementation) on the liboqs vectors. -/

open KemSpec Lean

def defaultDir : String :=
  "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/out"

structure Vec where
  kr : Bytes
  er : Bytes
  pk : Bytes
  sk : Bytes
  ct : Bytes
  ss : Bytes
  ctBad : Bytes
  ssBad : Bytes

def Vec.ofJson (j : Json) : Except String Vec := do
  let kr ← Json.hexList j "keygen_rand"
  let er ← Json.hexList j "encaps_rand"
  return {
    kr := kr.foldl (· ++ ·) ByteArray.empty, er := er.foldl (· ++ ·) ByteArray.empty,
    pk := ← Json.hexField j "pk", sk := ← Json.hexField j "sk", ct := ← Json.hexField j "ct",
    ss := ← Json.hexField j "ss", ctBad := ← Json.hexField j "ct_bad", ssBad := ← Json.hexField j "ss_bad" }

def checkSpec (p : BIKE.Params) (i : Nat) (v : Vec) : IO Bool := do
  let t0 ← IO.monoMsNow
  let (pk, sk) := BIKE.keygen p v.kr
  let ok1 ← report s!"{p.name} spec keygen vector {i}" (pk == v.pk && sk == v.sk)
  let (ct, ss) := BIKE.encaps p v.pk v.er
  let ok2 ← report s!"{p.name} spec encaps vector {i}" (ct == v.ct && ss == v.ss)
  let ok3 ← report s!"{p.name} spec decaps vector {i}" (BIKE.decaps p v.sk v.ct == v.ss)
  let ok4 ← report s!"{p.name} spec decaps (bad ct) vector {i}" (BIKE.decaps p v.sk v.ctBad == v.ssBad)
  let t1 ← IO.monoMsNow
  IO.println s!"  ({t1 - t0} ms)"
  return ok1 && ok2 && ok3 && ok4

/-- Run a program on byte inputs and read byte outputs. -/
def runImpl (prog : CT.Stmt) (ins : List (String × Bytes)) (outs : List (String × Nat)) : List Bytes :=
  let σ := CT.State.ofInputs [] (ins.map fun (a, b) => (a, b.toWords))
  let σ' := CT.run prog σ
  outs.map fun (a, n) => Bytes.ofWords (σ'.take a n)

def timed (label : String) (f : Unit → Bool) : IO Bool := do
  let t0 ← IO.monoMsNow
  let ok ← report label (f ())
  let t1 ← IO.monoMsNow
  IO.println s!"  ({t1 - t0} ms)"
  (← IO.getStdout).flush
  return ok

def checkImpl (p : BIKE.Params) (i : Nat) (v : Vec) : IO Bool := do
  let ok1 ← timed s!"{p.name} impl keygen vector {i}" fun _ =>
    runImpl (KemImpl.BIKE.keygen p) [("rand", v.kr)] [("pk", p.pkBytes), ("sk", p.skBytes)] == [v.pk, v.sk]
  let ok2 ← timed s!"{p.name} impl encaps vector {i}" fun _ =>
    runImpl (KemImpl.BIKE.encaps p) [("pk", v.pk), ("rand", v.er)] [("ct", p.ctBytes), ("ss", 32)] == [v.ct, v.ss]
  let ok3 ← timed s!"{p.name} impl decaps vector {i}" fun _ =>
    runImpl (KemImpl.BIKE.decaps p) [("ct", v.ct), ("sk", v.sk)] [("ss", 32)] == [v.ss]
  let ok4 ← timed s!"{p.name} impl decaps (bad ct) vector {i}" fun _ =>
    runImpl (KemImpl.BIKE.decaps p) [("ct", v.ctBad), ("sk", v.sk)] [("ss", 32)] == [v.ssBad]
  return ok1 && ok2 && ok3 && ok4

def main (args : List String) : IO UInt32 := do
  -- arguments: [vector directory] [parameter set names...]
  let dir := args.headD defaultDir
  let names := args.drop 1
  let mut ok := true
  for p in BIKE.all.filter (fun p => names.isEmpty || names.contains p.name) do
    let j ← loadJson (System.FilePath.mk dir / s!"{p.name}.json")
    let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
    for (vj, i) in vs.zipIdx do
      let v ← IO.ofExcept (Vec.ofJson vj)
      ok := (← checkSpec p i v) && ok
      ok := (← checkImpl p i v) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
