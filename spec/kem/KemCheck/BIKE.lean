import KemSpec.BIKE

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

def main (args : List String) : IO UInt32 := do
  let dir := args.headD defaultDir
  let mut ok := true
  for p in BIKE.all do
    let j ← loadJson (System.FilePath.mk dir / s!"{p.name}.json")
    let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
    for (vj, i) in vs.zipIdx do
      let v ← IO.ofExcept (Vec.ofJson vj)
      ok := (← checkSpec p i v) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
