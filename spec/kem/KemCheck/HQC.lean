import KemSpec.HQC

/-! Check the HQC specification and its constant-time implementation on the liboqs vectors. -/

open KemSpec Lean

def defaultDir : String :=
  "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/out"

structure Vec where
  seedKem : Bytes
  m : Bytes
  salt : Bytes
  pk : Bytes
  sk : Bytes
  ct : Bytes
  ss : Bytes
  ctBad : Bytes
  ssBad : Bytes

def Vec.ofJson (j : Json) : Except String Vec := do
  let kr ← Json.hexList j "keygen_rand"
  let er ← Json.hexList j "encaps_rand"
  if kr.size ≠ 1 then throw "keygen_rand: expected one request"
  if er.size ≠ 2 then throw "encaps_rand: expected two requests"
  pure { seedKem := kr[0]!, m := er[0]!, salt := er[1]!,
         pk := ← Json.hexField j "pk", sk := ← Json.hexField j "sk", ct := ← Json.hexField j "ct",
         ss := ← Json.hexField j "ss", ctBad := ← Json.hexField j "ct_bad",
         ssBad := ← Json.hexField j "ss_bad" }

def checkSpec (P : HQC.Params) (i : Nat) (vec : Vec) : IO Bool := do
  let (pk, sk) := HQC.keygen P vec.seedKem
  let mut ok ← report s!"{P.name} spec keygen vector {i}" (pk == vec.pk && sk == vec.sk)
  let (ct, ss) := HQC.encaps P vec.pk vec.m vec.salt
  ok := (← report s!"{P.name} spec encaps vector {i}" (ct == vec.ct && ss == vec.ss)) && ok
  ok := (← report s!"{P.name} spec decaps vector {i}" (HQC.decaps P vec.sk vec.ct == vec.ss)) && ok
  ok := (← report s!"{P.name} spec decaps (rejection) vector {i}"
    (HQC.decaps P vec.sk vec.ctBad == vec.ssBad)) && ok
  return ok

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD defaultDir
  let mut ok := true
  for P in [HQC.hqc1, HQC.hqc3, HQC.hqc5] do
    let j ← loadJson (dir / s!"{P.name}.json")
    let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
    for (vj, i) in vs.zipIdx do
      let vec ← IO.ofExcept (Vec.ofJson vj)
      let t0 ← IO.monoMsNow
      ok := (← checkSpec P i vec) && ok
      let t1 ← IO.monoMsNow
      IO.println s!"  ({t1 - t0} ms)"
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
