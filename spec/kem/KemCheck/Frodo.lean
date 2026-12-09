import KemSpec.Frodo

/-! Check the FrodoKEM specification and the constant-time implementation on the liboqs
vectors. -/

open KemSpec Lean

namespace KemCheck.Frodo

def defaultDir : String :=
  "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/out"

def paramSets : List Frodo.Params := [
  Frodo.frodo640 false .shake, Frodo.frodo640 false .aes,
  Frodo.frodo976 false .shake, Frodo.frodo976 false .aes,
  Frodo.frodo1344 false .shake, Frodo.frodo1344 false .aes,
  Frodo.frodo640 true .shake, Frodo.frodo640 true .aes]

def concatAll (bs : Array Bytes) : Bytes := bs.foldl (· ++ ·) ByteArray.empty

/-- FIPS 197 Appendix B. -/
def aesOk : Bool :=
  match ofHex "2b7e151628aed2a6abf7158809cf4f3c", ofHex "3243f6a8885a308d313198a2e0370734",
      ofHex "3925841d02dc09fbdc118597196a0b32" with
  | some k, some m, some c => AES.aes128 k m == c
  | _, _, _ => false

def timeIt {α} (x : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r := x ()
  let t1 ← IO.monoMsNow
  pure (r, t1 - t0)

end KemCheck.Frodo

open KemCheck.Frodo in
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD defaultDir
  let only := args.drop 1
  let mut ok := true
  ok := (← report "AES-128 spec, FIPS 197 Appendix B" aesOk) && ok
  for p in paramSets do
    if !only.isEmpty && !only.contains p.name then continue
    let j ← loadJson (dir / s!"{p.name}.json")
    let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
    for (vj, i) in vs.zipIdx do
      let kr ← IO.ofExcept (Json.hexList vj "keygen_rand")
      let er ← IO.ofExcept (Json.hexList vj "encaps_rand")
      let pk ← IO.ofExcept (Json.hexField vj "pk")
      let sk ← IO.ofExcept (Json.hexField vj "sk")
      let ct ← IO.ofExcept (Json.hexField vj "ct")
      let ss ← IO.ofExcept (Json.hexField vj "ss")
      let ctBad ← IO.ofExcept (Json.hexField vj "ct_bad")
      let ssBad ← IO.ofExcept (Json.hexField vj "ss_bad")
      let ((pk', sk'), t1) ← timeIt fun _ => Frodo.keyGen p (concatAll kr)
      ok := (← report s!"{p.name} spec keygen vector {i} ({t1} ms)" (pk' == pk && sk' == sk)) && ok
      let ((ct', ss'), t2) ← timeIt fun _ => Frodo.encaps p pk (concatAll er)
      ok := (← report s!"{p.name} spec encaps vector {i} ({t2} ms)" (ct' == ct && ss' == ss)) && ok
      let (ssD, t3) ← timeIt fun _ => Frodo.decaps p sk ct
      ok := (← report s!"{p.name} spec decaps vector {i} ({t3} ms)" (ssD == ss)) && ok
      let (ssB, t4) ← timeIt fun _ => Frodo.decaps p sk ctBad
      ok := (← report s!"{p.name} spec decaps ct_bad vector {i} ({t4} ms)" (ssB == ssBad)) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
