import KemSpec.Isogeny

/-! Check the CSIDH specification against the reference implementation's vectors. -/

open KemSpec Lean

def vecDir : String :=
  "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/csidh/out"

def checkSpec (P : CSIDH.Params) (path : System.FilePath) : IO Bool := do
  let j ← loadJson path
  let mut ok := true
  let pj ← IO.ofExcept (Json.hexField j "p")
  ok := (← report s!"{P.name} p = 4·∏ℓᵢ − 1 matches the reference" (CSIDH.natOfLE pj == P.p)) && ok
  let prs ← IO.ofExcept (j.getObjValAs? (Array Nat) "primes")
  ok := (← report s!"{P.name} primes match the reference" (prs.toList == P.primes)) && ok
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  for (vj, i) in vs.zipIdx do
    let t0 ← IO.monoMsNow
    let ra ← IO.ofExcept (Json.hexList vj "keygen_rand_a")
    let rb ← IO.ofExcept (Json.hexList vj "keygen_rand_b")
    let ska ← IO.ofExcept (vj.getObjValAs? (Array Int) "sk_a")
    let skb ← IO.ofExcept (vj.getObjValAs? (Array Int) "sk_b")
    let pka ← IO.ofExcept (Json.hexField vj "pk_a")
    let pkb ← IO.ofExcept (Json.hexField vj "pk_b")
    let ss ← IO.ofExcept (Json.hexField vj "ss")
    let bad ← IO.ofExcept (Json.hexField vj "pk_bad")
    let badOk ← IO.ofExcept (vj.getObjValAs? Bool "pk_bad_ok")
    let kgA := CSIDH.keygen P ra.toList
    let kgB := CSIDH.keygen P rb.toList
    let kgOk := kgA == some (ska.toList, pka) && kgB == some (skb.toList, pkb)
    let ssA := CSIDH.shared P ska.toList pkb
    let ssB := CSIDH.shared P skb.toList pka
    let badRes := CSIDH.shared P ska.toList bad
    let t1 ← IO.monoMsNow
    ok := (← report s!"{P.name} spec keygen vector {i}" kgOk) && ok
    ok := (← report s!"{P.name} spec shared secret vector {i}" (ssA == some ss && ssB == some ss)) && ok
    ok := (← report s!"{P.name} spec rejects/accepts pk_bad as the reference, vector {i} ({t1 - t0} ms)"
      (badRes.isSome == badOk)) && ok
  let inv ← IO.ofExcept (j.getObjValAs? (Array Json) "invalid")
  for (ij, i) in inv.zipIdx do
    let pk ← IO.ofExcept (Json.hexField ij "pk")
    let exp ← IO.ofExcept (ij.getObjValAs? Bool "ok")
    ok := (← report s!"{P.name} spec validation edge case {i}"
      ((CSIDH.validate P (CSIDH.natOfLE pk)) == exp)) && ok
  return ok

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD vecDir
  let mut ok := true
  ok := (← checkSpec CSIDH.csidh512 (dir / "CSIDH-512.json")) && ok
  ok := (← checkSpec CSIDH.csidh1024 (dir / "CSIDH-1024.json")) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
