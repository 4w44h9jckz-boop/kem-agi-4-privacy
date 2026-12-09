import KemSpec.McEliece
import KemImpl.McEliece.Encap
import KemImpl.McEliece.KeyGen

/-! Check the Classic McEliece specification and the constant-time implementation on the test
vectors. -/

open KemSpec Lean
open KemSpec.McEliece

structure Vec where
  keygenRand : Array Bytes
  encapsRand : Array Bytes
  pk : Bytes
  sk : Bytes
  ct : Bytes
  ss : Bytes
  ctBad : Bytes
  ssBad : Bytes
  deriving Inhabited

def Vec.ofJson (j : Json) : Except String Vec := do
  return { keygenRand := ← Json.hexList j "keygen_rand", encapsRand := ← Json.hexList j "encaps_rand",
           pk := ← Json.hexField j "pk", sk := ← Json.hexField j "sk", ct := ← Json.hexField j "ct",
           ss := ← Json.hexField j "ss", ctBad := ← Json.hexField j "ct_bad", ssBad := ← Json.hexField j "ss_bad" }

def timed {α : Type} (x : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r := x ()
  let r ← IO.lazyPure fun _ => r
  let t1 ← IO.monoMsNow
  return (r, t1 - t0)

/-- `report`, then flush standard output so that progress is visible during long runs. -/
def report' (msg : String) (ok : Bool) : IO Bool := do
  let r ← report msg ok
  (← IO.getStdout).flush
  return r

def runDecap (p : Params) (ct sk : Bytes) : Bytes :=
  let σ := CT.State.ofInputs [] [("sk", sk.toWords), ("ct", ct.toWords)]
  Bytes.ofWords ((CT.run (KemImpl.McEliece.decap p) σ).take "ss" 32)

def runEncap (p : Params) (pk : Bytes) (rands : Array Bytes) : Bytes × Bytes :=
  let rnd : Bytes := rands.foldl (· ++ ·) ByteArray.empty
  let σ := CT.State.ofInputs [] [("pk", pk.toWords), ("rnd", rnd.toWords)]
  let σ' := CT.run (KemImpl.McEliece.encap p) σ
  (Bytes.ofWords (σ'.take "ct" p.ctBytes), Bytes.ofWords (σ'.take "ss" 32))

def runKeyGen (p : Params) (seed : Bytes) : Bytes × Bytes :=
  let σ := CT.State.ofInputs [] [("seed", seed.toWords)]
  let σ' := CT.run (KemImpl.McEliece.keyGen p) σ
  (Bytes.ofWords (σ'.take "pk" p.pkBytes), Bytes.ofWords (σ'.take "sk" p.skBytes))

def checkImpl (p : Params) (vs : Array Vec) (keygen : Bool) : IO Bool := do
  let mut ok := true
  for (vec, i) in vs.zipIdx do
    if keygen then
      let ((pk, sk), tk) ← timed fun _ => runKeyGen p vec.keygenRand[0]!
      ok := (← report' s!"{p.name} impl keygen vector {i} ({tk} ms)" (pk == vec.pk && sk == vec.sk)) && ok
    let ((ct, ss), te) ← timed fun _ => runEncap p vec.pk vec.encapsRand
    ok := (← report' s!"{p.name} impl encaps vector {i} ({te} ms)" (ct == vec.ct && ss == vec.ss)) && ok
    let (ss, td) ← timed fun _ => runDecap p vec.ct vec.sk
    ok := (← report' s!"{p.name} impl decaps vector {i} ({td} ms)" (ss == vec.ss)) && ok
    let (ssBad, tb) ← timed fun _ => runDecap p vec.ctBad vec.sk
    ok := (← report' s!"{p.name} impl decaps (bad ct) vector {i} ({tb} ms)" (ssBad == vec.ssBad)) && ok
  return ok

def checkSpec (p : Params) (vs : Array Vec) : IO Bool := do
  let mut ok := true
  for (vec, i) in vs.zipIdx do
    let (kg, tk) ← timed fun _ => seededKeyGen p vec.keygenRand[0]!
    let kgOk := match kg with
      | some (pk, sk, _) => pk == vec.pk && sk == vec.sk
      | none => false
    let passes := match kg with | some (_, _, n) => n | none => 0
    ok := (← report' s!"{p.name} spec keygen vector {i} ({passes} passes, {tk} ms)" kgOk) && ok
    let (en, te) ← timed fun _ => encap p vec.pk vec.encapsRand.toList
    let enOk := en == some (vec.ct, vec.ss)
    ok := (← report' s!"{p.name} spec encaps vector {i} ({te} ms)" enOk) && ok
    let (ss, td) ← timed fun _ => decap p vec.ct vec.sk
    ok := (← report' s!"{p.name} spec decaps vector {i} ({td} ms)" (ss == vec.ss)) && ok
    let ssBad := decap p vec.ctBad vec.sk
    ok := (← report' s!"{p.name} spec decaps (bad ct) vector {i}" (ssBad == vec.ssBad)) && ok
  return ok

open KemImpl.McEliece CT in
/-- Time the stages of one key-generation attempt and of the control bits (`--profile`). -/
def profileKeyGen (p : Params) (seed : Bytes) : IO Unit := do
  let n8 := p.n / 8
  let stages : List (String × Stmt) := [
    ("seed", block [st "sb" 0 64, forR "i" 0 32 (block [ld "ta" "seed" (v "i"), st "sb" (v "i" + 1) (v "ta")])]),
    ("shake", KemImpl.Keccak.shake256 "k_" "sb" 0 33 "E" 0 p.eBytes),
    ("fieldOrdering", fieldOrderingS p n8),
    ("irreducible", irreducibleS p (n8 + 4 * p.q)),
    ("fillMatrix", fillMatrix p),
    ("matGen", matGenS p),
    ("controlBits", controlBits p)]
  let mut σ := CT.State.ofInputs [] [("seed", seed.toWords)]
  for (name, s) in stages do
    let t0 ← IO.monoMsNow
    let σ' := CT.run s σ
    let σ' ← IO.lazyPure fun _ => σ'
    σ := σ'
    let t1 ← IO.monoMsNow
    IO.println s!"{name}: {t1 - t0} ms (okF {σ.get "okF"} okI {σ.get "okI"} okM {σ.get "okM"})"

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := (args.filter (!·.startsWith "--")).headD
    "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/out"
  let mut ok := true
  if args.contains "--profile" then
    let j ← loadJson (dir / "Classic-McEliece-348864f.json")
    let vjs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
    let vs ← IO.ofExcept (vjs.mapM Vec.ofJson)
    profileKeyGen mceliece348864f (vs[0]?.map (·.keygenRand[0]!)).get!
    return 0
  let only := args.filterMap (·.dropPrefix? "--only=") |>.map (·.toString)
  for p in [mceliece348864, mceliece348864f, mceliece460896] do
    if !only.isEmpty && !only.contains p.name then continue
    let j ← loadJson (dir / s!"{p.name}.json")
    let vjs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
    let vs ← IO.ofExcept (vjs.mapM Vec.ofJson)
    if !args.contains "--impl-only" then
      ok := (← checkSpec p vs) && ok
    ok := (← checkImpl p vs (!args.contains "--no-keygen")) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
