import KemSpec.Kopis

/-! Check the Kopis specification on the CCTV vectors and the extra vectors. -/

open KemSpec Lean
open KemSpec.Kopis

def defaultDir : String :=
  "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/kopis"

/-- One line of a CCTV-format file. -/
structure KVec where
  desc : String
  number : Nat
  sk : Bytes
  pk : Bytes
  rand : Bytes
  ectA : Bytes
  dct : Bytes
  ess : Bytes
  dss : Bytes
  malformed : Bool

def KVec.ofJson (j : Json) : Except String KVec := do
  return {
    desc := ← j.getObjValAs? String "description"
    number := ← j.getObjValAs? Nat "number"
    sk := ← Json.hexField j "sk", pk := ← Json.hexField j "pk"
    rand := ← Json.hexField j "encap_randomness"
    ectA := ← Json.hexField j "encapper_ct", dct := ← Json.hexField j "decapper_ct"
    ess := ← Json.hexField j "encapper_ss", dss := ← Json.hexField j "decapper_ss"
    malformed := ← j.getObjValAs? Bool "malformed" }

def loadJsonl (path : System.FilePath) : IO (Array Json) := do
  let s ← IO.FS.readFile path
  let mut out : Array Json := #[]
  for line in s.splitOn "\n" do
    let line : String := line
    unless line.isEmpty do
      let j ← IO.ofExcept (Json.parse line)
      out := out.push j
  return out

def levels : List (Nat × Params) := [(512, kopis512), (768, kopis768), (1024, kopis1024)]

/-- Zero-pad or truncate, as CCTV's malformed vectors assume a careless implementation does. -/
def coerce (b : Bytes) (n : Nat) : Bytes :=
  if b.size ≥ n then b.extract 0 n else b ++ ⟨Array.replicate (n - b.size) 0⟩

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD defaultDir
  let mut ok := true
  -- TurboSHAKE
  let tj ← loadJson (dir / "turboshake.json")
  let tvs ← IO.ofExcept (tj.getObjValAs? (Array Json) "vectors")
  let mut tsOk := true
  for vj in tvs do
    let m ← IO.ofExcept (Json.hexField vj "msg")
    let d ← IO.ofExcept (vj.getObjValAs? Nat "d")
    let e128 ← IO.ofExcept (Json.hexField vj "ts128_200")
    let e256 ← IO.ofExcept (Json.hexField vj "ts256_300")
    tsOk := tsOk && TurboShake.turboShake128 m 200 d.toUInt8 == e128 &&
      TurboShake.turboShake256 m 300 d.toUInt8 == e256
  ok := (← report s!"turboshake spec ({tvs.size} vectors)" tsOk) && ok
  for (lv, P) in levels do
    for file in [s!"test_vectors_kopis{lv}.jsonl", s!"extra_kopis{lv}.jsonl"] do
      let js ← loadJsonl (dir / file)
      for vj in js do
        let v ← IO.ofExcept (KVec.ofJson vj)
        let name := s!"{P.name} {file} #{v.number}"
        if !v.malformed then
          let pk := skToPk P v.sk
          let (ss, ct) := kemEncap P v.rand pk
          let d := kemDecap P v.sk v.dct
          ok := (← report s!"{name} spec keygen" (pk == v.pk)) && ok
          ok := (← report s!"{name} spec encaps" (ct == v.ectA && ss == v.ess)) && ok
          ok := (← report s!"{name} spec decaps" (d == v.dss)) && ok
        else
          let rej := (keygen? P v.sk).isNone || (encaps? P v.rand v.pk).isNone ||
            (decaps? P v.sk v.dct).isNone
          ok := (← report s!"{name} spec rejects malformed input" rej) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
