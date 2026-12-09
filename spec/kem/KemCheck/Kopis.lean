import KemSpec.Kopis
import KemImpl.Kopis

/-!
Check the Kopis specification and its constant-time implementation.

Vector directory (default below) holds:
- `test_vectors_kopis{512,768,1024}.jsonl`: the CCTV Kopis vectors (github.com/C2SP/CCTV, kopis/);
- `extra_kopis{512,768,1024}.jsonl`, `turboshake.json`: written by `vectors/gen_kopis.py` with
  the CCTV Python implementation and xoflib.

For each well-formed vector: spec and implementation key generation give `pk`, encapsulation
gives `(ct, ss)`, decapsulation of `decapper_ct` gives `decapper_ss` (implicit rejection for the
mauled ones). Malformed vectors (an input of the wrong length) must be rejected by the spec's
length-checked API.
-/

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

/-! ## Running the constant-time programs -/

def runProg (prog : CT.Stmt) (ins : List (CT.Arr × Bytes)) (outs : List (CT.Arr × Nat)) :
    List Bytes :=
  let σ := CT.run prog (CT.State.ofInputs [] (ins.map fun (a, b) => (a, b.toWords)))
  outs.map fun (a, n) => Bytes.ofWords (σ.take a n)

def implKeygen (P : Params) (sk : Bytes) : Bytes :=
  (runProg (KemImpl.Kopis.keygen P) [("sk", sk)] [("pk", P.PK_SIZE)]).headD .empty

def implEncaps (P : Params) (rand pk : Bytes) : Bytes × Bytes :=
  match runProg (KemImpl.Kopis.encaps P) [("pk", pk), ("m", rand)] [("ss", 32), ("ct", P.CT_SIZE)] with
  | [ss, ct] => (ss, ct)
  | _ => (.empty, .empty)

def implDecaps (P : Params) (sk ct : Bytes) : Bytes :=
  (runProg (KemImpl.Kopis.decaps P) [("sk", sk), ("ct", ct)] [("ss", 32)]).headD .empty

def implTurboShake (rate : Nat) (d : UInt8) (m : Bytes) (n : Nat) : Bytes :=
  (runProg (KemImpl.Kopis.TS.sponge rate d "in" 0 m.size "out" 0 n) [("in", m)] [("out", n)]).headD
    .empty

def timeMs (start : Nat) : IO Nat := do return ((← IO.monoNanosNow) - start) / 1000000

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD defaultDir
  let mut ok := true
  -- TurboSHAKE, spec and implementation
  let tj ← loadJson (dir / "turboshake.json")
  let tvs ← IO.ofExcept (tj.getObjValAs? (Array Json) "vectors")
  let mut tsSpec := true
  let mut tsImpl := true
  for vj in tvs do
    let m ← IO.ofExcept (Json.hexField vj "msg")
    let d := (← IO.ofExcept (vj.getObjValAs? Nat "d")).toUInt8
    let e128 ← IO.ofExcept (Json.hexField vj "ts128_200")
    let e256 ← IO.ofExcept (Json.hexField vj "ts256_300")
    tsSpec := tsSpec && TurboShake.turboShake128 m 200 d == e128 &&
      TurboShake.turboShake256 m 300 d == e256
    tsImpl := tsImpl && implTurboShake 168 d m 200 == e128 && implTurboShake 136 d m 300 == e256
  ok := (← report s!"TurboSHAKE spec ({tvs.size} vectors)" tsSpec) && ok
  ok := (← report s!"TurboSHAKE impl ({tvs.size} vectors)" tsImpl) && ok
  for (lv, P) in levels do
    let t0 ← IO.monoNanosNow
    let mut nSpec := 0
    let mut nImpl := 0
    let mut nRej := 0
    let mut implMs := 0
    for file in [s!"test_vectors_kopis{lv}.jsonl", s!"extra_kopis{lv}.jsonl"] do
      let js ← loadJsonl (dir / file)
      for vj in js do
        let v ← IO.ofExcept (KVec.ofJson vj)
        let name := s!"{P.name} {file} #{v.number}"
        if !v.malformed then
          let pk := skToPk P v.sk
          let (ss, ct) := kemEncap P v.rand pk
          let d := kemDecap P v.sk v.dct
          let sOk := pk == v.pk && ct == v.ectA && ss == v.ess && d == v.dss
          ok := (← report s!"{name} spec keygen/encaps/decaps" sOk) && ok
          if sOk then nSpec := nSpec + 1
          let ti ← IO.monoNanosNow
          let ipk := implKeygen P v.sk
          let (iss, ict) := implEncaps P v.rand v.pk
          let id := implDecaps P v.sk v.dct
          let iOk := ipk == v.pk && ict == v.ectA && iss == v.ess && id == v.dss
          implMs := implMs + (← timeMs ti)
          ok := (← report s!"{name} impl keygen/encaps/decaps" iOk) && ok
          if iOk then nImpl := nImpl + 1
        else
          let rej := (keygen? P v.sk).isNone || (encaps? P v.rand v.pk).isNone ||
            (decaps? P v.sk v.dct).isNone
          ok := (← report s!"{name} spec rejects malformed input" rej) && ok
          if rej then nRej := nRej + 1
    IO.println s!"{P.name}: {nSpec} spec, {nImpl} impl vectors passed, {nRej} malformed rejected; impl {implMs} ms, total {← timeMs t0} ms"
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
