import KemSpec.Kopis
import KemSpec.Kopis.Xiphos
import KemImpl.Kopis
import KemImpl.Kopis.Xiphos

/-!
Check the Kopis and Xiphos specifications and their constant-time implementations.

The vector directory (default below) holds:
- `test_vectors_kopis{512,768,1024}.jsonl`: the CCTV Kopis vectors (github.com/C2SP/CCTV, kopis/,
  commit b88c4b206254ac543df240097e0f1fcc6a664821);
- `extra_kopis{512,768,1024}.jsonl`, `turboshake.json`: written by `vectors/gen_kopis.py` with
  the CCTV Python implementation and xoflib;
- `xiphos{512,768,1024}.jsonl`: written by the same script from a Python transcription of the
  Xiphos draft. There is no reference implementation of Xiphos: these only cross-check two
  transcriptions.

Kopis, for each well-formed vector: spec and implementation key generation give `pk`,
encapsulation gives `(ct, ss)`, decapsulation of `decapper_ct` gives `decapper_ss` (implicit
rejection for the mauled ones). A malformed vector (an input of the wrong length) must be
rejected by the spec's length-checked API; its `decapper_ss`, which CCTV computes for inputs
zero-padded or truncated to the right length, is also checked against spec and implementation
decapsulation of those coerced inputs, and the vectors that are honest vectors of another
parameter set are checked as such.

Then seeded round trips: decapsulation recovers the key, and a ciphertext with one byte changed
gives the rejection key `TurboSHAKE256(z || ct, 32, DOMSEP_NOREJECT)`.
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

/-- Zero-pad or truncate (what CCTV's malformed vectors assume a careless implementation does). -/
def coerce (b : Bytes) (n : Nat) : Bytes :=
  if b.size ≥ n then b.extract 0 n else b ++ ⟨Array.replicate (n - b.size) 0⟩

/-! ## Running the constant-time programs -/

def runProg (prog : CT.Stmt) (ins : List (CT.Arr × Bytes)) (outs : List (CT.Arr × Nat)) :
    List Bytes :=
  let σ := CT.run prog (CT.State.ofInputs [] (ins.map fun (a, b) => (a, b.toWords)))
  outs.map fun (a, n) => Bytes.ofWords (σ.take a n)

def out1 : List Bytes → Bytes | [a] => a | _ => .empty
def out2 : List Bytes → Bytes × Bytes | [a, b] => (a, b) | _ => (.empty, .empty)
def out3 : List Bytes → Bytes × Bytes × Bytes | [a, b, c] => (a, b, c) | _ => (.empty, .empty, .empty)

def implKeygen (P : Params) (sk : Bytes) : Bytes :=
  out1 (runProg (KemImpl.Kopis.keygen P) [("sk", sk)] [("pk", P.PK_SIZE)])

def implEncaps (P : Params) (rand pk : Bytes) : Bytes × Bytes :=
  out2 (runProg (KemImpl.Kopis.encaps P) [("pk", pk), ("m", rand)] [("ss", 32), ("ct", P.CT_SIZE)])

def implDecaps (P : Params) (sk ct : Bytes) : Bytes :=
  out1 (runProg (KemImpl.Kopis.decaps P) [("sk", sk), ("ct", ct)] [("ss", 32)])

def implTurboShake (rate : Nat) (d : UInt8) (m : Bytes) (n : Nat) : Bytes :=
  out1 (runProg (KemImpl.Kopis.TS.sponge rate d "in" 0 m.size "out" 0 n) [("in", m)] [("out", n)])

def implXKeygen (P : Params) (dSize : Nat) (sk d : Bytes) : Bytes :=
  out1 (runProg (KemImpl.Kopis.Xiphos.keygen P dSize) [("sk", sk), ("d", d)] [("pk", P.PK_SIZE)])

def implXEncaps (P : Params) (rand pk : Bytes) : Bytes × Bytes :=
  out2 (runProg (KemImpl.Kopis.Xiphos.encaps P) [("pk", pk), ("m", rand)]
    [("ss", 32), ("ct", P.CT_SIZE)])

/-- Phase 1: `(k, rnd, dum)`. -/
def implXDecaps1 (P : Params) (sk ct : Bytes) : Bytes × Bytes × Bytes :=
  out3 (runProg (KemImpl.Kopis.Xiphos.decaps1 P) [("sk", sk), ("ct", ct)]
    [("k", 32), ("rnd", 32), ("dum", 32)])

/-- Phase 2: the acceptance bit for closure result `(ok, d)`. -/
def implXDecaps2 (P : Params) (dSize : Nat) (sk ct rnd dum : Bytes) (ok : Bool) (d : Bytes) : Bool :=
  let acc := out1 (runProg (KemImpl.Kopis.Xiphos.decaps2 P dSize)
    [("sk", sk), ("ct", ct), ("rnd", rnd), ("dum", dum), ("ok", ⟨#[if ok then 1 else 0]⟩),
     ("dd", d)] [("acc", 1)])
  acc == ⟨#[1]⟩

def timeMs (start : Nat) : IO Nat := do return ((← IO.monoNanosNow) - start) / 1000000

/-- A deterministic byte stream for the round trips: TurboSHAKE128 of a label. -/
def seeded (label : String) (n : Nat) : Bytes :=
  TurboShake.turboShake128 label.toUTF8 n 0x1F

/-! ## Kopis vectors -/

def checkKopisVector (P : Params) (name : String) (v : KVec) : IO (Bool × Bool) := do
  let pk := skToPk P v.sk
  let (ss, ct) := kemEncap P v.rand pk
  let d := kemDecap P v.sk v.dct
  let sOk := pk == v.pk && ct == v.ectA && ss == v.ess && d == v.dss
  let sOk ← report s!"{name} spec keygen/encaps/decaps" sOk
  let ipk := implKeygen P v.sk
  let (iss, ict) := implEncaps P v.rand v.pk
  let id := implDecaps P v.sk v.dct
  let iOk ← report s!"{name} impl keygen/encaps/decaps"
    (ipk == v.pk && ict == v.ectA && iss == v.ess && id == v.dss)
  return (sOk, iOk)

def checkKopis (dir : System.FilePath) (P : Params) (lv : Nat) : IO Bool := do
  let t0 ← IO.monoNanosNow
  let mut ok := true
  let mut nSpec := 0
  let mut nImpl := 0
  let mut nMal := 0
  let mut nVec := 0
  for file in [s!"test_vectors_kopis{lv}.jsonl", s!"extra_kopis{lv}.jsonl"] do
    let js ← loadJsonl (dir / file)
    for vj in js do
      let v ← IO.ofExcept (KVec.ofJson vj)
      let name := s!"{P.name} {file} #{v.number}"
      if !v.malformed then
        nVec := nVec + 1
        let (s, i) ← checkKopisVector P name v
        ok := ok && s && i
        if s then nSpec := nSpec + 1
        if i then nImpl := nImpl + 1
      else
        let rej := (keygen? P v.sk).isNone || (encaps? P v.rand v.pk).isNone ||
          (decaps? P v.sk v.dct).isNone
        ok := (← report s!"{name} spec rejects malformed input" rej) && ok
        -- the outputs CCTV computed for coerced inputs
        let mut mOk := rej
        if (v.desc.splitOn "an honest").length > 1 then
          match levels.find? (fun (_, Q) => Q.PK_SIZE == v.pk.size) with
          | some (_, Q) =>
            let (s, i) ← checkKopisVector Q s!"{name} (as {Q.name})" { v with malformed := false }
            mOk := mOk && s && i
          | none => mOk := false
        else
          let sk := coerce v.sk 32
          let ct := coerce v.dct P.CT_SIZE
          let d := kemDecap P sk ct
          let id := implDecaps P sk ct
          mOk := (← report s!"{name} spec and impl decaps of the coerced inputs"
            (d == v.dss && id == v.dss)) && mOk
        ok := ok && mOk
        if mOk then nMal := nMal + 1
  IO.println s!"{P.name}: {nSpec}/{nVec} vectors pass the spec, {nImpl}/{nVec} the implementation; {nMal}/11 malformed vectors rejected and their coerced outputs matched ({← timeMs t0} ms)"
  return ok

/-! ## Seeded round trips -/

def roundTrips (P : Params) (nSpec nImpl : Nat) : IO Bool := do
  let t0 ← IO.monoNanosNow
  let mut ok := true
  let mut good := 0
  for i in [0:nSpec] do
    let rnd := seeded s!"kopis round trip {P.name} {i}" 66
    let sk := rnd.slice 0 32
    let r := rnd.slice 32 32
    let pos := (rnd[64]!.toNat * 256 + rnd[65]!.toNat) % P.CT_SIZE
    let pk := skToPk P sk
    let (k, ct) := kemEncap P r pk
    let bad := ct.set! pos (ct[pos]! ^^^ 0x01)
    let z := (TurboShake.turboShake256 (sk.push P.ell.toUInt8) 96 DOMSEP_KGEXPAND).slice 64 32
    let rej := TurboShake.turboShake256 (z ++ bad) 32 DOMSEP_NOREJECT
    let mut tOk := kemDecap P sk ct == k && kemDecap P sk bad == rej && rej != k
    if i < nImpl then
      let ipk := implKeygen P sk
      let (ik, ict) := implEncaps P r ipk
      tOk := tOk && ipk == pk && ik == k && ict == ct && implDecaps P sk ict == k &&
        implDecaps P sk bad == rej
    if tOk then good := good + 1
    ok := ok && tOk
  ok := (← report s!"{P.name} seeded round trips: {good}/{nSpec} (implementation on the first {nImpl}) ({← timeMs t0} ms)" ok) && ok
  return ok

/-! ## Xiphos -/

def checkXiphos (dir : System.FilePath) (P : Params) (lv : Nat) : IO Bool := do
  let t0 ← IO.monoNanosNow
  let dSize := 11
  let mut ok := true
  let js ← loadJsonl (dir / s!"xiphos{lv}.jsonl")
  for vj in js do
    let get := fun k => IO.ofExcept (Json.hexField vj k)
    let getB := fun (k : String) => IO.ofExcept (vj.getObjValAs? Bool k)
    let n ← IO.ofExcept (vj.getObjValAs? Nat "number")
    let sk ← get "sk"; let d ← get "d"; let d2 ← get "d_other"; let pkD ← get "pk_d"
    let r ← get "encap_randomness"; let ct ← get "ct"; let k ← get "k"
    let dummy ← get "dummy_mat_seed"; let bad ← get "ct_bad"; let kBad ← get "k_bad"
    let dummyBad ← get "dummy_mat_seed_bad"
    let accOther ← getB "accept_other_d"; let accErr ← getB "accept_err"
    let accBad ← getB "accept_bad"
    let name := s!"Xiphos/{P.name} xiphos{lv}.jsonl #{n}"
    -- spec
    let closure := fun (dd : Bytes) (k' : Bytes) => if k' == k then some (dd, 42) else none
    let sOk :=
      Xiphos.skToPk P sk d == pkD &&
      Xiphos.encap P r pkD == (k, ct) &&
      (kemEncap P r pkD).2 == ct &&
      Xiphos.decapPrepare P sk ct == (r, k, dummy) &&
      Xiphos.decap P dSize sk ct (closure d) == some 42 &&
      Xiphos.decapTwoPhase P dSize sk ct (closure d) == some 42 &&
      Xiphos.decap P dSize sk ct (closure d2) == none && !accOther &&
      Xiphos.decapAccept P dSize sk ct true d2 == accOther &&
      Xiphos.decap P dSize sk ct (fun _ => (none : Option (Bytes × Nat))) == none && !accErr &&
      Xiphos.decapAccept P dSize sk ct false d == accErr &&
      (Xiphos.decapPrepare P sk bad).2 == (kBad, dummyBad) &&
      Xiphos.decap P dSize sk bad (fun _ => some (d, 42)) == none && !accBad &&
      Xiphos.decapAccept P dSize sk bad true d == accBad
    ok := (← report s!"{name} spec" sOk) && ok
    -- implementation
    let (ik, irnd, idum) := implXDecaps1 P sk ct
    let (ikB, _, idumB) := implXDecaps1 P sk bad
    let (_, irndB, _) := implXDecaps1 P sk bad
    let iOk :=
      implXKeygen P dSize sk d == pkD &&
      implXEncaps P r pkD == (k, ct) &&
      (ik, irnd, idum) == (k, r, dummy) &&
      implXDecaps2 P dSize sk ct irnd idum true d &&
      implXDecaps2 P dSize sk ct irnd idum true d2 == accOther &&
      implXDecaps2 P dSize sk ct irnd idum false d == accErr &&
      (ikB, idumB) == (kBad, dummyBad) &&
      implXDecaps2 P dSize sk bad irndB idumB true d == accBad
    ok := (← report s!"{name} impl" iOk) && ok
  -- seeded round trips: one secret key, several diversifiers
  let rnd := seeded s!"xiphos round trip {P.name}" (32 + 4 * (dSize + 32))
  let sk := rnd.slice 0 32
  let ds := (List.range 4).map fun i => rnd.slice (32 + i * (dSize + 32)) dSize
  let rs := (List.range 4).map fun i => rnd.slice (32 + i * (dSize + 32) + dSize) 32
  let mut rtOk := true
  for (d, r) in ds.zip rs do
    let pkD := Xiphos.skToPk P sk d
    let (k, ct) := Xiphos.encap P r pkD
    let closure := fun (dd : Bytes) (k' : Bytes) => if k' == k then some (dd, ()) else none
    rtOk := rtOk && Xiphos.decap P dSize sk ct (closure d) == some () &&
      ds.all (fun d' => d' == d || Xiphos.decap P dSize sk ct (closure d') == none)
  ok := (← report s!"Xiphos/{P.name} seeded round trips over 4 diversifiers, wrong diversifiers rejected" rtOk) && ok
  IO.println s!"Xiphos/{P.name}: {js.size} vectors and round trips ({← timeMs t0} ms)"
  return ok

def main (args : List String) : IO UInt32 := do
  let t0 ← IO.monoNanosNow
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
    ok := (← checkKopis dir P lv) && ok
    ok := (← roundTrips P 16 2) && ok
    ok := (← checkXiphos dir P lv) && ok
  IO.println s!"total {← timeMs t0} ms"
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
