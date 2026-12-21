/-
Differential.lean -- the Lean side of the differential against checklist/kitlib.py.

    .lake/build/bin/differential <repository root> [extra.json]

Reads the vectors of the delivery descriptor draft (`erc/assets/delivery-descriptor/vectors.json`)
and of the agility part (`erc/assets/agile-kem-suites/vectors.json`), and every descriptor in
`checklist/descriptors/`. It runs the checks of the `Descriptor` library on each descriptor and on
each valid and invalid case (Section 1, the schema, the rules by label), and on each section of
the vectors: the number rule on raw texts, addresses decoded under a profile's forms, envelopes
split into a profile's fields, the commitment's construction, lists decoded under a rule, the
sender's choice of suite, and receiver's parts against their bytes. It prints the results as JSON.

It computes the id and the canonical text of every KEM descriptor and profile it reads
(`Descriptor/Jcs.lean`, with spec/kem's keccak256) and of the `same_id` texts, and compares them
with the vectors'. The registry of KEM descriptors and the profiles' ids are the computed ids. It
prints the sizes of `Descriptor/Sizes.lean` next to the files'. `extra.json` (written by
differential.py) gives more cases of each kind, Python's digests of the commitment's inputs, and
inputs for keccak256, the canonical text and the secp256k1 check.

Every JSON text is read with `Read.parse`, which keeps how a number was written (rule A1).
-/
import Lean.Data.Json
import Descriptor
import Descriptor.Json

open Lean Descriptor

/-! ## JSON output -/

def hexJ (b : Bytes) : Json := Json.str (toHex b)

def optJ {a : Type} (f : a -> Json) : Option a -> Json
  | none => Json.null
  | some x => f x

def entriesJ (l : List (Prod Bytes Bytes)) : Json :=
  Json.arr (l.map (fun e => Json.mkObj [("id", hexJ e.1), ("pk", hexJ e.2)])).toArray

def strsJ (l : List String) : Json := Json.arr (l.map Json.str).toArray

def keysJ (form : String) (k : Keys) : Json :=
  Json.mkObj [("form", Json.str form), ("suites", optJ entriesJ k.suites),
    ("spending", optJ entriesJ k.spending), ("kem_pk", optJ hexJ k.kemPk),
    ("fields", Json.mkObj (k.fields.map (fun e => (e.1, hexJ e.2)))),
    ("commitment", optJ hexJ k.commitment)]

def checksJ (cs : List (Prod String Bool)) : Json :=
  Json.arr (cs.map (fun c => Json.mkObj [("rule", Json.str c.1), ("ok", Json.bool c.2)])).toArray

def failed (cs : List (Prod String Bool)) : List String :=
  ((cs.filter (fun c => !c.2)).map (·.1)).eraseDups

/-- A decoded address field: a `bytes` field's length, or a list's ids and key lengths. -/
def valJ : Val -> Json
  | .bytes b => Json.num b.length
  | .list es => Json.arr (es.map (fun e =>
      Json.mkObj [("id", hexJ e.1), ("key_bytes", Json.num e.2.length)])).toArray

/-- The id and canonical text of a descriptor's identified part, and whether keccak256 here
equals spec/kem's `sponge 136 0x01 _ 32` on the canonical text. -/
def idFields (doc : Json) : List (Prod String Json) :=
  match canonicalOf doc, descriptorId doc with
  | .ok c, .ok id =>
    [("lean_id", hexJ id), ("lean_canonical", Json.str c),
     ("keccak_equals_sponge", Json.bool (keccak256Sponge (utf8 c) == id))]
  | .error e, _ => [("lean_id", Json.null), ("id_error", Json.str e)]
  | _, .error e => [("lean_id", Json.null), ("id_error", Json.str e)]

def statedJ (st : Stated) : Json :=
  Json.mkObj [("pk", Json.num st.sizes.pk), ("sk", Json.num st.sizes.sk), ("ct", Json.num st.sizes.ct),
    ("ss", Json.num st.sizes.ss), ("keygen", optJ (fun n => Json.num n) st.keygen),
    ("encaps", optJ (fun n => Json.num n) st.encaps)]

/-- `Descriptor/Sizes.lean`'s values for a KEM file, and whether the file states them. -/
def sizeFields (file : String) (j : Json) : List (Prod String Json) :=
  match statedSizes.find? (fun e => e.1 == file) with
  | none => []
  | some (_, st) =>
    [("sizes_lean", statedJ st),
     ("sizes_equal_lean", match Read.kemDoc j with
       | .ok d => Json.bool (Stated.of d.kem == st)
       | .error _ => Json.bool false)]

/-! ## Reading files and members -/

def readJson (path : System.FilePath) : IO (Except String Json) := do
  try
    let s ← IO.FS.readFile path
    pure (Read.parse s)
  catch e => pure (.error s!"{e}")

def jsonFiles (dir : System.FilePath) : IO (List String) := do
  let es ← dir.readDir
  let names := es.toList.filter (fun e => e.fileName.endsWith ".json") |>.map (·.fileName)
  pure (names.mergeSort (fun a b => decide (a <= b)))

def getStr (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => ""

def getArr (j : Json) (k : String) : List Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList
  | _ => []

def getObj (j : Json) (k : String) : Json :=
  match j.getObjVal? k with
  | .ok v => v
  | _ => Json.null

def getNat (j : Json) (k : String) (dflt : Nat) : Nat :=
  match (getObj j k).getNat? with
  | .ok n => n
  | .error _ => dflt

def members (j : Json) : List (Prod String Json) :=
  match j with
  | .obj kvs => kvs.toList
  | _ => []

def unhex (s : String) : Option Bytes :=
  if s.startsWith "0x" then hexToBytes? s else hexToBytes? ("0x" ++ s)

/-- The byte strings of an array of hex strings. -/
def hexList (j : Json) (k : String) : List Bytes :=
  (getArr j k).filterMap (fun x => match x with
    | .str s => unhex s
    | _ => none)

def hashName? : String -> Option HashName
  | "SHA3-256" => some .sha3_256
  | "SHA-256" => some .sha256
  | "keccak256" => some .keccak256
  | _ => none

def role? : Json -> Option Role
  | .str "default" => some .default
  | .str "backup" => some .backup
  | .str "retired" => some .retired
  | _ => none

/-! ## The world: the registry, the profiles by file, and which claim files exist -/

structure World where
  reg : Registry
  profiles : List (Prod String (Prod Bytes Profile))
  fileExists : String -> Bool

def World.known (w : World) : List (Prod Bytes Profile) := w.profiles.map (·.2)

def World.profile? (w : World) (path : String) : Option (Prod Bytes Profile) :=
  (w.profiles.find? (·.1 == path)).map (·.2)

/-! ## Checking descriptors -/

/-- The outcome of one descriptor: Section 1, the reading (shape and members), the schema's
other constraints, and the rules by label. -/
structure Outcome where
  section1 : List String
  readError : Option String
  schema : Option Bool
  rules : List (Prod String Bool)

def Outcome.valid (o : Outcome) : Bool :=
  o.section1.isEmpty && o.readError.isNone && o.schema == some true && o.rules.all (·.2)

def Outcome.formatOk (o : Outcome) : Bool :=
  o.section1.isEmpty && o.readError.isNone && o.schema == some true

def Outcome.json (o : Outcome) (extra : List (Prod String Json)) : Json :=
  Json.mkObj (extra ++ [
    ("valid", Json.bool o.valid), ("format_ok", Json.bool o.formatOk),
    ("read", Json.bool (o.section1.isEmpty && o.readError.isNone)),
    ("section1", strsJ o.section1), ("read_error", optJ Json.str o.readError),
    ("schema", optJ Json.bool o.schema), ("checks", checksJ o.rules),
    ("rules_failed", strsJ (failed o.rules))])

def checkKemJson (reg : Registry) (fileExists : String -> Bool) (j : Json) : Outcome :=
  let s1 := Read.section1 "(root)" j
  match Read.kemDoc j with
  | .error e => { section1 := s1, readError := some e, schema := none, rules := [] }
  | .ok d => { section1 := s1, readError := none, schema := some (schemaKemDoc d),
               rules := kemChecks reg fileExists d }

def checkProfileJson (reg : Registry) (known : List (Prod Bytes Profile)) (fileExists : String -> Bool)
    (j : Json) : Outcome :=
  let s1 := Read.section1 "(root)" j
  match Read.profileDoc j with
  | .error e => { section1 := s1, readError := some e, schema := none, rules := [] }
  | .ok d => { section1 := s1, readError := none, schema := some (schemaProfileDoc d),
               rules := profileDocChecks reg known fileExists d }

/-- A receiver's part under the profile at `path`, with the receiver's bytes if given, and what
the bytes decode to. -/
def checkReceiverJson (w : World) (path : String) (addr : Option Bytes) (j : Json) :
    Prod Outcome (List (Prod String Json)) :=
  let s1 := Read.section1 "(root)" j
  match Read.partDoc j with
  | .error e => ({ section1 := s1, readError := some e, schema := none, rules := [] }, [])
  | .ok part =>
    match w.profile? path with
    | none => ({ section1 := s1, readError := some s!"no profile at {path}",
                 schema := some (schemaPart part), rules := [] }, [])
    | some (pid, p) =>
      let decoded := match addr with
        | none => Json.null
        | some b => match decodeAddress (ctxOf w.reg p) p.forms b with
          | none => Json.null
          | some (f, vs) => keysJ f.name (keysOf kitAlias vs)
      ({ section1 := s1, readError := none, schema := some (schemaPart part),
         rules := receiverChecks w.reg kitAlias hashOf pid p addr part }, [("decoded", decoded)])

/-- The `where` paths of every claim of a descriptor in JSON, read leniently. -/
def claimPaths (j : Json) : List String :=
  (getArr j "claims").flatMap (fun c => (getArr c "where").filterMap (fun w =>
    match w with
    | .str s => some (wherePath s)
    | _ => none))

/-- One valid or invalid case: a KEM descriptor, a profile, or a receiver's part with its
profile's file and the receiver's bytes; from `file` or `document`. -/
def caseOut (w : World) (root : System.FilePath) (c : Json) (more : List (Prod String Json)) : IO Json := do
  let doc ← match c.getObjVal? "file" with
    | .ok (.str f) => readJson (root / f)
    | _ => pure (.ok (getObj c "document"))
  let head := [("case", Json.str (getStr c "case")), ("kind", Json.str (getStr c "kind")),
    ("rule", Json.str (getStr c "rule"))] ++ more
  match doc with
  | .error e => pure (Json.mkObj (head ++ [("valid", Json.bool false), ("read", Json.bool false),
      ("read_error", Json.str e)]))
  | .ok d =>
    match getStr c "kind" with
    | "kem" => pure ((checkKemJson w.reg w.fileExists d).json head)
    | "receiver" =>
      let addr := match c.getObjVal? "address" with
        | .ok (.str s) => unhex s
        | _ => none
      let r := checkReceiverJson w (getStr c "profile") addr d
      pure (r.1.json (head ++ r.2))
    | _ => pure ((checkProfileJson w.reg w.known w.fileExists d).json head)

/-! ## The sections of the vectors -/

/-- Rule A1: the reader accepts a text if it parses and passes Section 1. -/
def numberOut (c : Json) : Json :=
  let r := match Read.parse (getStr c "text") with
    | .error e => ("rejects", e)
    | .ok j => match Read.section1 "(root)" j with
      | [] => ("accepts", "")
      | e :: _ => ("rejects", e)
  Json.mkObj [("case", Json.str (getStr c "case")), ("reader", Json.str (getStr c "reader")),
    ("lean", Json.str r.1), ("lean_why", Json.str r.2)]

/-- Rule A5: bytes decoded under a profile's forms. -/
def addressOut (w : World) (c : Json) : Json :=
  let head := [("case", Json.str (getStr c "case"))]
  match w.profile? (getStr c "profile") with
  | none => Json.mkObj (head ++ [("lean", Json.null), ("error", Json.str "no profile")])
  | some (_, p) =>
    let b := (unhex (getStr c "bytes")).getD []
    let r := match decodeAddress (ctxOf w.reg p) p.forms b with
      | none => Json.null
      | some (f, vs) => Json.mkObj ([("form", Json.str f.name)] ++ vs.map (fun e => (e.1, valJ e.2)))
    Json.mkObj (head ++ [("lean", r)])

/-- Rule A4: an envelope split into a profile's fields, from its bytes or from each part's. Under
the agility part `readEnvelope` reads the suite id first; under `kem` the KEM's ciphertext
lengths apply; under `channel` no field has length `ct`. -/
def envelopeOut (w : World) (c : Json) : Json :=
  let head := [("case", Json.str (getStr c "case"))]
  match w.profile? (getStr c "profile") with
  | none => Json.mkObj (head ++ [("lean", Json.null), ("error", Json.str "no profile")])
  | some (_, p) =>
    let one := decide (p.notification.length <= 1)
    let data : List (Prod (Option String) Bytes) := match getObj c "data" with
      | .str s => [(none, (unhex s).getD [])]
      | j => (members j).map (fun e => (if one then none else some e.1, match e.2 with
          | .str s => (unhex s).getD []
          | _ => []))
    let res : Option (List (Prod String Bytes)) :=
      match p.agility, p.kem with
      | some a, _ => match data with
        | [(none, b)] => (readEnvelope w.reg p a b).map (·.2)
        | _ => none
      | none, some id => (kemCtFn w.reg id).bind (fun ct => readParts ct p data)
      | none, none => readParts (fun _ => 0) p data
    Json.mkObj (head ++ [("lean", optJ (fun ps => Json.mkObj (ps.map (fun e => (e.1, Json.num e.2.length)))) res)])

/-- Rule A9: the commitment's construction. -/
def commitmentOut (c : Json) : Json :=
  let r := match hashName? (getStr c "hash"), unhex (getStr c "value"), unhex (getStr c "bytes") with
    | some h, some v, some b =>
      let com : Commitment :=
        { value := v, hash := h, label := getStr c "label", take := getNat c "take" 0, over := [] }
      some (commitmentOf hashOf com b)
    | _, _, _ => none
  Json.mkObj [("case", Json.str (getStr c "case")), ("lean", optJ hexJ r)]

/-- Rule B2 and A5: a list decoded as a whole byte string under a rule. -/
def listOut (c : Json) : Json :=
  let rule : ListRule :=
    { width := getNat c "width" 1
      reserved := hexList c "reserved"
      known := (members (getObj c "known")).filterMap (fun e =>
        (unhex e.1).map (fun i =>
          (i, { bytes := getNat e.2 "bytes" 0
                encoding := if getStr e.2 "encoding" == "sec1-compressed-secp256k1"
                  then some .sec1CompressedSecp256k1 else none }))) }
  let b := (unhex (getStr c "bytes")).getD []
  Json.mkObj [("case", Json.str (getStr c "case")),
    ("lean", optJ (fun es => Json.arr (es.map (fun e =>
      Json.mkObj [("id", hexJ e.1), ("key", hexJ e.2)])).toArray) (decodeListExact rule b))]

/-- Rule B3: the suite `pick` takes from the receiver's list, under the roles given. -/
def choiceOut (c : Json) : Json :=
  let suites : List Suite := (members (getObj c "roles")).filterMap (fun e =>
    match unhex e.1, role? e.2 with
    | some i, some r =>
      let s : Suite :=
        { id := i, name := "", kem := [], role := r, listedComponent := none, addressComponents := [] }
      some s
    | _, _ => none)
  let a : Agility :=
    { suiteIdBytes := 1
      reservedIds := []
      experimentalIds := none
      binding := none
      unknownSuite := none
      order := ""
      maxActiveSuites := 2
      deny := ""
      canary := none
      pause := none
      mandatorySuites := none
      suites := suites }
  let impl := hexList c "implemented"
  let bad := hexList c "key_fails_input_checks"
  let pol : Policy :=
    { implements := fun i => impl.contains i
      deny := hexList c "denied"
      keyOk := fun i _ => !bad.contains i }
  let got := pick a pol ((hexList c "listed").map (fun i => (i, [])))
  Json.mkObj [("case", Json.str (getStr c "case")), ("lean", optJ (fun e => hexJ e.1) got)]

/-! ## Main -/

def main (args : List String) : IO UInt32 := do
  let root : System.FilePath := args.getD 0 "."
  let vec ← match ← readJson (root / "erc" / "assets" / "delivery-descriptor" / "vectors.json") with
    | .ok v => pure v
    | .error e => do IO.eprintln s!"delivery-descriptor/vectors.json: {e}"; return 2
  let agv ← match ← readJson (root / "erc" / "assets" / "agile-kem-suites" / "vectors.json") with
    | .ok v => pure v
    | .error e => do IO.eprintln s!"agile-kem-suites/vectors.json: {e}"; return 2
  let extra ← match args[1]? with
    | none => pure Json.null
    | some path => match ← readJson (System.FilePath.mk path) with
      | .ok v => pure v
      | .error e => do IO.eprintln s!"{path}: {e}"; return 2
  -- The registry: each KEM file of vectors.json under the id computed here, which is compared
  -- with the id and canonical text vectors.json gives.
  let mut reg : Registry := []
  let mut regOut : Array Json := #[]
  for k in getArr vec "kems" do
    let file := getStr k "file"
    match ← readJson (root / file) with
    | .error e => regOut := regOut.push (Json.mkObj [("file", Json.str file), ("read_error", Json.str e)])
    | .ok j =>
      let id := (descriptorId j).toOption.getD []
      match Read.kemDoc j with
      | .error e => regOut := regOut.push (Json.mkObj [("file", Json.str file), ("read_error", Json.str e)])
      | .ok d =>
        reg := reg ++ [(id, d.kem)]
        regOut := regOut.push (Json.mkObj ([("file", Json.str file), ("id", Json.str (getStr k "id")),
          ("id_equals_vector", Json.bool (some id == unhex (getStr k "id"))),
          ("canonical_equals_vector", Json.bool ((canonicalOf j).toOption == some (getStr k "canonical")))] ++ idFields j))
  -- The profiles vectors.json gives ids for, by file, under the ids computed here.
  let mut profiles : List (Prod String (Prod Bytes Profile)) := []
  let mut profOut : Array Json := #[]
  for p in getArr vec "profiles" do
    let file := getStr p "file"
    match ← readJson (root / file) with
    | .error e => profOut := profOut.push (Json.mkObj [("file", Json.str file), ("read_error", Json.str e)])
    | .ok j =>
      let id := (descriptorId j).toOption.getD []
      match Read.profileDoc j with
      | .error e => profOut := profOut.push (Json.mkObj [("file", Json.str file), ("read_error", Json.str e)])
      | .ok d =>
        profiles := profiles ++ [(file, (id, d.profile))]
        profOut := profOut.push (Json.mkObj ([("file", Json.str file), ("id", Json.str (getStr p "id")),
          ("id_equals_vector", Json.bool (some id == unhex (getStr p "id"))),
          ("canonical_equals_vector", Json.bool ((canonicalOf j).toOption == some (getStr p "canonical")))] ++ idFields j))
  -- The descriptor files.
  let kemDir := root / "checklist" / "descriptors" / "kems"
  let profDir := root / "checklist" / "descriptors" / "profiles"
  let kemFiles ← jsonFiles kemDir
  let profFiles ← jsonFiles profDir
  let mut kemJsons : List (Prod String (Except String Json)) := []
  for f in kemFiles do
    kemJsons := kemJsons ++ [("checklist/descriptors/kems/" ++ f, ← readJson (kemDir / f))]
  let mut profJsons : List (Prod String (Except String Json)) := []
  for f in profFiles do
    profJsons := profJsons ++ [("checklist/descriptors/profiles/" ++ f, ← readJson (profDir / f))]
  -- The cases: both files' valid and invalid lists, and extra.json's.
  let cases : List (Prod String (Prod String Json)) :=
    ((getArr vec "valid").map (fun c => ("base", ("valid", c)))) ++
    ((getArr vec "invalid").map (fun c => ("base", ("invalid", c)))) ++
    ((getArr agv "valid").map (fun c => ("agility", ("valid", c)))) ++
    ((getArr agv "invalid").map (fun c => ("agility", ("invalid", c))))
  let extraCases := getArr extra "cases"
  -- Which claim files exist (the claims rule takes this as a function).
  let allJsons : List Json := ((kemJsons ++ profJsons).filterMap (fun e => match e.2 with
      | .ok j => some j
      | .error _ => none)) ++ (cases.map (·.2.2) ++ extraCases).map (getObj · "document")
  let mut existing : List String := []
  for path in allJsons.flatMap claimPaths do
    if ← System.FilePath.pathExists (root / path) then existing := existing ++ [path]
  let w : World := { reg := reg, profiles := profiles, fileExists := fun p => existing.contains p }
  -- Every KEM descriptor and profile in checklist/descriptors.
  let kemOut := kemJsons.map (fun e => match e.2 with
    | .error err => Json.mkObj [("file", Json.str e.1), ("valid", Json.bool false), ("read_error", Json.str err)]
    | .ok j => (checkKemJson reg w.fileExists j).json ([("file", Json.str e.1)] ++ idFields j ++ sizeFields e.1 j))
  let mut profileOut : List Json := []
  for (file, pj) in profJsons do
    match pj with
    | .error err => profileOut := profileOut ++ [Json.mkObj [("file", Json.str file), ("valid", Json.bool false),
        ("read_error", Json.str err)]]
    | .ok j =>
      -- Descriptor/Examples.lean writes two profiles' forms, and the wallet's decoding checks, as
      -- Lean values; they must be the files'.
      let same : Json := match Read.profileDoc j with
        | .ok d =>
          if file.endsWith "/wallet.json" then
            Json.bool (walletForms == d.profile.forms && walletCtx == ctxOf reg d.profile)
          else if file.endsWith "/railgun.json" then Json.bool (railgunForms == d.profile.forms)
          else Json.null
        | .error _ =>
          if file.endsWith "/wallet.json" || file.endsWith "/railgun.json" then Json.bool false
          else Json.null
      profileOut := profileOut ++ [(checkProfileJson reg w.known w.fileExists j).json
        ([("file", Json.str file), ("forms_equal_lean_example", same)] ++ idFields j)]
  let mut caseOuts : Array Json := #[]
  for (src, group, c) in cases do
    caseOuts := caseOuts.push (← caseOut w root c [("file", Json.str src), ("group", Json.str group)])
  let mut extraOuts : Array Json := #[]
  for c in extraCases do
    extraOuts := extraOuts.push (← caseOut w root c [("group", Json.str (getStr c "group"))])
  -- The receiver's parts of vectors.json under the wallet profile, with their bytes.
  let mut recOuts : Array Json := #[]
  for c in getArr vec "receivers" do
    let r := checkReceiverJson w "checklist/descriptors/profiles/wallet.json" (unhex (getStr c "meta"))
      (getObj c "receiver")
    recOuts := recOuts.push (r.1.json ([("case", Json.str (getStr c "case")), ("form", Json.str (getStr c "form"))] ++ r.2))
  -- The same_id texts of vectors.json: identified parts written another way, with their id.
  let sameOut := (getArr vec "same_id").map (fun c =>
    let r : Except String (Prod String Bytes) := do
      let v ← ofJson (← Read.parse (getStr c "text"))
      pure (jcs v, idOf v)
    match r with
    | .ok (canon, id) => Json.mkObj [("what", Json.str (getStr c "what")), ("id", Json.str (getStr c "id")),
        ("lean_id", hexJ id), ("lean_canonical", Json.str canon),
        ("id_equals_vector", Json.bool (some id == unhex (getStr c "id")))]
    | .error e => Json.mkObj [("what", Json.str (getStr c "what")), ("id", Json.str (getStr c "id")),
        ("lean_id", Json.null), ("id_error", Json.str e), ("id_equals_vector", Json.bool false)])
  -- Python's digests of the commitments' inputs, from extra.json, next to Lean's.
  let digestOut := (getArr extra "digests").map (fun d =>
    let input := (unhex (getStr d "input")).getD []
    let h? := hashName? (getStr d "hash")
    let lean := h?.map (fun h => hashOf h input)
    let sponge := match h? with
      | some .sha3_256 => some (sha3_256Sponge input)
      | some .keccak256 => some (keccak256Sponge input)
      | _ => none
    Json.mkObj [("hash", Json.str (getStr d "hash")), ("input", Json.str (getStr d "input")),
      ("python", Json.str (getStr d "digest")), ("lean", optJ hexJ lean),
      ("lean_spec_kem", optJ hexJ sponge),
      ("agree", Json.bool (lean.isSome && lean == unhex (getStr d "digest") &&
        sponge.all (some · == lean)))])
  -- keccak256 of the inputs extra.json gives, here and with spec/kem's sponge.
  let keccakOut := (getArr extra "keccak").map (fun c =>
    let m := (unhex (getStr c "input")).getD []
    Json.mkObj [("input", Json.str (getStr c "input")), ("lean", hexJ (keccak256 m)),
      ("lean_sponge", hexJ (keccak256Sponge m))])
  -- The canonical text of the JSON texts extra.json gives.
  let jcsOut := (getArr extra "jcs").map (fun t =>
    let r : Except String String := do
      let s ← match t with
        | .str s => pure s
        | _ => throw "not a string"
      pure (jcs (← ofJson (← Read.parse s)))
    match r with
    | .ok c => Json.mkObj [("lean_canonical", Json.str c)]
    | .error e => Json.mkObj [("lean_canonical", Json.null), ("error", Json.str e)])
  -- The secp256k1 point check on the byte strings extra.json gives.
  let pointOut := (getArr extra "points").map (fun x =>
    let b := match x with
      | .str s => (unhex s).getD []
      | _ => []
    Json.mkObj [("bytes", x), ("lean", Json.bool (Secp256k1.pointOk b))])
  let arrJ := fun (l : List Json) => Json.arr l.toArray
  let out := Json.mkObj [
    ("registry", Json.arr regOut), ("profile_ids", Json.arr profOut),
    ("kems", arrJ kemOut), ("profiles", arrJ profileOut),
    ("cases", Json.arr caseOuts), ("extra_cases", Json.arr extraOuts),
    ("receivers", Json.arr recOuts),
    ("numbers", arrJ (((getArr vec "numbers") ++ (getArr extra "numbers")).map numberOut)),
    ("addresses", arrJ (((getArr vec "addresses") ++ (getArr extra "addresses")).map (addressOut w))),
    ("envelopes", arrJ (((getArr vec "envelopes") ++ (getArr agv "envelopes") ++ (getArr extra "envelopes")).map (envelopeOut w))),
    ("commitments", arrJ ((getArr vec "commitments").map commitmentOut)),
    ("lists", arrJ (((getArr agv "lists") ++ (getArr extra "lists")).map listOut)),
    ("choices", arrJ ((getArr agv "choices").map choiceOut)),
    ("same_id", arrJ sameOut), ("keccak", arrJ keccakOut),
    ("jcs", arrJ jcsOut), ("digests", arrJ digestOut), ("points", arrJ pointOut)]
  IO.println out.pretty
  return 0
