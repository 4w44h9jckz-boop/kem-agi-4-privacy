/-
Differential.lean -- the Lean side of the differential against checklist/kitlib.py.

    .lake/build/bin/differential <repository root> [extra.json]

Reads `erc/assets/delivery-descriptor/vectors.json` and every descriptor in
`checklist/descriptors/`, runs the checks of the `Descriptor` library on each (Section 1, the
schema, the numbered rules), decodes the receiver's bytes of each receiver vector under its
profile's forms, checks each receiver's part against them, and prints the verdicts as JSON.

It computes the id and the canonical text of every KEM descriptor and profile it reads
(`Descriptor/Jcs.lean`, with spec/kem's keccak256) and of the `same_id` texts of vectors.json,
and compares them with the vectors'. The registry of KEM descriptors and the profiles' ids are
the computed ids. It prints the sizes of `Descriptor/Sizes.lean` next to the files', and the
keccak256 digests and canonical texts of the inputs that `extra.json` gives. The commitment's
hash is not computed here: `extra.json` (written by differential.py) gives the digests the
commitments need, and the receiver and descriptor cases differential.py adds.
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
  Json.mkObj (cs.map (fun c => (c.1, Json.bool c.2)))

def failed (cs : List (Prod String Bool)) : List String := (cs.filter (fun c => !c.2)).map (·.1)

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

def hashNameStr : HashName -> String
  | .sha3_256 => "SHA3-256"
  | .sha256 => "SHA-256"
  | .keccak256 => "keccak256"

/-! ## Reading files -/

def readJson (path : System.FilePath) : IO (Except String Json) := do
  try
    let s ← IO.FS.readFile path
    pure (Json.parse s)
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

def unhex (s : String) : Option Bytes :=
  if s.startsWith "0x" then hexToBytes? s else hexToBytes? ("0x" ++ s)

/-! ## Checking descriptors -/

/-- The outcome of one descriptor: Section 1, the reading (shape and members), the schema's
other constraints, and the numbered rules. -/
structure Outcome where
  section1 : List String
  readError : Option String
  schema : Option Bool
  rules : List (Prod String Bool)
  advice : List (Prod String Bool)

def Outcome.valid (o : Outcome) : Bool :=
  o.section1.isEmpty && o.readError.isNone && o.schema == some true && o.rules.all (·.2)

def Outcome.formatOk (o : Outcome) : Bool :=
  o.section1.isEmpty && o.readError.isNone && o.schema == some true

def Outcome.json (o : Outcome) (extra : List (Prod String Json)) : Json :=
  Json.mkObj (extra ++ [
    ("valid", Json.bool o.valid), ("format_ok", Json.bool o.formatOk),
    ("section1", strsJ o.section1), ("read_error", optJ Json.str o.readError),
    ("schema", optJ Json.bool o.schema), ("rules", checksJ o.rules),
    ("rules_failed", strsJ (failed o.rules)), ("advice", checksJ o.advice)])

def checkKemJson (reg : Registry) (fileExists : String -> Bool) (j : Json) : Outcome :=
  let s1 := Read.section1 "(root)" j
  match Read.kemDoc j with
  | .error e => { section1 := s1, readError := some e, schema := none, rules := [], advice := [] }
  | .ok d => { section1 := s1, readError := none, schema := some (schemaKemDoc d),
               rules := kemChecks reg fileExists d, advice := [] }

def checkProfileJson (reg : Registry) (j : Json) : Outcome :=
  let s1 := Read.section1 "(root)" j
  match Read.profileDoc j with
  | .error e => { section1 := s1, readError := some e, schema := none, rules := [], advice := [] }
  | .ok d => { section1 := s1, readError := none, schema := some (schemaProfileDoc d),
               rules := profileChecks reg d.profile,
               advice := [("3.2-advice: forms start with incomparable fixed values",
                           separatedB d.profile.address.forms)] }

/-- The `where` paths of every claim of a KEM descriptor in JSON, read leniently. -/
def claimPaths (j : Json) : List String :=
  (getArr j "claims").flatMap (fun c => (getArr c "where").filterMap (fun w =>
    match w with
    | .str s => some (wherePath s)
    | _ => none))

/-! ## Receivers -/

def checkReceiver (reg : Registry) (profiles : List (Prod Bytes Profile)) (H : HashFn)
    (c : Json) : Json :=
  let name := getStr c "case"
  let doc := getObj c "receiver"
  let s1 := Read.section1 "(root)" doc
  let addr := (unhex (getStr c "meta")).getD []
  let delivered := (unhex (getStr c "delivered")).map some |>.getD none
  match Read.partDoc doc with
  | .error e =>
    Json.mkObj [("case", Json.str name), ("valid", Json.bool false), ("format_ok", Json.bool false),
      ("section1", strsJ s1), ("read_error", Json.str e)]
  | .ok part =>
    let schema := schemaPart part
    match profiles.find? (fun p => p.1 == part.profile) with
    | none =>
      Json.mkObj [("case", Json.str name), ("valid", Json.bool false),
        ("format_ok", Json.bool (s1.isEmpty && schema)), ("section1", strsJ s1),
        ("schema", Json.bool schema), ("error", Json.str "the part names no profile the vectors give")]
    | some (pid, p) =>
      let decoded := match decodeAddress p.address.forms addr with
        | none => Json.null
        | some (f, vs) => keysJ f.name (keysOf kitAlias vs)
      let rules := receiverChecks reg kitAlias H pid p addr part
      let used := (usePart H kitAlias p pid addr delivered part).isSome
      let valid := s1.isEmpty && schema && rules.all (·.2)
      Json.mkObj [("case", Json.str name), ("valid", Json.bool valid),
        ("format_ok", Json.bool (s1.isEmpty && schema)), ("section1", strsJ s1),
        ("schema", Json.bool schema), ("rules", checksJ rules), ("rules_failed", strsJ (failed rules)),
        ("decoded", decoded), ("used_by_sender", Json.bool used)]

/-! ## Main -/

def main (args : List String) : IO UInt32 := do
  let root : System.FilePath := args.getD 0 "."
  let vec ← match ← readJson (root / "erc" / "assets" / "delivery-descriptor" / "vectors.json") with
    | .ok v => pure v
    | .error e => do IO.eprintln s!"vectors.json: {e}"; return 2
  let extra ← match args[1]? with
    | none => pure Json.null
    | some path => match ← readJson (System.FilePath.mk path) with
      | .ok v => pure v
      | .error e => do IO.eprintln s!"{path}: {e}"; return 2
  -- Digests for the commitments, from extra.json.
  let digests : List (Prod (Prod String Bytes) Bytes) := (getArr extra "digests").filterMap (fun d =>
    match unhex (getStr d "input"), unhex (getStr d "digest") with
    | some i, some o => some ((getStr d "hash", i), o)
    | _, _ => none)
  let H : HashFn := fun h input =>
    ((digests.find? (fun d => d.1.1 == hashNameStr h && d.1.2 == input)).map (·.2)).getD []
  -- The registry: each KEM file of vectors.json under the id computed here, which is compared
  -- with the id and canonical text vectors.json gives.
  let mut reg : Registry := []
  let mut regOut : Array Json := #[]
  for k in getArr vec "kems" do
    let file := getStr k "file"
    match ← readJson (root / file) with
    | .error e => regOut := regOut.push (Json.mkObj [("file", Json.str file), ("read_error", Json.str e)])
    | .ok j =>
      let canon := match Json.parse (getStr k "canonical") with
        | .ok c => (c.compress == (getObj j "kem").compress)
        | .error _ => false
      let id := (descriptorId j).toOption.getD []
      match Read.kemDoc j with
      | .error e => regOut := regOut.push (Json.mkObj [("file", Json.str file), ("read_error", Json.str e)])
      | .ok d =>
        reg := reg ++ [(id, d.kem)]
        regOut := regOut.push (Json.mkObj ([("file", Json.str file), ("id", Json.str (getStr k "id")),
          ("canonical_is_file_part", Json.bool canon),
          ("id_equals_vector", Json.bool (some id == unhex (getStr k "id"))),
          ("canonical_equals_vector", Json.bool ((canonicalOf j).toOption == some (getStr k "canonical")))] ++ idFields j))
  -- The profiles vectors.json gives ids for, under the ids computed here.
  let mut profiles : List (Prod Bytes Profile) := []
  let mut profOut : Array Json := #[]
  for p in getArr vec "profiles" do
    let file := getStr p "file"
    match ← readJson (root / file) with
    | .error e => profOut := profOut.push (Json.mkObj [("file", Json.str file), ("read_error", Json.str e)])
    | .ok j =>
      let canon := match Json.parse (getStr p "canonical") with
        | .ok c => (c.compress == (getObj j "profile").compress)
        | .error _ => false
      let id := (descriptorId j).toOption.getD []
      match Read.profileDoc j with
      | .error e => profOut := profOut.push (Json.mkObj [("file", Json.str file), ("read_error", Json.str e)])
      | .ok d =>
        profiles := profiles ++ [(id, d.profile)]
        profOut := profOut.push (Json.mkObj ([("file", Json.str file), ("id", Json.str (getStr p "id")),
          ("canonical_is_file_part", Json.bool canon),
          ("id_equals_vector", Json.bool (some id == unhex (getStr p "id"))),
          ("canonical_equals_vector", Json.bool ((canonicalOf j).toOption == some (getStr p "canonical")))] ++ idFields j))
  -- Which claim files exist (the claims rule takes this as a function).
  let kemDir := root / "checklist" / "descriptors" / "kems"
  let profDir := root / "checklist" / "descriptors" / "profiles"
  let kemFiles ← jsonFiles kemDir
  let profFiles ← jsonFiles profDir
  let mut kemJsons : List (Prod String (Except String Json)) := []
  for f in kemFiles do
    kemJsons := kemJsons ++ [("checklist/descriptors/kems/" ++ f, ← readJson (kemDir / f))]
  let invalid := getArr vec "invalid"
  let extraDocs := getArr extra "descriptors"
  let allKemJsons : List Json := (kemJsons.filterMap (fun e => match e.2 with
      | .ok j => some j
      | .error _ => none)) ++
    ((invalid ++ extraDocs).filter (fun c => getStr c "kind" == "kem")).map (getObj · "document")
  let mut existing : List String := []
  for path in allKemJsons.flatMap claimPaths do
    if ← System.FilePath.pathExists (root / path) then existing := existing ++ [path]
  let fileExists : String -> Bool := fun p => existing.contains p
  -- Every KEM descriptor and profile in checklist/descriptors.
  let kemOut := kemJsons.map (fun e => match e.2 with
    | .error err => Json.mkObj [("file", Json.str e.1), ("valid", Json.bool false), ("read_error", Json.str err)]
    | .ok j => (checkKemJson reg fileExists j).json ([("file", Json.str e.1)] ++ idFields j ++ sizeFields e.1 j))
  let mut profileOut : List Json := []
  for f in profFiles do
    let file := "checklist/descriptors/profiles/" ++ f
    match ← readJson (profDir / f) with
    | .error err => profileOut := profileOut ++ [Json.mkObj [("file", Json.str file), ("valid", Json.bool false),
        ("read_error", Json.str err)]]
    | .ok j =>
      -- Descriptor/Examples.lean writes two profiles' forms as Lean values; they must be the files'.
      let example? : Option (List Form) :=
        if f == "wallet.json" then some walletForms
        else if f == "railgun.json" then some railgunForms else none
      let same : Json := match example?, Read.profileDoc j with
        | some fs, .ok d => Json.bool (fs == d.profile.address.forms)
        | some _, .error _ => Json.bool false
        | none, _ => Json.null
      profileOut := profileOut ++ [(checkProfileJson reg j).json
        ([("file", Json.str file), ("forms_equal_lean_example", same)] ++ idFields j)]
  -- The invalid descriptors of vectors.json, and the descriptor cases of extra.json.
  let caseOut := fun (c : Json) =>
    let d := getObj c "document"
    let o := if getStr c "kind" == "kem" then checkKemJson reg fileExists d else checkProfileJson reg d
    o.json [("case", Json.str (getStr c "case")), ("kind", Json.str (getStr c "kind")),
            ("group", Json.str (getStr c "group"))]
  -- Receivers: the vectors', and extra.json's.
  let recOut := (getArr vec "receivers").map (checkReceiver reg profiles H)
  let extraRecOut := (getArr extra "receivers").map (fun c =>
    match checkReceiver reg profiles H c with
    | .obj kvs => Json.obj (kvs.insert "group" (Json.str (getStr c "group")))
    | j => j)
  -- The same_id texts of vectors.json: identified parts written another way, with their id.
  let sameOut := (getArr vec "same_id").map (fun c =>
    let r : Except String (Prod String Bytes) := do
      let v ← ofJson (← Json.parse (getStr c "text"))
      pure (jcs v, idOf v)
    match r with
    | .ok (canon, id) => Json.mkObj [("what", Json.str (getStr c "what")), ("id", Json.str (getStr c "id")),
        ("lean_id", hexJ id), ("lean_canonical", Json.str canon),
        ("id_equals_vector", Json.bool (some id == unhex (getStr c "id")))]
    | .error e => Json.mkObj [("what", Json.str (getStr c "what")), ("id", Json.str (getStr c "id")),
        ("lean_id", Json.null), ("id_error", Json.str e), ("id_equals_vector", Json.bool false)])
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
      pure (jcs (← ofJson (← Json.parse s)))
    match r with
    | .ok c => Json.mkObj [("lean_canonical", Json.str c)]
    | .error e => Json.mkObj [("lean_canonical", Json.null), ("error", Json.str e)])
  let out := Json.mkObj [
    ("registry", Json.arr regOut), ("profile_ids", Json.arr profOut),
    ("kems", Json.arr kemOut.toArray), ("profiles", Json.arr profileOut.toArray),
    ("invalid", Json.arr (invalid.map caseOut).toArray),
    ("receivers", Json.arr recOut.toArray),
    ("extra_descriptors", Json.arr (extraDocs.map caseOut).toArray),
    ("extra_receivers", Json.arr extraRecOut.toArray),
    ("same_id", Json.arr sameOut.toArray), ("keccak", Json.arr keccakOut.toArray),
    ("jcs", Json.arr jcsOut.toArray)]
  IO.println out.pretty
  return 0
