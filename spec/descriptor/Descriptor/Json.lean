/-
Descriptor/Json.lean -- reading descriptors from JSON (core's `Lean.Data.Json`).

`section1` checks what Section 1 asks of every descriptor and a schema cannot state for every
member: no floating point number, every integer in `[0, 2^53)`, every member name ASCII. The
readers check each member's JSON type, the required members, the enumerations and the byte
strings' form (`0x` and lowercase hex, two digits per byte), and reject a member the format does
not define. Core's parser already rejects a duplicate member name, as I-JSON requires.

What the parser cannot see: it reads `1e2` as the integer 100, so a float written with an
exponent and no fraction passes `section1`.

This module is the executable's input side; no theorem depends on it.
-/
import Lean.Data.Json
import Descriptor.Types

namespace Descriptor.Read

open Lean

abbrev R := Except String

/-! ## Section 1 -/

def maxInt : Int := 9007199254740992

/-- Every violation of Section 1's constraints in a JSON value, with its path. -/
partial def section1 (path : String) (j : Json) : List String :=
  match j with
  | .num n =>
    if n.exponent != 0 then [s!"{path}: a floating point number"]
    else if n.mantissa < 0 || n.mantissa >= maxInt then [s!"{path}: an integer outside [0, 2^53)"]
    else []
  | .arr a => (a.toList.foldl (fun (acc : Prod Nat (List String)) x =>
      (acc.1 + 1, acc.2 ++ section1 s!"{path}/{acc.1}" x)) (0, [])).2
  | .obj kvs => kvs.toList.flatMap (fun kv =>
      (if kv.1.toList.all (fun c => c.toNat < 128) then [] else [s!"{path}: member name {kv.1} is not ASCII"])
        ++ section1 s!"{path}/{kv.1}" kv.2)
  | _ => []

/-! ## Readers -/

def obj (ctx : String) (allowed : List String) (j : Json) : R Json := do
  match j with
  | .obj kvs =>
    for kv in kvs.toList do
      unless allowed.contains kv.1 do throw s!"{ctx}: member {kv.1} is not defined by the format"
    pure j
  | _ => throw s!"{ctx}: not an object"

def req (ctx : String) (j : Json) (k : String) : R Json :=
  match j.getObjVal? k with
  | .ok v => pure v
  | .error _ => throw s!"{ctx}: member {k} is missing"

def opt {a : Type} (j : Json) (k : String) (f : Json -> R a) : R (Option a) :=
  match j.getObjVal? k with
  | .ok v => some <$> f v
  | .error _ => pure none

def str (ctx : String) (j : Json) : R String :=
  match j with
  | .str s => pure s
  | _ => throw s!"{ctx}: not a string"

def nat (ctx : String) (j : Json) : R Nat :=
  match j with
  | .num n => if n.exponent == 0 && n.mantissa >= 0 then pure n.mantissa.toNat
              else throw s!"{ctx}: not a non-negative integer"
  | _ => throw s!"{ctx}: not an integer"

def bool (ctx : String) (j : Json) : R Bool :=
  match j with
  | .bool b => pure b
  | _ => throw s!"{ctx}: not a boolean"

def bytes (ctx : String) (j : Json) : R Bytes := do
  let s ← str ctx j
  match hexToBytes? s with
  | some b => pure b
  | none => throw s!"{ctx}: not a byte string (0x and lowercase hex, two digits per byte)"

def arr {a : Type} (ctx : String) (f : String -> Json -> R a) (j : Json) : R (List a) :=
  match j with
  | .arr xs => (xs.toList.zip (List.range xs.size)).mapM (fun p => f s!"{ctx}/{p.2}" p.1)
  | _ => throw s!"{ctx}: not an array"

/-- An object whose members are all strings, as `(name, value)` pairs. -/
def strMap (ctx : String) (j : Json) : R (List (Prod String String)) :=
  match j with
  | .obj kvs => kvs.toList.mapM (fun kv => do pure (kv.1, ← str s!"{ctx}/{kv.1}" kv.2))
  | _ => throw s!"{ctx}: not an object"

/-- An object whose members are all byte strings. -/
def bytesMap (ctx : String) (j : Json) : R (List (Prod String Bytes)) :=
  match j with
  | .obj kvs => kvs.toList.mapM (fun kv => do pure (kv.1, ← bytes s!"{ctx}/{kv.1}" kv.2))
  | _ => throw s!"{ctx}: not an object"

def format (ctx : String) (j : Json) (name : String) : R Unit := do
  let d ← str s!"{ctx}/descriptor" (← req ctx j "descriptor")
  unless d == name do throw s!"{ctx}: descriptor is {d}, not {name}"

/-! ## kem/v1 -/

def kind (ctx : String) (j : Json) : R Kind := do
  match ← str ctx j with
  | "primitive" => pure .primitive
  | "hybrid" => pure .hybrid
  | s => throw s!"{ctx}: kind {s} is not primitive or hybrid"

def seeded (ctx : String) (j : Json) : R Seeded := do
  let j ← obj ctx ["bytes", "form"] j
  pure { bytes := ← nat s!"{ctx}/bytes" (← req ctx j "bytes"),
         form := ← str s!"{ctx}/form" (← req ctx j "form") }

def kem (ctx : String) (j : Json) : R Kem := do
  let j ← obj ctx ["name", "specification", "kind", "post_quantum", "level", "sizes",
    "seeded_inputs", "input_checks", "components", "combiner", "layout"] j
  let sz ← obj s!"{ctx}/sizes" ["pk", "sk", "ct", "ss"] (← req ctx j "sizes")
  let lv ← req ctx j "level"
  pure {
    name := ← str s!"{ctx}/name" (← req ctx j "name")
    specification := ← str s!"{ctx}/specification" (← req ctx j "specification")
    kind := ← kind s!"{ctx}/kind" (← req ctx j "kind")
    postQuantum := ← bool s!"{ctx}/post_quantum" (← req ctx j "post_quantum")
    level := ← (match lv with
      | .null => pure none
      | v => some <$> nat s!"{ctx}/level" v)
    sizes := { pk := ← nat s!"{ctx}/sizes/pk" (← req ctx sz "pk"),
               sk := ← nat s!"{ctx}/sizes/sk" (← req ctx sz "sk"),
               ct := ← nat s!"{ctx}/sizes/ct" (← req ctx sz "ct"),
               ss := ← nat s!"{ctx}/sizes/ss" (← req ctx sz "ss") }
    seededInputs := ← opt j "seeded_inputs" (fun v => do
      let v ← obj s!"{ctx}/seeded_inputs" ["keygen", "encaps"] v
      pure { keygen := ← seeded s!"{ctx}/seeded_inputs/keygen" (← req ctx v "keygen"),
             encaps := ← seeded s!"{ctx}/seeded_inputs/encaps" (← req ctx v "encaps") })
    inputChecks := ← opt j "input_checks" (arr s!"{ctx}/input_checks" str)
    components := ← opt j "components" (arr s!"{ctx}/components" (fun c v => do
      let v ← obj c ["name", "id"] v
      pure { name := ← str s!"{c}/name" (← req c v "name"), id := ← bytes s!"{c}/id" (← req c v "id") }))
    combiner := ← opt j "combiner" (str s!"{ctx}/combiner")
    layout := ← opt j "layout" (fun v => do
      let v ← obj s!"{ctx}/layout" ["pk", "sk", "ct"] v
      pure { pk := ← opt v "pk" (str s!"{ctx}/layout/pk"), sk := ← opt v "sk" (str s!"{ctx}/layout/sk"),
             ct := ← opt v "ct" (str s!"{ctx}/layout/ct") })
  }

def status (ctx : String) (j : Json) : R Status := do
  match ← str ctx j with
  | "proved-here" => pure .provedHere
  | "cited" => pure .cited
  | "assumed" => pure .assumed
  | "open" => pure .open
  | s => throw s!"{ctx}: status {s} is not proved-here, cited, assumed or open"

def claim (ctx : String) (j : Json) : R Claim := do
  let j ← obj ctx ["property", "model", "status", "source", "where"] j
  pure { property := ← opt j "property" (str s!"{ctx}/property")
         model := ← opt j "model" (str s!"{ctx}/model")
         status := ← opt j "status" (status s!"{ctx}/status")
         source := ← opt j "source" (str s!"{ctx}/source")
         «where» := ← opt j "where" (arr s!"{ctx}/where" str) }

def kemDoc (j : Json) : R KemDoc := do
  let j ← obj "(root)" ["descriptor", "kem", "claims", "notes"] j
  format "(root)" j "kem/v1"
  pure { kem := ← kem "kem" (← req "(root)" j "kem")
         claims := ← opt j "claims" (arr "claims" claim)
         notes := ← opt j "notes" (arr "notes" str) }

/-! ## delivery-profile/v1 -/

def channel (ctx : String) (j : Json) : R Channel := do
  match ← str ctx j with
  | "ledger-log" => pure .ledgerLog
  | "protocol-event" => pure .protocolEvent
  | "data-availability" => pure .dataAvailability
  | "off-ledger" => pure .offLedger
  | s => throw s!"{ctx}: channel {s} is not a kind the draft defines"

def envField (ctx : String) (j : Json) : R EnvField := do
  let j ← obj ctx ["name", "bytes"] j
  let b ← req ctx j "bytes"
  pure { name := ← str s!"{ctx}/name" (← req ctx j "name")
         len := ← (match b with
           | .str "ct" => pure .ct
           | .str "rest" => pure .rest
           | v => Len.fixed <$> nat s!"{ctx}/bytes" v) }

def addrField (ctx : String) (j : Json) : R AddrField := do
  let j ← obj ctx ["name", "value", "bytes", "list"] j
  let name ← str s!"{ctx}/name" (← req ctx j "name")
  let v ← opt j "value" (bytes s!"{ctx}/value")
  let b ← opt j "bytes" (nat s!"{ctx}/bytes")
  let l ← opt j "list" (bool s!"{ctx}/list")
  match v, b, l with
  | some v, none, none => pure { name := name, shape := .value v }
  | none, some n, none => pure { name := name, shape := .bytes n }
  | none, none, some true => pure { name := name, shape := .list }
  | none, none, some false => throw s!"{ctx}: list is false"
  | _, _, _ => throw s!"{ctx}: a field has one of value, bytes and list"

def form (ctx : String) (j : Json) : R Form := do
  let j ← obj ctx ["name", "fields"] j
  pure { name := ← str s!"{ctx}/name" (← req ctx j "name")
         fields := ← arr s!"{ctx}/fields" addrField (← req ctx j "fields") }

def hashName (ctx : String) (j : Json) : R HashName := do
  match ← str ctx j with
  | "SHA3-256" => pure .sha3_256
  | "SHA-256" => pure .sha256
  | "keccak256" => pure .keccak256
  | s => throw s!"{ctx}: hash {s} is not SHA3-256, SHA-256 or keccak256"

def commitment (ctx : String) (j : Json) : R Commitment := do
  let j ← obj ctx ["value", "hash", "label", "take", "over"] j
  pure { value := ← bytes s!"{ctx}/value" (← req ctx j "value")
         hash := ← hashName s!"{ctx}/hash" (← req ctx j "hash")
         label := ← str s!"{ctx}/label" (← req ctx j "label")
         take := ← nat s!"{ctx}/take" (← req ctx j "take")
         over := ← arr s!"{ctx}/over" str (← req ctx j "over") }

def role (ctx : String) (j : Json) : R Role := do
  match ← str ctx j with
  | "default" => pure .default
  | "backup" => pure .backup
  | "retired" => pure .retired
  | s => throw s!"{ctx}: role {s} is not default, backup or retired"

def suite (ctx : String) (j : Json) : R Suite := do
  let j ← obj ctx ["id", "name", "kem", "role", "listed_component", "address_components"] j
  pure { id := ← bytes s!"{ctx}/id" (← req ctx j "id")
         name := ← str s!"{ctx}/name" (← req ctx j "name")
         kem := ← bytes s!"{ctx}/kem" (← req ctx j "kem")
         role := ← role s!"{ctx}/role" (← req ctx j "role")
         listedComponent := ← opt j "listed_component" (str s!"{ctx}/listed_component")
         addressComponents := (← opt j "address_components" (strMap s!"{ctx}/address_components")).getD [] }

def agility (ctx : String) (j : Json) : R Agility := do
  let j ← obj ctx ["suite_id_bytes", "reserved_ids", "experimental_ids", "binding", "unknown_suite",
    "order", "max_active_suites", "deny", "canary", "pause", "mandatory_suites", "suites"] j
  pure {
    suiteIdBytes := ← nat s!"{ctx}/suite_id_bytes" (← req ctx j "suite_id_bytes")
    reservedIds := ← arr s!"{ctx}/reserved_ids" bytes (← req ctx j "reserved_ids")
    experimentalIds := ← opt j "experimental_ids" (arr s!"{ctx}/experimental_ids" bytes)
    binding := ← opt j "binding" (fun v => do
      let v ← obj s!"{ctx}/binding" ["where", "construction"] v
      pure { «where» := ← str s!"{ctx}/binding/where" (← req ctx v "where"),
             construction := ← str s!"{ctx}/binding/construction" (← req ctx v "construction") })
    unknownSuite := ← opt j "unknown_suite" (str s!"{ctx}/unknown_suite")
    order := ← str s!"{ctx}/order" (← req ctx j "order")
    maxActiveSuites := ← nat s!"{ctx}/max_active_suites" (← req ctx j "max_active_suites")
    deny := ← str s!"{ctx}/deny" (← req ctx j "deny")
    canary := ← opt j "canary" (str s!"{ctx}/canary")
    pause := ← opt j "pause" (str s!"{ctx}/pause")
    mandatorySuites := ← opt j "mandatory_suites" (arr s!"{ctx}/mandatory_suites" bytes)
    suites := ← arr s!"{ctx}/suites" suite (← req ctx j "suites")
  }

def profile (ctx : String) (j : Json) : R Profile := do
  let j ← obj ctx ["name", "specification", "notification", "envelope", "derivation",
    "note_encryption", "one_time_address", "match", "address", "kem", "agility"] j
  let n ← obj s!"{ctx}/notification" ["channel", "where", "fields", "retention"] (← req ctx j "notification")
  let e ← obj s!"{ctx}/envelope" ["fields"] (← req ctx j "envelope")
  let ne ← obj s!"{ctx}/note_encryption" ["aead", "nonce", "associated_data", "bind"] (← req ctx j "note_encryption")
  let ota ← obj s!"{ctx}/one_time_address" ["form", "spending_schemes", "reserved_spending_schemes"]
    (← req ctx j "one_time_address")
  let ad ← obj s!"{ctx}/address" ["where", "authorization", "forms", "commitment"] (← req ctx j "address")
  pure {
    name := ← str s!"{ctx}/name" (← req ctx j "name")
    specification := ← str s!"{ctx}/specification" (← req ctx j "specification")
    notification := {
      channel := ← channel s!"{ctx}/notification/channel" (← req ctx n "channel")
      «where» := ← str s!"{ctx}/notification/where" (← req ctx n "where")
      fields := ← strMap s!"{ctx}/notification/fields" (← req ctx n "fields")
      retention := ← opt n "retention" (str s!"{ctx}/notification/retention") }
    envelope := ← arr s!"{ctx}/envelope/fields" envField (← req ctx e "fields")
    derivation := ← strMap s!"{ctx}/derivation" (← req ctx j "derivation")
    noteEncryption := {
      aead := ← str s!"{ctx}/note_encryption/aead" (← req ctx ne "aead")
      nonce := ← str s!"{ctx}/note_encryption/nonce" (← req ctx ne "nonce")
      associatedData := ← str s!"{ctx}/note_encryption/associated_data" (← req ctx ne "associated_data")
      bind := ← str s!"{ctx}/note_encryption/bind" (← req ctx ne "bind") }
    oneTimeAddress := {
      form := ← str s!"{ctx}/one_time_address/form" (← req ctx ota "form")
      spendingSchemes := ← opt ota "spending_schemes" (strMap s!"{ctx}/one_time_address/spending_schemes")
      reservedSpendingSchemes := ← opt ota "reserved_spending_schemes"
        (arr s!"{ctx}/one_time_address/reserved_spending_schemes" bytes) }
    «match» := ← str s!"{ctx}/match" (← req ctx j "match")
    address := {
      «where» := ← str s!"{ctx}/address/where" (← req ctx ad "where")
      authorization := ← str s!"{ctx}/address/authorization" (← req ctx ad "authorization")
      forms := ← arr s!"{ctx}/address/forms" form (← req ctx ad "forms")
      commitment := ← opt ad "commitment" (commitment s!"{ctx}/address/commitment") }
    kem := ← opt j "kem" (bytes s!"{ctx}/kem")
    agility := ← opt j "agility" (agility s!"{ctx}/agility")
  }

def implementation (ctx : String) (j : Json) : R Implementation := do
  let j ← obj ctx ["suite", "name", "code", "evidence"] j
  pure { suite := ← opt j "suite" (bytes s!"{ctx}/suite")
         name := ← str s!"{ctx}/name" (← req ctx j "name")
         code := ← opt j "code" (arr s!"{ctx}/code" str)
         evidence := ← opt j "evidence" (arr s!"{ctx}/evidence" str) }

def profileDoc (j : Json) : R ProfileDoc := do
  let j ← obj "(root)" ["descriptor", "profile", "implementations", "notes"] j
  format "(root)" j "delivery-profile/v1"
  pure { profile := ← profile "profile" (← req "(root)" j "profile")
         implementations := ← opt j "implementations" (arr "implementations" implementation)
         notes := ← opt j "notes" (arr "notes" str) }

/-! ## receiver/v1 -/

def entry (ctx : String) (j : Json) : R (Prod Bytes Bytes) := do
  let j ← obj ctx ["id", "pk"] j
  pure (← bytes s!"{ctx}/id" (← req ctx j "id"), ← bytes s!"{ctx}/pk" (← req ctx j "pk"))

def partDoc (j : Json) : R Part := do
  let j ← obj "(root)" ["descriptor", "receiver"] j
  format "(root)" j "receiver/v1"
  let r ← obj "receiver" ["profile", "suites", "kem_pk", "spending", "fields", "commitment"]
    (← req "(root)" j "receiver")
  pure { profile := ← bytes "receiver/profile" (← req "receiver" r "profile")
         suites := ← opt r "suites" (arr "receiver/suites" entry)
         kemPk := ← opt r "kem_pk" (bytes "receiver/kem_pk")
         spending := ← opt r "spending" (arr "receiver/spending" entry)
         fields := ← opt r "fields" (bytesMap "receiver/fields")
         commitment := ← opt r "commitment" (bytes "receiver/commitment") }

end Descriptor.Read
