/-
Descriptor/Json.lean -- reading descriptors from JSON (core's `Lean.Data.Json`).

`section1` checks what Section 1 asks of every descriptor and a schema cannot state for every
member: no number written with a fraction or an exponent, even when its value is an integer
(`32.0`, `3.2e1`), every integer in `[0, 2^53)`, every member name ASCII. Core's parser reads
`3.2e1` as the integer 32 and forgets how it was written, so `parse` is core's parser with
another number reader (`numToken`): a number written with a fraction or an exponent keeps its
value and gets a nonzero exponent, which `section1` rejects. A number is decimal digits only:
the parser rejects a sign, `-0` included. It also rejects a `\u` escape of a lone surrogate, which
I-JSON excludes and core's parser would read as U+FFFD.

The readers check each member's JSON type, the required members, the enumerations and the byte
strings' form (`0x` and lowercase hex, two digits per byte), and reject a member the format does
not define. A profile's member that the base draft does not define is read as an extension
member if it is an object (`agility`, which this reader implements, or another, which rule A2
rejects). A receiver's part may carry members the base draft and the agility part do not define,
as its schema allows, and rule A2 rejects them. The parser rejects a duplicate member name, as
I-JSON requires.

This module is the executable's input side; no theorem depends on it.
-/
import Lean.Data.Json
import Descriptor.Types

namespace Descriptor.Read

open Lean

abbrev R := Except String

/-! ## Parsing, with numbers as written -/

section Parser

open Std.Internal.Parsec Std.Internal.Parsec.String

/-- A number, without a sign. One written with a fraction or an exponent keeps its value, with
an exponent of at least 1 (`32.0` and `3.2e1` are both `320 * 10^-1`). -/
def numToken : Parser JsonNumber := do
  let sign ← Lean.Json.Parser.numSign
  if sign == -1 then fail "a number with a sign"
  let whole ← Lean.Json.Parser.nat
  let mut res : JsonNumber := JsonNumber.fromInt (sign * whole)
  let mut written := false
  if !(← isEof) then
    let c ← peek!
    if c == '.' then
      skip
      let (n, d) ← Lean.Json.Parser.natNumDigits
      if d > USize.size then fail "too many decimals"
      res := JsonNumber.mk (sign * (whole * (10 ^ d : Nat) + n)) d
      written := true
  if !(← isEof) then
    let c ← peek!
    if c == 'e' || c == 'E' then
      skip
      written := true
      let c ← peek!
      if c == '-' then
        skip
        let n ← Lean.Json.Parser.natMaybeZero
        res := res.shiftr n
      else
        if c == '+' then skip
        let n ← Lean.Json.Parser.natMaybeZero
        if n > 100000 then fail "exponent too large"
        res := res.shiftl n
  if written && res.exponent == 0 then res := JsonNumber.mk (res.mantissa * 10) 1
  return res

mutual

  partial def arrayCore (acc : Array Json) : Parser (Array Json) := do
    let hd ← anyCore
    let acc' := acc.push hd
    let c ← any
    if c == ']' then
      ws
      return acc'
    else if c == ',' then
      ws
      arrayCore acc'
    else
      fail "unexpected character in array"

  partial def objectCore (kvs : Std.TreeMap.Raw String Json) :
      Parser (Std.TreeMap.Raw String Json) := do
    Lean.Json.Parser.lookahead (fun c => c == '"') "\""; skip
    let k ← Lean.Json.Parser.str; ws
    if kvs.contains k then fail s!"duplicate object key {k.quote}"
    Lean.Json.Parser.lookahead (fun c => c == ':') ":"; skip; ws
    let v ← anyCore
    let c ← any
    if c == '}' then
      ws
      return kvs.insert k v
    else if c == ',' then
      ws
      objectCore (kvs.insert k v)
    else
      fail "unexpected character in object"

  partial def anyCore : Parser Json := do
    let c ← peek!
    if c == '[' then
      skip; ws
      let c ← peek!
      if c == ']' then
        skip; ws
        return Json.arr (Array.mkEmpty 0)
      else
        let a ← arrayCore (Array.mkEmpty 4)
        return Json.arr a
    else if c == '{' then
      skip; ws
      let c ← peek!
      if c == '}' then
        skip; ws
        return Json.obj ∅
      else
        let kvs ← objectCore ∅
        return Json.obj kvs
    else if c == '\"' then
      skip
      let s ← Lean.Json.Parser.str
      ws
      return Json.str s
    else if c == 'f' then
      skipString "false"; ws
      return Json.bool false
    else if c == 't' then
      skipString "true"; ws
      return Json.bool true
    else if c == 'n' then
      skipString "null"; ws
      return Json.null
    else if c == '-' || ('0' <= c && c <= '9') then
      let n ← numToken
      ws
      return Json.num n
    else
      fail "unexpected input"

end

/-- The value of four hexadecimal digits. -/
def hex4 (cs : List Char) : Option Nat :=
  cs.foldlM (fun acc c =>
    if '0' <= c && c <= '9' then some (16 * acc + (c.toNat - '0'.toNat))
    else if 'a' <= c && c <= 'f' then some (16 * acc + (c.toNat - 'a'.toNat + 10))
    else if 'A' <= c && c <= 'F' then some (16 * acc + (c.toNat - 'A'.toNat + 10))
    else none) 0

/-- I-JSON (RFC 7493, Section 2.1): a `\u` escape of a surrogate is a high surrogate followed by
an escaped low one. Core's parser reads a lone surrogate as U+FFFD; this scan of the text's
escapes rejects it first. A backslash appears only inside a string of a JSON text. -/
partial def surrogatesPaired : List Char -> Bool
  | [] => true
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    match hex4 [a, b, c, d] with
    | none => surrogatesPaired rest
    | some v =>
      if 0xD800 <= v && v < 0xDC00 then
        match rest with
        | '\\' :: 'u' :: e :: f :: g :: h :: rest' =>
          match hex4 [e, f, g, h] with
          | some x => 0xDC00 <= x && x < 0xE000 && surrogatesPaired rest'
          | none => false
        | _ => false
      else !(0xDC00 <= v && v < 0xE000) && surrogatesPaired rest
  | '\\' :: _ :: rest => surrogatesPaired rest
  | _ :: rest => surrogatesPaired rest

/-- A JSON text, surrounded by optional whitespace, with no lone surrogate escape. -/
def parse (s : String) : Except String Json :=
  if surrogatesPaired s.toList then Parser.run (do ws; let res ← anyCore; eof; return res) s
  else .error "a \\u escape of a lone surrogate (I-JSON)"

end Parser

/-! ## Section 1 -/

def maxInt : Int := 9007199254740992

/-- Every violation of Section 1's constraints in a JSON value, with its path. -/
partial def section1 (path : String) (j : Json) : List String :=
  match j with
  | .num n =>
    if n.exponent != 0 then [s!"{path}: a number written with a fraction or an exponent"]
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

/-- A claim; a profile's claims may also name the suites they cover. -/
def claimWith (withSuites : Bool) (ctx : String) (j : Json) : R Claim := do
  let j ← obj ctx (["property", "model", "status", "source", "where"] ++
    (if withSuites then ["suites"] else [])) j
  pure { property := ← opt j "property" (str s!"{ctx}/property")
         model := ← opt j "model" (str s!"{ctx}/model")
         status := ← opt j "status" (status s!"{ctx}/status")
         source := ← opt j "source" (str s!"{ctx}/source")
         «where» := ← opt j "where" (arr s!"{ctx}/where" str)
         suites := ← opt j "suites" (arr s!"{ctx}/suites" bytes) }

def kemDoc (j : Json) : R KemDoc := do
  let j ← obj "(root)" ["descriptor", "kem", "claims", "notes"] j
  format "(root)" j "kem/v1"
  pure { kem := ← kem "kem" (← req "(root)" j "kem")
         claims := ← opt j "claims" (arr "claims" (claimWith false))
         notes := ← opt j "notes" (arr "notes" str) }

/-! ## delivery-profile/v1 -/

def channel (ctx : String) (j : Json) : R Channel := do
  match ← str ctx j with
  | "ledger-log" => pure .ledgerLog
  | "protocol-event" => pure .protocolEvent
  | "data-availability" => pure .dataAvailability
  | "off-ledger" => pure .offLedger
  | "transaction-calldata" => pure .transactionCalldata
  | s => throw s!"{ctx}: channel {s} is not a kind the draft defines"

def notePart (ctx : String) (j : Json) : R NotePart := do
  let j ← obj ctx ["part", "channel", "where", "fields", "retention"] j
  pure { part := ← str s!"{ctx}/part" (← req ctx j "part")
         channel := ← channel s!"{ctx}/channel" (← req ctx j "channel")
         «where» := ← str s!"{ctx}/where" (← req ctx j "where")
         fields := ← strMap s!"{ctx}/fields" (← req ctx j "fields")
         retention := ← opt j "retention" (str s!"{ctx}/retention") }

def envField (ctx : String) (j : Json) : R EnvField := do
  let j ← obj ctx ["name", "bytes", "part", "component", "points_to", "min", "allow_empty"] j
  let b ← req ctx j "bytes"
  pure { name := ← str s!"{ctx}/name" (← req ctx j "name")
         len := ← (match b with
           | .str "ct" => pure .ct
           | .str "rest" => pure .rest
           | v => Len.fixed <$> nat s!"{ctx}/bytes" v)
         part := ← opt j "part" (str s!"{ctx}/part")
         component := ← opt j "component" (str s!"{ctx}/component")
         pointsTo := ← opt j "points_to" (str s!"{ctx}/points_to")
         min := ← opt j "min" (nat s!"{ctx}/min")
         allowEmpty := ← opt j "allow_empty" (bool s!"{ctx}/allow_empty") }

def encoding (ctx : String) (j : Json) : R Encoding := do
  match ← str ctx j with
  | "sec1-compressed-secp256k1" => pure .sec1CompressedSecp256k1
  | s => throw s!"{ctx}: encoding {s} is not one the draft defines"

def addrField (ctx : String) (j : Json) : R AddrField := do
  let j ← obj ctx ["name", "value", "bytes", "list", "encoding"] j
  let name ← str s!"{ctx}/name" (← req ctx j "name")
  let v ← opt j "value" (bytes s!"{ctx}/value")
  let b ← opt j "bytes" (nat s!"{ctx}/bytes")
  let l ← opt j "list" (bool s!"{ctx}/list")
  let e ← opt j "encoding" (encoding s!"{ctx}/encoding")
  match v, b, l with
  | some v, none, none => pure { name := name, shape := .value v, encoding := e }
  | none, some n, none => pure { name := name, shape := .bytes n, encoding := e }
  | none, none, some true => pure { name := name, shape := .list, encoding := e }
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

def optionBit (ctx : String) (j : Json) : R OptionBit := do
  let j ← obj ctx ["where", "authorization", "bytes", "bit", "meaning"] j
  pure { «where» := ← str s!"{ctx}/where" (← req ctx j "where")
         authorization := ← str s!"{ctx}/authorization" (← req ctx j "authorization")
         bytes := ← nat s!"{ctx}/bytes" (← req ctx j "bytes")
         bit := ← nat s!"{ctx}/bit" (← req ctx j "bit")
         meaning := ← str s!"{ctx}/meaning" (← req ctx j "meaning") }

def keySource (ctx : String) (j : Json) : R KeySource := do
  match j.getObjVal? "profiles" with
  | .ok ps =>
    let j ← obj ctx ["profiles", "derivation"] j
    pure (.profiles (← arr s!"{ctx}/profiles" bytes ps)
      (← str s!"{ctx}/derivation" (← req ctx j "derivation")))
  | .error _ =>
    let j ← obj ctx ["text"] j
    pure (.text (← str s!"{ctx}/text" (← req ctx j "text")))

def channelPart (ctx : String) (j : Json) : R ChannelPart := do
  let j ← obj ctx ["key_source", "payment_secret", "first_counter", "counter_rule", "window",
    "requirements", "consent_option", "ratchet"] j
  let rq ← obj s!"{ctx}/requirements" ["same_inputs", "secrecy", "independence", "consent", "recovery"]
    (← req ctx j "requirements")
  pure {
    keySource := ← keySource s!"{ctx}/key_source" (← req ctx j "key_source")
    paymentSecret := ← str s!"{ctx}/payment_secret" (← req ctx j "payment_secret")
    firstCounter := ← nat s!"{ctx}/first_counter" (← req ctx j "first_counter")
    counterRule := ← str s!"{ctx}/counter_rule" (← req ctx j "counter_rule")
    window := ← nat s!"{ctx}/window" (← req ctx j "window")
    requirements := {
      sameInputs := ← str s!"{ctx}/requirements/same_inputs" (← req ctx rq "same_inputs")
      secrecy := ← str s!"{ctx}/requirements/secrecy" (← req ctx rq "secrecy")
      independence := ← str s!"{ctx}/requirements/independence" (← req ctx rq "independence")
      consent := ← str s!"{ctx}/requirements/consent" (← req ctx rq "consent")
      recovery := ← str s!"{ctx}/requirements/recovery" (← req ctx rq "recovery") }
    consentOption := ← opt j "consent_option" (optionBit s!"{ctx}/consent_option")
    ratchet := ← opt j "ratchet" (str s!"{ctx}/ratchet")
  }

def agility (ctx : String) (j : Json) : R Agility := do
  let j ← obj ctx ["suite_id_bytes", "reserved_ids", "experimental_ids", "binding", "unknown_suite",
    "order", "max_active_suites", "deny", "canary", "pause", "mandatory_suites", "suites"] j
  pure {
    suiteIdBytes := ← nat s!"{ctx}/suite_id_bytes" (← req ctx j "suite_id_bytes")
    reservedIds := ← arr s!"{ctx}/reserved_ids" bytes (← req ctx j "reserved_ids")
    experimentalIds := ← opt j "experimental_ids" (fun v => do
      let v ← obj s!"{ctx}/experimental_ids" ["first", "last"] v
      pure { first := ← bytes s!"{ctx}/experimental_ids/first" (← req ctx v "first"),
             last := ← bytes s!"{ctx}/experimental_ids/last" (← req ctx v "last") })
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

def keySpec (ctx : String) (j : Json) : R KeySpec := do
  let j ← obj ctx ["bytes", "encoding"] j
  pure { bytes := ← nat s!"{ctx}/bytes" (← req ctx j "bytes")
         encoding := ← opt j "encoding" (encoding s!"{ctx}/encoding") }

def spendScheme (ctx : String) (j : Json) : R SpendScheme := do
  let j ← obj ctx ["construction", "key"] j
  pure { construction := ← str s!"{ctx}/construction" (← req ctx j "construction")
         key := ← keySpec s!"{ctx}/key" (← req ctx j "key") }

def address (ctx : String) (j : Json) : R Address := do
  let ad ← obj ctx ["where", "authorization", "forms", "commitment", "option"] j
  pure {
    «where» := ← str s!"{ctx}/where" (← req ctx ad "where")
    authorization := ← str s!"{ctx}/authorization" (← req ctx ad "authorization")
    forms := ← arr s!"{ctx}/forms" form (← req ctx ad "forms")
    commitment := ← opt ad "commitment" (commitment s!"{ctx}/commitment")
    option := ← opt ad "option" (optionBit s!"{ctx}/option") }

/-- The members the base draft defines in `profile`. -/
def baseMembers : List String :=
  ["name", "specification", "notification", "envelope", "derivation", "note_encryption",
   "one_time_address", "match", "address", "kem", "channel"]

def profile (ctx : String) (j : Json) : R Profile := do
  -- A member the base draft does not define is an extension member, an object.
  let others ← match j with
    | .obj kvs => kvs.toList.filterMapM (fun kv => do
        if baseMembers.contains kv.1 then pure none
        else match kv.2 with
          | .obj _ => pure (some kv.1)
          | _ => throw s!"{ctx}: member {kv.1} is not defined by the format")
    | _ => throw s!"{ctx}: not an object"
  let e ← obj s!"{ctx}/envelope" ["fields"] (← req ctx j "envelope")
  let ota ← obj s!"{ctx}/one_time_address" ["form", "spending_schemes", "reserved_spending_schemes"]
    (← req ctx j "one_time_address")
  pure {
    name := ← str s!"{ctx}/name" (← req ctx j "name")
    specification := ← str s!"{ctx}/specification" (← req ctx j "specification")
    notification := ← arr s!"{ctx}/notification" notePart (← req ctx j "notification")
    envelope := ← arr s!"{ctx}/envelope/fields" envField (← req ctx e "fields")
    derivation := ← strMap s!"{ctx}/derivation" (← req ctx j "derivation")
    noteEncryption := ← opt j "note_encryption" (fun v => do
      let ne ← obj s!"{ctx}/note_encryption" ["aead", "nonce", "associated_data", "bind"] v
      pure {
        aead := ← str s!"{ctx}/note_encryption/aead" (← req ctx ne "aead")
        nonce := ← str s!"{ctx}/note_encryption/nonce" (← req ctx ne "nonce")
        associatedData := ← str s!"{ctx}/note_encryption/associated_data" (← req ctx ne "associated_data")
        bind := ← str s!"{ctx}/note_encryption/bind" (← req ctx ne "bind") })
    oneTimeAddress := {
      form := ← str s!"{ctx}/one_time_address/form" (← req ctx ota "form")
      spendingSchemes := ← opt ota "spending_schemes" (fun v => match v with
        | .obj kvs => kvs.toList.mapM (fun kv => do
            pure (kv.1, ← spendScheme s!"{ctx}/one_time_address/spending_schemes/{kv.1}" kv.2))
        | _ => throw s!"{ctx}/one_time_address/spending_schemes: not an object")
      reservedSpendingSchemes := ← opt ota "reserved_spending_schemes"
        (arr s!"{ctx}/one_time_address/reserved_spending_schemes" bytes) }
    «match» := ← str s!"{ctx}/match" (← req ctx j "match")
    address := ← opt j "address" (address s!"{ctx}/address")
    kem := ← opt j "kem" (bytes s!"{ctx}/kem")
    channel := ← opt j "channel" (channelPart s!"{ctx}/channel")
    agility := ← opt j "agility" (agility s!"{ctx}/agility")
    otherMembers := others.filter (· != "agility")
  }

def implementation (ctx : String) (j : Json) : R Implementation := do
  let j ← obj ctx ["suite", "name", "code", "evidence"] j
  pure { suite := ← opt j "suite" (bytes s!"{ctx}/suite")
         name := ← str s!"{ctx}/name" (← req ctx j "name")
         code := ← opt j "code" (arr s!"{ctx}/code" str)
         evidence := ← opt j "evidence" (arr s!"{ctx}/evidence" str) }

def profileDoc (j : Json) : R ProfileDoc := do
  let j ← obj "(root)" ["descriptor", "profile", "implementations", "claims", "notes"] j
  format "(root)" j "delivery-profile/v1"
  pure { profile := ← profile "profile" (← req "(root)" j "profile")
         implementations := ← opt j "implementations" (arr "implementations" implementation)
         claims := ← opt j "claims" (arr "claims" (claimWith true))
         notes := ← opt j "notes" (arr "notes" str) }

/-! ## receiver/v1 -/

def entry (ctx : String) (j : Json) : R (Prod Bytes Bytes) := do
  let j ← obj ctx ["id", "pk"] j
  pure (← bytes s!"{ctx}/id" (← req ctx j "id"), ← bytes s!"{ctx}/pk" (← req ctx j "pk"))

/-- The members of `receiver` the base draft defines, with the agility part's `suites`. -/
def partMembers : List String := ["profile", "suites", "kem_pk", "spending", "fields", "commitment"]

def partDoc (j : Json) : R Part := do
  let j ← obj "(root)" ["descriptor", "receiver"] j
  format "(root)" j "receiver/v1"
  let r ← req "(root)" j "receiver"
  let names ← match r with
    | .obj kvs => pure (kvs.toList.map (·.1))
    | _ => throw "receiver: not an object"
  pure { profile := ← bytes "receiver/profile" (← req "receiver" r "profile")
         suites := ← opt r "suites" (arr "receiver/suites" entry)
         kemPk := ← opt r "kem_pk" (bytes "receiver/kem_pk")
         spending := ← opt r "spending" (arr "receiver/spending" entry)
         fields := ← opt r "fields" (bytesMap "receiver/fields")
         commitment := ← opt r "commitment" (bytes "receiver/commitment")
         otherMembers := names.filter (fun n => !partMembers.contains n) }

end Descriptor.Read
