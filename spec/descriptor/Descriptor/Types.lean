/-
Descriptor/Types.lean -- the three formats of the delivery descriptor draft as Lean types.

`kem/v1` (Section 2), `delivery-profile/v1` (Section 3, with the agility part of Section 4) and
`receiver/v1` (Section 5). Every member of the draft's tables has a field; an OPTIONAL member is
an `Option`. A few members the schema requires are also `Option` here (a claim's `source`, the
agility part's `binding` and `unknown_suite`), so that the rule that names them can be stated as
a check on the typed value. Byte strings are `Bytes`; text is `String`. Ids are the 32 bytes of
the id. The rules take them as given, and `Descriptor/Jcs.lean` computes them from JSON.
-/
import Descriptor.Bytes

namespace Descriptor

/-! ## kem/v1 (Section 2) -/

inductive Kind where
  | primitive
  | hybrid
  deriving DecidableEq, Repr

structure Sizes where
  pk : Nat
  sk : Nat
  ct : Nat
  ss : Nat
  deriving DecidableEq, Repr

/-- The length and form of the randomness a deterministic function takes. -/
structure Seeded where
  bytes : Nat
  form : String
  deriving DecidableEq, Repr

structure SeededInputs where
  keygen : Seeded
  encaps : Seeded
  deriving DecidableEq, Repr

/-- A hybrid's component: its name and the id of its KEM descriptor. -/
structure Component where
  name : String
  id : Bytes
  deriving DecidableEq, Repr

/-- How a hybrid's `pk`, `sk` and `ct` hold the components'. -/
structure Layout where
  pk : Option String
  sk : Option String
  ct : Option String
  deriving DecidableEq, Repr

/-- The identified part `kem` of a KEM descriptor. -/
structure Kem where
  name : String
  specification : String
  kind : Kind
  postQuantum : Bool
  level : Option Nat
  sizes : Sizes
  seededInputs : Option SeededInputs
  inputChecks : Option (List String)
  components : Option (List Component)
  combiner : Option String
  layout : Option Layout
  deriving DecidableEq, Repr

inductive Status where
  | provedHere
  | cited
  | assumed
  | «open»
  deriving DecidableEq, Repr

/-- A claim. `property`, `status` and `source` are required by the draft; they are `Option`
here so that the claims rule states them. -/
structure Claim where
  property : Option String
  model : Option String
  status : Option Status
  source : Option String
  «where» : Option (List String)
  deriving DecidableEq, Repr

/-- A `kem/v1` descriptor. `claims` and `notes` are outside the id. -/
structure KemDoc where
  kem : Kem
  claims : Option (List Claim)
  notes : Option (List String)
  deriving DecidableEq, Repr

/-! ## delivery-profile/v1 (Sections 3 and 4) -/

inductive Channel where
  | ledgerLog
  | protocolEvent
  | dataAvailability
  | offLedger
  deriving DecidableEq, Repr

structure Notification where
  channel : Channel
  «where» : String
  fields : List (Prod String String)
  retention : Option String
  deriving DecidableEq, Repr

/-- An envelope field's length: a number of bytes, the ciphertext length `ct` of the KEM whose
key the receiver lists, or `rest`, the bytes that remain. -/
inductive Len where
  | fixed (n : Nat)
  | ct
  | rest
  deriving DecidableEq, Repr

structure EnvField where
  name : String
  len : Len
  deriving DecidableEq, Repr

/-- An address field: fixed bytes (`value`), a number of opaque bytes (`bytes`), or the list
`count(1) || count x (id(1) || u16be(len) || key)` (`list`). -/
inductive Shape where
  | value (v : Bytes)
  | bytes (n : Nat)
  | list
  deriving DecidableEq, Repr

structure AddrField where
  name : String
  shape : Shape
  deriving DecidableEq, Repr

/-- An address form: a name and its fields in order. -/
structure Form where
  name : String
  fields : List AddrField
  deriving DecidableEq, Repr

inductive HashName where
  | sha3_256
  | sha256
  | keccak256
  deriving DecidableEq, Repr

/-- `commitment = value || hash(UTF-8(label) || form bytes)[0..take]`. -/
structure Commitment where
  value : Bytes
  hash : HashName
  label : String
  take : Nat
  over : List String
  deriving DecidableEq, Repr

structure Address where
  «where» : String
  authorization : String
  forms : List Form
  commitment : Option Commitment
  deriving DecidableEq, Repr

structure NoteEncryption where
  aead : String
  nonce : String
  associatedData : String
  bind : String
  deriving DecidableEq, Repr

structure OneTimeAddress where
  form : String
  spendingSchemes : Option (List (Prod String String))
  reservedSpendingSchemes : Option (List Bytes)
  deriving DecidableEq, Repr

inductive Role where
  | default
  | backup
  | retired
  deriving DecidableEq, Repr

structure Binding where
  «where» : String
  construction : String
  deriving DecidableEq, Repr

/-- A suite of the agility part. `addressComponents` maps a component's name to the address
field that carries its key. -/
structure Suite where
  id : Bytes
  name : String
  kem : Bytes
  role : Role
  listedComponent : Option String
  addressComponents : List (Prod String String)
  deriving DecidableEq, Repr

/-- The agility part (Section 4). `binding` and `unknownSuite` are required by the schema and
by rule 4.5; they are `Option` here so that rule 4.5 states them. -/
structure Agility where
  suiteIdBytes : Nat
  reservedIds : List Bytes
  experimentalIds : Option (List Bytes)
  binding : Option Binding
  unknownSuite : Option String
  order : String
  maxActiveSuites : Nat
  deny : String
  canary : Option String
  pause : Option String
  mandatorySuites : Option (List Bytes)
  suites : List Suite
  deriving DecidableEq, Repr

/-- The identified part `profile` of a delivery profile. The draft requires one of `kem` and
`agility` and not both; that is a check (`rule30`), so both are `Option` here. -/
structure Profile where
  name : String
  specification : String
  notification : Notification
  envelope : List EnvField
  derivation : List (Prod String String)
  noteEncryption : NoteEncryption
  oneTimeAddress : OneTimeAddress
  «match» : String
  address : Address
  kem : Option Bytes
  agility : Option Agility
  deriving DecidableEq, Repr

structure Implementation where
  suite : Option Bytes
  name : String
  code : Option (List String)
  evidence : Option (List String)
  deriving DecidableEq, Repr

/-- A `delivery-profile/v1` descriptor. `implementations` and `notes` are outside the id. -/
structure ProfileDoc where
  profile : Profile
  implementations : Option (List Implementation)
  notes : Option (List String)
  deriving DecidableEq, Repr

/-! ## receiver/v1 (Section 5) -/

/-- A receiver's part: the profile's id, its suites in its order (under the agility part) or
its one key (under one KEM), its spending keys, other fields of its address by name, and the
commitment its address carries. Each list entry is `(id, pk)`. -/
structure Part where
  profile : Bytes
  suites : Option (List (Prod Bytes Bytes))
  kemPk : Option Bytes
  spending : Option (List (Prod Bytes Bytes))
  fields : Option (List (Prod String Bytes))
  commitment : Option Bytes
  deriving DecidableEq, Repr

/-! ## KEM descriptors by id -/

/-- The KEM descriptors a reader knows, by id: each id with the identified part it names. The
rules take the ids as given; the executable computes them (`Descriptor/Jcs.lean`). -/
abbrev Registry := List (Prod Bytes Kem)

def Registry.lookup (reg : Registry) (id : Bytes) : Option Kem :=
  (reg.find? (fun e => e.1 == id)).map (·.2)

end Descriptor
