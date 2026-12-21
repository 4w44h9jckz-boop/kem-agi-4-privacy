/-
Descriptor/Types.lean -- the three formats of the delivery descriptor draft as Lean types.

`kem/v1` (Section 2), `delivery-profile/v1` (Section 3, with its delivery choices `kem` and
`channel`, and the suites draft's extension `agility`) and `receiver/v1` (Section 5). Every
member of the drafts' tables has a field; an OPTIONAL member is an `Option`. A few members the
schema requires are also `Option` here (a claim's `source`, the agility part's `binding` and
`unknown_suite`), so that the rule that names them can be stated as a check on the typed value.
Byte strings are `Bytes`; text is `String`. Ids are the 32 bytes of the id. The rules take them
as given, and `Descriptor/Jcs.lean` computes them from JSON.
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
here so that the claims rule states them. `suites`, the suite ids a claim covers, is a member of
a profile's claims only. -/
structure Claim where
  property : Option String
  model : Option String
  status : Option Status
  source : Option String
  «where» : Option (List String)
  suites : Option (List Bytes)
  deriving DecidableEq, Repr

/-- A `kem/v1` descriptor. `claims` and `notes` are outside the id. -/
structure KemDoc where
  kem : Kem
  claims : Option (List Claim)
  notes : Option (List String)
  deriving DecidableEq, Repr

/-! ## delivery-profile/v1 (Sections 3 and 4) -/

/-- The kinds of channel a notification part uses. -/
inductive Channel where
  | ledgerLog
  | protocolEvent
  | dataAvailability
  | offLedger
  | transactionCalldata
  deriving DecidableEq, Repr

/-- One part of a notification: its name, its channel, where in that channel, what each of
the channel's fields carries, and an OPTIONAL retention. -/
structure NotePart where
  part : String
  channel : Channel
  «where» : String
  fields : List (Prod String String)
  retention : Option String
  deriving DecidableEq, Repr

/-- An envelope field's length: a number of bytes, the ciphertext length `ct` (of the KEM whose
key the receiver lists, or of the field's `component`), or `rest`, the bytes that remain in the
field's part. -/
inductive Len where
  | fixed (n : Nat)
  | ct
  | rest
  deriving DecidableEq, Repr

/-- An envelope field: its name and length; the notification part that carries it (when the
notification has more than one part); the hybrid component whose ciphertext it is; the field it
locates (`points_to`); and, on a `rest` field, the least length of a non-empty rest (`min`) and
whether the rest may be empty (`allow_empty`). -/
structure EnvField where
  name : String
  len : Len
  part : Option String
  component : Option String
  pointsTo : Option String
  min : Option Nat
  allowEmpty : Option Bool
  deriving DecidableEq, Repr

/-- The encodings an address field's bytes can be stated to have. -/
inductive Encoding where
  | sec1CompressedSecp256k1
  deriving DecidableEq, Repr

/-- An address field: fixed bytes (`value`), a number of opaque bytes (`bytes`), or the list
`count(1) || count x (id(w) || u16be(len) || key)` (`list`). -/
inductive Shape where
  | value (v : Bytes)
  | bytes (n : Nat)
  | list
  deriving DecidableEq, Repr

/-- An address field: its name, its shape, and the encoding a `bytes` field's bytes have. -/
structure AddrField where
  name : String
  shape : Shape
  encoding : Option Encoding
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

/-- An option: the bit of an options entry (`bytes` long, at `where`, changed with
`authorization`) that a receiver sets to take the profile. Bit 0 is the entry's least
significant bit, the entry read as a big-endian integer. -/
structure OptionBit where
  «where» : String
  authorization : String
  bytes : Nat
  bit : Nat
  meaning : String
  deriving DecidableEq, Repr

structure Address where
  «where» : String
  authorization : String
  forms : List Form
  commitment : Option Commitment
  option : Option OptionBit
  deriving DecidableEq, Repr

structure NoteEncryption where
  aead : String
  nonce : String
  associatedData : String
  bind : String
  deriving DecidableEq, Repr

/-- A key's length and, OPTIONAL, its encoding. -/
structure KeySpec where
  bytes : Nat
  encoding : Option Encoding
  deriving DecidableEq, Repr

/-- A spending scheme: how the one-time address is built, and the receiver's key for it. -/
structure SpendScheme where
  construction : String
  key : KeySpec
  deriving DecidableEq, Repr

/-- `spendingSchemes` maps a scheme id, written as a member name (`0x01`), to its scheme. -/
structure OneTimeAddress where
  form : String
  spendingSchemes : Option (List (Prod String SpendScheme))
  reservedSpendingSchemes : Option (List Bytes)
  deriving DecidableEq, Repr

/-! ### The `channel` delivery choice -/

/-- Where a channel's key comes from: the payments of the listed profiles, with the derivation,
or a text. -/
inductive KeySource where
  | profiles (ids : List Bytes) (derivation : String)
  | text (t : String)
  deriving DecidableEq, Repr

/-- How the key source meets the five requirements on a channel key. -/
structure Requirements where
  sameInputs : String
  secrecy : String
  independence : String
  consent : String
  recovery : String
  deriving DecidableEq, Repr

/-- A pairwise channel: no KEM per payment. Each payment's secret is a function of the
channel's key and a counter. -/
structure ChannelPart where
  keySource : KeySource
  paymentSecret : String
  firstCounter : Nat
  counterRule : String
  window : Nat
  requirements : Requirements
  consentOption : Option OptionBit
  ratchet : Option String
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

/-- The range of experimental suite ids, both ends included. -/
structure Experimental where
  first : Bytes
  last : Bytes
  deriving DecidableEq, Repr

/-- The agility part, which the suites draft defines as an extension member of a profile.
`binding` and `unknownSuite` are required by the schema and by `rule45`; they are `Option` here
so that `rule45` states them. -/
structure Agility where
  suiteIdBytes : Nat
  reservedIds : List Bytes
  experimentalIds : Option Experimental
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

/-- The identified part `profile` of a delivery profile. The draft requires exactly one delivery
choice (`kem`, `channel`, or an extension member such as `agility`) and no member that neither
the draft nor an extension the reader implements defines; that is a check (`rule30`), so the
choices are `Option` here and `otherMembers` names the members this reader does not implement.
A channel profile has no `address`. -/
structure Profile where
  name : String
  specification : String
  notification : List NotePart
  envelope : List EnvField
  derivation : List (Prod String String)
  noteEncryption : Option NoteEncryption
  oneTimeAddress : OneTimeAddress
  «match» : String
  address : Option Address
  kem : Option Bytes
  channel : Option ChannelPart
  agility : Option Agility
  otherMembers : List String
  deriving DecidableEq, Repr

structure Implementation where
  suite : Option Bytes
  name : String
  code : Option (List String)
  evidence : Option (List String)
  deriving DecidableEq, Repr

/-- A `delivery-profile/v1` descriptor. `implementations`, `claims` and `notes` are outside the
id. -/
structure ProfileDoc where
  profile : Profile
  implementations : Option (List Implementation)
  claims : Option (List Claim)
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
  /-- The names of members neither the base draft nor the agility part defines; the schema
  allows them and the rules reject them. -/
  otherMembers : List String
  deriving DecidableEq, Repr

/-! ## KEM descriptors by id -/

/-- The KEM descriptors a reader knows, by id: each id with the identified part it names. The
rules take the ids as given; the executable computes them (`Descriptor/Jcs.lean`). -/
abbrev Registry := List (Prod Bytes Kem)

def Registry.lookup (reg : Registry) (id : Bytes) : Option Kem :=
  (reg.find? (fun e => e.1 == id)).map (·.2)

end Descriptor
