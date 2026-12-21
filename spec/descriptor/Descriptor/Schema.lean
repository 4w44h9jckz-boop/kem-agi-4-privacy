/-
Descriptor/Schema.lean -- what the drafts' JSON Schemas state beyond a value's shape.

The reader in `Descriptor/Json.lean` checks each member's JSON type, the required members, that
no member is outside the format (Section 1), the enumerations, and the byte strings' form. The
checks here are the rest of the schemas in `erc/assets/delivery-descriptor/schema/` and of the
agility part's schema in `erc/assets/agile-kem-suites/`: non-empty text (`minLength`), the name
patterns, `minItems` and `uniqueItems`, the ranges of sizes, levels, `take`, `suite_id_bytes`,
counters, windows and option bits, ids of 32 bytes and one-byte values, and the
`if`/`then`/`else`, `allOf` and `oneOf` constraints. A descriptor validates against its schema
when it reads and these checks pass.
-/
import Descriptor.Types

namespace Descriptor

/-- `minLength: 1`. -/
def textOk (s : String) : Bool := s != ""

def isLowerAscii (c : Char) : Bool := 'a' <= c && c <= 'z'
def isDigitAscii (c : Char) : Bool := '0' <= c && c <= '9'

/-- `^[a-z][a-z0-9_]*$`: envelope and address field names. -/
def fieldNameOk (s : String) : Bool :=
  match s.toList with
  | c :: cs => isLowerAscii c && cs.all (fun d => isLowerAscii d || isDigitAscii d || d == '_')
  | [] => false

/-- `^[a-z][a-z0-9-]*$`: form names. -/
def formNameOk (s : String) : Bool :=
  match s.toList with
  | c :: cs => isLowerAscii c && cs.all (fun d => isLowerAscii d || isDigitAscii d || d == '-')
  | [] => false

/-- `^0x([0-9a-f]{2})+$`: at least one byte. -/
def hexOk (b : Bytes) : Bool := !b.isEmpty

/-- `^0x[0-9a-f]{64}$`. -/
def idOk (b : Bytes) : Bool := b.length == 32

/-- A size: an integer in `[1, 2^20]`. -/
def sizeOk (n : Nat) : Bool := 1 <= n && n <= 1048576

/-- `^0x[0-9a-f]{2}$`, a spending scheme's id written as a member name. -/
def spendIdOk (s : String) : Bool :=
  match hexToBytes? s with
  | some [_] => true
  | _ => false

/-! ## kem.schema.json -/

def schemaSeeded (s : Seeded) : Bool := sizeOk s.bytes && textOk s.form

def schemaKem (k : Kem) : Bool :=
  textOk k.name && textOk k.specification &&
  k.level.all (fun l => 1 <= l && l <= 5) &&
  sizeOk k.sizes.pk && sizeOk k.sizes.sk && sizeOk k.sizes.ct && sizeOk k.sizes.ss &&
  k.seededInputs.all (fun s => schemaSeeded s.keygen && schemaSeeded s.encaps) &&
  k.inputChecks.all (·.all textOk) &&
  k.components.all (fun cs => 2 <= cs.length && cs.all (fun c => textOk c.name && idOk c.id)) &&
  k.combiner.all textOk &&
  (match k.kind with
   | .hybrid => k.components.isSome && k.combiner.isSome
   | .primitive => k.components.isNone && k.combiner.isNone)

def schemaClaim (c : Claim) : Bool :=
  c.property.any textOk && c.status.isSome && c.source.any textOk && c.where.all (·.all textOk) &&
  c.suites.all (fun l => !l.isEmpty && l.all hexOk && nodupB l)

def schemaKemDoc (d : KemDoc) : Bool :=
  schemaKem d.kem && (d.claims.getD []).all (fun c => schemaClaim c && c.suites.isNone)

/-! ## delivery-profile.schema.json -/

def schemaNotePart (n : NotePart) : Bool :=
  formNameOk n.part && textOk n.where && n.fields.all (fun e => textOk e.2) && n.retention.all textOk

def schemaEnvField (f : EnvField) : Bool :=
  fieldNameOk f.name &&
  (match f.len with
   | .fixed n => 1 <= n
   | _ => true) &&
  f.part.all formNameOk && f.component.all textOk && f.pointsTo.all fieldNameOk &&
  f.min.all (1 <= ·) &&
  ((f.min.isNone && f.allowEmpty.isNone) || f.len == .rest) &&
  (f.component.isNone || f.len == .ct) &&
  (f.pointsTo.isNone || (match f.len with
    | .fixed _ => true
    | _ => false))

def schemaAddrField (f : AddrField) : Bool :=
  fieldNameOk f.name &&
  (match f.shape with
   | .value v => hexOk v && f.encoding.isNone
   | .bytes n => 1 <= n
   | .list => f.encoding.isNone)

def schemaForm (f : Form) : Bool :=
  formNameOk f.name && !f.fields.isEmpty && f.fields.all schemaAddrField

def schemaCommitment (c : Commitment) : Bool :=
  c.value.length == 1 && 16 <= c.take && c.take <= 32 && !c.over.isEmpty

def schemaSuite (s : Suite) : Bool :=
  hexOk s.id && textOk s.name && idOk s.kem && s.listedComponent.all textOk &&
  s.addressComponents.all (fun e => fieldNameOk e.2)

def schemaOption (o : OptionBit) : Bool :=
  textOk o.where && textOk o.authorization && 1 <= o.bytes && textOk o.meaning

def schemaKeySpec (k : KeySpec) : Bool := 1 <= k.bytes

def schemaChannel (c : ChannelPart) : Bool :=
  (match c.keySource with
   | .profiles ids d => !ids.isEmpty && nodupB ids && ids.all idOk && textOk d
   | .text t => textOk t) &&
  textOk c.paymentSecret && textOk c.counterRule && 1 <= c.window &&
  textOk c.requirements.sameInputs && textOk c.requirements.secrecy &&
  textOk c.requirements.independence && textOk c.requirements.consent &&
  textOk c.requirements.recovery &&
  c.consentOption.all schemaOption && c.ratchet.all textOk

def schemaAgility (a : Agility) : Bool :=
  1 <= a.suiteIdBytes && a.suiteIdBytes <= 4 &&
  a.reservedIds.all hexOk &&
  a.experimentalIds.all (fun e => hexOk e.first && hexOk e.last) &&
  a.binding.any (fun b => textOk b.where && textOk b.construction) &&
  a.unknownSuite.any textOk && textOk a.order && 1 <= a.maxActiveSuites && textOk a.deny &&
  a.canary.all textOk && a.pause.all textOk &&
  a.mandatorySuites.all (·.all hexOk) &&
  !a.suites.isEmpty && a.suites.all schemaSuite

def schemaAddress (a : Address) : Bool :=
  textOk a.where && textOk a.authorization &&
  !a.forms.isEmpty && a.forms.all schemaForm &&
  a.commitment.all schemaCommitment && a.option.all schemaOption

/-- The base schema's `profile`. An extension member is an object of its extension's schema
(the agility part's is `schemaAgility`); which members a reader implements is rule A2. The
schema's `allOf`: not both `kem` and `channel`, and an `address` if and only if no `channel`. -/
def schemaProfile (p : Profile) : Bool :=
  textOk p.name && textOk p.specification &&
  !p.notification.isEmpty && p.notification.all schemaNotePart &&
  !p.envelope.isEmpty && p.envelope.all schemaEnvField &&
  p.derivation.any (fun e => e.1 == "from") && p.derivation.all (fun e => textOk e.2) &&
  p.noteEncryption.all (fun n => textOk n.aead && textOk n.nonce && textOk n.associatedData &&
    textOk n.bind) &&
  textOk p.oneTimeAddress.form &&
  p.oneTimeAddress.spendingSchemes.all (·.all (fun e => spendIdOk e.1 &&
    textOk e.2.construction && schemaKeySpec e.2.key)) &&
  p.oneTimeAddress.reservedSpendingSchemes.all (·.all (·.length == 1)) &&
  textOk p.match && p.address.all schemaAddress &&
  p.kem.all idOk && p.channel.all schemaChannel && p.agility.all schemaAgility &&
  !(p.kem.isSome && p.channel.isSome) &&
  (if p.channel.isSome then p.address.isNone else p.address.isSome)

def schemaImplementation (i : Implementation) : Bool := i.suite.all hexOk && textOk i.name

def schemaProfileDoc (d : ProfileDoc) : Bool :=
  schemaProfile d.profile && (d.implementations.getD []).all schemaImplementation &&
  (d.claims.getD []).all schemaClaim

/-! ## receiver.schema.json -/

def schemaEntries (l : List (Prod Bytes Bytes)) : Bool :=
  !l.isEmpty && l.all (fun e => hexOk e.1 && hexOk e.2)

/-- The base schema's `receiver`, with the agility part's `suites`. Which members a part may
have under a profile is rule A2 (`receiverChecks`). -/
def schemaPart (r : Part) : Bool :=
  idOk r.profile && r.suites.all schemaEntries && r.kemPk.all hexOk &&
  r.spending.all schemaEntries && r.fields.all (·.all (fun e => hexOk e.2)) &&
  r.commitment.all hexOk

end Descriptor
