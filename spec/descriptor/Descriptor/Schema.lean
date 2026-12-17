/-
Descriptor/Schema.lean -- what the draft's JSON Schemas state beyond a value's shape.

The reader in `Descriptor/Json.lean` checks each member's JSON type, the required members, that
no member is outside the format (Section 1), the enumerations, and the byte strings' form. The
checks here are the rest of the schemas in `erc/assets/delivery-descriptor/schema/`: non-empty
text (`minLength`), the name patterns, `minItems`, the ranges of sizes, levels, `take` and
`suite_id_bytes`, ids of 32 bytes, and the `if`/`then`/`else` and `oneOf` constraints. A
descriptor validates against its schema when it reads and these checks pass.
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
  c.property.any textOk && c.status.isSome && c.source.any textOk && c.where.all (·.all textOk)

def schemaKemDoc (d : KemDoc) : Bool :=
  schemaKem d.kem && (d.claims.getD []).all schemaClaim

/-! ## delivery-profile.schema.json -/

def schemaEnvField (f : EnvField) : Bool :=
  fieldNameOk f.name &&
  (match f.len with
   | .fixed n => 1 <= n
   | _ => true)

def schemaAddrField (f : AddrField) : Bool :=
  fieldNameOk f.name &&
  (match f.shape with
   | .value v => hexOk v
   | .bytes n => 1 <= n
   | .list => true)

def schemaForm (f : Form) : Bool :=
  formNameOk f.name && !f.fields.isEmpty && f.fields.all schemaAddrField

def schemaCommitment (c : Commitment) : Bool :=
  hexOk c.value && 16 <= c.take && c.take <= 32 && !c.over.isEmpty

def schemaSuite (s : Suite) : Bool :=
  hexOk s.id && textOk s.name && idOk s.kem && s.listedComponent.all textOk &&
  s.addressComponents.all (fun e => fieldNameOk e.2)

def schemaAgility (a : Agility) : Bool :=
  1 <= a.suiteIdBytes && a.suiteIdBytes <= 4 &&
  a.reservedIds.all hexOk &&
  a.experimentalIds.all (fun l => l.length == 2 && l.all hexOk) &&
  a.binding.any (fun b => textOk b.where && textOk b.construction) &&
  a.unknownSuite.any textOk && textOk a.order && 1 <= a.maxActiveSuites && textOk a.deny &&
  a.canary.all textOk && a.pause.all textOk &&
  a.mandatorySuites.all (·.all hexOk) &&
  !a.suites.isEmpty && a.suites.all schemaSuite

def schemaProfile (p : Profile) : Bool :=
  textOk p.name && textOk p.specification &&
  textOk p.notification.where && p.notification.fields.all (fun e => textOk e.2) &&
  p.notification.retention.all textOk &&
  !p.envelope.isEmpty && p.envelope.all schemaEnvField &&
  p.derivation.any (fun e => e.1 == "from") && p.derivation.all (fun e => textOk e.2) &&
  textOk p.noteEncryption.aead && textOk p.noteEncryption.nonce &&
  textOk p.noteEncryption.associatedData && textOk p.noteEncryption.bind &&
  textOk p.oneTimeAddress.form &&
  p.oneTimeAddress.spendingSchemes.all (·.all (fun e => spendIdOk e.1 && textOk e.2)) &&
  p.oneTimeAddress.reservedSpendingSchemes.all (·.all hexOk) &&
  textOk p.match && textOk p.address.where && textOk p.address.authorization &&
  !p.address.forms.isEmpty && p.address.forms.all schemaForm &&
  p.address.commitment.all schemaCommitment &&
  p.kem.all idOk && p.agility.all schemaAgility &&
  (p.kem.isSome != p.agility.isSome)

def schemaImplementation (i : Implementation) : Bool := i.suite.all hexOk && textOk i.name

def schemaProfileDoc (d : ProfileDoc) : Bool :=
  schemaProfile d.profile && (d.implementations.getD []).all schemaImplementation

/-! ## receiver.schema.json -/

def schemaEntries (l : List (Prod Bytes Bytes)) : Bool :=
  !l.isEmpty && l.all (fun e => hexOk e.1 && hexOk e.2)

def schemaPart (r : Part) : Bool :=
  idOk r.profile && r.suites.all schemaEntries && r.kemPk.all hexOk &&
  r.spending.all schemaEntries && r.fields.all (·.all (fun e => hexOk e.2)) &&
  r.commitment.all hexOk && (r.suites.isSome != r.kemPk.isSome)

end Descriptor
