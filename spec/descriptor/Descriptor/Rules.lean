/-
Descriptor/Rules.lean -- the rules of the drafts' Sections 2, 3 and 4 as checks.

Each rule is a `Bool`-valued function named after its number: `rule21` is Section 2, rule 1.
Statements of the drafts that are not numbered are checks too, named after what they check:
`kemTable` (the table's "for a hybrid": a combiner), `kemClaims` and `profileClaims` (each
claim's status and source, and the files of a `proved-here` claim), `rule30` (exactly one
delivery choice, and no member the reader does not implement), `ruleNotification` (distinct
part names), `ruleCt` (the KEM ciphertext's fields), `rulePointer` (`points_to`),
`ruleChannel` (the `channel` choice), `ruleOption` (an option's bit) and, for the agility part,
`ruleExperimental` and `ruleRoles`. "With `agility`: the rules of Section 4" is `rule41` to
`rule45` with those two.

"A valid KEM descriptor's id" (rules 2.3, 3.4 and 4.3) is an id in the registry whose identified
part passes the schema and rules 2.1 to 2.4. The id names only the identified part, so the
claims, which may change without changing the id, do not enter. A component is itself checked
the same way; `validKem` bounds the depth by the registry's size, so a cycle of components is
never valid.
-/
import Descriptor.Schema
import Descriptor.Forms

namespace Descriptor

/-! ## Section 2: KEM descriptors -/

def Kem.componentList (k : Kem) : List Component := k.components.getD []

/-- Rule 2.1: every size is a positive integer. -/
def rule21 (k : Kem) : Bool :=
  0 < k.sizes.pk && 0 < k.sizes.sk && 0 < k.sizes.ct && 0 < k.sizes.ss

/-- Rule 2.2: `level` is set if and only if `post_quantum` is true. -/
def rule22 (k : Kem) : Bool := k.level.isSome == k.postQuantum

/-- The least of a list of numbers. -/
def listMin : List Nat -> Option Nat
  | [] => none
  | x :: xs => some ((listMin xs).elim x (Nat.min x))

/-- Rule 2.3, given a test of a component's validity: a hybrid has at least two components,
each the id of a valid KEM descriptor whose name equals the component's; it is post-quantum if
and only if a component is; its level is the lowest of its post-quantum components'; where
`layout` gives `concatenation` for `pk` or `ct`, that size is the components' sum. -/
def rule23With (valid : Kem -> Bool) (reg : Registry) (k : Kem) : Bool :=
  match k.kind with
  | .primitive => true
  | .hybrid =>
    let cs := k.componentList
    let found := cs.filterMap (fun c => reg.lookup c.id)
    decide (2 <= cs.length) &&
    cs.all (fun c => match reg.lookup c.id with
      | some d => valid d && d.name == c.name
      | none => false) &&
    (k.postQuantum == found.any (·.postQuantum)) &&
    (k.level == listMin (found.filterMap (fun d => if d.postQuantum then d.level else none))) &&
    (k.layout.bind (·.pk) != some "concatenation" || k.sizes.pk == (found.map (·.sizes.pk)).sum) &&
    (k.layout.bind (·.ct) != some "concatenation" || k.sizes.ct == (found.map (·.sizes.ct)).sum)

/-- Rule 2.4: a primitive has no `components` and no `combiner`. -/
def rule24 (k : Kem) : Bool :=
  match k.kind with
  | .primitive => k.components.isNone && k.combiner.isNone
  | .hybrid => true

/-- The table of Section 2: a hybrid has a `combiner` (its `components` are counted by 2.3). -/
def kemTable (k : Kem) : Bool :=
  match k.kind with
  | .hybrid => k.combiner.any textOk
  | .primitive => true

/-- Everything about an identified part except its components' validity. -/
def kemLocal (k : Kem) : Bool :=
  schemaKem k && rule21 k && rule22 k && rule24 k && kemTable k

def validKemFuel : Nat -> Registry -> Kem -> Bool
  | 0, _, _ => false
  | n + 1, reg, k => kemLocal k && rule23With (validKemFuel n reg) reg k

/-- A valid KEM descriptor's identified part, its components looked up in the registry. -/
def validKem (reg : Registry) (k : Kem) : Bool := validKemFuel (reg.length + 1) reg k

/-- Rule 2.3, components checked as `validKem` checks them. -/
def rule23 (reg : Registry) (k : Kem) : Bool := rule23With (validKemFuel reg.length reg) reg k

theorem validKem_eq (reg : Registry) (k : Kem) :
    validKem reg k = (kemLocal k && rule23 reg k) := rfl

/-- The identified part a registry id names, if it is valid. -/
def lookupValid (reg : Registry) (id : Bytes) : Option Kem :=
  (reg.lookup id).filter (validKem reg)

/-- The path part of a claim's `where` entry (before `#`). -/
def wherePath (w : String) : String := (w.splitOn "#").headD w

/-- A claim has a `property`, a `status` and a `source`, and a `proved-here` claim names the
files where the proof is, each of which exists. -/
def claimOk (fileExists : String -> Bool) (c : Claim) : Bool :=
  c.status.isSome && c.property.any textOk && c.source.any textOk &&
  (c.status != some .provedHere ||
    c.where.any (fun ws => !ws.isEmpty && ws.all (fun w => fileExists (wherePath w))))

def kemClaims (fileExists : String -> Bool) (d : KemDoc) : Bool :=
  (d.claims.getD []).all (claimOk fileExists)

/-- A profile's claims, outside its id, are checked as a KEM's are. -/
def profileClaims (fileExists : String -> Bool) (d : ProfileDoc) : Bool :=
  (d.claims.getD []).all (claimOk fileExists)

/-- The rules of Section 2 for one descriptor, by number. -/
def kemChecks (reg : Registry) (fileExists : String -> Bool) (d : KemDoc) : List (Prod String Bool) :=
  [("2.1", rule21 d.kem), ("2.2", rule22 d.kem), ("2.3", rule23 reg d.kem), ("2.4", rule24 d.kem),
   ("2.table", kemTable d.kem), ("2.claims", kemClaims fileExists d)]

/-! ## Section 3: delivery profiles -/

/-- The address's forms, none for a channel profile. -/
def Profile.forms (p : Profile) : List Form := (p.address.map (·.forms)).getD []

/-- Every field of every address form. -/
def Profile.addrFields (p : Profile) : List AddrField := p.forms.flatMap (·.fields)

/-- The commitment's `value`, if the address has a commitment. -/
def Profile.commitValue (p : Profile) : Option Bytes :=
  p.address.bind (fun a => a.commitment.map (·.value))

/-- The number of delivery choices a profile makes. -/
def Profile.choices (p : Profile) : Nat :=
  [p.kem.isSome, p.channel.isSome, p.agility.isSome].count true

/-- Section 3: exactly one delivery choice (`kem`, `channel`, or the extension member
`agility`), and no member that neither the draft nor an extension this reader implements
defines. -/
def rule30 (p : Profile) : Bool := p.choices == 1 && p.otherMembers.isEmpty

/-- Section 3: the notification's part names are distinct. -/
def ruleNotification (p : Profile) : Bool := nodupB (p.notification.map (·.part))

/-- The keys of the notification's parts as envelope fields name them: none with one part,
each part's name with more. -/
def Profile.partKeys (p : Profile) : List (Option String) :=
  if p.notification.length <= 1 then [none] else p.notification.map (fun n => some n.part)

/-- The envelope's fields carried by one part, in order. -/
def Profile.fieldsIn (p : Profile) (k : Option String) : List EnvField :=
  p.envelope.filter (·.part == k)

/-- Rule 3.1: envelope field names are distinct; a field names its part if and only if the
notification has more than one part, and the part it names is one of them; within each part
only the last field takes `rest` (so at most one does); `min` and `allow_empty` appear only on
a `rest` field. -/
def rule31 (p : Profile) : Bool :=
  nodupB (p.envelope.map (·.name)) &&
  (if p.notification.length <= 1 then p.envelope.all (·.part.isNone)
   else p.envelope.all (fun f => f.part.any (fun n => p.notification.any (·.part == n)))) &&
  p.partKeys.all (fun k => (p.fieldsIn k).dropLast.all (fun f => f.len != .rest)) &&
  p.envelope.all (fun f => (f.min.isNone && f.allowEmpty.isNone) || f.len == .rest)

/-- The envelope's fields of length `ct`, in order. -/
def Profile.ctFields (p : Profile) : List EnvField := p.envelope.filter (·.len == .ct)

/-- The KEM ciphertext as one field `kem_ct` of length `ct`, with no `component`. -/
def kemCtForm (cts : List EnvField) : Bool :=
  match cts with
  | [f] => f.name == "kem_ct" && f.component.isNone
  | _ => false

/-- The KEM ciphertext of a hybrid whose `layout.ct` is `concatenation`, as one field per
component, in the components' order, each naming its component. -/
def componentCtForm (k : Kem) (cts : List EnvField) : Bool :=
  k.kind == .hybrid && k.layout.bind (·.ct) == some "concatenation" &&
  cts.map (·.component) == k.componentList.map (fun c => some c.name)

/-- Section 3: under `kem`, the KEM ciphertext is one field `kem_ct`, or one field per
component of a hybrid whose ciphertext is the components' concatenated; under the agility part,
the same for every suite's KEM; under `channel`, no field has length `ct`. -/
def ruleCt (reg : Registry) (p : Profile) : Bool :=
  let cts := p.ctFields
  match p.channel, p.kem, p.agility with
  | some _, _, _ => cts.isEmpty
  | none, some id, _ =>
    kemCtForm cts || (lookupValid reg id).any (fun k => componentCtForm k cts)
  | none, none, some a =>
    kemCtForm cts || a.suites.all (fun s => (lookupValid reg s.kem).any (fun k => componentCtForm k cts))
  | none, none, none => true

/-- Section 3: a field with `points_to` has an integer length, and the field it names is
carried by a different part. -/
def rulePointer (p : Profile) : Bool :=
  p.envelope.all (fun f => f.pointsTo.all (fun t =>
    (match f.len with
     | .fixed _ => true
     | _ => false) &&
    (match p.envelope.find? (·.name == t) with
     | some g => g.part != f.part
     | none => false)))

/-- Rule 3.2: form names are distinct; with more than one form, every form starts with a fixed
value (a `value` field, or a `commitment` field of a profile with a commitment) and no form's
value is a prefix of another's. -/
def rule32 (p : Profile) : Bool :=
  nodupB (p.forms.map (·.name)) && separatedB p.commitValue p.forms

/-- Rule 3.3: a commitment's `over` names forms of the profile (at least one), and a
`commitment` field is `1 + take` bytes. -/
def rule33 (p : Profile) : Bool :=
  match p.address.bind (·.commitment) with
  | none => true
  | some c =>
    !c.over.isEmpty && c.over.all (fun o => p.forms.any (·.name == o)) &&
    p.addrFields.all (fun f => f.name != "commitment" || f.shape == .bytes (1 + c.take))

/-- Rule 3.4: with `kem`, the id is a valid KEM descriptor's; a form carries `kem_pk` of that
KEM's `pk` length (every `kem_pk` field has it); the envelope has no `suite_id`. -/
def rule34 (reg : Registry) (p : Profile) : Bool :=
  match p.kem with
  | none => true
  | some id =>
    (match lookupValid reg id with
     | none => false
     | some k =>
       let ks := p.addrFields.filter (·.name == "kem_pk")
       !ks.isEmpty && ks.all (·.shape == .bytes k.sizes.pk)) &&
    p.envelope.all (·.name != "suite_id")

/-- Section 3, the `channel` choice: a channel profile has no `address`, and its key source's
profiles are distinct; a profile under `kem` or an extension has an `address`. (A channel
profile's lack of `kem`, of an extension member and of a `ct` field are rules 3.0 and
`ruleCt`.) -/
def ruleChannel (p : Profile) : Bool :=
  match p.channel with
  | none => p.address.isSome
  | some c =>
    p.address.isNone &&
    (match c.keySource with
     | .profiles ids _ => !ids.isEmpty && nodupB ids
     | .text _ => true)

/-- An option's bit is a bit of its entry: `bit < 8 * bytes`. -/
def optionOk (o : OptionBit) : Bool := decide (o.bit < 8 * o.bytes)

/-- Section 3: the option at `address.option` and at `channel.consent_option` name a bit of
their entry. -/
def ruleOption (p : Profile) : Bool :=
  (p.address.bind (·.option)).all optionOk && (p.channel.bind (·.consentOption)).all optionOk

/-! ## Section 4: the agility part -/

def Agility.ids (a : Agility) : List Bytes := a.suites.map (·.id)

/-- Rule 4.1: the envelope's first field is `suite_id`, `suite_id_bytes` long. -/
def rule41 (p : Profile) (a : Agility) : Bool :=
  match p.envelope with
  | f :: _ => f.name == "suite_id" && f.len == .fixed a.suiteIdBytes
  | [] => false

/-- Rule 4.2: suite ids are distinct, `suite_id_bytes` long, and none is reserved. -/
def rule42 (a : Agility) : Bool :=
  nodupB a.ids && a.ids.all (·.length == a.suiteIdBytes) &&
  a.ids.all (fun i => !a.reservedIds.contains i)

/-- Rule 4.3: each suite's `kem` is a valid KEM descriptor's id, and its `name` is that
descriptor's name. -/
def rule43 (reg : Registry) (a : Agility) : Bool :=
  a.suites.all (fun s => match lookupValid reg s.kem with
    | some k => k.name == s.name
    | none => false)

/-- Rule 4.4: a `listed_component` is a component of the suite's KEM; an address component's
field exists in a form and has that component's `pk` length. A suite whose KEM is not valid
fails 4.3 and is not checked here. -/
def rule44 (reg : Registry) (p : Profile) (a : Agility) : Bool :=
  a.suites.all (fun s => match lookupValid reg s.kem with
    | none => true
    | some k =>
      s.listedComponent.all (fun n => k.componentList.any (·.name == n)) &&
      s.addressComponents.all (fun e => match k.componentList.find? (·.name == e.1) with
        | none => false
        | some c => match reg.lookup c.id with
          | none => false
          | some ck =>
            let hv := p.addrFields.filter (·.name == e.2)
            !hv.isEmpty && hv.all (·.shape == .bytes ck.sizes.pk)))

/-- Rule 4.5: `mandatory_suites` are listed suites; `binding` and `unknown_suite` are stated;
a form carries `suites` (a `list` field). -/
def rule45 (p : Profile) (a : Agility) : Bool :=
  (a.mandatorySuites.getD []).all (fun m => a.ids.contains m) &&
  a.binding.any (fun b => textOk b.where && textOk b.construction) &&
  a.unknownSuite.any textOk &&
  p.addrFields.any (fun f => f.name == "suites" && f.shape == .list)

/-- Byte strings of one length in their numeric (big-endian) order. -/
def bytesLe (u v : Bytes) : Bool := decide (beNat u <= beNat v)

/-- The agility part: `experimental_ids` is a range `first` to `last` of ids `suite_id_bytes`
long, `first` not after `last`, holding no reserved id. -/
def ruleExperimental (a : Agility) : Bool :=
  a.experimentalIds.all (fun e =>
    e.first.length == a.suiteIdBytes && e.last.length == a.suiteIdBytes && bytesLe e.first e.last &&
    a.reservedIds.all (fun r => !(r.length == a.suiteIdBytes && bytesLe e.first r && bytesLe r e.last)))

/-- An active suite: role `default` or `backup`. -/
def Suite.active (s : Suite) : Bool := s.role != .retired

/-- The agility part: exactly one suite is `default`, and the suites in the roles `default` and
`backup` number at most `max_active_suites`. -/
def ruleRoles (a : Agility) : Bool :=
  (a.suites.filter (·.role == .default)).length == 1 &&
  decide ((a.suites.filter Suite.active).length <= a.maxActiveSuites)

/-- The rules of Sections 3 and 4 for one profile, by number or name. -/
def profileChecks (reg : Registry) (p : Profile) : List (Prod String Bool) :=
  [("3.0", rule30 p), ("3.notification", ruleNotification p), ("3.1", rule31 p),
   ("3.ct", ruleCt reg p), ("3.pointer", rulePointer p), ("3.2", rule32 p), ("3.3", rule33 p),
   ("3.4", rule34 reg p), ("3.channel", ruleChannel p), ("3.option", ruleOption p)] ++
  match p.agility with
  | none => []
  | some a =>
    [("4.1", rule41 p a), ("4.2", rule42 a), ("4.3", rule43 reg a), ("4.4", rule44 reg p a),
     ("4.5", rule45 p a), ("4.experimental", ruleExperimental a), ("4.roles", ruleRoles a)]

/-- The rules for a profile descriptor: its profile's, and its claims'. -/
def profileDocChecks (reg : Registry) (fileExists : String -> Bool) (d : ProfileDoc) :
    List (Prod String Bool) :=
  profileChecks reg d.profile ++ [("3.claims", profileClaims fileExists d)]

/-! ## The listed KEM of a suite -/

/-- The KEM whose key a receiver lists for a suite: the suite's KEM, or the component named by
`listed_component`. Its `pk` is the key's length (rule 5.1) and its `ct` the envelope's `ct`
(Section 3). -/
def listedKem (reg : Registry) (s : Suite) : Option Kem :=
  match lookupValid reg s.kem with
  | none => none
  | some k =>
    match s.listedComponent with
    | none => some k
    | some n => (k.componentList.find? (·.name == n)).bind (fun c => reg.lookup c.id)

/-! ## What a reader checks while decoding under a profile -/

/-- The rule of a profile's `suites` list: ids `suite_id_bytes` long, the reserved ids, and
each listed suite's key of its listed KEM's `pk` length. Without the agility part, one-byte ids
and nothing more. -/
def suitesRule (reg : Registry) (p : Profile) : ListRule :=
  match p.agility with
  | none => ListRule.plain
  | some a =>
    ⟨a.suiteIdBytes, a.reservedIds,
     a.suites.filterMap (fun s => (listedKem reg s).map (fun k => (s.id, ⟨k.sizes.pk, none⟩)))⟩

/-- The rule of a profile's `spending` list: one-byte ids, the reserved spending schemes, and
each spending scheme's key. -/
def spendingRule (p : Profile) : ListRule :=
  ⟨1, p.oneTimeAddress.reservedSpendingSchemes.getD [],
   (p.oneTimeAddress.spendingSchemes.getD []).filterMap
     (fun e => (hexToBytes? e.1).map (fun i => (i, e.2.key)))⟩

/-- The checks a reader makes while it decodes a receiver's bytes under a profile. -/
def ctxOf (reg : Registry) (p : Profile) : Ctx :=
  ⟨p.commitValue, [("suites", suitesRule reg p), ("spending", spendingRule p)]⟩

end Descriptor
