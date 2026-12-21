/-
Descriptor/Rules.lean -- the rules of the delivery descriptor draft and of its agility part.

The draft names its rules A1 to A11, and the agility part's B1 to B6; `kem` names a KEM
descriptor's rules and a profile's KEM, `claims` the claims' status and source, `agility` the
agility part's rules that the base draft's Section 4 had, and `receiver` that a receiver's part
gives its address's keys (the names of `checklist/kitlib.py` and of the vectors). Each check is a
`Bool`-valued function, and `kemChecks`, `profileDocChecks` (here) and `receiverChecks`
(`Descriptor/Receiver.lean`) label each with its rule. Section 2's checks keep their numbers
(`rule21` is Section 2, rule 1), and the functions of the former numbered rules keep their names
(`rule30` to `rule34`, `rule41` to `rule45`).

"A valid KEM descriptor's id" (rule `kem` and the agility part's suites) is an id in the registry
whose identified part passes the schema and Section 2's rules. The id names only the identified
part, so the claims, which may change without changing the id, do not enter. A component is
itself checked the same way; `validKem` bounds the depth by the registry's size, so a cycle of
components is never valid.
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

/-- The KEM descriptor's checks, by rule: every check of Section 2 is `kem`, and the claims'
are `claims`. -/
def kemChecks (reg : Registry) (fileExists : String -> Bool) (d : KemDoc) : List (Prod String Bool) :=
  [("kem", rule21 d.kem), ("kem", rule22 d.kem), ("kem", rule23 reg d.kem), ("kem", rule24 d.kem),
   ("kem", kemTable d.kem), ("claims", kemClaims fileExists d)]

/-! ## Delivery profiles -/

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

/-- Rule A2: exactly one delivery choice (`kem`, `channel`, or the extension member `agility`),
and no member that neither the draft nor an extension this reader implements defines. -/
def rule30 (p : Profile) : Bool := p.choices == 1 && p.otherMembers.isEmpty

/-- Rule A2: a profile under `kem` or an extension has an `address`. -/
def ruleAddress (p : Profile) : Bool := p.channel.isSome || p.address.isSome

/-- Rule A3: the notification is a non-empty list of parts whose names are distinct and of
lowercase letters, digits and hyphens. -/
def ruleNotification (p : Profile) : Bool :=
  !p.notification.isEmpty && nodupB (p.notification.map (·.part)) &&
  p.notification.all (fun n => formNameOk n.part)

/-- The keys of the notification's parts as envelope fields name them: none with one part,
each part's name with more. -/
def Profile.partKeys (p : Profile) : List (Option String) :=
  if p.notification.length <= 1 then [none] else p.notification.map (fun n => some n.part)

/-- The envelope's fields carried by one part, in order. -/
def Profile.fieldsIn (p : Profile) (k : Option String) : List EnvField :=
  p.envelope.filter (·.part == k)

/-- Rule A4: envelope field names are distinct; every length is a positive integer, `ct` or
`rest`; a field names its part if and only if the notification has more than one part, and the
part it names is one of them; within each part only the last field takes `rest` (so at most one
does); `min` (at least 1) and `allow_empty` appear only on a `rest` field. -/
def rule31 (p : Profile) : Bool :=
  nodupB (p.envelope.map (·.name)) &&
  p.envelope.all (fun f => match f.len with
    | .fixed n => 1 <= n
    | _ => true) &&
  (if p.notification.length <= 1 then p.envelope.all (·.part.isNone)
   else p.envelope.all (fun f => f.part.any (fun n => p.notification.any (·.part == n)))) &&
  p.partKeys.all (fun k => (p.fieldsIn k).dropLast.all (fun f => f.len != .rest)) &&
  p.envelope.all (fun f => ((f.min.isNone && f.allowEmpty.isNone) || f.len == .rest) &&
    f.min.all (1 <= ·))

/-- Rule A4: a `component` sits only on a field of length `ct`. -/
def ruleComponent (p : Profile) : Bool :=
  p.envelope.all (fun f => f.component.isNone || f.len == .ct)

/-- Rule A4: without the agility part, no envelope field is `suite_id`. -/
def ruleNoSuiteId (p : Profile) : Bool :=
  p.agility.isSome || p.envelope.all (·.name != "suite_id")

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

/-- The KEM whose key a receiver lists for a suite: the suite's KEM, or the component named by
`listed_component`. Its `pk` is the key's length (rule B6) and its `ct` the envelope's `ct`
(rule A4). -/
def listedKem (reg : Registry) (s : Suite) : Option Kem :=
  match lookupValid reg s.kem with
  | none => none
  | some k =>
    match s.listedComponent with
    | none => some k
    | some n => (k.componentList.find? (·.name == n)).bind (fun c => reg.lookup c.id)

/-- The KEMs whose ciphertext the envelope carries: the profile's KEM, or, under the agility
part, each suite's listed KEM that the registry has. -/
def Profile.ctKems (reg : Registry) (p : Profile) : List Kem :=
  match p.agility, p.kem with
  | some a, _ => a.suites.filterMap (listedKem reg)
  | none, some id => (lookupValid reg id).toList
  | none, none => []

/-- Rule A4: under `kem` or the agility part, the KEM ciphertext is one field `kem_ct`, or one
field per component of a hybrid whose ciphertext is the components' concatenated, for every KEM
the envelope may carry; under `channel`, no field has length `ct`. -/
def ruleCt (reg : Registry) (p : Profile) : Bool :=
  let cts := p.ctFields
  if p.channel.isSome then cts.isEmpty
  else kemCtForm cts ||
    (let ks := p.ctKems reg
     !ks.isEmpty && ks.all (fun k => componentCtForm k cts))

/-- Rule A4: a field with `points_to` has an integer length, and the field it names is carried
by a different part. -/
def rulePointer (p : Profile) : Bool :=
  p.envelope.all (fun f => f.pointsTo.all (fun t =>
    (match f.len with
     | .fixed _ => true
     | _ => false) &&
    (match p.envelope.find? (·.name == t) with
     | some g => g.part != f.part
     | none => false)))

/-- Rule A5: the address has forms with distinct names, each with distinct field names; with
more than one form, every form starts with a fixed value (a `value` field, or a `commitment`
field of a profile with a commitment) and no form's value is a prefix of another's. -/
def rule32 (p : Profile) : Bool :=
  p.address.all (fun a => !a.forms.isEmpty) &&
  nodupB (p.forms.map (·.name)) && p.forms.all (fun f => nodupB (f.fields.map (·.name))) &&
  separatedB p.commitValue p.forms

/-- Rule A5: an `encoding` sits only on a `bytes` field of the encoding's length (33 bytes for
`sec1-compressed-secp256k1`). -/
def ruleEncoding (p : Profile) : Bool :=
  p.addrFields.all (fun f => f.encoding.isNone || f.shape == .bytes 33)

/-- Rule A5: every `list` field has an id width: `suites` under the agility part, or
`spending`; and a `spending` list comes with the profile's spending schemes. -/
def ruleLists (p : Profile) : Bool :=
  p.addrFields.all (fun f => f.shape != .list || f.name == "spending" ||
    (f.name == "suites" && p.agility.isSome)) &&
  (p.addrFields.all (fun f => !(f.shape == .list && f.name == "spending")) ||
    p.oneTimeAddress.spendingSchemes.isSome)

/-- Rule A9: a commitment's `over` names forms of the profile (at least one), and a
`commitment` field is `1 + take` bytes; without a commitment, no field is `commitment`. -/
def rule33 (p : Profile) : Bool :=
  match p.address.bind (·.commitment) with
  | none => p.addrFields.all (·.name != "commitment")
  | some c =>
    !c.over.isEmpty && c.over.all (fun o => p.forms.any (·.name == o)) &&
    p.addrFields.all (fun f => f.name != "commitment" || f.shape == .bytes (1 + c.take))

/-- Rule `kem`: with `kem`, the id is a valid KEM descriptor's, and a form carries `kem_pk` of
that KEM's `pk` length (every `kem_pk` field has it). -/
def rule34 (reg : Registry) (p : Profile) : Bool :=
  match p.kem with
  | none => true
  | some id =>
    match lookupValid reg id with
    | none => false
    | some k =>
      let ks := p.addrFields.filter (·.name == "kem_pk")
      !ks.isEmpty && ks.all (·.shape == .bytes k.sizes.pk)

/-- Rule A6, the `channel` choice: a channel profile has no `address`; its key source's profiles
are distinct, at least one, with the channel key's derivation; the window is at least 1; and it
states its payment secret, its counter rule and how it meets the five requirements. (A channel
profile's lack of `kem`, of an extension member and of a `ct` field are rules A2 and A4.) -/
def ruleChannel (p : Profile) : Bool :=
  match p.channel with
  | none => true
  | some c =>
    p.address.isNone &&
    (match c.keySource with
     | .profiles ids d => !ids.isEmpty && nodupB ids && ids.all idOk && textOk d
     | .text t => textOk t) &&
    1 <= c.window && textOk c.paymentSecret && textOk c.counterRule &&
    textOk c.requirements.sameInputs && textOk c.requirements.secrecy &&
    textOk c.requirements.independence && textOk c.requirements.consent &&
    textOk c.requirements.recovery

/-- Rule A6: the profiles a key source names are profiles the reader has, by id, each under
`kem` or an extension. `known` gives the reader's profiles by id. -/
def ruleKeySource (known : List (Prod Bytes Profile)) (p : Profile) : Bool :=
  match p.channel.map ChannelPart.keySource with
  | some (KeySource.profiles ids _) =>
    ids.all (fun i => match known.lookup i with
      | some q => q.channel.isNone
      | none => false)
  | _ => true

/-- An option's bit is a bit of its entry: `bit < 8 * bytes`. -/
def optionOk (o : OptionBit) : Bool := decide (o.bit < 8 * o.bytes)

/-- Rule A7: the option at `address.option` and at `channel.consent_option` name a bit of their
entry. -/
def ruleOption (p : Profile) : Bool :=
  (p.address.bind (·.option)).all optionOk && (p.channel.bind (·.consentOption)).all optionOk

/-- Rule A11: every spending scheme states its construction and its key's length, at least 1,
and an encoding only on a key of the encoding's length; no scheme takes a reserved id. -/
def ruleSchemes (p : Profile) : Bool :=
  let ss := p.oneTimeAddress.spendingSchemes.getD []
  ss.all (fun e => textOk e.2.construction && 1 <= e.2.key.bytes &&
    (e.2.key.encoding.isNone || e.2.key.bytes == 33)) &&
  ss.all (fun e => match hexToBytes? e.1 with
    | some i => !(p.oneTimeAddress.reservedSpendingSchemes.getD []).contains i
    | none => true)

/-! ## The agility part -/

def Agility.ids (a : Agility) : List Bytes := a.suites.map (·.id)

/-- The agility part: the envelope's first field is `suite_id`, `suite_id_bytes` long. -/
def rule41 (p : Profile) (a : Agility) : Bool :=
  match p.envelope with
  | f :: _ => f.name == "suite_id" && f.len == .fixed a.suiteIdBytes
  | [] => false

/-- The agility part: suite ids are distinct, `suite_id_bytes` long, and none is reserved. -/
def rule42 (a : Agility) : Bool :=
  nodupB a.ids && a.ids.all (·.length == a.suiteIdBytes) &&
  a.ids.all (fun i => !a.reservedIds.contains i)

/-- The agility part: at least one suite, and the reserved ids are `suite_id_bytes` long. -/
def ruleIds (a : Agility) : Bool :=
  !a.suites.isEmpty && a.reservedIds.all (·.length == a.suiteIdBytes)

/-- The agility part: each suite's `kem` is a valid KEM descriptor's id, and its `name` is that
descriptor's name. -/
def rule43 (reg : Registry) (a : Agility) : Bool :=
  a.suites.all (fun s => match lookupValid reg s.kem with
    | some k => k.name == s.name
    | none => false)

/-- The agility part: a `listed_component` is a component of the suite's KEM; an address
component's field exists in a form and has that component's `pk` length. A suite whose KEM is
not valid fails `rule43` and is not checked here. -/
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

/-- The agility part: `binding` and `unknown_suite` are stated, and a form carries `suites` (a
`list` field). -/
def rule45 (p : Profile) (a : Agility) : Bool :=
  a.binding.any (fun b => textOk b.where && textOk b.construction) &&
  a.unknownSuite.any textOk &&
  p.addrFields.any (fun f => f.name == "suites" && f.shape == .list)

/-- Rule B5: `mandatory_suites` are listed suites. -/
def ruleMandatory (a : Agility) : Bool :=
  (a.mandatorySuites.getD []).all (fun m => a.ids.contains m)

/-- Byte strings in their numeric (big-endian) order. -/
def bytesLe (u v : Bytes) : Bool := decide (beNat u <= beNat v)

/-- Rule B1: `experimental_ids` is a range `first` to `last` of ids `suite_id_bytes` long,
`first` not after `last`, whose numbers hold no reserved id's number. -/
def ruleExperimental (a : Agility) : Bool :=
  a.experimentalIds.all (fun e =>
    e.first.length == a.suiteIdBytes && e.last.length == a.suiteIdBytes && bytesLe e.first e.last &&
    a.reservedIds.all (fun r => !(bytesLe e.first r && bytesLe r e.last)))

/-- An active suite: role `default` or `backup`. -/
def Suite.active (s : Suite) : Bool := s.role != .retired

/-- Rule B4: exactly one suite is `default`, and the suites in the roles `default` and `backup`
number at most `max_active_suites`. -/
def ruleRoles (a : Agility) : Bool :=
  (a.suites.filter (·.role == .default)).length == 1 &&
  decide ((a.suites.filter Suite.active).length <= a.maxActiveSuites)

/-- Rule A10: the suites a profile's claim covers are suites of the profile; a claim covers
suites only on a profile with the agility part. -/
def ruleClaimSuites (d : ProfileDoc) : Bool :=
  let ids := (d.profile.agility.map Agility.ids).getD []
  (d.claims.getD []).all (fun c => c.suites.all (fun l => !l.isEmpty && l.all ids.contains))

/-- The rules for one profile, each labeled with the rule it checks: `A2` to `A11` of the
delivery descriptor draft, `kem` for the profile's KEM, and, with the agility part, `agility`
for the rules the base draft's Section 4 had, `B1`, `B4` and `B5`. `known` gives the reader's
profiles by id, for the key source's. -/
def profileChecks (reg : Registry) (known : List (Prod Bytes Profile)) (p : Profile) :
    List (Prod String Bool) :=
  [("A2", rule30 p), ("A2", ruleAddress p), ("A3", ruleNotification p), ("A4", rule31 p),
   ("A4", ruleComponent p), ("A4", ruleCt reg p), ("A4", rulePointer p), ("A4", ruleNoSuiteId p),
   ("A5", rule32 p), ("A5", ruleEncoding p), ("A5", ruleLists p), ("A6", ruleChannel p),
   ("A6", ruleKeySource known p), ("A7", ruleOption p), ("A9", rule33 p), ("A11", ruleSchemes p),
   ("kem", rule34 reg p)] ++
  match p.agility with
  | none => []
  | some a =>
    [("agility", rule41 p a), ("agility", rule42 a), ("agility", ruleIds a),
     ("agility", rule43 reg a), ("agility", rule44 reg p a), ("agility", rule45 p a),
     ("B1", ruleExperimental a), ("B4", ruleRoles a), ("B5", ruleMandatory a)]

/-- The rules for a profile descriptor: its profile's, and its claims' (`claims` for each
claim's status and source, `A10` for the suites it covers). -/
def profileDocChecks (reg : Registry) (known : List (Prod Bytes Profile))
    (fileExists : String -> Bool) (d : ProfileDoc) : List (Prod String Bool) :=
  profileChecks reg known d.profile ++
  [("claims", profileClaims fileExists d), ("A10", ruleClaimSuites d)]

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
