/-
Descriptor/Rules.lean -- the numbered rules of the draft's Sections 2, 3 and 4 as checks.

Each rule is a `Bool`-valued function named after its number: `rule21` is Section 2, rule 1.
Two statements of the draft that are not numbered are checks too: `kemTable` (the table's "for
a hybrid": a combiner) and `kemClaims` (each claim's status and source, and the files of a
`proved-here` claim). `rule30` is Section 3's "one of `kem` and `agility`, and not both".
Rule 3.5 ("with `agility`: the rules of Section 4") is `rule41` to `rule45`.

"A valid KEM descriptor's id" (rules 2.3, 3.4 and 4.3) is an id in the registry whose identified
part passes the schema and rules 2.1 to 2.4. The id names only the identified part, so the
claims, which may change without changing the id, do not enter. A component is itself checked
the same way; `validKem` bounds the depth by the registry's size, so a cycle of components is
never valid.
-/
import Descriptor.Schema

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

/-- The rules of Section 2 for one descriptor, by number. -/
def kemChecks (reg : Registry) (fileExists : String -> Bool) (d : KemDoc) : List (Prod String Bool) :=
  [("2.1", rule21 d.kem), ("2.2", rule22 d.kem), ("2.3", rule23 reg d.kem), ("2.4", rule24 d.kem),
   ("2.table", kemTable d.kem), ("2.claims", kemClaims fileExists d)]

/-! ## Section 3: delivery profiles -/

/-- Every field of every address form. -/
def Profile.addrFields (p : Profile) : List AddrField := p.address.forms.flatMap (·.fields)

/-- Section 3: one of `kem` and `agility`, and not both. -/
def rule30 (p : Profile) : Bool := p.kem.isSome != p.agility.isSome

/-- Rule 3.1: envelope field names are distinct; one field, `kem_ct`, has length `ct`; only the
last field takes `rest`. -/
def rule31 (p : Profile) : Bool :=
  nodupB (p.envelope.map (·.name)) &&
  (p.envelope.filter (fun f => f.len == .ct)).length == 1 &&
  p.envelope.any (fun f => f.name == "kem_ct" && f.len == .ct) &&
  p.envelope.dropLast.all (fun f => f.len != .rest)

/-- Rule 3.2: form names are distinct. (Its advice, that forms start with distinct fixed
values, is `separatedB` in `Descriptor/Forms.lean`, reported apart from the verdict.) -/
def rule32 (p : Profile) : Bool := nodupB (p.address.forms.map (·.name))

/-- Rule 3.3: a commitment's `over` names forms of the profile (at least one), and a
`commitment` field is `1 + take` bytes. -/
def rule33 (p : Profile) : Bool :=
  match p.address.commitment with
  | none => true
  | some c =>
    !c.over.isEmpty && c.over.all (fun o => p.address.forms.any (·.name == o)) &&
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

/-- The rules of Sections 3 and 4 for one profile, by number. -/
def profileChecks (reg : Registry) (p : Profile) : List (Prod String Bool) :=
  [("3.0", rule30 p), ("3.1", rule31 p), ("3.2", rule32 p), ("3.3", rule33 p),
   ("3.4", rule34 reg p)] ++
  match p.agility with
  | none => []
  | some a =>
    [("4.1", rule41 p a), ("4.2", rule42 a), ("4.3", rule43 reg a), ("4.4", rule44 reg p a),
     ("4.5", rule45 p a)]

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

end Descriptor
