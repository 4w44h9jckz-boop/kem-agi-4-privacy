/-
Descriptor/Receiver.lean -- the receiver's part (draft Section 5) and Section 6's steps 1 and 2.

A receiver's bytes decode under the profile's forms (Descriptor/Forms.lean) to named values. The
draft gives four names a meaning in every profile: `suites` (the receiver's suite list),
`spending` (its spending keys), `kem_pk` (the key of a one-KEM profile) and `commitment`. Every
other `bytes` field is one of the receiver's `fields`. `keysOf` reads the values this way.

The draft has no way to say that a `bytes` field is a spending key under a given spending
scheme, as the suites draft's meta-address version 1 carries `spend_pk` for scheme `0x01`.
`checklist/kitlib.py` reads a field named `spend_pk` as the spending list `[(0x01, spend_pk)]`,
and the vectors' receiver's parts follow it. `keysOf` takes this reading as a parameter
(`Alias`): `noAlias` is the draft as written, `kitAlias` is kitlib's.

The commitment's hash is a parameter (`HashFn`); this package computes no hash.

Proved here, for any hash and any alias:
  * a sender uses a part only if the part names the profile's id and its keys equal what the
    receiver's bytes decode to; with a commitment in the published bytes, only if the delivered
    bytes decode under a form the commitment is over, their commitment equals the published one,
    and the part's commitment, if it states one, is the published one (`usePart_sound`);
  * so a part whose keys differ, or whose commitment differs, is not used
    (`usePart_none_of_keys_differ`, `usePart_none_of_commitment_differs`,
    `usePart_none_of_part_commitment_differs`);
  * under a commitment, the bytes a sender uses are what spec/lean's `resolve` gives for the
    commitment construction (`usePart_resolve`), so spec/lean's theorems on committed
    meta-addresses (`payCommitted_matches`, `pay_found_committed`) speak of the same bytes.
-/
import Descriptor.Forms
import Descriptor.Rules
import Lists

namespace Descriptor

/-! ## What the receiver's bytes state -/

/-- The keys and fields a receiver's bytes state, by the draft's names, and the commitment they
carry. Each list entry is `(id, key)`. -/
structure Keys where
  suites : Option (List (Prod Bytes Bytes))
  spending : Option (List (Prod Bytes Bytes))
  kemPk : Option Bytes
  fields : List (Prod String Bytes)
  commitment : Option Bytes
  deriving DecidableEq, Repr

def entriesOf (es : List (Prod UInt8 Bytes)) : List (Prod Bytes Bytes) :=
  es.map (fun e => ([e.1], e.2))

def getList (n : String) (vs : List (Prod String Val)) : Option (List (Prod UInt8 Bytes)) :=
  vs.findSome? (fun e => if e.1 = n then (match e.2 with
    | .list es => some es
    | .bytes _ => none) else none)

def getBytes (n : String) (vs : List (Prod String Val)) : Option Bytes :=
  vs.findSome? (fun e => if e.1 = n then (match e.2 with
    | .bytes b => some b
    | .list _ => none) else none)

/-- The names the draft gives a meaning in every profile. -/
def reservedName (n : String) : Bool :=
  n == "suites" || n == "spending" || n == "kem_pk" || n == "commitment"

/-- A `bytes` field that stands for a one-entry spending list under the given scheme id. -/
abbrev Alias := String -> Option Bytes

/-- The draft as written: no field stands for a spending list. -/
def noAlias : Alias := fun _ => none

/-- kitlib's reading: `spend_pk` is the spending key of scheme `0x01`. -/
def kitAlias : Alias := fun n => if n = "spend_pk" then some [1] else none

def keysOf (al : Alias) (vs : List (Prod String Val)) : Keys :=
  { suites := (getList "suites" vs).map entriesOf
    spending :=
      match getList "spending" vs with
      | some es => some (entriesOf es)
      | none => vs.findSome? (fun e => match al e.1, e.2 with
        | some i, .bytes k => some [(i, k)]
        | _, _ => none)
    kemPk := getBytes "kem_pk" vs
    fields := vs.filterMap (fun e => match e.2 with
      | .bytes k => if reservedName e.1 || (al e.1).isSome then none else some (e.1, k)
      | .list _ => none)
    commitment := getBytes "commitment" vs }

/-- The receiver's part that states these keys, for the output of the executable. -/
def partOfKeys (pid : Bytes) (k : Keys) : Part :=
  { profile := pid, suites := k.suites, kemPk := k.kemPk, spending := k.spending,
    fields := if k.fields.isEmpty then none else some k.fields, commitment := none }

/-! ## Rule 5.2: the same keys in the same order -/

/-- Two field maps with the same entries. -/
def sameFields (a b : List (Prod String Bytes)) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

/-- The part states the keys the bytes state: the same suites, spending keys and `kem_pk`, in
the same order (an absent list matches only an absent list), and, if it states `fields`, the
same fields. -/
def agrees (part : Part) (k : Keys) : Bool :=
  part.suites == k.suites && part.spending == k.spending && part.kemPk == k.kemPk &&
  part.fields.all (fun fs => sameFields fs k.fields)

theorem agrees_iff (part : Part) (k : Keys) :
    agrees part k = true <->
      part.suites = k.suites /\ part.spending = k.spending /\ part.kemPk = k.kemPk /\
      forall fs, part.fields = some fs -> sameFields fs k.fields = true := by
  unfold agrees
  cases hf : part.fields with
  | none => simp [and_assoc]
  | some fs => simp [and_assoc]

/-! ## The commitment -/

/-- A hash by its name: SHA3-256, SHA-256 or keccak256. -/
abbrev HashFn := HashName -> Bytes -> Bytes

/-- `commitment = value || hash(UTF-8(label) || form bytes)[0..take]`. -/
def commitmentOf (H : HashFn) (c : Commitment) (b : Bytes) : Bytes :=
  c.value ++ (H c.hash (utf8 c.label ++ b)).take c.take

/-! ## The rules of Section 5 -/

/-- The table of Section 5: the part names the profile's id; under the agility part it has
`suites` and no `kem_pk`, under one KEM `kem_pk` and no `suites`. -/
def recTable (pid : Bytes) (p : Profile) (part : Part) : Bool :=
  part.profile == pid &&
  (match p.agility with
   | some _ => part.suites.isSome && part.kemPk.isNone
   | none => part.kemPk.isSome && part.suites.isNone)

/-- Rule 5.1: under the agility part, every suite id is the profile's, and each key has the
`pk` length of the KEM the receiver lists for that suite. -/
def rule51 (reg : Registry) (p : Profile) (part : Part) : Bool :=
  match p.agility with
  | none => true
  | some a =>
    (part.suites.getD []).all (fun e => match a.suites.find? (·.id == e.1) with
      | none => false
      | some s => match listedKem reg s with
        | none => false
        | some k => e.2.length == k.sizes.pk)

/-- Rule 5.2: the part is what the receiver's bytes decode to under the profile's forms (the
first that fits): the same keys in the same order. -/
def rule52 (al : Alias) (p : Profile) (b : Bytes) (part : Part) : Bool :=
  match decodeAddress p.address.forms b with
  | none => false
  | some (_, vs) => agrees part (keysOf al vs)

/-- Rule 5.3: a `commitment` is the profile's construction over those bytes, which fit a form
the commitment is over. -/
def rule53 (H : HashFn) (p : Profile) (b : Bytes) (part : Part) : Bool :=
  match part.commitment with
  | none => true
  | some x =>
    match p.address.commitment, decodeAddress p.address.forms b with
    | some c, some (f, _) => c.over.contains f.name && x == commitmentOf H c b
    | _, _ => false

/-- The rules of Section 5 for one part and the receiver's bytes, by number. -/
def receiverChecks (reg : Registry) (al : Alias) (H : HashFn) (pid : Bytes) (p : Profile)
    (b : Bytes) (part : Part) : List (Prod String Bool) :=
  [("5.table", recTable pid p part), ("5.1", rule51 reg p part), ("5.2", rule52 al p b part),
   ("5.3", rule53 H p b part)]

/-! ## What a sender does with a part (Section 5's last rule, Section 6 steps 1 and 2) -/

/-- The published bytes' keys completed by the delivered bytes': the published address's own
fields and commitment, and the keys the delivered bytes state. -/
def merge (a b : Keys) : Keys :=
  { suites := b.suites.or a.suites, spending := b.spending.or a.spending,
    kemPk := b.kemPk.or a.kemPk, fields := a.fields ++ b.fields, commitment := a.commitment }

/-- The keys a sender takes from a receiver, or nothing. It decodes the published bytes; if
they carry a commitment, it decodes the delivered bytes, computes their commitment and stops
unless the two are equal. It uses the part only if the part names the profile and states the
same keys, and its commitment, if stated, is the published one (or, with no commitment
published, the construction over the published bytes). -/
def usePart (H : HashFn) (al : Alias) (p : Profile) (pid : Bytes) (published : Bytes)
    (delivered : Option Bytes) (part : Part) : Option Keys :=
  match decodeAddress p.address.forms published with
  | none => none
  | some (_, vs) =>
    match (keysOf al vs).commitment with
    | none =>
      if part.profile == pid && agrees part (keysOf al vs) && rule53 H p published part
      then some (keysOf al vs) else none
    | some c =>
      match p.address.commitment, delivered with
      | some com, some d =>
        match decodeAddress p.address.forms d with
        | none => none
        | some (f', vs') =>
          if com.over.contains f'.name && commitmentOf H com d == c &&
              part.commitment.all (· == c) && part.profile == pid &&
              agrees part (merge (keysOf al vs) (keysOf al vs'))
          then some (merge (keysOf al vs) (keysOf al vs')) else none
      | _, _ => none

/-- A sender uses a part only if it names the profile, its keys equal what the receiver's
bytes decode to, and, under a commitment, the delivered bytes' commitment is the published one
and the part states no other. -/
theorem usePart_sound (H : HashFn) (al : Alias) (p : Profile) (pid published : Bytes)
    (delivered : Option Bytes) (part : Part) (k : Keys)
    (h : usePart H al p pid published delivered part = some k) :
    part.profile = pid /\ agrees part k = true /\
    exists f vs, decodeAddress p.address.forms published = some (f, vs) /\
      (((keysOf al vs).commitment = none /\ k = keysOf al vs /\ rule53 H p published part = true) \/
       (exists c com d f' vs', (keysOf al vs).commitment = some c /\
          p.address.commitment = some com /\ delivered = some d /\
          decodeAddress p.address.forms d = some (f', vs') /\ f'.name ∈ com.over /\
          commitmentOf H com d = c /\ (forall x, part.commitment = some x -> x = c) /\
          k = merge (keysOf al vs) (keysOf al vs'))) := by
  unfold usePart at h
  cases hdec : decodeAddress p.address.forms published with
  | none => simp [hdec] at h
  | some fv =>
    obtain ⟨f, vs⟩ := fv
    simp only [hdec] at h
    cases hc : (keysOf al vs).commitment with
    | none =>
      simp only [hc] at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨hpid, hag⟩, h53⟩ := hcond
        exact ⟨hpid, hag, f, vs, rfl, Or.inl ⟨hc, rfl, h53⟩⟩
      · cases h
    | some c =>
      simp only [hc] at h
      cases hcom : p.address.commitment with
      | none => simp [hcom] at h
      | some com =>
        cases hdel : delivered with
        | none => simp [hcom, hdel] at h
        | some d =>
          simp only [hcom, hdel] at h
          cases hdec' : decodeAddress p.address.forms d with
          | none => simp [hdec'] at h
          | some fv' =>
            obtain ⟨f', vs'⟩ := fv'
            simp only [hdec'] at h
            split at h
            · rename_i hcond
              cases h
              simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcond
              obtain ⟨⟨⟨⟨hover, hcd⟩, hpc⟩, hpid⟩, hag⟩ := hcond
              refine ⟨hpid, hag, f, vs, rfl, Or.inr ⟨c, com, d, f', vs', hc, rfl, rfl, hdec', hover,
                hcd, ?_, rfl⟩⟩
              intro x hx
              rw [hx] at hpc
              simpa using hpc
            · cases h

/-- A part whose keys differ from what the published bytes decode to is not used. -/
theorem usePart_none_of_keys_differ (H : HashFn) (al : Alias) (p : Profile) (pid published : Bytes)
    (delivered : Option Bytes) (part : Part) (f : Form) (vs : List (Prod String Val))
    (hdec : decodeAddress p.address.forms published = some (f, vs))
    (hc : (keysOf al vs).commitment = none) (hd : agrees part (keysOf al vs) = false) :
    usePart H al p pid published delivered part = none := by
  simp [usePart, hdec, hc, hd]

/-- Under a commitment, delivered bytes whose commitment differs from the published one are not
used, whatever the part says. -/
theorem usePart_none_of_commitment_differs (H : HashFn) (al : Alias) (p : Profile)
    (pid published : Bytes) (part : Part) (f : Form) (vs : List (Prod String Val)) (c : Bytes)
    (com : Commitment) (d : Bytes)
    (hdec : decodeAddress p.address.forms published = some (f, vs))
    (hc : (keysOf al vs).commitment = some c) (hcom : p.address.commitment = some com)
    (hne : commitmentOf H com d ≠ c) :
    usePart H al p pid published (some d) part = none := by
  simp only [usePart, hdec, hc, hcom]
  split
  · rfl
  · simp [hne]

/-- Under a commitment, a part that states another commitment is not used. -/
theorem usePart_none_of_part_commitment_differs (H : HashFn) (al : Alias) (p : Profile)
    (pid published : Bytes) (delivered : Option Bytes) (part : Part) (f : Form)
    (vs : List (Prod String Val)) (c x : Bytes)
    (hdec : decodeAddress p.address.forms published = some (f, vs))
    (hc : (keysOf al vs).commitment = some c) (hx : part.commitment = some x) (hne : x ≠ c) :
    usePart H al p pid published delivered part = none := by
  cases h : usePart H al p pid published delivered part with
  | none => rfl
  | some k =>
    obtain ⟨_, _, f2, vs2, hdec2, hor⟩ := usePart_sound H al p pid published delivered part k h
    rw [hdec] at hdec2
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec2
    obtain ⟨rfl, rfl⟩ := hdec2
    rcases hor with ⟨hc', _⟩ | ⟨c', _, _, _, _, hc', _, _, _, _, _, hpc, _⟩
    · rw [hc] at hc'
      cases hc'
    · rw [hc] at hc'
      cases hc'
      exact absurd (hpc x hx) hne

/-- Under a commitment, the bytes a sender uses are what spec/lean's `resolve` gives for the
registered commitment and the delivered bytes, with the commitment construction as `commit`. -/
theorem usePart_resolve (H : HashFn) (al : Alias) (p : Profile) (pid published : Bytes)
    (delivered : Option Bytes) (part : Part) (k : Keys) (f : Form) (vs : List (Prod String Val))
    (c : Bytes) (com : Commitment)
    (hdec : decodeAddress p.address.forms published = some (f, vs))
    (hc : (keysOf al vs).commitment = some c) (hcom : p.address.commitment = some com)
    (h : usePart H al p pid published delivered part = some k) :
    exists d, delivered = some d /\
      PQSAP.resolve (commitmentOf H com) (PQSAP.Registered.commitment c) delivered = some d := by
  obtain ⟨_, _, f2, vs2, hdec2, hor⟩ := usePart_sound H al p pid published delivered part k h
  rw [hdec] at hdec2
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec2
  obtain ⟨rfl, rfl⟩ := hdec2
  rcases hor with ⟨hc', _⟩ | ⟨c', com', d, _, _, hc', hcom', hdel, _, _, hcd, _, _⟩
  · rw [hc] at hc'
    cases hc'
  · rw [hc] at hc'
    cases hc'
    rw [hcom] at hcom'
    cases hcom'
    subst hdel
    exact ⟨d, rfl, by simp [PQSAP.resolve, hcd]⟩

end Descriptor
