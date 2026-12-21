/-
Descriptor/Receiver.lean -- the receiver's part, its rules, and the sender's first steps.

A receiver's bytes decode under the profile's forms (Descriptor/Forms.lean) to named values. The
draft gives four names a meaning in every profile: `suites` (the receiver's suite list),
`spending` (its spending keys), `kem_pk` (the key of a one-KEM profile) and `commitment`.
`keysOf` reads the values this way, and keeps every `bytes` field by its name.

A field named `spend_pk` (the suites draft's meta-address version 1) counts as the spending list
`[(0x01, spend_pk)]`, as `checklist/kitlib.py` reads it and the vectors' receiver's parts follow.
`keysOf` takes this reading as a parameter (`Alias`): `kitAlias` is it, and `noAlias` reads no
`bytes` field as a spending key.

The commitment's hash is a parameter (`HashFn`) of the theorems; `hashOf` computes the three
hashes the draft names (SHA3-256 and keccak256 with spec/kem's Keccak, SHA-256 from
`Descriptor/Sha256.lean`), and the executable uses it.

A receiver's part is defined for profiles under `kem` or an extension (here `agility`), and a
channel profile has none (rule A6). Its members are the base draft's and the extension's (A2).
It carries a `commitment` if and only if the profile's address has one (A9): over a form the
commitment is over, the construction over the receiver's bytes; over another form, the bytes'
own `commitment` field. Under the agility part a part may list a suite id the profile does not
list (its key is opaque bytes, and a sender skips it), and no reserved id (B6). It states the
keys its bytes state, in their order (`agrees`, rule `receiver`).

Proved here, for any hash and any alias:
  * a sender uses a part only if the part names the profile's id and states the keys the
    receiver's bytes decode to; with a commitment in the published bytes, only if the delivered
    bytes decode under a form the commitment is over, their commitment equals the published one,
    and the part states that commitment (`usePart_sound`);
  * so a part whose keys differ, whose commitment differs, or that states no commitment under
    one, is not used (`usePart_none_of_keys_differ`, `usePart_none_of_commitment_differs`,
    `usePart_none_of_part_commitment_differs`, `usePart_none_without_commitment`);
  * under a commitment, the bytes a sender uses are what spec/lean's `resolve` gives for the
    commitment construction (`usePart_resolve`), so spec/lean's theorems on committed
    meta-addresses (`payCommitted_matches`, `pay_found_committed`) speak of the same bytes;
  * `agrees_iff` and `commitOk_iff` state the two checks as propositions.
-/
import Descriptor.Forms
import Descriptor.Rules
import Descriptor.Keccak
import Descriptor.Sha256
import Lists

namespace Descriptor

/-! ## What the receiver's bytes state -/

/-- The keys a receiver's bytes state, by the draft's names, every `bytes` field by its name, and
the commitment they carry. Each list entry is `(id, key)`. -/
structure Keys where
  suites : Option (List (Prod Bytes Bytes))
  spending : Option (List (Prod Bytes Bytes))
  kemPk : Option Bytes
  fields : List (Prod String Bytes)
  commitment : Option Bytes
  deriving DecidableEq, Repr

def getList (n : String) (vs : List (Prod String Val)) : Option (List (Prod Bytes Bytes)) :=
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
  { suites := getList "suites" vs
    spending :=
      match getList "spending" vs with
      | some es => some es
      | none => vs.findSome? (fun e => match al e.1, e.2 with
        | some i, .bytes k => some [(i, k)]
        | _, _ => none)
    kemPk := getBytes "kem_pk" vs
    fields := vs.filterMap (fun e => match e.2 with
      | .bytes k => some (e.1, k)
      | .list _ => none)
    commitment := getBytes "commitment" vs }

/-- The receiver's part that states these keys, for the output of the executable. -/
def partOfKeys (pid : Bytes) (k : Keys) : Part :=
  { profile := pid, suites := k.suites, kemPk := k.kemPk, spending := k.spending,
    fields := (let fs := k.fields.filter (fun e => !reservedName e.1)
      if fs.isEmpty then none else some fs),
    commitment := none, otherMembers := [] }

/-! ## Rule `receiver`: the keys the bytes state, in their order -/

/-- The part states the keys the bytes state: the bytes' suite list, `kem_pk` and spending
keys, each in the bytes' order, where the bytes have them; and each field the part states is a
`bytes` field of the bytes with that value. -/
def agrees (part : Part) (k : Keys) : Bool :=
  k.suites.all (fun s => part.suites.getD [] == s) &&
  k.kemPk.all (fun x => part.kemPk == some x) &&
  k.spending.all (fun s => part.spending == some s) &&
  part.fields.all (fun fs => fs.all (fun e => k.fields.contains e))

theorem agrees_iff (part : Part) (k : Keys) :
    agrees part k = true <->
      (forall s, k.suites = some s -> part.suites.getD [] = s) /\
      (forall x, k.kemPk = some x -> part.kemPk = some x) /\
      (forall s, k.spending = some s -> part.spending = some s) /\
      (forall fs, part.fields = some fs -> forall e, e ∈ fs -> e ∈ k.fields) := by
  simp only [agrees, Bool.and_eq_true, Option.all_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, and_assoc]

/-! ## The commitment -/

/-- A hash by its name: SHA3-256, SHA-256 or keccak256. -/
abbrev HashFn := HashName -> Bytes -> Bytes

/-- The three hashes the draft names, computed here. -/
def hashOf : HashFn
  | .sha3_256, m => sha3_256 m
  | .sha256, m => Sha256.sha256 m
  | .keccak256, m => keccak256 m

/-- `commitment = value || hash(UTF-8(label) || form bytes)[0..take]`. -/
def commitmentOf (H : HashFn) (c : Commitment) (b : Bytes) : Bytes :=
  c.value ++ (H c.hash (utf8 c.label ++ b)).take c.take

/-- The commitment a part states, against the bytes it was decoded from under form `f`: under a
form the commitment is over, the construction over the bytes; under another form, the bytes'
own `commitment` field, if they have one. -/
def commitBytesOk (H : HashFn) (com : Commitment) (f : Form) (vs : List (Prod String Val))
    (b : Bytes) (part : Part) : Bool :=
  if com.over.contains f.name then part.commitment == some (commitmentOf H com b)
  else (getBytes "commitment" vs).all (fun x => part.commitment == some x)

/-- The part's commitment: present if and only if the address has a commitment, and then what
`commitBytesOk` asks of the bytes, which must decode. -/
def commitOk (H : HashFn) (c : Ctx) (ad : Address) (b : Bytes) (part : Part) : Bool :=
  match ad.commitment with
  | none => part.commitment.isNone
  | some com =>
    part.commitment.isSome &&
    match decodeAddress c ad.forms b with
    | some (f, vs) => commitBytesOk H com f vs b part
    | none => false

theorem commitOk_iff (H : HashFn) (c : Ctx) (ad : Address) (b : Bytes) (part : Part) :
    commitOk H c ad b part = true <->
      (ad.commitment = none /\ part.commitment = none) \/
      exists com f vs, ad.commitment = some com /\ part.commitment.isSome = true /\
        decodeAddress c ad.forms b = some (f, vs) /\
        ((f.name ∈ com.over /\ part.commitment = some (commitmentOf H com b)) \/
         (f.name ∉ com.over /\ forall x, getBytes "commitment" vs = some x ->
           part.commitment = some x)) := by
  unfold commitOk
  cases h1 : ad.commitment with
  | none =>
    simp only [Option.isNone_iff_eq_none, true_and, reduceCtorEq, false_and, exists_false,
      or_false]
  | some com =>
    simp only [reduceCtorEq, false_and, false_or]
    constructor
    · intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hs, hb⟩ := h
      cases hd : decodeAddress c ad.forms b with
      | none => simp [hd] at hb
      | some fv =>
        obtain ⟨f, vs⟩ := fv
        simp only [hd] at hb
        refine ⟨com, f, vs, rfl, hs, rfl, ?_⟩
        unfold commitBytesOk at hb
        by_cases hf : f.name ∈ com.over
        · simp only [List.contains_iff_mem, hf, ite_true, beq_iff_eq] at hb
          exact Or.inl ⟨hf, hb⟩
        · simp only [List.contains_iff_mem, hf, ite_false, Option.all_eq_true, beq_iff_eq] at hb
          exact Or.inr ⟨hf, hb⟩
    · rintro ⟨com', f, vs, hc, hs, hd, hor⟩
      cases hc
      simp only [hs, hd, Bool.true_and, commitBytesOk]
      rcases hor with ⟨hf, hx⟩ | ⟨hf, hx⟩
      · simp [hf, hx]
      · simp only [List.contains_iff_mem, hf, ite_false, Option.all_eq_true, beq_iff_eq]
        exact hx

/-! ## The receiver's part's rules -/

/-- Rule A2: the part's members are the base draft's (`profile`, `kem_pk`, `spending`,
`fields`, `commitment`) and, under the agility part, `suites`; `kem_pk` only under `kem`. -/
def ruleMembers (p : Profile) (part : Part) : Bool :=
  part.otherMembers.isEmpty && (part.suites.isNone || p.agility.isSome) &&
  (part.kemPk.isNone || p.kem.isSome)

/-- Rule `kem`: under `kem`, the part has `kem_pk` of the KEM's `pk` length. -/
def ruleKemPk (reg : Registry) (p : Profile) (part : Part) : Bool :=
  match p.kem with
  | none => true
  | some id => match reg.lookup id, part.kemPk with
    | some k, some x => x.length == k.sizes.pk
    | _, _ => false

/-- Rule B6, under the agility part: the part lists suites with distinct ids `suite_id_bytes`
long. -/
def ruleSuiteIds (p : Profile) (part : Part) : Bool :=
  match p.agility with
  | none => true
  | some a =>
    let ids := (part.suites.getD []).map (·.1)
    !ids.isEmpty && nodupB ids && ids.all (·.length == a.suiteIdBytes)

/-- Rule B6, under the agility part: no suite id is reserved, and the key of each suite the
profile lists has the `pk` length of the KEM the receiver lists for it. A suite id the profile
does not list is allowed; its key is opaque bytes. A suite whose listed KEM is not in the
registry is not checked here, as in kitlib.py; `rule43` or `rule44` rejects its profile. -/
def rule51 (reg : Registry) (p : Profile) (part : Part) : Bool :=
  match p.agility with
  | none => true
  | some a =>
    (part.suites.getD []).all (fun e => !a.reservedIds.contains e.1 &&
      (match a.suites.find? (·.id == e.1) with
       | none => true
       | some s => match listedKem reg s with
         | none => true
         | some k => e.2.length == k.sizes.pk))

/-- Rule A11: the part's spending keys are under the profile's spending schemes, with distinct
ids, none reserved, and each known scheme's key of its length and encoding. -/
def ruleSpending (p : Profile) (part : Part) : Bool :=
  part.spending.all (fun sp => p.oneTimeAddress.spendingSchemes.isSome &&
    (spendingRule p).entriesOk sp)

/-- Rule A9: the part carries a `commitment` if and only if the profile's address has one. -/
def ruleCommitPresent (p : Profile) (part : Part) : Bool :=
  (p.address.bind (·.commitment)).isSome == part.commitment.isSome

/-- The checks on the receiver's bytes, once they decode under form `f` to `vs`: the part
states the keys they state (rule `receiver`), and its commitment is what `commitBytesOk` asks
(rule A9). -/
def bytesChecks (H : HashFn) (al : Alias) (p : Profile) (b : Bytes) (part : Part) (f : Form)
    (vs : List (Prod String Val)) : List (Prod String Bool) :=
  [("receiver", agrees part (keysOf al vs)),
   ("A9", (p.address.bind (·.commitment)).all (fun com => commitBytesOk H com f vs b part))]

/-- The rules for one receiver's part, each labeled with the rule it checks, given the
receiver's bytes if any. A channel profile has no part (rule A6). -/
def receiverChecks (reg : Registry) (al : Alias) (H : HashFn) (pid : Bytes) (p : Profile)
    (b : Option Bytes) (part : Part) : List (Prod String Bool) :=
  [("receiver", part.profile == pid)] ++
  if p.channel.isSome then [("A6", false)] else
  [("A2", ruleMembers p part), ("kem", ruleKemPk reg p part), ("B6", ruleSuiteIds p part),
   ("B6", rule51 reg p part), ("A11", ruleSpending p part), ("A9", ruleCommitPresent p part)] ++
  match b with
  | none => []
  | some b =>
    match decodeAddress (ctxOf reg p) p.forms b with
    | none => [("A5", false)]
    | some (f, vs) => bytesChecks H al p b part f vs

/-! ## What a sender does with a part (Section 5's last rule, Section 6 steps 1 and 2) -/

/-- The published bytes' keys completed by the delivered bytes': the published address's own
fields and commitment, and the keys the delivered bytes state. -/
def merge (a b : Keys) : Keys :=
  { suites := b.suites.or a.suites, spending := b.spending.or a.spending,
    kemPk := b.kemPk.or a.kemPk, fields := a.fields ++ b.fields, commitment := a.commitment }

/-- The keys a sender takes from a receiver, or nothing. It decodes the published bytes; if
they carry a commitment, it decodes the delivered bytes, computes their commitment and stops
unless the two are equal. It uses the part only if the part names the profile and states the
same keys, and its commitment is the published one (or, with no commitment published, the part's
commitment meets `commitOk` on the published bytes). -/
def usePart (H : HashFn) (al : Alias) (c : Ctx) (ad : Address) (pid : Bytes) (published : Bytes)
    (delivered : Option Bytes) (part : Part) : Option Keys :=
  match decodeAddress c ad.forms published with
  | none => none
  | some (_, vs) =>
    match (keysOf al vs).commitment with
    | none =>
      if part.profile == pid && agrees part (keysOf al vs) && commitOk H c ad published part
      then some (keysOf al vs) else none
    | some cm =>
      match ad.commitment, delivered with
      | some com, some d =>
        match decodeAddress c ad.forms d with
        | none => none
        | some (f', vs') =>
          if com.over.contains f'.name && commitmentOf H com d == cm &&
              part.commitment == some cm && part.profile == pid &&
              agrees part (merge (keysOf al vs) (keysOf al vs'))
          then some (merge (keysOf al vs) (keysOf al vs')) else none
      | _, _ => none

/-- A sender uses a part only if it names the profile, its keys equal what the receiver's
bytes decode to, and, under a commitment, the delivered bytes' commitment is the published one
and the part states it. -/
theorem usePart_sound (H : HashFn) (al : Alias) (c : Ctx) (ad : Address) (pid published : Bytes)
    (delivered : Option Bytes) (part : Part) (k : Keys)
    (h : usePart H al c ad pid published delivered part = some k) :
    part.profile = pid /\ agrees part k = true /\
    exists f vs, decodeAddress c ad.forms published = some (f, vs) /\
      (((keysOf al vs).commitment = none /\ k = keysOf al vs /\
          commitOk H c ad published part = true) \/
       (exists cm com d f' vs', (keysOf al vs).commitment = some cm /\
          ad.commitment = some com /\ delivered = some d /\
          decodeAddress c ad.forms d = some (f', vs') /\ f'.name ∈ com.over /\
          commitmentOf H com d = cm /\ part.commitment = some cm /\
          k = merge (keysOf al vs) (keysOf al vs'))) := by
  unfold usePart at h
  cases hdec : decodeAddress c ad.forms published with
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
    | some cm =>
      simp only [hc] at h
      cases hcom : ad.commitment with
      | none => simp [hcom] at h
      | some com =>
        cases hdel : delivered with
        | none => simp [hcom, hdel] at h
        | some d =>
          simp only [hcom, hdel] at h
          cases hdec' : decodeAddress c ad.forms d with
          | none => simp [hdec'] at h
          | some fv' =>
            obtain ⟨f', vs'⟩ := fv'
            simp only [hdec'] at h
            split at h
            · rename_i hcond
              cases h
              simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcond
              obtain ⟨⟨⟨⟨hover, hcd⟩, hpc⟩, hpid⟩, hag⟩ := hcond
              exact ⟨hpid, hag, f, vs, rfl, Or.inr ⟨cm, com, d, f', vs', hc, rfl, rfl, hdec', hover,
                hcd, hpc, rfl⟩⟩
            · cases h

/-- A part whose keys differ from what the published bytes decode to is not used. -/
theorem usePart_none_of_keys_differ (H : HashFn) (al : Alias) (c : Ctx) (ad : Address)
    (pid published : Bytes) (delivered : Option Bytes) (part : Part) (f : Form)
    (vs : List (Prod String Val)) (hdec : decodeAddress c ad.forms published = some (f, vs))
    (hc : (keysOf al vs).commitment = none) (hd : agrees part (keysOf al vs) = false) :
    usePart H al c ad pid published delivered part = none := by
  simp [usePart, hdec, hc, hd]

/-- Under a commitment, delivered bytes whose commitment differs from the published one are not
used, whatever the part says. -/
theorem usePart_none_of_commitment_differs (H : HashFn) (al : Alias) (c : Ctx) (ad : Address)
    (pid published : Bytes) (part : Part) (f : Form) (vs : List (Prod String Val)) (cm : Bytes)
    (com : Commitment) (d : Bytes)
    (hdec : decodeAddress c ad.forms published = some (f, vs))
    (hc : (keysOf al vs).commitment = some cm) (hcom : ad.commitment = some com)
    (hne : commitmentOf H com d ≠ cm) :
    usePart H al c ad pid published (some d) part = none := by
  simp only [usePart, hdec, hc, hcom]
  split
  · rfl
  · simp [hne]

/-- Under a commitment, a part that does not state the published commitment is not used. -/
theorem usePart_none_of_part_commitment_differs (H : HashFn) (al : Alias) (c : Ctx) (ad : Address)
    (pid published : Bytes) (delivered : Option Bytes) (part : Part) (f : Form)
    (vs : List (Prod String Val)) (cm : Bytes)
    (hdec : decodeAddress c ad.forms published = some (f, vs))
    (hc : (keysOf al vs).commitment = some cm) (hne : part.commitment ≠ some cm) :
    usePart H al c ad pid published delivered part = none := by
  cases h : usePart H al c ad pid published delivered part with
  | none => rfl
  | some k =>
    obtain ⟨_, _, f2, vs2, hdec2, hor⟩ := usePart_sound H al c ad pid published delivered part k h
    rw [hdec] at hdec2
    simp only [Option.some.injEq, Prod.mk.injEq] at hdec2
    obtain ⟨rfl, rfl⟩ := hdec2
    rcases hor with ⟨hc', _⟩ | ⟨cm', _, _, _, _, hc', _, _, _, _, _, hpc, _⟩
    · rw [hc] at hc'
      cases hc'
    · rw [hc] at hc'
      cases hc'
      exact absurd hpc hne

/-- Under a commitment, a part that states no commitment is not used. -/
theorem usePart_none_without_commitment (H : HashFn) (al : Alias) (c : Ctx) (ad : Address)
    (pid published : Bytes) (delivered : Option Bytes) (part : Part) (f : Form)
    (vs : List (Prod String Val)) (cm : Bytes)
    (hdec : decodeAddress c ad.forms published = some (f, vs))
    (hc : (keysOf al vs).commitment = some cm) (hp : part.commitment = none) :
    usePart H al c ad pid published delivered part = none :=
  usePart_none_of_part_commitment_differs H al c ad pid published delivered part f vs cm hdec hc
    (by rw [hp]; exact fun h => by cases h)

/-- Under a commitment, the bytes a sender uses are what spec/lean's `resolve` gives for the
registered commitment and the delivered bytes, with the commitment construction as `commit`. -/
theorem usePart_resolve (H : HashFn) (al : Alias) (c : Ctx) (ad : Address) (pid published : Bytes)
    (delivered : Option Bytes) (part : Part) (k : Keys) (f : Form) (vs : List (Prod String Val))
    (cm : Bytes) (com : Commitment)
    (hdec : decodeAddress c ad.forms published = some (f, vs))
    (hc : (keysOf al vs).commitment = some cm) (hcom : ad.commitment = some com)
    (h : usePart H al c ad pid published delivered part = some k) :
    exists d, delivered = some d /\
      PQSAP.resolve (commitmentOf H com) (PQSAP.Registered.commitment cm) delivered = some d := by
  obtain ⟨_, _, f2, vs2, hdec2, hor⟩ := usePart_sound H al c ad pid published delivered part k h
  rw [hdec] at hdec2
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec2
  obtain ⟨rfl, rfl⟩ := hdec2
  rcases hor with ⟨hc', _⟩ | ⟨cm', com', d, _, _, hc', hcom', hdel, _, _, hcd, _, _⟩
  · rw [hc] at hc'
    cases hc'
  · rw [hc] at hc'
    cases hc'
    rw [hcom] at hcom'
    cases hcom'
    subst hdel
    exact ⟨d, rfl, by simp [PQSAP.resolve, hcd]⟩

end Descriptor
