/-
Descriptor/Forms.lean -- the address forms and the list encoding (draft Section 3).

A form's fields are read in order: a `value` field must equal its fixed bytes, a `bytes` field
takes its number of bytes, and a `list` field is
`count(1) || count x (id(w) || u16be(len) || key)`. A byte string fits a form if the fields
consume all of it.

What a reader checks beyond the syntax, as the draft states it (`Ctx`):
  * a `commitment` field starts with the commitment's `value`;
  * a `bytes` field with an `encoding` holds bytes of that encoding (`encodingOk`; a SEC1
    compressed point on secp256k1, `Descriptor/Secp256k1.lean`);
  * a list's ids are `w` bytes, `w` being `suite_id_bytes` for `suites` and 1 for `spending`
    (`ListRule.width`); a list decoder rejects a count of 0, an id listed twice, a reserved id,
    and a known id whose key has the wrong length or encoding, and keeps an unknown id with its
    key as opaque bytes (`ListRule.entriesOk`).

A form starts with a fixed value when its first field is a `value` field, or a `commitment`
field of a profile with a commitment, whose first bytes are the commitment's `value`
(`Form.lead`). When an address has more than one form, every form starts with a fixed value and
no form's value is a prefix of another's (`Separated`, a validity rule). A reader decodes under
the one form whose leading value the bytes start with, and rejects bytes that do not fit it. An
address with one form needs no leading value (`decodeAddress`).

Proved here:
  * the list decodes what it encodes when the list is valid, and its decoding re-encodes to the
    bytes it read and is valid (`decodeList_encode`, `decodeList_sound`); on encoded bytes the
    decoder accepts exactly the valid lists (`decodeList_encode_iff`), so it rejects an empty
    list, an id listed twice, a reserved id and a known id with a wrong key
    (`decodeList_valid`), and keeps an unknown id (`keyOk_unknown`); a whole byte string with
    trailing bytes is rejected (`decodeListExact_encode`, `decodeListExact_trailing`);
  * every form does the same (`decodeForm_encode`, `decodeForm_sound`, `decodeForm_trailing`);
  * if the forms are separated, at most one form fits a byte string (`at_most_one_fits`) and at
    most one form's leading value matches it (`lead_match_unique`); the decoder returns a form
    and values if and only if the form fits (`decodeAddress_iff`), so the result does not
    depend on the forms' order (`decodeAddress_perm`); and the decoder does not try a second
    form (`decodeAddress_no_next`). One-byte values that differ meet the hypothesis
    (`incomparable_single`). Distinct values alone do not (`distinct_values_not_enough`).
-/
import Descriptor.Types
import Descriptor.Secp256k1

namespace Descriptor

/-! ## Encodings -/

/-- Bytes of the given encoding. -/
def encodingOk : Encoding -> Bytes -> Bool
  | .sec1CompressedSecp256k1, b => Secp256k1.pointOk b

/-- A key of the stated length and encoding. -/
def KeySpec.fits (k : KeySpec) (b : Bytes) : Bool :=
  b.length == k.bytes && k.encoding.all (fun e => encodingOk e b)

/-! ## The list -/

/-- What a list decoder checks: the ids' width, the reserved ids, and the known ids with their
keys' length and encoding. -/
structure ListRule where
  width : Nat
  reserved : List Bytes
  known : List (Prod Bytes KeySpec)
  deriving DecidableEq, Repr

/-- One-byte ids, nothing reserved, nothing known. -/
def ListRule.plain : ListRule := ⟨1, [], []⟩

/-- A key is right for its id: the id is unknown, or the key fits the known id's. -/
def ListRule.keyOk (r : ListRule) (e : Prod Bytes Bytes) : Bool :=
  match r.known.find? (·.1 == e.1) with
  | none => true
  | some k => k.2.fits e.2

/-- A valid list: at least one entry, distinct ids, none reserved, each key right. -/
def ListRule.entriesOk (r : ListRule) (es : List (Prod Bytes Bytes)) : Bool :=
  !es.isEmpty && nodupB (es.map (·.1)) && es.all (fun e => !r.reserved.contains e.1 && r.keyOk e)

/-- An unknown id is kept with any key. -/
theorem keyOk_unknown (r : ListRule) (e : Prod Bytes Bytes) (h : forall k, k ∈ r.known -> k.1 ≠ e.1) :
    r.keyOk e = true := by
  have : r.known.find? (·.1 == e.1) = none := by
    rw [List.find?_eq_none]
    intro k hk
    simp [h k hk]
  simp [ListRule.keyOk, this]

theorem entriesOk_iff (r : ListRule) (es : List (Prod Bytes Bytes)) :
    r.entriesOk es = true <->
      es ≠ [] /\ (es.map (·.1)).Nodup /\ forall e, e ∈ es -> Not (e.1 ∈ r.reserved) /\ r.keyOk e = true := by
  simp only [ListRule.entriesOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.isEmpty_eq_false_iff, nodupB_iff, List.all_eq_true, List.contains_eq_mem,
    decide_eq_false_iff_not, and_assoc]

/-- One entry: `id || u16be(len) || key`. -/
def encodeEntry (e : Prod Bytes Bytes) : Bytes := e.1 ++ (u16be e.2.length ++ e.2)

def encodeEntries : List (Prod Bytes Bytes) -> Bytes
  | [] => []
  | e :: es => encodeEntry e ++ encodeEntries es

/-- `count(1) || entries`. -/
def encodeList (es : List (Prod Bytes Bytes)) : Bytes :=
  UInt8.ofNat es.length :: encodeEntries es

/-- Reads `n` entries with `w`-byte ids from the front; returns them and the bytes after them. -/
def decodeEntries (w : Nat) : Nat -> Bytes -> Option (Prod (List (Prod Bytes Bytes)) Bytes)
  | 0, b => some ([], b)
  | n + 1, b =>
    match takeN w b with
    | some (id, rest) =>
      match readU16 rest with
      | some (len, rest') =>
        match takeN len rest' with
        | some (key, rest'') =>
          match decodeEntries w n rest'' with
          | some (es, r) => some ((id, key) :: es, r)
          | none => none
        | none => none
      | none => none
    | none => none

/-- Reads the syntax of a list from the front of a byte string. -/
def decodeListRaw (w : Nat) : Bytes -> Option (Prod (List (Prod Bytes Bytes)) Bytes)
  | [] => none
  | c :: rest => decodeEntries w c.toNat rest

/-- Reads a list from the front of a byte string under a rule; returns it and the bytes after
it, or nothing if it is not a valid list. -/
def decodeList (r : ListRule) (b : Bytes) : Option (Prod (List (Prod Bytes Bytes)) Bytes) :=
  match decodeListRaw r.width b with
  | some (es, t) => if r.entriesOk es then some (es, t) else none
  | none => none

/-- A list the encoding can carry: fewer than 256 entries, ids of the rule's width, keys
shorter than 65536 bytes. -/
def ListSyntax (w : Nat) (es : List (Prod Bytes Bytes)) : Prop :=
  es.length < 256 /\ forall e, e ∈ es -> e.1.length = w /\ e.2.length < 65536

/-- A list the encoding carries and the rule accepts. -/
def ListFits (r : ListRule) (es : List (Prod Bytes Bytes)) : Prop :=
  ListSyntax r.width es /\ r.entriesOk es = true

theorem decodeEntries_encode (w : Nat) (es : List (Prod Bytes Bytes))
    (h : forall e, e ∈ es -> e.1.length = w /\ e.2.length < 65536) (t : Bytes) :
    decodeEntries w es.length (encodeEntries es ++ t) = some (es, t) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e (List.mem_cons_self ..)
    have hes : forall x, x ∈ es -> x.1.length = w /\ x.2.length < 65536 :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, encodeEntries, encodeEntry, List.append_assoc, decodeEntries,
      takeN_append_of_length _ _ _ he.1, readU16_u16be _ he.2, takeN_append, ih hes]

theorem decodeEntries_sound (w n : Nat) (b : Bytes) (es : List (Prod Bytes Bytes)) (r : Bytes)
    (h : decodeEntries w n b = some (es, r)) :
    es.length = n /\ (forall e, e ∈ es -> e.1.length = w /\ e.2.length < 65536) /\
      encodeEntries es ++ r = b := by
  induction n generalizing b es r with
  | zero =>
    simp only [decodeEntries, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [encodeEntries]
  | succ n ih =>
    simp only [decodeEntries] at h
    split at h
    · rename_i id rest hid
      split at h
      · rename_i len rest' hu
        split at h
        · rename_i key rest'' ht
          split at h
          · rename_i es' r' hd
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hidl, hidr⟩ := takeN_sound _ _ _ _ hid
            obtain ⟨hlen, hk⟩ := readU16_lt _ _ _ hu
            obtain ⟨hkl, hkr⟩ := takeN_sound _ _ _ _ ht
            obtain ⟨h1, h2, h3⟩ := ih _ _ _ hd
            refine ⟨by simp [h1], ?_, ?_⟩
            · intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | he
              · exact ⟨hidl, by simp only; omega⟩
              · exact h2 e he
            · simp only [encodeEntries, encodeEntry, hkl, List.append_assoc]
              rw [h3, hkr, hk, hidr]
          · cases h
        · cases h
      · cases h
    · cases h

theorem decodeListRaw_encode (w : Nat) (es : List (Prod Bytes Bytes)) (h : ListSyntax w es)
    (t : Bytes) : decodeListRaw w (encodeList es ++ t) = some (es, t) := by
  have hc : (UInt8.ofNat es.length).toNat = es.length := by
    simp only [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt h.1
  simp only [encodeList, List.cons_append, decodeListRaw, hc]
  exact decodeEntries_encode w es h.2 t

theorem decodeListRaw_sound (w : Nat) (b : Bytes) (es : List (Prod Bytes Bytes)) (r : Bytes)
    (h : decodeListRaw w b = some (es, r)) : ListSyntax w es /\ encodeList es ++ r = b := by
  match b, h with
  | c :: rest, h =>
    simp only [decodeListRaw] at h
    obtain ⟨h1, h2, h3⟩ := decodeEntries_sound _ _ _ _ _ h
    have hc := UInt8.toNat_lt c
    refine ⟨⟨by omega, h2⟩, ?_⟩
    simp only [encodeList, List.cons_append, h3, List.cons.injEq, and_true]
    apply UInt8.toNat.inj
    simp only [UInt8.toNat_ofNat', h1]
    omega

/-- On the encoding of a list the encoding carries, the decoder returns it exactly when the
rule accepts it. -/
theorem decodeList_encode_iff (r : ListRule) (es : List (Prod Bytes Bytes)) (h : ListSyntax r.width es)
    (t : Bytes) :
    decodeList r (encodeList es ++ t) = if r.entriesOk es then some (es, t) else none := by
  simp only [decodeList, decodeListRaw_encode r.width es h t]

/-- A valid list decodes to itself. -/
theorem decodeList_encode (r : ListRule) (es : List (Prod Bytes Bytes)) (h : ListFits r es) (t : Bytes) :
    decodeList r (encodeList es ++ t) = some (es, t) := by
  rw [decodeList_encode_iff r es h.1 t, h.2]
  rfl

/-- What the decoder reads is a valid list, and re-encodes to the bytes it consumed. -/
theorem decodeList_sound (r : ListRule) (b : Bytes) (es : List (Prod Bytes Bytes)) (t : Bytes)
    (h : decodeList r b = some (es, t)) : ListFits r es /\ encodeList es ++ t = b := by
  unfold decodeList at h
  split at h
  · rename_i es' t' hd
    split at h
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := decodeListRaw_sound _ _ _ _ hd
      exact ⟨⟨h1, hok⟩, h2⟩
    · cases h
  · cases h

/-- A decoded list is not empty, its ids are distinct, none is reserved, and every known id's
key has the stated length and encoding. -/
theorem decodeList_valid (r : ListRule) (b : Bytes) (es : List (Prod Bytes Bytes)) (t : Bytes)
    (h : decodeList r b = some (es, t)) :
    es ≠ [] /\ (es.map (·.1)).Nodup /\ forall e, e ∈ es -> Not (e.1 ∈ r.reserved) /\ r.keyOk e = true :=
  (entriesOk_iff r es).mp (decodeList_sound r b es t h).1.2

/-- An encoded empty list is rejected. -/
theorem decodeList_empty (r : ListRule) (t : Bytes) : decodeList r (encodeList [] ++ t) = none := by
  rw [decodeList_encode_iff r [] ⟨by decide, by simp⟩ t]
  rfl

/-- A whole byte string as a list: no trailing bytes. -/
def decodeListExact (r : ListRule) (b : Bytes) : Option (List (Prod Bytes Bytes)) :=
  match decodeList r b with
  | some (es, []) => some es
  | _ => none

theorem decodeListExact_encode (r : ListRule) (es : List (Prod Bytes Bytes)) (h : ListFits r es) :
    decodeListExact r (encodeList es) = some es := by
  have := decodeList_encode r es h []
  simp only [List.append_nil] at this
  simp [decodeListExact, this]

theorem decodeListExact_trailing (r : ListRule) (es : List (Prod Bytes Bytes)) (h : ListFits r es)
    (t : Bytes) (ht : t ≠ []) : decodeListExact r (encodeList es ++ t) = none := by
  simp only [decodeListExact, decodeList_encode r es h t]
  cases t with
  | nil => exact absurd rfl ht
  | cons _ _ => rfl

theorem decodeListExact_sound (r : ListRule) (b : Bytes) (es : List (Prod Bytes Bytes))
    (h : decodeListExact r b = some es) : ListFits r es /\ encodeList es = b := by
  unfold decodeListExact at h
  split at h
  · rename_i es' hd
    cases h
    have := decodeList_sound _ _ _ _ hd
    simpa using this
  · cases h

/-! ## Forms -/

/-- What a reader checks while it decodes under a profile: the commitment's `value`, if the
profile has a commitment, and the rule of each `list` field by its name (fields not named get
`ListRule.plain`). -/
structure Ctx where
  commitValue : Option Bytes
  lists : List (Prod String ListRule)
  deriving DecidableEq, Repr

def Ctx.rule (c : Ctx) (n : String) : ListRule :=
  ((c.lists.find? (·.1 == n)).map (·.2)).getD ListRule.plain

/-- A `bytes` field's bytes: a `commitment` field starts with the commitment's `value`, and a
field with an `encoding` has it. -/
def Ctx.fieldOk (c : Ctx) (f : AddrField) (x : Bytes) : Bool :=
  (f.name != "commitment" || c.commitValue.all (fun v => x.take v.length == v)) &&
  f.encoding.all (fun e => encodingOk e x)

/-- A decoded field: opaque bytes, or a list of `(id, key)` entries. -/
inductive Val where
  | bytes (b : Bytes)
  | list (es : List (Prod Bytes Bytes))
  deriving DecidableEq, Repr

/-- Reads a form's fields from the front of a byte string: the named values of its `bytes` and
`list` fields, in order, and the bytes after them. A `value` field gives no value. -/
def decodeFields (c : Ctx) : List AddrField -> Bytes -> Option (Prod (List (Prod String Val)) Bytes)
  | [], b => some ([], b)
  | f :: fs, b =>
    match f.shape with
    | .value v => if b.take v.length = v then decodeFields c fs (b.drop v.length) else none
    | .bytes n =>
      match takeN n b with
      | some (x, r) =>
        if c.fieldOk f x then
          match decodeFields c fs r with
          | some (vs, r') => some ((f.name, .bytes x) :: vs, r')
          | none => none
        else none
      | none => none
    | .list =>
      match decodeList (c.rule f.name) b with
      | some (es, r) =>
        match decodeFields c fs r with
        | some (vs, r') => some ((f.name, .list es) :: vs, r')
        | none => none
      | none => none

/-- Writes a form's fields: each `value` field's bytes, and the given values for the others,
in order. -/
def encodeFields : List AddrField -> List (Prod String Val) -> Bytes
  | [], _ => []
  | f :: fs, vs =>
    match f.shape, vs with
    | .value v, vs => v ++ encodeFields fs vs
    | .bytes _, (_, .bytes x) :: vs' => x ++ encodeFields fs vs'
    | .list, (_, .list es) :: vs' => encodeList es ++ encodeFields fs vs'
    | _, _ => []

/-- Values that fit a form's fields: one per `bytes` or `list` field, in order, with the
field's name and kind, a `bytes` field's length and checks, and a valid list. -/
def Fits (c : Ctx) : List AddrField -> List (Prod String Val) -> Prop
  | [], vs => vs = []
  | f :: fs, vs =>
    match f.shape with
    | .value _ => Fits c fs vs
    | .bytes n => exists x vs', vs = (f.name, .bytes x) :: vs' /\ x.length = n /\
        c.fieldOk f x = true /\ Fits c fs vs'
    | .list => exists es vs', vs = (f.name, .list es) :: vs' /\ ListFits (c.rule f.name) es /\
        Fits c fs vs'

theorem decodeFields_encode (c : Ctx) (fs : List AddrField) (vs : List (Prod String Val))
    (h : Fits c fs vs) (t : Bytes) :
    decodeFields c fs (encodeFields fs vs ++ t) = some (vs, t) := by
  induction fs generalizing vs with
  | nil =>
    simp only [Fits] at h
    subst h
    rfl
  | cons f fs ih =>
    obtain ⟨name, shape, enc⟩ := f
    cases shape with
    | value v =>
      simp only [Fits] at h
      simp only [encodeFields, decodeFields, List.append_assoc, List.take_left', List.drop_left',
        ite_true, ih vs h]
    | bytes n =>
      simp only [Fits] at h
      obtain ⟨x, vs', rfl, hx, hok, h'⟩ := h
      subst hx
      simp only [encodeFields, decodeFields, List.append_assoc, takeN_append, hok, ite_true,
        ih vs' h']
    | list =>
      simp only [Fits] at h
      obtain ⟨es, vs', rfl, hes, h'⟩ := h
      simp only [encodeFields, decodeFields, List.append_assoc, decodeList_encode _ es hes,
        ih vs' h']

theorem decodeFields_sound (c : Ctx) (fs : List AddrField) (b : Bytes) (vs : List (Prod String Val))
    (r : Bytes) (h : decodeFields c fs b = some (vs, r)) :
    Fits c fs vs /\ encodeFields fs vs ++ r = b := by
  induction fs generalizing b vs r with
  | nil =>
    simp only [decodeFields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    obtain ⟨name, shape, enc⟩ := f
    cases shape with
    | value v =>
      simp only [decodeFields] at h
      split at h
      · rename_i hv
        obtain ⟨h1, h2⟩ := ih _ _ _ h
        refine ⟨h1, ?_⟩
        simp only [encodeFields, List.append_assoc, h2]
        have := List.take_append_drop v.length b
        rw [hv] at this
        exact this
      · cases h
    | bytes n =>
      simp only [decodeFields] at h
      split at h
      · rename_i x r0 ht
        split at h
        · rename_i hok
          split at h
          · rename_i vs' r' hd
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨h1, h2⟩ := ih _ _ _ hd
            obtain ⟨hl, hx⟩ := takeN_sound _ _ _ _ ht
            refine ⟨⟨x, vs', rfl, hl, hok, h1⟩, ?_⟩
            simp only [encodeFields, List.append_assoc, h2, hx]
          · cases h
        · cases h
      · cases h
    | list =>
      simp only [decodeFields] at h
      split at h
      · rename_i es r0 hl
        split at h
        · rename_i vs' r' hd
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h1, h2⟩ := ih _ _ _ hd
          obtain ⟨hf, he⟩ := decodeList_sound _ _ _ _ hl
          refine ⟨⟨es, vs', rfl, hf, h1⟩, ?_⟩
          simp only [encodeFields, List.append_assoc, h2, he]
        · cases h
      · cases h

/-- The values of a byte string under a form, if it fits: the fields consume all of it. -/
def decodeForm (c : Ctx) (fs : List AddrField) (b : Bytes) : Option (List (Prod String Val)) :=
  match decodeFields c fs b with
  | some (vs, []) => some vs
  | _ => none

theorem decodeForm_encode (c : Ctx) (fs : List AddrField) (vs : List (Prod String Val))
    (h : Fits c fs vs) : decodeForm c fs (encodeFields fs vs) = some vs := by
  have := decodeFields_encode c fs vs h []
  simp only [List.append_nil] at this
  simp [decodeForm, this]

/-- A form rejects trailing bytes. -/
theorem decodeForm_trailing (c : Ctx) (fs : List AddrField) (vs : List (Prod String Val))
    (h : Fits c fs vs) (t : Bytes) (ht : t ≠ []) : decodeForm c fs (encodeFields fs vs ++ t) = none := by
  simp only [decodeForm, decodeFields_encode c fs vs h t]
  cases t with
  | nil => exact absurd rfl ht
  | cons _ _ => rfl

theorem decodeForm_sound (c : Ctx) (fs : List AddrField) (b : Bytes) (vs : List (Prod String Val))
    (h : decodeForm c fs b = some vs) : Fits c fs vs /\ encodeFields fs vs = b := by
  unfold decodeForm at h
  split at h
  · rename_i vs' hd
    cases h
    have := decodeFields_sound _ _ _ _ _ hd
    simpa using this
  · cases h

/-! ## Leading values and the decoder (rule 3.2) -/

/-- The fixed bytes a form starts with: its first field's `value`, or the commitment's `value`
when its first field is a `commitment` field and the profile has a commitment (`cv`). -/
def Form.lead (cv : Option Bytes) (f : Form) : Option Bytes :=
  match f.fields with
  | ⟨_, .value v, _⟩ :: _ => some v
  | ⟨n, .bytes _, _⟩ :: _ => if n = "commitment" then cv else none
  | _ => none

/-- The bytes start with the form's leading value. -/
def leadMatches (cv : Option Bytes) (f : Form) (b : Bytes) : Bool :=
  match f.lead cv with
  | some v => b.take v.length == v
  | none => false

/-- The form a reader decodes under: with one form, that form; with more, the first whose
leading value the bytes start with. It decodes under that form only. -/
def decodeAddress (c : Ctx) (forms : List Form) (b : Bytes) :
    Option (Prod Form (List (Prod String Val))) :=
  match forms.find? (fun f => forms.length == 1 || leadMatches c.commitValue f b) with
  | none => none
  | some f => (decodeForm c f.fields b).map (fun vs => (f, vs))

theorem decodeAddress_sound (c : Ctx) (forms : List Form) (b : Bytes) (f : Form)
    (vs : List (Prod String Val)) (h : decodeAddress c forms b = some (f, vs)) :
    f ∈ forms /\ decodeForm c f.fields b = some vs := by
  unfold decodeAddress at h
  split at h
  · cases h
  · rename_i g hg
    rw [Option.map_eq_some_iff] at h
    obtain ⟨vs', hd, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨List.mem_of_find?_eq_some hg, hd⟩

/-- The decoder does not try a second form: with more than one form, if the first form whose
leading value the bytes start with does not fit, the bytes are rejected. -/
theorem decodeAddress_no_next (c : Ctx) (forms : List Form) (b : Bytes) (f : Form)
    (hn : forms.length ≠ 1)
    (hf : forms.find? (fun g => leadMatches c.commitValue g b) = some f)
    (hd : decodeForm c f.fields b = none) : decodeAddress c forms b = none := by
  have hp : (fun g => forms.length == 1 || leadMatches c.commitValue g b) =
      (fun g => leadMatches c.commitValue g b) := by
    funext g
    simp [hn]
  simp [decodeAddress, hp, hf, hd]

/-- Neither byte string is a prefix of the other. -/
def Incomparable (u v : Bytes) : Prop := v.take u.length ≠ u /\ u.take v.length ≠ v

/-- Two prefixes of one byte string are not incomparable. -/
theorem prefixes_not_incomparable (b u v : Bytes) (hu : b.take u.length = u)
    (hv : b.take v.length = v) : Not (Incomparable u v) := by
  intro ⟨h1, h2⟩
  rcases Nat.le_total u.length v.length with hle | hle
  · exact h1 (take_prefixes b u v hu hv hle)
  · exact h2 (take_prefixes b v u hv hu hle)

/-- An address's forms are separated: there is one form, or every form starts with a fixed
value and every two forms start with values neither of which is a prefix of the other. -/
def Separated (cv : Option Bytes) (forms : List Form) : Prop :=
  forms.length <= 1 \/
  ((forall f, f ∈ forms -> (f.lead cv).isSome = true) /\
   forall f g, f ∈ forms -> g ∈ forms -> f ≠ g ->
     exists u v, f.lead cv = some u /\ g.lead cv = some v /\ Incomparable u v)

/-- Bytes that fit a form start with its leading value. -/
theorem lead_of_fits (c : Ctx) (f : Form) (b : Bytes) (u : Bytes) (hl : f.lead c.commitValue = some u)
    (vs : List (Prod String Val)) (h : decodeForm c f.fields b = some vs) : b.take u.length = u := by
  obtain ⟨name, fields⟩ := f
  obtain ⟨hfit, he⟩ := decodeForm_sound _ _ _ _ h
  match fields, hl, hfit, he with
  | ⟨n, .value v, enc⟩ :: fs, hl, _, he =>
    simp only [Form.lead, Option.some.injEq] at hl
    subst hl
    rw [← he]
    simp [encodeFields, List.take_left']
  | ⟨n, .bytes m, enc⟩ :: fs, hl, hfit, he =>
    simp only [Form.lead] at hl
    split at hl
    · rename_i hn
      subst hn
      simp only [Fits] at hfit
      obtain ⟨x, vs', rfl, _, hok, _⟩ := hfit
      simp only [Ctx.fieldOk, hl, bne_self_eq_false, Bool.false_or, Option.all_some,
        Bool.and_eq_true, beq_iff_eq] at hok
      rw [← he]
      exact take_append_prefix x _ u hok.1
    · cases hl

/-- Two members of a list of at most one element are equal. -/
theorem mem_short (l : List Form) (h : l.length <= 1) (f g : Form) (hf : f ∈ l) (hg : g ∈ l) :
    f = g := by
  match l, h, hf, hg with
  | [_], _, hf, hg =>
    simp only [List.mem_singleton] at hf hg
    rw [hf, hg]

theorem at_most_one_fits (c : Ctx) (forms : List Form) (hs : Separated c.commitValue forms) (f g : Form)
    (hf : f ∈ forms) (hg : g ∈ forms) (b : Bytes) (vf vg : List (Prod String Val))
    (hbf : decodeForm c f.fields b = some vf) (hbg : decodeForm c g.fields b = some vg) : f = g := by
  rcases hs with hl | ⟨_, hs⟩
  · exact mem_short forms hl f g hf hg
  · apply Classical.byContradiction
    intro hne
    obtain ⟨u, v, hu, hv, hi⟩ := hs f g hf hg hne
    exact prefixes_not_incomparable b u v (lead_of_fits c f b u hu vf hbf)
      (lead_of_fits c g b v hv vg hbg) hi

/-- With separated forms, at most one form's leading value matches a byte string. -/
theorem lead_match_unique (cv : Option Bytes) (forms : List Form) (hs : Separated cv forms)
    (f g : Form) (hf : f ∈ forms) (hg : g ∈ forms) (b : Bytes)
    (hbf : leadMatches cv f b = true) (hbg : leadMatches cv g b = true) : f = g := by
  rcases hs with hl | ⟨_, hs⟩
  · exact mem_short forms hl f g hf hg
  · apply Classical.byContradiction
    intro hne
    obtain ⟨u, v, hu, hv, hi⟩ := hs f g hf hg hne
    simp only [leadMatches, hu, beq_iff_eq] at hbf
    simp only [leadMatches, hv, beq_iff_eq] at hbg
    exact prefixes_not_incomparable b u v hbf hbg hi

/-- With separated forms, the decoder returns a form and values if and only if the form is the
address's and the bytes fit it. -/
theorem decodeAddress_iff (c : Ctx) (forms : List Form) (hs : Separated c.commitValue forms)
    (b : Bytes) (f : Form) (vs : List (Prod String Val)) :
    decodeAddress c forms b = some (f, vs) <-> f ∈ forms /\ decodeForm c f.fields b = some vs := by
  constructor
  · exact decodeAddress_sound c forms b f vs
  · intro ⟨hf, hd⟩
    let pr := fun g => forms.length == 1 || leadMatches c.commitValue g b
    have hpf : pr f = true := by
      rcases hs with hl | ⟨hall, _⟩
      · have : forms.length = 1 := by
          cases forms with
          | nil => cases hf
          | cons _ _ => simp only [List.length_cons] at hl ⊢; omega
        simp [pr, this]
      · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hall f hf)
        have := lead_of_fits c f b u hu vs hd
        simp [pr, leadMatches, hu, this]
    cases hfind : forms.find? pr with
    | none =>
      rw [List.find?_eq_none] at hfind
      exact absurd hpf (by simpa using hfind f hf)
    | some g =>
      have hg := List.mem_of_find?_eq_some hfind
      have hpg : pr g = true := List.find?_some hfind
      have hgf : g = f := by
        rcases hs with hl | hs'
        · exact mem_short forms hl g f hg hf
        · by_cases h1 : forms.length = 1
          · have hl : forms.length <= 1 := by omega
            exact mem_short forms hl g f hg hf
          · have hne : (forms.length == 1) = false := by simp [h1]
            simp only [pr, hne, Bool.false_or] at hpf hpg
            exact lead_match_unique c.commitValue forms (Or.inr hs') g f hg hf b hpg hpf
      subst hgf
      unfold decodeAddress
      rw [hfind]
      simp [hd]

theorem decodeAddress_none_iff (c : Ctx) (forms : List Form) (hs : Separated c.commitValue forms)
    (b : Bytes) :
    decodeAddress c forms b = none <-> forall f, f ∈ forms -> decodeForm c f.fields b = none := by
  constructor
  · intro h f hf
    cases hd : decodeForm c f.fields b with
    | none => rfl
    | some vs =>
      have := (decodeAddress_iff c forms hs b f vs).mpr ⟨hf, hd⟩
      rw [h] at this
      cases this
  · intro h
    cases hd : decodeAddress c forms b with
    | none => rfl
    | some p =>
      obtain ⟨f, vs⟩ := p
      obtain ⟨hf, hfd⟩ := decodeAddress_sound c forms b f vs hd
      rw [h f hf] at hfd
      cases hfd

theorem separated_perm (cv : Option Bytes) (forms forms' : List Form) (hp : forms.Perm forms')
    (hs : Separated cv forms) : Separated cv forms' := by
  rcases hs with hl | ⟨hall, hs⟩
  · left
    rw [← hp.length_eq]
    exact hl
  · right
    refine ⟨fun f hf => hall f (hp.mem_iff.mpr hf), ?_⟩
    intro f g hf hg hne
    exact hs f g (hp.mem_iff.mpr hf) (hp.mem_iff.mpr hg) hne

/-- With separated forms, the result does not depend on the forms' order. -/
theorem decodeAddress_perm (c : Ctx) (forms forms' : List Form) (hp : forms.Perm forms')
    (hs : Separated c.commitValue forms) (b : Bytes) :
    decodeAddress c forms b = decodeAddress c forms' b := by
  have hs' := separated_perm c.commitValue forms forms' hp hs
  cases h : decodeAddress c forms b with
  | none =>
    rw [decodeAddress_none_iff c forms hs] at h
    symm
    rw [decodeAddress_none_iff c forms' hs']
    intro f hf
    exact h f (hp.mem_iff.mpr hf)
  | some p =>
    obtain ⟨f, vs⟩ := p
    obtain ⟨hf, hd⟩ := (decodeAddress_iff c forms hs b f vs).mp h
    exact ((decodeAddress_iff c forms' hs' b f vs).mpr ⟨hp.mem_iff.mp hf, hd⟩).symm

/-- Two one-byte values that differ are incomparable. -/
theorem incomparable_single (x y : UInt8) (h : x ≠ y) : Incomparable [x] [y] := by
  simp [Incomparable, h, Ne.symm h]

/-! ## Rule 3.2's separation, as a check -/

def incomparableB (u v : Bytes) : Bool := !(v.take u.length == u) && !(u.take v.length == v)

theorem incomparableB_sound (u v : Bytes) (h : incomparableB u v = true) : Incomparable u v := by
  simp only [incomparableB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    beq_eq_false_iff_ne] at h
  exact h

/-- Every two forms at different places start with incomparable fixed values. -/
def pairsSeparatedB (cv : Option Bytes) : List Form -> Bool
  | [] => true
  | f :: fs =>
    fs.all (fun g => match f.lead cv, g.lead cv with
      | some u, some v => incomparableB u v
      | _, _ => false) && pairsSeparatedB cv fs

/-- One form, or every form starts with a fixed value and every two are incomparable. -/
def separatedB (cv : Option Bytes) (forms : List Form) : Bool :=
  decide (forms.length <= 1) || (forms.all (fun f => (f.lead cv).isSome) && pairsSeparatedB cv forms)

theorem pairsSeparatedB_sound (cv : Option Bytes) (forms : List Form) (h : pairsSeparatedB cv forms = true) :
    forall f g, f ∈ forms -> g ∈ forms -> f ≠ g ->
      exists u v, f.lead cv = some u /\ g.lead cv = some v /\ Incomparable u v := by
  induction forms with
  | nil => intro f _ hf; cases hf
  | cons f fs ih =>
    simp only [pairsSeparatedB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hall, hrest⟩ := h
    have pair : forall g, g ∈ fs ->
        exists u v, f.lead cv = some u /\ g.lead cv = some v /\ Incomparable u v := by
      intro g hg
      have := hall g hg
      split at this
      · rename_i u v hu hv
        exact ⟨u, v, hu, hv, incomparableB_sound u v this⟩
      · cases this
    intro a c ha hc hne
    simp only [List.mem_cons] at ha hc
    rcases ha with rfl | ha <;> rcases hc with rfl | hc
    · exact absurd rfl hne
    · exact pair c hc
    · obtain ⟨u, v, hu, hv, h1, h2⟩ := pair a ha
      exact ⟨v, u, hv, hu, h2, h1⟩
    · exact ih hrest a c ha hc hne

theorem separatedB_sound (cv : Option Bytes) (forms : List Form) (h : separatedB cv forms = true) :
    Separated cv forms := by
  simp only [separatedB, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨hall, hp⟩
  · exact Or.inl h
  · exact Or.inr ⟨hall, pairsSeparatedB_sound cv forms hp⟩

/-! ## Examples on concrete forms -/

/-- Distinct values are not enough: `0x01` and `0x0102` differ, and the bytes `0x0102` fit
both a form `0x01 || 1 byte` and a form `0x0102`. -/
theorem distinct_values_not_enough :
    (decodeForm ⟨none, []⟩ [⟨"version", .value [1], none⟩, ⟨"x", .bytes 1, none⟩] [1, 2]).isSome = true /\
    (decodeForm ⟨none, []⟩ [⟨"version", .value [1, 2], none⟩] [1, 2]).isSome = true := by
  decide

end Descriptor
