/-
Descriptor/Forms.lean -- the address forms and the list encoding (draft Section 3).

A form's fields are read in order: a `value` field must equal its fixed bytes, a `bytes` field
takes its number of bytes, and a `list` field is the suites draft's Section 4 encoding
`count(1) || count x (id(1) || u16be(len) || key)`. A byte string fits a form if the fields
consume all of it. A reader decodes a receiver's bytes under the first form, in the profile's
order, that they fit (rule 3.2).

Proved here:
  * the list decodes what it encodes, and its decoding re-encodes to the bytes it read
    (`decodeList_encode`, `decodeList_sound`); a whole byte string with trailing bytes is
    rejected (`decodeListExact_encode`, `decodeListExact_trailing`);
  * every form does the same (`decodeForm_encode`, `decodeForm_sound`,
    `decodeForm_trailing`);
  * if every two forms of a profile start with `value` fields neither of which is a prefix of
    the other, at most one form fits a byte string (`at_most_one_fits`), the first form that
    fits is the only one (`decodeAddress_iff`), and so the result does not depend on the forms'
    order (`decodeAddress_perm`). One-byte values that differ meet the hypothesis
    (`incomparable_single`). Distinct values alone do not (`distinct_values_not_enough`).
-/
import Descriptor.Types

namespace Descriptor

/-! ## The list -/

/-- One entry: `id(1) || u16be(len) || key`. -/
def encodeEntry (e : Prod UInt8 Bytes) : Bytes := e.1 :: (u16be e.2.length ++ e.2)

def encodeEntries : List (Prod UInt8 Bytes) -> Bytes
  | [] => []
  | e :: es => encodeEntry e ++ encodeEntries es

/-- `count(1) || entries`. -/
def encodeList (es : List (Prod UInt8 Bytes)) : Bytes :=
  UInt8.ofNat es.length :: encodeEntries es

/-- Reads `n` entries from the front; returns them and the bytes after them. -/
def decodeEntries : Nat -> Bytes -> Option (Prod (List (Prod UInt8 Bytes)) Bytes)
  | 0, b => some ([], b)
  | n + 1, id :: rest =>
    match readU16 rest with
    | some (len, rest') =>
      match takeN len rest' with
      | some (key, rest'') =>
        match decodeEntries n rest'' with
        | some (es, r) => some ((id, key) :: es, r)
        | none => none
      | none => none
    | none => none
  | _ + 1, [] => none

/-- Reads a list from the front of a byte string; returns it and the bytes after it. -/
def decodeList : Bytes -> Option (Prod (List (Prod UInt8 Bytes)) Bytes)
  | [] => none
  | c :: rest => decodeEntries c.toNat rest

/-- A list the encoding can carry: fewer than 256 entries, each key shorter than 65536 bytes. -/
def ListFits (es : List (Prod UInt8 Bytes)) : Prop :=
  es.length < 256 /\ forall e, e ∈ es -> e.2.length < 65536

theorem decodeEntries_encode (es : List (Prod UInt8 Bytes))
    (h : forall e, e ∈ es -> e.2.length < 65536) (t : Bytes) :
    decodeEntries es.length (encodeEntries es ++ t) = some (es, t) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e (List.mem_cons_self ..)
    have hes : forall x, x ∈ es -> x.2.length < 65536 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, encodeEntries, encodeEntry, List.cons_append, List.append_assoc,
      decodeEntries, readU16_u16be _ he, takeN_append, ih hes]

theorem decodeEntries_sound (n : Nat) (b : Bytes) (es : List (Prod UInt8 Bytes)) (r : Bytes)
    (h : decodeEntries n b = some (es, r)) :
    es.length = n /\ (forall e, e ∈ es -> e.2.length < 65536) /\ encodeEntries es ++ r = b := by
  induction n generalizing b es r with
  | zero =>
    simp only [decodeEntries, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [encodeEntries]
  | succ n ih =>
    match b, h with
    | id :: rest, h =>
      simp only [decodeEntries] at h
      split at h
      · rename_i len rest' hu
        split at h
        · rename_i key rest'' ht
          split at h
          · rename_i es' r' hd
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hlen, hk⟩ := readU16_lt _ _ _ hu
            obtain ⟨hkl, hkr⟩ := takeN_sound _ _ _ _ ht
            obtain ⟨h1, h2, h3⟩ := ih _ _ _ hd
            refine ⟨by simp [h1], ?_, ?_⟩
            · intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | he
              · simp only; omega
              · exact h2 e he
            · simp only [encodeEntries, encodeEntry, hkl, List.cons_append, List.append_assoc,
                List.cons.injEq, true_and]
              rw [h3, hkr, hk]
          · cases h
        · cases h
      · cases h

theorem decodeList_encode (es : List (Prod UInt8 Bytes)) (h : ListFits es) (t : Bytes) :
    decodeList (encodeList es ++ t) = some (es, t) := by
  have hc : (UInt8.ofNat es.length).toNat = es.length := by
    simp only [UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt h.1
  simp only [encodeList, List.cons_append, decodeList, hc]
  exact decodeEntries_encode es h.2 t

theorem decodeList_sound (b : Bytes) (es : List (Prod UInt8 Bytes)) (r : Bytes)
    (h : decodeList b = some (es, r)) : ListFits es /\ encodeList es ++ r = b := by
  match b, h with
  | c :: rest, h =>
    simp only [decodeList] at h
    obtain ⟨h1, h2, h3⟩ := decodeEntries_sound _ _ _ _ h
    have hc := UInt8.toNat_lt c
    refine ⟨⟨by omega, h2⟩, ?_⟩
    simp only [encodeList, List.cons_append, h3, List.cons.injEq, and_true]
    apply UInt8.toNat.inj
    simp only [UInt8.toNat_ofNat', h1]
    omega

/-- A whole byte string as a list: no trailing bytes. -/
def decodeListExact (b : Bytes) : Option (List (Prod UInt8 Bytes)) :=
  match decodeList b with
  | some (es, []) => some es
  | _ => none

theorem decodeListExact_encode (es : List (Prod UInt8 Bytes)) (h : ListFits es) :
    decodeListExact (encodeList es) = some es := by
  have := decodeList_encode es h []
  simp only [List.append_nil] at this
  simp [decodeListExact, this]

theorem decodeListExact_trailing (es : List (Prod UInt8 Bytes)) (h : ListFits es) (t : Bytes)
    (ht : t ≠ []) : decodeListExact (encodeList es ++ t) = none := by
  simp only [decodeListExact, decodeList_encode es h t]
  cases t with
  | nil => exact absurd rfl ht
  | cons _ _ => rfl

theorem decodeListExact_sound (b : Bytes) (es : List (Prod UInt8 Bytes))
    (h : decodeListExact b = some es) : ListFits es /\ encodeList es = b := by
  unfold decodeListExact at h
  split at h
  · rename_i es' hd
    cases h
    have := decodeList_sound _ _ _ hd
    simpa using this
  · cases h

/-! ## Forms -/

/-- A decoded field: opaque bytes, or a list of `(id, key)` entries. -/
inductive Val where
  | bytes (b : Bytes)
  | list (es : List (Prod UInt8 Bytes))
  deriving DecidableEq, Repr

/-- Reads a form's fields from the front of a byte string: the named values of its `bytes` and
`list` fields, in order, and the bytes after them. A `value` field gives no value. -/
def decodeFields : List AddrField -> Bytes -> Option (Prod (List (Prod String Val)) Bytes)
  | [], b => some ([], b)
  | f :: fs, b =>
    match f.shape with
    | .value v => if b.take v.length = v then decodeFields fs (b.drop v.length) else none
    | .bytes n =>
      match takeN n b with
      | some (x, r) =>
        match decodeFields fs r with
        | some (vs, r') => some ((f.name, .bytes x) :: vs, r')
        | none => none
      | none => none
    | .list =>
      match decodeList b with
      | some (es, r) =>
        match decodeFields fs r with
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
field's name and kind, a `bytes` field's length, and a list the encoding can carry. -/
def Fits : List AddrField -> List (Prod String Val) -> Prop
  | [], vs => vs = []
  | f :: fs, vs =>
    match f.shape with
    | .value _ => Fits fs vs
    | .bytes n => exists x vs', vs = (f.name, .bytes x) :: vs' /\ x.length = n /\ Fits fs vs'
    | .list => exists es vs', vs = (f.name, .list es) :: vs' /\ ListFits es /\ Fits fs vs'

theorem decodeFields_encode (fs : List AddrField) (vs : List (Prod String Val))
    (h : Fits fs vs) (t : Bytes) :
    decodeFields fs (encodeFields fs vs ++ t) = some (vs, t) := by
  induction fs generalizing vs with
  | nil =>
    simp only [Fits] at h
    subst h
    rfl
  | cons f fs ih =>
    obtain ⟨name, shape⟩ := f
    cases shape with
    | value v =>
      simp only [Fits] at h
      simp only [encodeFields, decodeFields, List.append_assoc, List.take_left', List.drop_left',
        ite_true, ih vs h]
    | bytes n =>
      simp only [Fits] at h
      obtain ⟨x, vs', rfl, hx, h'⟩ := h
      subst hx
      simp only [encodeFields, decodeFields, List.append_assoc, takeN_append, ih vs' h']
    | list =>
      simp only [Fits] at h
      obtain ⟨es, vs', rfl, hes, h'⟩ := h
      simp only [encodeFields, decodeFields, List.append_assoc, decodeList_encode es hes,
        ih vs' h']

theorem decodeFields_sound (fs : List AddrField) (b : Bytes) (vs : List (Prod String Val))
    (r : Bytes) (h : decodeFields fs b = some (vs, r)) :
    Fits fs vs /\ encodeFields fs vs ++ r = b := by
  induction fs generalizing b vs r with
  | nil =>
    simp only [decodeFields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons f fs ih =>
    obtain ⟨name, shape⟩ := f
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
        · rename_i vs' r' hd
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h1, h2⟩ := ih _ _ _ hd
          obtain ⟨hl, hx⟩ := takeN_sound _ _ _ _ ht
          refine ⟨⟨x, vs', rfl, hl, h1⟩, ?_⟩
          simp only [encodeFields, List.append_assoc, h2, hx]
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
          obtain ⟨hf, he⟩ := decodeList_sound _ _ _ hl
          refine ⟨⟨es, vs', rfl, hf, h1⟩, ?_⟩
          simp only [encodeFields, List.append_assoc, h2, he]
        · cases h
      · cases h

/-- The values of a byte string under a form, if it fits: the fields consume all of it. -/
def decodeForm (fs : List AddrField) (b : Bytes) : Option (List (Prod String Val)) :=
  match decodeFields fs b with
  | some (vs, []) => some vs
  | _ => none

theorem decodeForm_encode (fs : List AddrField) (vs : List (Prod String Val)) (h : Fits fs vs) :
    decodeForm fs (encodeFields fs vs) = some vs := by
  have := decodeFields_encode fs vs h []
  simp only [List.append_nil] at this
  simp [decodeForm, this]

/-- A form rejects trailing bytes. -/
theorem decodeForm_trailing (fs : List AddrField) (vs : List (Prod String Val)) (h : Fits fs vs)
    (t : Bytes) (ht : t ≠ []) : decodeForm fs (encodeFields fs vs ++ t) = none := by
  simp only [decodeForm, decodeFields_encode fs vs h t]
  cases t with
  | nil => exact absurd rfl ht
  | cons _ _ => rfl

theorem decodeForm_sound (fs : List AddrField) (b : Bytes) (vs : List (Prod String Val))
    (h : decodeForm fs b = some vs) : Fits fs vs /\ encodeFields fs vs = b := by
  unfold decodeForm at h
  split at h
  · rename_i vs' hd
    cases h
    have := decodeFields_sound _ _ _ _ hd
    simpa using this
  · cases h

/-! ## The first form that fits (rule 3.2) -/

/-- The first form, in the profile's order, that the bytes fit, and their values under it. -/
def decodeAddress (forms : List Form) (b : Bytes) : Option (Prod Form (List (Prod String Val))) :=
  forms.findSome? (fun f => (decodeForm f.fields b).map (fun vs => (f, vs)))

theorem decodeAddress_sound (forms : List Form) (b : Bytes) (f : Form)
    (vs : List (Prod String Val)) (h : decodeAddress forms b = some (f, vs)) :
    f ∈ forms /\ decodeForm f.fields b = some vs := by
  obtain ⟨g, hg, hgv⟩ := List.exists_of_findSome?_eq_some h
  rw [Option.map_eq_some_iff] at hgv
  obtain ⟨vs', hd, he⟩ := hgv
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨hg, hd⟩

theorem decodeAddress_none_iff (forms : List Form) (b : Bytes) :
    decodeAddress forms b = none <-> forall f, f ∈ forms -> decodeForm f.fields b = none := by
  unfold decodeAddress
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro h f hf
    have := h f hf
    cases hd : decodeForm f.fields b with
    | none => rfl
    | some _ => simp [hd] at this
  · intro h f hf
    simp [h f hf]

/-- The fixed bytes a form starts with, if its first field is a `value` field. -/
def Form.lead (f : Form) : Option Bytes :=
  match f.fields with
  | ⟨_, .value v⟩ :: _ => some v
  | _ => none

/-- Neither byte string is a prefix of the other. -/
def Incomparable (u v : Bytes) : Prop := v.take u.length ≠ u /\ u.take v.length ≠ v

/-- Every two forms of the list start with fixed values neither of which is a prefix of the
other: the hypothesis behind rule 3.2's advice that a profile start its forms with distinct
fixed values. -/
def Separated (forms : List Form) : Prop :=
  forall f g, f ∈ forms -> g ∈ forms -> f ≠ g ->
    exists u v, f.lead = some u /\ g.lead = some v /\ Incomparable u v

/-- Bytes that fit a form start with its leading value. -/
theorem lead_of_fits (f : Form) (b : Bytes) (u : Bytes) (hl : f.lead = some u)
    (vs : List (Prod String Val)) (h : decodeForm f.fields b = some vs) : b.take u.length = u := by
  obtain ⟨name, fields⟩ := f
  match fields, hl with
  | ⟨n, .value v⟩ :: fs, hl =>
    simp only [Form.lead, Option.some.injEq] at hl
    subst hl
    obtain ⟨_, he⟩ := decodeForm_sound _ _ _ h
    rw [← he]
    simp [encodeFields, List.take_left']

theorem at_most_one_fits (forms : List Form) (hs : Separated forms) (f g : Form) (hf : f ∈ forms)
    (hg : g ∈ forms) (b : Bytes) (vf vg : List (Prod String Val))
    (hbf : decodeForm f.fields b = some vf) (hbg : decodeForm g.fields b = some vg) : f = g := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨u, v, hu, hv, h1, h2⟩ := hs f g hf hg hne
  have bu := lead_of_fits f b u hu vf hbf
  have bv := lead_of_fits g b v hv vg hbg
  rcases Nat.le_total u.length v.length with hle | hle
  · apply h1
    rw [← bv, List.take_take, Nat.min_eq_left hle, bu]
  · apply h2
    rw [← bu, List.take_take, Nat.min_eq_left hle, bv]

/-- With separated forms, the first form that fits is the only one that fits. -/
theorem decodeAddress_iff (forms : List Form) (hs : Separated forms) (b : Bytes) (f : Form)
    (vs : List (Prod String Val)) :
    decodeAddress forms b = some (f, vs) <-> f ∈ forms /\ decodeForm f.fields b = some vs := by
  constructor
  · exact decodeAddress_sound forms b f vs
  · intro ⟨hf, hd⟩
    cases h : decodeAddress forms b with
    | none =>
      rw [decodeAddress_none_iff] at h
      rw [h f hf] at hd
      cases hd
    | some p =>
      obtain ⟨g, ws⟩ := p
      obtain ⟨hg, hgd⟩ := decodeAddress_sound forms b g ws h
      have := at_most_one_fits forms hs g f hg hf b ws vs hgd hd
      subst this
      rw [hgd] at hd
      cases hd
      rfl

theorem separated_perm (forms forms' : List Form) (hp : forms.Perm forms')
    (hs : Separated forms) : Separated forms' := by
  intro f g hf hg hne
  exact hs f g (hp.mem_iff.mpr hf) (hp.mem_iff.mpr hg) hne

/-- "The first form that fits" does not depend on the forms' order when they are separated. -/
theorem decodeAddress_perm (forms forms' : List Form) (hp : forms.Perm forms')
    (hs : Separated forms) (b : Bytes) : decodeAddress forms b = decodeAddress forms' b := by
  have hs' := separated_perm forms forms' hp hs
  cases h : decodeAddress forms b with
  | none =>
    rw [decodeAddress_none_iff] at h
    symm
    rw [decodeAddress_none_iff]
    intro f hf
    exact h f (hp.mem_iff.mpr hf)
  | some p =>
    obtain ⟨f, vs⟩ := p
    obtain ⟨hf, hd⟩ := (decodeAddress_iff forms hs b f vs).mp h
    exact ((decodeAddress_iff forms' hs' b f vs).mpr ⟨hp.mem_iff.mp hf, hd⟩).symm

/-- Two one-byte values that differ are incomparable. -/
theorem incomparable_single (x y : UInt8) (h : x ≠ y) : Incomparable [x] [y] := by
  simp [Incomparable, h, Ne.symm h]

/-! ## Rule 3.2's advice, as a check -/

def incomparableB (u v : Bytes) : Bool := !(v.take u.length == u) && !(u.take v.length == v)

theorem incomparableB_sound (u v : Bytes) (h : incomparableB u v = true) : Incomparable u v := by
  simp only [incomparableB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    beq_eq_false_iff_ne] at h
  exact h

/-- Every two forms at different places start with incomparable fixed values. -/
def separatedB : List Form -> Bool
  | [] => true
  | f :: fs =>
    fs.all (fun g => match f.lead, g.lead with
      | some u, some v => incomparableB u v
      | _, _ => false) && separatedB fs

theorem separatedB_sound (forms : List Form) (h : separatedB forms = true) : Separated forms := by
  induction forms with
  | nil => intro f _ hf; cases hf
  | cons f fs ih =>
    simp only [separatedB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hall, hrest⟩ := h
    have pair : forall g, g ∈ fs -> exists u v, f.lead = some u /\ g.lead = some v /\ Incomparable u v := by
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

/-! ## Examples on concrete forms -/

/-- Distinct values are not enough: `0x01` and `0x0102` differ, and the bytes `0x0102` fit
both a form `0x01 || 1 byte` and a form `0x0102`. -/
theorem distinct_values_not_enough :
    (decodeForm [⟨"version", .value [1]⟩, ⟨"x", .bytes 1⟩] [1, 2]).isSome = true /\
    (decodeForm [⟨"version", .value [1, 2]⟩] [1, 2]).isSome = true := by
  decide

end Descriptor
