/-
Descriptor/Envelope.lean -- the envelope (rule A4, and the agility part's first field).

An envelope is the bytes the sender produces: the profile's fields in order, each of a fixed
length, of a ciphertext length `ct`, or `rest`. A field of length `ct` with a `component` is that
component's ciphertext; without one, it is the ciphertext of the KEM whose key the receiver
lists. With more than one notification part, each part carries its own fields, `split` applies
to the fields and bytes of one part (`Profile.fieldsIn`), and `readParts` splits each part's
bytes in the notification's order. A `rest` field takes the bytes that remain in its part; it is
at least `min` bytes long (0 without `min`), or empty with `allow_empty` (`restOk`).

Proved here:
  * an envelope splits into the profile's fields and joins back to the same bytes
    (`split_sound`), and fields of the right lengths, with a rest that meets its `min` and
    `allow_empty`, join to bytes that split back into them (`split_join`); a split's rest meets
    them (`split_rest`), so a rest shorter than `min`, and an empty rest with a positive `min`
    and without `allow_empty`, are rejected (`restOk_short`, `restOk_empty`), while without
    `min` any rest passes (`restOk_no_min`);
  * under the agility part's `rule41` the first field is the suite id, `suite_id_bytes` long
    (`split_first_suite_id`), and with the ciphertext as one field `kem_ct`, that field has
    length `ct` (`split_kem_ct`);
  * reading an envelope under the agility part takes the suite from its first bytes and splits
    with that suite's `ct`, so `kem_ct` has the chosen suite's ciphertext length
    (`readEnvelope_sound`); an envelope a sender writes for a listed suite reads back as that
    suite and its fields (`readEnvelope_join`, which needs `rule42`'s distinct ids); an envelope
    whose suite id the profile does not list is skipped (`readEnvelope_unknown`);
  * with one part, reading the envelope from its parts is splitting its bytes (`readParts_one`).
-/
import Descriptor.Rules

namespace Descriptor

/-- A field's length, given the ciphertext lengths by component (`none` for the KEM whose key the
receiver lists); `rest` has none. -/
def lenOf (ct : Option String -> Nat) (f : EnvField) : Option Nat :=
  match f.len with
  | .fixed n => some n
  | .ct => some (ct f.component)
  | .rest => none

/-- A `rest` field's bytes: at least `min` bytes (`min` is 0 when absent), or empty with
`allow_empty`. -/
def restOk (f : EnvField) (x : Bytes) : Bool :=
  decide (f.min.getD 0 <= x.length) || (x.isEmpty && f.allowEmpty == some true)

/-- Splits an envelope into the profile's fields. `rest` takes what remains, must be the last
field and meets its `min` and `allow_empty`; without `rest`, no byte may remain. -/
def split (ct : Option String -> Nat) : List EnvField -> Bytes -> Option (List (Prod String Bytes))
  | [], b => if b = [] then some [] else none
  | f :: fs, b =>
    match lenOf ct f with
    | none => if fs = [] && restOk f b then some [(f.name, b)] else none
    | some n =>
      match takeN n b with
      | some (x, r) =>
        match split ct fs r with
        | some ps => some ((f.name, x) :: ps)
        | none => none
      | none => none

/-- Writes the fields in order. -/
def join : List (Prod String Bytes) -> Bytes
  | [] => []
  | p :: ps => p.2 ++ join ps

/-- Named fields that fit the profile's envelope: the same names in order, each of its length,
and a `rest` field only last, meeting its `min` and `allow_empty`. -/
def EnvFits (ct : Option String -> Nat) : List EnvField -> List (Prod String Bytes) -> Prop
  | [], ps => ps = []
  | f :: fs, ps =>
    match lenOf ct f with
    | none => fs = [] /\ exists x, ps = [(f.name, x)] /\ restOk f x = true
    | some n => exists x ps', ps = (f.name, x) :: ps' /\ x.length = n /\ EnvFits ct fs ps'

theorem split_join (ct : Option String -> Nat) (fs : List EnvField) (ps : List (Prod String Bytes))
    (h : EnvFits ct fs ps) : split ct fs (join ps) = some ps := by
  induction fs generalizing ps with
  | nil =>
    simp only [EnvFits] at h
    subst h
    rfl
  | cons f fs ih =>
    simp only [EnvFits] at h
    simp only [split]
    split at h
    · obtain ⟨rfl, x, rfl, hr⟩ := h
      simp [join, hr]
    · obtain ⟨x, ps', rfl, hx, h'⟩ := h
      subst hx
      simp only [join, takeN_append, ih ps' h']

theorem split_sound (ct : Option String -> Nat) (fs : List EnvField) (b : Bytes)
    (ps : List (Prod String Bytes)) (h : split ct fs b = some ps) : EnvFits ct fs ps /\ join ps = b := by
  induction fs generalizing b ps with
  | nil =>
    simp only [split] at h
    split at h
    · rename_i hb
      cases h
      exact ⟨rfl, hb.symm⟩
    · cases h
  | cons f fs ih =>
    simp only [split] at h
    simp only [EnvFits]
    split
    · rename_i hl
      simp only [hl] at h
      split at h
      · rename_i hfs
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hfs
        exact ⟨⟨hfs.1, b, rfl, hfs.2⟩, by simp [join]⟩
      · cases h
    · rename_i n hl
      simp only [hl] at h
      split at h
      · rename_i x r ht
        split at h
        · rename_i ps' hs
          cases h
          obtain ⟨h1, h2⟩ := ih _ _ hs
          obtain ⟨hx, hxr⟩ := takeN_sound _ _ _ _ ht
          exact ⟨⟨x, ps', rfl, hx, h1⟩, by simp only [join, h2, hxr]⟩
        · cases h
      · cases h

/-- The fields of a split envelope have the profile's names, in order. -/
theorem envFits_names (ct : Option String -> Nat) (fs : List EnvField) (ps : List (Prod String Bytes))
    (h : EnvFits ct fs ps) : ps.map (·.1) = fs.map (·.name) := by
  induction fs generalizing ps with
  | nil =>
    simp only [EnvFits] at h
    subst h
    rfl
  | cons f fs ih =>
    simp only [EnvFits] at h
    split at h
    · obtain ⟨rfl, x, rfl, _⟩ := h
      rfl
    · obtain ⟨x, ps', rfl, _, h'⟩ := h
      simp [ih ps' h']

/-- Each field of a fixed or `ct` length has that length in a split envelope. -/
theorem envFits_mem (ct : Option String -> Nat) (fs : List EnvField) (ps : List (Prod String Bytes))
    (h : EnvFits ct fs ps) (f : EnvField) (hf : f ∈ fs) (n : Nat) (hn : lenOf ct f = some n) :
    exists x, (f.name, x) ∈ ps /\ x.length = n := by
  induction fs generalizing ps with
  | nil => cases hf
  | cons g fs ih =>
    simp only [EnvFits] at h
    simp only [List.mem_cons] at hf
    split at h
    · rename_i hl
      obtain ⟨rfl, x, rfl, _⟩ := h
      rcases hf with rfl | hf
      · rw [hl] at hn
        cases hn
      · cases hf
    · rename_i m hl
      obtain ⟨x, ps', rfl, hx, h'⟩ := h
      rcases hf with rfl | hf
      · rw [hl] at hn
        cases hn
        exact ⟨x, List.mem_cons_self .., hx⟩
      · obtain ⟨y, hy, hyl⟩ := ih ps' h' hf
        exact ⟨y, List.mem_cons_of_mem _ hy, hyl⟩

/-- A `rest` field's bytes in a split envelope meet its `min` and `allow_empty`. -/
theorem envFits_rest (ct : Option String -> Nat) (fs : List EnvField) (ps : List (Prod String Bytes))
    (h : EnvFits ct fs ps) (f : EnvField) (hf : f ∈ fs) (hr : f.len = .rest) :
    exists x, (f.name, x) ∈ ps /\ restOk f x = true := by
  induction fs generalizing ps with
  | nil => cases hf
  | cons g fs ih =>
    simp only [EnvFits] at h
    simp only [List.mem_cons] at hf
    split at h
    · obtain ⟨rfl, x, rfl, hx⟩ := h
      rcases hf with rfl | hf
      · exact ⟨x, List.mem_singleton_self _, hx⟩
      · cases hf
    · rename_i m hl
      obtain ⟨x, ps', rfl, _, h'⟩ := h
      rcases hf with rfl | hf
      · simp [lenOf, hr] at hl
      · obtain ⟨y, hy, hyr⟩ := ih ps' h' hf
        exact ⟨y, List.mem_cons_of_mem _ hy, hyr⟩

/-- The rest of a split envelope meets its field's `min` and `allow_empty`. -/
theorem split_rest (ct : Option String -> Nat) (fs : List EnvField) (b : Bytes)
    (ps : List (Prod String Bytes)) (h : split ct fs b = some ps) (f : EnvField) (hf : f ∈ fs)
    (hr : f.len = .rest) : exists x, (f.name, x) ∈ ps /\ restOk f x = true :=
  envFits_rest ct fs ps (split_sound ct fs b ps h).1 f hf hr

/-- A rest field with `min = m` takes no non-empty rest shorter than `m`. -/
theorem restOk_short (f : EnvField) (m : Nat) (hm : f.min = some m) (x : Bytes) (hx : x ≠ [])
    (hl : x.length < m) : restOk f x = false := by
  cases x with
  | nil => exact absurd rfl hx
  | cons a xs =>
    simp only [List.length_cons] at hl
    simp [restOk, hm]
    omega

/-- A rest field with `min = m > 0` and without `allow_empty: true` takes no empty rest. -/
theorem restOk_empty (f : EnvField) (m : Nat) (hm : f.min = some m) (hpos : 0 < m)
    (ha : f.allowEmpty ≠ some true) : restOk f [] = false := by
  simp [restOk, hm, ha]
  omega

/-- A rest field without `min` takes any rest, the empty one included. -/
theorem restOk_no_min (f : EnvField) (hm : f.min = none) (x : Bytes) : restOk f x = true := by
  simp [restOk, hm]

/-- A sealed note's rest under `min: 16, allow_empty: true`: empty, or at least 16 bytes. -/
theorem restOk_sealed (f : EnvField) (hm : f.min = some 16) (ha : f.allowEmpty = some true)
    (x : Bytes) : restOk f x = true <-> x = [] \/ 16 <= x.length := by
  cases x with
  | nil => simp [restOk, ha]
  | cons a xs => simp [restOk, hm]

/-! ## Under the agility part -/

/-- `rule41` holds: the envelope's first field is the suite id, of `suite_id_bytes` bytes,
and the envelope is the suite id followed by the other fields. -/
theorem split_first_suite_id (p : Profile) (a : Agility) (h41 : rule41 p a = true)
    (ct : Option String -> Nat) (b : Bytes) (ps : List (Prod String Bytes))
    (h : split ct p.envelope b = some ps) :
    exists sid ps', ps = ("suite_id", sid) :: ps' /\ sid.length = a.suiteIdBytes /\
      b = sid ++ join ps' := by
  obtain ⟨hfit, hj⟩ := split_sound _ _ _ _ h
  unfold rule41 at h41
  split at h41
  · rename_i f fs he
    simp only [Bool.and_eq_true, beq_iff_eq] at h41
    obtain ⟨hn, hl⟩ := h41
    rw [he] at hfit
    simp only [EnvFits, hl, lenOf] at hfit
    obtain ⟨x, ps', rfl, hx, _⟩ := hfit
    exact ⟨x, ps', by rw [hn], hx, by rw [← hj]; rfl⟩
  · cases h41

/-- With the KEM ciphertext as one field `kem_ct` (`kemCtForm`), the envelope has a `kem_ct`
field of the listed KEM's `ct` length. -/
theorem split_kem_ct (p : Profile) (hct : kemCtForm p.ctFields = true) (ct : Option String -> Nat)
    (b : Bytes) (ps : List (Prod String Bytes)) (h : split ct p.envelope b = some ps) :
    exists x, ("kem_ct", x) ∈ ps /\ x.length = ct none := by
  obtain ⟨hfit, _⟩ := split_sound _ _ _ _ h
  unfold kemCtForm at hct
  split at hct
  · rename_i f hf
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hct
    have hmem : f ∈ p.ctFields := by rw [hf]; exact List.mem_singleton_self _
    simp only [Profile.ctFields, List.mem_filter, beq_iff_eq] at hmem
    obtain ⟨x, hx, hxl⟩ := envFits_mem ct _ ps hfit f hmem.1 (ct none)
      (by simp [lenOf, hmem.2, hct.2])
    exact ⟨x, by rw [← hct.1]; exact hx, hxl⟩
  · cases hct

/-- The ciphertext lengths of a suite's envelope: without a component, that of the KEM the
receiver lists; with one, that component's. -/
def suiteCtFn (reg : Registry) (s : Suite) : Option (Option String -> Nat) :=
  match lookupValid reg s.kem, listedKem reg s with
  | some k, some l => some (fun c => match c with
    | none => l.sizes.ct
    | some n => (((k.componentList.find? (·.name == n)).bind (fun c => reg.lookup c.id)).map
        (·.sizes.ct)).getD 0)
  | _, _ => none

/-- The `ct` of a suite's `kem_ct`: the ciphertext length of the KEM the receiver lists. -/
def suiteCt (reg : Registry) (s : Suite) : Option Nat := (listedKem reg s).map (·.sizes.ct)

theorem suiteCtFn_none (reg : Registry) (s : Suite) (ct : Option String -> Nat)
    (h : suiteCtFn reg s = some ct) : suiteCt reg s = some (ct none) := by
  unfold suiteCtFn at h
  split at h
  · rename_i k l hk hl
    cases h
    simp [suiteCt, hl]
  · cases h

/-- Reads an envelope under the agility part: the suite its first `suite_id_bytes` bytes name,
and its fields split with that suite's ciphertext lengths. An unlisted suite id gives nothing. -/
def readEnvelope (reg : Registry) (p : Profile) (a : Agility) (b : Bytes) :
    Option (Prod Suite (List (Prod String Bytes))) :=
  match a.suites.find? (fun s => s.id == b.take a.suiteIdBytes) with
  | none => none
  | some s =>
    match suiteCtFn reg s with
    | none => none
    | some c => (split c p.envelope b).map (fun ps => (s, ps))

theorem readEnvelope_sound (reg : Registry) (p : Profile) (a : Agility) (h41 : rule41 p a = true)
    (hct : kemCtForm p.ctFields = true) (b : Bytes) (s : Suite) (ps : List (Prod String Bytes))
    (h : readEnvelope reg p a b = some (s, ps)) :
    s ∈ a.suites /\ join ps = b /\ (exists ps', ps = ("suite_id", s.id) :: ps') /\
      exists c x, suiteCt reg s = some c /\ ("kem_ct", x) ∈ ps /\ x.length = c := by
  unfold readEnvelope at h
  split at h
  · cases h
  · rename_i s' hfind
    split at h
    · cases h
    · rename_i c hc
      rw [Option.map_eq_some_iff] at h
      obtain ⟨ps', hsp, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hid := List.find?_some hfind
      simp only [beq_iff_eq] at hid
      obtain ⟨sid, ps'', rfl, hsl, hb⟩ := split_first_suite_id p a h41 c b _ hsp
      have hsid : s'.id = sid := by
        rw [hid, hb, List.take_left' hsl]
      refine ⟨List.mem_of_find?_eq_some hfind, (split_sound _ _ _ _ hsp).2, ⟨ps'', by rw [hsid]⟩, ?_⟩
      obtain ⟨x, hx, hxl⟩ := split_kem_ct p hct c b _ hsp
      exact ⟨c none, x, suiteCtFn_none reg s' c hc, hx, hxl⟩

/-- With distinct ids, a listed suite is the one its id finds. -/
theorem find_suite_by_id (suites : List Suite) (hnd : (suites.map (·.id)).Nodup) (s : Suite)
    (hs : s ∈ suites) : suites.find? (fun t => t.id == s.id) = some s := by
  induction suites with
  | nil => cases hs
  | cons t ts ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    simp only [List.mem_cons] at hs
    rw [List.find?_cons]
    rcases hs with rfl | hs
    · simp
    · have hne : (t.id == s.id) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        exact hnot ⟨s, hs, heq.symm⟩
      rw [hne]
      exact ih hnd' hs

/-- An envelope a sender writes for a listed suite (its fields of the suite's lengths, the
suite id first) reads back as that suite and those fields. `rule42`'s distinct ids make the
suite id name one suite. -/
theorem readEnvelope_join (reg : Registry) (p : Profile) (a : Agility) (h42 : rule42 a = true)
    (s : Suite) (hs : s ∈ a.suites) (c : Option String -> Nat) (hc : suiteCtFn reg s = some c)
    (ps : List (Prod String Bytes)) (hf : EnvFits c p.envelope ps)
    (ps' : List (Prod String Bytes)) (hh : ps = ("suite_id", s.id) :: ps') :
    readEnvelope reg p a (join ps) = some (s, ps) := by
  simp only [rule42, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, nodupB_iff] at h42
  obtain ⟨⟨hnd, hlen⟩, _⟩ := h42
  have hsl : s.id.length = a.suiteIdBytes := hlen s.id (List.mem_map_of_mem hs)
  have htake : (join ps).take a.suiteIdBytes = s.id := by
    rw [hh]
    simp only [join]
    exact List.take_left' hsl
  unfold readEnvelope
  rw [htake, find_suite_by_id a.suites hnd s hs]
  simp only [hc, split_join c p.envelope ps hf, Option.map_some]

/-- An envelope whose first bytes are no listed suite's id is skipped. -/
theorem readEnvelope_unknown (reg : Registry) (p : Profile) (a : Agility) (b : Bytes)
    (h : forall s, s ∈ a.suites -> s.id ≠ b.take a.suiteIdBytes) :
    readEnvelope reg p a b = none := by
  have : a.suites.find? (fun s => s.id == b.take a.suiteIdBytes) = none := by
    rw [List.find?_eq_none]
    intro s hs
    simp [h s hs]
  simp [readEnvelope, this]

/-! ## Under `kem` and `channel`, over the notification's parts -/

/-- The ciphertext lengths under `kem`: the KEM's, or the named component's. -/
def kemCtFn (reg : Registry) (id : Bytes) : Option (Option String -> Nat) :=
  (reg.lookup id).map (fun k c => match c with
    | none => k.sizes.ct
    | some n => (((k.componentList.find? (·.name == n)).bind (fun c => reg.lookup c.id)).map
        (·.sizes.ct)).getD 0)

/-- Reads an envelope from each part's bytes (`none` names the one part of a one-part
notification): in the notification's order, each part's fields split from its bytes. A part that
carries fields must be given. -/
def readParts (ct : Option String -> Nat) (p : Profile) (data : List (Prod (Option String) Bytes)) :
    Option (List (Prod String Bytes)) :=
  p.partKeys.foldlM (fun acc k =>
    if (p.fieldsIn k).isEmpty then some acc
    else match data.lookup k with
      | none => none
      | some b => (split ct (p.fieldsIn k) b).map (acc ++ ·)) []

/-- With one part, reading the parts is splitting the envelope. -/
theorem readParts_one (ct : Option String -> Nat) (p : Profile) (h : p.notification.length <= 1)
    (hf : (p.fieldsIn none).isEmpty = false) (b : Bytes) :
    readParts ct p [(none, b)] = split ct (p.fieldsIn none) b := by
  simp only [readParts, Profile.partKeys, h, ite_true, List.foldlM, hf, Bool.false_eq_true,
    ite_false, List.lookup, beq_self_eq_true]
  cases hs : split ct (p.fieldsIn none) b <;> simp

end Descriptor
