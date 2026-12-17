/-
Descriptor/Envelope.lean -- the envelope (draft Section 3, `envelope`, and rule 4.1).

An envelope is the bytes the sender produces: the profile's fields in order, each of a fixed
length, of the ciphertext length `ct` of the KEM whose key the receiver lists, or `rest`.

Proved here:
  * an envelope splits into the profile's fields and joins back to the same bytes
    (`split_sound`), and fields of the right lengths join to bytes that split back into them
    (`split_join`);
  * under rule 4.1 the first field is the suite id, `suite_id_bytes` long
    (`split_first_suite_id`), and under rule 3.1 `kem_ct` has length `ct` (`split_kem_ct`);
  * reading an envelope under the agility part takes the suite from its first bytes and splits
    with that suite's `ct`, so `kem_ct` has the chosen suite's ciphertext length
    (`readEnvelope_sound`); an envelope a sender writes for a listed suite reads back as that
    suite and its fields (`readEnvelope_join`, which needs rule 4.2's distinct ids); an envelope
    whose suite id the profile does not list is skipped (`readEnvelope_unknown`).
-/
import Descriptor.Rules

namespace Descriptor

/-- A field's length, given the KEM's `ct`; `rest` has none. -/
def lenOf (ct : Nat) : Len -> Option Nat
  | .fixed n => some n
  | .ct => some ct
  | .rest => none

/-- Splits an envelope into the profile's fields. `rest` takes what remains and must be the
last field; without `rest`, no byte may remain. -/
def split (ct : Nat) : List EnvField -> Bytes -> Option (List (Prod String Bytes))
  | [], b => if b = [] then some [] else none
  | f :: fs, b =>
    match lenOf ct f.len with
    | none => if fs = [] then some [(f.name, b)] else none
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
and a `rest` field only last. -/
def EnvFits (ct : Nat) : List EnvField -> List (Prod String Bytes) -> Prop
  | [], ps => ps = []
  | f :: fs, ps =>
    match lenOf ct f.len with
    | none => fs = [] /\ exists x, ps = [(f.name, x)]
    | some n => exists x ps', ps = (f.name, x) :: ps' /\ x.length = n /\ EnvFits ct fs ps'

theorem split_join (ct : Nat) (fs : List EnvField) (ps : List (Prod String Bytes))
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
    · obtain ⟨rfl, x, rfl⟩ := h
      simp [join]
    · obtain ⟨x, ps', rfl, hx, h'⟩ := h
      subst hx
      simp only [join, takeN_append, ih ps' h']

theorem split_sound (ct : Nat) (fs : List EnvField) (b : Bytes) (ps : List (Prod String Bytes))
    (h : split ct fs b = some ps) : EnvFits ct fs ps /\ join ps = b := by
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
        exact ⟨⟨hfs, b, rfl⟩, by simp [join]⟩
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
theorem envFits_names (ct : Nat) (fs : List EnvField) (ps : List (Prod String Bytes))
    (h : EnvFits ct fs ps) : ps.map (·.1) = fs.map (·.name) := by
  induction fs generalizing ps with
  | nil =>
    simp only [EnvFits] at h
    subst h
    rfl
  | cons f fs ih =>
    simp only [EnvFits] at h
    split at h
    · obtain ⟨rfl, x, rfl⟩ := h
      rfl
    · obtain ⟨x, ps', rfl, _, h'⟩ := h
      simp [ih ps' h']

/-- Each field of a fixed or `ct` length has that length in a split envelope. -/
theorem envFits_mem (ct : Nat) (fs : List EnvField) (ps : List (Prod String Bytes))
    (h : EnvFits ct fs ps) (f : EnvField) (hf : f ∈ fs) (n : Nat) (hn : lenOf ct f.len = some n) :
    exists x, (f.name, x) ∈ ps /\ x.length = n := by
  induction fs generalizing ps with
  | nil => cases hf
  | cons g fs ih =>
    simp only [EnvFits] at h
    simp only [List.mem_cons] at hf
    split at h
    · rename_i hl
      obtain ⟨rfl, x, rfl⟩ := h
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

/-! ## Under the agility part -/

/-- Rule 4.1 holds: the envelope's first field is the suite id, of `suite_id_bytes` bytes,
and the envelope is the suite id followed by the other fields. -/
theorem split_first_suite_id (p : Profile) (a : Agility) (h41 : rule41 p a = true) (ct : Nat)
    (b : Bytes) (ps : List (Prod String Bytes)) (h : split ct p.envelope b = some ps) :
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

/-- Rule 3.1 holds: the envelope has a `kem_ct` field of the KEM's `ct` length. -/
theorem split_kem_ct (p : Profile) (h31 : rule31 p = true) (ct : Nat) (b : Bytes)
    (ps : List (Prod String Bytes)) (h : split ct p.envelope b = some ps) :
    exists x, ("kem_ct", x) ∈ ps /\ x.length = ct := by
  obtain ⟨hfit, _⟩ := split_sound _ _ _ _ h
  simp only [rule31, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h31
  obtain ⟨⟨⟨_, _⟩, f, hf, hname, hlen⟩, _⟩ := h31
  obtain ⟨x, hx, hxl⟩ := envFits_mem ct _ ps hfit f hf ct (by simp [hlen, lenOf])
  exact ⟨x, by rw [← hname]; exact hx, hxl⟩

/-- The `ct` of a suite's envelope: the ciphertext length of the KEM the receiver lists. -/
def suiteCt (reg : Registry) (s : Suite) : Option Nat := (listedKem reg s).map (·.sizes.ct)

/-- Reads an envelope under the agility part: the suite its first `suite_id_bytes` bytes name,
and its fields split with that suite's `ct`. An unlisted suite id gives nothing. -/
def readEnvelope (reg : Registry) (p : Profile) (a : Agility) (b : Bytes) :
    Option (Prod Suite (List (Prod String Bytes))) :=
  match a.suites.find? (fun s => s.id == b.take a.suiteIdBytes) with
  | none => none
  | some s =>
    match suiteCt reg s with
    | none => none
    | some c => (split c p.envelope b).map (fun ps => (s, ps))

theorem readEnvelope_sound (reg : Registry) (p : Profile) (a : Agility) (h41 : rule41 p a = true)
    (h31 : rule31 p = true) (b : Bytes) (s : Suite) (ps : List (Prod String Bytes))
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
      obtain ⟨x, hx, hxl⟩ := split_kem_ct p h31 c b _ hsp
      exact ⟨c, x, hc, hx, hxl⟩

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
suite id first) reads back as that suite and those fields. Rule 4.2's distinct ids make the
suite id name one suite. -/
theorem readEnvelope_join (reg : Registry) (p : Profile) (a : Agility) (h42 : rule42 a = true)
    (s : Suite) (hs : s ∈ a.suites) (c : Nat) (hc : suiteCt reg s = some c)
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

end Descriptor
