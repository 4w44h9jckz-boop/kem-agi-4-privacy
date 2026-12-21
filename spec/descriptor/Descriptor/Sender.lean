/-
Descriptor/Sender.lean -- what a sender does (draft Section 6), and spec/lean's sender.

Under the agility part a sender picks, in the receiver's order, the first entry of the
receiver's list whose suite the profile lists with the role `default` or `backup` (an id it does
not know is skipped, the `unknown_suite` rule, and a `retired` suite is never encapsulated to),
that it implements, that it does not deny, and whose key passes the suite's checks (`pick`).
Under one KEM it takes `kem_pk`.

A profile's option (`address.option`, or a channel's `consent_option`) is a bit of an options
entry. A sender uses the profile for a receiver only if the receiver's current entry sets the
bit; once the sender considers a forgery of the entry's authorization possible, only if an entry
it read before that point also set it, or it authenticated the change by other means
(`optionAllows`).

Proved here:
  * `pick` returns the first qualifying entry (`pick_first`), none if and only if no entry
    qualifies (`pick_none_iff`), never a denied suite (`pick_not_denied`), and, with distinct
    suite ids (rule 4.2), never a retired suite (`pick_not_retired`);
  * a sender that uses an option has read the bit set, and after a possible forgery had read it
    set before or authenticated the change (`optionAllows_sound`);
  * on the same inputs it equals `chooseSuite` of spec/lean's Lists.lean (`pick_eq_chooseSuite`).
    The translation: suites are their id bytes; each suite's KEM is any KEM whose public keys
    are byte strings (`ByteKEM`, `byteAgile`); a list entry `(id, pk)` is the dependent pair
    `⟨id, pk⟩`; the sender's `supports` is "the profile lists it and the sender implements it",
    its `deny` and `keyOk` are the policy's, and the spending part is any;
  * so spec/lean's theorems hold for a profile's sender: a payment is made under the suite
    `pick` chooses (`profile_pay_suite`), never under a denied suite (`profile_pay_not_denied`),
    not at all when every listed suite is denied (`profile_no_payment_if_all_denied`), and is
    found and spendable by the receiver (`profile_pay_found`);
  * the sender's whole choice from a receiver's bytes and part (`senderChoice`) picks from the
    keys of a part that `usePart` accepted (`senderChoice_sound`).
-/
import Descriptor.Receiver
import Lists

namespace Descriptor

/-- A sender's policy under a profile with the agility part: the suites it implements, its deny
list, and each suite's checks on a key. -/
structure Policy where
  implements : Bytes -> Bool
  deny : List Bytes
  keyOk : Bytes -> Bytes -> Bool

/-- The profile lists this suite id. -/
def Agility.lists (a : Agility) (id : Bytes) : Bool := a.suites.any (·.id == id)

/-- The profile lists this suite id with the role `default` or `backup`. -/
def Agility.activeId (a : Agility) (id : Bytes) : Bool := a.suites.any (fun s => s.id == id && s.active)

/-- A list entry qualifies: its suite is the profile's, in the role `default` or `backup`, and
the sender implements it; the sender does not deny it; and the key passes the suite's checks. -/
def qualifies (a : Agility) (w : Policy) (e : Prod Bytes Bytes) : Bool :=
  (a.activeId e.1 && w.implements e.1) && !decide (e.1 ∈ w.deny) && w.keyOk e.1 e.2

/-- Section 6, step 3 under the agility part: the first qualifying entry, in the receiver's
order. -/
def pick (a : Agility) (w : Policy) (l : List (Prod Bytes Bytes)) : Option (Prod Bytes Bytes) :=
  l.find? (qualifies a w)

theorem pick_first (a : Agility) (w : Policy) (l : List (Prod Bytes Bytes)) (e : Prod Bytes Bytes) :
    pick a w l = some e <->
      qualifies a w e = true /\ exists pre post, l = pre ++ e :: post /\
        forall x, x ∈ pre -> qualifies a w x = false := by
  unfold pick
  rw [List.find?_eq_some_iff_append]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true]

theorem pick_none_iff (a : Agility) (w : Policy) (l : List (Prod Bytes Bytes)) :
    pick a w l = none <-> forall e, e ∈ l -> qualifies a w e = false := by
  unfold pick
  rw [List.find?_eq_none]
  simp only [Bool.not_eq_true]

theorem pick_qualifies (a : Agility) (w : Policy) (l : List (Prod Bytes Bytes)) (e : Prod Bytes Bytes)
    (h : pick a w l = some e) :
    e ∈ l /\ a.activeId e.1 = true /\ w.implements e.1 = true /\ Not (e.1 ∈ w.deny) /\
      w.keyOk e.1 e.2 = true := by
  have hq := List.find?_some h
  simp only [qualifies, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hq
  exact ⟨List.mem_of_find?_eq_some h, hq.1.1.1, hq.1.1.2, hq.1.2, hq.2⟩

theorem pick_not_denied (a : Agility) (w : Policy) (l : List (Prod Bytes Bytes)) (e : Prod Bytes Bytes)
    (h : pick a w l = some e) : Not (e.1 ∈ w.deny) :=
  (pick_qualifies a w l e h).2.2.2.1

/-- With distinct ids, two suites with one id are one suite. -/
theorem suite_eq_of_id (l : List Suite) (hnd : (l.map (·.id)).Nodup) (s t : Suite) (hs : s ∈ l)
    (ht : t ∈ l) (h : s.id = t.id) : s = t := by
  induction l with
  | nil => cases hs
  | cons u us ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons] at hs ht
    rcases hs with rfl | hs <;> rcases ht with rfl | ht
    · rfl
    · exact absurd ⟨t, ht, h.symm⟩ hnd.1
    · exact absurd ⟨s, hs, h⟩ hnd.1
    · exact ih hnd.2 hs ht

/-- With distinct suite ids (rule 4.2), the suite picked is not `retired`. -/
theorem pick_not_retired (a : Agility) (hnd : (a.suites.map (·.id)).Nodup) (w : Policy)
    (l : List (Prod Bytes Bytes)) (e : Prod Bytes Bytes) (h : pick a w l = some e) (s : Suite)
    (hs : s ∈ a.suites) (hid : s.id = e.1) : s.role ≠ .retired := by
  have hact := (pick_qualifies a w l e h).2.1
  simp only [Agility.activeId, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hact
  obtain ⟨t, ht, htid, htact⟩ := hact
  have hts : t = s := suite_eq_of_id a.suites hnd t s ht hs (htid.trans hid.symm)
  subst hts
  simpa [Suite.active] using htact

/-! ## Options -/

/-- The entry sets the option's bit: it has the option's length, and, read as a big-endian
number, its bit `bit` is 1. -/
def bitSet (o : OptionBit) (entry : Bytes) : Bool :=
  entry.length == o.bytes && (beNat entry).testBit o.bit

/-- A sender may use the profile for a receiver: the current entry sets the bit, and, once the
sender considers a forgery of the entry's authorization possible, an entry read before that
point also set it, or the sender authenticated the change by other means. -/
def optionAllows (o : OptionBit) (current : Bytes) (forgeryPossible : Bool) (before : List Bytes)
    (authenticated : Bool) : Bool :=
  bitSet o current && (!forgeryPossible || before.any (bitSet o) || authenticated)

theorem optionAllows_sound (o : OptionBit) (current : Bytes) (forgeryPossible : Bool)
    (before : List Bytes) (authenticated : Bool)
    (h : optionAllows o current forgeryPossible before authenticated = true) :
    bitSet o current = true /\
      (forgeryPossible = true -> (exists e, e ∈ before /\ bitSet o e = true) \/ authenticated = true) := by
  simp only [optionAllows, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.any_eq_true] at h
  obtain ⟨hb, hr⟩ := h
  refine ⟨hb, fun hf => ?_⟩
  rcases hr with (hr | hr) | hr
  · rw [hf] at hr
    cases hr
  · exact Or.inl hr
  · exact Or.inr hr

/-! ## The translation to spec/lean -/

/-- A KEM whose public keys are byte strings, as a receiver's list carries them. Its other
types and functions are any. -/
structure ByteKEM where
  SK : Type
  CT : Type
  SS : Type
  Coins : Type
  keygen : Coins -> Prod Bytes SK
  encaps : Bytes -> Coins -> Prod SS CT
  decaps : SK -> CT -> SS

@[reducible] def ByteKEM.toKEM (K : ByteKEM) : PQSAP.KEM :=
  { PK := Bytes, SK := K.SK, CT := K.CT, SS := K.SS, Coins := K.Coins, keygen := K.keygen,
    encaps := K.encaps, decaps := K.decaps }

/-- spec/lean's agile family with suites named by their id bytes. -/
@[reducible] def byteAgile {S : PQSAP.SpendScheme} (K : Bytes -> ByteKEM)
    (D : (s : Bytes) -> PQSAP.Derive (K s).SS S.Tweak) : PQSAP.Agile Bytes S :=
  { kem := fun s => (K s).toKEM, derive := D }

section Translation

variable {S : PQSAP.SpendScheme} (K : Bytes -> ByteKEM)
  (D : (s : Bytes) -> PQSAP.Derive (K s).SS S.Tweak) (P : PQSAP.Spending S)

/-- A list entry `(id, pk)` as spec/lean's dependent pair. -/
def toEntry (e : Prod Bytes Bytes) : Sigma (fun s => ((byteAgile K D).kem s).PK) := ⟨e.1, e.2⟩

/-- A profile's sender as spec/lean's sender, with any spending policy. -/
def toSender (a : Agility) (w : Policy) (supportsSpend : P.Id -> Bool) (denySpend : List P.Id) :
    PQSAP.Sender (byteAgile K D) P :=
  { supports := fun s => a.activeId s && w.implements s
    deny := w.deny
    keyOk := fun s pk => w.keyOk s pk
    supportsSpend := supportsSpend
    denySpend := denySpend }

/-- Section 6's choice is spec/lean's `chooseSuite` on the translated inputs. -/
theorem pick_eq_chooseSuite (a : Agility) (w : Policy) (supportsSpend : P.Id -> Bool)
    (denySpend : List P.Id) (l : List (Prod Bytes Bytes)) :
    (pick a w l).map (toEntry K D) =
      PQSAP.chooseSuite (byteAgile K D) P (toSender K D P a w supportsSpend denySpend)
        (l.map (toEntry K D)) := by
  unfold PQSAP.chooseSuite pick
  rw [List.find?_map]
  congr 2
  funext e
  simp only [Function.comp, PQSAP.Sender.acceptsEntry, toSender, toEntry, qualifies]
  -- The two sides differ only in the instance that decides list membership.
  congr

variable {Key : Type} (N : PQSAP.AEAD Key)
  (noteKey : (s : Bytes) -> ((byteAgile K D).kem s).SS -> Key)

/-- A payment by a profile's sender to the receiver's list is made under the suite `pick`
chooses. -/
theorem profile_pay_suite (a : Agility) (w : Policy) (supportsSpend : P.Id -> Bool)
    (denySpend : List P.Id) (l : List (Prod Bytes Bytes)) (spends : List (Prod P.Id S.Pub))
    (coins : (s : Bytes) -> ((byteAgile K D).kem s).Coins) (note : N.PT)
    (p : PQSAP.Payment (byteAgile K D) P N)
    (h : PQSAP.pay (byteAgile K D) P N noteKey (toSender K D P a w supportsSpend denySpend)
      { spends := spends, suites := l.map (toEntry K D) } coins note = some p) :
    exists e, pick a w l = some e /\ p.suite = e.1 := by
  obtain ⟨e, sp, he, _, rfl⟩ := PQSAP.pay_eq (byteAgile K D) P N noteKey _ _ coins note p h
  have hc := pick_eq_chooseSuite K D P a w supportsSpend denySpend l
  simp only at he
  rw [he, Option.map_eq_some_iff] at hc
  obtain ⟨e0, hp, he0⟩ := hc
  refine ⟨e0, hp, ?_⟩
  rw [← he0]
  rfl

/-- spec/lean's `pay_not_denied` for a profile's sender: the payment's suite is listed by the
profile in the role `default` or `backup`, implemented, and not denied. -/
theorem profile_pay_not_denied (a : Agility) (w : Policy) (supportsSpend : P.Id -> Bool)
    (denySpend : List P.Id) (m : PQSAP.Meta (byteAgile K D) P)
    (coins : (s : Bytes) -> ((byteAgile K D).kem s).Coins) (note : N.PT)
    (p : PQSAP.Payment (byteAgile K D) P N)
    (h : PQSAP.pay (byteAgile K D) P N noteKey (toSender K D P a w supportsSpend denySpend) m
      coins note = some p) :
    a.activeId p.suite = true /\ w.implements p.suite = true /\ Not (p.suite ∈ w.deny) := by
  obtain ⟨hs, hd, _⟩ := PQSAP.pay_not_denied (byteAgile K D) P N noteKey _ m coins note p h
  simp only [toSender, Bool.and_eq_true] at hs
  exact ⟨hs.1, hs.2, hd⟩

/-- spec/lean's `no_payment_if_all_denied` for a profile's sender. -/
theorem profile_no_payment_if_all_denied (a : Agility) (w : Policy) (supportsSpend : P.Id -> Bool)
    (denySpend : List P.Id) (l : List (Prod Bytes Bytes)) (spends : List (Prod P.Id S.Pub))
    (coins : (s : Bytes) -> ((byteAgile K D).kem s).Coins) (note : N.PT)
    (h : forall e, e ∈ l -> e.1 ∈ w.deny) :
    PQSAP.pay (byteAgile K D) P N noteKey (toSender K D P a w supportsSpend denySpend)
      { spends := spends, suites := l.map (toEntry K D) } coins note = none := by
  apply PQSAP.no_payment_if_all_denied
  intro e he
  simp only [List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact h x hx

/-- spec/lean's `pay_found` for a profile's sender: every payment it makes to a receiver's
list is found by the receiver, with a one-time key that opens the address paid and the note,
given each listed suite's KEM correctness and the AEAD's. -/
theorem profile_pay_found (a : Agility) (w : Policy) (supportsSpend : P.Id -> Bool)
    (denySpend : List P.Id) (suites : List Bytes)
    (hA : forall s, s ∈ suites -> ((byteAgile K D).kem s).Correct) (hN : N.Correct)
    (kc : (s : Bytes) -> ((byteAgile K D).kem s).Coins)
    (older : (s : Bytes) -> List ((byteAgile K D).kem s).SK)
    (spends retired : List (Prod P.Id S.Priv))
    (coins : (s : Bytes) -> ((byteAgile K D).kem s).Coins) (note : N.PT)
    (p : PQSAP.Payment (byteAgile K D) P N)
    (h : PQSAP.pay (byteAgile K D) P N noteKey (toSender K D P a w supportsSpend denySpend)
      (PQSAP.listMeta (byteAgile K D) P suites kc spends) coins note = some p) :
    exists f, PQSAP.scanAll (byteAgile K D) P N noteKey
        (PQSAP.listReceiver (byteAgile K D) P kc older (spends ++ retired)) p = some f /\
      P.addr f.spend (S.pub f.key) = p.stealth /\ f.note = some note :=
  PQSAP.pay_found (byteAgile K D) P N noteKey suites hA hN _ kc older spends retired coins note p h

end Translation

/-! ## Section 6 from the receiver's bytes -/

/-- Steps 1 to 3 under the agility part: the keys `usePart` accepts, then `pick` on their
suite list. -/
def senderChoice (H : HashFn) (al : Alias) (c : Ctx) (ad : Address) (pid published : Bytes)
    (delivered : Option Bytes) (part : Part) (a : Agility) (w : Policy) :
    Option (Prod Bytes Bytes) :=
  (usePart H al c ad pid published delivered part).bind (fun k => k.suites.bind (pick a w))

/-- Step 3 under one KEM: the receiver's `kem_pk`, from keys `usePart` accepts. -/
def senderKey (H : HashFn) (al : Alias) (c : Ctx) (ad : Address) (pid published : Bytes)
    (delivered : Option Bytes) (part : Part) : Option Bytes :=
  (usePart H al c ad pid published delivered part).bind (·.kemPk)

theorem senderChoice_sound (H : HashFn) (al : Alias) (c : Ctx) (ad : Address) (pid published : Bytes)
    (delivered : Option Bytes) (part : Part) (a : Agility) (w : Policy) (e : Prod Bytes Bytes)
    (h : senderChoice H al c ad pid published delivered part a w = some e) :
    exists k l, usePart H al c ad pid published delivered part = some k /\ k.suites = some l /\
      part.suites = some l /\ pick a w l = some e := by
  unfold senderChoice at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, hl⟩ := h
  rw [Option.bind_eq_some_iff] at hl
  obtain ⟨l, hkl, hp⟩ := hl
  obtain ⟨_, hag, _⟩ := usePart_sound H al c ad pid published delivered part k hk
  have := ((agrees_iff part k).mp hag).1
  exact ⟨k, l, hk, hkl, by rw [this, hkl], hp⟩

end Descriptor
