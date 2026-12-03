/-
Lists.lean -- the ERC's lists over the agile SAP of PQSAP.lean
(erc/erc-agile-kem-suites.md, Sections 4, 5 and 7 of its core, 10.2, 10.5 and 10.7 of its
ERC-5564 profile).

STATUS: CHECKED with PQSAP.lean by `python3 spec/check_spec.py` (Lean 4 v4.36.0, core Lean
only); every theorem rests only on Lean's standard axioms (Axioms.lean).

What is modelled:
  * A spending scheme maps a stealth public key to the one-time address a sender pays
    (Section 10.2): `0x01` the key's own address, `0x02` the account whose initial signer
    that address is (`ercSpending`).
  * A meta-address is an ordered list of (spending scheme, spending key) entries and an
    ordered list of (suite, view_pk) entries (Sections 10.5 and 4).
  * The sender takes, in each list, the first entry it supports, does not deny and whose
    key passes its check; with none, it does not pay, and there is no fallback (Sections 5
    and 10.5).
    It pays the chosen scheme's address and seals a note under a key from the shared secret.
  * The scanner holds viewing keys for every suite it has listed (the advertised key first)
    and the keys of every spending scheme it has listed (Sections 7 and 10.7).
  * After a signature-break notice, the sender pays under the entry it trusted, or an
    authenticated change, and otherwise pauses (Section 5).
  * A registry entry may be a commitment to the meta-address, which the receiver delivers
    off chain; the sender uses a delivered meta-address only if it matches (Section 4.1).

What is proved, from each listed suite's KEM correctness and the AEAD's only:
  * every payment the sender makes is found, its one-time key opens the address paid, and
    its note opens, for any sender and any deny lists (`pay_found`);
  * the chosen suite and spending scheme are never denied (`pay_not_denied`);
  * with every listed suite, or every listed spending scheme, denied there is no payment
    (`no_payment_if_all_denied`, `no_payment_if_all_spends_denied`);
  * an unauthenticated change to the entry after a notice gives no payment, removals and
    reorderings included (`pause`), and payments resume under the trusted entry
    (`pause_resumes`);
  * under a commitment, the sender pays only from a delivered meta-address that matches it,
    so not from one that matches a superseded commitment (`payCommitted_matches`,
    `payCommitted_none_of_mismatch`); `pay_found` holds as before (`pay_found_committed`);
    and the pause rule applies to commitments unchanged (`pause_committed`);
  * with spending schemes whose addresses never coincide, the scanner finds the payment
    under the scheme the sender chose (`pay_found_under_chosen`), which holds for the ERC's
    `0x01` and `0x02` whenever no key address is also an account address
    (`ercSpending_separated`).

Non-interference, the functional core of the ERC's "Adding a suite" argument:
  * (a) a payment under suite `s` is `payUnder` of `s`'s entry, the spending key, the note
    and `s`'s coins, whatever the list holds before it (only that those suites are not
    accepted) and after it (`pay_noninterference`);
  * (b) the scanner's answer to an envelope labelled `j` depends only on `j`'s viewing keys
    and the spending keys, so changing any other suite's keys does not change it
    (`scan_noninterference`, `scan_other_keys`).

Next, in spec/vcvio on VCVio: the probabilistic step of the composition argument. A
reduction against suite `s` generates every other suite's key pair itself (they are
independent of `s`'s, Section 4), answers the scanner's queries for them with (b), and
builds the sender's payments with (a), so an adversary against a list containing `s` gives
one against `s` alone. spec/vcvio has the games (`ERCSuite`); this step is not stated yet.
-/
import PQSAP

namespace PQSAP

/-! ## 8. Spending schemes (ERC Section 10.2) -/

/-- Spending schemes over one key structure `S`: each maps a stealth public key to the
one-time address a sender pays. -/
structure Spending (S : SpendScheme) where
  Id : Type
  Addr : Type
  addr : Id -> S.Pub -> Addr
  decEqId : DecidableEq Id
  decEqAddr : DecidableEq Addr

attribute [instance] Spending.decEqId Spending.decEqAddr

/-- The ERC's spending schemes `0x01` and `0x02`. -/
inductive SpendId where
  | eoa
  | account
  deriving DecidableEq, Repr

/-- `0x01` pays the stealth key's own address `keyAddr pk`; `0x02` pays the counterfactual
account whose initial signer that address is, `account (keyAddr pk)` (CREATE2 from a
factory, in the ERC). Both share the key structure and the tweak. -/
@[reducible] def ercSpending (S : SpendScheme) (Addr : Type) [DecidableEq Addr]
    (keyAddr : S.Pub -> Addr) (account : Addr -> Addr) : Spending S where
  Id := SpendId
  Addr := Addr
  addr
    | .eoa, p => keyAddr p
    | .account, p => account (keyAddr p)
  decEqId := inferInstance
  decEqAddr := inferInstance

/-- Two spending schemes never give the same address, so an address names its scheme. -/
def Spending.Separated {S : SpendScheme} (P : Spending S) : Prop :=
  forall (i j : P.Id) (p q : S.Pub), P.addr i p = P.addr j q -> i = j

/-- The ERC's two schemes are separated when no key address is also an account address
(for keccak256 and CREATE2, a collision). -/
theorem ercSpending_separated (S : SpendScheme) (Addr : Type) [DecidableEq Addr]
    (keyAddr : S.Pub -> Addr) (account : Addr -> Addr)
    (h : forall p q, Not (keyAddr p = account (keyAddr q))) :
    (ercSpending S Addr keyAddr account).Separated := by
  intro i j p q hij
  cases i <;> cases j
  · rfl
  · exact absurd hij (h p q)
  · exact absurd hij.symm (h q p)
  · rfl

/-! ## 9. Meta-addresses, the sender and the scanner (ERC Sections 4, 5, 7, 10.5 and 10.7) -/

/-- A meta-address (Sections 10.5 and 4): the spending schemes with their spending keys, and the
suites with their viewing keys, each in the receiver's order of preference. -/
structure Meta {Suite : Type} {S : SpendScheme} (A : Agile Suite S) (P : Spending S) where
  spends : List (Prod P.Id S.Pub)
  suites : List (Sigma fun s => (A.kem s).PK)

/-- A sender's policy (Sections 5 and 8): the suites and spending schemes it implements,
its deny lists, and the key check of each suite (FIPS 203's check for ML-KEM). -/
structure Sender {Suite : Type} {S : SpendScheme} (A : Agile Suite S) (P : Spending S) where
  supports : Suite -> Bool
  deny : List Suite
  keyOk : (s : Suite) -> (A.kem s).PK -> Bool
  supportsSpend : P.Id -> Bool
  denySpend : List P.Id

/-- A payment as announced: the suite, its ciphertext, the view tag, the one-time address
paid and the sealed note. -/
structure Payment {Suite : Type} {S : SpendScheme} (A : Agile Suite S) (P : Spending S)
    {Key : Type} (N : AEAD Key) where
  suite : Suite
  ct : (A.kem suite).CT
  tag : UInt8
  stealth : P.Addr
  sealed : N.CT

/-- A receiver: every viewing key it holds, per suite, the advertised one first, and the
spending key of every spending scheme it has listed. -/
structure Receiver {Suite : Type} {S : SpendScheme} (A : Agile Suite S) (P : Spending S) where
  keys : (s : Suite) -> List (A.kem s).SK
  spends : List (Prod P.Id S.Priv)

/-- What the scanner reports for a payment that is the receiver's. -/
structure Found {S : SpendScheme} (P : Spending S) {Key : Type} (N : AEAD Key) where
  spend : P.Id
  key : S.Priv
  note : Option N.PT

section Lists

variable {Suite : Type} [DecidableEq Suite] {S : SpendScheme}
  (A : Agile Suite S) (P : Spending S) {Key : Type} (N : AEAD Key)
  (noteKey : (s : Suite) -> (A.kem s).SS -> Key)

/-- The sender accepts a suite entry it supports, has not denied and whose key passes. -/
def Sender.acceptsEntry (w : Sender A P) (e : Sigma fun s => (A.kem s).PK) : Bool :=
  w.supports e.1 && !decide (e.1 ∈ w.deny) && w.keyOk e.1 e.2

def Sender.acceptsSpend (w : Sender A P) (i : P.Id) : Bool :=
  w.supportsSpend i && !decide (i ∈ w.denySpend)

/-- Section 5: the first suite entry the sender accepts. -/
def chooseSuite (w : Sender A P) (l : List (Sigma fun s => (A.kem s).PK)) :
    Option (Sigma fun s => (A.kem s).PK) :=
  l.find? (Sender.acceptsEntry A P w)

/-- Section 10.5: the first spending scheme the sender accepts. -/
def chooseSpend (w : Sender A P) (l : List (Prod P.Id S.Pub)) : Option (Prod P.Id S.Pub) :=
  l.find? (fun e => Sender.acceptsSpend A P w e.1)

/-- A payment under suite `s` with viewing key `pk`, spending scheme `i` with spending
key `spendPub`, the note and `s`'s coins: the generic `send` of section 3, the chosen
scheme's address, and the note sealed under a key from the shared secret. -/
def payUnder (s : Suite) (pk : (A.kem s).PK) (i : P.Id) (spendPub : S.Pub) (note : N.PT)
    (c : (A.kem s).Coins) : Payment A P N :=
  { suite := s
    ct := (send (A.kem s) S (A.derive s) { spend := spendPub, view := pk } c).ct
    tag := (send (A.kem s) S (A.derive s) { spend := spendPub, view := pk } c).tag
    stealth := P.addr i (send (A.kem s) S (A.derive s) { spend := spendPub, view := pk } c).stealth
    sealed := N.enc (noteKey s ((A.kem s).encaps pk c).1) note }

/-- The sender (Sections 5 and 10.5): the first accepted suite and spending scheme, or no payment.
`coins s` is the fresh randomness it would use under suite `s`. -/
def pay (w : Sender A P) (m : Meta A P) (coins : (s : Suite) -> (A.kem s).Coins)
    (note : N.PT) : Option (Payment A P N) :=
  match chooseSuite A P w m.suites, chooseSpend A P w m.spends with
  | some e, some sp => some (payUnder A P N noteKey e.1 e.2 sp.1 sp.2 note (coins e.1))
  | _, _ => none

/-- One viewing key's attempt at a payment (Sections 7 and 10.7): decapsulate, check the view tag,
then each spending scheme's address in turn; on a match, the one-time key and the note. -/
def scanKey (r : Receiver A P) (p : Payment A P N) (vsk : (A.kem p.suite).SK) :
    Option (Found P N) :=
  if (A.derive p.suite).tag ((A.kem p.suite).decaps vsk p.ct) == p.tag then
    r.spends.findSome? (fun e =>
      if P.addr e.1 (S.tweakPub (S.pub e.2)
          ((A.derive p.suite).tweak ((A.kem p.suite).decaps vsk p.ct))) = p.stealth then
        some { spend := e.1
               key := S.tweakPriv e.2 ((A.derive p.suite).tweak ((A.kem p.suite).decaps vsk p.ct))
               note := N.dec (noteKey p.suite ((A.kem p.suite).decaps vsk p.ct)) p.sealed }
      else none)
  else none

/-- The scanner (Section 7): every viewing key it holds for the payment's suite, in order. -/
def scanAll (r : Receiver A P) (p : Payment A P N) : Option (Found P N) :=
  (r.keys p.suite).findSome? (scanKey A P N noteKey r p)

/-- A receiver's meta-address: the listed suites with the viewing keys from `kc`, and the
listed spending schemes with their keys. -/
def listMeta (suites : List Suite) (kc : (s : Suite) -> (A.kem s).Coins)
    (spends : List (Prod P.Id S.Priv)) : Meta A P :=
  { spends := spends.map (fun e => (e.1, S.pub e.2))
    suites := suites.map (fun s => (Sigma.mk s ((A.kem s).keygen (kc s)).1 : Sigma fun s => (A.kem s).PK)) }

/-- The receiver behind `listMeta`: its advertised viewing keys first, then any older ones,
and the spending keys of every scheme it has listed, retired ones included. -/
def listReceiver (kc : (s : Suite) -> (A.kem s).Coins) (older : (s : Suite) -> List (A.kem s).SK)
    (spends : List (Prod P.Id S.Priv)) : Receiver A P :=
  { keys := fun s => ((A.kem s).keygen (kc s)).2 :: older s
    spends := spends }

/-! ### The sender's choice -/

theorem chooseSuite_accepts (w : Sender A P) (l : List (Sigma fun s => (A.kem s).PK))
    (e : Sigma fun s => (A.kem s).PK) (h : chooseSuite A P w l = some e) :
    w.supports e.1 = true /\ Not (e.1 ∈ w.deny) /\ w.keyOk e.1 e.2 = true := by
  have := List.find?_some h
  simp [Sender.acceptsEntry] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

omit [DecidableEq Suite] in
theorem chooseSpend_accepts (w : Sender A P) (l : List (Prod P.Id S.Pub)) (e : Prod P.Id S.Pub)
    (h : chooseSpend A P w l = some e) :
    w.supportsSpend e.1 = true /\ Not (e.1 ∈ w.denySpend) := by
  have := List.find?_some h
  simp [Sender.acceptsSpend] at this
  exact this

/-- A payment is made under its chosen suite and spending scheme. -/
theorem pay_eq (w : Sender A P) (m : Meta A P) (coins : (s : Suite) -> (A.kem s).Coins)
    (note : N.PT) (p : Payment A P N) (h : pay A P N noteKey w m coins note = some p) :
    exists e sp, chooseSuite A P w m.suites = some e /\ chooseSpend A P w m.spends = some sp /\
      p = payUnder A P N noteKey e.1 e.2 sp.1 sp.2 note (coins e.1) := by
  unfold pay at h
  cases he : chooseSuite A P w m.suites with
  | none => simp [he] at h
  | some e =>
    cases hs : chooseSpend A P w m.spends with
    | none => simp [he, hs] at h
    | some sp =>
      simp [he, hs] at h
      exact ⟨e, sp, rfl, rfl, h.symm⟩

/-- The chosen suite and spending scheme are never denied, and both are supported. -/
theorem pay_not_denied (w : Sender A P) (m : Meta A P) (coins : (s : Suite) -> (A.kem s).Coins)
    (note : N.PT) (p : Payment A P N) (h : pay A P N noteKey w m coins note = some p) :
    w.supports p.suite = true /\ Not (p.suite ∈ w.deny) /\
      exists sp, chooseSpend A P w m.spends = some sp /\
        w.supportsSpend sp.1 = true /\ Not (sp.1 ∈ w.denySpend) := by
  obtain ⟨e, sp, he, hs, rfl⟩ := pay_eq A P N noteKey w m coins note p h
  have h1 := chooseSuite_accepts A P w _ e he
  have h2 := chooseSpend_accepts A P w _ sp hs
  exact ⟨h1.1, h1.2.1, sp, hs, h2⟩

/-- With every listed suite denied there is no payment, under any suite: no fallback. -/
theorem no_payment_if_all_denied (w : Sender A P) (m : Meta A P)
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT)
    (h : forall e, e ∈ m.suites -> e.1 ∈ w.deny) :
    pay A P N noteKey w m coins note = none := by
  have hn : chooseSuite A P w m.suites = none := by
    unfold chooseSuite
    rw [List.find?_eq_none]
    intro x hx
    simp [Sender.acceptsEntry, h x hx]
  unfold pay
  simp [hn]

/-- With every listed spending scheme denied there is no payment either. -/
theorem no_payment_if_all_spends_denied (w : Sender A P) (m : Meta A P)
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT)
    (h : forall e, e ∈ m.spends -> e.1 ∈ w.denySpend) :
    pay A P N noteKey w m coins note = none := by
  have hn : chooseSpend A P w m.spends = none := by
    unfold chooseSpend
    rw [List.find?_eq_none]
    intro x hx
    simp [Sender.acceptsSpend, h x hx]
  unfold pay
  cases chooseSuite A P w m.suites <;> simp [hn]

/-! ### Correctness: every payment is found and spendable -/

/-- `findSome?` finds something when some element gives a result, and what it finds has
every property that all results have. -/
theorem findSome_spec {a b : Type} (f : a -> Option b) (l : List a) (Q : b -> Prop)
    (hex : exists x, x ∈ l /\ Not (f x = none)) (hQ : forall x y, f x = some y -> Q y) :
    exists y, l.findSome? f = some y /\ Q y := by
  cases h : l.findSome? f with
  | none =>
    obtain ⟨x, hx, hfx⟩ := hex
    exact absurd ((List.findSome?_eq_none_iff.mp h) x hx) hfx
  | some y =>
    obtain ⟨x, _, hxy⟩ := List.exists_of_findSome?_eq_some h
    exact ⟨y, rfl, hQ x y hxy⟩

theorem findSome_head {a b : Type} (f : a -> Option b) (x : a) (l : List a) (y : b)
    (h : f x = some y) : (x :: l).findSome? f = some y := by
  simp [h]

/-- Every payment the sender makes to a receiver's meta-address is found by the receiver,
whatever its deny lists: the scanner returns a one-time key that opens the address paid,
and the note. Only each listed suite's KEM correctness and the AEAD's are assumed. -/
theorem pay_found (suites : List Suite) (hA : forall s, s ∈ suites -> (A.kem s).Correct)
    (hN : N.Correct) (w : Sender A P) (kc : (s : Suite) -> (A.kem s).Coins)
    (older : (s : Suite) -> List (A.kem s).SK) (spends retired : List (Prod P.Id S.Priv))
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT) (p : Payment A P N)
    (h : pay A P N noteKey w (listMeta A P suites kc spends) coins note = some p) :
    exists f, scanAll A P N noteKey (listReceiver A P kc older (spends ++ retired)) p = some f /\
      P.addr f.spend (S.pub f.key) = p.stealth /\ f.note = some note := by
  obtain ⟨e, sp, he, hsp, rfl⟩ := pay_eq A P N noteKey w _ coins note p h
  have hem := List.mem_of_find?_eq_some he
  have hspm := List.mem_of_find?_eq_some hsp
  simp only [listMeta, List.mem_map] at hem hspm
  obtain ⟨s, hs, rfl⟩ := hem
  obtain ⟨x, hx, rfl⟩ := hspm
  have hK := hA s hs (kc s) (coins s)
  -- The advertised viewing key decapsulates the payment's secret (the KEM's correctness),
  -- so the view tag matches, and the chosen spending scheme's address is among those it
  -- tries; whatever entry matches first, its key opens the address and the note opens.
  have hkey : exists f,
      scanKey A P N noteKey (listReceiver A P kc older (spends ++ retired))
        (payUnder A P N noteKey s ((A.kem s).keygen (kc s)).1 x.1 (S.pub x.2) note (coins s))
        ((A.kem s).keygen (kc s)).2 = some f /\
      P.addr f.spend (S.pub f.key)
        = (payUnder A P N noteKey s ((A.kem s).keygen (kc s)).1 x.1 (S.pub x.2) note (coins s)).stealth /\
      f.note = some note := by
    simp only [scanKey, listReceiver, payUnder, send, hK, beq_self_eq_true, ite_true]
    refine findSome_spec _ _ _ ⟨x, List.mem_append_left _ hx, ?_⟩ ?_
    · simp
    · intro y f hy
      split at hy
      · cases hy
        refine ⟨?_, ?_⟩
        · rw [S.homomorphic]
          assumption
        · exact hN _ _
      · cases hy
  obtain ⟨f, hf, hQ⟩ := hkey
  refine ⟨f, ?_, hQ⟩
  exact findSome_head _ _ _ _ hf

/-- `0x01` and `0x02`: with separated spending schemes, the scanner finds the payment
under the scheme the sender chose. -/
theorem pay_found_under_chosen (hP : P.Separated) (suites : List Suite)
    (hA : forall s, s ∈ suites -> (A.kem s).Correct) (hN : N.Correct) (w : Sender A P)
    (kc : (s : Suite) -> (A.kem s).Coins) (older : (s : Suite) -> List (A.kem s).SK)
    (spends retired : List (Prod P.Id S.Priv)) (coins : (s : Suite) -> (A.kem s).Coins)
    (note : N.PT) (p : Payment A P N)
    (h : pay A P N noteKey w (listMeta A P suites kc spends) coins note = some p)
    (sp : Prod P.Id S.Pub) (hsp : chooseSpend A P w (listMeta A P suites kc spends).spends = some sp) :
    exists f, scanAll A P N noteKey (listReceiver A P kc older (spends ++ retired)) p = some f /\
      f.spend = sp.1 := by
  obtain ⟨f, hf, haddr, _⟩ := pay_found A P N noteKey suites hA hN w kc older spends retired coins note p h
  obtain ⟨e, sp', _, hsp', rfl⟩ := pay_eq A P N noteKey w _ coins note p h
  rw [hsp] at hsp'
  cases hsp'
  exact ⟨f, hf, hP _ _ _ _ haddr⟩

/-! ### Non-interference -/

/-- (a) A payment under the first accepted suite `e` is `payUnder` of `e`'s entry, the
spending key, the note and `e`'s coins only: the entries before `e` matter only in not
being accepted, and the entries after `e` not at all. -/
theorem pay_noninterference (w : Sender A P) (pre post : List (Sigma fun s => (A.kem s).PK))
    (e : Sigma fun s => (A.kem s).PK)
    (hpre : forall x, x ∈ pre -> Sender.acceptsEntry A P w x = false)
    (he : Sender.acceptsEntry A P w e = true) (spends : List (Prod P.Id S.Pub))
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT) :
    pay A P N noteKey w { spends := spends, suites := pre ++ e :: post } coins note
      = (chooseSpend A P w spends).map
          (fun sp => payUnder A P N noteKey e.1 e.2 sp.1 sp.2 note (coins e.1)) := by
  have hc : chooseSuite A P w (pre ++ e :: post) = some e := by
    unfold chooseSuite
    have hnone : pre.find? (Sender.acceptsEntry A P w) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp [hpre x hx]
    rw [List.find?_append, hnone, List.find?_cons, he]
    rfl
  unfold pay
  cases chooseSpend A P w spends <;> simp [hc]

omit [DecidableEq Suite] in
/-- (b) The scanner's answer to a payment labelled `j` depends only on `j`'s viewing keys
and the spending keys. -/
theorem scan_noninterference (r1 r2 : Receiver A P) (p : Payment A P N)
    (hk : r1.keys p.suite = r2.keys p.suite) (hs : r1.spends = r2.spends) :
    scanAll A P N noteKey r1 p = scanAll A P N noteKey r2 p := by
  have hkey : scanKey A P N noteKey r1 p = scanKey A P N noteKey r2 p := by
    funext vsk
    simp only [scanKey, hs]
  simp only [scanAll, hk, hkey]

omit [DecidableEq Suite] in
/-- (b), as a change: replacing every other suite's viewing keys does not change the
scanner's answer. -/
theorem scan_other_keys (r : Receiver A P) (p : Payment A P N)
    (keys' : (s : Suite) -> List (A.kem s).SK) (h : keys' p.suite = r.keys p.suite) :
    scanAll A P N noteKey { r with keys := keys' } p = scanAll A P N noteKey r p :=
  scan_noninterference A P N noteKey _ _ p h rfl

end Lists

/-! ## 10. The pause rule (ERC Section 5) -/

section Pause

variable {Suite : Type} [DecidableEq Suite] {S : SpendScheme}
  (A : Agile Suite S) (P : Spending S) {Key : Type} (N : AEAD Key)
  (noteKey : (s : Suite) -> (A.kem s).SS -> Key)
  {E : Type} [DecidableEq E] (decode : E -> Option (Meta A P))

/-- The registry entry (bytes `E`) a sender pays under. Before a signature-break notice,
the entry it reads; after one, that entry only if it is the one the sender trusted or its
change is authenticated. Otherwise nothing: payments to the receiver pause. -/
def entryToPay (notice authenticated : Bool) (trusted : Option E) (fresh : E) : Option E :=
  if notice && !authenticated then
    (if trusted = some fresh then some fresh else none)
  else some fresh

/-- The sender reads `fresh` from the registry, decodes it and pays. -/
def payRegistered (w : Sender A P) (notice authenticated : Bool) (trusted : Option E)
    (fresh : E) (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT) : Option (Payment A P N) :=
  ((entryToPay notice authenticated trusted fresh).bind decode).bind
    (fun m => pay A P N noteKey w m coins note)

/-- After a notice, any change the sender cannot authenticate, a removal or a reordering
included, gives no payment; so does having no trusted entry. -/
theorem pause (w : Sender A P) (trusted : Option E) (fresh : E)
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT) (h : Not (trusted = some fresh)) :
    payRegistered A P N noteKey decode w true false trusted fresh coins note = none := by
  simp [payRegistered, entryToPay, h]

/-- Payments resume when the registry shows the trusted entry again. -/
theorem pause_resumes (w : Sender A P) (e : E) (coins : (s : Suite) -> (A.kem s).Coins)
    (note : N.PT) :
    payRegistered A P N noteKey decode w true false (some e) e coins note
      = (decode e).bind (fun m => pay A P N noteKey w m coins note) := by
  simp [payRegistered, entryToPay]

end Pause

/-! ## 10b. Keys off chain: a commitment in the registry (ERC Section 4.1) -/

section Commit

variable {Suite : Type} [DecidableEq Suite] {S : SpendScheme}
  (A : Agile Suite S) (P : Spending S) {Key : Type} (N : AEAD Key)
  (noteKey : (s : Suite) -> (A.kem s).SS -> Key)
  {E C : Type} [DecidableEq C] (decode : E -> Option (Meta A P))
  (commit : E -> C)

/-- A registry entry: an encoded meta-address `E` (versions 1 and 2), or a commitment `C` to
one, whose meta-address the receiver delivers off chain (Section 10.5, version 3). -/
inductive Registered (E C : Type) where
  | plain (e : E)
  | commitment (c : C)
  deriving DecidableEq

/-- The meta-address a sender uses for a registry entry and what it was delivered: the
entry itself, or, for a commitment, the delivered meta-address only if its commitment is
the registered one (Section 4.1). -/
def resolve : Registered E C -> Option E -> Option E
  | .plain e, _ => some e
  | .commitment c, some d => if commit d = c then some d else none
  | .commitment _, none => none

/-- The sender resolves the entry, decodes and pays. -/
def payCommitted (w : Sender A P) (r : Registered E C) (delivered : Option E)
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT) : Option (Payment A P N) :=
  ((resolve commit r delivered).bind decode).bind (fun m => pay A P N noteKey w m coins note)

/-- Under a commitment, a sender pays only from a delivered meta-address whose commitment
is the registered one. -/
theorem payCommitted_matches (w : Sender A P) (c : C) (delivered : Option E)
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT) (p : Payment A P N)
    (h : payCommitted A P N noteKey decode commit w (.commitment c) delivered coins note = some p) :
    exists d m, delivered = some d /\ commit d = c /\ decode d = some m /\
      pay A P N noteKey w m coins note = some p := by
  cases delivered with
  | none => simp [payCommitted, resolve] at h
  | some d =>
    by_cases hc : commit d = c
    · simp only [payCommitted, resolve, hc, ite_true, Option.bind_some] at h
      cases hm : decode d with
      | none => simp [hm] at h
      | some m =>
        simp only [hm, Option.bind_some] at h
        exact ⟨d, m, rfl, hc, hm, h⟩
    · simp [payCommitted, resolve, hc] at h

/-- With no delivered meta-address, or one that matches another commitment (a superseded
one, say), the sender does not pay. -/
theorem payCommitted_none_of_mismatch (w : Sender A P) (c : C) (d : Option E)
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT)
    (h : forall e, d = some e -> Not (commit e = c)) :
    payCommitted A P N noteKey decode commit w (.commitment c) d coins note = none := by
  cases d with
  | none => simp [payCommitted, resolve]
  | some e => simp [payCommitted, resolve, h e rfl]

/-- `pay_found` holds as before: a payment the sender makes from a delivered meta-address
that matches the commitment, and encodes the receiver's lists, is found and spendable. -/
theorem pay_found_committed (suites : List Suite)
    (hA : forall s, s ∈ suites -> (A.kem s).Correct) (hN : N.Correct) (w : Sender A P)
    (kc : (s : Suite) -> (A.kem s).Coins) (older : (s : Suite) -> List (A.kem s).SK)
    (spends retired : List (Prod P.Id S.Priv)) (c : C) (d : E)
    (hd : decode d = some (listMeta A P suites kc spends))
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT) (p : Payment A P N)
    (h : payCommitted A P N noteKey decode commit w (.commitment c) (some d) coins note = some p) :
    exists f, scanAll A P N noteKey (listReceiver A P kc older (spends ++ retired)) p = some f /\
      P.addr f.spend (S.pub f.key) = p.stealth /\ f.note = some note := by
  obtain ⟨d', m, hd', -, hm, hp⟩ := payCommitted_matches A P N noteKey decode commit w c _ coins note p h
  cases hd'
  rw [hd] at hm
  cases hm
  exact pay_found A P N noteKey suites hA hN w kc older spends retired coins note p hp

/-- The pause rule applies to commitments unchanged: after a notice, a registry entry the
sender cannot authenticate, a new commitment included, gives no payment, whatever was
delivered. -/
theorem pause_committed [DecidableEq E] (w : Sender A P) (trusted : Option (Registered E C))
    (fresh : Registered E C) (delivered : Option E)
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT) (h : Not (trusted = some fresh)) :
    ((entryToPay true false trusted fresh).bind
        (fun r => payCommitted A P N noteKey decode commit w r delivered coins note)) = none := by
  simp [entryToPay, h]

end Commit

/-! ## 11. The toy suites in lists

`suites` of section 6 with two spending schemes over `toySpend` and a toy note. Every
statement here quantifies over `Suite`, so a suite added to section 6 (a constructor, its
KEM and its correctness proof) is covered with no change to this file. -/

/-- Toy addresses: a key's address is even, an account's odd, so the two never meet. -/
@[reducible] def toySpending : Spending toySpend :=
  ercSpending toySpend Nat (fun p => 2 * p) (fun a => 2 * a + 1)

theorem toySpending_separated : toySpending.Separated :=
  ercSpending_separated toySpend Nat _ _ (fun p q h => by simp at h; omega)

/-- The toy note key: the shared secret's tweak plus one (the ERC derives it separately). -/
@[reducible] def toyNoteKey (s : Suite) (ss : (suites.kem s).SS) : Nat :=
  (suites.derive s).tweak ss + 1

/-- Every payment to a toy receiver is found and spendable, under any suite of `Suite`. -/
theorem toy_pay_found (l : List Suite) (w : Sender suites toySpending)
    (kc : (s : Suite) -> (suites.kem s).Coins) (older : (s : Suite) -> List (suites.kem s).SK)
    (spends retired : List (Prod SpendId Nat)) (coins : (s : Suite) -> (suites.kem s).Coins)
    (note : Nat) (p : Payment suites toySpending toyAeadNat)
    (h : pay suites toySpending toyAeadNat toyNoteKey w (listMeta suites toySpending l kc spends)
      coins note = some p) :
    exists f, scanAll suites toySpending toyAeadNat toyNoteKey
        (listReceiver suites toySpending kc older (spends ++ retired)) p = some f /\
      toySpending.addr f.spend (toySpend.pub f.key) = p.stealth /\ f.note = some note :=
  pay_found suites toySpending toyAeadNat toyNoteKey l (fun s _ => suites_correct s)
    toyAeadNat_correct w kc older spends retired coins note p h

/-- And under the spending scheme the sender chose. -/
theorem toy_pay_found_under_chosen (l : List Suite) (w : Sender suites toySpending)
    (kc : (s : Suite) -> (suites.kem s).Coins) (older : (s : Suite) -> List (suites.kem s).SK)
    (spends retired : List (Prod SpendId Nat)) (coins : (s : Suite) -> (suites.kem s).Coins)
    (note : Nat) (p : Payment suites toySpending toyAeadNat)
    (h : pay suites toySpending toyAeadNat toyNoteKey w (listMeta suites toySpending l kc spends)
      coins note = some p)
    (sp : Prod SpendId Nat)
    (hsp : chooseSpend suites toySpending w (listMeta suites toySpending l kc spends).spends = some sp) :
    exists f, scanAll suites toySpending toyAeadNat toyNoteKey
        (listReceiver suites toySpending kc older (spends ++ retired)) p = some f /\ f.spend = sp.1 :=
  pay_found_under_chosen suites toySpending toyAeadNat toyNoteKey toySpending_separated l
    (fun s _ => suites_correct s) toyAeadNat_correct w kc older spends retired coins note p h sp hsp

/-! ### Executable checks

These name the suites they use, and a key store answers `[]` for any other suite, so a
suite added to section 6 needs no change here either. -/

/-- A receiver's meta-address listing `.ab` then `.a`, and spending schemes `0x02` then
`0x01` with one spending key. -/
def demoMeta : Meta suites toySpending :=
  { spends := [(.account, toySpend.pub 11), (.eoa, toySpend.pub 11)]
    suites := [⟨.ab, (toyAB.keygen (5, -3)).1⟩, ⟨.a, (toyA.keygen 5).1⟩] }

/-- That receiver's keys; `spends` lists the spending schemes it scans with. -/
def demoReceiver (spends : List (Prod SpendId Nat)) : Receiver suites toySpending :=
  { keys := fun s => match s with
      | .ab => [(toyAB.keygen (5, -3)).2]
      | .a => [(toyA.keygen 5).2]
      | _ => []
    spends := spends }

def demoSender (deny : List Suite) (denySpend : List SpendId) : Sender suites toySpending :=
  { supports := fun _ => true, deny := deny, keyOk := fun _ _ => true,
    supportsSpend := fun _ => true, denySpend := denySpend }

/-- A payment under `.ab` and spending scheme `0x02`, with note 42. -/
def demoPayment : Payment suites toySpending toyAeadNat :=
  payUnder suites toySpending toyAeadNat toyNoteKey .ab (toyAB.keygen (5, -3)).1 .account
    (toySpend.pub 11) 42 ((7 : Nat), (9 : Int))

-- Expected: some PQSAP.Suite.ab, some PQSAP.Suite.a, none.
#eval (chooseSuite suites toySpending (demoSender [] []) demoMeta.suites).map (·.1)
#eval (chooseSuite suites toySpending (demoSender [.ab] []) demoMeta.suites).map (·.1)
#eval (chooseSuite suites toySpending (demoSender [.ab, .a] []) demoMeta.suites).map (·.1)
-- Expected: some PQSAP.SpendId.account, some PQSAP.SpendId.eoa.
#eval (chooseSpend suites toySpending (demoSender [] []) demoMeta.spends).map (·.1)
#eval (chooseSpend suites toySpending (demoSender [] [.account]) demoMeta.spends).map (·.1)
-- Expected: found under 0x02 with its one-time key and note 42, then not found by a
-- receiver that scans with 0x01 only.
#eval (scanAll suites toySpending toyAeadNat toyNoteKey (demoReceiver [(.eoa, 11), (.account, 11)])
  demoPayment).map (fun f => (f.spend, f.key, f.note))
#eval (scanAll suites toySpending toyAeadNat toyNoteKey (demoReceiver [(.eoa, 11)])
  demoPayment).map (fun f => (f.spend, f.key, f.note))
-- The pause rule on entries 0 (trusted) and 1 (a change). Expected: none, some 0, some 1.
#eval entryToPay true false (some 0) 1
#eval entryToPay true false (some 0) 0
#eval entryToPay false false (some 0) 1

end PQSAP
