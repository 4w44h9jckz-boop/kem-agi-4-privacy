/-
PQSAP.lean -- an abstract Stealth Address Protocol (SAP), parametric in its KEM,
and a demonstration of swapping the KEM in.

STATUS: CHECKED by Lean 4 v4.36.0 (the toolchain VCVio pins) on 2026-11-30:
`lake build` succeeds, and `lake env lean Axioms.lean` shows every theorem rests
only on Lean's standard axioms. `python3 spec/check_spec.py` reruns both and
records the result in bench/results. Core Lean only, no Mathlib.
ASCII-only Lean syntax (-> for arrows, forall, Prod).

Scope: functional correctness only, for two protocol shapes: a SAP (ERC-5564)
and a pool that seals note openings (Railgun).
  * A KEM is an interface; the SAP (ERC-5564 shape: meta address, announcement,
    view tag, stealth key) is defined once, generic in the KEM and in the spend
    scheme, and its correctness is proved once, from the KEM's correctness.
  * Swapping the KEM is then a new instance plus that KEM's own correctness
    proof: the SAP's proof is reused unchanged. Shown with two toy KEMs, their
    hybrid, and an agile envelope indexed by suite.
  * Out of scope here, in spec/vcvio on VCVio: IND-CCA and ANO-CCA as games
    (`ERCSuite`), SAP unlinkability (stated), and the hybrid lemmas: IND-CCA
    from the first half (proved, `Privacy/HybridINDCCA.lean`), from the second
    given the first's C2PRI, and ANO-CCA from both halves (stated).
  * Perfect correctness is a simplification: ML-KEM has a small decryption
    failure probability, which a probabilistic model would carry as a bound.
  * The toy KEMs are insecure by design (public key = secret key); they exist
    only to make the instances executable.
-/

namespace PQSAP

/-! ## 1. The KEM interface -/

/-- A KEM with explicit randomness, so every algorithm is a function. -/
structure KEM where
  PK : Type
  SK : Type
  CT : Type
  SS : Type
  Coins : Type
  keygen : Coins -> Prod PK SK
  encaps : PK -> Coins -> Prod SS CT
  decaps : SK -> CT -> SS

/-- Perfect correctness: decapsulating an honest encapsulation under an honest
key pair returns the encapsulated shared secret. -/
@[reducible] def KEM.Correct (K : KEM) : Prop :=
  forall (kc ec : K.Coins),
    K.decaps (K.keygen kc).2 (K.encaps (K.keygen kc).1 ec).2
      = (K.encaps (K.keygen kc).1 ec).1

/-! ## 2. The spend scheme (ERC-5564 scheme 1's shape) -/

/-- Spending keys with a tweak that commutes with taking the public key:
`p_stealth = p_spend + s_h` and `P_stealth = P_spend + s_h * G` in scheme 1. -/
structure SpendScheme where
  Pub : Type
  Priv : Type
  Tweak : Type
  pub : Priv -> Pub
  tweakPub : Pub -> Tweak -> Pub
  tweakPriv : Priv -> Tweak -> Priv
  homomorphic : forall (k : Priv) (t : Tweak), pub (tweakPriv k t) = tweakPub (pub k) t
  decEq : DecidableEq Pub

attribute [instance] SpendScheme.decEq

/-- What the SAP derives from a shared secret: the tweak and the 1-byte view tag.
They are separate functions, as ERC-8441 requires (a tag derived from the tweak
would let a CRQC test it); their independence is a security property and is not
modelled at this level. -/
structure Derive (SS Tweak : Type) where
  tweak : SS -> Tweak
  tag : SS -> UInt8

/-! ## 3. The SAP, defined once for any KEM -/

section SAP

variable (K : KEM) (S : SpendScheme) (D : Derive K.SS S.Tweak)

structure MetaAddress where
  spend : S.Pub
  view : K.PK

structure Announcement where
  ct : K.CT
  tag : UInt8
  stealth : S.Pub

/-- Sender: encapsulate to the viewing key, tweak the spending key. -/
def send (m : MetaAddress K S) (c : K.Coins) : Announcement K S :=
  { ct := (K.encaps m.view c).2
    tag := D.tag (K.encaps m.view c).1
    stealth := S.tweakPub m.spend (D.tweak (K.encaps m.view c).1) }

/-- Scanner: decapsulate, check the view tag, then the stealth address. -/
def scan (vsk : K.SK) (spendPub : S.Pub) (a : Announcement K S) : Bool :=
  D.tag (K.decaps vsk a.ct) == a.tag
    && decide (S.tweakPub spendPub (D.tweak (K.decaps vsk a.ct)) = a.stealth)

/-- Receiver: the one-time spending key for an announcement. -/
def stealthKey (vsk : K.SK) (ssk : S.Priv) (a : Announcement K S) : S.Priv :=
  S.tweakPriv ssk (D.tweak (K.decaps vsk a.ct))

/-- The meta address of a receiver with viewing key pair from `kc` and spending
key `ssk`. -/
def metaOf (kc : K.Coins) (ssk : S.Priv) : MetaAddress K S :=
  { spend := S.pub ssk, view := (K.keygen kc).1 }

/-- Correctness of scanning, from the KEM's correctness alone. -/
theorem scan_correct (hK : K.Correct) (kc ec : K.Coins) (ssk : S.Priv) :
    scan K S D (K.keygen kc).2 (S.pub ssk) (send K S D (metaOf K S kc ssk) ec) = true := by
  have h := hK kc ec
  simp [scan, send, metaOf, h]

/-- Correctness of spending: the receiver's one-time key opens the stealth
address, from the KEM's correctness and the spend scheme's homomorphism. -/
theorem spend_correct (hK : K.Correct) (kc ec : K.Coins) (ssk : S.Priv) :
    S.pub (stealthKey K S D (K.keygen kc).2 ssk (send K S D (metaOf K S kc ssk) ec))
      = (send K S D (metaOf K S kc ssk) ec).stealth := by
  have h := hK kc ec
  simp [stealthKey, send, metaOf, h, S.homomorphic]

end SAP

/-! ## 4. Hybrids: correct whenever both halves are -/

/-- A hybrid of two KEMs with a combiner over both secrets and both ciphertexts
(X-Wing's combiner also binds the X25519 public key; omitted here). -/
@[reducible] def hybrid (K1 K2 : KEM) (Out : Type)
    (comb : K1.SS -> K2.SS -> K1.CT -> K2.CT -> Out) : KEM where
  PK := Prod K1.PK K2.PK
  SK := Prod K1.SK K2.SK
  CT := Prod K1.CT K2.CT
  SS := Out
  Coins := Prod K1.Coins K2.Coins
  keygen c := (((K1.keygen c.1).1, (K2.keygen c.2).1), ((K1.keygen c.1).2, (K2.keygen c.2).2))
  encaps pk c :=
    (comb (K1.encaps pk.1 c.1).1 (K2.encaps pk.2 c.2).1 (K1.encaps pk.1 c.1).2 (K2.encaps pk.2 c.2).2,
     ((K1.encaps pk.1 c.1).2, (K2.encaps pk.2 c.2).2))
  decaps sk ct := comb (K1.decaps sk.1 ct.1) (K2.decaps sk.2 ct.2) ct.1 ct.2

theorem hybrid_correct (K1 K2 : KEM) (Out : Type)
    (comb : K1.SS -> K2.SS -> K1.CT -> K2.CT -> Out)
    (h1 : K1.Correct) (h2 : K2.Correct) : (hybrid K1 K2 Out comb).Correct := by
  intro kc ec
  simp only [hybrid, h1 kc.1 ec.1, h2 kc.2 ec.2]

/-! ## 5. Agility: an envelope indexed by suite -/

/-- A family of suites, each with its own KEM and derivation. Deriving per suite
is the type-level form of the KDF binding `suite_id`: a ciphertext's type depends
on its suite, so one suite's ciphertext cannot be decapsulated under another's
key. On bytes, the KDF binding plays that role. -/
structure Agile (Suite : Type) (S : SpendScheme) where
  kem : Suite -> KEM
  derive : (s : Suite) -> Derive (kem s).SS S.Tweak

/-- An envelope: the suite id and an announcement under that suite. -/
structure Envelope {Suite : Type} {S : SpendScheme} (A : Agile Suite S) where
  suite : Suite
  body : Announcement (A.kem suite) S

def agileSend {Suite : Type} {S : SpendScheme} (A : Agile Suite S) (s : Suite)
    (m : MetaAddress (A.kem s) S) (c : (A.kem s).Coins) : Envelope A :=
  { suite := s, body := send (A.kem s) S (A.derive s) m c }

/-- Agile correctness: every suite whose KEM is correct gives a correct SAP, by
the generic theorem, with no new proof. -/
theorem agile_scan_correct {Suite : Type} {S : SpendScheme} (A : Agile Suite S)
    (s : Suite) (hs : (A.kem s).Correct) (kc ec : (A.kem s).Coins) (ssk : S.Priv) :
    scan (A.kem s) S (A.derive s) ((A.kem s).keygen kc).2 (S.pub ssk)
      (agileSend A s (metaOf (A.kem s) S kc ssk) ec).body = true :=
  scan_correct (A.kem s) S (A.derive s) hs kc ec ssk

/-! ## 6. Demonstration: swapping the KEM in -/

/-- A toy spend scheme over `Nat` (insecure, executable). -/
@[reducible] def toySpend : SpendScheme where
  Pub := Nat
  Priv := Nat
  Tweak := Nat
  pub k := k
  tweakPub p t := p + t
  tweakPriv k t := k + t
  homomorphic _ _ := rfl
  decEq := inferInstance

/-- Toy KEM A, over `Nat` (insecure: pk = sk). -/
@[reducible] def toyA : KEM where
  PK := Nat
  SK := Nat
  CT := Nat
  SS := Nat
  Coins := Nat
  keygen c := (c, c)
  encaps pk e := (e, e + pk)
  decaps sk ct := ct - sk

theorem toyA_correct : toyA.Correct := by
  intro kc ec
  exact Nat.add_sub_cancel ec kc

/-- Toy KEM B, over `Int`, with different types: the SAP does not care. -/
@[reducible] def toyB : KEM where
  PK := Int
  SK := Int
  CT := Int
  SS := Int
  Coins := Int
  keygen c := (c, c)
  encaps pk e := (e, e - pk)
  decaps sk ct := ct + sk

theorem toyB_correct : toyB.Correct := by
  intro kc ec
  exact Int.sub_add_cancel ec kc

/-- Their hybrid, with a toy combiner. -/
@[reducible] def toyAB : KEM := hybrid toyA toyB Nat (fun a b _ _ => a + b.natAbs)

theorem toyAB_correct : toyAB.Correct :=
  hybrid_correct toyA toyB Nat _ toyA_correct toyB_correct

/-- Toy KEM C, over `Nat`, by multiplication (insecure: pk = sk). -/
@[reducible] def toyC : KEM where
  PK := Nat
  SK := Nat
  CT := Nat
  SS := Nat
  Coins := Nat
  keygen c := (c, c)
  encaps pk e := (e, e * (pk + 1))
  decaps sk ct := ct / (sk + 1)

theorem toyC_correct : toyC.Correct := by
  intro kc ec
  exact Nat.mul_div_cancel ec (Nat.succ_pos kc)

/-- Suites a receiver can list. Adding a suite is a new constructor, a new KEM
and its own correctness proof; `agile_scan_correct` is not touched. -/
inductive Suite where
  | a | b | ab
  | c
  deriving DecidableEq, Repr

@[reducible] def suites : Agile Suite toySpend where
  kem
    | .a => toyA
    | .b => toyB
    | .ab => toyAB
    | .c => toyC
  derive
    | .a => { tweak := fun (ss : Nat) => ss, tag := fun (ss : Nat) => ss.toUInt8 }
    | .b => { tweak := fun (ss : Int) => ss.natAbs, tag := fun (ss : Int) => ss.natAbs.toUInt8 }
    | .ab => { tweak := fun (ss : Nat) => ss, tag := fun (ss : Nat) => ss.toUInt8 }
    | .c => { tweak := fun (ss : Nat) => ss, tag := fun (ss : Nat) => ss.toUInt8 }

theorem suites_correct : forall s : Suite, (suites.kem s).Correct
  | .a => toyA_correct
  | .b => toyB_correct
  | .ab => toyAB_correct
  | .c => toyC_correct

/-- Swap in: the same SAP theorem, for each suite, with no per-suite SAP proof. -/
example (s : Suite) (kc ec : (suites.kem s).Coins) (ssk : Nat) :=
  agile_scan_correct suites s (suites_correct s) kc ec ssk

-- Executable checks once compiled (expected: true, true, true).
#eval scan toyA toySpend (suites.derive .a) (toyA.keygen 5).2 (toySpend.pub 11)
  (send toyA toySpend (suites.derive .a) (metaOf toyA toySpend 5 11) 7)
#eval scan toyB toySpend (suites.derive .b) (toyB.keygen (-3)).2 (toySpend.pub 11)
  (send toyB toySpend (suites.derive .b) (metaOf toyB toySpend (-3) 11) 9)
#eval scan toyAB toySpend (suites.derive .ab) (toyAB.keygen (5, -3)).2 (toySpend.pub 11)
  (send toyAB toySpend (suites.derive .ab) (metaOf toyAB toySpend (5, -3) 11) (7, 9))

/-! ## 7. A pool-shaped receiver: Railgun's note encryption

The same KEM interface under a second protocol shape. Railgun seals a note's
opening under a key from a key agreement and binds the ciphertext into the
proof only through a hash of its bound parameters, so the circuit never sees
the KEM. Here the receiver decapsulates and opens the sealed note; correctness
follows from the KEM's and the AEAD's, and a swap of the KEM reuses the proof. -/

/-- An authenticated encryption scheme as an interface: `dec` returns `none` on
failure. The key is the KEM's shared secret (a KDF is folded into it here). -/
structure AEAD (Key : Type) where
  PT : Type
  CT : Type
  enc : Key -> PT -> CT
  dec : Key -> CT -> Option PT

@[reducible] def AEAD.Correct {Key : Type} (A : AEAD Key) : Prop :=
  forall (k : Key) (m : A.PT), A.dec k (A.enc k m) = some m

section Pool

variable (K : KEM) (A : AEAD K.SS)

/-- A note ciphertext, as Railgun's `CommitmentCiphertext` would carry it in a
hybrid: the KEM ciphertext (blinded viewing keys today, a PQ ciphertext in
`memo` added) and the opening sealed under the shared secret. -/
structure NoteCiphertext where
  kemCt : K.CT
  sealed : A.CT

def poolSend (pk : K.PK) (c : K.Coins) (opening : A.PT) : NoteCiphertext K A :=
  { kemCt := (K.encaps pk c).2, sealed := A.enc (K.encaps pk c).1 opening }

def poolReceive (sk : K.SK) (n : NoteCiphertext K A) : Option A.PT :=
  A.dec (K.decaps sk n.kemCt) n.sealed

/-- The receiver opens an honest note, from the KEM's and the AEAD's correctness. -/
theorem pool_receive_correct (hK : K.Correct) (hA : A.Correct) (kc ec : K.Coins)
    (opening : A.PT) :
    poolReceive K A (K.keygen kc).2 (poolSend K A (K.keygen kc).1 ec opening) = some opening := by
  have h := hK kc ec
  simp [poolReceive, poolSend, h, hA]

end Pool

/-- A toy AEAD keyed by `Nat` (insecure, executable). -/
@[reducible] def toyAeadNat : AEAD Nat where
  PT := Nat
  CT := Nat
  enc k m := m + k
  dec k c := if k <= c then some (c - k) else none

theorem toyAeadNat_correct : toyAeadNat.Correct := by
  intro k m
  simp [toyAeadNat, Nat.add_sub_cancel]

/-- A toy AEAD keyed by `Int`, for suite B's shared secret. -/
@[reducible] def toyAeadInt : AEAD Int where
  PT := Int
  CT := Int
  enc k m := m + k
  dec k c := some (c - k)

theorem toyAeadInt_correct : toyAeadInt.Correct := by
  intro k m
  simp [toyAeadInt, Int.add_sub_cancel]

/-- Swap in, pool-shaped: the same receiver theorem for suite A, suite B and
their hybrid, with no per-suite receiver proof. -/
example (kc ec : toyA.Coins) (o : Nat) :=
  pool_receive_correct toyA toyAeadNat toyA_correct toyAeadNat_correct kc ec o
example (kc ec : toyB.Coins) (o : Int) :=
  pool_receive_correct toyB toyAeadInt toyB_correct toyAeadInt_correct kc ec o
example (kc ec : toyAB.Coins) (o : Nat) :=
  pool_receive_correct toyAB toyAeadNat toyAB_correct toyAeadNat_correct kc ec o

-- Executable checks once compiled (expected: some 42, some 42).
#eval poolReceive toyA toyAeadNat (toyA.keygen 5).2 (poolSend toyA toyAeadNat (toyA.keygen 5).1 7 42)
#eval poolReceive toyAB toyAeadNat (toyAB.keygen (5, -3)).2
  (poolSend toyAB toyAeadNat (toyAB.keygen (5, -3)).1 (7, 9) 42)

end PQSAP
