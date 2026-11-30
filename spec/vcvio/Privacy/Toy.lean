/-
Privacy/Toy.lean -- a toy family of `ERCSuite`s, for the list-level theorems on suites of the
ERC's type and for measuring a swap at that level.

Each toy suite is the Diffie-Hellman KEM of `Privacy/XWing.lean` over `ZMod p` acting on
itself (insecure: the secret key is the public key), with its correctness from `dhKEM_correct`
and its IND-CCA and ANO-CCA cited as assumptions that do not hold (`toyCited`): the type
requires the terms, and a toy suite states that it has none. Adding a suite is one
constructor, one `ERCSuite` value and one derivation; the theorems below quantify over
`ToySuite` and need no change.
-/
import Privacy.Suite
import Privacy.XWing

open OracleComp OracleSpec ENNReal

namespace PQSAP

/-- The citation of a toy suite: none. -/
def toyCited : String := "toy suite: insecure by design, no IND-CCA or ANO-CCA"

/-- The toy suites. -/
inductive ToySuite where
  | a | b
  | c
  deriving DecidableEq, Repr

/-- Each toy suite as an `ERCSuite`. -/
noncomputable def toyERC : ToySuite → ERCSuite
  | .a => ERCSuite.ofCited (dhKEM (ZMod 5) (1 : ZMod 5)) (dhKEM_correct (ZMod 5) 1) toyCited toyCited
  | .b => ERCSuite.ofCited (dhKEM (ZMod 7) (1 : ZMod 7)) (dhKEM_correct (ZMod 7) 1) toyCited toyCited
  | .c => ERCSuite.ofCited (dhKEM (ZMod 11) (1 : ZMod 11)) (dhKEM_correct (ZMod 11) 1) toyCited toyCited

/-- The ERC's derivation for each toy suite's shared secret: tweak and view tag. -/
def toyERCDerive : (s : ToySuite) → Derive (toyERC s).kem.SS toySpend.Tweak
  | .a => { tweak := fun (ss : ZMod 5) => ss.val, tag := fun (ss : ZMod 5) => ss.val.toUInt8 }
  | .b => { tweak := fun (ss : ZMod 7) => ss.val, tag := fun (ss : ZMod 7) => ss.val.toUInt8 }
  | .c => { tweak := fun (ss : ZMod 11) => ss.val, tag := fun (ss : ZMod 11) => ss.val.toUInt8 }

/-- The toy note key: the tweak plus one. -/
def toyERCNoteKey (s : ToySuite) (ss : (toyERC s).kem.SS) : Nat := (toyERCDerive s).tweak ss + 1

/-- Every payment to a receiver listing toy suites is found and spendable, for any deny lists,
whatever `ToySuite` holds. -/
theorem toy_erc_pay_found (l : List ToySuite) (w : Sender (ercAgile toyERC toyERCDerive) toySpending)
    (kc : (s : ToySuite) → (toyERC s).kem.Coins) (older : (s : ToySuite) → List (toyERC s).kem.SK)
    (spends retired : List (Prod SpendId Nat)) (coins : (s : ToySuite) → (toyERC s).kem.Coins)
    (note : Nat) (p : Payment (ercAgile toyERC toyERCDerive) toySpending toyAeadNat)
    (h : pay (ercAgile toyERC toyERCDerive) toySpending toyAeadNat toyERCNoteKey w
      (listMeta (ercAgile toyERC toyERCDerive) toySpending l kc spends) coins note = some p) :
    ∃ f, scanAll (ercAgile toyERC toyERCDerive) toySpending toyAeadNat toyERCNoteKey
        (listReceiver (ercAgile toyERC toyERCDerive) toySpending kc older (spends ++ retired)) p
          = some f ∧
      toySpending.addr f.spend (toySpend.pub f.key) = p.stealth ∧ f.note = some note :=
  erc_pay_found toyERC toyERCDerive toySpending toyAeadNat toyERCNoteKey l toyAeadNat_correct w kc
    older spends retired coins note p h

/-- And under the spending scheme the sender chose. -/
theorem toy_erc_pay_found_under_chosen (l : List ToySuite)
    (w : Sender (ercAgile toyERC toyERCDerive) toySpending)
    (kc : (s : ToySuite) → (toyERC s).kem.Coins) (older : (s : ToySuite) → List (toyERC s).kem.SK)
    (spends retired : List (Prod SpendId Nat)) (coins : (s : ToySuite) → (toyERC s).kem.Coins)
    (note : Nat) (p : Payment (ercAgile toyERC toyERCDerive) toySpending toyAeadNat)
    (h : pay (ercAgile toyERC toyERCDerive) toySpending toyAeadNat toyERCNoteKey w
      (listMeta (ercAgile toyERC toyERCDerive) toySpending l kc spends) coins note = some p)
    (sp : Prod SpendId Nat)
    (hsp : chooseSpend (ercAgile toyERC toyERCDerive) toySpending w
      (listMeta (ercAgile toyERC toyERCDerive) toySpending l kc spends).spends = some sp) :
    ∃ f, scanAll (ercAgile toyERC toyERCDerive) toySpending toyAeadNat toyERCNoteKey
        (listReceiver (ercAgile toyERC toyERCDerive) toySpending kc older (spends ++ retired)) p
          = some f ∧ f.spend = sp.1 :=
  erc_pay_found_under_chosen toyERC toyERCDerive toySpending toyAeadNat toyERCNoteKey
    toySpending_separated l toyAeadNat_correct w kc older spends retired coins note p h sp hsp

/-- Non-interference holds for the family as for any agile family: a payment under the first
accepted toy suite is `payUnder` of that suite's entry alone. -/
theorem toy_erc_pay_noninterference (w : Sender (ercAgile toyERC toyERCDerive) toySpending)
    (pre post : List (Sigma fun s => ((ercAgile toyERC toyERCDerive).kem s).PK))
    (e : Sigma fun s => ((ercAgile toyERC toyERCDerive).kem s).PK)
    (hpre : ∀ x, x ∈ pre → Sender.acceptsEntry (ercAgile toyERC toyERCDerive) toySpending w x = false)
    (he : Sender.acceptsEntry (ercAgile toyERC toyERCDerive) toySpending w e = true)
    (spends : List (Prod SpendId Nat)) (coins : (s : ToySuite) → (toyERC s).kem.Coins) (note : Nat) :
    pay (ercAgile toyERC toyERCDerive) toySpending toyAeadNat toyERCNoteKey w
        { spends := spends, suites := pre ++ e :: post } coins note
      = (chooseSpend (ercAgile toyERC toyERCDerive) toySpending w spends).map
          (fun sp => payUnder (ercAgile toyERC toyERCDerive) toySpending toyAeadNat toyERCNoteKey
            e.1 e.2 sp.1 sp.2 note (coins e.1)) :=
  pay_noninterference (ercAgile toyERC toyERCDerive) toySpending toyAeadNat toyERCNoteKey w pre post e
    hpre he spends coins note

end PQSAP
