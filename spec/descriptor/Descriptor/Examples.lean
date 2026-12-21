/-
Descriptor/Examples.lean -- rule 3.2 on the kit's profiles.

The address forms of `checklist/descriptors/profiles/wallet.json` and `railgun.json`, and what
a reader checks while decoding under the wallet profile, written here as Lean values (the
executable checks that they equal what it reads from the files).

Railgun's two forms start with the fixed values `0x02` and `0x01`, and the wallet profile's
three forms with `0x01`, `0x02` and, through its `commitment` field, the commitment's value
`0x03`. Thus both profiles' forms are separated (`railgun_forms_separated`,
`wallet_forms_separated`), at most one form fits a byte string, and the forms' order does not
matter (`railgun_forms_any_order`, `wallet_forms_any_order`).

Under the earlier reading, where a `commitment` field was opaque and a list was checked only for
its syntax, 31 bytes (`overlap`) fit both `meta-v2` and `meta-v3`, and 31 bytes starting with
`0x01` fit `meta-v3`. Now `overlap` is rejected: its leading `0x02` selects `meta-v2`, whose
spending list gives the known scheme `0x01` an empty key (`wallet_overlap_rejected`), and a
reader does not try `meta-v3`. The 31 bytes `0x01 || ...` select `meta-v1` and are too short for
it (`wallet_version_1_short`), and 31 bytes starting with `0x03` are a `meta-v3` commitment
(`wallet_v3_commitment`).
-/
import Descriptor.Forms

namespace Descriptor

/-- The address forms of the wallet profile (the suites draft's ERC-5564 profile). -/
def walletForms : List Form :=
  [⟨"meta-v1", [⟨"version", .value [1], none⟩, ⟨"spend_pk", .bytes 33, some .sec1CompressedSecp256k1⟩,
     ⟨"suites", .list, none⟩]⟩,
   ⟨"meta-v2", [⟨"version", .value [2], none⟩, ⟨"spending", .list, none⟩, ⟨"suites", .list, none⟩]⟩,
   ⟨"meta-v3", [⟨"commitment", .bytes 31, none⟩]⟩]

/-- What a reader checks under the wallet profile: the commitment's value `0x03`; one-byte
suite ids, `0x00` and `0xff` reserved, X-Wing's 1216-byte and ML-KEM-1024's 1568-byte keys;
one-byte spending scheme ids, `0x00` and `0xff` reserved, 33-byte compressed points. -/
def walletCtx : Ctx :=
  ⟨some [3],
   [("suites", ⟨1, [[0], [255]], [([1], ⟨1216, none⟩), ([3], ⟨1568, none⟩)]⟩),
    ("spending", ⟨1, [[0], [255]], [([1], ⟨33, some .sec1CompressedSecp256k1⟩),
      ([2], ⟨33, some .sec1CompressedSecp256k1⟩)]⟩)]⟩

/-- The address forms of the Railgun profile with hybrid suites. -/
def railgunForms : List Form :=
  [⟨"address-v2", [⟨"version", .value [2], none⟩, ⟨"master_pk", .bytes 32, none⟩,
     ⟨"network_id", .bytes 8, none⟩, ⟨"viewing_pk", .bytes 32, none⟩, ⟨"commitment", .bytes 31, none⟩]⟩,
   ⟨"suite-list", [⟨"version", .value [1], none⟩, ⟨"suites", .list, none⟩]⟩]

theorem railgun_forms_separated : Separated (some [3]) railgunForms :=
  separatedB_sound _ railgunForms (by decide)

theorem railgun_forms_any_order (c : Ctx) (hc : c.commitValue = some [3]) (b : Bytes) :
    decodeAddress c railgunForms b = decodeAddress c railgunForms.reverse b :=
  decodeAddress_perm c railgunForms _ (List.reverse_perm _).symm (hc ▸ railgun_forms_separated) b

theorem wallet_forms_separated : Separated (some [3]) walletForms :=
  separatedB_sound _ walletForms (by decide)

theorem wallet_forms_any_order (c : Ctx) (hc : c.commitValue = some [3]) (b : Bytes) :
    decodeAddress c walletForms b = decodeAddress c walletForms.reverse b :=
  decodeAddress_perm c walletForms _ (List.reverse_perm _).symm (hc ▸ wallet_forms_separated) b

/-- Without the commitment's value, `meta-v3` has no leading value, and the forms are not
separated. -/
theorem wallet_forms_not_separated_without_value : separatedB none walletForms = false := by decide

/-- `0x02`, a spending list with one empty key, a suite list with one 22-byte key: 31 bytes. -/
def overlap : Bytes := [2, 1, 1, 0, 0, 1, 1, 0, 22] ++ List.replicate 22 0

theorem wallet_overlap_rejected :
    overlap.length = 31 /\ decodeAddress walletCtx walletForms overlap = none := by
  decide

theorem wallet_version_1_short :
    decodeAddress walletCtx walletForms (1 :: List.replicate 30 0) = none := by
  decide

theorem wallet_v3_commitment :
    (decodeAddress walletCtx walletForms (3 :: List.replicate 30 0)).map (·.1.name) = some "meta-v3" := by
  decide

end Descriptor
