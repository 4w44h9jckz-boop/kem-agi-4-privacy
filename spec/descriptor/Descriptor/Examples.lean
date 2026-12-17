/-
Descriptor/Examples.lean -- rule 3.2's advice on the kit's profiles.

The address forms of `checklist/descriptors/profiles/wallet.json` and `railgun.json`, written
here as Lean values (the executable checks that they equal what it reads from the files).

Railgun's two forms start with the fixed values `0x02` and `0x01`, so at most one fits a byte
string and their order does not matter (`railgun_forms_separated`).

The wallet profile's `meta-v3` starts with the opaque `commitment` field and has no fixed leading
value, so the profile does not follow rule 3.2's advice (`wallet_forms_not_separated`). The
31 bytes `overlap` fit both `meta-v2` and `meta-v3` (`wallet_overlap`); a reader takes
`meta-v2` in the profile's order (`wallet_overlap_first`) and `meta-v3` if `meta-v3` came first
(`wallet_overlap_reordered`). A `commitment` field's first byte is the commitment's `value`
(`0x03`) by its construction, but a `bytes` field does not state it, so the form accepts any 31
bytes, including the 31 bytes `0x01 || ...` that the suites draft rejects as a meta-address of
version 1 of the wrong length (`wallet_v3_accepts_version_1`).
-/
import Descriptor.Forms

namespace Descriptor

/-- The address forms of the wallet profile (the suites draft's ERC-5564 profile). -/
def walletForms : List Form :=
  [⟨"meta-v1", [⟨"version", .value [1]⟩, ⟨"spend_pk", .bytes 33⟩, ⟨"suites", .list⟩]⟩,
   ⟨"meta-v2", [⟨"version", .value [2]⟩, ⟨"spending", .list⟩, ⟨"suites", .list⟩]⟩,
   ⟨"meta-v3", [⟨"commitment", .bytes 31⟩]⟩]

/-- The address forms of the Railgun profile with hybrid suites. -/
def railgunForms : List Form :=
  [⟨"address-v2", [⟨"version", .value [2]⟩, ⟨"master_pk", .bytes 32⟩, ⟨"network_id", .bytes 8⟩,
     ⟨"viewing_pk", .bytes 32⟩, ⟨"commitment", .bytes 31⟩]⟩,
   ⟨"suite-list", [⟨"version", .value [1]⟩, ⟨"suites", .list⟩]⟩]

theorem railgun_forms_separated : Separated railgunForms :=
  separatedB_sound railgunForms (by decide)

theorem railgun_forms_any_order (b : Bytes) :
    decodeAddress railgunForms b = decodeAddress railgunForms.reverse b :=
  decodeAddress_perm railgunForms _ (List.reverse_perm _).symm railgun_forms_separated b

theorem wallet_forms_not_separated : separatedB walletForms = false := by decide

/-- `0x02`, a spending list with one empty key, a suite list with one 22-byte key: 31 bytes. -/
def overlap : Bytes := [2, 1, 1, 0, 0, 1, 1, 0, 22] ++ List.replicate 22 0

theorem wallet_overlap :
    overlap.length = 31 /\
    (decodeForm [⟨"version", .value [2]⟩, ⟨"spending", .list⟩, ⟨"suites", .list⟩] overlap).isSome = true /\
    (decodeForm [⟨"commitment", .bytes 31⟩] overlap).isSome = true := by
  decide

theorem wallet_overlap_first :
    (decodeAddress walletForms overlap).map (·.1.name) = some "meta-v2" := by
  decide

theorem wallet_overlap_reordered :
    (decodeAddress [walletForms[2], walletForms[0], walletForms[1]] overlap).map (·.1.name)
      = some "meta-v3" := by
  decide

theorem wallet_v3_accepts_version_1 :
    (decodeAddress walletForms (1 :: List.replicate 30 0)).map (·.1.name) = some "meta-v3" := by
  decide

end Descriptor
