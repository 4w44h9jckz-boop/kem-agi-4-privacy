# A Lean specification of the delivery descriptor draft

## TLDR;

In this README we describe a Lake package that states the delivery descriptor draft
(`erc/erc-delivery-descriptor.md`) and the agility part that the suites draft defines as its
extension, in Lean 4 (v4.36.0, core only). It imports the suites draft's model in `spec/lean`
and the KEM specifications of `spec/kem` by path. It has no other dependency.

We TL;DR:
- define Lean types for the three formats (`kem/v1`, `delivery-profile/v1`, `receiver/v1`):
  notification parts, envelope fields with their part, component, pointer, `min` and
  `allow_empty`, the three delivery choices (`kem`, `channel`, `agility`), options, spending
  schemes with their keys, and claims on a profile
- state the constraints of Section 1 and of the JSON Schemas, and every rule of the draft and of
  the agility part, as `Bool`-valued checks
- read JSON with a parser that keeps how a number was written, so that `32.0` and `3.2e1` are
  rejected as Section 1 asks
- write the address forms (prefix-free, decoded under the one form whose leading value matches),
  the list encoding with its widths and rejections, the envelope, the receiver's part and the
  sender's choice as functions, and prove theorems about them
- check the `sec1-compressed-secp256k1` encoding and compute SHA-256, SHA3-256 and keccak256 for
  the commitment, in Lean core
- compute the ids of Section 1 (RFC 8785 and keccak256, the latter from `spec/kem`), a third
  implementation after `checklist/kitlib.py` and the JavaScript of the draft's assets
- state the sizes of five KEM descriptors as Lean values, and prove that they are the byte
  lengths of `spec/kem`'s specifications
- run the checks on the draft's vectors and the kit's descriptors with an executable, and compare
  its verdicts, ids and sizes with `checklist/kitlib.py` in `differential.py`

## Building and checking

```
lake --dir spec/descriptor build          # the library, the axiom check and the executable
python3 -I spec/descriptor/differential.py [--record PATH]
```

`lake build` builds the `Checks` library, which fails if any declaration of the `Descriptor`
library depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`, or if the
kernel's checking is turned off. Thus no proof uses `sorry`, `native_decide` or `bv_decide`.
Every proof on concrete values uses `decide`, `decide +kernel` or `rfl`. `decide +kernel` has
the kernel evaluate the decision, and adds no axiom; we use it for the secp256k1 and SHA-256
examples, whose numbers are too large for the elaborator's `decide`. Of `spec/kem`, the modules
here import only `KemSpec.Keccak`, `KemSpec.Refine` (with ML-KEM, X25519 and X-Wing) and
`KemSpec.Frodo`, and `lake build` builds those in `spec/kem` if they are not built yet.

## Modules

| module | what it holds |
|---|---|
| `Descriptor/Bytes.lean` | byte strings as `List UInt8`, `u16be`, taking a prefix, the `0x` hex form, a duplicate check, big-endian numbers |
| `Descriptor/Types.lean` | the three formats and the receiver's part; the registry of KEM descriptors by id |
| `Descriptor/Schema.lean` | the schemas' constraints beyond a value's shape (text, patterns, ranges, `oneOf`, `if`/`then`) |
| `Descriptor/Rules.lean` | the rules of Section 3 and of the agility part, and what a reader checks while it decodes |
| `Descriptor/Forms.lean` | the list encoding and its rules, the address forms, prefix-free forms and the form a reader decodes under; claim (a) |
| `Descriptor/Envelope.lean` | splitting and joining an envelope with `rest`, `min` and `allow_empty`, reading one under the agility part; claim (b) |
| `Descriptor/Receiver.lean` | the keys a receiver's bytes state, the rules of Section 5, what a sender does with a part; claim (d) |
| `Descriptor/Sender.lean` | the sender's choice and its translation to spec/lean's `chooseSuite`, and the option rule; claim (c) |
| `Descriptor/Examples.lean` | the wallet and Railgun profiles' address forms and the wallet's list rules |
| `Descriptor/Json.lean` | a JSON parser that keeps how a number was written, reading descriptors, and Section 1's checks |
| `Descriptor/Keccak.lean` | keccak256 and SHA3-256 from `spec/kem`'s Keccak sponge |
| `Descriptor/Sha256.lean` | SHA-256 (FIPS 180-4) on `Nat` words |
| `Descriptor/Secp256k1.lean` | the `sec1-compressed-secp256k1` encoding: a compressed point on secp256k1 |
| `Descriptor/Jcs.lean` | RFC 8785 (JCS) on Section 1's subset, the identified part, and the ids |
| `Descriptor/Sizes.lean` | five KEM descriptors' sizes, and the theorems that they are `spec/kem`'s |
| `DescriptorChecks/Axioms.lean` | the axiom check |
| `Differential.lean` | the executable |
| `differential.py` | the comparison with `checklist/kitlib.py`, and the record |

## Rules and their Lean names

A descriptor is valid when it reads (`Descriptor/Json.lean`), passes `section1`, passes its
format's schema check, and passes every rule below. `kemChecks`, `profileDocChecks` and
`receiverChecks` list the rules of one descriptor by a label. A label is the draft's number where
the draft numbers the rule, and a name otherwise. The labels 4.1 to 4.5 are the rules of the
agility part, which the suites draft now holds.

| draft | statement | Lean (label) |
|---|---|---|
| 1 | a number written with a fraction or an exponent is rejected, integers in `[0, 2^53)`, ASCII member names | `Read.parse`, `Read.section1` |
| 1 | byte strings are `0x` and lowercase hex, two digits per byte | `hexToBytes?`, `Read.bytes` |
| 1 | a member the format does not define is rejected | `Read.obj` |
| 1 | I-JSON, i.e. no duplicate member name | `Read.parse` |
| 1 | the identified part is `kem` of a KEM descriptor and `profile` of a profile; claims are outside it | `identifiedPart` |
| 1 | `id = keccak256(UTF-8(JCS(identified part)))` | `jcs`, `keccak256`, `idOf`, `descriptorId` |
| 1 | validates against its format's schema; a member of `profile` outside the base is an object | the readers in `Read`, and `schemaKemDoc`, `schemaProfileDoc`, `schemaPart` |
| 2 | the table, rules 2.1 to 2.4, and claims | `kemTable`, `rule21` to `rule24`, `validKem`, `kemClaims` |
| 3 | exactly one delivery choice (`kem`, `channel`, or the extension member `agility`), and no other member | `rule30` (3.0) |
| 3 | `notification` is parts with distinct names | the schema, `ruleNotification` (3.notification) |
| 3.1 | envelope names distinct; `part` on every field if and only if there is more than one part, naming a part; in each part `rest` only last; `min` and `allow_empty` only on `rest` | `rule31` (3.1) |
| 3.1 | the KEM ciphertext is one field `kem_ct`, or one field per component of a hybrid whose `ct` is concatenated; under `channel`, no field of length `ct` | `ruleCt` (3.ct) |
| 3.1 | `points_to` sits on an integer-length field and names a field of a different part | `rulePointer` (3.pointer) |
| 3.1 | a `rest` field is empty (with `allow_empty`) or at least `min` bytes | `restOk`, `split` |
| 3.2 | form names distinct; with more than one form, every form starts with a fixed value (a `value` field, or a `commitment` field whose first byte is the commitment's `value`), and the values are prefix-free | `rule32` (3.2), `separatedB`, `Separated` |
| 3.2 | a decoder decodes under the one form whose leading value matches, and rejects bytes that do not fit it | `decodeAddress` |
| 3.2 | a `bytes` field with `encoding` holds a SEC1 compressed point on secp256k1 | `encodingOk`, `Secp256k1.pointOk` |
| 3.2 | a list's ids are `suite_id_bytes` wide for `suites` and 1 byte for `spending`; empty, duplicate, reserved, a known id's wrong key, and trailing bytes are rejected; unknown ids are kept | `ListRule`, `decodeList`, `decodeListExact`, `ctxOf` |
| 3.3 | `over` names forms; a `commitment` field is `1 + take` bytes | `rule33` (3.3) |
| 3.3 | the commitment construction, with `SHA3-256`, `SHA-256` or `keccak256` | `commitmentOf`, `hashOf` |
| 3.4 | with `kem`, a valid KEM; a form carries `kem_pk` of its `pk` length; no `suite_id` | `rule34` (3.4) |
| 3 | `channel`: no `address`; its key source's profiles distinct and non-empty; `kem` and the extension have an `address` | `ruleChannel` (3.channel) |
| 3 | an option's bit is a bit of its entry, `bit < 8 * bytes` | `ruleOption` (3.option) |
| 3 | a profile's claims are checked as a KEM's are | `profileClaims` (3.claims) |
| agility | the envelope's first field is `suite_id`, `suite_id_bytes` long | `rule41` (4.1) |
| agility | suite ids distinct, `suite_id_bytes` long, none reserved | `rule42` (4.2) |
| agility | each suite's `kem` is a valid KEM's id, with that KEM's name | `rule43` (4.3) |
| agility | `listed_component` is a component; address components' fields have its `pk` length | `rule44` (4.4) |
| agility | mandatory suites listed; `binding` and `unknown_suite` stated; a form carries `suites` | `rule45` (4.5) |
| agility | `experimental_ids` is a range `first` to `last` of ids `suite_id_bytes` long, holding no reserved id | `ruleExperimental` (4.experimental) |
| agility | exactly one `default` suite; `default` and `backup` suites at most `max_active_suites` | `ruleRoles` (4.roles) |
| 5 table | the part names the profile's id; a channel profile has no part; `suites` under agility, `kem_pk` under one KEM | `recTable` (5.table) |
| 5.1 | no reserved suite id; a profile suite's key has its listed KEM's `pk` length; other ids allowed | `rule51` (5.1) |
| 5.2 | the part is what the receiver's bytes decode to | `rule52` (5.2), `agrees`, `keysOf` |
| 5.3 | a commitment if and only if the address has one, the construction over the bytes under an `over` form | `rule53` (5.3), `commitOk` |
| 5 | a sender does not use a part whose keys or commitment differ | `usePart` |
| 6 | the sender's steps 1 to 3, roles, and options | `usePart`, `pick`, `senderChoice`, `senderKey`, `optionAllows` |

## What is proved

For the list encoding and the address forms (`Descriptor/Forms.lean`), i.e. claim (a), we prove:
- `decodeList_encode_iff`: entries of the list's id width, fewer than 256, with keys shorter than
  65536 bytes, followed by any bytes `t`, decode to themselves and `t` if they pass the list's
  rules (`entriesOk`), and are rejected otherwise
- `entriesOk_iff`: the rules are a non-empty list, distinct ids, no reserved id, and each known
  id's key of its length and encoding. `keyOk_unknown`: an unknown id's key passes
- `decodeList_encode`, `decodeList_sound`, `decodeList_valid`, `decodeList_empty`: a valid list
  decodes to itself, what the decoder reads re-encodes to the bytes it consumed and passes the
  rules, and an empty list is rejected
- `decodeListExact_encode`, `decodeListExact_trailing`, `decodeListExact_sound`: as a whole
  byte string, a valid list decodes to itself and trailing bytes are rejected
- `decodeFields_encode`, `decodeFields_sound`: the same for any form's fields (`value`, `bytes`
  with its encoding or a commitment's first byte, and `list` with its rule), with `Fits` stating
  which values fit a form
- `decodeForm_encode`, `decodeForm_trailing`, `decodeForm_sound`: a form decodes what it
  encodes, rejects trailing bytes, and its decoding re-encodes to the bytes
- `at_most_one_fits`: if the forms are prefix-free (`Separated`: one form, or every form starts
  with a fixed value and no value is a prefix of another), at most one form fits a byte string
- `lead_match_unique`: under `Separated`, at most one form's leading value matches
- `decodeAddress_iff`: under `Separated`, the reader decodes under a form if and only if the
  form fits; `decodeAddress_none_iff`: it rejects the bytes if and only if no form fits
- `decodeAddress_no_next`: with more than one form, bytes that do not fit the form whose leading
  value matches are rejected, whatever the other forms
- `decodeAddress_perm`, `separated_perm`: under `Separated`, the result does not depend on the
  forms' order
- `incomparable_single`, `prefixes_not_incomparable`: one-byte values that differ are
  prefix-free, and a value and its prefix are not
- `distinct_values_not_enough`: values that differ but where one is a prefix of the other
  (`0x01` and `0x0102`) both fit the bytes `0x0102`
- `railgun_forms_separated`, `railgun_forms_any_order`, `wallet_forms_separated`,
  `wallet_forms_any_order`: the Railgun and wallet profiles' forms are prefix-free, the wallet's
  `meta-v3` led by its commitment's value `0x03`. `wallet_forms_not_separated_without_value`:
  without that value they are not
- `wallet_overlap_rejected`, `wallet_version_1_short`, `wallet_v3_commitment`: under the wallet's
  list rules, 31 bytes led by `0x02` that once fit both `meta-v2` and `meta-v3` are rejected,
  31 bytes led by `0x01` are rejected, and 31 bytes led by `0x03` decode as `meta-v3`

For the envelope (`Descriptor/Envelope.lean`), i.e. claim (b), we prove:
- `split_sound`: an envelope splits into the profile's fields and they join back to the same
  bytes
- `split_join`: fields of the right lengths, with each `rest` meeting its `min` and
  `allow_empty`, join to bytes that split back into them
- `envFits_names`, `envFits_mem`, `envFits_rest`, `split_rest`: the split fields have the
  profile's names in order and their lengths, and a `rest` field meets `restOk`
- `restOk_short`, `restOk_empty`, `restOk_sealed`: a rest shorter than `min` and, without
  `allow_empty`, an empty rest are rejected; the wallet's `sealed_note` (`min` 16, `allow_empty`)
  is empty or at least 16 bytes
- `split_first_suite_id`: under rule 4.1 the first field is `suite_id`, `suite_id_bytes` long
- `split_kem_ct`: with the ciphertext as one field `kem_ct`, the envelope has it, of length `ct`
- `readEnvelope_sound`: reading under the agility part gives a listed suite, the suite id first,
  and `kem_ct` of that suite's `ct` length (`suiteCt`, the listed KEM's ciphertext length)
- `readEnvelope_join`: with rule 4.2's distinct ids, an envelope written for a listed suite reads
  back as that suite and its fields, and `find_suite_by_id` is the step that uses rule 4.2
- `readEnvelope_unknown`: an envelope whose suite id the profile does not list is skipped

For the receiver's part (`Descriptor/Receiver.lean`), i.e. claim (d), we prove the following for
any hash function and any reading of `spend_pk` (`Alias`):
- `agrees_iff`: `agrees` holds when the part's suites, spending keys and `kem_pk` equal what the
  bytes state, in order, and its `fields`, if stated, are the bytes' other fields
- `commitOk_iff`: the part has a commitment if and only if the address has one, and then it is
  the construction over the bytes, which decode under a form in `over`
- `usePart_sound`: a sender uses a part only if it names the profile's id and states the keys the
  published bytes decode to. With a commitment in the published bytes, a sender uses it only if
  the delivered bytes decode under a form in `over`, their commitment equals the published one,
  the part states that commitment, and the keys are the published and delivered bytes' together
- `usePart_none_of_keys_differ`, `usePart_none_of_commitment_differs`,
  `usePart_none_of_part_commitment_differs`, `usePart_none_without_commitment`: the cases of
  Section 5's last rule, and a part without the published commitment
- `usePart_resolve`: under a commitment, the delivered bytes a sender uses are what spec/lean's
  `resolve` returns with `commitmentOf` as its commitment function. Thus `payCommitted_matches`
  and `pay_found_committed` of `spec/lean/Lists.lean` speak of the same bytes

For the sender's choice (`Descriptor/Sender.lean`), i.e. claim (c), we prove:
- `pick_first`: `pick` returns an entry if and only if it qualifies and every entry before it in
  the receiver's order does not. An entry qualifies when the profile lists its suite in the role
  `default` or `backup`, the sender implements it and does not deny it, and its key passes the
  suite's checks
- `pick_none_iff`: `pick` returns nothing if and only if no entry qualifies
- `pick_qualifies`, `pick_not_denied`, `pick_not_retired`: the entry picked is in the list,
  listed in an active role, implemented, not denied, and its key passes. With rule 4.2's distinct
  ids, its suite is never `retired`
- `pick_eq_chooseSuite`: `pick` equals `chooseSuite` of `spec/lean/Lists.lean` under the
  following translation. A suite is its id bytes. Each suite's KEM is any `PQSAP.KEM` whose public
  keys are byte strings (`ByteKEM`, `byteAgile`). A list entry `(id, pk)` is the dependent pair
  `Sigma.mk id pk` (`toEntry`). The sender's `supports` is "the profile lists it in an active
  role and the policy implements it", `deny` and `keyOk` are the policy's, and the spending
  policy is any (`toSender`)
- `profile_pay_suite`, `profile_pay_not_denied`, `profile_no_payment_if_all_denied`,
  `profile_pay_found`: spec/lean's `pay_eq`, `pay_not_denied`, `no_payment_if_all_denied` and
  `pay_found` for a profile's sender. A payment is made under the suite `pick` chooses and never
  under a denied suite, and none is made when every listed suite is denied. A payment is found
  and spendable by the receiver given each listed suite's KEM correctness and the AEAD's
- `senderChoice_sound`: the sender picks from the suites of a part `usePart` accepted
- `optionAllows_sound`: a sender that follows the option rule uses the profile only if the
  receiver's current entry sets the bit and, once it considers a forgery of the entry possible,
  an entry read before also set it or it authenticated the change

For the encodings and hashes we prove:
- `pointOk_shape`: a byte string that passes the secp256k1 check has 33 bytes and the tag `0x02`
  or `0x03`. `generator_ok`: the generator's x-coordinate passes with either tag.
  `zero_not_point`, `five_not_point`, `p_not_point`, `tag4_not_point`, `short_not_point`: `x = 0`
  and `x = 5` (whose `x^3 + 7` is not a square), `x = p`, the tag `0x04` and 32 bytes fail
- `sha256_abc`, `sha256_two_blocks`, `sha256_empty`: SHA-256 of `abc`, of the 56-byte message
  of FIPS 180-4's two-block example, and of the empty string are the standard's digests.
  `sha256_length`, `compress_length`: every digest has 32 bytes
- `keccak256_length`, `sha3_256_length`, `idOf_length`: keccak256's and SHA3-256's outputs, thus
  every id, have 32 bytes, whatever the input

For the ids (`Descriptor/Jcs.lean`), we prove:
- `jcs_obj_sorted`: JCS writes an object as its members, each its name, a colon and its value's
  text, every member once (a permutation of the object's members) and sorted by the names'
  UTF-16 code units, as RFC 8785 asks. For the ASCII names of Section 1 this is the bytes' order
- `sortMembers_sorted`, `sortMembers_perm`, `unitsLe_trans`, `unitsLe_total`: the order and the
  sort behind it
- `jcs_arr`: an array keeps its elements' order

For the sizes (`Descriptor/Sizes.lean`), we prove that the sizes of five KEM descriptors are the
byte lengths of `spec/kem`'s specifications. A descriptor states `pk`, `sk`, `ct` and `ss`, and
the bytes of `seeded_inputs`' `keygen` and `encaps` where it has them. We write these as Lean
values (`mlkem768Stated` and so on) and prove:
- `mlkem768_sizes`, `mlkem1024_sizes`: ML-KEM-768's 1184, 2400, 1088, 32, 64 and 32 bytes and
  ML-KEM-1024's 1568, 3168, 1568, 32, 64 and 32 bytes are FIPS 203's Table 3 in `spec/kem`
  (`ekLen`, `dkLen`, `ctLen`, `ssLen` of `KemSpec.MLKEM.Params`) and the coins of
  `KemSpec.MLKEM.sizes` (`d || z` and `m`)
- `mlkem_keyGen_lengths`, `mlkem_encaps_lengths`, `mlkem_decaps_lengths`: `spec/kem`'s
  `MLKEM.keyGen`, `MLKEM.encaps` and `MLKEM.decaps` return a result only on inputs of these
  lengths, for any parameter set
- `xwing_sizes`: X-Wing's 1216, 32, 1120, 32, 32 and 64 bytes are `KemSpec.XWing.sizes` (the
  encapsulation key, the seed that is the decapsulation key, the ciphertext, and the coins), and
  32 bytes for `ss`. `xwing_ss` states that `spec/kem`'s combiner asks SHA3-256's sponge for
  `ss` bytes, and `xwing_concat` that the key and the ciphertext are ML-KEM-768's followed by
  X25519's
- `x25519_sizes`: X25519's six sizes are RFC 7748's `(bits + 7) / 8` bytes, and
  `x25519_output_size`, `x25519_publicKey_size`, `x25519_sharedSecret_size` that every output of
  `spec/kem`'s X25519 has that many bytes, i.e. a public key, a ciphertext (the ephemeral public
  key) and a shared secret
- `frodo640Salted_sizes`: FrodoKEM-640-AES (salted)'s 9616, 19888, 9752 and 16 bytes are
  `pkBytes`, `skBytes`, `ctBytes` and `lenSec` of `KemSpec.Frodo.frodo640 false .aes`, and
  `frodo640_salt` that eFrodoKEM-640's ciphertext is 32 bytes shorter. The descriptor states no
  `seeded_inputs`, while `spec/kem`'s key generation and encapsulation take 64 and 48 random
  bytes

We also prove `readU16_u16be`, `readU16_lt`, `takeN_append`, `takeN_append_of_length`,
`takeN_sound`, `take_prefixes`, `take_append_prefix`, `nodupB_iff`, `incomparableB_sound`,
`pairsSeparatedB_sound`, `separatedB_sound`, `lead_of_fits`, `mem_short`,
`decodeAddress_sound`, `suiteCtFn_none`, `suite_eq_of_id` and `validKem_eq`.

## What the differential checks

The executable reads the descriptors in the format of the current draft, and `differential.py`
and its records predate it. A run against `checklist/kitlib.py` in the new format is pending; we
record it here once every case agrees. Besides the verdicts, ids and sizes of the earlier runs,
the executable now prints, for the inputs `differential.py` gives it:
- the digests of `hashOf` (SHA-256, SHA3-256, keccak256) next to Python's, and SHA3-256 and
  keccak256 next to `spec/kem`'s sponge (`digests`)
- the decoding of byte strings under a list rule (width, reserved ids, known keys), for the
  agility part's list vectors (`lists`)
- the secp256k1 check on byte strings (`points`)
- the receiver's checks for every profile with an address, with the reader's list rules
  (`ctxOf`) and the commitment's hash computed in Lean

The last record, `bench/results/2026-12-17-descriptor-lean-3.json` (at commit `6d09267`), is of
the former format: 74 cases agreed, the 11 ids equaled `vectors.json`'s and kitlib's, the 11
canonical texts equaled `vectors.json`'s byte for byte, and Lean's keccak256 equaled
`spec/kem`'s sponge on all 14 inputs. Its three cases apart, where the draft and kitlib.py read
a descriptor differently (a keccak256 commitment, a receiver's part without its commitment, a
size written `32.0`), are settled by the current draft: keccak256 is a commitment hash kitlib.py
computes, a part carries the commitment if and only if the address has one, and a number written
with a fraction is rejected before schema validation.

On descriptors converted by hand to the current format, the executable finds the wallet and the
two Railgun profiles valid, decodes the 5 receiver vectors' bytes, and fails each new rule on a
case written to break it. These runs are not recorded.

## Readings chosen

Where the draft can be read more than one way, the Lean statement takes the reading below.

1. a valid KEM descriptor's id (rules 2.3, 3.4, 4.3) is an id in the registry whose identified
   part passes the schema and rules 2.1 to 2.4, with its components checked the same way. Claims
   do not enter, since they are outside the id. `validKem` bounds the depth by the registry's
   size, thus a cycle of components is never valid. kitlib.py asks only that the id be among its
   files, and on the inputs the two agree
2. rule 3.3 is checked as written, `1 + take`. The construction `value || hash(...)[0..take]` is
   `len(value) + take` bytes, so the two agree only for a one-byte `value`, and the schema allows
   a longer one. We also read rule 3.3 as asking for a non-empty `over`, as kitlib.py does
3. we read rule 3.4's "a form carries `kem_pk`" as saying that some form has a `kem_pk` field,
   and that every `kem_pk` field has the KEM's `pk` length
4. the envelope's `ct` for `kem_ct` is the ciphertext length of the KEM whose key the receiver
   lists, i.e. the `listed_component`'s KEM when a suite names one. For Railgun's suite `0xf1`
   that is ML-KEM-768's 1088 bytes. Note that the hybrid's ciphertext is 1152 bytes
5. `keysOf` reads the receiver's part from the bytes. `suites`, `spending`, `kem_pk` and
   `commitment` have the draft's meanings, and every other `bytes` field is one of the part's
   `fields`. The draft cannot say that a `bytes` field is the spending key of a given spending
   scheme. kitlib.py reads `spend_pk` as the spending list `[(0x01, spend_pk)]`, and the vectors'
   parts for version 1 meta-addresses follow it. The Lean functions take this as a parameter
   (`Alias`), and the executable uses kitlib's reading (`kitAlias`). With `noAlias`, i.e. the
   draft as written, those two vectors would fail rule 5.2
6. for rule 5.2, the part's `suites`, `spending` and `kem_pk` equal what the bytes state, in
   order, and a member the bytes do not state is absent from the part. If the part states
   `fields`, it equals the bytes' other fields
7. under a commitment in the published bytes (Railgun's `address-v2`), the keys are the published
   bytes' fields and the delivered bytes' keys together (`merge`)
8. a `rest` field without `allow_empty` may be empty only if it has no `min` or `min` is 0, and
   one with `allow_empty: false` may not be empty (`restOk`)
9. a decoder checks the first byte of every `commitment` field against the commitment's `value`,
   wherever the field sits in a form. In a profile without a commitment, a `commitment` field is
   opaque bytes and leads no form
10. a reader picks a list's rule by the field's name: `suites` under the agility part has ids
    `suite_id_bytes` wide, `reserved_ids`, and each listed suite's key of its listed KEM's `pk`
    length with no encoding; `spending` has one-byte ids, `reserved_spending_schemes`, and each
    spending scheme's key; any other `list` field, and `suites` without the agility part, has
    one-byte ids and no reserved or known id (`ctxOf`)
11. under the agility part, the ciphertext as one field per component must fit every suite's
    KEM, since the envelope does not change with the suite (`ruleCt`)
12. a pointer's "different part" is a different `part` value. Thus with one part, where no field
    names a part, every pointer fails (`rulePointer`)
13. a profile under `kem` or an extension has an `address`, as Section 5 needs one. We check
    this with the `channel` rule (3.channel)
14. a member of `profile` outside the base that is not an object fails the reading, and an
    object member other than `agility` fails rule 3.0. A reader that implements other
    extensions would accept theirs
15. `experimental_ids` compares ids as big-endian numbers of `suite_id_bytes` bytes, and a
    reserved id of another length is never in the range (4.experimental)
16. `mandatory_suites` is checked only as listed suites (4.5). That every implementation
    encapsulates to and decapsulates from each is not checkable from a profile
17. rule 5.1 does not check the suite ids' width, since rule 5.2 compares them with the bytes,
    whose list decoding does
18. the key source's profiles are distinct as a rule (3.channel), whether or not the schema
    states `uniqueItems`
19. for Section 1, `-0` is the integer 0, as Python's `json` reads it. The parser rejects a
    duplicate member name, as I-JSON requires, while Python's `json` keeps the last one

Readings 2, 3, 7, 8, 9, 12, 13, 14 and 16 of the former list are fixed by the current draft and
left the list: the ciphertext field (one `kem_ct` field, or one field per component), prefix-free
forms as a MUST, the list's id width and its rejections in the decoder, the commitment field's
first byte, a part's commitment if and only if the address has one, unknown suite ids allowed in
a part, the roles in the sender's choice, and numbers written with an exponent.

## Where the draft and kitlib.py disagree

We leave both files as they are and list the differences here:
- kitlib.py reads `spend_pk` as spending scheme `0x01` in every profile (reading 5), which the
  draft cannot state
- the differences with kitlib.py in the current format are listed here after the differential
  run

## Not done here

- JCS: the escaping of strings and the decimal form of integers are checked by running only, and
  `jcs` is stated on Section 1's subset. A floating point number, a negative integer or one of
  `2^53` or above has no id here, while RFC 8785 would encode it
- keccak256 and SHA3-256: no theorem states that they are Keccak-256 and SHA3-256. They are
  `spec/kem`'s sponge, and the run checks them on known answers. `spec/kem`'s squeeze is a loop
  that a proof cannot unfold, thus both take its one step for 32 bytes (`lanesToBytes`), and the
  run checks that they agree with the sponge
- SHA-256: no theorem states that `sha256` is SHA-256 beyond the three examples of FIPS 180-4.
  The run checks it against Python's `hashlib`
- secp256k1: `pointOk` takes `c^((p+1)/4)` as the square root of `c`, which finds a root of every
  square because `p` is a prime with `p = 3 (mod 4)`. We prove neither that `p` is prime nor that
  the check accepts exactly the curve's x-coordinates. The theorems are on six examples
- sizes: three KEM descriptors (Railgun ECDH and the two Railgun hybrids) have no specification
  in `spec/kem`, and their sizes are checked only by rules 2.1 and 2.3. For ML-KEM, X-Wing and
  FrodoKEM the theorems are on the lengths the specifications state and on the inputs their
  functions accept. No theorem states that their keys, ciphertexts and shared secrets come out
  of those lengths. X25519's outputs do (`x25519_output_size`). The secp256k1 ECDH KEM and the
  ERC-8441 hybrids have no specification in `spec/kem`
- schemas: the schema checks are a translation of the JSON Schemas by hand, and are not proved
  equivalent
- hex: `toHex` and `hexToBytes?` are not proved inverse
- the envelope: `split` splits one part's fields, and no theorem speaks of an envelope over
  several parts or follows a pointer. `readEnvelope` reads a one-part envelope under the agility
  part. A relabeled envelope, whose `kem_ct` and `rest` split differently under another suite id,
  is left to the binding and the match, which the Lean statement does not model
- the channel: the sender's rules (the counter, the window, the ratchet, the suite of the
  channel's opening, the key's derivation) are text in a profile and are not checked
- options: `optionAllows` states the option rule for one entry and its history, and is not tied
  to spec/lean's `pay`
- steps 4 and 5 of Section 6 (encapsulation, derivations, sealing, the one-time address, writing
  the envelope into the channel) are text in a profile, and spec/lean's `pay` models them
  abstractly
- the members without a rule (`order`, `deny`, `canary`, `pause`, `retention`) are read but not
  checked, and kitlib.py's `checklist_rules` (the checklist's steps 4, 8, 10 and 11) are outside
  the draft and outside this package
