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
- state the constraints of Section 1 and of the JSON Schemas, and every rule of the draft (A1 to
  A11) and of the agility part (B1 to B6), as `Bool`-valued checks labeled as `checklist/kitlib.py`
  and the vectors label them
- read JSON with a parser that keeps how a number was written, so that `32.0` and `3.2e1` are
  rejected as rule A1 asks. It also rejects a sign (`-0` included), a duplicate member name and
  a `\u` escape of a lone surrogate
- write the address forms (prefix-free, decoded under the one form whose leading value matches),
  the list encoding with its widths and rejections, the envelope over its parts, the receiver's
  part and the sender's choice as functions, and prove theorems about them
- check the `sec1-compressed-secp256k1` encoding and compute SHA-256, SHA3-256 and keccak256 for
  the commitment, in Lean core
- compute the ids of Section 1 (RFC 8785 and keccak256, the latter from `spec/kem`), a third
  implementation after `checklist/kitlib.py` and the JavaScript of the draft's assets
- state the sizes of five KEM descriptors as Lean values, and prove that they are the byte
  lengths of `spec/kem`'s specifications
- run the checks on both vectors files and the kit's descriptors with an executable, and compare
  its verdicts, rules, decodings, ids and sizes with `checklist/kitlib.py` in `differential.py`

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
| `Descriptor/Schema.lean` | the schemas' constraints beyond a value's shape (text, patterns, ranges, `minItems`, `uniqueItems`, `allOf`, `if`/`then`) |
| `Descriptor/Rules.lean` | the rules A2 to A11 and B1 to B5, `kem`, `claims` and `agility` on descriptors, and what a reader checks while it decodes |
| `Descriptor/Forms.lean` | the list encoding and its rules, the address forms, prefix-free forms and the form a reader decodes under; claim (a) |
| `Descriptor/Envelope.lean` | splitting and joining an envelope with `rest`, `min` and `allow_empty`, reading it from its parts or under the agility part; claim (b) |
| `Descriptor/Receiver.lean` | the keys a receiver's bytes state, the rules of a receiver's part, what a sender does with a part; claim (d) |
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
`receiverChecks` list the rules of one descriptor, each with its label. The labels are the
draft's rule names A1 to A11, the agility part's B1 to B6, and `kem`, `claims`, `agility` and
`receiver`, as in `checklist/kitlib.py` (`RULES`) and the vectors. `agility` labels the agility
part's rules that the base draft's Section 4 had. The functions of the former numbered rules
keep their names (`rule21` to `rule24`, `rule30` to `rule34`, `rule41` to `rule45`, `rule51`).

| label | statement | Lean |
|---|---|---|
| A1 | a number has no fraction, no exponent and no sign, and is below `2^53`; member names are ASCII; I-JSON: no duplicate member name, no lone surrogate | `Read.parse`, `Read.section1` |
| Section 1 | byte strings are `0x` and lowercase hex, two digits per byte; a member the format does not define is rejected | `hexToBytes?`, `Read.bytes`, `Read.obj` |
| Section 1 | the identified part, and `id = keccak256(UTF-8(JCS(identified part)))` | `identifiedPart`, `jcs`, `keccak256`, `idOf`, `descriptorId` |
| Section 1 | validates against its format's schema, and `agility` and a part's `suites` against the agility part's | the readers in `Read`, `schemaKemDoc`, `schemaProfileDoc`, `schemaPart` |
| `kem` | Section 2's table and rules 2.1 to 2.4 | `kemTable`, `rule21` to `rule24`, `validKem` |
| `claims` | a claim has a status, a property and a source, and a `proved-here` claim's files exist | `kemClaims`, `profileClaims` |
| A2 | one delivery choice (`kem`, `channel`, or the extension member `agility`), and no other member | `rule30` |
| A2 | a profile under `kem` or an extension has an `address` | `ruleAddress`, the schema |
| A3 | `notification` is a non-empty list of parts with distinct names | `ruleNotification`, the schema |
| A4 | envelope names distinct; lengths positive, `ct` or `rest`; `part` on every field if and only if there is more than one part, naming a part; in each part `rest` only last; `min` (at least 1) and `allow_empty` only on `rest` | `rule31` |
| A4 | a `component` only on a field of length `ct` | `ruleComponent` |
| A4 | the KEM ciphertext is one field `kem_ct`, or one field per component of a hybrid whose `ct` is concatenated, for every KEM the envelope may carry; under `channel`, no field of length `ct` | `ruleCt` |
| A4 | `points_to` sits on an integer-length field and names a field of another part | `rulePointer` |
| A4 | no `suite_id` field without the agility part | `ruleNoSuiteId` |
| A4 | a `rest` is at least `min` bytes (0 without `min`), or empty with `allow_empty` | `restOk`, `split`, `readParts` |
| A5 | forms named and distinct, field names distinct in each form; with more than one form, every form starts with a fixed value (a `value` field, or a `commitment` field whose first byte is the commitment's `value`), and the values are prefix-free | `rule32`, `separatedB`, `Separated` |
| A5 | an `encoding` only on a `bytes` field of the encoding's length | `ruleEncoding` |
| A5 | a `list` field is `suites` under the agility part or `spending`, and a `spending` list needs spending schemes | `ruleLists` |
| A5 | a decoder decodes under the one form whose leading value matches and rejects bytes that do not fit it; it checks a `commitment` field's first byte and each `encoding`; a list has ids `suite_id_bytes` wide for `suites` and 1 byte for `spending`, and empty, duplicate, reserved, a known id's wrong key and trailing bytes are rejected, unknown ids kept | `decodeAddress`, `Ctx.fieldOk`, `encodingOk`, `ListRule`, `decodeList`, `decodeListExact`, `ctxOf` |
| A6 | `channel`: no `address`; its key source's profiles non-empty, distinct ids with a derivation, or a text; `window` at least 1; the payment secret, counter rule and five requirements stated | `ruleChannel` |
| A6 | the key source's profiles are profiles the reader has, none under `channel` | `ruleKeySource` |
| A7 | an option's bit is a bit of its entry, `bit < 8 * bytes` | `ruleOption` |
| A9 | `over` names forms (at least one); a `commitment` field is `1 + take` bytes; no `commitment` field without the commitment | `rule33` |
| A9 | the commitment construction, with `SHA3-256`, `SHA-256` or `keccak256` | `commitmentOf`, `hashOf` |
| A10 | the suites a profile's claim covers are suites of the profile | `ruleClaimSuites` |
| A11 | a spending scheme states its construction and a key of at least 1 byte, of the encoding's length if it has one; no scheme under a reserved id | `ruleSchemes` |
| `kem` | with `kem`, a valid KEM; a form carries `kem_pk`, and every `kem_pk` field has its `pk` length | `rule34` |
| `agility` | the envelope's first field is `suite_id`, `suite_id_bytes` long | `rule41` |
| `agility` | suite ids distinct, `suite_id_bytes` long, none reserved; at least one suite; reserved ids `suite_id_bytes` long | `rule42`, `ruleIds` |
| `agility` | each suite's `kem` is a valid KEM's id, with that KEM's name | `rule43` |
| `agility` | `listed_component` is a component; address components' fields have its `pk` length | `rule44` |
| `agility` | `binding` and `unknown_suite` stated; a form carries `suites` | `rule45` |
| B1 | `experimental_ids` is a range `first` to `last` of ids `suite_id_bytes` long, holding no reserved id | `ruleExperimental` |
| B2 | the suite list: the list encoding of A5 with `suite_id_bytes` wide ids | `suitesRule`, `decodeList` |
| B3 | the sender's choice: the first suite in the receiver's order that is `default` or `backup`, implemented, not denied, with a key that passes | `pick`, `senderChoice` |
| B4 | exactly one `default` suite; `default` and `backup` suites at most `max_active_suites` | `ruleRoles` |
| B5 | mandatory suites are listed suites | `ruleMandatory` |
| `receiver` | the part names the profile's id | `receiverChecks` |
| A6 | a channel profile has no receiver's part | `receiverChecks` |
| A2 | a part has no member other than `profile`, `kem_pk`, `spending`, `fields`, `commitment` and the agility part's `suites`; `suites` only under the agility part, `kem_pk` only under `kem` | `ruleMembers` |
| `kem` | under `kem`, the part's `kem_pk` has the KEM's `pk` length | `ruleKemPk` |
| B6 | under the agility part, the part's suite ids are distinct and `suite_id_bytes` long, at least one | `ruleSuiteIds` |
| B6 | no reserved suite id; a profile suite's key has its listed KEM's `pk` length; other ids allowed | `rule51` |
| A11 | the part's spending keys are under the profile's schemes, distinct, unreserved, of their lengths and encodings | `ruleSpending` |
| A9 | a commitment if and only if the address has one; with the bytes, the construction over them under an `over` form, and otherwise the bytes' `commitment` field | `ruleCommitPresent`, `commitBytesOk`, `commitOk` |
| A5 | the receiver's bytes decode under the profile | `receiverChecks` |
| `receiver` | the part states the keys the bytes state, in their order | `agrees`, `keysOf` |
| sender | a sender does not use a part whose keys or commitment differ | `usePart` |
| sender, A7 | the sender's steps 1 to 3, roles, and options | `usePart`, `pick`, `senderChoice`, `senderKey`, `optionAllows` |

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
- `restOk_short`, `restOk_empty`, `restOk_no_min`, `restOk_sealed`: a non-empty rest shorter
  than `min` is rejected, and so is an empty rest when `min` is positive and `allow_empty` is not
  `true`; without `min` every rest passes, the empty one included; the wallet's `sealed_note`
  (`min` 16, `allow_empty`) is empty or at least 16 bytes
- `readParts_one`: with one part, reading the envelope from its parts is splitting its bytes
- `split_first_suite_id`: under `rule41` the first field is `suite_id`, `suite_id_bytes` long
- `split_kem_ct`: with the ciphertext as one field `kem_ct`, the envelope has it, of length `ct`
- `readEnvelope_sound`: reading under the agility part gives a listed suite, the suite id first,
  and `kem_ct` of that suite's `ct` length (`suiteCt`, the listed KEM's ciphertext length)
- `readEnvelope_join`: with `rule42`'s distinct ids, an envelope written for a listed suite reads
  back as that suite and its fields, and `find_suite_by_id` is the step that uses `rule42`
- `readEnvelope_unknown`: an envelope whose suite id the profile does not list is skipped

For the receiver's part (`Descriptor/Receiver.lean`), i.e. claim (d), we prove the following for
any hash function and any reading of `spend_pk` (`Alias`):
- `agrees_iff`: `agrees` holds when the part's suites, spending keys and `kem_pk` equal those the
  bytes state, in order, wherever the bytes state them, and every entry of its `fields`, if
  stated, is a `bytes` field of the bytes with the same name and value
- `commitOk_iff`: the part has a commitment if and only if the address has one, and then the
  bytes decode under a form; under a form in `over` the part's commitment is the construction
  over the bytes, and under another form it is the bytes' `commitment` field if they have one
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
  listed in an active role, implemented, not denied, and its key passes. With `rule42`'s distinct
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
- `senderChoice_sound`: the sender picks from the suites of a part `usePart` accepted, which are
  the suites the bytes state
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

`differential.py` builds the package, runs the executable and `checklist/kitlib.py` on the same
inputs, and compares them:
- `files`: every KEM descriptor and profile in `checklist/descriptors/`, which both find valid.
  The wallet and Railgun profiles' forms, and the wallet's list rules, equal the Lean values of
  `Descriptor/Examples.lean`
- `base valid`, `base invalid`, `agility valid`, `agility invalid`: the valid and invalid cases of
  `erc/assets/delivery-descriptor/vectors.json` and `erc/assets/agile-kem-suites/vectors.json`,
  descriptors and receiver's parts (each with its profile and, where given, the receiver's bytes)
- `receivers`: the receiver's parts of the base vectors under the wallet profile, with the bytes
  they come from; the bytes decode to the part's keys under the case's form
- `numbers`, `addresses`, `envelopes`, `commitments`, `lists`, `choices`: the other sections of
  both files. A raw text is accepted or rejected (rule A1); bytes decode under a profile's forms to
  the same form and field lengths, or are rejected; an envelope splits into the same fields, from
  one part's bytes or from each part's; the commitment is the same bytes; a list decodes to the
  same entries; the sender picks the same suite
- `extra receivers`: for every form of every profile with an address, bytes that kitlib.py encodes
  and the part they state, the part alone, and the part changed in one place each (a field, a
  key, the suites' order, a reserved or unlisted suite id, `kem_pk`, the spending keys, the
  commitment, the profile's id, a member no draft defines), the bytes one byte short and one
  byte long; and a part under each channel profile
- `extra numbers`, `extra addresses`, `extra envelopes`: raw texts with a number or a member name
  written another way, the extra receivers' bytes as written, shortened, lengthened and with
  another first byte, and envelopes under `railgun-v1`, Railgun's suite `0xf2`, the wallet and
  the blob form
- `points`, `digests`, `keccak256`, `canonical texts`: the secp256k1 check on 13 byte strings,
  `hashOf` on the commitment's inputs under each of the three hashes (next to Python's digests,
  and SHA3-256 and keccak256 next to `spec/kem`'s sponge), keccak256 on three inputs, and the
  canonical text of four JSON texts

For a descriptor or a part it compares the verdict, the format verdict (Lean's reading, Section 1
and schema checks against the jsonschema package's errors), and, when both sides find the format
valid, the set of rules that fail (`kitlib.rule_of` of each failed check against the Lean
labels). A case that names its rule must be rejected by both, with that rule among the rules
that fail, or for its format by both. It also compares the ids and canonical texts of every file
with both vectors files and kitlib.py, the `same_id` texts' ids, and the sizes of
`Descriptor/Sizes.lean` with the files'.

In the current run every case agrees:

| group | cases | agree | disagree |
|---|---|---|---|
| files | 19 | 19 | 0 |
| base valid | 25 | 25 | 0 |
| base invalid | 65 | 65 | 0 |
| agility valid | 9 | 9 | 0 |
| agility invalid | 24 | 24 | 0 |
| receivers | 10 | 10 | 0 |
| numbers | 14 | 14 | 0 |
| addresses | 47 | 47 | 0 |
| envelopes | 24 | 24 | 0 |
| commitments | 3 | 3 | 0 |
| lists | 23 | 23 | 0 |
| choices | 9 | 9 | 0 |
| extra receivers | 134 | 134 | 0 |
| section 1 | 1 | 1 | 0 |
| extra numbers | 15 | 15 | 0 |
| extra addresses | 36 | 36 | 0 |
| extra envelopes | 12 | 12 | 0 |
| points | 13 | 13 | 0 |
| digests | 72 | 72 | 0 |
| keccak256 | 3 | 3 | 0 |
| canonical texts | 4 | 4 | 0 |
| total | 562 | 562 | 0 |

The verdicts agree on all 287 descriptors and parts, the format verdicts on all 287, and the rule
sets on all 257 compared. The decoded keys agree on all 133 parts with bytes. All 467 cases with an
expected verdict meet it on both sides. The 19 file ids equal both vectors files' and kitlib's, the
19 canonical texts equal the vectors' and kitlib's byte for byte, the 3 `same_id` texts have their
ids, Lean's keccak256 equals `spec/kem`'s sponge on the 19 canonical texts, and the 5 KEM sizes
equal the files'. The group `disagreement` is empty (see the section on what the first run found).
The run is recorded in `bench/results/2026-12-22-descriptor-lean.json`, at commit `372a2ab` with a
clean worktree, after the channel profile's claim was extended; `2026-12-21-descriptor-lean.json`
(at `3069a52`) gave the same verdicts. The records before it, up to `bench/results/2026-12-17-descriptor-lean-3.json` (at
`6d09267`), are of the former format.

## Readings chosen

Where the draft can be read more than one way, the Lean statement takes the reading below. On
every input of the differential, kitlib.py takes the same reading.

1. a valid KEM descriptor's id (rule `kem`, and the agility part's suites) is an id in the
   registry whose identified part passes the schema and rules 2.1 to 2.4, with its components
   checked the same way. Claims do not enter, since they are outside the id. `validKem` bounds
   the depth by the registry's size, thus a cycle of components is never valid. kitlib.py asks
   only that the id be among its files
2. we read "a form carries `kem_pk`" (rule `kem`) as saying that some form has a `kem_pk` field,
   and that every `kem_pk` field has the KEM's `pk` length
3. a receiver's part states what its bytes state (`agrees`, `keysOf`): where the bytes state
   `suites`, `spending` or `kem_pk`, the part's equals them, in order, and a member the bytes do
   not state is not compared. A `spend_pk` field states the spending list `[(0x01, spend_pk)]`
   (`kitAlias`; the functions take this as a parameter, `Alias`). The part's `fields`, if
   stated, are `bytes` fields of the form, by name, with the bytes' values
4. under the agility part, a receiver's part lists at least one suite (B6, `ruleSuiteIds`)
5. under a commitment in the published bytes (Railgun's `address-v2`), the keys are the published
   bytes' fields and the delivered bytes' keys together (`merge`)
6. under the agility part, the ciphertext as one field per component must fit every suite's KEM,
   since the envelope does not change with the suite (`ruleCt`)
7. a pointer's "different part" is a different `part` value. Thus with one part, where no field
   names a part, every pointer fails (`rulePointer`)
8. `mandatory_suites` is checked only as listed suites (B5). That every implementation
   encapsulates to and decapsulates from each is not checkable from a profile

The following readings of the former list are fixed by the current draft, its schemas and its
vectors, as kitlib.py implements them, and left the list:
- the commitment field of `1 + take` bytes: the commitment's `value` is one byte (schema)
- the `listed_component`'s ciphertext for `kem_ct` (Railgun's suite `0xf1`, 1088 bytes): the
  agility vectors' envelope cases
- the comparison of a part with its bytes: now reading 3, in kitlib.py's form, where a member the
  bytes do not state is not compared and `fields` may name some of the bytes' fields
- the `rest` field: `min` defaults to 0, and an empty rest passes with `allow_empty` or `min` 0
- a decoder checks a `commitment` field's first byte in every form, and a `commitment` field
  without the address's commitment fails rule A9
- the list's rule by the field's name: only `suites` (under the agility part) and `spending` are
  lists, and any other `list` field fails rule A5
- an `address` for `kem` and an extension, and none for `channel` (schema and rule A2)
- a member of `profile` outside the base is an object (schema), and one other than `agility`
  fails rule A2
- `experimental_ids` compares ids as numbers, and a reserved id of another width fails the
  `agility` rule on reserved ids
- a receiver's suite ids are checked for their width (B6)
- the key source's profiles are distinct (schema `uniqueItems`, and rule A6)
- `-0` is rejected as a number with a sign, and a duplicate member name is rejected by both

## What the first run found in kitlib.py

`differential.py` puts a case where kitlib.py reads a descriptor differently from the draft in the
group `disagreement`, which the pass leaves out. The first run had two such cases, both in
Section 1's reading rules, and both are fixed in `checklist/kitlib.py`:
- member names: Section 1 says that member names are ASCII, and kitlib.py did not check it. The
  wallet profile with a `derivation` member named `not\u00e9` (whose names the schema leaves free)
  was valid for kitlib.py and fails Section 1 in Lean. `kitlib.section1_errors` now rejects it,
  in `loads` and as a format error in `schema_errors`; the case is in the group `section 1`
- a lone surrogate: Section 1 asks for I-JSON (RFC 7493), which excludes a `\u` escape of a lone
  surrogate. `kitlib.loads` accepted the X25519 descriptor's text with the name `X25519 \ud800`,
  and kitlib.py then failed when it encoded the canonical text in UTF-8 for the id. Lean's reader
  rejects the text. Without the check, core's parser would read the escape as U+FFFD and the id
  would be of another text. `kitlib.loads` now rejects it

The draft's Section 1 now says that a reader MUST reject both, and the base vectors' numbers hold
an escaped surrogate pair (accepted), a lone surrogate and a member name outside ASCII (both
rejected), which `crosscheck.mjs` checks too.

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
- the envelope: `readParts` reads each part's fields from that part's bytes, and no function
  follows a pointer; the differential gives the part a pointer locates as its own bytes. The
  theorems on several parts stop at `readParts_one`. `readEnvelope` reads a one-part envelope
  under the agility part. A relabeled envelope, whose `kem_ct` and `rest` split differently under
  another suite id, is left to the binding and the match, which the Lean statement does not model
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
