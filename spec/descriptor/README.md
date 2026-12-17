# A Lean specification of the delivery descriptor draft

## TLDR;

In this README we describe a Lake package that states the delivery descriptor draft
(`erc/erc-delivery-descriptor.md`) in Lean 4 (v4.36.0, core only) and imports the suites draft's
model in `spec/lean` by path. It has no other dependency.

We TL;DR:
- define Lean types for the three formats (`kem/v1`, `delivery-profile/v1`, `receiver/v1`)
- state the constraints of Section 1 and of the JSON Schemas, and every numbered rule of Sections
  2 to 5, as `Bool`-valued checks
- write the address forms, the list encoding, the envelope, the receiver's part and the sender's
  choice of Section 6 as functions, and prove theorems about them
- run the checks on the draft's vectors and the kit's descriptors with an executable, and compare
  its verdicts with `checklist/kitlib.py` in `differential.py`

## Building and checking

```
lake --dir spec/descriptor build          # the library, the axiom check and the executable
python3 -I spec/descriptor/differential.py [--record PATH]
```

`lake build` builds the `Checks` library, which fails if any declaration of the `Descriptor`
library depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`, or if the
kernel's checking is turned off. Thus no proof uses `sorry` or `native_decide`. Every proof on
concrete values uses `decide`.

## Modules

| module | what it holds |
|---|---|
| `Descriptor/Bytes.lean` | byte strings as `List UInt8`, `u16be`, taking a prefix, the `0x` hex form, a duplicate check |
| `Descriptor/Types.lean` | the three formats and the receiver's part; the registry of KEM descriptors by id |
| `Descriptor/Schema.lean` | the schemas' constraints beyond a value's shape (text, patterns, ranges, `oneOf`, `if`/`then`) |
| `Descriptor/Rules.lean` | the rules of Sections 2, 3 and 4 |
| `Descriptor/Forms.lean` | the list encoding, the address forms and "the first form that fits"; claim (a) |
| `Descriptor/Envelope.lean` | splitting and joining an envelope, reading one under the agility part; claim (b) |
| `Descriptor/Receiver.lean` | the keys a receiver's bytes state, the rules of Section 5, what a sender does with a part; claim (d) |
| `Descriptor/Sender.lean` | the sender's choice of Section 6 and its translation to spec/lean's `chooseSuite`; claim (c) |
| `Descriptor/Examples.lean` | the wallet and Railgun profiles' address forms, and rule 3.2's advice on them |
| `Descriptor/Json.lean` | reading descriptors with core's `Lean.Data.Json`, and Section 1's checks on raw JSON |
| `DescriptorChecks/Axioms.lean` | the axiom check |
| `Differential.lean` | the executable |
| `differential.py` | the comparison with `checklist/kitlib.py`, and the record |

## Rules and their Lean names

A descriptor is valid when it reads (`Descriptor/Json.lean`), passes `section1`, passes its
format's schema check, and passes every rule below.

| draft | statement | Lean |
|---|---|---|
| 1 | no floating point number, integers in `[0, 2^53)`, ASCII member names | `Read.section1` |
| 1 | byte strings are `0x` and lowercase hex, two digits per byte | `hexToBytes?`, `Read.bytes` |
| 1 | a member the format does not define is rejected | `Read.obj` |
| 1 | I-JSON, i.e. no duplicate member name | core's `Json.parse` |
| 1 | validates against its format's schema | the readers in `Read`, and `schemaKemDoc`, `schemaProfileDoc`, `schemaPart` |
| 2 table | a hybrid has a `combiner` | `kemTable` |
| 2.1 | every size is a positive integer | `rule21` |
| 2.2 | `level` is set if and only if `post_quantum` | `rule22` |
| 2.3 | a hybrid's components, post-quantum, level and concatenated sizes | `rule23`, `rule23With`, `validKem` |
| 2.4 | a primitive has no `components` and no `combiner` | `rule24` |
| 2 claims | a claim has a property, a status and a source; `proved-here` names the files | `kemClaims`, `claimOk` |
| 3 | one of `kem` and `agility`, and not both | `rule30` |
| 3.1 | envelope names distinct; one field, `kem_ct`, of length `ct`; `rest` only last | `rule31` |
| 3.2 | form names distinct | `rule32` |
| 3.2 | a reader decodes under the first form that fits | `decodeAddress` |
| 3.2 | a profile SHOULD start its forms with distinct fixed values (reported apart from the verdict) | `separatedB`, `Separated` |
| 3.3 | `over` names forms; a `commitment` field is `1 + take` bytes | `rule33` |
| 3.4 | with `kem`, a valid KEM; a form carries `kem_pk` of its `pk` length; no `suite_id` | `rule34` |
| 3.5 | with `agility`, Section 4 | `rule41` to `rule45` |
| 3 | the commitment construction | `commitmentOf` |
| 4.1 | the envelope's first field is `suite_id`, `suite_id_bytes` long | `rule41` |
| 4.2 | suite ids distinct, `suite_id_bytes` long, none reserved | `rule42` |
| 4.3 | each suite's `kem` is a valid KEM's id, with that KEM's name | `rule43` |
| 4.4 | `listed_component` is a component; address components' fields have its `pk` length | `rule44` |
| 4.5 | mandatory suites listed; `binding` and `unknown_suite` stated; a form carries `suites` | `rule45` |
| 5 table | the part names the profile's id; `suites` under agility, `kem_pk` under one KEM | `recTable` |
| 5.1 | suite ids are the profile's; keys of the listed KEM's `pk` length | `rule51` |
| 5.2 | the part is what the receiver's bytes decode to | `rule52`, `agrees`, `keysOf` |
| 5.3 | a commitment is the profile's construction over those bytes | `rule53` |
| 5 | a sender does not use a part whose keys or commitment differ | `usePart` |
| 6 | steps 1 to 3 | `usePart`, `pick`, `senderChoice`, `senderKey` |

`kemChecks`, `profileChecks` and `receiverChecks` list the rules of one descriptor by number.

## What is proved

For the list encoding and the address forms (`Descriptor/Forms.lean`), i.e. claim (a), we prove:
- `decodeList_encode`: a list of fewer than 256 entries with keys shorter than 65536 bytes,
  followed by any bytes `t`, decodes to itself and `t`
- `decodeList_sound`: what `decodeList` reads re-encodes to the bytes it consumed
- `decodeListExact_encode`, `decodeListExact_trailing`, `decodeListExact_sound`: as a whole
  byte string, the list decodes what it encodes and rejects trailing bytes
- `decodeFields_encode`, `decodeFields_sound`: the same for any form's fields (`value`, `bytes`
  and `list`), with `Fits` stating which values fit a form
- `decodeForm_encode`, `decodeForm_trailing`, `decodeForm_sound`: a form decodes what it
  encodes, rejects trailing bytes, and its decoding re-encodes to the bytes
- `at_most_one_fits`: if every two forms start with fixed values neither of which is a prefix of
  the other (`Separated`), at most one form fits a byte string
- `decodeAddress_iff`: under `Separated`, the first form that fits is the only form that fits
- `decodeAddress_perm`: under `Separated`, the result does not depend on the forms' order
- `incomparable_single`: one-byte values that differ meet the hypothesis
- `distinct_values_not_enough`: values that differ but where one is a prefix of the other
  (`0x01` and `0x0102`) do not meet it, and the bytes `0x0102` fit both forms
- `railgun_forms_separated`, `railgun_forms_any_order`: Railgun's forms meet the hypothesis
- `wallet_forms_not_separated`, `wallet_overlap`, `wallet_overlap_first`,
  `wallet_overlap_reordered`, `wallet_v3_accepts_version_1`: the wallet profile's `meta-v3`
  starts with the opaque `commitment` field, 31 bytes fit both `meta-v2` and `meta-v3`, and which
  form a reader takes depends on the order

For the envelope (`Descriptor/Envelope.lean`), i.e. claim (b), we prove:
- `split_sound`: an envelope splits into the profile's fields and they join back to the same
  bytes
- `split_join`: fields of the right lengths join to bytes that split back into them
- `envFits_names`, `envFits_mem`: the split fields have the profile's names in order and their
  lengths
- `split_first_suite_id`: under rule 4.1 the first field is `suite_id`, `suite_id_bytes` long
- `split_kem_ct`: under rule 3.1 the envelope has a `kem_ct` field of length `ct`
- `readEnvelope_sound`: reading under the agility part gives a listed suite, the suite id first,
  and `kem_ct` of that suite's `ct` length (`suiteCt`, the listed KEM's ciphertext length)
- `readEnvelope_join`: with rule 4.2's distinct ids, an envelope written for a listed suite reads
  back as that suite and its fields, and `find_suite_by_id` is the step that uses rule 4.2
- `readEnvelope_unknown`: an envelope whose suite id the profile does not list is skipped

For the receiver's part (`Descriptor/Receiver.lean`), i.e. claim (d), we prove the following for
any hash function and any reading of `spend_pk` (`Alias`):
- `agrees_iff`: `agrees` holds when the part's suites, spending keys and `kem_pk` equal what the
  bytes state, in order, and its `fields`, if stated, are the bytes' other fields
- `usePart_sound`: a sender uses a part only if it names the profile's id and states the keys the
  published bytes decode to. With a commitment in the published bytes, a sender uses it only if
  the delivered bytes decode under a form in `over`, their commitment equals the published one,
  the part states no other commitment, and the keys are the published and delivered bytes'
  together
- `usePart_none_of_keys_differ`, `usePart_none_of_commitment_differs`,
  `usePart_none_of_part_commitment_differs`: the three cases of Section 5's last rule
- `usePart_resolve`: under a commitment, the delivered bytes a sender uses are what spec/lean's
  `resolve` returns with `commitmentOf` as its commitment function. Thus `payCommitted_matches`
  and `pay_found_committed` of `spec/lean/Lists.lean` speak of the same bytes

For the sender's choice (`Descriptor/Sender.lean`), i.e. claim (c), we prove:
- `pick_first`: `pick` returns an entry if and only if it qualifies and every entry before it in
  the receiver's order does not. An entry qualifies when the profile lists its suite, the sender
  implements it and does not deny it, and its key passes the suite's checks
- `pick_none_iff`: `pick` returns nothing if and only if no entry qualifies
- `pick_qualifies`, `pick_not_denied`: the entry picked is in the list, listed, implemented, not
  denied, and its key passes. In particular it is never denied
- `pick_eq_chooseSuite`: `pick` equals `chooseSuite` of `spec/lean/Lists.lean` under the
  following translation. A suite is its id bytes. Each suite's KEM is any `PQSAP.KEM` whose public
  keys are byte strings (`ByteKEM`, `byteAgile`). A list entry `(id, pk)` is the dependent pair
  `Sigma.mk id pk` (`toEntry`). The sender's `supports` is "the profile lists it and the policy
  implements it", `deny` and `keyOk` are the policy's, and the spending policy is any
  (`toSender`)
- `profile_pay_suite`, `profile_pay_not_denied`, `profile_no_payment_if_all_denied`,
  `profile_pay_found`: spec/lean's `pay_eq`, `pay_not_denied`, `no_payment_if_all_denied` and
  `pay_found` for a profile's sender. A payment is made under the suite `pick` chooses and never
  under a denied suite, and none is made when every listed suite is denied. A payment is found
  and spendable by the receiver given each listed suite's KEM correctness and the AEAD's
- `senderChoice_sound`: the sender picks from the suites of a part `usePart` accepted

We also prove `readU16_u16be`, `readU16_lt`, `takeN_append`, `takeN_sound`, `nodupB_iff`,
`incomparableB_sound`, `separatedB_sound`, `separated_perm`, `lead_of_fits`,
`decodeAddress_sound`, `decodeAddress_none_iff` and `validKem_eq`.

## What the differential checks

`differential.py` builds the package, then runs the executable and `kitlib.py` on these inputs:
- the 8 KEM descriptors and 3 profiles in `checklist/descriptors/`, each read from its file
- the 20 invalid descriptors of `vectors.json`
- the 5 receiver's parts of `vectors.json`, each with the receiver's bytes (`meta`) it comes from
- 38 receiver's parts changed in one place each (suites reordered or dropped, a key changed, a
  suite id the profile does not list, spending keys changed or dropped, another commitment, an
  id no profile has), which both sides must reject

For each case it compares the verdict, the format verdict (Lean's reading, Section 1 and schema
checks against the `jsonschema` package's errors), and, where both sides read the descriptor,
the set of failing rules (kitlib's checks mapped to the draft's numbers in `EXACT` and
`PATTERNS`). For each receiver it compares the decoded part (form, suites, spending keys) and,
for the vectors, the decoded part with the vector's part. The executable also checks that each
`canonical` text of `vectors.json` is the identified part of its file, and that the forms in
`Descriptor/Examples.lean` are the files'. The ids are taken from `vectors.json` by file. The
commitment's digest comes from Python's `hashlib` (and kitlib's keccak256). The script passes
the digests to the executable, which checks the construction around them (`commitmentOf`).

Three more cases are run and recorded apart from the pass, because the draft and kitlib.py read
them differently (see below). These are the wallet profile with a keccak256 commitment, a
receiver's part without its commitment, and a KEM descriptor with a size written `32.0`.

The record of a run is `bench/results/2026-12-17-descriptor-lean.json`.

## Readings chosen

Where the draft can be read more than one way, the Lean statement takes the reading below.

1. a valid KEM descriptor's id (rules 2.3, 3.4, 4.3) is an id in the registry whose identified
   part passes the schema and rules 2.1 to 2.4, with its components checked the same way. Claims
   do not enter, since they are outside the id. `validKem` bounds the depth by the registry's
   size, thus a cycle of components is never valid. kitlib.py asks only that the id be among its
   files, and on the inputs the two agree
2. we read rule 3.1's "one field, `kem_ct`, has length `ct`" as saying that one field has length
   `ct` and that this field is named `kem_ct`
3. we read rule 3.2's advice, "distinct fixed values", as values neither of which is a prefix of
   the other. Note that values that differ can still both fit (`distinct_values_not_enough`).
   The advice is a SHOULD, thus it is reported apart from the verdict
4. rule 3.3 is checked as written, `1 + take`. The construction `value || hash(...)[0..take]` is
   `len(value) + take` bytes, so the two agree only for a one-byte `value`, and the schema allows
   a longer one. We also read rule 3.3 as asking for a non-empty `over`, as kitlib.py does. A
   `commitment` field in a profile without a commitment member is not checked, as in kitlib.py
5. we read rule 3.4's "a form carries `kem_pk`" as saying that some form has a `kem_pk` field,
   and that every `kem_pk` field has the KEM's `pk` length
6. the envelope's `ct` is the ciphertext length of the KEM whose key the receiver lists, i.e. the
   `listed_component`'s KEM when a suite names one. For Railgun's suite `0xf1` that is
   ML-KEM-768's 1088 bytes. Note that the hybrid's ciphertext is 1152 bytes
7. the list's `id(1)` is one byte, as written, whatever `suite_id_bytes` is. Thus a profile with
   `suite_id_bytes` above 1 cannot carry its suite ids in a `list` field
8. a byte string fits a `list` field when it has the encoding's syntax. The suites draft's other
   list rules (a count of at least 1, distinct and unreserved ids, known keys' lengths) are rule
   5.1 on the receiver's part. kitlib.py does the same
9. a `commitment` field is opaque `bytes` when decoding, i.e. its first byte is not compared with
   the commitment's `value`. Thus the wallet profile's `meta-v3` accepts any 31 bytes, and the
   wallet profile does not follow rule 3.2's advice (`Descriptor/Examples.lean`). Comparing the
   first byte would make `meta-v3` start with the fixed value `0x03`
10. `keysOf` reads the receiver's part from the bytes. `suites`, `spending`, `kem_pk` and
    `commitment` have the draft's meanings, and every other `bytes` field is one of the part's
    `fields`. The draft cannot say that a `bytes` field is the spending key of a given spending
    scheme. kitlib.py reads `spend_pk` as the spending list `[(0x01, spend_pk)]`, and the vectors'
    parts for version 1 meta-addresses follow it. The Lean functions take this as a parameter
    (`Alias`), and the executable uses kitlib's reading (`kitAlias`). With `noAlias`, i.e. the
    draft as written, those two vectors would fail rule 5.2
11. for rule 5.2, the part's `suites`, `spending` and `kem_pk` equal what the bytes state, in
    order, and a member the bytes do not state is absent from the part. If the part states
    `fields`, it equals the bytes' other fields
12. for rule 5.3, a stated commitment is the construction over the bytes, and the bytes fit a form
    in `over`. A part without a commitment passes, since the table marks it OPTIONAL
13. rule 5.1 makes a part that lists a suite outside the profile invalid, while Section 6's
    `unknown_suite` rule has a sender skip such an entry. We treat rule 5.1 as a validity check
    of the part. `usePart` follows Section 5's last rule (keys and commitment), and `pick` skips
    the entry
14. the draft's Section 6 says nothing of a suite's `role`. Thus `pick` may choose a `retired`
    suite that the receiver lists
15. under a commitment in the published bytes (Railgun's `address-v2`), the keys are the published
    bytes' fields and the delivered bytes' keys together (`merge`)
16. for Section 1, core's JSON parser reads `1e2` as the integer 100. Thus a float written with an
    exponent and no fraction passes `section1`, while `1.0` and `32.0` fail it. Note that core's
    parser rejects a duplicate member name, Python's `json` keeps the last one, and kitlib.py
    does not check for duplicates

## Where the draft and kitlib.py disagree

We leave both files as they are and list the differences here:
- the draft allows a commitment hash `keccak256`, and kitlib.py rejects it ("a commitment hash
  the kit computes"), since hashlib has no keccak256. The wallet profile with a keccak256
  commitment is valid in Lean and invalid in kitlib.py
- the draft marks a part's `commitment` OPTIONAL, and kitlib.py's `check_receiver` requires it
  whenever the profile's commitment is over the form the bytes fit. A vector's part without its
  commitment is valid in Lean and invalid in kitlib.py
- kitlib.py reads `spend_pk` as spending scheme `0x01` in every profile (reading 10), which the
  draft cannot state
- kitlib.py ignores a part's commitment when the bytes fit a form outside `over`, and Lean
  rejects a stated commitment there. No input exercises this
- kitlib.py's `check_receiver` handles only profiles with the agility part, and does not check
  `kem_pk` or `fields`. No input exercises this
- for a size written `32.0`, jsonschema counts it as an integer, kitlib.py rejects the descriptor
  when it computes the id, and Lean rejects it in Section 1. The verdicts agree

## Not done here

- ids: RFC 8785 and keccak256 are not computed, and the ids are taken from `vectors.json`. They
  come later in the main tree, from `spec/kem`'s Keccak
- sizes against `spec/kem`: the KEM descriptors' sizes are not yet theorems about the byte
  lengths of `spec/kem`'s specifications
- hashes: the commitment's hash is a parameter, and the differential's digests come from Python
- schemas: the schema checks are a translation of the three JSON Schemas by hand. They agree with
  the `jsonschema` package on the 77 inputs of the differential, but they are not proved
  equivalent
- hex: `toHex` and `hexToBytes?` are not proved inverse
- steps 4 and 5 of Section 6 (encapsulation, derivations, sealing, the one-time address, writing
  the envelope into the channel) are text in a profile, and spec/lean's `pay` models them
  abstractly
- the members without a numbered rule (`order`, `deny`, `canary`, `pause`, `max_active_suites`,
  the roles, `experimental_ids`) are read but not checked, and kitlib.py's `checklist_rules`
  (the checklist's steps 4, 8, 10 and 11) are outside the draft and outside this package
