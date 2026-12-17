# A Lean specification of the delivery descriptor draft

## TLDR;

In this README we describe a Lake package that states the delivery descriptor draft
(`erc/erc-delivery-descriptor.md`) in Lean 4 (v4.36.0, core only). It imports the suites draft's
model in `spec/lean` and the KEM specifications of `spec/kem` by path. It has no other
dependency.

We TL;DR:
- define Lean types for the three formats (`kem/v1`, `delivery-profile/v1`, `receiver/v1`)
- state the constraints of Section 1 and of the JSON Schemas, and every numbered rule of Sections
  2 to 5, as `Bool`-valued checks
- write the address forms, the list encoding, the envelope, the receiver's part and the sender's
  choice of Section 6 as functions, and prove theorems about them
- compute the ids of Section 1 (RFC 8785 and keccak256, the latter from `spec/kem`), a third
  implementation after `checklist/kitlib.py` and the JavaScript of the draft's assets
- state the sizes of five KEM descriptors as Lean values, and prove that they are the byte
  lengths of `spec/kem`'s specifications
- run the checks on the draft's vectors and the kit's descriptors with an executable, and compare
  its verdicts, ids and sizes with `checklist/kitlib.py`, `vectors.json` and the files in
  `differential.py`

## Building and checking

```
lake --dir spec/descriptor build          # the library, the axiom check and the executable
python3 -I spec/descriptor/differential.py [--record PATH]
```

`lake build` builds the `Checks` library, which fails if any declaration of the `Descriptor`
library depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`, or if the
kernel's checking is turned off. Thus no proof uses `sorry` or `native_decide`. Every proof on
concrete values uses `decide` or `rfl`. Of `spec/kem`, the modules here import only
`KemSpec.Keccak`, `KemSpec.Refine` (with ML-KEM, X25519 and X-Wing) and `KemSpec.Frodo`, and
`lake build` builds those in `spec/kem` if they are not built yet.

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
| `Descriptor/Keccak.lean` | keccak256 from `spec/kem`'s Keccak sponge |
| `Descriptor/Jcs.lean` | RFC 8785 (JCS) on Section 1's subset, the identified part, and the ids |
| `Descriptor/Sizes.lean` | five KEM descriptors' sizes, and the theorems that they are `spec/kem`'s |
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
| 1 | the identified part is `kem` of a KEM descriptor and `profile` of a profile | `identifiedPart` |
| 1 | `id = keccak256(UTF-8(JCS(identified part)))` | `jcs`, `keccak256`, `idOf`, `descriptorId` |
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

For the ids (`Descriptor/Keccak.lean`, `Descriptor/Jcs.lean`), we prove:
- `keccak256_length`, `idOf_length`: keccak256's output, thus every id, has 32 bytes, whatever
  the input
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
`Descriptor/Examples.lean` are the files'. The commitment's digest comes from Python's `hashlib`
(and kitlib's keccak256). The script passes the digests to the executable, which checks the
construction around them (`commitmentOf`).

For the ids, the executable computes the canonical text and the id of each of the 11 descriptor
files, and the registry of KEM descriptors and the profiles' ids are these ids. The script
checks:
- each file's id against `vectors.json`'s and kitlib's, and the canonical text against kitlib's
  encoding, byte for byte
- each of the 11 `canonical` texts of `vectors.json` against Lean's text, byte for byte
- the 2 `same_id` texts of `vectors.json`, i.e. X-Wing's and the wallet's identified parts
  written with other whitespace, member order and escapes, against their ids
- 4 more JSON texts against kitlib's encoding. They hold every escape of RFC 8785, characters
  outside ASCII and outside the BMP, names that sort by code unit, nesting, and `2^53 - 1`
- keccak256 of the empty string, of `abc` and of 136 bytes against kitlib's keccak256
- the Lean `keccak256` against `spec/kem`'s `sponge 136 0x01 m 32` on each canonical text and
  each of these inputs

For the sizes, the executable reads each of the five KEM descriptors and compares its sizes with
the values of `Descriptor/Sizes.lean`, and the script compares the same values with what Python
reads from the files.

Three more cases are run and recorded apart from the pass, because the draft and kitlib.py read
them differently (see below). These are the wallet profile with a keccak256 commitment, a
receiver's part without its commitment, and a KEM descriptor with a size written `32.0`.

The record of a run is `bench/results/2026-12-17-descriptor-lean-3.json` (at commit `6d09267`),
run again after `vectors.json` was regenerated; its results equal those of
`bench/results/2026-12-17-descriptor-lean-2.json` (at `c50dc09`). The 74 cases agree as in the
first record, `bench/results/2026-12-17-descriptor-lean.json`. The
11 ids equal `vectors.json`'s and kitlib's, the 11 canonical texts equal `vectors.json`'s byte for
byte, and the 2 `same_id` texts, the 4 JSON texts, the 3 keccak256 inputs and the five KEM
descriptors' sizes agree. Lean's keccak256 equals `spec/kem`'s sponge on all 14 inputs. Note that
the -2 run read a `vectors.json` whose invalid cases embedded older copies of the KEM descriptors'
`claims`; claims are outside the id, thus the ids were unaffected, and the -3 run reads the
regenerated file.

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

- JCS: the escaping of strings and the decimal form of integers are checked by running only, and
  `jcs` is stated on Section 1's subset. A floating point number, a negative integer or one of
  `2^53` or above has no id here, while RFC 8785 would encode it
- keccak256: no theorem states that `keccak256` is Keccak-256. It is `spec/kem`'s sponge, and
  the run checks it on known answers. `spec/kem`'s squeeze is a loop that a proof cannot unfold,
  thus `keccak256` takes its one step for 32 bytes (`lanesToBytes`), and the run checks the two
  agree
- sizes: three KEM descriptors (Railgun ECDH and the two Railgun hybrids) have no specification
  in `spec/kem`, and their sizes are checked only by rules 2.1 and 2.3. For ML-KEM, X-Wing and
  FrodoKEM the theorems are on the lengths the specifications state and on the inputs their
  functions accept. No theorem states that their keys, ciphertexts and shared secrets come out
  of those lengths. X25519's outputs do (`x25519_output_size`)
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
