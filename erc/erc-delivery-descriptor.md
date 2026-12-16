---
eip: TBD
title: Delivery descriptors for privacy protocols
description: JSON descriptors of a KEM, of a protocol's delivery profile and of a receiver's keys, identified by the hash of their canonical encoding, with KEM agility as an optional part
author: TBD
discussions-to: TBD
status: Draft
type: Standards Track
category: ERC
created: 2026-12-16
---

<!-- Draft, not filed. The number, authors, discussion link and copyright waiver are set at filing.
The companion suites draft (erc-agile-kem-suites.md) is unchanged by this draft. Whether it becomes this draft's agility part, and whether the two are filed as one ERC or two, are the authors' decisions. -->

## Abstract

A sender in a privacy protocol delivers a secret to a receiver in a ciphertext under the receiver's public key, through a key encapsulation mechanism (KEM).
To do so it needs the KEM, the receiver's key, how the shared secret becomes the note key and the one-time address, the layout of what it sends, and the channel that carries it.
Each protocol states these today in its own specification and code.

This ERC defines three JSON documents that state them: a KEM descriptor, a delivery profile that a protocol's receivers share, and a receiver's part with one receiver's keys.
A KEM descriptor and a profile are identified by the keccak256 hash of their canonical encoding (RFC 8785), so a wallet, an address or a registry entry can name them by id, and two parties can compare them.
A profile names one KEM, or carries the agility part: suite ids bound to KEM descriptors, the receiver's order, how the suite id is bound, and the deny, canary and pause rules.
A protocol with one KEM uses the profile without the agility part, and adds the part to move to several KEMs.

## Motivation

A KEM swap reaches a receiver only once its senders know the new KEM, its sizes and inputs, how its shared secret is bound and used, and where its ciphertext goes.
Without a common way to state this, every protocol writes it in prose and code, and a sender, an auditor or a checklist has to read both to learn what a protocol does.

A public note by Kukreti, Gupta, Kaptchuk and Miers ("A note on decomposing Zerocash and Zexe-style protocols for post-quantum and post-compromise security", version 0.3.1, December 12, 2026) splits a private payment protocol into modules that can change one at a time.
Its payment notification can travel on the ledger, or off it through a messenger, the receiver's mailbox or a data-availability layer that deletes after a fixed time, and its self-certifying address `(H1(msk, sk_addr), H3(desc))` carries the hash of a channel description `desc` that can name a post-quantum key.
This ERC gives such a description a format: the profile states the modules a sender needs, the receiver's part states the receiver's keys, and the address carries a commitment to them.

Ids also let claims attach to a KEM. A proof of IND-CCA security or of anonymity is about one KEM with given sizes and inputs, and a descriptor's id names that KEM; a new proof changes the claims and leaves the id as it was.

## Specification

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in RFC 2119 and RFC 8174.

### 1. Documents and ids

A descriptor is a JSON object (RFC 8259) whose member `descriptor` names its format: `kem/v1`, `delivery-profile/v1` or `receiver/v1`.

- A descriptor MUST be I-JSON (RFC 7493), MUST NOT contain floating point numbers, and its integers MUST be in `[0, 2^53)`.
- Byte strings are written as `0x` followed by lowercase hexadecimal, two digits per byte.
- Member names are ASCII.
- A reader MUST reject a descriptor with a member its format does not define. A new member needs a new format name.

The identified part of a KEM descriptor is its member `kem`, and of a profile its member `profile`.

```
id = keccak256(UTF-8(JCS(identified part)))           32 bytes, written 0x || hex
```

`JCS` is the JSON Canonicalization Scheme of RFC 8785.
Members outside the identified part (`claims`, `notes`, `implementations`) annotate the descriptor: they MAY change without changing the id, and a sender MUST NOT use them to decide what it sends.

A descriptor MUST validate against its format's JSON Schema (draft 2020-12) in [`assets/delivery-descriptor/schema/`](./assets/delivery-descriptor/schema/), and MUST meet the rules below, which add what a schema cannot state.

### 2. KEM descriptor

`kem/v1` has the members `descriptor`, `kem`, and optionally `claims` and `notes`.
The members of `kem`:

| member | value |
|---|---|
| `name` | the KEM's name, as in its specification |
| `specification` | the document that defines it, with its version |
| `kind` | `primitive`, or `hybrid` for a KEM built from other KEMs |
| `post_quantum` | whether the KEM is meant to resist a quantum adversary |
| `level` | the NIST security category, 1 to 5, or `null` for a KEM that is not post-quantum |
| `sizes` | `pk`, `sk`, `ct` and `ss` in bytes |
| `seeded_inputs` | OPTIONAL. For key generation and encapsulation, the length and form of the randomness the specification's deterministic functions take, such as FIPS 203's `d \|\| z` and `m` |
| `input_checks` | OPTIONAL. The checks the specification requires on keys and ciphertexts |
| `components` | for a hybrid, the component KEMs by `name` and `id` |
| `combiner` | for a hybrid, how the components' secrets become `ss` |
| `layout` | OPTIONAL, for a hybrid: how `pk`, `sk` and `ct` hold the components' (`concatenation`, or a description) |

Rules:

1. Every size is a positive integer.
2. `level` is set if and only if `post_quantum` is true.
3. A hybrid has at least two components, each the id of a valid KEM descriptor whose `name` equals the component's `name`. It is post-quantum if and only if a component is, and its level is the lowest level of its post-quantum components. Where `layout` gives `concatenation` for `pk` or `ct`, that size is the sum of the components'.
4. A primitive has no `components` and no `combiner`.

Each claim in `claims` has a `property` (such as IND-CCA or ANO-CCA), an OPTIONAL `model`, a `status` (`proved-here`, `cited`, `assumed` or `open`), a `source`, and for `proved-here` the files where the proof is.
A claim is a statement by whoever wrote the descriptor, and its id does not vouch for it: a reader checks the source.

### 3. Delivery profile

`delivery-profile/v1` has the members `descriptor`, `profile`, and optionally `implementations` and `notes`.
The members of `profile`, each a part a sender needs:

| member | value |
|---|---|
| `name`, `specification` | the profile's name, and the document that defines the constructions it names |
| `notification` | `channel`, one of the kinds below; `where`, the place in that channel; `fields`, what each field of the channel carries; OPTIONAL `retention` |
| `envelope` | `fields`: the bytes the sender produces, in order (below) |
| `derivation` | `from`, the secret the derivations start from, and each derived value by name with its construction |
| `note_encryption` | `aead`, `nonce`, `associated_data`, and `bind`: the public value the note is tied to |
| `one_time_address` | `form`, and OPTIONAL `spending_schemes` by id and `reserved_spending_schemes` |
| `match` | the receiver's check, against public data, that a decapsulation alone cannot pass |
| `address` | `where` the receiver's address is published, what `authorization` a change needs, its `forms` and OPTIONAL `commitment` (below) |
| `kem` | the id of the one KEM descriptor the profile uses |
| `agility` | the agility part (Section 4) |

A profile MUST have one of `kem` and `agility`, and MUST NOT have both.

The kinds of `notification.channel`:

- `ledger-log`: an event that every node keeps, such as ERC-5564's `Announcement`.
- `protocol-event`: a field of the protocol's own event or calldata, which its contract or proof binds.
- `data-availability`: a layer that deletes after a fixed time, such as Ethereum's blobs.
- `off-ledger`: a channel outside the ledger, such as a messenger or the receiver's mailbox. `where` names it and says how a sender reaches it; how such a channel works is outside this ERC.

An envelope field has a `name` and a length in `bytes`: an integer, `ct` for the ciphertext length of the KEM whose key the receiver lists (the profile's KEM, or the suite's under Section 4), or `rest` for the bytes that remain, possibly none.

An address form has a `name` and `fields`, in order. A field is one of:

- `value`: fixed bytes, such as a version byte;
- `bytes`: a number of opaque bytes;
- `list`: `count(1) || count x (id(1) || u16be(len) || key)`, the encoding of the suites draft's Section 4.

The names `suites` (the receiver's suite list), `spending` (its spending keys), `kem_pk` (the key of a one-KEM profile) and `commitment` (a commitment's bytes) have these meanings in every profile; a profile names its other fields as it likes.

A commitment has `value`, `hash` (`SHA3-256`, `SHA-256` or `keccak256`), `label`, `take` and `over`:

```
commitment = value || hash(UTF-8(label) || form bytes)[0..take]
```

where the form bytes are the receiver's bytes under one of the forms that `over` names.

Rules:

1. Envelope field names are distinct; one field, `kem_ct`, has length `ct`; only the last field takes `rest`.
2. Form names are distinct. A reader decodes a receiver's bytes under the first form, in the profile's order, that they fit, so a profile SHOULD start its forms with distinct fixed values.
3. A commitment's `over` names forms of the profile, and a `commitment` field is `1 + take` bytes.
4. With `kem`: the id is a valid KEM descriptor's; a form carries `kem_pk` of that KEM's `pk` length; the envelope has no `suite_id`.
5. With `agility`: the rules of Section 4.

`implementations` MAY list, per suite, the code that implements the profile and the evidence that it does; it is outside the id, since different wallets implement one profile.

### 4. The agility part

The members of `agility`:

| member | value |
|---|---|
| `suite_id_bytes` | the suite id's length |
| `reserved_ids`, `experimental_ids` | ids no suite takes, and the range for experiments |
| `binding` | `where` the suite id is bound into the secret, and the `construction` |
| `unknown_suite` | what a receiver and a sender do with a suite id they do not know |
| `order` | whose order a sender follows, and how it picks |
| `max_active_suites` | the most suites the profile has in the roles `default` and `backup` at one time |
| `deny`, `canary`, `pause` | the rules for a denied suite, for canaries, and for registry changes after a break of the signature scheme (`canary` and `pause` OPTIONAL) |
| `mandatory_suites` | OPTIONAL. The suites every implementation of the profile supports |
| `suites` | each suite's `id`, `name`, `kem` (a KEM descriptor's id), `role` (`default`, `backup` or `retired`), and OPTIONAL `listed_component` and `address_components` |

A hybrid suite whose receivers keep one component's key in the address, such as a protocol's existing elliptic curve key, names the component whose key the list carries in `listed_component`, and maps each other component to the address field that carries its key in `address_components`.

Rules:

1. The envelope's first field is `suite_id`, `suite_id_bytes` long.
2. Suite ids are distinct, `suite_id_bytes` long, and none is reserved.
3. Each suite's `kem` is a valid KEM descriptor's id, and its `name` is that descriptor's name.
4. A `listed_component` is a component of the suite's KEM; an address component's field exists in a form and has that component's `pk` length.
5. `mandatory_suites` are listed suites; `binding` and `unknown_suite` are stated; a form carries `suites`.

The core of the agile KEM suites draft (its Sections 1 to 9) is one choice of this part: one-byte suite ids, reserved `0x00` and `0xff`, experimental `0xf0` to `0xfe`, the suite id bound in the key derivation, and its list encoding; its Section 10 is a profile for ERC-5564.

### 5. The receiver's part

`receiver/v1` has the members `descriptor` and `receiver`. The members of `receiver`:

| member | value |
|---|---|
| `profile` | the profile's id |
| `suites` | under the agility part: the receiver's suites in its order, each `id` and `pk` |
| `kem_pk` | under one KEM: the receiver's key |
| `spending` | OPTIONAL. The receiver's spending keys in its order, each `id` and `pk` |
| `fields` | OPTIONAL. Other fields of the receiver's address, by name |
| `commitment` | OPTIONAL. The commitment its address carries |

Rules:

1. Under the agility part, every suite id is the profile's, and each key has the `pk` length of the KEM the receiver lists for that suite (the suite's KEM, or its `listed_component`).
2. The part is what the receiver's bytes decode to under one of the profile's forms: the same keys in the same order.
3. A `commitment` is the profile's construction over those bytes.

The receiver's part has no id of its own: the commitment in the receiver's address binds it.
A sender MUST NOT use a receiver's part whose keys differ from what the receiver's published bytes decode to, or whose commitment differs from the published one.

### 6. What a sender does

To pay a receiver under a profile it implements, a sender:

1. reads the receiver's address where the profile says, and decodes it under the profile's forms;
2. if the address carries a commitment, obtains the receiver's part, computes the commitment over the bytes it received, and stops unless the two are equal;
3. under the agility part, picks a suite by the profile's `order`, `deny` and `unknown_suite` rules, or under one KEM, takes `kem_pk`;
4. encapsulates to the key, derives the values of `derivation`, seals the note under `note_encryption`, and computes the one-time address;
5. writes the envelope's fields in order and publishes them in the channel's fields as `notification` says.

A sender MUST implement a profile by its id, and MUST NOT act on a profile whose id it does not implement.
The construction members are text that the profile's `specification` defines; a sender MUST NOT generate code from them at run time.

## Rationale

### Why JSON, RFC 8785 and keccak256

JSON is readable by the people who audit a profile and is parsed everywhere.
RFC 8785 gives one encoding of a JSON value, with implementations in many languages, so two parties that write a descriptor differently still compute one id.
The format leaves out floating point numbers, whose encoding is the hardest part of RFC 8785.
keccak256 is what the EVM computes, so a contract can check an id against bytes it is given.

### Why the id covers only the identified part

Claims change as proofs land, and implementations differ between wallets.
Neither changes what a sender sends, so neither changes the id.

### Why the constructions are text

A language for derivations and encryptions would be a second specification of every protocol, with its own bugs.
The id pins the text, `specification` names where each construction is defined, and the structured members (sizes, envelope fields, address forms, the commitment, the suite table) are what a generic tool checks without the protocol's code.
The companion repository's checklist kit decodes the addresses of two protocols this way, from their profiles alone.

### Why one KEM or the agility part

A protocol with one KEM needs no suite id and no list.
Adding the agility part is a new profile with a new id: its envelope gains the suite id and its address gains the list, which senders have to know about before they pay.

### Why the receiver's part has no id

The address already carries a commitment to the receiver's keys when they are not in it, and that commitment is what a sender checks.
A second hash of the same keys would add nothing a sender can check against the address.

### The note's address and channel description

In the note's address `(H1(msk, sk_addr), H3(desc))`, `desc` corresponds to the receiver's part together with the profile's id, and `H3` to the profile's commitment.
The note does not fix how `desc` is encoded or hashed; a profile states both.

## Backwards Compatibility

This ERC changes no contract.
A protocol in use can be described as it is: the companion repository describes Railgun's note delivery to a version 1 address as a profile with one KEM, and the same delivery with hybrid suites as a profile with the agility part.
A profile of ERC-5564's scheme 1 has to state the hash and the point encodings, which ERC-5564's text leaves to implementations.

## Test Cases

[`assets/delivery-descriptor/vectors.json`](./assets/delivery-descriptor/vectors.json) gives:

- the canonical encoding and id of eight KEM descriptors and three profiles: the ERC-5564 profile of the suites draft, Railgun with hybrid suites, and Railgun's delivery to a version 1 address;
- two descriptors written with their members in reverse order, indented, and with escaped characters, whose ids equal the originals';
- the receiver's parts of the five cases of the suites draft's meta-address vectors that decode with known suites, with the commitment, which equals the vectors' own;
- twenty invalid descriptors, each breaking one rule or the schema.

`vectors.py` regenerates them. `crosscheck/crosscheck.mjs` recomputes every encoding and id with an RFC 8785 implementation and keccak256 in JavaScript, and validates every descriptor with a second JSON Schema validator.

## Reference Implementation

The companion repository's `checklist/kitlib.py` implements the rules, the address forms and the receiver's part, and `checklist/kit.py` builds a receiver's part for every test receiver of two protocols' adapters and checks it against the receiver's address.
Its descriptors are in `checklist/descriptors/`.

## Security Considerations

### An id pins a description

Two implementations of one profile id can still send different bytes.
Whether an implementation does what its profile says is a question for tests and vectors, such as the companion repository's checklist kit.

### Claims

Claims sit outside the id and carry no authentication.
A wallet that chooses suites by their claims has to check each claim's source, or take the claims from a party it trusts.

### What a profile shows on the ledger

Every envelope under a profile with the agility part shows its suite id, and a channel or address that names a profile shows which profile a payment or receiver uses.
Receivers and senders under a rare profile or a rare suite stand out among the rest.

### Keys off the ledger

A commitment in the address keeps the receiver's part the same for every sender, so whoever serves the keys cannot give senders different ones.
It does not keep the keys secret from the senders who obtain them, and whoever serves them learns who intends to pay the receiver.
The suites draft's "Keys off chain" applies to every profile.

### Retention

A ciphertext on a `ledger-log` stays readable as long as the ledger, and one in a `data-availability` layer stays readable to whoever archived it while it was there.
Either opens for whoever later obtains the receiver's key, or breaks the KEM, so a profile's channel sets how long a payment's privacy depends on its KEM.

### Canonicalization

An implementation that does not follow RFC 8785, for example in how it escapes a string or orders members, computes another id and then rejects a valid descriptor or accepts a substituted one.
The vectors include reformatted descriptors for this reason.

## Copyright

To be waived via CC0 by the authors at filing, as EIP-1 requires.
