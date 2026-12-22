---
eip: TBD
title: Delivery descriptors for privacy protocols
description: JSON descriptors of a KEM, of a protocol's delivery profile and of a receiver's keys, identified by the hash of their canonical encoding, with extensions such as KEM agility
author: TBD
discussions-to: TBD
status: Draft
type: Standards Track
category: ERC
created: 2026-12-16
---

<!-- Draft, not filed. The number, authors, discussion link and copyright waiver are set at filing.
This draft is the base of two. The agile KEM suites draft (erc-agile-kem-suites.md) requires it and defines the agility part as an extension (Section 5). -->

## Abstract

A sender in a privacy protocol delivers a secret to a receiver.
To do so it needs the receiver's keys, how the secret is made (a key encapsulation mechanism (KEM) per payment, or a channel the two parties opened earlier), how the secret becomes the note key and the one-time address, the layout of what it sends, and the channels that carry it.
Each protocol states these today in its own specification and code.

This ERC defines three JSON documents that state them: a KEM descriptor, a delivery profile that a protocol's receivers share, and a receiver's part with one receiver's keys.
A KEM descriptor and a profile are identified by the keccak256 hash of their canonical encoding (RFC 8785), so a wallet, an address or a registry entry can name them by id, and two parties can compare them.
A profile makes one delivery choice: one KEM, a pairwise channel, or a member that an ERC requiring this one defines.
The agile KEM suites ERC defines one such member, the agility part, for receivers who list several KEMs in order.

The rules that fix what the bytes of an address, a list and an envelope mean are requirements, with test vectors for each.
How a wallet operates around them is guidance, in Security Considerations.

## Motivation

A KEM swap reaches a receiver only once its senders know the new KEM, its sizes and inputs, how its shared secret is bound and used, and where its ciphertext goes.
Without a common way to state this, every protocol writes it in prose and code, and a sender, an auditor or a checklist has to read both to learn what a protocol does.

Delivery is also less uniform than one ciphertext in one event.
A public draft for ERC-8441 payments puts the ML-KEM ciphertext in an EIP-4844 blob and leaves a pointer to it in the announcement, so one payment travels in two channels with different retention.
Another public draft opens a pairwise channel from an ERC-8441 payment and then pays without any KEM, from a counter and the channel's key.
Both are in `4w44h9jckz-boop/pq-stealth-scheme5-public` at commit `eae09a9` (ERC-BBBB and ERC-WWWW there, with ERC-KKKK for the channel's opening).

A public note by Kukreti, Gupta, Kaptchuk and Miers ("A note on decomposing Zerocash and Zexe-style protocols for post-quantum and post-compromise security", version 0.3.1, December 12, 2026) splits a private payment protocol into modules that can change one at a time.
Its payment notification can travel on the ledger, or off it through a messenger, the receiver's mailbox or a data-availability layer that deletes after a fixed time, and its self-certifying address `(H1(msk, sk_addr), H3(desc))` carries the hash of a channel description `desc` that can name a post-quantum key.
This ERC gives such a description a format: the profile states the modules a sender needs, the receiver's part states the receiver's keys, and the address carries a commitment to them.

Ids also let claims attach to a KEM or a profile. A proof of IND-CCA security or of anonymity is about one KEM with given sizes and inputs, and a proof of unlinkability is about one profile; a new proof changes the claims and leaves the id as it was.

## Specification

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in RFC 2119 and RFC 8174.

### 1. Documents and ids

A descriptor is a JSON object (RFC 8259) whose member `descriptor` names its format: `kem/v1`, `delivery-profile/v1` or `receiver/v1`.

- A descriptor MUST be I-JSON (RFC 7493). A reader MUST reject a text that is not, such as one with a member name twice in one object or with a `\u` escape of a lone surrogate.
- Every number in a descriptor is an integer in `[0, 2^53)`, written as decimal digits. A reader MUST reject a descriptor with a number written with a fraction or an exponent, such as `32.0` or `3.2e1`, even when its value is an integer, and MUST do so before schema validation, since a JSON Schema `integer` accepts `32.0`.
- Byte strings are written as `0x` followed by lowercase hexadecimal, two digits per byte.
- Member names are ASCII. A reader MUST reject a descriptor with a member name outside ASCII, in any member, including those whose names its schema leaves free.
- A reader MUST reject a descriptor with a member that neither its format nor an extension the reader implements (Section 5) defines. A new member of this ERC's formats needs a new format name.

The identified part of a KEM descriptor is its member `kem`, and of a profile its member `profile`.

```
id = keccak256(UTF-8(JCS(identified part)))           32 bytes, written 0x || hex
```

`JCS` is the JSON Canonicalization Scheme of RFC 8785.
Members outside the identified part (`claims`, `notes`, `implementations`) annotate the descriptor: they MAY change without changing the id, and a sender MUST NOT use them to decide what it sends.

A descriptor MUST validate against its format's JSON Schema (draft 2020-12) in [`assets/delivery-descriptor/schema/`](./assets/delivery-descriptor/schema/), and against the schema of each extension whose member it carries, and MUST meet the rules below, which add what a schema cannot state.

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
| `components` | for a hybrid, the component KEMs by `name` and `id`, in order |
| `combiner` | for a hybrid, how the components' secrets become `ss` |
| `layout` | OPTIONAL, for a hybrid: how `pk`, `sk` and `ct` hold the components' (`concatenation`, in the components' order, or a description) |

Rules:

1. Every size is a positive integer.
2. `level` is set if and only if `post_quantum` is true.
3. A hybrid has at least two components, each the id of a valid KEM descriptor whose `name` equals the component's `name`. It is post-quantum if and only if a component is, and its level is the lowest level of its post-quantum components. Where `layout` gives `concatenation` for `pk` or `ct`, that size is the sum of the components'.
4. A primitive has no `components` and no `combiner`.

Each claim in `claims` has a `property` (such as IND-CCA or ANO-CCA), an OPTIONAL `model`, a `status` (`proved-here`, `cited`, `assumed` or `open`), a `source`, and for `proved-here` the files where the proof is.
A claim is a statement by whoever wrote the descriptor, and its id does not vouch for it: a reader checks the source.

### 3. Delivery profile

`delivery-profile/v1` has the members `descriptor`, `profile`, and optionally `claims`, `implementations` and `notes`.
The members of `profile`, each a part a sender needs:

| member | value |
|---|---|
| `name`, `specification` | the profile's name, and the document that defines the constructions it names |
| `notification` | the parts of a payment's notification, each in one channel (Section 3.1) |
| `envelope` | `fields`: the bytes the sender produces (Section 3.2) |
| `derivation` | `from`, the secret the derivations start from, and each derived value by name with its construction |
| `note_encryption` | OPTIONAL. `aead`, `nonce`, `associated_data`, and `bind`: the public value the note is tied to |
| `one_time_address` | `form`, and OPTIONAL `spending_schemes` (Section 3.5) and `reserved_spending_schemes` |
| `match` | the receiver's check, against public data, that a payment is its own and that a decapsulation or a derivation alone cannot pass |
| `address` | under `kem` or an extension: `where` the receiver's address is published, what `authorization` a change needs, its `forms` (Section 3.3), and OPTIONAL `commitment` (Section 3.4) and `option` (Section 3.6) |
| the delivery choice | one of `kem` (the id of the one KEM descriptor the profile uses), `channel` (Section 4), or the member of an extension (Section 5), and only one |

#### 3.1 Notification

`notification` is a non-empty array of parts.
A part has a `part` name, a `channel` kind, `where` (the place in that channel), `fields` (what each field of the channel carries, by the channel's own field names) and an OPTIONAL `retention`.
A notification that travels in one channel is an array of one part.

The channel kinds:

- `ledger-log`: an event that every node keeps, such as ERC-5564's `Announcement`.
- `protocol-event`: a field of the protocol's own event or calldata, which its contract or proof binds.
- `transaction-calldata`: the calldata of the transaction that makes the payment, which no contract reads.
- `data-availability`: a layer that deletes after a fixed time, such as Ethereum's blobs.
- `off-ledger`: a channel outside the ledger, such as a messenger or the receiver's mailbox. `where` names it and says how a sender reaches it; how such a channel works is outside this ERC.

#### 3.2 Envelope

An envelope field has:

- `name`;
- `bytes`: its length, an integer, or `ct` for the ciphertext length of the KEM whose key the receiver lists (the profile's KEM, or the one the extension picks), or `rest` for the bytes that remain in its part;
- `part`: the notification part that carries it;
- OPTIONAL `component`: for a hybrid KEM whose `layout.ct` is `concatenation`, the component whose ciphertext the field carries;
- OPTIONAL `points_to`: the name of a field, carried by another part, that this field locates;
- OPTIONAL `min` and `allow_empty`, on a `rest` field only: the field is at least `min` bytes, or empty where `allow_empty` is true.

A part's bytes are its fields in the envelope's order.
A scanner reads each part's fields in order, and MUST skip an envelope whose part is shorter than its fields of fixed length.
A `rest` field that breaks its `min` or `allow_empty` is malformed: a sender MUST NOT produce it, and a scanner MUST NOT use its contents.
Whether a payment with a malformed `rest` field is still reported is the profile's to state; under the agile KEM suites ERC, a matched payment is reported with its note marked invalid.
How a pointer locates its target, and what a scanner does while it cannot obtain the target, the profile's `specification` states.

#### 3.3 Address forms

An address form has a `name` and `fields`, in order. A field is one of:

- `value`: fixed bytes, such as a version byte;
- `bytes`: a number of bytes, with an OPTIONAL `encoding`; `sec1-compressed-secp256k1` means 33 bytes with tag `0x02` or `0x03` whose x-coordinate is below the field prime and is the x-coordinate of a point on secp256k1;
- `list`: a list of keys by id, encoded as

```
list  = count(1) || entry_1 || ... || entry_count
entry = id(w) || u16be(len(key)) || key
```

where `w` is the width of the list's ids: the extension's suite id length for `suites`, and 1 for `spending`.
- `commitment`: a commitment's bytes (Section 3.4).

The field names `suites` (the receiver's suite list), `spending` (its spending keys), `kem_pk` (the key of a one-KEM profile) and `commitment` have these meanings in every profile; a profile names its other fields as it likes.

A decoder of a list MUST reject:

- `count` 0;
- an id listed twice;
- a reserved id (the extension's reserved suite ids for `suites`, `reserved_spending_schemes` for `spending`);
- an id the profile defines whose key has the wrong length, or does not meet its `encoding`;
- bytes after the last entry.

It keeps an entry whose id is neither reserved nor defined by the profile, with its key as opaque bytes, and a sender skips that entry.

A profile with more than one form starts each form with fixed bytes: a `value` field, or a `commitment` field, whose first byte is the commitment's `value`.
These leading values MUST be prefix-free: none is a prefix of another.
A decoder MUST decode a receiver's bytes under the one form whose leading value they start with, and MUST reject bytes that start with no form's leading value or do not fit that form; it does not try another form.
A profile with one form needs no leading value.

#### 3.4 Commitment

A commitment has `value` (one byte), `hash` (`SHA3-256`, `SHA-256` or `keccak256`), `label`, `take` and `over`:

```
commitment = value || hash(UTF-8(label) || form bytes)[0..take]
```

where the form bytes are the receiver's bytes under one of the forms that `over` names.

#### 3.5 Spending schemes

`one_time_address.spending_schemes` maps a spending scheme's id to its `construction` (text) and its `key`: the key's length in `bytes` and an OPTIONAL `encoding` as in Section 3.3.

#### 3.6 Options

An option is a bit of an options entry that a receiver publishes apart from its address, to take a profile.
It has `where` the entry is published, the `authorization` a change needs, the entry's length in `bytes`, the `bit` (0 is the least significant bit of the first byte), and its `meaning`.
On a `kem` or extension profile it is `address.option`; on a channel profile it is `channel.consent_option`.

A sender MUST NOT use a profile with an option for a receiver whose current entry does not set the bit.
Once the sender considers a forgery of the entry's authorization possible (for example, after a public notice that the signature scheme behind it is broken), it MUST NOT use the profile for that receiver unless an entry it read before that point also set the bit, or it authenticates the change by other means.
An extension's rule for registry changes after such a forgery (the agility part's `pause`) is the same rule applied to its own entries.

#### 3.7 Rules

A profile is valid only if:

1. Its part names are distinct and match `^[a-z][a-z0-9-]*$`.
2. Its envelope field names are distinct and match `^[a-z][a-z0-9_]*$`. Every field names a part of the notification. Within each part, at most one field takes `rest`, and it is the part's last field. `min` and `allow_empty` appear only on a `rest` field. A `points_to` names a field carried by another part, and the pointer's own length is an integer.
3. Under `kem` or an extension with a KEM, the ciphertext is either one field `kem_ct` with length `ct` and no `component`, or, for a hybrid whose `layout.ct` is `concatenation`, one field per component, in the components' order, each with length `ct`, naming that component. Under `channel`, no field has length `ct`.
4. Its form names are distinct, and its forms meet Section 3.3: with more than one form, each starts with a leading value, and the leading values are prefix-free.
5. A commitment's `hash` is one of the three of Section 3.4, its `over` names forms of the profile, and a `commitment` field is `1 + take` bytes.
6. An option's `bit` is below `8 * bytes`.
7. With `kem`: the id is a valid KEM descriptor's; a form carries `kem_pk` of that KEM's `pk` length; the envelope has no `suite_id`.
8. With `channel`: the rules of Section 4.
9. With an extension's member: the extension's rules.

`implementations` MAY list, per KEM or suite, the code that implements the profile and the evidence that it does; it is outside the id, since different wallets implement one profile.

A profile's `claims` have the structure of a KEM descriptor's (Section 2), and an OPTIONAL `suites` that lists the suite ids a claim covers under an extension.
A claim about the protocol, such as unlinkability of a payment or of a channel, belongs to the profile, and a claim about a KEM alone to its descriptor.

### 4. The channel choice

Under `channel`, two parties share a key from an earlier exchange, and each payment's secret comes from that key and a counter, with no KEM per payment.
The members of `channel`:

| member | value |
|---|---|
| `key_source` | either `profiles`, the ids of the profiles whose payments open a channel, with `derivation`, how a channel's key comes from such a payment; or `text`, how the two parties agree on the key outside this ERC |
| `payment_secret` | the pseudorandom function over the channel's key and the counter, and the counter's encoding |
| `first_counter` | the first counter a sender uses |
| `counter_rule` | how a sender advances and keeps the counter |
| `window` | how many counters past the last one it found a receiver tries |
| `requirements` | how the key source meets `same_inputs`, `secrecy`, `independence`, `consent` and `recovery`, each a text |
| `consent_option` | OPTIONAL. The option a receiver sets to accept the channel (Section 3.6) |
| `ratchet` | OPTIONAL. When the two parties replace the channel's key and erase the old one |

The five requirements are those of ERC-WWWW's Section 2: both parties hold the same channel key and the receiver's spending key; only the two parties, and whoever either delegates to, can derive the channel key; the channel key is independent of every other secret the key source uses or publishes and of every other channel's key; a sender pays on a channel only if it knows that the receiver scans it; and the key source lets the receiver recover the channel key if it loses its state, or says that it does not.

Rules:

1. A channel profile has no `address`, no `kem` and no extension member, and no envelope field of length `ct`.
2. `profiles` is non-empty, its ids are distinct, and each is a valid profile's, under `kem` or an extension.
3. `first_counter` is at least 0, and `window` at least 1.

A sender:

- MUST implement every profile it uses as a key source, and MUST derive the channel's key under the label the `derivation` gives, which is not a label of the key source's own derivations;
- MUST use each counter at most once on a channel, in increasing order from `first_counter`;
- under a key source with suites (an extension such as the agility part), MUST record the suite of the payment that opened the channel, and once it denies that suite MUST NOT pay on the channel, and opens a new one under a suite it does not deny.

A channel profile has no receiver's part (Section 6): the receiver's keys and consent come from its key source.

### 5. Extensions

An ERC that requires this one MAY define an extension: a delivery choice that is neither `kem` nor `channel`.
It MUST define:

1. the extension's member of `profile`, whose name is not one of this ERC's members, and its JSON Schema;
2. its validity rules, in addition to Section 3.7;
3. which KEM's ciphertext length an envelope's `ct` fields take for a given receiver;
4. the members it adds to the receiver's part, and their rules;
5. how a sender picks what it encapsulates to (step 3 of Section 7.1);
6. test vectors for its rules.

A reader that does not implement an extension rejects a profile that carries its member (Section 1), and a sender does not act on it.
The agile KEM suites ERC defines the extension `agility`.

### 6. The receiver's part

`receiver/v1` has the members `descriptor` and `receiver`. The members of `receiver`:

| member | value |
|---|---|
| `profile` | the profile's id, under `kem` or an extension |
| `kem_pk` | under `kem`: the receiver's key |
| `spending` | OPTIONAL. The receiver's spending keys in its order, each `id` and `pk` |
| `fields` | OPTIONAL. Other fields of the receiver's address, by name |
| `commitment` | the commitment its address carries, if and only if the profile's address has a `commitment` |

An extension adds its own members (Section 5).

Rules:

1. The part is what the receiver's bytes decode to under one of the profile's forms (Section 3.3): the same keys in the same order.
2. `commitment` is present if and only if the profile's address has a `commitment`, and is the profile's construction over the receiver's bytes under one of the forms that `over` names.
3. Each spending key of a scheme the profile defines has the scheme's key length and meets its `encoding`.

The receiver's part has no id of its own: the commitment in the receiver's address binds it.
A sender MUST NOT use a receiver's part whose keys differ from what the receiver's published bytes decode to, or whose commitment differs from the published one.

### 7. What a sender does

A sender MUST implement a profile by its id, and MUST NOT act on a profile whose id it does not implement.
The construction members are text that the profile's `specification` defines; a sender MUST NOT generate code from them at run time.

#### 7.1 Under `kem` or an extension

To pay a receiver, a sender:

1. reads the receiver's address where the profile says, and decodes it under the profile's forms (Section 3.3);
2. if the profile has an option, reads the receiver's options entry and stops unless Section 3.6 allows the profile;
3. if the address carries a commitment, obtains the receiver's part, computes the commitment over the bytes it received, and stops unless the two are equal;
4. under `kem`, takes `kem_pk`; under an extension, picks what to encapsulate to by the extension's rules;
5. encapsulates to the key, derives the values of `derivation`, seals the note under `note_encryption` if the profile has one, and computes the one-time address;
6. writes the envelope's fields and publishes each part in its channel as `notification` says.

#### 7.2 Under `channel`

To pay a receiver on a channel it holds, a sender:

1. checks the channel's `consent_option`, if any, as in Section 3.6, and the suite of the channel's opening against its deny list (Section 4);
2. takes the next counter, records it as used before it sends, and computes the payment secret;
3. derives the values of `derivation` from it, seals the note under `note_encryption` if the profile has one, and computes the one-time address;
4. writes the envelope's fields and publishes each part in its channel as `notification` says.

### 8. Rejections

The rules above that fix what bytes mean, gathered, with the outcome each requires:

| condition | outcome |
|---|---|
| a number written with a fraction or an exponent | descriptor rejected, before schema validation |
| a text that is not I-JSON, or a member name outside ASCII | descriptor rejected |
| a member that neither the format nor an implemented extension defines | descriptor rejected |
| a profile with no delivery choice, or with two | descriptor rejected |
| two forms of a profile whose leading values are not prefix-free | descriptor rejected |
| receiver's bytes that start with no form's leading value, or do not fit the form they start with | address rejected |
| a list with `count` 0, a repeated id, a reserved id, a defined id's key of the wrong length or encoding, or trailing bytes | address rejected |
| a list entry with an id neither reserved nor defined | kept; the sender skips it |
| a receiver's part that differs from the decoded bytes, or whose commitment differs from the published one | not used by the sender |
| a receiver's options entry without the profile's bit, or changed after a possible forgery without authentication | profile not used for that receiver |
| an envelope part shorter than its fixed fields | envelope skipped by the scanner |
| a `rest` field that breaks `min` or `allow_empty` | field not used; whether the payment is reported is the profile's |
| on a channel opened under a suite the sender denies | no payment on that channel |

## Rationale

### Why JSON, RFC 8785 and keccak256

JSON is readable by the people who audit a profile and is parsed everywhere.
RFC 8785 gives one encoding of a JSON value, with implementations in many languages, so two parties that write a descriptor differently still compute one id.
The format leaves out floating point numbers, whose encoding is the hardest part of RFC 8785, and rejects `32.0` outright, since two readers that parse it as 32 and as a float would otherwise compute two ids.
keccak256 is what the EVM computes, so a contract can check an id against bytes it is given.

### Why the id covers only the identified part

Claims change as proofs land, and implementations differ between wallets.
Neither changes what a sender sends, so neither changes the id.

### Why the constructions are text

A language for derivations and encryptions would be a second specification of every protocol, with its own bugs.
The id pins the text, `specification` names where each construction is defined, and the structured members (sizes, parts, envelope fields, address forms, lists, the commitment, the option) are what a generic tool checks without the protocol's code.

### Why notifications in parts

A payment whose ciphertext sits in a blob and whose pointer sits in an announcement has two retentions: the announcement stays as long as the ledger, and the blob for about 18 days.
Stating each part with its channel lets a sender and an auditor see which bytes outlive which, and lets a scanner know which field it has to fetch from where.

### Why a channel choice

A pairwise channel pays without a KEM per payment, so it has no ciphertext for a profile with one KEM to describe, and its privacy rests on the KEM of its opening.
Naming the opening's profile by id ties the channel to that KEM, so a sender that denies the opening's suite knows to stop using the channel.

### Why prefix-free forms

Two forms that start with `0x01` and `0x0102` both fit bytes that start with `0x0102`, so a reader that tries forms in order and one that tries them in another order decode one address two ways.
With prefix-free leading values, the first bytes pick the form, and every reader decodes one address one way.
A profile with one form, such as ERC-8441's meta-address, needs no version byte; its registry slot and length already identify it.

### Why reject reserved and repeated ids

A decoder that skips a reserved id and one that rejects the list disagree on which suites a receiver lists, so two senders of one profile could pay one receiver under different suites, or one could pay and the other refuse.
Rejecting at decoding is what the suites draft and its wallet do.
An id that is neither reserved nor defined is kept and skipped, so a receiver can list a suite before every sender supports it.

### Why options in a second slot

A receiver who takes an option keeps its address as it is, and a sender that does not implement the option pays as before.
The forgery rule for options and the agility part's pause rule are the same rule: after a possible forgery, a sender acts only on what it read before.

### Why extensions, and why two ERCs

A protocol with one KEM needs no suite id and no list, and a channel needs neither.
Keeping agility in its own ERC leaves this one to the documents and the rules every profile shares, and lets the agility part move on its own schedule, with its own vectors.
Adding the agility part to a protocol is a new profile with a new id: its envelope gains the suite id and its address gains the list, which senders have to know about before they pay.

### Why the receiver's part has no id

The address already carries a commitment to the receiver's keys when they are not in it, and that commitment is what a sender checks.
A second hash of the same keys would add nothing a sender can check against the address.

### The note's address and channel description

In the note's address `(H1(msk, sk_addr), H3(desc))`, `desc` corresponds to the receiver's part together with the profile's id, and `H3` to the profile's commitment.
The note does not fix how `desc` is encoded or hashed; a profile states both.

## Backwards Compatibility

This ERC changes no contract.
A protocol in use can be described as it is.
The companion repository describes, among others:

- Railgun's note delivery to a version 1 address, with one KEM, and the same delivery with hybrid suites under the agility part;
- ERC-8441, at the ML-KEM-768 parameter set of its text, and at ML-KEM-1024 as ERC-KKKK and ERC-BBBB apply it; its meta-address has no version byte, so its profile has one form;
- ERC-BBBB's blob form, a notification in two parts with a pointer;
- ERC-WWWW's memos, a channel opened by ERC-8441 payments, with ERC-KKKK's options entry;
- its own wallet's pairwise payments, a channel with a ratchet whose memos travel in the paying transaction's calldata.

A profile of ERC-5564's scheme 1 has to state the hash and the point encodings, which ERC-5564's text leaves to implementations.

## Test Cases

[`assets/delivery-descriptor/vectors.json`](./assets/delivery-descriptor/vectors.json) gives:

- the canonical encoding and id of 11 KEM descriptors and 8 profiles: the ERC-5564 profile of the suites draft, Railgun with hybrid suites and Railgun's delivery to a version 1 address, ERC-8441 at both parameter sets, ERC-BBBB's blob form, ERC-WWWW's memos, and a channel on a shared seed;
- 3 descriptors written with their members in another order, indented, and with escaped characters, whose ids equal the originals';
- 14 descriptor texts under Section 1's reading rules, with numbers written as integers or with a fraction, an exponent or a sign, an escaped surrogate pair, a lone one, and a member name outside ASCII, each with whether a reader accepts it;
- the receiver's parts of 10 of the suites draft's meta-address vectors, with the commitment, which equals the vectors' own;
- 47 addresses and 19 envelopes decoded under a profile, or rejected with the reason, and 3 commitments, one per hash;
- 25 valid and 65 invalid descriptors, each naming the rule it tests.

Each case names its rule by a label the file's header defines:

| label | section |
|---|---|
| `A1` | 1, numbers |
| `A2` | 1, 3 and 5: one delivery choice, and no undefined member |
| `A3` | 3.1 |
| `A4` | 3.2, and rules 2 and 3 of Section 3.7 |
| `A5` | 3.3 |
| `A6` | 4 |
| `A7` | 3.6 |
| `A9` | 3.4, and rule 2 of Section 6 |
| `A10`, `claims` | 3.7 and 2: claims |
| `A11` | 3.5 |
| `kem` | 2 |
| `receiver` | 6 |

`vectors.py` regenerates them. `crosscheck/crosscheck.mjs` recomputes every encoding, id and commitment with an RFC 8785 implementation, SHA3-256, SHA-256 and keccak256 in JavaScript, applies the number rule with its own tokenizer, decodes every list, and validates every descriptor with a second JSON Schema validator.
The agile KEM suites ERC gives the vectors of the agility part.

## Reference Implementation

Informative.
The companion repository's `checklist/kitlib.py` implements the rules, the address forms, the lists and the receiver's part, and its descriptors are in `checklist/descriptors/`.
`spec/descriptor/` states the formats and every rule in Lean 4 as decidable checks, computes the ids a second way, and compares its verdicts with `kitlib.py` on every vector and descriptor.
The repository's checklist kit runs two protocols' wallets against their profiles; it is a test aid, and passing it is not a condition of this ERC.

## Security Considerations

### An id pins a description

Two implementations of one profile id can still send different bytes.
Whether an implementation does what its profile says is a question for tests and vectors.

### Claims

Claims sit outside the id and carry no authentication.
A wallet that chooses suites or profiles by their claims has to check each claim's source, or take the claims from a party it trusts.

### What a profile shows on the ledger

A channel or address that names a profile shows which profile a payment or receiver uses, and an extension may show more, such as a suite id.
Receivers and senders under a rare profile stand out among the rest.

### Keys off the ledger

A commitment in the address keeps the receiver's part the same for every sender, so whoever serves the keys cannot give senders different ones.
It does not keep the keys secret from the senders who obtain them, and whoever serves them learns who intends to pay the receiver.
The suites draft's "Keys off chain" applies to every profile.

### Retention

A ciphertext on a `ledger-log` stays readable as long as the ledger, and one in a `data-availability` layer stays readable to whoever archived it while it was there.
Either opens for whoever later obtains the receiver's key, or breaks the KEM, so a profile's parts set how long a payment's privacy depends on its KEM.

A memo on a channel carries no ciphertext.
Whoever later breaks the KEM of the channel's opening, from a copy of the opening kept while it was readable, derives the channel's key, links every memo on the channel and derives their secrets.
A channel's retention is therefore its key source's.
A ratchet that derives each key from the one before does not limit this, since the opening's key gives every later key; it limits what a theft of a party's current state exposes to the memos sent from then on, if both parties erase the keys it replaces.
Exposure after a break of the opening's KEM ends only when a new secret enters the channel, such as a new opening under a suite the sender does not deny (Section 4).

### Pointers

A part that a scanner has to fetch, such as a blob, can be gone before the scanner reads it.
The profile states what the scanner does then; ERC-BBBB holds the announcement until anyone delivers bytes that authenticate against the announced address.
A part on a channel with a short retention does not shorten the retention of the other parts.

### Guidance for operating a channel

The following is guidance; Section 4 holds the requirements.

- A sender that records a counter as used only after it sends repeats the counter after a crash, which repeats the payment's secret and links the two payments. Recording it first, and backing up the channel's state, avoids this.
- A receiver whose counter window is too small misses payments a sender made while the receiver was offline; a larger window costs one derivation per counter tried.
- A ratchet gives the channel forward secrecy only if both sides erase the replaced key and every value derived from it.

### Canonicalization

An implementation that does not follow RFC 8785, for example in how it escapes a string or orders members, computes another id and then rejects a valid descriptor or accepts a substituted one.
The vectors include reformatted descriptors for this reason.

## Copyright

To be waived via CC0 by the authors at filing, as EIP-1 requires.
