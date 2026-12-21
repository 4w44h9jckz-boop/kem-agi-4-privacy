---
eip: TBD
title: Agile KEM suites for privacy protocols
description: Ordered KEM suites with proved IND-CCA and anonymity, one envelope and deny lists, so a privacy protocol can swap its KEM without a new contract; the agility part of a delivery profile, with a profile for ERC-5564 stealth addresses
author: TBD
discussions-to: TBD
status: Draft
type: Standards Track
category: ERC
created: 2026-11-30
requires: 5564, 6538
---

<!-- Draft, not filed. The number, authors, discussion link and copyright waiver are set at filing.
This draft extends the delivery descriptor draft (erc-delivery-descriptor.md): at filing, `requires` gains that ERC's number. Section 12 defines its agility part.
Section numbers changed on 2026-12-03, when the draft split into a core and profiles. The core keeps Sections 1, 2, 2.1, 2.2, 4.1, 5, 7, 7.1, 8 and 9. Old Sections 2.3, 2.4, 3 (stealth keys), 4 (meta-address versions and registration; the suite list stays Section 4), 6 (announcement), 7 (match and recipient) and 9's secp256k1 row are now 10.2, 10.3, 10.4, 10.5, 10.6, 10.7 and 10.8. -->

## Abstract

Privacy protocols carry a secret from a sender to a receiver in a ciphertext under the receiver's public key, through a key encapsulation mechanism (KEM) that each protocol fixes today: an [ERC-5564](./eip-5564.md) scheme, a shielded pool's note format, a circuit.
If that KEM breaks, every stored ciphertext shows who was paid, and moving to another KEM needs new standards, contracts or circuits.

This ERC specifies a core that keeps the KEM out of contracts and circuits.
A receiver lists several KEM suites in preference order, each with published proofs of IND-CCA security and of anonymity under chosen-ciphertext attack, since the receiver has to stay hidden as well as the content.
Each payment carries one envelope, `suite_id || kem_ciphertext || view_tag || sealed_note`, whose secret is bound to the suite, the receiver's key and the ciphertext; a protocol that commits to the envelope commits to its hash.
A sender picks the first listed suite it supports and has not denied, and wallets learn of a break from notices or from an onchain canary.
Adding a suite changes the suite table and wallet code, and no contract, circuit or receiver's entry.

A profile binds the core to one protocol.
This ERC gives the profile for ERC-5564 stealth addresses, with [ERC-6538](./eip-6538.md) entries, and says what any other profile states.
It extends the [delivery descriptor ERC](./erc-delivery-descriptor.md), which it requires: it defines that ERC's agility part, so a profile with suites is a delivery profile whose delivery choice is `agility`, with an id, a schema and test vectors.

| | core |
|---|---|
| payment secret | the chosen suite's KEM shared secret, bound to the suite id, the receiver's key and the ciphertext |
| envelope | `suite_id \|\| kem_ciphertext \|\| view_tag \|\| sealed_note` |
| receiver's list | KEM suites with one key each, in preference order, or a 31-byte commitment to it with the keys delivered off chain |
| suites in this ERC | `0x01` X-Wing, `0x03` ML-KEM-1024, both mandatory in the ERC-5564 profile; `0x02` held for a candidate (Section 2.1) |
| ERC-5564 profile | one `schemeId`; the list and spending keys in one ERC-6538 entry; spending schemes `0x01`, the secp256k1 one-time key as an externally owned account, and `0x02`, the same key as the initial signer of a counterfactual smart account that can rotate its validator |

## Motivation

A one-pass private payment to a stranger depends on a ciphertext under the receiver's public key.
That ciphertext is usually public and permanent: an ERC-5564 announcement, a shielded pool's encrypted note.
Whoever can break the KEM can test every stored ciphertext against every published key and learn who was paid, and the loss is retroactive: a swap protects only payments made after it.
So the KEM has to be swappable quickly, ideally before a break is public.

SIKE reached the fourth round of NIST's post-quantum process before a classical key recovery attack broke it.
ML-KEM is standardized, but it and its implementations are recent.
A post-quantum scheme such as [ERC-8441](./eip-8441.md) protects against a quantum adversary, but fixes one KEM.

Today the KEM is fixed where it is hardest to change: ERC-5564 names schemes by `schemeId`, each with its own ERC and wallet release, and ERC-6538 keeps one entry per `schemeId` with no order across them.
A shielded pool fixes its note ciphertext's layout in contract structs or proves the encryption in a circuit.
Under this ERC, contracts and circuits see only a hash of the envelope, and a receiver who lists suites on different hardness assumptions ahead of time needs no transaction when one of them breaks: senders skip the broken suite.

## Specification

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in RFC 2119 and RFC 8174.

Sections 1 to 9 are the core. Section 10 is the profile for ERC-5564 stealth addresses, Section 11 says what any other profile states, and Section 12 defines the agility part of a delivery profile of the delivery descriptor ERC.
The requirements fix what the bytes of a list, an envelope and an entry mean, and what a sender may choose; how a wallet operates around them (when it reads canaries, how it rolls out a suite, how it handles a forgery) is guidance, in Security Considerations.

### 1. Definitions

- `a || b` is byte concatenation, and `x[i..j]` is bytes `i` (inclusive) to `j` (exclusive) of `x`.
- `u16be(x)` and `u32be(x)` are 2- and 4-byte big-endian encodings, and `u256be(b)` reads 32 bytes as an unsigned integer, most significant byte first.
- `SHA3-256` is as specified in FIPS 202, and `keccak256` is Ethereum's Keccak-256.
- Domain separators are ASCII strings used as written, with no length prefix and no terminator.
- A suite is a KEM with fixed-length public keys and ciphertexts, identified by a one-byte `suite_id` from the table in Section 2. `ss_kem` is its shared secret, and `view_pk` and `view_sk` are a receiver's key pair for it.
- A profile binds the core to one protocol. It states where a receiver's list (Section 4) lives and how it is authenticated, the value `bind` that the envelope binds (Section 6), how a scanner recognizes a payment (Section 7), and what the sender pays.

### 2. Suites

| `suite_id` | KEM | HPKE KEM id | `view_pk` bytes | `ct` bytes | `ss_kem` bytes | specification |
|---|---|---|---|---|---|---|
| `0x01` | X-Wing | `0x647A` | 1216 | 1120 | 32 | draft-connolly-cfrg-xwing-kem-06 |
| `0x03` | ML-KEM-1024 | `0x0042` | 1568 | 1568 | 32 | FIPS 203 |

X-Wing's draft-06 is the version IANA's HPKE KEM registry cites for `0x647A`, and draft-11 has the same test vectors; once X-Wing is published as an RFC, this row is to cite it.
`0x00` and `0xff` are reserved.
`0x02` is held for the candidate of Section 2.1: it is not assigned, and a decoder that does not implement it skips it as an unknown suite (Section 4).
`0xf0` to `0xfe` are for experiments: they MUST NOT appear in a receiver's list on a public network, and a sender MUST NOT pay under one there.
The table is the registry of suite ids.
Outside the experimental range, an id is assigned only by an ERC that meets Section 2.2, and is never reassigned; a suite that breaks keeps its row, since wallets go on scanning it (Section 9).
The HPKE KEM id is the KEM's value in IANA's HPKE KEM Identifiers registry, where one is assigned: it names the KEM, with the same key and ciphertext sizes, while `suite_id` names its use under this ERC.
Each profile names its mandatory suites (Section 11): every wallet of the profile encapsulates to and decapsulates from each of them, and keeps implementing a mandatory suite that it denies, to scan it.

Every ML-KEM encapsulation key MUST pass FIPS 203's encapsulation key check (Section 7.2) before its first use.
Decapsulation of every suite rejects implicitly: a well-formed ciphertext not made for the key gives a pseudorandom value, not an error.
For suite `0x01`, a ciphertext whose X25519 part is a low-order point MAY fail decapsulation, as several implementations do; a scanner treats it as not made for the key.
The outcome does not depend on the key, so it does not affect anonymity.

#### 2.1 A candidate: ML-KEM-768 with salted FrodoKEM-640

This hybrid is not a suite of this ERC: Section 2.2 requires an anonymity proof, and the salted FrodoKEM has none yet.
`0x02` is held for it, so that a later ERC can add it with this encoding once that proof exists.

```
view_pk = u32be(1184) || ek_mlkem(1184) || pk_frodo(9616)                    10804 B
ct      = ct_mlkem(1088) || ct_frodo(9752)                                     10840 B
ss_kem  = SHA3-256("pqsap/mlkem768+frodo640/v1" || ss_mlkem(32) || ss_frodo(16)
                   || ct_mlkem || ct_frodo)                                       32 B
```

FrodoKEM-640-AES is the standard, salted variant, which places no restriction on reusing a key pair, with a 9752-byte ciphertext and a 16-byte shared secret.
ISO/IEC 18033-2 Amd 2:2026 standardizes FrodoKEM but not its 640 parameter set, so the candidate follows the FrodoKEM Internet-Draft, which otherwise matches the ISO text.
The unsalted design of NIST's third round is now the ephemeral variant eFrodoKEM, which requires a fresh key pair after a fairly small number of executions (e.g. 2^8), a bound that a published key paid by strangers cannot enforce.
The anonymity proof of Grubbs, Maram and Paterson covers the round-3 version; for the salted variant, anonymity is not yet shown.
The combiner has the shape of `KeyCombineCCA_H` in NIST SP 800-227 Section 4.6.3 without the encapsulation keys, which that section notes are not needed to preserve IND-CCA security.
The suite binding of Section 3 adds the receiver's key.

#### 2.2 Adding a suite

A later ERC MAY add rows to the table.
It MUST give the suite's identifier, its public key and ciphertext lengths, its shared secret length, the exact specification and version of its KEM, and the KEM's HPKE KEM id if IANA has assigned one.
The KEM MUST be IND-CCA and anonymous under chosen-ciphertext attack (ANO-CCA) in the key-revealing sense of Grubbs, Maram and Paterson: a ciphertext does not reveal which public key it was made for, even to an adversary who also gets the encapsulated key, from which the view tag is derived. For an IND-CCA KEM, anonymity from the ciphertext alone implies it (Bao and Pan, ePrint 2026/396).
For each property, the ERC MUST cite a published proof for the version it specifies, with the proof's model (standard, random oracle or quantum random oracle) and its assumptions.
A proof with conditions counts only if the ERC states them. A property without a proof keeps the KEM out, as it keeps out the candidate of Section 2.1.
For a hybrid, IND-CCA needs a proof that the combiner preserves it from either half, and ANO-CCA a proof for the hybrid, since a hybrid that sends its ciphertexts side by side is anonymous only if each half is.
The combiner's proof covers its halves, not the combiner alone: a combiner that leaves out a half's ciphertext, as X-Wing's leaves out ML-KEM's, also needs that half to be ciphertext second-preimage resistant, and X-Wing's draft says its combiner "cannot be assumed to be secure, when used with different KEMs". A suite that keeps X-Wing's combiner with another KEM therefore needs a proof of its own.
It SHOULD also give test vectors, name an implementation verified for functional correctness, memory safety and constant time or state that none exists, and supply the suite as an `ERCSuite` of the reference model (Reference Implementation): its correctness machine-checked, and its IND-CCA and ANO-CCA as named reductions to stated assumptions, proved or, for a cited proof, stated as the assumption itself.
These are the suite's own obligations; nothing else has to be proved again (Security Considerations, Adding a suite), so they can be met before the suite is needed.
A suite added this way is available to every profile, and the ERC MAY make it mandatory in a profile.

### 3. Derivations

From a suite's `ss_kem`, the receiver's `view_pk` for that suite as published, and the ciphertext `ct` as carried:

```
ss       = SHA3-256("pqsap/kdf/v1" || suite_id || SHA3-256(view_pk) || u32be(len(ct)) || ct || ss_kem)
view_tag = SHA3-256("pqsap/tag/v1" || ss)[0..1]                                   1 B
note_key = SHA3-256("pqsap/note/v1" || ss)                                       32 B
```

A profile MAY derive further values from `ss` under labels of its own, distinct from these, as Section 10.4 derives the stealth tweak.
Each derived value comes from its own digest of `ss`, so the view tag says nothing about the others.

### 4. The receiver's suite list

```
suites = count(1) || entry_1 || ... || entry_count
entry  = suite_id(1) || u16be(len(view_pk)) || view_pk
```

- The entries are in the receiver's order of preference, first preferred.
- A decoder MUST reject a list whose `count` is 0, a list with a `suite_id` twice, and a list with a reserved `suite_id`.
- For a `suite_id` the decoder knows, `len(view_pk)` MUST equal the table's length, and the decoder MUST reject the list otherwise.
- A decoder keeps an entry whose `suite_id` is not reserved and that it does not know, without an error, and a sender skips it, so that a receiver can list a suite before every sender supports it.
- A decoder MUST reject trailing bytes.

The profile says where `suites` is published, inside which encoding, and what authorizes a change to it.
To change its suites or their order, the receiver publishes a new list.

Every viewing key MUST be generated independently, from a cryptographically secure random number generator or from a master secret by a pseudorandom function with independent outputs, and independently of any key the profile defines.
Each component key of a hybrid suite counts as a viewing key, so it MUST NOT be listed on its own or under another suite, or be a key already used outside this ERC.
Which suites to list is the receiver's choice (Security Considerations, Choosing suites to list).

#### 4.1 A commitment instead of the keys

A receiver MAY publish a commitment to its list, and to whatever keys its profile adds, instead of the keys, and deliver them to its senders by a channel of its choice.
The profile gives the commitment's encoding; Section 10.5 gives the ERC-5564 one, 31 bytes.
A sender MUST compute the commitment of what it received and MUST NOT use it unless the result equals the published value.
When the published commitment changes, a sender MUST NOT pay from keys that match the old one; it obtains the new keys, or does not pay.
The keys stay out of public storage only if the channel keeps them private (Security Considerations, Keys off chain).

### 5. Sender

1. The sender reads the receiver's list where the profile publishes it, at the latest state it can verify, directly or through a node it trusts. It MUST NOT use a copy older than its last read of that list.
2. It decodes the list (Section 4), after checking it against the commitment if the receiver published one (Section 4.1), and walks the entries in order. It picks the first entry whose suite the profile lists as `default` or `backup` (Section 12), which it implements, which is not on its deny list (Section 8), and whose `view_pk` passes the suite's key checks.
3. If no entry qualifies, the sender MUST NOT pay under this ERC. Whether to pay another way is the sender's policy, subject to its deny list.
4. It draws fresh randomness from a cryptographically secure random number generator for every payment, encapsulates to the chosen `view_pk`, and derives `ss`, `view_tag` and `note_key` (Section 3).
5. It builds the envelope (Section 6) and pays and announces as the profile says.

After the sender learns that the scheme authorizing a receiver's list is broken (for example, a notice that ECDSA has fallen to a quantum computer), a new list for that receiver may be forged. For such a receiver the sender:

- MUST keep using the list it trusted before forgery became possible, and
- MUST pause payments to that receiver under this ERC when the published list shows a change it cannot authenticate, removals and reorderings included, rather than choose again from the changed list.

A sender that held no trusted list for a receiver before forgery became possible MUST NOT pay that receiver under this ERC until it can authenticate one.
A forged removal can move one receiver onto a suite others do not use and single them out, or remove a preferred suite before senders deny the remaining one.
With the pause, a forged list can at worst stop payments, provided the trusted list predates any forgery; a forgery made before a public notice breaks that assumption.
When a sender starts to consider forgery possible, and how it resumes, is guidance (Security Considerations, Pausing after a forgery).

### 6. Envelope

```
envelope    = suite_id || ct || view_tag || sealed_note
ad          = suite_id || ct || view_tag || bind
sealed_note = ChaCha20-Poly1305(key = note_key, nonce = 12 zero bytes, aad = ad, plaintext = note)
```

- `bind` is the value the profile ties the note to, such as the stealth address under Section 10, or a shielded pool's note commitment.
- The note is opaque to this ERC; the profile says what it carries.
- The nonce is fixed because `note_key` is used once.
- `sealed_note` is `len(note) + 16` bytes, and MAY be empty when the profile carries no note, with the envelope ending at the view tag.
- A contract or circuit that has to commit to the envelope SHOULD commit to `keccak256(envelope)` or another hash of it, and not to its layout, so that adding a suite changes no contract or circuit. Such a commitment shows that the bytes are intact, and says nothing of whether they decrypt to a usable note (Security Considerations, Delivery).

### 7. Scanner and recipient

Given an envelope, a scanner:

1. reads `suite_id`, `ct` and `view_tag`, and skips the envelope if it holds no key for that suite or if `len(ct)` differs from the suite's length;
2. for each viewing key it holds for that suite, newest first, computes `ss_kem = Decaps(view_sk, ct)`, then `ss`, and compares `view_tag(ss)` with the envelope's view tag;
3. on a tag match, applies the profile's match rule, which tells whether the payment is the receiver's;
4. on a match, records the payment, and opens `sealed_note` if present.

A decapsulation never fails, so a scanner MUST NOT treat a successful decapsulation as a match.
If the match succeeds but `sealed_note` fails to open, the scanner MUST still report the payment and mark the note invalid.
A receiver MUST keep scanning with the keys of every suite it has ever listed, since payments made before a change still arrive under them.

#### 7.1 Errors and skips

| condition | behavior |
|---|---|
| envelope shorter than a suite id, a view tag and the suite's `ct` | skip |
| `suite_id` unknown, or no key held for it | skip |
| `len(ct)` not the suite's length | skip |
| view tag mismatch | skip |
| the profile's match rule fails | skip |
| match, `sealed_note` fails to open | report the payment, mark the note invalid |
| match, no `sealed_note` | report the payment, with no note |
| list with `count` 0, trailing bytes, a duplicate or reserved `suite_id`, or a known suite's key of the wrong length | error, at decoding |
| commitment published, and no delivered list that matches it | list not used by the sender |
| ML-KEM encapsulation key fails FIPS 203's check | entry not used by the sender |

The profile adds its own rows (Section 10.7).

### 8. Deny lists and canaries

A wallet keeps a local deny list of `suite_id`s, and of whatever else its profile lets a receiver list, such as spending schemes.
It MUST let its user add to it.
A sender MUST NOT encapsulate to a denied suite, whatever the receiver lists.
When a wallet adds a suite, from a notice or from canaries, is guidance (Security Considerations, Acting on notices and canaries).

A canary is posted to a contract with this interface:

```solidity
interface ISuiteCanary {
  event CanaryPosted(uint256 indexed id, uint8 indexed suite, address indexed poster,
                     bytes32 secretHash, bytes publicKey, bytes ciphertext);
  event CanaryClaimed(uint256 indexed id, uint8 indexed suite, address indexed poster,
                      address claimant, bytes secret);
  function post(uint8 suite, bytes calldata publicKey, bytes calldata ciphertext, bytes32 secretHash)
    external returns (uint256 id);
  function claim(uint256 id, bytes calldata secret) external;   // reverts unless keccak256(secret) == secretHash
}
```

A canary for a suite is a public key of the suite, a ciphertext to it and `keccak256(ss_kem)`, posted with `post`; it is claimed when `claim` reveals `ss_kem`.
Canaries are per suite, so one canary contract serves every profile.

### 9. When a suite breaks

A wallet that denies a broken suite stops encapsulating to it (Section 8), and its receivers keep scanning it (Section 7).
A receiver with a surviving suite listed needs no transaction, provided the sender implements that suite and trusts the list.
What else a wallet does depends on what broke, and is guidance (Security Considerations, Responding to a break), as are breaks of what a profile adds, such as a spending scheme (Section 10.8).

### 10. Profile: ERC-5564 stealth addresses

#### 10.1 Scheme and definitions

- `SCHEME_ID` is the ERC-5564 `schemeId` of this profile, assigned at filing.
- The mandatory suites are `0x01` and `0x03`: every wallet of this profile MUST implement both, to encapsulate and to decapsulate, so that a receiver who lists either can be paid and can scan.
- `n` is the order of the secp256k1 group and `G` its generator. A valid scalar is an integer `k` with `0 < k < n`, encoded as 32 big-endian bytes.
- Points use the 33-byte compressed SEC1 encoding with tag `0x02` or `0x03`, and `uncompressed(P)` is `0x04 || x || y`.
- A spending scheme says which one-time address a sender pays and how the receiver spends from it, identified by a one-byte `spend_id` from the table in Section 10.2.

#### 10.2 Spending schemes

| `spend_id` | one-time address the sender pays | key that spends | `spend_pk` |
|---|---|---|---|
| `0x01` | `address(stealth_pk)`, an externally owned account | `stealth_sk` | 33-byte compressed secp256k1 point |
| `0x02` | `account(address(stealth_pk))`, a counterfactual smart account | `stealth_sk` until the account rotates its validator, then that validator's key | 33-byte compressed secp256k1 point |

Both schemes use `stealth_pk = spending_pk + H(ss)*G` (Section 10.4), with the scheme's `spend_pk` as `spending_pk`; they differ only in the address the sender pays.
`0x00` and `0xff` are reserved, and `0xf0` to `0xfe` are for experiments, as for suites.

For `0x02`:

```
signer   = address(stealth_pk)
initcode = ACCOUNT_INITCODE_PREFIX || 12 zero bytes || signer
account  = keccak256(0xff || ACCOUNT_FACTORY || 32 zero bytes || keccak256(initcode))[12..32]
```

`ACCOUNT_FACTORY`, the address of a factory that deploys its calldata with CREATE2 and a zero salt, and `ACCOUNT_INITCODE_PREFIX` are fixed at filing, per chain.
The account that `initcode` deploys MUST:

- accept a transaction authorized by its current validator, initially a secp256k1 ECDSA signature by `signer`;
- let its current validator replace itself with another, in the same transaction that deploys the account;
- answer EIP-1271 under its current validator.

The account is deployed by its first transaction, for example an EIP-8141 frame transaction that deploys it, verifies the signer and rotates the validator, paid from the account's own balance.

#### 10.3 Adding a spending scheme

A later ERC MAY add rows to the table.
It MUST give the one-time address as a function of public data and `ss`, domain-separated by its `spend_id` where its key structure differs from `0x01`'s, and the length and encoding of `spend_pk`.
It MUST state the model and the reference for each of these claims, or state that a claim is open:

1. its signatures are existentially unforgeable under chosen-message attack;
2. its one-time addresses do not link to each other or to `spend_pk`;
3. a break of any KEM suite reveals at most which payments are the receiver's, never a key that spends them.

#### 10.4 Stealth keys

```
base     = SHA3-256("pqsap/tweak/v1" || ss)
if 0 < u256be(base) < n:  H(ss) = u256be(base)
else:                     fail

stealth_pk          = spending_pk + H(ss)*G
stealth_sk          = (spending_sk + H(ss)) mod n
address(stealth_pk) = keccak256(uncompressed(stealth_pk)[1..65])[12..32]
```

As in ERC-8441, an implementation MUST NOT reduce `base` mod `n` or derive another candidate.
On failure the sender draws fresh randomness, and a scanner skips the announcement.
The address a sender pays depends on the spending scheme (Section 10.2).

#### 10.5 Meta-address and registration

```
meta        = 0x01 || spending_pk(33) || suites                                    version 1
meta        = 0x02 || spend_count(1) || spend_entry_1 || ... || suites              version 2
spend_entry = spend_id(1) || u16be(len(spend_pk)) || spend_pk

commitment  = 0x03 || SHA3-256("pqsap/meta/v1" || meta)[0..30]                     version 3, 31 bytes
```

`suites` is the list of Section 4.

- The first byte is the format version, `0x01`, `0x02` or `0x03`. A decoder MUST reject any other version.
- Version 3 is the commitment of Section 4.1: its 30 bytes are the first 30 bytes of the hash of a version 1 or 2 `meta`, which the receiver delivers off chain, as bytes or in the text form of ERC-5564's stealth meta-address, `st:<shortName>:0x` followed by `meta` in hex. A decoder MUST reject a version 3 value of any other length, and a `meta` that is itself version 3.
- Version 1 lists one spending scheme, `0x01`, with `spending_pk`.
- In version 2, `spend_count` MUST be at least 1, the `spend_id`s MUST be distinct and not reserved, and the spending entries are in the receiver's order of preference. `0x01` and `0x02` MAY carry the same key. An entry whose `spend_id` the decoder does not know is skipped; a known scheme's `spend_pk` of the wrong length or not a valid point makes the decoder reject the meta-address. A meta-address whose spending entries are all unknown decodes with no spending scheme, and a sender does not pay under it. A receiver that lists `0x01` alone MAY use either version.
- A decoder MUST reject trailing bytes and an invalid `spending_pk`.

A receiver MUST register `meta`, or its version 3 commitment, with ERC-6538 `registerKeys(SCHEME_ID, value)`, or `registerKeysOnBehalf`.
To change its suites, its spending schemes or their order, the receiver registers a new value.
To leave the scheme, it registers an empty value, and a sender MUST treat an empty entry as unregistered.

The spending key MUST be generated independently of every viewing key, and a wallet MUST NOT use the spending key as a viewing key.

A quantum computer that breaks ECDSA also forges the signatures that `registerKeysOnBehalf` accepts (EIP-712), which is the break the pause rule of Section 5 is for; how a receiver keeps its entry authentic after it is guidance (Security Considerations, Pausing after a forgery).

A sender, besides Section 5, picks the first spending entry whose scheme it implements and does not deny, and MUST NOT pay under `SCHEME_ID` if none qualifies.

#### 10.6 Announcement

Announcements use ERC-5564's `announce(schemeId, stealthAddress, ephemeralPubKey, metadata)` unchanged:

| argument | value | length |
|---|---|---|
| `schemeId` | `SCHEME_ID` | |
| `stealthAddress` | the chosen spending scheme's one-time address | 20 B |
| `ephemeralPubKey` | `suite_id \|\| ct` | 1 B plus the suite's `ct` length |
| `metadata` | `view_tag`, optionally followed by `sealed_note` | 1 B, or at least 17 B |

- `bind` is `address(stealth_pk)`. It equals `stealthAddress` under spending scheme `0x01`. Under `0x02`, `stealthAddress` is the account's address while `bind` stays `address(stealth_pk)`, so the sealed note does not depend on the spending scheme.
- A sender MAY put ERC-5564's token metadata (token address and amount) in the note, which then travels encrypted.
- The view tag MUST be the first byte of `metadata`, as ERC-5564 requires.

#### 10.7 Match rule and recipient

On a view tag match (Section 7), the scanner computes `H(ss)` and, for each spending scheme it lists, that scheme's one-time address for `spend_pk + H(ss)*G`, and compares each with `stealthAddress`.
The address comparison is the match rule.
A scanner SHOULD deduplicate matches by stealth address, since `announce` is permissionless and announcements can be replayed, and MUST keep scanning with the keys of every spending scheme it has ever listed.

The recipient computes `stealth_sk = (spending_sk + H(ss)) mod n` and SHOULD check that the matched address follows from `address(stealth_sk*G)` under the matched spending scheme.
Under `0x02`, when to rotate the account's validator is guidance (Security Considerations, Spending schemes of the ERC-5564 profile).
As in ERC-8441, a one-time key and its `ss` together give the spending key, so an implementation MUST NOT disclose both for the same payment.

Rows this profile adds to Section 7.1:

| condition | behavior |
|---|---|
| `ephemeralPubKey` empty, or `metadata` empty | skip |
| `H(ss)` fails its range check | skip |
| derived address differs from `stealthAddress` | skip |
| `meta` version unknown, invalid `spending_pk`, duplicate or reserved `spend_id`, or a known spending scheme's key of the wrong length | error, at decoding |

#### 10.8 When secp256k1 breaks

Spending schemes `0x01` and `0x02` both start from a secp256k1 key, and a wallet's deny list covers them (Section 8).
A receiver whose entry is version 1, which lists `0x01` alone, needs a version 2 entry listing `0x02`, written with an authorization that survives the break.
What wallets do then is guidance (Security Considerations, When secp256k1 breaks).

### 11. Other profiles

A profile for another protocol is a delivery profile of the delivery descriptor ERC whose delivery choice is the agility part (Section 12).
Its members MUST state:

1. in `address`: where a receiver's list (Section 4) is published, in what encoding, what authorizes a change to it, and the encoding of a commitment to it if it allows one (Section 4.1);
2. in `note_encryption.bind`: `bind` (Section 6), a public value that ties the note to the payment;
3. in `match`: its match rule (Section 7), a check against public data that a decapsulation alone cannot pass;
4. in `one_time_address`: what the sender pays, and what the receiver needs to spend it, with the claims of Section 10.3 for its spending keys where it defines them;
5. in `notification` and `envelope`: where the envelope travels, and that any contract or circuit commits to its hash rather than its layout;
6. in `agility.mandatory_suites`: its mandatory suites (Section 2), at least one.

A profile SHOULD let the envelope be carried apart from the paying transaction, or off the public channel altogether.

As an informative example, a shielded pool whose transfers already take a variable memo that the proof binds by hash can carry the envelope in that memo: `bind` is the output note's commitment, the match rule recomputes that commitment from the opened note, and the receiver's list travels with the pool's receiving address.
The companion repository's Railgun demonstration does this with suite ids `0xf1` and `0xf2` from the experimental range, with no circuit or contract change.

### 12. The agility part

This section defines the extension `agility` of the delivery descriptor ERC (its Section 5).
Its JSON Schema is in [`assets/agile-kem-suites/agility.schema.json`](./assets/agile-kem-suites/agility.schema.json).
Sections 1 to 9 are one choice of its members: one-byte suite ids, reserved `0x00` and `0xff`, experimental `0xf0` to `0xfe`, the binding of Section 3, the order of Section 5 and the deny list of Section 8.
The companion repository's descriptor of the ERC-5564 profile of Section 10 is one such delivery profile.

The members of `agility`:

| member | value |
|---|---|
| `suite_id_bytes` | the suite id's length, 1 to 4 bytes |
| `reserved_ids` | ids no suite takes |
| `experimental_ids` | OPTIONAL. `first` and `last`, the range of ids for experiments |
| `binding` | `where` the suite id is bound into the secret, and the `construction` |
| `unknown_suite` | what a receiver and a sender do with a suite id they do not know |
| `order` | whose order a sender follows, and how it picks |
| `max_active_suites` | the most suites the profile has in the roles `default` and `backup` at one time |
| `deny` | the rule for a denied suite |
| `canary`, `pause` | OPTIONAL. The profile's canaries (Section 8), and its rule for registry changes after a break of the signature scheme (Section 5) |
| `mandatory_suites` | OPTIONAL. The suites every implementation of the profile encapsulates to and decapsulates from |
| `suites` | each suite's `id`, `name`, `kem` (a KEM descriptor's id), `role` (`default`, `backup` or `retired`), and OPTIONAL `listed_component` and `address_components` |

A hybrid suite whose receivers keep one component's key in the address, such as a protocol's existing elliptic curve key, names the component whose key the list carries in `listed_component`, and maps each other component to the address field that carries its key in `address_components`.

A profile with the agility part is valid only if:

1. The envelope's first field is `suite_id`, `suite_id_bytes` long, and its ciphertext fields take the length of the chosen suite's KEM.
2. Suite ids are distinct, `suite_id_bytes` long, and none is reserved.
3. `experimental_ids`, if present, has `first` and `last` of `suite_id_bytes` each, `first` not above `last`, and no reserved id between them.
4. Each suite's `kem` is a valid KEM descriptor's id, and its `name` is that descriptor's name.
5. A `listed_component` is a component of the suite's KEM; an address component's field exists in a form and has that component's `pk` length.
6. The suites in the roles `default` and `backup` number at most `max_active_suites`, and one of them, and only one, is `default`.
7. `mandatory_suites` are listed suites; `binding` and `unknown_suite` are stated; a form carries `suites`, a list of ids `suite_id_bytes` wide (delivery descriptor ERC, Section 3.3), with the profile's `reserved_ids` as its reserved ids.

The roles:

- a sender picks the first suite in the receiver's order that the profile lists as `default` or `backup`, that it implements and has not denied, and whose key passes the suite's input checks; it skips an id the profile does not list;
- a sender MUST NOT encapsulate to a `retired` suite; a receiver keeps scanning for payments under it (Section 7) and SHOULD NOT list it.

The agility part adds `suites` to the receiver's part: the receiver's suites in its order, each `id` and `pk`.
In it:

1. a reserved id makes the part invalid;
2. an id the profile does not list is allowed, with its key as opaque bytes, and a sender skips it;
3. each key of a suite the profile lists has the `pk` length of the KEM the receiver lists for it: the suite's KEM, or its `listed_component`.

The vectors of the agility part are in [`assets/agile-kem-suites/vectors.json`](./assets/agile-kem-suites/vectors.json): 23 lists decoded with one-byte and two-byte ids, including reserved, repeated, unknown and empty cases; 5 envelopes; 9 suite choices under the roles and deny lists; and 9 valid and 24 invalid profiles and receiver's parts, each naming its rule by a label the file's header defines (`B1` the experimental range, `B2` the list, `B3` the roles, `B4` the active suites, `B5` the mandatory suites, `B6` the receiver's part, `agility` the other rules above).

## Rationale

### Why a core and profiles

The requirements on a suite, the derivations, the envelope, the sender's choice, deny lists and canaries are the same for any protocol that carries a KEM ciphertext to a receiver.
With one core, protocols share the suite table, its proofs and implementations, and one canary per suite, so a suite added or denied once applies to all of them.
What differs is where keys live and what a payment is, which a profile states.
The ERC-5564 profile is normative because it has a deployed registry and announcer, test vectors and a working wallet; other profiles need their protocols' adoption.

### Why one suite byte, and one `schemeId` in the ERC-5564 profile

One `schemeId` per suite would need one ERC-6538 entry per suite and gives no order across them.
With one `schemeId`, the order lives in one entry, a sender needs one lookup, and a broken suite is skipped without the receiver doing anything.
A byte suffices for the suites a wallet can carry, and the reserved range leaves room for experiments.

### Why spending schemes, and why `0x02`

A KEM suite and a spending scheme fail independently, so the ERC-5564 profile lists them separately and a sender picks each on its own.
`0x02` lets spending move before a quantum computer arrives.
A fresh stealth address shows no public key onchain until its first transaction, since its address and its init code hold only hashes.
While the KEM holds, a quantum adversary that recovers `spending_sk` from the registry still lacks `H(ss)`, which needs the shared secret.
So the account's first transaction can deploy it and rotate to a surviving validator, with the secp256k1 key signing once.
`0x01` and `0x02` share the tweak because they share a key structure; a scheme with another structure takes its own derivation (Section 10.3).

### Why the suite id is bound into `ss`

`suite_id` is public and unauthenticated.
Without the binding, a ciphertext relabeled with another suite's id could be decapsulated under that suite's key when two suites share a key format.
Hashing `suite_id`, the receiver's key and the ciphertext into `ss` makes a relabeled envelope decapsulate to an unrelated secret.

### Why the view tag and the other values come from `ss`

As in ERC-8441, a tag computed before the post-quantum half would let a quantum adversary rule out most candidate receivers.
The tag, the note key and the stealth tweak come from separate digests, so the tag says nothing about the others.

### Why SHA3-256 and ChaCha20-Poly1305

SHA3-256 matches the hashing inside ML-KEM and X-Wing, and SP 800-227's `KeyCombineCCA_H` takes a SHA-3 hash.
ChaCha20-Poly1305 is constant-time in software without hardware support, which matters on phones.
Every derivation runs off-chain, so neither needs a precompile.

### Why a 31-byte commitment

ERC-6538 stores an entry as `bytes`, and Solidity stores a byte array of at most 31 bytes in the same storage slot as its length, so the version byte and 30 bytes of hash take one slot, as a 20-byte hash would.
Twenty bytes would resist a forged `meta` (a second preimage, about 2^160 work, or 2^80 with Grover's algorithm), but give only about 2^80 collision resistance, which a receiver could use to give each sender a different `meta` under one commitment and so tag its senders.
Thirty bytes give about 2^120.
The commitment covers the whole `meta`, spending keys included, so the spending keys stay off chain too.

### Why a sealed note

The note gives a payment a private field, for token details or a protocol's note data, under the same KEM.
In the ERC-5564 profile it also moves ERC-5564's token metadata, which is public under `schemeId` 1, inside the encryption.

### Why these two suites, and why the anonymity requirement

X-Wing is the hybrid default during the transition, with an anonymity analysis (Bao and Pan, ePrint 2026/396).
Suite `0x03` is the larger ML-KEM parameter set, for receivers who want more margin than ML-KEM-768; it is also the key establishment of NSA's CNSA 2.0 at every classification level of national security systems (NSA advisory PP-26-4956, December 2026).
Both meet Section 2.2 under the conditions on ML-KEM's anonymity given in Security Considerations.
Confidentiality alone does not keep the receiver hidden, so a fallback has to keep both, and Section 2.2 admits no KEM whose anonymity is open.
ML-KEM-768 with salted FrodoKEM-640 would hedge confidentiality against a break of module lattices that spares plain LWE, and stays a candidate until the salted variant's anonymity is shown (Section 2.1).
A code-based suite, with HQC as the candidate, would hedge every lattice assumption once it has a clean anonymity result.

### Crypto agility

RFC 7696 (BCP 201) and NIST CSWP 39-upd1 set out practice for algorithm agility, and this ERC follows it where a protocol without negotiation can.

- Each list entry and each envelope names its suite, as RFC 7696 Section 2.1 requires, and a suite is one KEM listed whole, the "explicit composite" of RFC 9958 Section 13.3.2, not a combination chosen at run time.
- Section 2 is the registry RFC 7696 Section 2.1 asks for: an id is never reassigned, and a broken suite keeps its row. It gives each KEM's HPKE KEM id, so a suite names a KEM other protocols recognize; `suite_id` stays one byte, and exists only for a KEM that meets Section 2.2, which HPKE's registry does not require.
- RFC 7696 Section 2.2 requires strong mandatory algorithms, and its Section 3 calls two independent sets, a primary and a secondary, ideal. The ERC-5564 profile makes `0x01` and `0x03` mandatory (Section 10.1). X-Wing survives a break of ML-KEM alone against classical adversaries, through its X25519 half, but the two share Module-LWE, so they are not independent against a quantum break of it (Section 4).
- There is no negotiation. As S/MIME user agents share the algorithms they accept in preference order (RFC 7696 Section 2.3), the receiver lists its suites and the sender picks. The integrity RFC 7696 Section 2.4 asks of a negotiation comes from the profile's authorization of the list and from the commitment of Section 4.1.
- Each wallet decides when to stop paying under a suite, through its deny list, as RFC 7696 Section 2.3 lets each installation select its own date. A denied suite is still scanned (Section 9), as RFC 7696 Section 4 keeps older algorithms to recover stored data and NIST CSWP 39-upd1 Section 4.1 still allows decryption under an algorithm that policy no longer allows.
- A viewing key belongs to one suite (Section 4), as NIST CSWP 39-upd1 Section 3.2 associates a key with a particular algorithm and RFC 9958 Section 13.3.3 forbids reusing an existing key as a component of a hybrid key.
- NIST IR 8547 Section 4 deprecates quantum-vulnerable public-key cryptography after 2030 and disallows it after 2035, and its Section 4.1.2 recommends ML-KEM-768, the post-quantum half of X-Wing, as the default parameter set. Both suites carry ML-KEM; in the ERC-5564 profile, what stays quantum-vulnerable is the spending scheme `0x01`, which `0x02` lets a receiver leave (Section 10.8).

The guidance leaves out two things this ERC needs.
RFC 7696 Section 4 and NIST CSWP 39-upd1 Section 3.4.2 count each extra option as code to get wrong and attack surface; here each extra suite also splits receivers into smaller anonymity sets (Security Considerations, The suite id is visible), so the profile keeps two suites and the candidate of Section 2.1 stays out.
And the guidance has a standards body or an operator date a transition; for a break nobody announces, the canary of Section 8 dates it.

### Cost

For the ERC-5564 profile, on a local chain running the execution specifications at the bogota fork (EIP-8037 state gas included), with ERC-5564 announcer and ERC-6538 registry contracts deployed there:

| step | gas |
|---|---|
| registering an entry listing `0x01` and `0x03` (2,825 bytes) | 9,996,612 |
| paying under `0x01`: transfer to a fresh stealth address and announcement | 255,862 |
| paying under `0x03`, with a 1,591-byte envelope (5-byte note) | 266,831 |
| a `0x02`-spending-scheme account's first transaction: deploy, verify the signer, rotate the validator and write that entry | 10,181,680 |
| the same first transaction without the registry write | 196,497 |

State gas for the registry entry dominates, in the fourth row too.
A version 2 entry listing spending schemes `0x02` then `0x01` and the same suites is 2,865 bytes and costs 10,107,671 gas. With the candidate of Section 2.1, a 12,061-byte entry costs 41,929,926 gas to register and a payment 731,912.
Figures vary by up to about 200 gas between runs, with the zero bytes of random keys and ciphertexts.
These figures are not mainnet prices and will move with any repricing.
A version 3 commitment replaces such an entry with 31 bytes in one storage slot: 129,593 gas to register, against 9,996,708 for the same entry in full on the same chain, and 31,685 gas to replace.

## Backwards Compatibility

The core needs no consensus change, no new opcode and no new contract for payments; the canary contract of Section 8 is new, and optional.

The ERC-5564 profile calls ERC-5564's `announce` and ERC-6538's `registerKeys` as deployed.
Spending scheme `0x02` needs its account factory and account code deployed at fixed addresses on each chain, and a chain with frame transactions, or a sponsor, for the account's first transaction.
A version 1 meta-address stays valid, and means spending scheme `0x01` alone.
It departs from two ERC-5564 conventions.
The meta-address is not of length `n` or `2n`, since it carries several keys.
`metadata` after the view tag carries `sealed_note` rather than ERC-5564's plaintext token metadata, so a tool that reads `metadata[1..57]` as token data gets ciphertext.
Tools that assume `schemeId` 1 lengths have to branch on `schemeId` first.

A protocol that adopts another profile changes where it carries its ciphertext once, to an envelope it commits to by hash; after that, adding a suite changes none of its contracts or circuits.

## Test Cases

Conformance vectors are in the companion repository's `erc/assets/vectors/`: the derivations, the range check, the meta-address encoding, the sender's choice and the errors and skips of Sections 7.1 and 10.7, with the command, the commit and each file's SHA3-256 in its README. The reference implementation recomputes them in its tests.
The range check's failure cannot be reached from an announcement without a SHA3-256 preimage, so its vectors test the function directly.

The vectors of the agility part (Section 12) are in `erc/assets/agile-kem-suites/vectors.json`, next to the delivery descriptor ERC's in `erc/assets/delivery-descriptor/vectors.json`; one generator writes both, and an independent JavaScript check recomputes them.

Behavior tests of the requirements, each with the outcome a conforming wallet MUST reach:

| test | outcome |
|---|---|
| a sender denies the first listed suite | it pays under the next one, and the receiver finds both payments with no transaction |
| a new suite is added | only the suite's implementation and the suite table change |
| an envelope is relabeled with another suite's id | not found |
| a receiver's list is changed after a notice that its authorization broke, by a removal or a new key, without surviving authentication | the sender pauses payments to that receiver |
| under the ERC-5564 profile, a receiver lists spending scheme `0x02` | the sender pays the account address, and the receiver finds it, deploys the account and rotates its validator in one transaction |
| a receiver publishes a commitment and delivers its keys off chain | the sender pays only from keys that match the published commitment, and not from keys that match a superseded one |

Behavior tests of the guidance, informative:

| test | outcome under the guidance |
|---|---|
| one of `N` canaries is claimed by its poster | the suite is not denied |
| all `N` canaries are claimed | the suite is denied, and nothing else changes |
| crafted ciphertexts arrive under a suite with a leaking implementation | the scanner does not decapsulate them until a fixed implementation ships |

## Reference Implementation

The `wallet/` crate of the [companion repository](https://github.com/4w44h9jckz-boop/kem-agi-4-privacy) implements the ERC-5564 profile: both suites, both spending schemes, the meta-address in versions 1 and 2, the sender's choice with deny lists and the pause rule, scanning, the sealed note and the canary contract with the `N`-poster rule, and runs all nine behavior tests above on a local chain, with `N` = 3 posters.
The companion repository's checklist kit runs these steps against a wallet and its delivery profile; it is a test aid, and passing it is not a condition of this ERC.
It also derives `0x02` account addresses and runs the account's first transaction (deploy, verify, rotate, re-register) on a local chain with EIP-8141 frame transactions, with its devnode's factory at `0x00000000000000000000000000000000008141f0`.
Its X-Wing is draft-connolly-cfrg-xwing-kem-06, the version Section 2 pins, and it passes draft-11's three test vectors too, which equal draft-06's byte for byte.
It implements the candidate of Section 2.1 only behind a build feature, for local experiments; a default build skips `0x02` as an unknown suite, and the conformance vectors do not include the candidate.
The repository's Railgun demonstration carries the envelope in Railgun's `memo` field, an instance of Section 11's example.

A Lean 4 model in `spec/lean/`, generic in the KEM and the spending scheme, models the ordered suite and spending-scheme lists, the sender's choice with deny lists, the scanner and the pause rule. From each listed suite's KEM correctness alone it proves that every payment a sender makes under any deny lists is found, under the spending scheme it chose, and that its one-time key and note open; that a denied suite or scheme is never chosen; the two non-interference facts of Security Considerations, Adding a suite; and that under a commitment a sender pays only from delivered keys that match it. Adding a fourth toy suite took 19 added lines in one file and no other change (companion repository `75ec0de`). The model replaces the KDF binding with one type per suite and the meta-address encoding with an abstract decoder, and leaves out canaries, the flagged-implementation rule and every probabilistic property. `wallet/scripts/differential.py` compares the crate's generic code with the model's trace, on 364 inputs with toy suites.

A second layer in `spec/vcvio/`, on VCVio, defines `ERCSuite`: a KEM with its correctness, and its IND-CCA and key-revealing ANO-CCA as named reductions to stated assumptions, so a suite cannot be built without naming them; a cited property is its own assumption and appears in every bound. The list theorems hold on lists of `ERCSuite`s. X-Wing's suite record has its IND-CCA proved from either half, with the combiner a classical random oracle: from ML-KEM-768's IND-CCA alone, or from X25519's strong Diffie-Hellman and ML-KEM-768's ciphertext second-preimage resistance. Key-revealing ANO-CCA is proved from IND-CCA and anonymity from the ciphertext alone, for any KEM, and X-Wing's in the same random oracle model by two routes: from its IND-CCA and ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys, which Bao and Pan prove on paper; or from ML-KEM-768's anonymity with a plaintext-checking oracle and the collision resistance of its shared-secret derivation, both assumed (Security Considerations, Anonymity of each suite). SAP receiver unlinkability for one payment is proved from the chosen suite's IND-CCA and ANO-CCA, with the derivations a random oracle and the tweak acting transitively on spending keys, for suites in the standard model such as `0x03`, and for X-Wing's suite with its combiner also a classical random oracle. The quantum random oracle model is not modeled, and perfect correctness stands in for ML-KEM's decryption failures. ML-KEM's IND-CCA and ANO-CCA are cited. The status table under Security Considerations, Adding a suite, lists each term. Every theorem in both layers rests only on Lean's standard axioms (companion repository `bench/results/2026-12-12-lean-spec-check.json`).

The reference `SCHEME_ID` is `0x50514147`, experimental and unassigned.

## Security Considerations

### What this ERC protects, and what it does not

It protects who was paid and the sealed note, for payments made under a suite that holds.
Agility protects payments made after a swap.
Envelopes under a broken suite stay readable by anyone who stored them, and a public announcement log is permanent.
Viewing keys are long-lived, so there is no forward secrecy: whoever later obtains one reads every envelope sent to it.
Spending is the profile's: under the ERC-5564 profile's `0x01`, spending stays secp256k1, as in ERC-5564 `schemeId` 1 and ERC-8441, so a quantum adversary can spend from a stealth address once it learns its public key; under `0x02`, spending moves to whatever validator the account rotates to on its first transaction.

### Spending schemes of the ERC-5564 profile

`0x02` protects spending only if the account rotates before a quantum adversary learns its secp256k1 key.
As guidance, the recipient rotates the account's validator, in the account's first transaction, to one that survives the breaks it plans for, so that the secp256k1 key signs once.
That key is hidden until the first transaction while the KEM holds, and that transaction shows it once, so after a quantum computer is feared it goes through a private route.
The validator it rotates to, and whatever can recover or upgrade the account, has to survive the break.
The account's factory and code are fixed per chain, and their audit is part of the scheme's security.
EIP-8141 frame transactions are a draft.

### Anonymity of each suite

Each suite's privacy rests on its KEM being IND-CCA and anonymous, as Section 2.2 requires.
X-Wing is anonymous in the classical random oracle model if ML-KEM-768 is IND-CCA, weakly anonymous and pseudorandom under the wrong key (WCPR-CCA), with no assumption on X25519, whose ciphertext does not depend on the key (Bao and Pan, Corollary 1); with IND-CCA, weak anonymity gives full anonymity.
The machine-checked version (Reference Implementation) has two routes: one needs ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys, which Bao and Pan prove (Theorem 4); the other needs its anonymity with a plaintext-checking oracle and the collision resistance of its shared-secret derivation.
Anonymity alone is not enough, since a first half that answered every invalid ciphertext with one fixed secret would let a decapsulation query of X-Wing link the challenge to its key; ML-KEM's implicit rejection answers with a pseudorandom secret instead.
Round-3 Kyber is anonymous (Maram and Xagawa, ePrint 2022/1696).
FIPS 203 does not claim anonymity; as ERC-8441 reports, CRYPTREC's evaluation (CRYPTREC-EX-3502-2025, Section 4) concludes that ML-KEM yields anonymity in the quantum random oracle model when used with a symmetric scheme, provided ML-KEM is strongly collision-free under chosen-ciphertext attack and its K-PKE is strongly disjoint-simulatable and correct.
These are the conditions under which suites `0x01` and `0x03` meet Section 2.2.
Round-3 FrodoKEM is anonymous (Grubbs, Maram and Paterson, ePrint 2021/708), but its key pairs cannot be reused by strangers, and the salted variant is not yet shown to be anonymous, which keeps the candidate of Section 2.1 out.
A hybrid that sends its ciphertexts side by side keeps the content secret while either half holds, but loses the receiver if either half leaks it: in X-Wing only ML-KEM can, since X25519's ephemeral key fits every receiver.

### Structured lattices

Both suites rest on Module-LWE over the power-of-two cyclotomic ring of degree 256.
On 2026-11-30 the Cryptography Incident Review Group assessed a quantum, quasi-polynomial-time algorithm "for attacking certain module-lattice problems, including some versions of Ring- and Module-LWE", over power-of-two cyclotomic rings, as "galactic" at ML-KEM's sizes: even 2^1000 quantum operations would be "far below its cost" for ML-KEM-512 (cirg.org/statements/1).
Its speedup grows with the ring degree, which ML-KEM keeps at 256 at every level, rather than with the rank, although the review group still recommends the highest level an application can support.
It is not a break in the sense of Section 9, and no wallet needs to deny a suite for it.
It argues for adding a suite from another foundation first, such as the candidate of Section 2.1 once its anonymity is shown; the review group recommends hybrids of different foundations, and agile systems.

### The suite id is visible

`suite_id` narrows the receivers a payment could be for to those who list its suite, and payments under a rare suite stand out.
The ciphertext length shows the suite as well.
Hiding the suite would need trial decapsulation under every suite and padding to the largest, which this ERC does not specify.
A rushed move to a new suite briefly leaves few receivers in it.

### Choosing suites to list

Guidance.
A receiver that lists suites whose security rests on different hard problems keeps a listed suite standing when one family breaks.
Of this ERC's suites, X-Wing hedges a break of ML-KEM alone, since its X25519 half still holds against classical adversaries; both rest on module LWE, so neither hedges a quantum break of it.
Under the ERC-5564 profile, a receiver that lists at least one mandatory suite while it trusts it can be paid by every wallet of the profile.

### Rolling out a suite

Guidance.
A suite listed and implemented before it is needed turns a break into a deny-list change; a suite added after a break needs a new list from every receiver and a release of every wallet first.
Receivers who move to a new suite in a rush are few in it for a while, and stand out (The suite id is visible).
A wallet that ships a suite before receivers list it, and a receiver that lists a backup suite early, shorten both.

### Acting on notices and canaries

Guidance.
A wallet adds a suite to its deny list when it receives a notice it trusts, for example one signed by a hash-based key committed in advance.
For canaries, it configures, per suite, a set of `N` posters it trusts not to have all kept their secrets, and denies the suite once the canaries of all `N` posters for that suite have been claimed.
All `N` claims show that the suite is broken, or that every poster kept its secret or used a broken random number generator.
A poster erases the decapsulation key, the encapsulation randomness and `ss_kem` after posting; the encapsulator knows `ss_kem`, so erasing the decapsulation key alone does not suffice.
A claim triggers only steps that can be undone, such as denying the suite, and nothing that moves funds or changes accounts.
A wallet that reads the canary contract only now and then keeps paying under a broken suite until its next read; reading the claim events with every block it scans, or before each payment, closes that gap.
In the companion repository's dry run of a swap, on a local chain with one transaction per block, senders that read the canaries every block made none of the payments after the last claim under the broken suite, every 10 blocks 3 of 103, and every 100 blocks 53 of 153 (`bench/results/2026-12-16-kem-swap-drill-sweep.json`).

### Responding to a break

Guidance.

| what broke | wallets |
|---|---|
| the KEM's mathematics, implementations still sound | deny the suite; keep scanning it, and treat payments under it as public |
| an implementation, through chosen ciphertexts, timing or malformed input | deny the suite; stop decapsulating it with that implementation, keep the envelopes, and scan them once a fixed implementation ships |
| unknown | as for an implementation, until the cause is known |

A receiver whose list holds no surviving suite publishes a new list, everywhere it receives, with an authorization that survives the break, since senders following Section 5 refuse any other change.

### Pausing after a forgery

Guidance.
Section 5's pause rule applies once a sender considers forgery possible.
A public notice that the signature scheme behind lists is broken is one such point; a sender that pauses earlier, for example when a quantum computer of the needed size is announced, is exposed to fewer forgeries made before any notice.
While paused, the sender tells its user why, and pays that receiver again once it can authenticate a list.
A receiver whose entry has to stay authentic after a break of ECDSA registers from a contract account whose own validation survives that break, through `registerKeys` or through ERC-6538's EIP-1271 path.
The account's recovery and upgrade authorities have to survive it too, and an account whose EIP-1271 check is itself ECDSA is as forgeable as an externally owned account.

### When secp256k1 breaks

Guidance.
Wallets deny `0x01` for new payments, and pay under `0x02` only to receivers whose wallets rotate on first use, with that first transaction sent privately, since it shows the secp256k1 key once.
Funds behind an exposed key need a path outside this ERC.

### An envelope whose rest follows the ciphertext

A profile that carries the whole envelope in one field, with a `rest` field after the ciphertext, as the companion repository's Railgun profile does in Railgun's `memo`, lets the suite id alone fix where the ciphertext ends.
An envelope relabeled with a suite whose ciphertext is shorter then parses, with the rest of the original ciphertext read as the rest field.
The binding of Section 3 and the profile's match rule still reject it, so it is not found.
A profile that puts the ciphertext and what follows it in separate channel fields, as the ERC-5564 profile does with `ephemeralPubKey` and `metadata`, rejects it already at parsing.

### Downgrade and freshness

A sender may pick any listed suite that it does not deny, so a receiver removes a suite as soon as it stops trusting it.
Removal takes effect for senders that read the list at the latest state, and not for those that use stale copies (Section 5).
After a break of the scheme that authorizes lists, forged lists are possible, including removals that single out one receiver; the pause rule of Section 5 bounds them to stopping payments, as long as the trusted list predates any forgery.
SP 800-227 warns that composite schemes add choices that can lead to downgrade attacks; the deny list is the sender's control.

### Canaries

A canary claim shows only that a canary's secret leaked.
The `N`-poster rule makes a false alarm require every poster to have kept its secret.
A common flaw, such as one broken random number generator used by every poster, would also fire it.
An attacker who can break a suite may stay quiet rather than claim.
`claim` reveals the secret in a public transaction, so a bounty attached to it needs a commit-reveal step against front-running, which this interface does not include.

### Implementations

IND-CCA and anonymity are properties of the KEM, and say nothing of an implementation.
A scanner decapsulates attacker-chosen ciphertexts by design, so a timing or decryption-failure leak in an implementation can expose the viewing key through scanning.
The guidance on responding to a break therefore stops decapsulation, not only encapsulation, when an implementation is in doubt.

A sender's encapsulation uses the receiver's public key, and so does a scanner's decapsulation when the KEM re-encrypts, as ML-KEM, X-Wing, FrodoKEM and HQC do.
Where the running time depends on that key, someone who can time a sender can compare it with the registered keys, or with keys learned otherwise, and learn whom the sender pays; someone who can time a scanner learns which key it holds.
ML-KEM expands its matrix from `ρ`, part of the key, by rejection sampling: for ML-KEM-768 about one key in 14 needs a 28th SHAKE128 block where the others need 27, and the keep-or-reject decisions tell any two keys apart (companion repository, `spec/kem/REVIEW.md`).
FIPS 203 treats `ρ` as public, which it is in FIPS 203's setting.
An implementation used here can squeeze a fixed five blocks per matrix entry, which fall short with probability below 2^-257, and keep the accepted values without branching on them or indexing by them.
FrodoKEM-AES, as in the candidate of Section 2.1, expands its matrix with AES under `seedA`, also part of the key, so it needs an AES without key-dependent table lookups.

### Adding a suite

Once suite `s` is chosen, a payment is a function of `s`'s `view_pk`, what the profile adds (under the ERC-5564 profile, the chosen spending scheme and its `spend_pk`), the note and the sender's randomness under `s` alone (Sections 3, 5 and 10).
A scanner's answer to an envelope labeled with another suite needs only that suite's viewing keys and the profile's keys (Section 7), and since `ss` binds `suite_id` and `view_pk`, relabeling an envelope does not move it to another suite's key.
Every viewing key is generated independently (Section 4), so a reduction against `s` can generate every other suite's key pair itself, answer the scanner's queries for them, and even give their secret keys to the adversary.
Listing or adding a suite therefore does not weaken payments under the others, even if the added suite is later broken: a break exposes the payments made under that suite.
The order still matters, since a sender pays under the first suite it accepts, so a broken suite listed first takes payments until senders deny it (Section 8).
Its two functional facts are machine-checked in the reference model (`pay_noninterference`, `scan_noninterference`); the reduction is on paper, and a machine-checked version is open.

With it, switching to a suite needs only that suite's obligations (Section 2.2), and these can be checked before day 0, so that a switch under Section 9 adds no unreviewed code.
The reference implementation's status:

| obligation | proved once, for every suite | proved per suite | status |
|---|---|---|---|
| scanning finds, and the one-time key spends, every honest payment | from the KEM's correctness | the KEM's correctness | machine-checked for the lists, under any deny lists and the spending scheme chosen (Reference Implementation); each suite's correctness tested on 10,000 random cases |
| payments under one suite are unaffected by the others | the argument above | nothing | functional core machine-checked; the reduction on paper |
| unlinkability and confidentiality of the note | reduced to IND-CCA, ANO-CCA and the derivations as pseudorandom functions | the KEM's IND-CCA and ANO-CCA | unlinkability of one payment machine-checked for suites in the standard model, the derivations a random oracle and the tweak transitive on spending keys, and for X-Wing's suite with its combiner also a classical random oracle; open for the note |
| a hybrid's IND-CCA and ANO-CCA from its halves | the hybrid theorems | the halves' properties | IND-CCA from either half proved for X-Wing's shape in the standard model, the second half's only with the first half's C2PRI and for a second half IND-CCA on its own, which X-Wing's raw X25519 is not; for X-Wing itself, from either half with the combiner a classical random oracle; ANO-CCA proved from IND-CCA and anonymity from the ciphertext alone, which for X-Wing is proved with the combiner a classical random oracle, from ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys, or from its anonymity with a plaintext-checking oracle and the collision resistance of its shared-secret derivation, and open in the standard model; X25519's ciphertext proved independent of the key |
| the implementation matches its KEM, is memory safe and constant time | nothing | the implementation | the companion repository's `0x01` and `0x03` run `kem-ct`, the constant-time programs of its `spec/kem/` printed as Rust: Lean proves the programs' traces independent of the secret inputs, and that the ML-KEM and X-Wing programs compute their specifications on every input where each matrix entry samples within 1,029 SHAKE128 blocks, which an entry exceeds with probability 2^-275,393.57 (`bench/results/2026-12-15-kem-ct-families-2.json`, `2026-12-11-kem-loop-bounds-2.json`); FIPS 203's input checks and the printer to Rust are not proved, so that the Rust computes the KEM is tested (`2026-12-15-kem-ct-rust.json`); it gives the same bytes as SymCrypt, libcrux, Jazzline's code, BoringSSL, Go and noble-post-quantum (`2026-12-16-kem-differential.json`), and as the implementations the suites ran before, which have these proofs: `0x03`'s ML-KEM-1024 from SymCrypt's Rust code: functional correctness against FIPS 203 and freedom from panics proved in Lean, timing not (companion repository `bench/results/2026-12-03-symcrypt-mlkem-lean.json`, `2026-12-03-symcrypt-wallet-lean.json`); `0x01`'s X-Wing from Jazzline's Jasmin code for x86-64 with AVX2, whose published EasyCrypt correctness proofs no public EasyCrypt re-checks and whose Keccak proofs leave 59 lemmas unproved (`2026-12-03-jazzline-xwing-3.json`, `-4`), tested against libcrux-kem, BoringSSL and noble-post-quantum (`2026-12-03-kem-differential-4.json`) |
| the wallet code around the KEM matches the model | written once over a KEM interface | the suite's encoding | differential test only |

Formal verification proves reductions to assumptions and cannot show that an assumption holds, so a receiver still lists suites whose assumptions differ.

### Keys off chain

As guidance, a receiver does not publish delivered keys where anyone can read them, such as a public website or content-addressed storage.
A commitment keeps the list authentic and the same for every sender, so whoever delivers the keys cannot give senders different keys without breaking the commitment.
Whoever never obtains the keys cannot recover a decapsulation key from a public key, cannot test envelopes against a public list of keys, and, for X25519, holds only `r*G` from each envelope.
It does not protect against anyone who holds the keys: every sender who has paid the receiver may keep or disclose them, and so may whoever serves them.
One leak exposes every past envelope to that receiver again, and the commitment lets anyone confirm that leaked keys are genuine.
It suits a receiver paid by a few senders; a receiver whose keys are effectively public gains only authenticity and a smaller entry.
A server that delivers the keys learns who intends to pay the receiver, and a channel without surviving authentication is no better than the registry after a break of ECDSA: the commitment's own authorization has to survive the break, as Section 10.5 requires of an entry.

### Delivery

On the ERC-5564 announcer the envelope is public, so delivery is the chain's.
A protocol that carries the envelope elsewhere and commits only to its hash knows that the bytes are intact, and has to establish separately that they decrypt to a usable note.
Such a protocol needs the encryption proved where a malicious payer must be held to a payment: with a fixed circuit that means a circuit per suite, while a proof that an approved encryption program ran keeps one verifier at a higher proving cost.
Deleting the only copy of a pending envelope loses the payment.
An envelope can also travel off the public channel; how it travels there is outside this ERC.
Sending again under another suite creates a new payment to a new address, unless the new envelope carries the original payment's opening (its note secrets or tweak), which the receiver checks against the existing commitment or address.

### Scanner cost and denial of service

Each envelope costs one decapsulation per key the receiver holds for its suite, before the view tag can be checked.
Under the ERC-5564 profile `announce` is permissionless, so anyone can add announcements for scanners to process, as under every ERC-5564 scheme.

### Sender randomness, one-time keys and `ss`

As in ERC-8441: reused randomness links envelopes, and under the ERC-5564 profile a one-time key together with its `ss` gives the spending key.
Reused randomness to the same receiver also repeats `ss` and so `note_key`, under the fixed nonce of Section 6: two notes sealed that way give away the XOR of the notes and the one-time Poly1305 key, so notes under that key can be forged.

## Copyright

To be waived via CC0 by the authors at filing, as EIP-1 requires.
