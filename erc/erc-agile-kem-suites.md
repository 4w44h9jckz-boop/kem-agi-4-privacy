---
eip: TBD
title: Agile KEM suites for stealth addresses
description: One ERC-5564 schemeId whose meta-address lists KEM suites and spending schemes in order, so either can be swapped without a new contract
author: TBD
discussions-to: TBD
status: Draft
type: Standards Track
category: ERC
created: 2026-11-30
requires: 5564, 6538
---

<!-- Draft, not filed. The number, authors, discussion link and copyright waiver are set at filing. -->

## Abstract

[ERC-5564](./eip-5564.md) names stealth address schemes by `schemeId`, and each scheme fixes its key encapsulation mechanism (KEM).
If that KEM breaks, every announcement made under it shows who was paid.
Moving receivers to another scheme then needs another ERC, new wallet code, and a new [ERC-6538](./eip-6538.md) entry from every receiver.

This ERC specifies one `schemeId` whose KEM is agile.
A receiver's single ERC-6538 entry lists several KEM suites in preference order.
Each announcement names the suite it uses, and the payment secret is bound to that suite, the receiver's key and the ciphertext.
A sender picks the first listed suite that it supports and has not denied.
Adding a suite changes this ERC's suite table and wallet code, while the announcer, the registry and every receiver's entry stay as they are.
The same entry lists spending schemes in order: `0x01` is ERC-5564's secp256k1 one-time key, paid as an externally owned account, and `0x02` makes the stealth address a counterfactual smart account whose first transaction can rotate its validator, so spending can move to another scheme before a quantum computer arrives.
The ERC also specifies a canary that lets wallets learn of a break from the chain, and what wallets do when a suite or a spending scheme breaks.

| | this scheme |
|---|---|
| payment secret | the chosen suite's KEM shared secret, bound to the suite id, the receiver's key and the ciphertext |
| announcement | `suite_id \|\| kem_ciphertext` as `ephemeralPubKey`, and `view_tag \|\| sealed_note` as `metadata` |
| meta-address | spending keys per spending scheme and viewing keys per suite, each list in preference order, in one ERC-6538 entry, or a 31-byte commitment to it with the keys delivered off chain |
| suites in this ERC | `0x01` X-Wing, `0x03` ML-KEM-1024; `0x02` held for a candidate (Section 2.1) |
| spending schemes in this ERC | `0x01` the secp256k1 one-time key as an externally owned account, as in ERC-5564 `schemeId` 1; `0x02` the same key as the initial signer of a counterfactual smart account that can rotate its validator |

## Motivation

ERC-5564 announcements are public and permanent.
Whoever can break the KEM of a scheme can test every announcement made under it against every registered viewing key, and learn which receiver each payment went to.
The loss is retroactive: a swap protects only payments made after it.
So the KEM has to be swappable quickly, ideally before a break is public.

KEMs do break.
SIKE reached the fourth round of NIST's post-quantum process before a classical key recovery attack broke it.
ML-KEM is standardized but young, and its implementations are younger.
A post-quantum scheme such as [ERC-8441](./eip-8441.md) protects against a quantum adversary, but fixes one KEM.

The `schemeId` namespace already allows several schemes, but switching between them is slow.
Each scheme needs its own ERC and wallet release.
ERC-6538 keeps one entry per `schemeId` and no order across them, so a receiver cannot say which scheme it prefers.
ERC-8441 fixes the preference instead: a sender MUST use `schemeId` 3 if the receiver registered it.

This ERC keeps the KEM out of contracts and puts the choice where it can change fastest, in wallets and in the receiver's entry.
A receiver who lists suites on different hardness assumptions ahead of time needs no transaction when one of them breaks: senders skip the broken suite.

Spending has the same problem on a later clock.
An ERC-5564 stealth address is an externally owned account whose key is fixed by L1.
A smart account can rotate its validator, but only if the sender pays that account's address, which the scheme has to define.

## Specification

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT",
"RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as
described in RFC 2119 and RFC 8174.

### 1. Definitions

- `a || b` is byte concatenation, and `x[i..j]` is bytes `i` (inclusive) to `j` (exclusive) of `x`.
- `u16be(x)` and `u32be(x)` are 2- and 4-byte big-endian encodings, and `u256be(b)` reads 32 bytes as an unsigned integer, most significant byte first.
- `SHA3-256` is as specified in FIPS 202, and `keccak256` is Ethereum's Keccak-256.
- `n` is the order of the secp256k1 group and `G` its generator. A valid scalar is an integer `k` with `0 < k < n`, encoded as 32 big-endian bytes.
- Points use the 33-byte compressed SEC1 encoding with tag `0x02` or `0x03`, and `uncompressed(P)` is `0x04 || x || y`.
- Domain separators are ASCII strings used as written, with no length prefix and no terminator.
- `SCHEME_ID` is the ERC-5564 `schemeId` of this scheme, assigned at filing.
- A suite is a KEM with fixed-length public keys and ciphertexts, identified by a one-byte `suite_id` from the table in Section 2. `ss_kem` is its shared secret.
- A spending scheme says which one-time address a sender pays and how the receiver spends from it, identified by a one-byte `spend_id` from the table in Section 2.3.

### 2. Suites

| `suite_id` | KEM | `view_pk` bytes | `ct` bytes | `ss_kem` bytes | specification |
|---|---|---|---|---|---|
| `0x01` | X-Wing | 1216 | 1120 | 32 | draft-connolly-cfrg-xwing-kem, at the version pinned at filing |
| `0x03` | ML-KEM-1024 | 1568 | 1568 | 32 | FIPS 203 |

`0x00` and `0xff` are reserved.
`0x02` is held for the candidate of Section 2.1: it is not assigned, and a decoder that does not implement it skips it as an unknown suite (Section 4).
`0xf0` to `0xfe` are for experiments and MUST NOT appear in a meta-address on a public network.

Every ML-KEM encapsulation key MUST pass FIPS 203's encapsulation key check (Section 7.2) before its first use.
Decapsulation of every suite rejects implicitly: a well-formed ciphertext not made for the key gives a pseudorandom value, not an error.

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
The unsalted design of NIST's third round is now the ephemeral variant eFrodoKEM, which requires a fresh key pair after a fairly small number of executions (e.g. 2^8), a bound that a registered key paid by strangers cannot enforce.
The anonymity proof of Grubbs, Maram and Paterson covers the round-3 version; for the salted variant, anonymity is not yet shown.
The combiner has the shape of `KeyCombineCCA_H` in NIST SP 800-227 Section 4.6.3 without the encapsulation keys, which that section notes are not needed to preserve IND-CCA security.
The suite binding of Section 3 adds the receiver's key.

#### 2.2 Adding a suite

A later ERC MAY add rows to the table.
It MUST give the suite's identifier, its public key and ciphertext lengths, its shared secret length, and the exact specification and version of its KEM.
The KEM MUST be IND-CCA and anonymous under chosen-ciphertext attack (ANO-CCA) in the key-revealing sense of Grubbs, Maram and Paterson: a ciphertext does not reveal which public key it was made for, even to an adversary who also gets the encapsulated key, from which the view tag is derived. For an IND-CCA KEM, anonymity from the ciphertext alone implies it (Bao and Pan, ePrint 2026/396).
For each property, the ERC MUST cite a published proof for the version it specifies, with the proof's model (standard, random oracle or quantum random oracle) and its assumptions.
A proof with conditions counts only if the ERC states them. A property without a proof keeps the KEM out, as it keeps out the candidate of Section 2.1.
For a hybrid, IND-CCA needs a proof that the combiner preserves it from either half, and ANO-CCA a proof for the hybrid, since a hybrid that sends its ciphertexts side by side is anonymous only if each half is.
The combiner's proof covers its halves, not the combiner alone: a combiner that leaves out a half's ciphertext, as X-Wing's leaves out ML-KEM's, also needs that half to be ciphertext second-preimage resistant, and X-Wing's draft says its combiner "cannot be assumed to be secure, when used with different KEMs". A suite that keeps X-Wing's combiner with another KEM therefore needs a proof of its own.
It SHOULD also give test vectors, name an implementation verified for functional correctness, memory safety and constant time or state that none exists, and supply the suite as an `ERCSuite` of the reference model (Reference Implementation): its correctness machine-checked, and its IND-CCA and ANO-CCA as named reductions to stated assumptions, proved or, for a cited proof, stated as the assumption itself.
These are the suite's own obligations; nothing else has to be proved again (Security Considerations, Adding a suite), so they can be met before the suite is needed.

#### 2.3 Spending schemes

| `spend_id` | one-time address the sender pays | key that spends | `spend_pk` |
|---|---|---|---|
| `0x01` | `address(stealth_pk)`, an externally owned account | `stealth_sk` | 33-byte compressed secp256k1 point |
| `0x02` | `account(address(stealth_pk))`, a counterfactual smart account | `stealth_sk` until the account rotates its validator, then that validator's key | 33-byte compressed secp256k1 point |

Both schemes use `stealth_pk = spending_pk + H(ss)*G` (Section 3), with the scheme's `spend_pk` as `spending_pk`, and differ only in the address the sender pays.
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

#### 2.4 Adding a spending scheme

A later ERC MAY add rows to the table.
It MUST give the one-time address as a function of public data and `ss`, domain-separated by its `spend_id` where its key structure differs from `0x01`'s, and the length and encoding of `spend_pk`.
It MUST state the model and the reference for each of these claims, or state that a claim is open:

1. its signatures are existentially unforgeable under chosen-message attack;
2. its one-time addresses do not link to each other or to `spend_pk`;
3. a break of any KEM suite reveals at most which payments are the receiver's, never a key that spends them.

### 3. Derivations

From a suite's `ss_kem`, the receiver's `view_pk` for that suite as registered, and the ciphertext `ct` as announced:

```
ss       = SHA3-256("pqsap/kdf/v1" || suite_id || SHA3-256(view_pk) || u32be(len(ct)) || ct || ss_kem)

base     = SHA3-256("pqsap/tweak/v1" || ss)
if 0 < u256be(base) < n:  H(ss) = u256be(base)
else:                     fail

view_tag = SHA3-256("pqsap/tag/v1" || ss)[0..1]                                   1 B
note_key = SHA3-256("pqsap/note/v1" || ss)                                       32 B
```

As in ERC-8441, an implementation MUST NOT reduce `base` mod `n` or derive another candidate.
On failure the sender draws fresh randomness, and a scanner skips the announcement.

The stealth key pair and its address keep ERC-5564's structure:

```
stealth_pk          = spending_pk + H(ss)*G
stealth_sk          = (spending_sk + H(ss)) mod n
address(stealth_pk) = keccak256(uncompressed(stealth_pk)[1..65])[12..32]
```

The address a sender pays depends on the spending scheme (Section 2.3).

### 4. Meta-address and registration

```
meta        = 0x01 || spending_pk(33) || count(1) || entry_1 || ... || entry_count                     version 1
meta        = 0x02 || spend_count(1) || spend_entry_1 || ... || count(1) || entry_1 || ... || entry_count   version 2
spend_entry = spend_id(1) || u16be(len(spend_pk)) || spend_pk
entry       = suite_id(1) || u16be(len(view_pk)) || view_pk

commitment  = 0x03 || SHA3-256("pqsap/meta/v1" || meta)[0..30]                                          version 3, 31 bytes
```

- The first byte is the format version, `0x01`, `0x02` or `0x03`. A decoder MUST reject any other version.
- Version 3 is a commitment, not a meta-address: its 30 bytes are the first 30 bytes of the hash of a version 1 or 2 `meta`, which the receiver delivers off chain (Section 4.1). A decoder MUST reject a version 3 value of any other length, and a `meta` that is itself version 3.
- Version 1 lists one spending scheme, `0x01`, with `spending_pk`.
- In version 2, `spend_count` MUST be at least 1, the `spend_id`s MUST be distinct and not reserved, and the spending entries are in the receiver's order of preference. `0x01` and `0x02` MAY carry the same key. An entry whose `spend_id` the decoder does not know is skipped; a known scheme's `spend_pk` of the wrong length or not a valid point makes the decoder reject the meta-address. An entry whose spending entries are all unknown decodes with no spending scheme, and a sender does not pay under it (Section 5). A receiver that lists `0x01` alone MAY use either version.
- `count` MUST be at least 1, and the `suite_id`s MUST be distinct and not reserved.
- The KEM entries are in the receiver's order of preference, first preferred.
- For a `suite_id` the decoder knows, `len(view_pk)` MUST equal the table's length, and the decoder MUST reject the meta-address otherwise.
- An entry whose `suite_id` the decoder does not know is skipped, not an error, so that a receiver can list a suite before every sender supports it.
- A decoder MUST reject trailing bytes and an invalid `spending_pk`.

A receiver MUST register `meta` with ERC-6538 `registerKeys(SCHEME_ID, meta)`, or `registerKeysOnBehalf`.
To change its suites, its spending schemes or their order, the receiver registers a new `meta`.
To leave the scheme, it registers an empty value, and a sender MUST treat an empty entry as unregistered.
Instead of `meta`, a receiver MAY register its version 3 commitment and deliver `meta` off chain (Section 4.1).

The spending key and every viewing key MUST be generated independently, from a cryptographically secure random number generator or from a master secret by a pseudorandom function with independent outputs.
A wallet MUST NOT use the spending key as a viewing key.

A receiver SHOULD list suites whose security rests on different hard problems, so that a break of one family leaves a listed suite standing.
With the suites of this ERC, that is X-Wing against a break of ML-KEM alone, since its X25519 half then still holds against classical adversaries.
Both suites rest on module LWE, so no suite in this ERC hedges a break of it by a quantum adversary.

A receiver whose entry has to stay authentic after a break of ECDSA SHOULD register from a contract account whose own validation survives that break, through `registerKeys` or through ERC-6538's EIP-1271 path.
The account's recovery and upgrade authorities have to survive it too, and an account whose EIP-1271 check is itself ECDSA is as forgeable as an externally owned account.

#### 4.1 Keys off chain

A receiver that registers a commitment delivers `meta` to its senders by a channel of its choice, as bytes or in the text form of ERC-5564's stealth meta-address, `st:<shortName>:0x` followed by `meta` in hex.
A sender MUST compute the commitment of the `meta` it received and MUST NOT use that `meta` unless the result equals the registered value.
When the registered commitment changes, a sender MUST NOT pay from a `meta` that matches the old one; it obtains the new `meta`, or does not pay.
To change its suites, its spending schemes or their order, the receiver registers a new commitment and delivers the new `meta`.
The keys stay out of public storage only if the channel keeps them private: a receiver SHOULD NOT publish `meta` where anyone can read it, such as a public website or content-addressed storage.

### 5. Sender

1. The sender reads the receiver's entry under `SCHEME_ID` at the latest block it can verify, directly or through a node it trusts. It MUST NOT use a copy older than its last read of that entry.
2. It decodes `meta` (Section 4), after checking it against the commitment if the entry is version 3 (Section 4.1), and walks the entries in order. It picks the first KEM entry whose suite it implements, which is not on its deny list (Section 8), and whose `view_pk` passes the suite's key checks, and the first spending entry whose scheme it implements and does not deny.
3. If no KEM entry or no spending entry qualifies, the sender MUST NOT pay under `SCHEME_ID`. Whether to pay under another `schemeId` the receiver registered is the sender's policy, subject to its deny list.
4. It draws fresh randomness from a cryptographically secure random number generator for every announcement, encapsulates to the chosen `view_pk`, and derives `ss`, `H(ss)`, `view_tag` and `note_key` (Section 3).
5. It seals the note (Section 6), announces (Section 6) and pays the chosen spending scheme's one-time address (Section 2.3).

After the sender learns that the signature scheme authorizing a receiver's entry is broken (for example, a notice that ECDSA has fallen to a quantum computer), a new entry for that receiver may be forged. For such a receiver the sender:

- MUST keep using the entry it trusted before forgery became possible, and
- MUST pause payments to that receiver under `SCHEME_ID` when the registry shows a change it cannot authenticate, removals and reorderings included, rather than choose again from the changed entry.

A sender that held no trusted entry for a receiver before forgery became possible MUST NOT pay that receiver under `SCHEME_ID` until it can authenticate one.
A forged removal is not harmless: it can move one receiver onto a suite others do not use and single them out, or remove a preferred suite before senders deny the remaining one.
With the pause, a forged entry can at worst stop payments, under the assumption that the trusted entry predates any forgery, which a forgery made before a public notice would break.

### 6. Wire format

Announcements use ERC-5564's `announce(schemeId, stealthAddress, ephemeralPubKey, metadata)` unchanged:

| argument | value | length |
|---|---|---|
| `schemeId` | `SCHEME_ID` | |
| `stealthAddress` | the chosen spending scheme's one-time address | 20 B |
| `ephemeralPubKey` | `suite_id \|\| ct` | 1 B plus the suite's `ct` length |
| `metadata` | `view_tag`, optionally followed by `sealed_note` | 1 B, or at least 17 B |

```
ad          = suite_id || ct || view_tag || address(stealth_pk)
sealed_note = ChaCha20-Poly1305(key = note_key, nonce = 12 zero bytes, aad = ad, plaintext = note)
```

- The note is opaque to this ERC. A sender MAY put ERC-5564's token metadata (token address and amount) in it, which then travels encrypted.
- `address(stealth_pk)` equals `stealthAddress` under spending scheme `0x01`. Under `0x02`, `stealthAddress` is the account's address while `ad` still binds `address(stealth_pk)`, so the sealed note does not depend on the spending scheme.
- The nonce is fixed because `note_key` is used once.
- `sealed_note` is `len(note) + 16` bytes. The view tag MUST be the first byte of `metadata`, as ERC-5564 requires.

### 7. Scanner and recipient

Given an announcement under `SCHEME_ID`, a scanner:

1. reads `suite_id = ephemeralPubKey[0]` and `ct = ephemeralPubKey[1..]`, and skips the announcement if it holds no key for that suite or if `len(ct)` differs from the suite's length;
2. for each viewing key it holds for that suite, newest first, computes `ss_kem = Decaps(view_sk, ct)`, then `ss`, and compares `view_tag(ss)` with `metadata[0]`;
3. on a tag match, computes `H(ss)` and, for each spending scheme it lists, that scheme's one-time address for `spend_pk + H(ss)*G`, and compares each with `stealthAddress`;
4. on an address match, records the payment, and opens `sealed_note` if present.

The address comparison decides the match.
A decapsulation never fails, so a scanner MUST NOT treat a successful decapsulation as a match.
If the address matches but `sealed_note` fails to open, the scanner MUST still report the payment, since the funds are at the address, and mark the note invalid.
A scanner SHOULD deduplicate matches by stealth address, since `announce` is permissionless and announcements can be replayed.
A receiver MUST keep scanning with the keys of every suite and every spending scheme it has ever listed, since payments made before a change still arrive under them.

The recipient computes `stealth_sk = (spending_sk + H(ss)) mod n` and SHOULD check that the matched address follows from `address(stealth_sk*G)` under the matched spending scheme.
Under `0x02`, the recipient SHOULD rotate the account's validator to one that survives the breaks it plans for in the account's first transaction, so that the secp256k1 key signs once.
As in ERC-8441, a one-time key and its `ss` together give the spending key, so an implementation MUST NOT disclose both for the same payment.

#### 7.1 Errors and skips

| condition | behaviour |
|---|---|
| `ephemeralPubKey` empty, or `metadata` empty | skip |
| `suite_id` unknown, or no key held for it | skip |
| `len(ct)` not the suite's length | skip |
| view tag mismatch | skip |
| `H(ss)` fails its range check | skip |
| derived address differs from `stealthAddress` | skip |
| address matches, `sealed_note` fails to open | report the payment, mark the note invalid |
| address matches, no `sealed_note` | report the payment, with no note |
| `meta` version unknown, trailing bytes, invalid `spending_pk`, duplicate or reserved `suite_id` or `spend_id`, or a known suite's or spending scheme's key of the wrong length | error, at decoding |
| version 3 entry, and no `meta` that matches it | entry not used by the sender |
| ML-KEM encapsulation key fails FIPS 203's check | entry not used by the sender |

### 8. Deny lists and canaries

A wallet keeps a local deny list of `suite_id`s and of `spend_id`s.
It MUST let its user add to it.
A sender MUST NOT encapsulate to a denied suite, or pay under a denied spending scheme, whatever the receiver lists.
A wallet SHOULD add a suite when it receives a notice it trusts (for example, one signed by a hash-based key committed in advance), or when the canary rule below fires.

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

To post a canary, a poster generates a key pair for the suite, encapsulates to it, and posts the public key, the ciphertext and `keccak256(ss_kem)`.
The poster MUST then erase the decapsulation key, the encapsulation randomness and `ss_kem`.
The encapsulator knows `ss_kem`, so erasing the decapsulation key alone is not enough.

A wallet configures, per suite, a set of `N` posters it trusts not to have all kept their secrets.
It SHOULD add the suite to its deny list once the canaries of all `N` posters for that suite have been claimed.
All `N` claims show that the suite is broken, or that every poster kept its secret or used a broken random number generator.
A claim SHOULD trigger only steps that can be undone, such as denying the suite, and nothing that moves funds or changes accounts.

### 9. When a suite breaks

| what broke | wallets |
|---|---|
| the KEM's mathematics, implementations still sound | deny the suite; keep scanning it, and treat payments under it as public |
| an implementation, through chosen ciphertexts, timing or malformed input | deny the suite; stop decapsulating it with that implementation, keep the announcements, and scan them once a fixed implementation ships |
| unknown | as for an implementation, until the cause is known |
| secp256k1, behind `0x01` and `0x02`'s initial signer | deny `0x01` for new payments; pay under `0x02` only to receivers whose wallets rotate on first use, with that first transaction sent privately, since it shows the secp256k1 key once; funds behind an exposed key need a path outside this ERC; a receiver whose entry is version 1, which lists `0x01` alone, needs a version 2 entry listing `0x02`, written with an authorization that survives the break |

A receiver whose entry lists no surviving suite registers a new `meta`, on every chain it receives on, with an authorization that survives the break, since senders following Section 5 refuse any other change.
A receiver with a surviving suite listed needs no transaction, provided the sender implements that suite and trusts the entry.

## Rationale

### Why one `schemeId` with a suite byte

One `schemeId` per suite would need one ERC-6538 entry per suite and gives no order across them.
With one `schemeId`, the order lives in one entry, a sender needs one lookup, and a broken suite is skipped without the receiver doing anything.
A byte suffices for the suites a wallet can carry, and the reserved range leaves room for experiments.

### Why spending schemes, and why `0x02`

A KEM suite and a spending scheme fail independently, so the entry lists them separately and a sender picks each on its own.
`0x02` lets spending move before a quantum computer arrives.
A fresh stealth address shows no public key onchain until its first transaction, since its address and its init code hold only hashes.
While the KEM holds, a quantum adversary that recovers `spending_sk` from the registry still lacks `H(ss)`, which needs the shared secret.
So the account's first transaction can deploy it and rotate to a surviving validator, with the secp256k1 key signing once.
`0x01` and `0x02` share the tweak because they share a key structure; a scheme with another structure takes its own derivation (Section 2.4).

### Why the suite id is bound into `ss`

`suite_id` is public and unauthenticated.
Without the binding, a ciphertext relabelled with another suite's id could be decapsulated under that suite's key when two suites share a key format.
Hashing `suite_id`, the receiver's key and the ciphertext into `ss` makes a relabelled envelope decapsulate to an unrelated secret.

### Why the view tag and the tweak come from `ss`

As in ERC-8441, a tag computed before the post-quantum half would let a quantum adversary rule out most candidate receivers.
The tag and the tweak come from separate digests, so the tag says nothing about the tweak.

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
It also moves ERC-5564's token metadata, which is public under `schemeId` 1, inside the encryption.

### Why these two suites, and why the anonymity requirement

X-Wing is the hybrid default during the transition, with an anonymity analysis (Bao and Pan, ePrint 2026/396).
Suite `0x03` is the larger ML-KEM parameter set, for receivers who want more margin than ML-KEM-768.
Both meet Section 2.2 under the conditions on ML-KEM's anonymity given in Security Considerations.
A receiver's privacy is its anonymity, so a suite that only keeps the content secret would let a fallback reveal who was paid; Section 2.2 therefore admits no KEM whose anonymity is open.
ML-KEM-768 with salted FrodoKEM-640 would hedge confidentiality against a break of module lattices that spares plain LWE, but only the unsalted round-3 FrodoKEM has an anonymity proof (Grubbs, Maram and Paterson, ePrint 2021/708), and its key pairs cannot be reused by strangers, so the hybrid stays a candidate (Section 2.1).
A code-based suite, with HQC as the candidate, would hedge every lattice assumption once it has a clean anonymity result.

### Cost

On a local chain running the execution specifications at the bogota fork (EIP-8037 state gas included), with ERC-5564 announcer and ERC-6538 registry contracts deployed there:

| step | gas |
|---|---|
| registering an entry listing `0x01` and `0x03` (2,825 bytes) | 9,996,696 |
| paying under `0x01`: transfer to a fresh stealth address and announcement | 255,862 |
| paying under `0x03`, with a 1,591-byte envelope (5-byte note) | 266,855 |
| a `0x02`-spending-scheme account's first transaction: deploy, verify the signer, rotate the validator and write that entry | 10,181,656 |
| the same first transaction without the registry write | 196,509 |

State gas for the registry entry dominates, in the fourth row too.
A version 2 entry listing spending schemes `0x02` then `0x01` and the same suites is 2,865 bytes and costs 10,107,659 gas. With the candidate of Section 2.1, a 12,061-byte entry costs 41,929,926 gas to register and a payment 731,912.
Figures vary by a few dozen gas between runs, with the zero bytes of random keys and ciphertexts.
These figures are not mainnet prices and will move with any repricing.
A version 3 commitment replaces such an entry with 31 bytes in one storage slot (Section 4.1): 129,605 gas to register, against 9,996,732 for the same entry in full on the same chain, and 31,685 gas to replace.

## Backwards Compatibility

This ERC needs no consensus change, no new opcode and no new contract for payments.
It calls ERC-5564's `announce` and ERC-6538's `registerKeys` as deployed.
The canary contract of Section 8 is new, and optional.
Spending scheme `0x02` needs its account factory and account code deployed at fixed addresses on each chain, and a chain with frame transactions, or a sponsor, for the account's first transaction.
A version 1 meta-address stays valid, and means spending scheme `0x01` alone.

It departs from two ERC-5564 conventions.
The meta-address is not of length `n` or `2n`, since it carries several keys.
`metadata` after the view tag carries `sealed_note` rather than ERC-5564's plaintext token metadata, so a tool that reads `metadata[1..57]` as token data gets ciphertext.
Tools that assume `schemeId` 1 lengths have to branch on `schemeId` first.

## Test Cases

Conformance vectors are in the companion repository's `erc/assets/vectors/`: the derivations, the range check, the meta-address encoding, the sender's choice and each row of Section 7.1, with the command, the commit and each file's SHA3-256 in its README. The reference implementation recomputes them in its tests.
The range check's failure cannot be reached from an announcement without a SHA3-256 preimage, so its vectors test the function directly.

Behaviour tests, each with the outcome a conforming wallet MUST reach:

| test | outcome |
|---|---|
| a sender denies the first listed suite | it pays under the next one, and the receiver finds both payments with no transaction |
| a new suite is added | only the suite's implementation and the suite table change |
| an envelope is relabelled with another suite's id | not found |
| a receiver's entry is changed after an ECDSA-break notice, by a removal or a new key, without surviving authentication | the sender pauses payments to that receiver |
| one of `N` canaries is claimed by its poster | the suite is not denied |
| all `N` canaries are claimed | the suite is denied, and nothing else changes |
| crafted ciphertexts arrive under a suite with a leaking implementation | the scanner does not decapsulate them until a fixed implementation ships |
| a receiver lists spending scheme `0x02` | the sender pays the account address, and the receiver finds it, deploys the account and rotates its validator in one transaction |
| a receiver registers a commitment and delivers `meta` off chain | the sender pays only from a `meta` that matches the registered commitment, and not from one that matches a superseded commitment |

## Reference Implementation

The `wallet/` crate of the [companion repository](https://github.com/4w44h9jckz-boop/kem-agi-4-privacy) implements both suites, the candidate of Section 2.1, both spending schemes, the meta-address in versions 1 and 2, the sender's choice with deny lists and the pause rule, scanning, the sealed note and the canary contract with the `N`-poster rule, and runs all nine behaviour tests above on a local chain, with `N` = 3 posters.
It also derives `0x02` account addresses and runs the account's first transaction (deploy, verify, rotate, re-register) on a local chain with EIP-8141 frame transactions, with its devnode's factory at `0x00000000000000000000000000000000008141f0`.
It differs from this ERC in one way: its X-Wing is draft-connolly-cfrg-xwing-kem-06, whose three test vectors equal draft-11's byte for byte, while the version to pin is chosen at filing.
It implements the candidate of Section 2.1 only behind a build feature, for local experiments; a default build skips `0x02` as an unknown suite, and the conformance vectors do not include the candidate.

A Lean 4 model in `spec/lean/`, generic in the KEM and the spending scheme, models the ordered suite and spending-scheme lists, the sender's choice with deny lists, the scanner and the pause rule. From each listed suite's KEM correctness alone it proves that every payment a sender makes under any deny lists is found, under the spending scheme it chose, and that its one-time key and note open; that a denied suite or scheme is never chosen; the two non-interference facts of Security Considerations, Adding a suite; and that under a commitment a sender pays only from a delivered `meta` that matches it, with `pay_found` unchanged. Every theorem rests only on Lean's standard axioms. Adding a fourth toy suite took 19 added lines in one file and no other change (companion repository `75ec0de`). The model replaces the KDF binding with one type per suite and the meta-address encoding with an abstract decoder, and leaves out canaries, the flagged-implementation rule and every probabilistic property. `wallet/scripts/differential.py` compares the crate's generic code with the model's trace, on 364 inputs with toy suites.

A second layer in `spec/vcvio/`, on VCVio, defines `ERCSuite`: a KEM, its correctness, and its IND-CCA and ANO-CCA (VCVio's games, the anonymity one key-revealing), each a named reduction to a stated assumption with its bound, so a suite cannot be built without naming them; a cited property is its own assumption and appears in every bound. The list theorems hold on lists of `ERCSuite`s. Proved there: X25519's ciphertext does not depend on the receiver's key (ciphertext-only anonymity, with no hardness assumption), X-Wing is correct if ML-KEM-768 is, and a hybrid in X-Wing's shape is IND-CCA if its first half is and the combiner is a PRF keyed by that half's shared secret (standard model). The other direction is proved in the standard model for a second half that is IND-CCA on its own, given the first half's ciphertext second-preimage resistance; X-Wing's raw X25519 is not IND-CCA on its own, so X-Wing's X25519 direction, which needs a random oracle and strong Diffie-Hellman, is stated, not proved, as are the hybrid's ANO-CCA and SAP unlinkability. X-Wing's and ML-KEM's IND-CCA and ANO-CCA are cited. Every theorem in both layers rests only on Lean's standard axioms (companion repository `bench/results/2026-11-30-lean-spec-check-4.json`).

Its `SCHEME_ID` is `0x50514147`, experimental and unassigned.
The repository's Railgun demonstration carries a similar envelope in Railgun's `memo` field with suite ids `0xf1` and `0xf2`, from the experimental range.

## Security Considerations

### What this scheme protects, and what it does not

It protects the announcement layer: who was paid, and the sealed note.
Under spending scheme `0x01`, spending stays secp256k1, as in ERC-5564 `schemeId` 1 and ERC-8441, so a quantum adversary can spend from a stealth address once it learns its public key.
Under `0x02`, spending moves to whatever validator the account rotates to on its first transaction.
Agility protects payments made after a swap.
Announcements under a broken suite stay readable by anyone who stored them, and the announcement log is permanent.

### Spending schemes

`0x02` protects spending only if the account rotates before a quantum adversary learns its secp256k1 key.
That key is hidden until the first transaction while the KEM holds, and that transaction shows it once, so after a quantum computer is feared it goes through a private route.
The validator it rotates to, and whatever can recover or upgrade the account, has to survive the break.
The account's factory and code are fixed per chain, and their audit is part of the scheme's security.
EIP-8141 frame transactions are a draft.

### Anonymity of each suite

Each suite's privacy rests on its KEM being IND-CCA and anonymous, as Section 2.2 requires.
X-Wing is weakly anonymous if both halves are, in the random oracle model, and X25519 is without a hardness assumption (Bao and Pan); with IND-CCA, weak anonymity gives full anonymity.
Round-3 Kyber is anonymous (Maram and Xagawa, ePrint 2022/1696).
FIPS 203 does not claim anonymity; as ERC-8441 reports, CRYPTREC's evaluation (CRYPTREC-EX-3502-2025, Section 4) concludes that ML-KEM yields anonymity in the quantum random oracle model when used with a symmetric scheme, provided ML-KEM is strongly collision-free under chosen-ciphertext attack and its K-PKE is strongly disjoint-simulatable and correct.
These are the conditions under which suites `0x01` and `0x03` meet Section 2.2.
Round-3 FrodoKEM is anonymous (Grubbs, Maram and Paterson), and the salted variant is not yet shown to be, which keeps the candidate of Section 2.1 out.

### Structured lattices

Both suites rest on Module-LWE over the power-of-two cyclotomic ring of degree 256.
On 2026-11-30 the Cryptography Incident Review Group assessed a quantum, quasi-polynomial-time algorithm "for attacking certain module-lattice problems, including some versions of Ring- and Module-LWE", over power-of-two cyclotomic rings, as "galactic" at ML-KEM's sizes: even 2^1000 quantum operations would be "far below its cost" for ML-KEM-512 (cirg.org/statements/1).
Its speedup grows with the ring degree, which ML-KEM keeps at 256 at every level, rather than with the rank, although the review group still recommends the highest level an application can support.
It is not a break under Section 9, so no wallet needs to deny a suite for it.
It does make a suite from another foundation the first to add, such as the candidate of Section 2.1 once its anonymity is shown, and the review group recommends hybrids of different foundations and agile systems, which this ERC provides for.

### The suite id is visible

`suite_id` narrows the receivers a payment could be for to those who list its suite, and payments under a rare suite stand out.
The ciphertext length shows the suite as well.
Hiding the suite would need trial decapsulation under every suite and padding to the largest, which this ERC does not specify.
A rushed move to a new suite briefly leaves few receivers in it.

### Downgrade and freshness

A sender may pick any listed suite that it does not deny, so a receiver removes a suite as soon as it stops trusting it.
Removal takes effect for senders that read the entry at the chain head, and not for those that use stale copies (Section 5).
After a break of the signature scheme that authorizes entries, forged entries are possible, including removals that single out one receiver; the pause rule of Section 5 bounds them to stopping payments, as long as the trusted entry predates any forgery.
SP 800-227 warns that composite schemes add choices that can lead to downgrade attacks. The deny list is the sender-side control.

### Canaries

A canary claim shows that a canary's secret leaked, not by itself that the KEM fell.
The `N`-poster rule makes a false alarm require every poster to have kept its secret.
A common flaw, such as one broken random number generator used by every poster, would also fire it.
An attacker who can break a suite may stay quiet rather than claim.
`claim` reveals the secret in a public transaction, so a bounty attached to it needs a commit-reveal step against front-running, which this interface does not include.

### Implementations

IND-CCA and anonymity are properties of the KEM, not of an implementation.
A scanner decapsulates attacker-chosen ciphertexts by design, so a timing or decryption-failure leak in an implementation can expose the viewing key through scanning.
Section 9 therefore stops decapsulation, not only encapsulation, when an implementation is in doubt.

### Adding a suite

Once suite `s` is chosen, a payment is a function of `s`'s `view_pk`, the chosen spending scheme and its `spend_pk`, the note and the sender's randomness under `s` alone (Sections 3 and 5).
A scanner's answer to an envelope labelled with another suite needs only that suite's viewing keys and the receiver's spending keys (Section 7), and since `ss` binds `suite_id` and `view_pk`, relabelling an envelope does not move it to another suite's key.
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
| unlinkability and confidentiality of the note | reduced to IND-CCA, ANO-CCA and the derivations as pseudorandom functions | the KEM's IND-CCA and ANO-CCA | game and bound defined in VCVio; proof open |
| a hybrid's IND-CCA and ANO-CCA from its halves | the hybrid theorems | the halves' properties | IND-CCA from either half proved for X-Wing's shape in the standard model, the second half's only with the first half's C2PRI and for a second half IND-CCA on its own, which X-Wing's raw X25519 is not; ANO-CCA stated, open; X25519's ciphertext proved independent of the key |
| the implementation matches its KEM, is memory safe and constant time | nothing | the implementation | ML-KEM from libcrux-ml-kem, verified by its authors; X-Wing's X25519, from libcrux-kem, not recorded here |
| the wallet code around the KEM matches the model | written once over a KEM interface | the suite's encoding | differential test only |

Formal verification proves reductions, not hardness: a broken assumption stays broken, so a receiver still lists suites whose assumptions differ.

### Keys off chain

A version 3 commitment keeps the entry authentic and the same for every sender, so whoever delivers `meta` cannot give senders different keys without breaking the commitment.
Whoever never obtains `meta` cannot recover a decapsulation key from a public key, cannot test announcements against a public list of keys, and, for X25519, holds only `r*G` from each announcement.
It does not protect against anyone who holds `meta`: every sender who has paid the receiver, and whoever serves it.
One leak exposes every past announcement to that receiver again, and the commitment lets anyone confirm that a leaked `meta` is genuine.
It suits a receiver paid by a few senders; a receiver whose `meta` is effectively public gains authenticity and a smaller entry, not secrecy.
A server that delivers `meta` learns who intends to pay the receiver, and a channel without surviving authentication is no better than the registry after a break of ECDSA: the commitment's own authorization has to survive the break, as Section 4 requires of an entry.

### Delivery

On the ERC-5564 announcer the envelope is public, so delivery is the chain's.
A protocol that carries the envelope elsewhere and commits only to its hash knows the bytes are intact, not that they decrypt to a usable note.
Such a protocol needs the encryption proved where a malicious payer must be held to a payment: with a fixed circuit that means a circuit per suite, while a proof that an approved encryption program ran keeps one verifier at a higher proving cost.
Deleting the only copy of a pending envelope loses the payment.
An envelope can also travel off the public channel. The threshold delivery draft in this directory, `erc-threshold-envelope-delivery.md`, is independent of this ERC: it takes any payment's ciphertext, splits it among servers the sender picks at random, and leaves only an encrypted pointer on the public channel, so that a later break of the receiver's key finds the ciphertext only where enough servers kept their shares.
Sending again under another suite creates a new payment to a new address, unless the new envelope carries the original payment's opening (its note secrets or tweak), which the receiver checks against the existing commitment or address.

### Scanner cost and denial of service

Each announcement costs one decapsulation per key the receiver holds for the announced suite, before the view tag can be checked.
`announce` is permissionless, so anyone can add announcements for scanners to process, as under every ERC-5564 scheme.

### Sender randomness, one-time keys and `ss`

As in ERC-8441: reused randomness links announcements, and a one-time key together with its `ss` gives the spending key.

## Copyright

To be waived via CC0 by the authors at filing, as EIP-1 requires.
