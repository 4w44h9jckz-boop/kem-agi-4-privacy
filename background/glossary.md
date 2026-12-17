# Glossary

Terms used across this repository, in alphabetical order. Where a term comes from the KEM agility
draft (`erc/erc-agile-kem-suites.md`), the entry gives its section; the draft's text is the
definition and this list only summarizes it.

## ANO-CCA

Anonymity under chosen-ciphertext attack: a ciphertext does not show which of two
public keys it was made for, even to an adversary that can ask for decapsulations. A stealth
address needs it because the registry gives every candidate key away. `kems.md`.

## announcement

The public record of one stealth payment. In ERC-5564 it is the `Announcement`
event emitted by the announcer contract, with the scheme id, the stealth address, the ephemeral
public key (or KEM ciphertext) and metadata starting with the view tag. It is permanent.
`stealth-addresses.md`.

## announcer

ERC-5564's singleton contract at `0x55649E01B5Df198D18D95b5cc5051630cfD45564`. It
stores nothing and only emits `Announcement`.

## axiom

A statement a proof assumes without proving it. `formal-verification.md`.

## C2PRI

Ciphertext second-preimage resistance: it is hard to find a second ciphertext that
decapsulates to the same secret as a given one. X-Wing relies on it for ML-KEM. `kems.md`.

## canary

A KEM ciphertext posted onchain with the hash of its secret, by a poster who then
erases every key and secret. Anyone who claims it has decapsulated without the key. A wallet
denies a suite once the canaries of all `N` posters it trusts for that suite are claimed (the
**N-poster rule**). Draft Section 8, `ISuiteCanary`.

## commitment (to a list)

A 31-byte value (meta-address version 3) that a receiver may publish
in place of its list. A sender uses keys only if they hash to the published value. Draft
Sections 4.1 and 10.5.

## constant time

Of code: its running time and memory access pattern do not depend on secrets.
`spec/kem` proves it for its programs, in a small language whose leakage Lean models; the Rust
printed from them is tested. `formal-verification.md`.

## CRQC

A cryptographically relevant quantum computer: one large enough to break secp256k1,
X25519 and similar elliptic-curve or RSA cryptography.

## decapsulation collision

Two different ciphertexts, each decapsulated under the key it names,
that give one shared secret. One route to X-Wing's anonymity in `spec/vcvio` pays for the chance
that an adversary finds one, and bounds that chance for ML-KEM by the collision resistance of its
key derivation.

## decapsulation key (`dk`, `view_sk`)

The secret half of a KEM key pair, used to recover the
shared secret from a ciphertext. In a stealth address it is the viewing key.

## default code

In EIP-8141, the behavior of an account with no code: it approves a frame
transaction signed by its secp256k1 key. `frame-transactions.md`.

## delegated scanner

A service given a receiver's viewing key so it can find the receiver's
payments. It sees every payment and can spend none, as long as the spending key holds.

## deny list

A wallet's local list of suites (and spending schemes) it will not use, whatever
receivers list. Filled from trusted notices, the canary rule or the user. Draft Section 8.

## dry run

One of the three KEM swap exercises in `APPENDIX.md`: one receiver from prepare to
retire, a swap in Railgun, and 100 receivers leaving a broken suite (`kohaku-drill.md`).

## encapsulation key (`ek`, `view_pk`)

The public half of a KEM key pair, published so that
senders can encapsulate to it. In a stealth address it is the viewing public key.

## envelope

What every payment under the draft carries:
`suite_id || kem_ciphertext || view_tag || sealed_note`. Contracts and circuits commit only to a
hash of it, so adding a suite changes neither. Draft Section 6.

## ephemeral key

The sender's one-time key pair in ECDH-based schemes. Its public half is
published in the announcement; in KEM-based schemes the KEM ciphertext takes its place.

## experimental suite ids

`0xf0` to `0xfe`, kept by the draft for tests that must not appear on
public networks. `0xf1` and `0xf2` are used in `railgun/`, `0xf3` in the drill.

## forward privacy

A later compromise of a key or a device does not reveal payments made
before it. It needs the old secret key deleted, and a break of the algorithm still opens stored
ciphertexts. `pq-privacy-kit.md`.

## frame transaction

EIP-8141's transaction type `0x06`: a list of frames in `VERIFY`, `SENDER`
or `DEFAULT` mode, so an account's own code can decide what signature it accepts and who pays.
`frame-transactions.md`.

## functional correctness

Of code: it computes what its specification says, on every input.
`spec/kem` proves it for its ML-KEM and X-Wing programs, on every input where each matrix entry
samples within 1,029 SHAKE128 blocks. `formal-verification.md`.

## harvest now, decrypt later

Storing public ciphertexts today to read them once a CRQC exists.
For stealth addresses it needs no effort, since announcements and registry entries are already
public and permanent.

## implicit rejection

ML-KEM's decapsulation never reports failure, and on an invalid ciphertext it
returns a pseudorandom secret. Thus a scanner matches only on the derived address or tag, and a
successful decapsulation is no match by itself. `kems.md`.

## IND-CCA

Indistinguishability under chosen-ciphertext attack: given a ciphertext, the shared
secret looks random, even to an adversary that can ask for other decapsulations. `kems.md`.

## KEM

Key encapsulation mechanism: `KeyGen`, `Encaps` and `Decaps`, by which a sender and a
receiver agree on a secret without interacting. `kems.md`.

## kem-ct

The Rust crate in `spec/kem/rust`, printed from our constant-time Lean
programs for ML-KEM-768, ML-KEM-1024 and X-Wing. The wallet's suites `0x01` and `0x03` run it.
The printer is not verified, so the Rust is tested. `formal-verification.md`.

## key rotation

Replacing a key with a new one and, once nothing still needs it, deleting the
old one. For a viewing key under the draft it is a new list in the receiver's entry; the scanner
keeps old keys, newest first (Section 7). `pq-privacy-kit.md`.

## meta-address

What a receiver publishes so that senders can pay it. In ERC-5564 it is the
spending and viewing public keys, written `st:eth:0x…`. In the draft's ERC-5564 profile it is
version 1 (one secp256k1 spending key and a suite list), version 2 (several spending schemes and a
suite list) or version 3 (a 31-byte commitment to one of those). Draft Section 10.5.

## ML-KEM

NIST's standardized lattice KEM (FIPS 203), in three sizes: 512, 768 and 1024. Suite
`0x03` is ML-KEM-1024. `kems.md`.

## notice

A message that a suite or a scheme is broken, from a source a wallet trusts, e.g.
signed by a hash-based key committed in advance. It leads the wallet to deny the suite,
and, for a broken authorization scheme, triggers the pause rule. Draft Sections 5 and 8.

## pause rule

After a notice that the scheme authorizing receivers' lists is broken (ECDSA,
under a CRQC), a sender keeps the list it trusted before and pauses payments to a receiver whose
published list changed in a way it cannot authenticate. A forged list can then at worst stop
payments. Draft Section 5.

## post-compromise privacy

After a compromise ends and the owner rotates to keys made from
fresh randomness, what follows is out of reach of whoever held the old ones. `pq-privacy-kit.md`.

## profile

The part of the draft that binds its core to one protocol: where a receiver's list
lives, what the envelope binds, how a scanner recognizes a payment. Section 10 is the ERC-5564
profile; Section 11 says what any other profile states.

## QROM, ROM

The (quantum) random oracle model, in which a hash function is treated as a random
function that the adversary may query (in superposition, for the QROM). `kems.md`.

## re-checkable

Of a proof: anyone can run the checker on the published proof with pinned public
tools and see it pass. `formal-verification.md`.

## receiver's list

The KEM suites a receiver accepts, with one key each, in its order of
preference. A sender picks the first listed suite it implements and has not denied. Draft
Sections 4 and 5.

## registry

ERC-6538's singleton contract at `0x6538E6bf4B0eBd30A8Ea093027Ac2422ce5d6538`,
which maps an account and a scheme id to a meta-address. `stealth-addresses.md`.

## `schemeId`

ERC-5564's number for a stealth address scheme: 1 for secp256k1, 3 for ERC-8441's
hybrid. The draft's ERC-5564 profile uses one `schemeId` for all its suites.

## sealed note

The last part of the envelope: an optional note encrypted with ChaCha20-Poly1305
under a key derived from the payment's secret. Draft Section 6.

## `sorry`, `admit`

Holes that a proof checker accepts without proof (Lean, and F\*, EasyCrypt
or Coq respectively). A theorem that depends on one is not proved. `formal-verification.md`.

## spending key

The key that controls the funds at a receiver's stealth addresses. Every scheme
deployed today uses secp256k1 for it. `spending.md`.

## spending scheme

In the draft's ERC-5564 profile, how the one-time key controls the stealth
address: `0x01`, as an ordinary account (EOA); `0x02`, as the initial signer of a counterfactual
smart account that rotates to another validator in its first transaction. Draft Section 10.2,
`spending.md`.

## stealth address

A fresh address that a sender derives for one payment and that only the
receiver can find and spend from. `stealth-addresses.md`.

## suite, `suite_id`

A KEM with fixed key and ciphertext sizes, named by one byte. In the draft:
`0x01` X-Wing, `0x02` held for a candidate (ML-KEM-768 with salted FrodoKEM-640), `0x03`
ML-KEM-1024. Draft Section 2.

## trusted computing base

What has to be correct for a proof to mean something: the checker,
the translation from code to the proof language, the compiler and the specification.
`formal-verification.md`.

## view tag

One byte of a hash of the payment's shared secret, published in the announcement so
that a scanner can discard most foreign announcements after one cheap comparison. In the draft it
comes from its own hash of the secret, so it reveals nothing about the address or the note key.

## viewing key

The key that finds payments. Under ERC-5564's scheme 1 it is a secp256k1 key;
under ERC-8441 and the draft it is, or includes, a KEM decapsulation key.

## wANO-PCA

Weak anonymity under plaintext-checking attack: the adversary gets a ciphertext made
for one of two keys, but not its shared secret, and cannot tell which key, even with an oracle
that says whether a ciphertext decapsulates to a given secret under either key (Bao and Pan,
ePrint 2026/396). `kems.md`.

## WCPR-CCA

The property, in Bao and Pan (ePrint 2026/396), that decapsulating a ciphertext
under a key it was not made for gives a pseudorandom value. They prove it for ML-KEM-768 on paper.
`kems.md`.

## X-Wing

A fixed hybrid of ML-KEM-768 and X25519 with one SHA3-256 combiner, specified in an
IETF draft. Suite `0x01`. `kems.md`.
