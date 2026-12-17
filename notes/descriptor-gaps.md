# What the delivery descriptor cannot describe yet

This is draft text for the authors of `erc/erc-delivery-descriptor.md`. Nothing here is applied
to the draft, its schemas or its vectors; each item waits for the authors.

The public drafts in `pq-stealth-scheme5-public` (ERC-WWWW, `schemeId` 5 memos on a pairwise
channel, and ERC-KKKK, a channel option and a blob option for ERC-8441) deliver payments in two ways
the descriptor draft has no member for. So does this repository's wallet scenario 8. The items
below are what the draft would need to describe them, with the rule each would add.

## 1. A notification in parts

Today `notification` names one channel kind, with `where`, `fields` and an optional `retention`.

ERC-KKKK's blob form splits one payment over two channels. The ERC-5564 announcement, a
`ledger-log`, carries `epk || versioned_hash || u16be(index)` and the view tag, and the ML-KEM
ciphertext sits in a blob of the same block, a `data-availability` layer that consensus clients
prune after about 18 days (4096 epochs). A scanner that cannot obtain the blob holds the
announcement until anyone delivers a ciphertext that authenticates against the announced address.

Proposed change:
- `notification` becomes a list of parts, each with `channel`, `where`, `fields` and an optional
  `retention`, and each envelope field names the part that carries it
- a field kind `pointer`, bytes in one part that locate a field carried by another part
- rules: every envelope field is carried by one part; a pointer's target exists; the part that
  the match rule reads keeps what the scanner needs to authenticate data delivered later, which
  ERC-KKKK does with the address check over a secret that binds the ciphertext

A profile with one part is written as today's single notification.

## 2. A channel part

Today a profile has either `kem` or `agility`. ERC-WWWW's memos have no KEM: each payment
secret is `SHA256("pq-stealth/pairwise-payment/v1" || k_pairwise || u128be(i))` for a 32-byte
channel key and a counter, and the announcement carries only the one-byte view tag.

Proposed change: a third choice, `channel`, with:
- `key_source`: the id of the profile whose payments establish the key (ERC-KKKK derives it from
  every ERC-8441 payment to a recipient that opts in), or a key agreed outside the ledger, stated
  in text
- `key_derivation`: how the key source derives the channel key, as text the specification defines
- `payment_secret`: the pseudorandom function over the key and the counter, and the counter's
  encoding
- `counter`: the first counter used, that each is used once and in increasing order, and that the
  sender persists the next one before it sends
- `window`: the number of counters a scanner tries past the last one it found (ERC-WWWW's
  `SCAN_LOOKAHEAD` is 20)
- `requirements`: how the key source meets ERC-WWWW's Section 2 (same inputs, secrecy,
  independence, consent, recovery)

Rules it would add:
- a channel profile's key source, when it is a profile, is one the sender implements
- when the key source has the agility part, the channel records the suite that opened it; once
  that suite is denied, a sender sends no memo on the channel and opens a new one under a suite it
  does not deny. A memo names no KEM, so without this rule whoever breaks the opening's suite
  later links every memo on the channel, past and future
- a channel key is derived from the key source's inputs under its own label, so that disclosing
  one payment's secret does not disclose the channel, as ERC-KKKK does

Wallet scenario 8 is a channel profile with an optional `ratchet` member: both sides replace the
key at agreed points and erase the old one, which gives the forward secrecy that ERC-WWWW leaves
out. Its payments make no announcement and are found by reading the balances of the next 20
addresses, so its notification would be `none`, a kind the draft does not have.

## 3. Options in a second registry slot

Today `address` has one `where`. ERC-KKKK keeps a one-byte options entry under the ERC-6538 slot of
`schemeId` 5, apart from ERC-8441's meta-address under `schemeId` 3, with bit 0 for the channel
option and bit 1 for the blob option.

Proposed change: an optional `options` member of `address`, with its own `where` and
`authorization`, and its bits, each naming the part of the profile it enables. A rule for entries
changed after the signature scheme that authorizes them breaks, as in ERC-KKKK's Section 2,
item 7: a sender uses an option only if an entry it read before forgery became possible also set
it. That rule and the suites draft's pause rule are the same idea, so the agility part's `pause`
member and this one could share a text.

## 4. Retention of a channel

Proposed sentence for the draft's Retention section: a memo carries no ciphertext, but whoever
later breaks the KEM of its channel's opening, from a copy of the opening kept while it was
readable, links every memo on the channel and derives their secrets. A channel's retention is its
key source's.

## 5. Profiles to add

- ERC-8441 (`schemeId` 3) can be described today: a profile with one KEM, a hybrid of ML-KEM-1024
  and secp256k1 Diffie-Hellman whose combiner takes `ss_ec`, `ss_pq`, `epk`, `ct`, `viewing_pk_ec`
  and `ek`
- ERC-KKKK's blob form needs item 1
- ERC-WWWW's memos need item 2, and ERC-KKKK's options item 3
- wallet scenario 8 needs item 2 and a notification of kind `none`

The Lean specification of the descriptor (`spec/descriptor/`) would take each change once its
text is settled.

## 6. Points the Lean specification and the kit found in the draft

These are for the authors; the draft is not edited here. `spec/descriptor/README.md` lists the 16
readings the Lean specification chose, and `checklist/README.md` ("Agility") how the kit maps each
member of the agility part.

Where the draft and `checklist/kitlib.py` disagree (record `2026-12-17-descriptor-lean.json`,
kept outside its pass):
- a commitment hash: the draft allows keccak256 and `kitlib.py` rejects it
- a receiver's part: the draft marks its commitment optional and `kitlib.py` requires it
- a size written `32.0`: the JSON Schema accepts it as an integer, and Section 1 rejects it

Where the text leaves a choice open:
- rule 3.2's "distinct fixed values": values that differ are not enough, since `0x01` and `0x0102`
  both fit the bytes `0x0102`; Lean reads it as no value being a prefix of another, and under that
  reading the wallet profile's meta-v2 and meta-v3 forms overlap (31 bytes read as either,
  depending on the order of the forms)
- rule 5.1 makes a receiver's part with an unlisted suite invalid, while Section 6 has a sender
  skip an unlisted suite
- Section 6 ignores `role`, so a sender may pick a `retired` suite, and `retired` has no stated
  behavior
- the `list` encoding fixes a one-byte id while `suite_id_bytes` may be 1 to 4
- no validity rule ties the active suites to `max_active_suites`; only the kit's checklist rule
  does
- Section 4 does not say what a list decoder does with a reserved id: the suites draft and the
  wallet reject the list, and Railgun's `decodeSuiteList` skips the entry
- `experimental_ids` is a range given only in prose, and the rule against using it on a public
  network cannot be checked from a profile
- `mandatory_suites` says "supports" without saying whether that covers encapsulation and
  decapsulation; the kit tests both
- unlinkability is a property of a protocol, but a profile has no `claims`, so the kit's
  unlinkability claims sit in the KEM descriptors, and the channel's unlinkability
  (`UnlinkChannel.chan_unlinkability`) has no place in any descriptor

Where the experiments' bytes and the profiles' text part (PLAN 12.3, record
`2026-12-17-experiments-under-profiles.json`; `checklist/README.md`, "Experiments under profile
ids"):
- the wallet refuses meta-addresses that `wallet.json` allows: an empty suite list, a reserved id
  (`0x00` or `0xff`) in a list, a suite id listed twice, a version 2 entry with no spending key,
  and a spending key that is not a 33-byte compressed point on the curve. The checker reads such
  bytes as valid under the profile, and skips a reserved id in a list as unknown
- a sealed note shorter than the AEAD's 16-byte tag: test D posts 2-byte notes, and both the
  wallet and the checker accept their framing, since the profile states no minimum length
- Railgun's `annotationData` is encrypted under the sender's viewing key, not under a key from the
  KEM, and `railgun.json` does not name it
- a field of `bytes: "rest"` takes whatever follows, as `railgun.json`'s `engine_memo` and
  `railgun-v1.json`'s `sealed_note` do. In `railgun.json` the whole envelope sits in one event
  field, `memo`, so nothing pins its length to its suite: a `0xf2` (FrodoKEM-640) envelope from the
  end-to-end run, relabeled `0xf1`, reads as a valid `0xf1` envelope, with the rest of the FrodoKEM
  ciphertext taken as the engine's memo. In `wallet.json` the split between `ephemeralPubKey` and
  `metadata` pins it, and scenario 4's copy relabeled `0x01` to `0x03` reads as invalid
- Railgun's `decodeSuiteList` refuses an empty list and a suite id listed twice, and
  `checklist/kitlib.py` decodes both
