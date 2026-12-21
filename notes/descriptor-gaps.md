# The delivery descriptor's gaps, and where the drafts close them

## TLDR;

In this note we record what the delivery descriptor draft could not describe on 2026-12-17, and
where the drafts describe it now. The owner approved PLAN 10.8's text on 2026-12-21 and decided on
two ERCs: `erc/erc-delivery-descriptor.md` is the base, and `erc/erc-agile-kem-suites.md` requires
it and defines its agility part (Section 12). Every item below is applied to the drafts, their
schemas and their vectors.

We TL;DR:
- describe a notification in parts, with pointers between them, for ERC-BBBB's blob form
- add a third delivery choice, `channel`, for ERC-WWWW's memos and the wallet's scenario 8
- add options in a second registry slot, for ERC-KKKK's options entry
- state a channel's retention in Security Considerations
- add profiles for ERC-8441 at both parameter sets, ERC-BBBB, ERC-WWWW and scenario 8
- settle the points the Lean specification and the kit found in the draft

ERC-WWWW, ERC-KKKK and ERC-BBBB are the public drafts in `4w44h9jckz-boop/pq-stealth-scheme5-public`
at `eae09a9`.

## Where each gap went

| gap | now |
|---|---|
| ERC-BBBB splits a payment over an announcement and a blob | `notification` is a list of parts, each with its channel and retention; each envelope field names its part, and a field may point to a field of another part (base, Sections 3.1 and 3.2); `erc-8441-blob.json` |
| ERC-WWWW pays with no KEM, from a channel key and a counter | the `channel` delivery choice: key source, payment secret, first counter, counter rule, window, the five requirements of ERC-WWWW Section 2, consent option, ratchet; sender rules for counters and for the suite of a channel's opening (base, Section 4); `schemeid5-channel.json` |
| the wallet's scenario 8 | a channel profile with a ratchet and a `transaction-calldata` part, the kind the base adds for a memo in the paying transaction's calldata; `wallet-scenario8.json` |
| ERC-KKKK's options entry under `schemeId` 5 | `option`, at `address.option` or `channel.consent_option`, with the rule for entries changed after a possible forgery, shared with the agility part's pause rule (base, Section 3.6) |
| retention of a channel | base, Security Considerations, Retention |
| ERC-8441 | `erc-8441.json` at ML-KEM-768, as `erc/eip-8441.md` states it, and `erc-8441-1024.json` at ML-KEM-1024, as ERC-KKKK and ERC-BBBB apply it; its meta-address has no version byte, so each profile has one form |

## The points the Lean specification and the kit found

Where the draft and `checklist/kitlib.py` disagreed:
- a keccak256 commitment: allowed, and `kitlib.py` computes it (base, Section 3.4)
- a receiver's part without its commitment: the part carries the commitment if and only if the
  profile's address has one (base, Section 6)
- a size written `32.0`: a reader rejects a number written with a fraction or an exponent before
  schema validation (base, Section 1)

Where the text left a choice open:
- "distinct fixed values": the leading values of a profile's forms are prefix-free, and a decoder
  takes the one form whose leading value starts the bytes; a commitment-led form leads with the
  commitment's first byte, so the wallet's three forms meet the rule (base, Section 3.3)
- an unlisted suite in a receiver's part: allowed, with its key as opaque bytes, and a sender
  skips it; a reserved id is invalid (suites draft, Section 12)
- `retired`: a sender never encapsulates to it; a receiver keeps scanning it (Section 12)
- the list's id width: `suite_id_bytes` for `suites`, 1 for `spending` (base, Section 3.3)
- the number of active suites: at most `max_active_suites`, one of them `default`, as a validity
  rule (Section 12)
- a reserved id in a list: the decoder rejects the list, and Railgun's `decodeSuiteList` now throws
  `Reserved(id)` as the wallet does
- `experimental_ids`: `{first, last}`, with no reserved id in the range; a sender does not pay
  under an experimental suite on a public network (suites draft, Sections 2 and 12)
- `mandatory_suites`: every implementation encapsulates to and decapsulates from each
- claims about a protocol: a profile has `claims`, with an optional `suites`; the SAP
  unlinkability claims moved from the KEM descriptors to `wallet.json`, and the channel's
  unlinkability (`UnlinkChannel.chan_unlinkability`) sits on `schemeid5-channel.json`

Where the experiments' bytes and the profiles' text parted:
- the wallet refused meta-addresses that `wallet.json` allowed (an empty list, a reserved or
  repeated id, a version 2 entry with no spending key, a spending key off the curve): the list
  rules and the `sec1-compressed-secp256k1` encoding now make the profile refuse them too
- a sealed note shorter than the AEAD's tag: the wallet's `sealed_note` is empty or at least 16
  bytes, and test D's crafted 2-byte notes are expected invalid
- Railgun's `annotationData`: both Railgun profiles name it as the engine's annotation data under
  the sender's viewing key, outside the delivery, and `railgun-v1.json`'s sealed note no longer
  includes it
- a `rest` field after the ciphertext in one event field: no format change; the suites draft's
  Security Considerations state that the binding and the match rule reject a relabeled envelope

## What stays open

- the wallet's scenario 8 still records its payments as gaps until its code names
  `wallet-scenario8.json`, and no experiment here sends ERC-WWWW memos or ERC-BBBB's blob form
- ERC-8441's two parameter sets share `schemeId` 3, and a reader tells their meta-addresses apart
  by length alone
- the retention rule of a channel is text, with no check and no vector
