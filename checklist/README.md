# The checklist kit

Section 14.1 of `STATE-OF-KEM-AGILITY.md` lists fourteen steps for a privacy protocol. This kit
runs the checks a program can make for them against the protocol's own code, through a small
adapter, and checks a declaration in which the protocol's team says how it meets each step.

Of the fourteen steps, 3 to 8, 11 and 12 are tested through the adapter; 2, 9 and 10 are measured
from a chain; 4, 8, 10 and 11 are also checked against descriptors of the protocol's KEMs and
suites; and 1, 13 and 14 are declared with evidence. A step the adapter cannot reach is recorded
as a gap and has to be declared.

The declarations here are for this repository's wallet (`wallet/`) and its Railgun drill
(`railgun/`). A team runs the kit on its own code, and the repository publishes no declaration for
a deployed protocol.

## Files

- `steps.toml`: the fourteen steps, each with its kinds (tested, measured, descriptor, declared)
  and, for a tested or measured step, every check with its procedure and the condition it passes
  on. The kit refuses to record a check that is not listed here.
- `kit.py`: runs the adapters and the reference, checks the descriptors, and writes the record.
- `monitor.py`: steps 2, 9 and 10 from an ERC-5564 announcer and an ERC-6538 registry: the
  announcements and their bytes by scheme id and per day, the registry entries that list two
  suites or more, and the announcements per suite. It runs on a local chain (through the adapter's
  `chain`) and on mainnet's two singletons, where it counts by scheme id and attributes nothing.
- `check.py`: checks each declaration against `steps.toml` and the kit's record.
- `kitlib.py`: Keccak-256, the canonical JSON of the descriptors, the delivery descriptor draft's
  validity rules, the checklist's rules for a profile, and the decoding of addresses by a
  profile's forms.
- `descriptors/`: a descriptor per KEM (`kems/`) and a delivery profile per protocol
  (`profiles/`), in the format of the delivery descriptor draft (below).
- `declarations/`: `wallet.toml` and `railgun-drill.toml`.
- `adapters/`: the wallet's (Rust, its own crate, so `wallet/` is unchanged), Railgun's
  (JavaScript), and the reference KEMs (`noble.mjs`, noble-post-quantum as pinned in
  `wallet/diff/noble`, the copy `kemdiff` uses).

## Run it

```bash
(cd checklist/adapters/wallet && CARGO_TARGET_DIR=../../../wallet/target cargo build --release)
```

```bash
(cd wallet/diff/noble && npm ci)
```

Railgun's adapter needs `railgun/` set up as its README says (`fetch.sh`, `npm ci`) and
`wallet/target/release/kemtool`. Then:

```bash
python3 checklist/kit.py --acvp DIR --record bench/results/DATE-checklist.json
```

```bash
python3 checklist/monitor.py --mainnet --record bench/results/DATE-mainnet-monitor.json
```

```bash
python3 checklist/check.py
```

The kit validates descriptors with the `jsonschema` package (4.26.0 here). The draft's vectors
and their JavaScript cross-check run apart from the kit:

```bash
(cd erc/assets/delivery-descriptor/crosscheck && npm ci)
```

```bash
python3 erc/assets/delivery-descriptor/vectors.py --record bench/results/DATE-delivery-descriptor.json
```

`DIR` holds NIST ACVP-Server's ML-KEM `keyGen` and `encapDecap` `internalProjection.json` files,
as `spec/kem/` uses them; the record lists their SHA3-256. Without `--acvp` the ACVP checks do not
run. `--adapters` picks among `wallet`, `control` and `railgun`; another protocol's adapter runs
with `--adapter NAME --cmd 'PROGRAM ARGS' --profile PATH`. The mainnet count reads its logs from
Blockscout's API, which without a key allowed 10 requests and then asked to wait about 23 minutes;
a run makes two.

## Results

Record `bench/results/2026-12-16-checklist-2.json`, at `7da2bb4`, 96 seconds on one machine:

| Adapter | Checks passed | Gaps |
|---|---|---|
| wallet | 69 of 69 | none |
| control (the wallet with four faults) | 60 of 69; the 9 that fail are the checks its faults target | none |
| Railgun drill | 38 of 38 | step 7 (no registry operations), step 9 (no registry on chain to count), step 11 (no second implementation of FrodoKEM-640 here), step 12 (no canary operations) |
| reference, noble-post-quantum 0.7.1 | 30 of 30 | |

On ACVP, the wallet's ML-KEM-1024 and the reference's ML-KEM-768 and ML-KEM-1024 pass all 80 tests
of their parameter set (25 key generations, 25 encapsulations, 10 decapsulations and 20 key
checks), and the wallet's and the reference's X-Wing pass the 3 vectors of draft-06 and of
draft-11. Railgun's ML-KEM-768, which takes kemtool's 32-byte seeds instead of FIPS 203's inputs,
encapsulates to the reference's keys and decapsulates the reference's ciphertexts.

All 8 KEM descriptors and all 3 profiles meet the draft's schemas and validity rules. On the
checklist's rules, the wallet's profile passes all 12. The Railgun drill's fails 5 of its 12, all
under step 11: IND-CCA and ANO-CCA are open for both hybrids, and FrodoKEM-640 has no seeded
inputs. In step 6, every test receiver's part (a `receiver/v1` descriptor built from `describe`)
meets the draft's schema and matches the receiver's address, decoded by the profile's forms.

`check.py` passes both declarations. The wallet meets 12 steps; step 12 is open, since how often a
wallet reads the canary is not set here, and step 14 does not apply. The Railgun drill meets 10;
steps 11 and 12 are open, and steps 7 and 14 do not apply.

The first run found that Railgun's `pq.js` threw a TypeError when kemtool refused a key that fails
FIPS 203's modulus check, where it should refuse the key; it now raises a clear error (`cfb3fc0`).

On mainnet (`bench/results/2026-12-16-mainnet-monitor-2.json`, read on 2026-12-16 with the head at
block 26,643,253), ERC-5564's announcer holds 328 announcements between blocks 21,140,089 and
26,596,580, which is 762 days and 0.43 announcements a day, with 27,719 bytes of ephemeral keys and
metadata: 325 under scheme id 1, 1 under scheme id 3 and 2 under one 32-byte scheme id. ERC-6538's
registry holds 16 current entries, 15 under scheme id 1 and 1 under scheme id 3. None of either is
under the suite scheme id `0x50514147`, so no entry lists two suites and no announcement carries a
suite id. Over the last 9,000 blocks Blockscout's count of announcements equals a node's, 0 and 0.

## The control

`control` is the wallet's adapter with `--broken`, which adds four faults, each aimed at one step:

- the alias suite `0x7e` binds `0x01` in its key derivation, so an envelope relabeled to it opens
  (step 4)
- the spending key is a scalar from the first listed suite's viewing key, ERC-5564's one-key form,
  so whoever holds the viewing side can spend (step 3)
- the pause rule is not applied after a notice that ECDSA is broken (step 7)
- a canary claim from any poster denies the suite (step 12)

The kit requires the control to fail the checks these faults target and to pass every other
check.

## The adapter protocol

An adapter reads one JSON object per line on stdin and answers one per line on stdout. A request
is `{"op": ..., ...}`. An operation the adapter does not support, or a malformed request, gets
`{"unsupported_or_bad_request": why}`; a refusal that is part of the protocol (a KEM refusing a
key, a scan that fails) gets `{"error": why}`. Hex strings have no `0x` prefix unless noted; suite
ids are integers in requests and may be integers or `"0x.."` strings in answers.

| Operation | Request | Answer | Used by |
|---|---|---|---|
| `hello` | | `name`, `protocol`, `suites` [{`id`, `name`, `alias_of`?}], `kems` [{`name`, `native`, `descriptor`?, `inputs`?}], `ops` | all |
| `receiver` | `suites`: ids in the receiver's order; an alias id gives the receiver the aliased suite's keys under it, unlisted | `rid`, `address` (opaque to the kit), `list`? (the suite list's bytes, when the address is not those bytes) | 3 to 8, 12 |
| `describe` | `rid` | `suites` [{`id`, `pk`}] in order, `commitment` (the profile's commitment to the list), `spending`? | 6 |
| `choose` | `address` or `meta`, `deny`, `deny_spend`? | `chosen`: {`suite`, `spending_scheme`?} or null | 6 |
| `pay` | `address`, `deny`?, `note`?, `hold`? | `pid`, `suite`, `envelope` (suite id, KEM ciphertext, and what follows in the same field), or `refused` | 3 to 8, 12 |
| `scan` | `rid`, `pid`, `envelope` (replacing the payment's) | `found`, `suite`?, `exposed`?, `note_state`? | 4, 5, 7, 12 |
| `submit` | `pid` of a held payment, `envelope` | `accepted` | 5 |
| `open` | `rid`, `pid` | `opening`: what a KEM break gives an attacker for that payment | 3 |
| `attacker_spend` | `pid`, `opening` | `accepted` | 3 |
| `receiver_spend` | `rid`, `pid` | `accepted` | 3 |
| `decode_meta` | `meta` | `decoded` and `commitment`, in the form of `erc/assets/vectors/meta_address.json` | 6 |
| `entry_update` | `registrant` (a name), `entry` | `result`: accepted, unchanged or paused | 7 |
| `pay_registrant` | `registrant` | as `pay` | 7 |
| `signature_break_notice`, `authorization_survives` | -, `registrant` | {} | 7 |
| `canary_posters`, `canary_claim`, `undeny` | `suite` and `posters`, `suite` and `poster`, `suite` | {}, `denied`, `removed` | 12 |
| `state` | | `deny`, `digest_of_the_rest` | 12 |
| `kem` | `kem`, `do` (keygen, encaps, decaps), and `seed`, or `pk` and `m`, or `sk` and `ct` | `pk` and `sk`, `ct` and `ss`, or `ss` | 11 |
| `chain` | `receivers` (a suite list each), `payments` | `rpc`, `announcer`, `registry`, `scheme_id`, `from_block`, `truth` | 2, 9, 10 |
| `ciphertexts` | | `stored`, `by_suite` | 2, 10 |

A KEM is `native` when the adapter takes the KEM's own seeded inputs (the descriptor's
`seeded_inputs`, such as ML-KEM's `d || z` and `m`); then the kit compares it with the reference
on the same inputs and runs the ACVP and X-Wing vectors. Otherwise `inputs` gives the seed lengths
the adapter takes, and the kit checks that the reference and the adapter can encapsulate to each
other's keys.

## Descriptors

The descriptors follow the delivery descriptor draft, `erc/erc-delivery-descriptor.md`, whose
schemas, vectors and cross-check are in `erc/assets/delivery-descriptor/`. A KEM descriptor
(`kem/v1`) is identified by the Keccak-256 of the RFC 8785 encoding of its `kem` part; its
`claims` (a property, a status of proved-here, cited, assumed or open, a source, and for
proved-here the files) sit outside the id, so a new proof changes a claim and leaves the id. A
delivery profile (`delivery-profile/v1`) is identified the same way by its `profile` part, which
holds a module for each part a sender needs: the notification channel and its fields, the
envelope's fields, the derivations, the note encryption, the one-time address, the match rule,
the address forms and their commitment, and either one KEM or the agility part (the suite table
with roles and KEM descriptor ids, the binding, the unknown-suite, order, deny, canary and pause
rules). Its `implementations` sit outside the id. A receiver's part (`receiver/v1`) gives one
receiver's keys in its order and the commitment its address carries; the kit builds one from each
adapter's `describe` and checks it against the address.

| Descriptor | Id (first bytes) |
|---|---|
| `descriptors/kems/frodokem-640-aes-salted.json` (FrodoKEM-640-AES (salted)) | `0x5de286191a` |
| `descriptors/kems/ml-kem-1024.json` (ML-KEM-1024) | `0xb703d33c06` |
| `descriptors/kems/ml-kem-768.json` (ML-KEM-768) | `0xe9243f7cde` |
| `descriptors/kems/railgun-ecdh-frodokem-640.json` (Railgun ECDH + FrodoKEM-640) | `0xb69a1bd491` |
| `descriptors/kems/railgun-ecdh-ml-kem-768.json` (Railgun ECDH + ML-KEM-768) | `0x6cd41a6f2e` |
| `descriptors/kems/railgun-ecdh.json` (Railgun ECDH) | `0x89c614643e` |
| `descriptors/kems/x-wing.json` (X-Wing) | `0xbdd62a2d25` |
| `descriptors/kems/x25519.json` (X25519) | `0xec5914ef02` |
| `descriptors/profiles/wallet.json` (the suites draft's ERC-5564 profile) | `0xc3f9d37179` |
| `descriptors/profiles/railgun.json` (Railgun with hybrid suites) | `0x23847207df` |
| `descriptors/profiles/railgun-v1.json` (Railgun's delivery to a version 1 address, one KEM) | `0x41da2f5533` |

The kit applies two sets of rules (`kitlib.py`). The draft's validity rules apply to every
descriptor: its schema; for a KEM, positive sizes, a level if and only if it is post-quantum, and
for a hybrid known components, a level equal to the lowest of its post-quantum components' and
sizes that add up under concatenation; for a profile, one KEM or the agility part, a known channel,
one `kem_ct` envelope field, named address forms, a commitment over named forms, and under the
agility part the suite id first in the envelope, distinct suite ids outside the reserved ones,
known KEM descriptors, and listed and address components that exist with the right key lengths.
The checklist's rules apply to the profiles of the kit's adapters: one default suite, at most two
active suites, a post-quantum hybrid as default, both claims of every active suite proved, cited
or assumed, seeded inputs for the key each active suite lists, and implementation files that
exist.

## What it does not show

- steps 1, 13 and 14, and step 12's read schedule, are declared: `check.py` checks that the
  evidence exists, not that it is right.
- the attacker of step 3 tries the derivations listed in the wallet adapter (each 32-byte window
  of the viewing keys, the tweak and the note, alone and plus the tweak) and, for Railgun, a proof
  with its own keys. A protocol whose spending key comes from the viewing side some other way can
  pass.
- timing is not measured here. Step 11's timing rests on `spec/kem`'s theorems for the wallet's
  programs and is open for FrodoKEM.
- the adapters run on local chains. The mainnet monitor reads ERC-5564's announcer and ERC-6538's
  registry and counts by scheme id; it reads no protocol's own contracts.
- the descriptor format is a draft (`erc/erc-delivery-descriptor.md`), and its ids change with it.
