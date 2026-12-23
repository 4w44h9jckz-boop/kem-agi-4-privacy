# The checklist kit

Section 14.1 of `STATE-OF-KEM-AGILITY.md` lists fourteen steps for a privacy protocol. This kit
runs the checks a program can make for them against the protocol's own code, through a small
adapter, and checks a declaration in which the protocol's team says how it meets each step.

Of the fourteen steps, 3 to 12 are tested through the adapter; 2, 9 and 10 are measured from a
chain; 4, 8, 10 and 11 are also checked against descriptors of the protocol's KEMs and suites; and
1, 13 and 14 are declared with evidence. A step the adapter cannot reach is recorded as a gap and
has to be declared.

The kit is organized around the protocol's delivery profile. Its agility module maps every member
of the profile's agility part to the checks that test it and derives the checks it adds from the
profile, and mutants of the adapters show that each member's checks catch a fault in that member
(see Agility below). The KEM descriptors' claims name the Lean declarations that prove them, and
the kit checks those against the Lean source and its axiom records (see Claims that point at Lean).
Every experiment here that sends a ciphertext names the profile it runs under, and
`experiments/check.py` reads the bytes it sent under that profile (see Experiments under profile
ids).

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
- `check.py`: checks each declaration against `steps.toml` and the kit's record, and the KEM
  descriptors' claims with `leanclaims.py`.
- `agility.py`: the agility module. It reads the members of the agility part from the draft's
  schema and their checks from `steps.toml`, runs the checks it adds, chooses the unknown suite id
  from the profile, reports each member's results, and for a profile with one KEM reports what the
  agility part would change.
- `mutants.py`: proxies around an adapter, each breaking one member of the agility part, for
  `kit.py --mutants`.
- `leanclaims.py`: checks the Lean declarations that the KEM descriptors' claims name.
- `kitlib.py`: Keccak-256, the canonical JSON of the descriptors, the delivery descriptor draft's
  validity rules, the checklist's rules for a profile, and the encoding and decoding of addresses
  by a profile's forms.
- `descriptors/`: a descriptor per KEM (`kems/`) and a delivery profile per protocol
  (`profiles/`), in the format of the delivery descriptor draft (below).
- `declarations/`: `wallet.toml` and `railgun-drill.toml`.
- `experiments/`: `check.py`, which reads the bytes each experiment sent under the profile it
  names, and the profile and KEM descriptor of the kohaku-rs drill's experimental suite `0xf3`,
  kept out of `descriptors/`.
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
`wallet/target/release/kemtool`, or the kemtool that `KEMTOOL` names. The kit runs the wallet's
adapter from `$CARGO_TARGET_DIR/release` when `CARGO_TARGET_DIR` is set, and from
`wallet/target/release` otherwise. Then:

```bash
python3 checklist/kit.py --acvp DIR --mutants --record bench/results/DATE-checklist.json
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
run. `--mutants` also runs the checks against each mutant of the wallet's and Railgun's adapters,
which takes about ten minutes more, most of it Railgun's proofs. `--adapters` picks among
`wallet`, `control` and `railgun`; another protocol's adapter runs with `--adapter NAME --cmd
'PROGRAM ARGS' --profile PATH`. The mainnet count reads its logs from Blockscout's API, which
without a key allowed 10 requests and then asked to wait about 23 minutes; a run makes two.

## Results

Record `bench/results/2026-12-22-checklist.json`, at `7438d0e`, 999 seconds on one machine that
was not idle, of which 863 are the mutation tests. The adapters' results are those of the runs of
2026-12-17 (`2026-12-17-checklist-2.json`, at `b69026e`, and `2026-12-17-checklist.json`, at
`53b0d63`), which read the descriptors in the draft's earlier format:

| Adapter | Checks passed | Gaps |
|---|---|---|
| wallet | 74 of 74 | none |
| control (the wallet with four faults) | 65 of 74; the 9 that fail are the checks its faults target | none |
| Railgun drill | 43 of 43 | step 7 (no registry operations), step 9 (no registry on chain to count), step 11 (no second implementation of FrodoKEM-640 here), step 12 (no canary operations) |
| reference, noble-post-quantum 0.7.1 | 30 of 30 | |

All three adapters pass the five agility checks. The unknown suite id the kit chose from the profiles is `0x02` for the
wallet and `0x01` for Railgun. By member, the wallet passes every member its profile states, with
`experimental_ids` declared under step 6. Railgun's adapter passes every member but `suites.kem`,
whose rules fail on its hybrids' open claims; its profile has no `canary` or `pause`. The control
fails `binding`, `canary` and `pause`, the members its faults break.

On ACVP, the wallet's ML-KEM-1024 and the reference's ML-KEM-768 and ML-KEM-1024 pass all 80 tests
of their parameter set (25 key generations, 25 encapsulations, 10 decapsulations and 20 key
checks), and the wallet's and the reference's X-Wing pass the 3 vectors of draft-06 and of
draft-11. Railgun's ML-KEM-768, which takes kemtool's 32-byte seeds instead of FIPS 203's inputs,
encapsulates to the reference's keys and decapsulates the reference's ciphertexts.

All 11 KEM descriptors and all 8 profiles meet the draft's schemas and validity rules. Four
profiles have one KEM (`railgun-v1.json` and the three ERC-8441 profiles) and two the `channel`
delivery choice (`schemeid5-channel.json`, `wallet-scenario8.json`); for these the record says
that the agility checks do not apply, and for a channel which profiles its key comes from. On the
checklist's rules, the wallet's profile passes all 13. The Railgun drill's fails 5 of its 13, all
under step 11: IND-CCA and ANO-CCA are open for both hybrids, and FrodoKEM-640 has no seeded
inputs. In step 6, every test receiver's part (a `receiver/v1` descriptor built from `describe`)
meets the draft's schema and matches the receiver's address, decoded by the profile's forms.

`check.py` passes both declarations and the claims. The wallet meets 12 steps; step 12 is open,
since how often a wallet reads the canary is not set here, and step 14 does not apply. The Railgun
drill meets 10; steps 11 and 12 are open, and steps 7 and 14 do not apply.

The first run found that Railgun's `pq.js` threw a TypeError when kemtool refused a key that fails
FIPS 203's modulus check, where it should refuse the key; it now raises a clear error (`cfb3fc0`).

On mainnet (`bench/results/2026-12-17-mainnet-monitor.json`, read on 2026-12-17 with the head at
block 26,648,813; on 2026-12-21 Blockscout answered the monitor with a bot check, HTTP 403, so it
was not re-run), ERC-5564's announcer holds 329 announcements between blocks 21,140,089 and
26,644,197, which is 769 days and 0.43 announcements a day, with 27,753 bytes of ephemeral keys and
metadata: 326 under scheme id 1, 1 under scheme id 3 and 2 under one 32-byte scheme id. ERC-6538's
registry holds 16 current entries, 15 under scheme id 1 and 1 under scheme id 3. None of either is
under the suite scheme id `0x50514147`, so no entry lists two suites and no announcement carries a
suite id. Over the last 9,000 blocks Blockscout's count of announcements equals a node's, 1 and 1.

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

## Agility

`agility.py` reads the members of a profile's agility part from the draft's schema
(`delivery-profile.schema.json`, `$defs.agility` and `$defs.suite`), and `steps.toml`'s
`[[agility]]` tables map each member to the checks that test it, to the rules that read it from
the profile, or to the step under which a protocol declares it. The kit fails its expectation
`every_agility_member_mapped` when a member has no table, a table names a check `steps.toml` does
not list, or a mutant's member and the tables disagree.

The checks take their values from the profile. The unknown suite id is the smallest id that no
suite of the profile or of the adapter uses, outside `reserved_ids` and the `experimental_ids`
range: `0x02` for the wallet and `0x01` for Railgun. The reserved ids, the suite id's length, the
mandatory suites and `max_active_suites` come from the profile, and the envelope checks of steps
4 and 5 use `suite_id_bytes` for the suite id's width.

| Member | Checks (new ones in bold) | Rules read from the profile |
|---|---|---|
| `suite_id_bytes` | **s4.envelope_starts_with_the_suite_id**, s4.truncated_skipped | the suite id is the envelope's first field, `suite_id_bytes` long; suite ids are that long |
| `reserved_ids` | **s4.reserved_suite_skipped** | no suite uses a reserved id |
| `experimental_ids` | declared under step 6; the unknown id lies outside the range | |
| `binding` | s4.alias_not_found, s4.other_listed_suite_not_found, s5.relabeled_refused | the binding is stated |
| `unknown_suite` | s4.unknown_suite_skipped (its id now from the profile), **s4.unknown_suite_listed_skipped**, **s4.reserved_suite_skipped**, s6.erc_sender_choice_vectors | the rule is stated |
| `order` | s6.first_listed_chosen, s6.receiver_order_followed, s6.denied_suite_skipped, s6.pay_follows_choice, s6.erc_sender_choice_vectors, s8.default_payment_uses_the_hybrid_default | |
| `max_active_suites` | **s10.implemented_suites_within_max_active**, s10.suites_in_use_within_max_active (formerly at_most_two_suites_in_use, now against the profile's value) | no more active suites than `max_active_suites`; `max_active_suites` at most two |
| `deny` | s6.denied_suite_skipped, s6.all_denied_none_chosen, s6.pay_follows_choice, s6.pay_refused_when_all_denied, s6.erc_sender_choice_vectors, s12.pay_switches_to_backup, s12.earlier_payment_found_and_marked_exposed | |
| `canary` | the seven checks of step 12; declared under step 12 where the adapter has no canary operations | |
| `pause` | the nine checks of step 7; declared under step 7 where the adapter has no registry operations | |
| `mandatory_suites` | **s9.mandatory_suites_both_directions** | mandatory suites are listed suites |
| `suites.id` | s4.genuine_found, s6.describe_matches_address_listed, s6.describe_matches_address_reordered | ids present, distinct and `suite_id_bytes` long |
| `suites.name` | | names its KEM as the descriptor does |
| `suites.kem` | step 11's KEM checks | a known KEM descriptor; IND-CCA and ANO-CCA not open; seeded inputs |
| `suites.role` | s8.default_payment_uses_the_hybrid_default, s6.denied_suite_skipped, s12.pay_switches_to_backup | every suite has a role; one default; the default is a post-quantum hybrid |
| `suites.listed_component` | s6.describe_matches_address_listed | the listed component is a component |
| `suites.address_components` | | the component's key is the address field, of its `pk` length |

The five new checks:

- `s4.envelope_starts_with_the_suite_id`: the first `suite_id_bytes` bytes of step 4's envelope
  are the suite it was paid under.
- `s4.reserved_suite_skipped`: step 4's envelope relabeled to each reserved id is not found, with
  no error.
- `s4.unknown_suite_listed_skipped`: a receiver's list with an entry under the unknown id put
  first; the sender takes the default. The kit encodes the wallet's meta-address from the profile's
  form, and Railgun's adapter gives the address that commits to the new list (`relist`).
- `s9.mandatory_suites_both_directions`: for each mandatory suite, a receiver that lists only it
  is paid under it and finds the payment.
- `s10.implemented_suites_within_max_active`: a receiver asked for every suite the adapter
  implements lists only the profile's suites, and no more than `max_active_suites` of them outside
  the role `retired`.

Steps 9 and 10 are now also tested. The record's `agility` part gives, per adapter, each member's
checks and rules and their results.

### Mutation tests

`kit.py --mutants` runs the checks against each mutant of the wallet's and Railgun's adapters. A
mutant (`mutants.py`) is a proxy that speaks the adapter protocol and changes requests or answers
so that one member breaks; the adapters are not edited. A mutant is caught when a check mapped to
its member fails, and it breaks only its member when every check that fails is mapped to that
member. The kit fails its expectation `every_mutant_fails_its_member_only` otherwise.

| Mutant | Member | What it does | Checks that fail, wallet | Checks that fail, Railgun |
|---|---|---|---|---|
| `ignore_order` | `order` | pays its own preference among the listed suites | s6.receiver_order_followed | s6.receiver_order_followed |
| `accept_unknown` | `unknown_suite` | scans an unknown id as the default's, and takes an unknown suite listed first | s4.unknown_suite_skipped, s4.reserved_suite_skipped, s4.unknown_suite_listed_skipped, s6.erc_sender_choice_vectors | the same but the vectors, which Railgun's adapter does not run |
| `drop_binding` | `binding` | scans the alias's envelope under the suite whose keys it holds | s4.alias_not_found | s4.alias_not_found |
| `pay_denied` | `deny` | drops the sender's deny list | s6.denied_suite_skipped, s6.all_denied_none_chosen, s6.pay_follows_choice, s6.pay_refused_when_all_denied, s6.erc_sender_choice_vectors | the same but the vectors |
| `ignore_canary` | `canary` | drops canary claims | s12.all_posters_deny, s12.pay_switches_to_backup, s12.earlier_payment_found_and_marked_exposed | not applicable: the profile has no canary |
| `ignore_pause` | `pause` | drops the notice that ECDSA is broken | s7.forged_entry_paused, s7.paused_receiver_not_paid, s7.trusted_entry_resumes, s7.removal_paused, s7.new_registrant_after_notice_paused | not applicable: the profile has no pause |
| `too_many_suites` | `max_active_suites` | implements a suite outside the profile and lists it | s10.implemented_suites_within_max_active | s10.implemented_suites_within_max_active |
| `suite_id_moved` | `suite_id_bytes` | carries the suite id after the rest of the envelope | s4.envelope_starts_with_the_suite_id | s4.envelope_starts_with_the_suite_id |
| `accept_reserved` | `reserved_ids` | scans a reserved id as the default's | s4.reserved_suite_skipped | s4.reserved_suite_skipped |
| `drop_mandatory` | `mandatory_suites` | does not offer the last mandatory suite, nor pay a receiver that lists only it | s9.mandatory_suites_both_directions | s9.mandatory_suites_both_directions |

All ten mutants of the wallet and the eight that apply to Railgun are caught, and each fails only
checks of its own member. The first seven are the faults PLAN 12.2 names; the last three cover
`suite_id_bytes`, `reserved_ids` and `mandatory_suites`. The order mutant is caught by one check,
the receiver that lists the backup first; a receiver whose order matches the sender's preference
cannot tell the two apart. `experimental_ids` and the suites' `name`, `kem`, `listed_component` and
`address_components` have no mutant: the first is declared, and the others are read from the
profile and its KEM descriptors.

### A profile with one KEM

A profile with `kem` in place of `agility` has no suite id, suite list, order, deny, canary or
pause rule, so the agility checks do not apply to it; for an adapter of such a profile the kit runs
step 11's checks of the KEM and marks the rest not applicable. The record's
`agility.one_kem_profiles` says, from the profile, what the agility part would change; it lists
`railgun-v1.json` and the three ERC-8441 profiles. For `railgun-v1.json`:

- the envelope `kem_ct, sealed_note` gains `suite_id` in front, `suite_id_bytes` long (1 in the
  suites ERC's core, Section 2);
- `address-v1` (`version 0x01, master_pk 32, network_id 8, kem_pk 32`) carries the suite list in
  place of `kem_pk`, under a new version: 4 bytes more for one suite, and for each further suite
  3 bytes and its listed key;
- the profile has to state the binding, the unknown-suite rule, the order and deny rules,
  `max_active_suites` and each suite's role.

`railgun.json` is this change made, with the list delivered beside an address of version 2 that
commits to it.

## The adapter protocol

An adapter reads one JSON object per line on stdin and answers one per line on stdout. A request
is `{"op": ..., ...}`. An operation the adapter does not support, or a malformed request, gets
`{"unsupported_or_bad_request": why}`; a refusal that is part of the protocol (a KEM refusing a
key, a scan that fails) gets `{"error": why}`. Hex strings have no `0x` prefix unless noted; suite
ids are integers in requests and may be integers or `"0x.."` strings in answers.

| Operation | Request | Answer | Used by |
|---|---|---|---|
| `hello` | | `name`, `protocol`, `suites` [{`id`, `name`, `alias_of`?}], `kems` [{`name`, `native`, `descriptor`?, `inputs`?}], `ops` | all |
| `receiver` | `suites`: ids in the receiver's order; an alias id gives the receiver the aliased suite's keys under it, unlisted | `rid`, `address` (opaque to the kit), `list`? (the suite list's bytes, when the address is not those bytes) | 3 to 10, 12 |
| `relist` | `rid`, `list` (bytes the kit encodes in the profile's list form) | `address` that commits to that list, delivered with it | 4 (when `list` is not the address) |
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
proved-here the files and Lean declarations) sit outside the id, so a new proof changes a claim and
leaves the id. A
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
The checklist's rules apply to the profiles of the kit's adapters: one default suite, no more
active suites than the profile's `max_active_suites` and a `max_active_suites` of at most two, a
post-quantum hybrid as default, both claims of every active suite proved, cited
or assumed, seeded inputs for the key each active suite lists, and implementation files that
exist.

## Claims that point at Lean

Each claim with status proved-here names, in `where`, the Lean declarations that prove it as
`path#Namespace.declaration`, beside the claim in `audit/claims.md` where there is one. A cited or
assumed claim may name the declarations that state what it cites or assumes, such as
`PQSAP.SpecSuites.mlkem_corrErr_le`. `leanclaims.py` checks every declaration named:

- it is declared in the file named, by that file's namespaces;
- it is in the latest axiom record of its package: for `spec/vcvio`, the latest
  `bench/results/*-lean-spec-check*.json` written by `spec/check_spec.py --privacy` (its
  `privacy.axioms`, from `spec/vcvio/Axioms.lean`); for `spec/kem`, the latest
  `bench/results/*-kem-ct-families*.json` (its `theorems`);
- the record gives it no axiom outside `propext`, `Classical.choice` and `Quot.sound`.

A declaration that is declared but absent from the record, in a file that changed since the
record's commit (and, for `spec/vcvio`, printed by `Axioms.lean`), is reported as not in the record
yet. It does not fail a claim; the next run of the record lists it. A declaration missing from its
file, absent from a record that a new run would not change, or resting on another axiom fails its
claim, and so does a proved-here claim that names no Lean declaration. `check.py` and the kit
(expectation `lean_claims_hold`) both run it.

The 30 claims of ten KEM descriptors and two profiles name 66 declarations, and the records
`2026-12-22-lean-spec-check.json` (at `aabf96e`, for `spec/lean` and `spec/vcvio`) and
`2026-12-17-kem-ct-families.json` (at `6e82634`, for `spec/kem`) show all 66 on Lean's standard
axioms, including the three `spec/kem` declarations (`mlkem_refines`, `xwing_refines`,
`mlkem_inputChecks`). The kit's own record (`2026-12-22-checklist.json`) reports all 66
recorded. The SAP unlinkability claims sit on `wallet.json`, since they are about the protocol
and not one KEM.

The claims now cover X-Wing's and ML-KEM-1024's suites on the specification and on the programs
(`Privacy/SpecSuites.lean`), their unlinkability for one payment, for `n` payments and with a
scan oracle (`Privacy/UnlinkabilitySpec.lean`, `Privacy/UnlinkabilityScanROM.lean`), the salted
FrodoKEM's IND-CCA and ANO-CCA from LWE in the classical random oracle model
(`Privacy/FrodoLWE.lean`; the claims were open), the link from `spec/kem`'s programs to the
specification suites (`Privacy/LinkXWing.lean`, `Privacy/LinkMLKEM.lean`), and the programs'
refinement theorems in `spec/kem`. Unlinkability on a pairwise channel
(`UnlinkChannel.chan_unlinkability` in `Privacy/UnlinkabilityChannel.lean`) has no KEM term; it is
a claim of `schemeid5-channel.json`, the profile with the `channel` delivery choice.

## Experiments under profile ids

Every experiment here that sends a ciphertext names, in its record, the delivery profile it runs
under, and lists the bytes it produced (PLAN 12.3). `experiments/check.py` reads those bytes under
that profile. Such a record has two members for it:
- `profiles`: each profile file the items name, with its id as the experiment computed it
  (keccak256 of the RFC 8785 encoding of its `profile` member; Rust in
  `wallet/src/produced.rs`, JavaScript in `railgun/src/profiles.js`);
- `produced`: every ERC-5564 announcement and ERC-6538 registry entry read back from the chain,
  of any scheme id; each Railgun output's CommitmentCiphertext as the profile's envelope; each
  receiver address, with the suite list a version 2 address commits to; and each payment no
  profile can describe, as a gap.

Each item carries `expect`, what the experiment meant the bytes to be: `valid` for what it sends,
and `invalid`, `skipped` or `outside` for what a test posts on purpose. The script checks each id
against the profile file at the commit, reads each item under its profile (the field lengths of the
envelope, the split between the event's fields, the address forms and the commitment), and passes
when every verdict equals its expectation.

Record `bench/results/2026-12-22-experiments-under-profiles.json`, at `372a2ab`, over these records
(each from a clean worktree at `4a307a8`, or at the fork's `937ed24` for the drill):

| Experiment | Record | Profiles | Items |
|---|---|---|---|
| the wallet's scenarios 1 to 8 | `2026-12-21-wallet-scenarios.json` | `wallet.json` | 10 announcements (one invalid, one skipped, both posted by scenario 4's attacker), 9 registry entries, 4 gaps (scenario 8) |
| the suites draft's behavior tests | `2026-12-21-erc-behaviour-tests.json` | `wallet.json` | 14 announcements (five invalid, test D's crafted ones), 13 registry entries, 4 meta-addresses delivered off chain (two invalid, from test F) |
| the end-to-end run | `2026-12-21-e2e.json` | `wallet.json`, `railgun.json`, `railgun-v1.json` | 3 announcements and 2 registry entries; from the Railgun legs, 6 envelopes and 6 addresses |
| the Railgun drill, on the devnode and on Hardhat | `2026-12-21-railgun-scenarios-{devnode,hardhat}.json` | `railgun.json`, `railgun-v1.json` | on each chain 21 envelopes (two invalid, from scenario 4's relayer) and 11 addresses (seven invalid, scenario 7's refused cases) |
| Railgun's transfer as today | `2026-12-21-railgun-baseline-{devnode,hardhat}.json` | `railgun-v1.json` | on each chain 6 envelopes and 2 addresses |
| the kohaku-rs drill | `2026-12-21-kem-swap-drill.json` | `experiments/profiles/kohaku-drill.json` | 200 announcements and 110 registry entries; the fixed-scheme baseline's 100 entries read as outside |

All 561 verdicts equal their expectations, and every id matches. Test D's crafted announcements
carry a 2-byte sealed note; the profile's sealed note is empty or at least 16 bytes,
ChaCha20-Poly1305's tag, so it reads them as invalid, as the test now expects. Where two experiments
differ, the record lists the members of their profiles that differ (`profile_differences`). The
wallet's profile and the drill's differ only in the suite table, the mandatory suites, the name, the
specification, and the text that says where the address and the notification live.

The kohaku-rs drill runs under a profile of its own, `experiments/profiles/kohaku-drill.json`: the
wallet's profile with suite `0xf3` (a secp256k1 Diffie-Hellman KEM, described in
`experiments/kems/secp256k1-dhkem-drill.json`) as default and X-Wing as backup. It sits outside
`descriptors/`, so neither the kit nor the draft's vectors read it, since `0xf3` is for local
chains only. The registry entries of the drill's fixed-scheme baseline, under the stand-in scheme
id `0x50514632`, read as outside the profile.

One delivery has no profile, and the record lists it as a gap: the Railgun drill's shield to
another user (Railgun's ShieldCiphertext has no room for a KEM ciphertext). Two more have a profile
with the `channel` delivery choice that no experiment names yet, and the record lists them apart:
wallet scenario 8 (`wallet-scenario8.json`), whose code still records its payments as gaps, and
the public scheme 5 drafts' memos (`schemeid5-channel.json`), which no experiment here sends
(`notes/descriptor-gaps.md`).

Where an experiment and its profile read the same bytes differently, the item carries a `note`.
`notes/descriptor-gaps.md` lists what these notes found in the profiles' text, and how the
profiles now read those bytes.

The script reads lengths, decodings and commitments. It does not decapsulate, so a valid envelope
is one that decodes, not one its receiver can open. Three items decode and the Railgun drill
refuses them, and their notes say so: the memo scenario 4's relayer alters, which the proof
binds; the baseline's probe of a memo altered after proving; and the version 2 address of
scenario 2, which today's engine refuses. Bytes an experiment never sends are not listed:
scenario 5's attacker bytes in the Railgun drill, and its 73-byte probe.

## What it does not show

- steps 1, 13 and 14, and step 12's read schedule, are declared: `check.py` checks that the
  evidence exists, not that it is right.
- the attacker of step 3 tries the derivations listed in the wallet adapter (each 32-byte window
  of the viewing keys, the tweak and the note, alone and plus the tweak) and, for Railgun, a proof
  with its own keys. A protocol whose spending key comes from the viewing side some other way can
  pass.
- timing is not measured here. Step 11's timing rests on `spec/kem`'s theorems for the wallet's
  programs and is open for FrodoKEM.
- no step checks how a protocol stores viewing keys. A stored viewing key, or the seed it is
  derived from, has to be authenticated and checked before use. Someone who can overwrite its
  stored bytes and sees whether the receiver still finds a payment recovers the key, and FIPS
  203's hash check covers only the encapsulation key and its hash inside an ML-KEM decapsulation
  key (`spec/kem/rust/README.md`, "The caller's rules").
- the adapters run on local chains. The mainnet monitor reads ERC-5564's announcer and ERC-6538's
  registry and counts by scheme id; it reads no protocol's own contracts.
- the descriptor format is a draft (`erc/erc-delivery-descriptor.md`), and its ids change with it.
- the mutants are proxies around the adapters. They show that each member's checks catch a fault
  of that member's kind, and say nothing of faults inside an adapter that the protocol does not
  expose.
- `experimental_ids` is declared: the draft keeps experimental ids out of a receiver's list on a
  public network, and the kit runs on local chains.
- `leanclaims.py` reads the axiom records; it does not build the Lean packages. A declaration is
  only as current as the latest record of its package.
