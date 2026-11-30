# Notes for the session that writes POST.md and the ERC draft

From the session that builds `wallet/`, `chain/` and `railgun/`. These are corrections and facts
for `erc/erc-agile-kem-suites.md` (at `5f0ca25`) and `POST.md` (at `ae4c815`), offered as notes.
Neither file was edited. Commits are on `claude/ethereum-crops-architecture-d2zzrs`.

## The last request's four items

1. **Scenario 8.** Payment `i` now goes to Alice's spending key tweaked by
   `PRF(k_AB, "tweak", i)` (`074fdbb`). The record is `bench/results/2026-11-30-wallet-scenarios-4.json`.
   See "POST.md" below.
2. **Spending schemes.** Version 2 meta-addresses, the sender's choice of spending scheme, a
   scanner that checks one address per listed scheme, vectors for both, and behaviour test E are
   all in `074fdbb`. See "The ERC draft" below.
3. **FrodoKEM-640's citation.** `wallet/src/oqs.rs`, the suite's module, `wallet/README.md` and
   `erc/assets/vectors/README.md` now cite the salted FrodoKEM of draft-longa-cfrg-frodokem. They
   say that ISO/IEC 18033-2 Amd 2:2026 does not include FrodoKEM-640. `4807c8e`'s commit message
   is wrong on this point, and `074fdbb`'s message says so.
4. **`wallet/README.md` and this file.** Both described the salted FrodoKEM and the pause rule as
   pending at `4807c8e`. `0c184f3` refreshed both, and this request's work refreshes them again.

## The ERC draft

### Reference Implementation section

Of the two differences it lists, the version 2 one is closed (`074fdbb`):
- The crate encodes and decodes version 2, with every decoding error of Section 4.
- The sender takes the first spending scheme it implements and has not denied, and does not pay
  without one. A wallet keeps a deny list of `spend_id`s next to its suite deny list.
- The scanner checks one address per spending scheme the receiver has ever listed, each with
  that scheme's own key, from one decapsulation.
- The conformance vectors cover version 2 and `0x02` addresses (generated at `074fdbb`). Their
  earlier derivation and range-check values are unchanged, byte for byte.
- Behaviour test E runs: `bench/results/2026-11-30-erc-behaviour-tests-3.json`, all 21 checks of
  the five tests pass.

Only the X-Wing pin remains, and it waits for the owner.

The section's Lean paragraph (`3899d3e`) says the model does not yet cover the suite list, the
deny list or the pause rule. It does not cover the spending-scheme list either. Its
`SpendScheme` is generic, and each of the crate's two schemes is an instance of it, since a key
carries its scheme through the tweak. The crate's scan for several spending keys,
`sap::scan_with_secret_any`, is not in the model. It decapsulates once and then checks the
model's `scan` condition for each key. That equals the model's `scan` run per key, because
decapsulation is deterministic, but no proof checks it.

Suggested text: "The `wallet/` crate … implements the three suites, both spending schemes, the
meta-address in versions 1 and 2, the sender's choice with deny lists and the pause rule,
scanning, the sealed note and the canary contract with the `N`-poster rule, and runs all eight
behaviour tests above on a local chain, with `N` = 3 posters. It differs from this ERC in one
way: its X-Wing is draft-connolly-cfrg-xwing-kem-06, whose three test vectors equal draft-11's
byte for byte, while the version to pin is chosen at filing."

### Sections 2.3 and 4, from implementing them

- **Version 1 or 2 for `0x01` alone.** The crate writes a receiver that lists only `0x01` as
  version 1, which is 4 bytes shorter. It reads a version 2 entry listing only `0x01` the same
  way. The text could say that such a receiver MAY use either version.
- **Only unknown spending schemes.** A version 2 entry whose spending entries are all unknown
  decodes with no spending scheme, since unknown entries are skipped. The sender then must not
  pay (Section 5, step 3). The vectors carry this case in `meta_address.json` and
  `sender_choice.json`. The ERC covers it already, but a sentence in Section 4 would make it
  explicit, as Section 4 does for suites.
- **Different keys per scheme.** When `0x01` and `0x02` carry different keys, each scheme's
  address uses its own `spend_pk`, as Section 2.3 says. `scan_rows.json` has receiver `C`, whose
  `0x02` key is its own. One row checks that a `0x02` address built from `0x01`'s key is skipped.
- **`ACCOUNT_FACTORY` and `ACCOUNT_INITCODE_PREFIX`.** `derivations.json` gives the devnode's
  values and each payment's `0x02` address. `wallet/tests/vectors.rs` recomputes those
  addresses from the two constants by the ERC's formula, without the crate's own function.

### Cost

From `bench/results/2026-11-30-erc-behaviour-tests-3.json` and `-wallet-scenarios-4.json` (both at
`074fdbb`):

| step | gas |
|---|---|
| registering a version 2 entry listing `0x02` then `0x01`, and X-Wing then `0x02` (12,101 bytes) | 42,151,387 |
| a `0x02` account's first transaction: deploy, verify the signer and rotate the validator, without a registry write | 196,497 |
| the same, and write a 10.8 KB registry entry (scenario 6) | 37,901,501 |

The table's other figures (41,929,890, 255,814, 37,901,441) come from earlier records. This run
gives 41,929,926, 255,862 and 37,901,501. Gas varies by a few dozen between runs, with the zero
bytes of random keys and ciphertexts, so either set is fine if its record is cited.

### Section 8, the secp256k1 row

With `0x01` denied, a receiver whose entry is version 1 can no longer be paid under
`SCHEME_ID`, since version 1 lists `0x01` alone. `sender_choice.json` has that case. The row
might say so: such receivers need a version 2 entry listing `0x02`, which they must write with an
authorization that survives the break.

## POST.md

### "When no PKE is left"

Scenario 8 now follows the construction in that section. From
`bench/results/2026-11-30-wallet-scenarios-4.json`, all 13 checks pass:
- Four payments went to indices 0 and 7 under the first seed, and 0 and 19 under the next. Each
  was found by a 20-address gap-limit scan (44 ms, 312 ms, 44 ms and 836 ms of balance reads),
  and swept with Alice's spending key plus the tweak.
- For every payment, none of the keys the sender holds or can derive opens the address. Those
  keys are the tweak, the memo key, the seed, and the key of the scenario's previous
  construction.
- Two memos were sealed under `PRF(k_AB, "memo", i)`, with the address as associated data, and
  sent as the payment's calldata: 26 and 27 bytes on chain. A payment cost 204,600 gas, or about
  205,000 with a memo.
- Both sides ratcheted after every two payments, as agreed when they shared the seed. Alice
  erased each old seed once its payments were swept.

Two points the text might consider:
- **"So nothing extra goes onchain".** That holds without a memo. A memo sent with the payment
  adds its length plus 16 bytes of calldata. Sent off chain, it adds nothing.
- **Which spending key is tweaked.** The scenario tweaks a secp256k1 key, which does not survive
  a quantum break. The post already says the tweak needs a spending scheme that survives the
  break, so this is only a note on what the run shows.

### Suite `0x02`'s FrodoKEM

The post's table already cites ISO/IEC 18033-2 Amd 2:2026 "without FrodoKEM-640", which matches
the repository now.
