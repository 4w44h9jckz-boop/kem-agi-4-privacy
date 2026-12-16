# bench/hidden-suite: the cost of hiding the suite id

PLAN 10.3 is a measurement. Today's envelope (`erc/erc-agile-kem-suites.md`, Section 6) starts
with a 1-byte suite id, and the ciphertext's length shows the suite as well: 1,120 bytes for
X-Wing, 1,568 for ML-KEM-1024. This crate drops the id, pads the ciphertext to the longest one,
and scans by trying each suite the receiver lists. It depends on the wallet crate by path and
leaves `wallet/src` unchanged.

## The hidden form

```text
field    = ct || pad      len(field) = 1,568, the longest ciphertext of the suites the wallet knows
envelope = field || view_tag || sealed_note
ss       = SHA3-256("pqsap/kdf/v1" || suite_id || SHA3-256(view_pk) || u32be(len(field)) || field || ss_kem)
ad       = suite_id || field || view_tag || bind
```

- The padded length comes from the suite table. Padding to the longest suite in the receiver's
  own list would show the list.
- The pad is SHAKE256 of the sender's seed under the label `hidden/pad`, apart from the KEM's
  coins.
- The KDF binds the whole field, so a changed padding byte gives an unrelated `ss`, as a changed
  ciphertext byte does today. With no padding, the sender gives the wallet's own envelope, less
  the id, byte for byte.
- The suite id stays in `ss` and `ad`. Both sides know it; the envelope does not carry it.
- A scanner tries each viewing key it holds, in the order it holds them. For each, it
  decapsulates the prefix of the field that is the key's suite's ciphertext, derives `ss` with
  that suite's id, and checks the view tag, then the stealth address, then the note, as
  `Wallet::scan` does.

`src/lib.rs` holds the sender and the scanner, built from the wallet's suites, `kem::bind`,
`spend::Kdf`, `note_key` and `NoteAead`. Its tests check the no-padding case against the wallet's
`send_under`, that payments to receivers listing one suite or both are found by their receiver
alone, and that a changed byte of the padding or of the ciphertext stops the scan.

## What the run measures

`src/main.rs`, with arguments `[envelopes] [rounds] [per-kind]`:

1. the no-padding case against the wallet's sender, on 200 seeds per suite
2. checks: payments to four receivers, listing X-Wing and ML-KEM-1024, ML-KEM-1024 and X-Wing,
   X-Wing alone, and ML-KEM-1024 alone, each under a suite drawn from the receiver's list. Every
   receiver scans every envelope in both forms, today's by `Wallet::scan`. Each payment must be
   found by its receiver alone, under its suite, with its note. In the hidden form every key a
   receiver holds is tried on every envelope, and each trial is counted by whether the envelope is
   the receiver's and whether the key's suite is the envelope's: view tag passes, notes the AEAD
   opens (tried on every trial, with the announced address as `bind`), and stealth address
   matches after a view tag pass
3. timing, per entry, for one receiver listing X-Wing, ML-KEM-1024, or both: today's envelope by
   `Wallet::scan`, the hidden form, and today's envelope through the hidden form's code
   (`Scanner::scan_visible`) as a control. Entries are timed one at a time, `per-kind` of each
   kind per round, with the configurations in a rotating order
4. beyond the plan: two tests an observer can run on a padded field to tell the suites apart

## Run

```bash
cd bench/hidden-suite && cargo test --release
cd bench/hidden-suite && cargo run --release -- 20000 25 64   # bench/results/<date>-hidden-suite.json
```

The build needs what the wallet's build needs (Jazzline's `jkem.s` and liboqs; see
`wallet/README.md`). `CARGO_TARGET_DIR=../../wallet/target` reuses the wallet's compiled
dependencies. Keys are random and are not recorded.
