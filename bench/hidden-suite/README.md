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

- the padded length comes from the suite table. Padding to the longest suite in the receiver's
  own list would show the list
- the pad is SHAKE256 of the sender's seed under the label `hidden/pad`, apart from the KEM's
  coins
- the KDF binds the whole field, so a changed padding byte gives an unrelated `ss`, as a changed
  ciphertext byte does today. With no padding, the sender gives the wallet's own envelope, less
  the id, byte for byte
- the suite id stays in `ss` and `ad`. Both sides know it; the envelope does not carry it
- a scanner tries each viewing key it holds, in the order it holds them. For each, it
  decapsulates the prefix of the field that is the key's suite's ciphertext, derives `ss` with
  that suite's id, and checks the view tag, then the stealth address, then the note, as
  `Wallet::scan` does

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

## Results

`bench/results/2026-12-23-hidden-suite.json`, at `4e71682`, with a 52-byte note, on one thread of
a shared 4-CPU 2.10 GHz Xeon whose load average was about 1.3 during the timing (2.4 at the start
of the run).

Bytes per entry: today 1,190 under X-Wing and 1,638 under ML-KEM-1024, 1,414 on average over a
stream half under each suite; the hidden form 1,637 under either.

Scan time per entry not the receiver's, over a stream half under each suite: the median over 25
rounds of 64 entries of each kind, with the lowest and highest round in brackets. `Wallet::scan`
decapsulates on viewing keys it prepared once (PLAN 16.4). The hidden form's scanner here
decapsulates on the encoded key each time, and so does its control, today's envelope through the
hidden form's code.

| Suites listed | Today, `Wallet::scan` | Today, the hidden form's code | Hidden form |
|---|---:|---:|---:|
| X-Wing | 112 us (111 to 237) | 263 us (261 to 357) | 476 us (466 to 522) |
| ML-KEM-1024 | 94 us (93 to 108) | 204 us (200 to 209) | 348 us (345 to 379) |
| both | 149 us (147 to 196) | 412 us (405 to 490) | 773 us (755 to 814) |

Today the wallet skips an entry under a suite it does not list in about 56 us (it computes the
spending key's point before it looks for a viewing key). The hidden form decapsulates every entry
under every suite listed. Through the same code, on the same encoded keys, the hidden form took 1.7
to 1.9 times as long as today's envelope, and that ratio is the cost of the form. The rest of the
gap to `Wallet::scan` comes from its prepared keys, which the hidden form's scanner here does not
use. On its own entries the receiver listing both took 597 us under X-Wing and 885 us under
ML-KEM-1024, which it tries second.

The first run, at `0afc608` (`2026-12-16-hidden-suite.json`), on a machine whose load average from
other jobs was about 2.5, gave 437, 208 and 584 us today against 825, 355 and 1,147 us in the
hidden form. `Wallet::scan` then decapsulated on the encoded key too, and today's envelope through
the hidden form's code took 428, 200 and 581 us, so the difference came from the form. Its 20,000
payments (9,948 under X-Wing, 10,052 under ML-KEM-1024) passed the same checks, and the two tests
below classified 10,025 of its ML-KEM-1024 fields and 179 of its X-Wing fields as ML-KEM-1024.

A second run at `13ffd48` on an otherwise idle machine (`2026-12-16-hidden-suite-2.json`) gave
427, 202 and 594 us today against 812, 353 and 1,109 us in the hidden form. Of its 20,000
payments (10,170 under X-Wing, 9,830 under ML-KEM-1024) each was found by its receiver under its
suite with its note, none was missed or misread, and no wrong-suite or wrong-receiver trial opened
a note.

A third run at `24934bc`, after PLAN 16.1 and 16.2 changed `kem-ct`
(`2026-12-22-hidden-suite.json`), gave 422, 189 and 558 us today against 785, 320 and 1,099 us in
the hidden form, and 414, 187 and 557 us for today's envelope through the hidden form's code. Its
20,000 payments (9,899 under X-Wing, 10,101 under ML-KEM-1024) passed the same checks.

Checks on 20,000 payments, 10,016 under X-Wing and 9,984 under ML-KEM-1024: in both forms each
payment was found by its receiver, under its suite, with its note. None was missed, found under
another suite, or found by another receiver. With no padding the sender gave the wallet's
envelope in all 400 cases. Trials in the hidden form:

| Key tried | Trials | View tag passes | Expected by chance | Notes opened | Addresses matched |
|---|---:|---:|---:|---:|---:|
| the receiver's envelope, the other suite's key | 9,935 | 33 | 38.8 | 0 | 0 |
| another receiver's envelope, the other suite | 50,065 | 209 | 195.6 | 0 | 0 |
| another receiver's envelope, the same suite | 40,000 | 167 | 156.3 | 0 | 0 |

The wrong suite passed the view tag at the rate of chance (z-scores -0.93, 0.96 and 0.86) and
opened no note.

Beyond the plan, the padded field still shows its suite. X-Wing's ciphertext ends with an X25519
u-coordinate, whose top bit is 0: byte 1,119's top bit was set in none of the 10,016 X-Wing fields
and in 5,013 of the 9,984 ML-KEM-1024 fields. In bytes 1,120 to 1,407, X-Wing's random padding
and part of ML-KEM-1024's compressed `c1`, the 11-bit groups of ML-KEM-1024 take the values with
two preimages under Compress_11 more often: 0.769 of groups against 0.625. The two tests together
classified 9,945 of the ML-KEM-1024 fields as ML-KEM-1024, and 151 of the X-Wing fields. Thus
dropping the id and padding with random bytes does not hide which of these two suites a payment
uses. Hiding it would also need the two ciphertexts to look alike as bytes, e.g. with each
encoded as uniform bytes, and neither suite encodes its ciphertext that way.
