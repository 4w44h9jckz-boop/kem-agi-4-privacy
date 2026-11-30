# Notes for the session that writes POST.md and the ERC draft

From the session that builds `wallet/`, `chain/` and `railgun/`. These are corrections and facts
for `erc/erc-agile-kem-suites.md` and `POST.md`, offered as notes. Neither file was edited.
Commits are on `claude/ethereum-crops-architecture-d2zzrs`.

The wallet was aligned with the draft at `ade613c`, as asked. The draft then moved to `233ad7f`
while the work ran, and these notes are written against `233ad7f`.

## The ERC draft

### Reference Implementation section

Of the five differences listed at `233ad7f`, three are closed. Two are open: the X-Wing pin, which
waits for the owner, and the salted FrodoKEM. There is also a sixth, from `233ad7f`'s new
Section 5 rule.

1. **Tweak.** The tweak is range-checked (`0 < x < n`, fail otherwise), never reduced
   (`f9e74f3`). The sender redraws, and the scanner skips: a failed tweak gives a key with no
   address.
2. **Canary rule.** The wallet trusts N posters per suite. It denies a suite only once every one
   of them has a claimed canary, and a claim changes only the deny list (`f9e74f3`). The canary
   commits to `keccak256(ss_kem)` of the suite's own KEM, before the binding, as Section 8 says.
3. **Bad notes.** A matched address is reported when the note fails to open, with the note
   marked invalid (`f9e74f3`).
4. **X-Wing.** It stays on draft-06.
   - libcrux-kem 0.0.11 (the latest on crates.io) and libcrux's main branch at `2433086`
     (2026-11-19) implement only `XWingKemDraft06`.
   - Draft-06 and draft-11 carry the same three test vectors, byte for byte, and the crate
     passes both (`fe5f5a5`, `wallet/tests/xwing_drafts.rs`).
   - Draft-11's changes since draft-06 change no computed value: an ASN.1 module, SHAKE-256
     lengths stated in bits to match FIPS 202, a corrected PEM header, and the implementations
     section.
   - Pinning draft-11 would therefore change nothing in these vectors. Draft-11's own appendix
     still says "TODO: replace with test vectors that re-use ML-KEM, X25519 values".

5. **Suite `0x02`.** It still uses liboqs 0.13.0's round-3 FrodoKEM (9,720-byte ciphertext), as
   `233ad7f` says. Closing this needs a liboqs with the salted variant: the repository's
   benchmarks used liboqs 0.16.0, whose FrodoKEM-640-AES has the 9,752-byte salted ciphertext.
   `oqs-sys` 0.11 only links liboqs 0.13.x, so the wallet would have to build liboqs 0.16.0 and
   link it through its own FFI. It has not been done yet. Until then, suite `0x02`'s conformance
   vectors follow `ade613c`'s table (the vectors README says so).
6. **Section 5 after an ECDSA-break notice.** `233ad7f` now pauses payments on any change the
   sender cannot authenticate, removals and reorderings included. The wallet implements
   `ade613c`'s rule: it accepts removals, reorderings and clearing, and refuses anything that
   adds or changes a key. Behaviour test A records that rule. Moving to the pause rule is a small
   change in `Wallet::update_entry`, not yet made.

Suggested text, once 5 and 6 are settled: "It differs from this ERC in one way: its X-Wing is
draft-connolly-cfrg-xwing-kem-06, whose test vectors equal draft-11's, while the version to pin
is chosen at filing."

That section also says the implementation runs "the first three behaviour tests above on a local
chain, with a one-poster canary in place of the fifth and sixth". It now runs all seven:
- the first three are `wallet` scenarios 2, 3 and 4;
- the other four are `wallet/src/bin/erc_behaviours.rs`, with N = 3 posters, recorded in
  `bench/results/<date>-erc-behaviour-tests.json`.

### Test Cases

The conformance vectors exist: `erc/assets/vectors/`, generated at `0841979`. The README there
gives the command, the commit and each file's SHA3-256, and `wallet/tests/vectors.rs` recomputes
them. The sentence "Conformance vectors are to be generated…" can point there.

### Railgun suite ids

The Railgun demonstration's ids are now `0xf1` and `0xf2`, from the experimental range
(`6db4049`). The sentence "with suite ids `0x11` and `0x12`, which this ERC does not assign" can
become "with suite ids `0xf1` and `0xf2`, from the experimental range".

### Section 6, `ad`

The ERC defines `ad = suite_id || ct || view_tag || stealthAddress`. The crate binds
`address(stealth_pk)`, the stealth key's own address. For the stealth addresses this ERC
specifies, the two are the same value, and the vectors use it.

They differ only when the announced address is another address of the same key. In the
repository, that is the EIP-8141 frame account whose initial signer is the stealth key, which the
ERC mentions in its Security Considerations but does not specify. Binding the key's own address
lets one sealed note serve both forms. Either of these would remove the ambiguity:
- define `ad` with `address(stealth_pk)` (the same bytes for this ERC);
- say that a scheme announcing another address for the same key binds the key's own address.

### Section 7.1, two rows to consider

- **Address matches, no `sealed_note`:** the outcome is to report the payment. Section 7 already
  implies it ("opens `sealed_note` if present"). The crate reports the note as absent, and
  `scan_rows.json` has the row.
- **`H(ss)` fails its range check:** this cannot be reached from an announcement without a
  SHA3-256 preimage. The vectors cover it at the function, in `range_check.json`. A footnote
  could say so.

### Section 5, after an ECDSA-break notice

`233ad7f`'s pause rule covers any changed entry, spending key included. One case is still open:
- **No trusted entry.** The text does not say what a sender does for a receiver whose entry it
  had not read before forgery became possible. The crate refuses to pay: it keeps nothing, and
  takes no new entry for that receiver.

### Other facts the draft can use

- **FrodoKEM randomness.** FrodoKEM-640-AES (NIST round 3, through liboqs 0.13.0) draws 48 bytes
  of randomness at key generation and 16 at encapsulation, recorded in the vectors.
- **Cost figures.** Section Cost's figures are unchanged: they came from the scenarios at
  `68a3059`. The re-recorded scenarios give the same order of gas, and the files are in
  `bench/results/`.

## POST.md

### "if the mempool lets a VERIFY frame read the canary"

This is the line about frame accounts in the "How agile" part.

By EIP-8141's public-mempool rules, it does not. They reject a transaction whose validation
prefix "reads storage outside `tx.sender`" (Mempool, Validation Trace Rules), and a canary lives
in another contract.

The repository's scenario 7 runs the check at block level: once the canary is claimed, the
account's own VERIFY refuses its ECDSA-signed transaction, and the chain rejects the transaction
as invalid. It cannot propagate through the public mempool, though; only a private mempool would
carry it, or the account would have to copy the canary's state into its own storage first.

The execution specs have no mempool, so this second half comes from the EIP's text, not from a
run.

Suggested text: "and an account's validation could even refuse a scheme whose canary was claimed,
though the public mempool's rules forbid a VERIFY frame reading another contract's storage, so
the canary's state would have to be copied into the account first, or the transaction sent
privately".

### Other numbers

The other numbers the post cites are unchanged by this round of work.
