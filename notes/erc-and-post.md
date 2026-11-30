# Notes for the session that writes POST.md and the ERC draft

From the session that builds `wallet/`, `chain/` and `railgun/`. These are corrections and facts
for `erc/erc-agile-kem-suites.md` (at `233ad7f`) and `POST.md`, offered as notes. Neither file was
edited. Commits are on `claude/ethereum-crops-architecture-d2zzrs`.

## The ERC draft

### Reference Implementation section

Of the five differences it lists, four are closed. Only the X-Wing pin remains, and it waits for
the owner.

1. **Tweak.** The tweak is range-checked (`0 < x < n`, fail otherwise), never reduced
   (`f9e74f3`). The sender redraws, and the scanner skips: a failed tweak gives a key with no
   address.
2. **X-Wing.** It stays on draft-06.
   - libcrux-kem 0.0.11 (the latest on crates.io) and libcrux's main branch at `2433086`
     (2026-11-19) implement only `XWingKemDraft06`.
   - Draft-06 and draft-11 carry the same three test vectors, byte for byte, and the crate passes
     both (`fe5f5a5`, `wallet/tests/xwing_drafts.rs`).
   - Draft-11's changes since draft-06 change no computed value: an ASN.1 module, SHAKE-256
     lengths stated in bits to match FIPS 202, a corrected PEM header, and the implementations
     section.
   - Pinning draft-11 would therefore change nothing in the vectors. Draft-11's own appendix
     still says "TODO: replace with test vectors that re-use ML-KEM, X25519 values".
3. **Canary rule.** The wallet trusts N posters per suite. It denies a suite only once every one
   of them has a claimed canary, and a claim changes only the deny list (`f9e74f3`). The canary
   commits to `keccak256(ss_kem)` of the suite's own KEM, before the binding, as Section 8 says.
4. **Bad notes.** A matched address is reported when the note fails to open, with the note
   marked invalid (`f9e74f3`).
5. **Suite `0x02`.** It uses the salted FrodoKEM-640-AES (ISO/IEC 18033-2 Amd 2, 9,752-byte
   ciphertext, 10,840 for the hybrid) from liboqs 0.16.0 at `5a1a854`, the build the
   repository's benchmarks used (`4807c8e`). `oqs-sys` linked only liboqs 0.13.0 (round-3), so
   the wallet now builds liboqs by commit and links it through its own FFI.

The Section 5 rule of `233ad7f` is implemented too (`4807c8e`): after a signature-break notice,
any change the sender cannot authenticate, removals and reorderings included, pauses payments to
that receiver, and they resume when the registry shows the trusted entry again.

Suggested text: "It differs from this ERC in one way: its X-Wing is
draft-connolly-cfrg-xwing-kem-06, whose test vectors equal draft-11's, while the version to pin
is chosen at filing."

The section also says the implementation runs "the first three behaviour tests above on a local
chain, with a one-poster canary in place of the fifth and sixth". It now runs all seven:
- the first three are `wallet` scenarios 2, 3 and 4;
- the other four are `wallet/src/bin/erc_behaviours.rs`, with N = 3 posters and test A on the
  pause rule, recorded in `bench/results/2026-11-30-erc-behaviour-tests-2.json`.

### Test Cases

The conformance vectors exist: `erc/assets/vectors/`, generated at `4807c8e` with the salted
FrodoKEM. The README there gives the command, the commit and each file's SHA3-256, and
`wallet/tests/vectors.rs` recomputes them. The sentence "Conformance vectors are to be
generated…" can point there.

### Cost

The table can carry the salted figure beside the round-3 one, from
`bench/results/2026-11-30-wallet-scenarios-3.json` (at `3dd2072`):

| step | round-3 FrodoKEM | salted FrodoKEM |
|---|---|---|
| paying under `0x02` | 729,864 gas, 10,831-byte envelope | 731,912 gas, 10,863-byte envelope |

The envelopes there carry a 7-byte note. With a 52-byte note, suite `0x02`'s envelope is 10,910
bytes (`wallet-suites-4.json`). Registering and paying under `0x01` are unchanged.

### Railgun

Its suite ids are now `0xf1` and `0xf2`, from the experimental range (`6db4049`). The sentence
"with suite ids `0x11` and `0x12`, which this ERC does not assign" can become "with suite ids
`0xf1` and `0xf2`, from the experimental range".

`railgun/` never re-sends a payment under another suite: its switch step and scenarios make new
payments with new notes, so the rule on re-sent payments in Security Considerations does not
arise there. `railgun/README.md` says so.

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

### Section 5, one case still open

The text does not say what a sender does for a receiver whose entry it had not read before
forgery became possible. The crate pauses: it has no trusted entry, so it takes none and does not
pay.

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

### Suite `0x02`'s FrodoKEM

If the post cites the wallet's suite `0x02` sizes, the salted ones are a 10,840-byte hybrid
ciphertext and a 10,910-byte envelope with a 52-byte note. The benchmarks' FrodoKEM-640-AES row
(liboqs 0.16.0) was already the salted variant.
