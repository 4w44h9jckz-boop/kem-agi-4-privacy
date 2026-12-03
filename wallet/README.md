# wallet: KEM swaps in a stealth-address wallet

A Rust crate that mirrors `spec/lean/PQSAP.lean`: a `Kem` trait, the stealth address protocol
(SAP) written once over it, a suite registry, and the envelope
`suite_id || kem_ciphertext || view_tag || sealed_note`. It also covers PLAN.md section 4's
scenarios on a local chain with ERC-5564's announcer, ERC-6538's registry and EIP-8141 frame
transactions. It is the reference implementation of `erc/erc-agile-kem-suites.md`, following the
draft at `1fd883a` (see "Following the ERC draft" below).

## How it mirrors the specification

| Specification (`spec/lean/PQSAP.lean`) | Crate |
|---|---|
| `KEM`, `KEM.Correct` | `kem::Kem`, `kem::correct_at` |
| `hybrid`, `hybrid_correct` | `kem::Hybrid<K1, K2, C>` |
| `SpendScheme`, `Derive` | `sap::SpendScheme`, `sap::Derive` |
| `MetaAddress`, `Announcement`, `send`, `scan`, `stealthKey`, `metaOf` | the same names in `sap.rs`, generic in `K`, `S`, `D`; `scan_with_secret_any` is `scan` for several spending keys that share a viewing key |
| `AEAD`, `NoteCiphertext`, `poolSend`, `poolReceive` | `sap::Aead`, `sap::NoteCiphertext`, `sap::pool_send`, `sap::pool_receive` |
| `Agile`, `Envelope`, `agileSend` | `suite::DynSuite` (implemented once for every suite), `suite::Envelope`, `suites::SUITES` |
| the toy suites and `#eval` lines | `toy.rs`, compared with `spec/lean/Trace.lean` |

In the specification, per-suite types keep one suite's ciphertext from being decapsulated
under another's key. On bytes, the KDF binding does that job. `kem::Bound<K, ID>` hashes `K`'s
shared secret with the suite id, the receiver's public key (by digest) and the ciphertext. It is
itself a `Kem`, correct whenever `K` is, so the SAP and its checked proof apply to it unchanged.
The tweak, the view tag and the note key are three separate hashes of that bound secret
(`spend::Kdf`), so the view tag reveals nothing about the tweak.

The spend scheme is ERC-5564 scheme 1 over secp256k1, under one of the ERC's two spending
schemes (Section 10.2). Under `0x01` a stealth key receives at its own address. Under `0x02` it
receives at the EIP-8141 frame account whose initial signer it is
(`spend::frame_account_address`). A key carries its scheme through the tweak (`spend::EthPub`),
so the SAP code is the same for both.

## Suites

| Id | Suite | Implementation | Envelope bytes, 52-byte note |
|---|---|---|---|
| `0x01` | X-Wing (X25519 + ML-KEM-768, draft-06) | libcrux-kem 0.0.11 over libcrux-ml-kem 0.0.12 (formally verified ML-KEM) | 1,190 |
| `0x03` | ML-KEM-1024 (added in scenario 3) | libcrux-ml-kem 0.0.12 | 1,638 |
| `0x02`, only with the `candidate` feature | the ERC's candidate (Section 2.1): ML-KEM-768 + FrodoKEM-640-AES (salted), combined by the specification's `hybrid` | libcrux-ml-kem 0.0.12; FrodoKEM from liboqs 0.16.0 at `5a1a854` | 10,910 |

The ERC's suites, since `c43bf11`, are `0x01` and `0x03`. Its section 2.2 admits a KEM only with
published proofs of IND-CCA and ANO-CCA. The salted FrodoKEM has no anonymity proof, so the hybrid
is a candidate, and `0x02` is held for it, not assigned.
- In a default build, the registry lists `0x01` and `0x03`. The decoder skips an entry listing
  `0x02` as an unknown suite, whatever its key's length, and the sender pays under the next
  suite, as the ERC's sections 2 and 4 say at `0bccfa2`. From `ced7eea` to `8a02e89` it rejected
  such a meta-address as reserved, following `c43bf11`.
- The candidate's module is kept: `kemtool` and Railgun's experimental `0xf2` use its FrodoKEM.
  Built with `--features candidate`, the wallet adds it to the registry under `0x02`, for
  experiments on local chains only.
- Built with `--features drill`, the wallet adds `0xf3`, a Diffie-Hellman KEM over secp256k1
  in the experimental range, for the
  [KEM swap drill](https://github.com/4w44h9jckz-boop/kohaku-rs/tree/experiment/kem-swap-drill/crates/kem-swap-drill)
  in kohaku-rs: local chains only. Commit `bee85d7` adds it, and is what the drill counts as
  the cost of adding a suite.

FrodoKEM-640-AES is the salted FrodoKEM of draft-longa-cfrg-frodokem, with a 9,752-byte
ciphertext. ISO/IEC 18033-2 Amd 2:2026 standardizes FrodoKEM but not its 640 parameter set. It
comes from liboqs 0.16.0 at `5a1a854`, the build the repository's benchmarks used:
- `scripts/fetch-liboqs.sh` fetches it by commit, outside the repository;
- `build.rs` builds FrodoKEM-640-AES alone with CMake and links it statically, taking the lengths
  from liboqs's own header;
- `oqs.rs` is a minimal FFI.

liboqs draws its own randomness. A `randombytes` callback feeds it SHAKE256 of explicit coins,
which makes FrodoKEM a function of its coins, as the specification's KEMs are; FrodoKEM has no
deterministic entry points.

Until `4807c8e` the crate used liboqs 0.13.0 through `oqs-sys`. That FrodoKEM was the unsalted
round-3 design, with a 9,720-byte ciphertext, which liboqs now offers only as eFrodoKEM: it needs
a fresh key pair after a small number of executions, which a registered key paid by strangers
cannot keep to. Results from then are kept, labelled round-3.

## Following the ERC draft

The crate follows `erc/erc-agile-kem-suites.md` as of `1fd883a`. At `362d162` the draft split
into a core for any privacy protocol (Sections 1 to 9) and an ERC-5564 profile (Section 10),
moving text without changing what the crate implements; the section numbers below are the new
ones. The conformance vectors keep the old numbers in their headers.

- **Section 2, suites.** `0x01` X-Wing and `0x03` ML-KEM-1024, with `0x02` held for the
  candidate and skipped as unknown (above); only `0x00` and `0xff` are reserved. Until `ced7eea`
  the crate listed the candidate as suite `0x02`, and until `8a02e89` it rejected `0x02` as
  reserved.
- **Section 10.2, spending schemes.** `0x01` pays `address(stealth_pk)`, and `0x02` pays the frame
  account whose initial signer that address is: CREATE2 from the devnode's factory at
  `0x…8141f0` with the init code of `contracts/FrameAccountProxy.yul` (`spend::one_time_address`).
  Both use the same tweak. The sealed note binds `address(stealth_pk)` under both.

- **Section 10.4, the tweak.** `H(ss)` is `u256be(SHA3-256("pqsap/tweak/v1" || ss))` if it is
  strictly between 0 and `n`, and a failure otherwise; it is never reduced mod `n`
  (`spend::tweak_from_base`). The spend scheme's tweak is an `Option`. A failed tweak gives a key
  with no address, which matches no announcement, so the scanner skips it; the sender draws fresh
  randomness. The generic SAP code is unchanged.
- **Sections 4 and 10.5, the suite list and the meta-address.** Version 1 lists one spending key, for `0x01`. Version 2 lists
  spending schemes, each with its key, then the suites. A receiver listing `0x01` alone is
  written as version 1, which means the same. `MetaAddress::decode` rejects:
  - a version other than 1 or 2, and an invalid or uncompressed spending key;
  - in version 2, a `spend_count` of 0, reserved (`0x00`, `0xff`) or duplicate spending scheme
    ids, and a known scheme's `spend_pk` of the wrong length or not on the curve;
  - an entry count of 0, reserved or duplicate suite ids, a known suite's `view_pk` of the wrong
    length, and trailing bytes.

  It skips suite ids and spending scheme ids it does not know.

  Version 3 is a 31-byte commitment, `0x03 || SHA3-256("pqsap/meta/v1" || meta)[0..30]`
  (`wallet::commitment`, `Receiver::commitment`). `Entry::decode` reads a registry entry as a
  meta-address or a commitment. It rejects a version 3 value of any other length
  (`CommitmentLength`), and `MetaAddress::decode` rejects a meta that is itself version 3
  (`IsCommitment`).
- **Section 4.1, keys off chain.** `Wallet::deliver` takes a meta delivered off chain, as bytes or
  as `st:<shortName>:0x<hex>` (`parse_st`, `to_st`), and keeps it only if its commitment equals the
  trusted entry. `Wallet::entry` pays from it only while it still matches, so once the registered
  commitment changes, a meta that matches the old one is not used. The pause rule of section 5
  runs on the entry's bytes, so it applies to a commitment unchanged.
- **Sections 5 and 10.5, the sender's choice.** The sender takes the first listed suite that it knows, has
  not denied, and whose key passes the suite's check (FIPS 203's encapsulation key check for
  ML-KEM). It takes the first listed spending scheme that it implements and has not denied
  (`Wallet::choose_spend`, `deny_spend`). With neither, it does not pay.
- **Section 5, after a signature-break notice.** The sender keeps the receiver's last trusted
  entry.
  - Any change to the entry it cannot authenticate, removals and reorderings included, pauses
    payments to that receiver (`Wallet::update_entry`, `EntryUpdate::Paused`). A forged removal
    could otherwise single the receiver out by the suite it forces.
  - Payments resume when the registry shows the trusted entry again, and a change whose
    registrant's authorization survives the break is taken.
  - With no entry trusted before the notice, the sender does not pay.
  - The crate followed `ade613c`'s earlier rule, which accepted removals, until `4807c8e`.
- **Sections 7 and 10.7, scanning.** After the view tag, the scanner compares one address per spending
  scheme the receiver has ever listed, each with that scheme's key, from one decapsulation
  (`DynSuite::scan_under`). A matched address is reported whatever the note says. The note is
  `Opened`, `Absent` or `Invalid` (`suite::Note`), and `Payment::spend` says which scheme was
  paid.
- **Section 8, deny lists.** A wallet keeps one deny list of suites and one of spending schemes.
- **Section 8, canaries.**
  - A wallet trusts N posters per suite, and denies the suite only once every one of them has a
    claimed canary. A claim changes nothing but the deny list (`Wallet::observe_canary_claim`).
  - A canary posts `keccak256(ss_kem)` of the suite's own KEM. `demo::post_canary` zeroizes its
    decapsulation key, encapsulation randomness and `ss_kem`.
  - Scenario 5 and the end-to-end run trust one poster that keeps its key, as their stand-in for
    a break.
- **Section 9, a flagged implementation.** Announcements under the suite are kept without being
  decapsulated, and scanned once a fixed implementation ships (`Wallet::flag_implementation`,
  `scan_or_keep`, `implementation_fixed`).
- **X-Wing.** It stays on draft-connolly-cfrg-xwing-kem-06.
  - libcrux has no later draft: libcrux-kem 0.0.11, and libcrux's main branch at `2433086`.
  - Draft-06 and draft-11 carry the same three test vectors, and the crate passes both
    (`tests/xwing_drafts.rs`, with the vectors extracted by `scripts/xwing_draft_vectors.py`).

The conformance vectors are in `erc/assets/vectors/` (`cargo run --release --bin vectors`, at
`1f12ffc`), and `tests/vectors.rs` recomputes them.

**What still differs from the draft.** Only the X-Wing version, which waits for the owner to pin
one. The crate's draft-06 implementation passes draft-11's vectors, which are the same.

## Run

```bash
chain/setup.sh
```

```bash
SOLC=/path/to/solc-0.8.30 wallet/contracts/build.sh
```

```bash
cd wallet && cargo test --release
```

```bash
cd wallet && cargo run --release --bin measure
```

```bash
cd wallet && cargo run --release --bin scenarios
```

```bash
cd wallet && cargo run --release --bin erc_behaviours
```

```bash
cd wallet && cargo run --release --bin vectors
```

```bash
python3 wallet/scripts/differential.py /root/.elan/bin/lake
```

`chain/setup.sh` installs the execution specs into a venv, and `contracts/build.sh` is needed
only if the contracts change; `contracts/build/` is committed. `measure` writes
`bench/results/<date>-wallet-suites.json`. `scenarios` writes
`bench/results/<date>-wallet-scenarios.json`: it starts a fresh `chain/devnode.py` per scenario,
and any scenario numbers given as arguments run alone. `erc_behaviours` runs the ERC's five
remaining behaviour tests, and a sixth for keys off chain, and writes `bench/results/<date>-erc-behaviour-tests.json`. `vectors`
writes `erc/assets/vectors/`. `differential.py` reruns Lean's trace and compares. Every command
builds the default registry; `--features candidate` adds the candidate, for local experiments,
and its records are not the ERC's.

Keys come from `PQSAP_RUN_SEED` (64 hex digits) or are random. They are never printed or
recorded.

## Results

All numbers come from files in `bench/results/`, each recorded with a clean worktree on one
shared 2.1 GHz Xeon:
- `2026-11-30-wallet-scenarios-5.json`, `2026-11-30-erc-behaviour-tests-4.json`,
  `2026-11-30-wallet-suites-6.json` and `2026-11-30-e2e-4.json`, at `ced7eea`, with the ERC's
  suites `0x01` and `0x03`;
- `2026-11-30-erc-behaviour-tests-5.json`, at `1f12ffc`, with test F for keys off chain;
- `2026-12-01-e2e.json`, at `4decb07`, with Railgun's suite list checked against its commitment;
- `2026-11-30-differential-trace.json`.

Earlier records are kept, each for its own commit:
- `wallet-scenarios-4.json`, `erc-behaviour-tests-3.json` and `wallet-suites-5.json` (at
  `074fdbb`) and `e2e-3.json` (at `3e5a4da`) list the candidate as suite `0x02`, the receivers'
  second suite;
- `wallet-scenarios-3.json`, `erc-behaviour-tests-2.json` (at `3dd2072`) and `wallet-suites-4.json`
  (at `02e43b0`) are for `233ad7f`'s draft, before spending schemes and with scenario 8's
  previous construction;
- `wallet-scenarios-2.json`, `wallet-suites-3.json`, `e2e-2.json` and `erc-behaviour-tests.json`
  (at `6db4049` and `82aee85`) are for `ade613c`'s draft, with the round-3 FrodoKEM and the
  removals rule;
- `wallet-suites.json` and `-2`, `wallet-scenarios.json` and `e2e.json` are for the code before
  the ERC alignment, also round-3.

**The specification's one hypothesis.** For each suite's KEM, decapsulating an honest
encapsulation returned the encapsulated secret on all 10⁴ random cases: 0 failures for each
suite, and for the candidate in `wallet-suites-5.json`. That is evidence, not a proof. ML-KEM and FrodoKEM have small decryption
failure probabilities, which the specification's perfect-correctness model leaves out.

**Differential trace.** The specification's toy suites, run through the crate's generic SAP and
pool code on 364 fixed inputs, print exactly what Lean's `#eval` prints for the same inputs
(`tests/differential.rs`, and live in `scripts/differential.py`).

**Scan time per announcement entry** (median; parse, decapsulate, bind, derive the view tag, and
on a match derive the stealth address and open the note):

| Suite | Entry not the receiver's | Entry the receiver's |
|---|---|---|
| X-Wing | 99 µs | 202 µs |
| ML-KEM-1024 | 38 µs | 138 µs |
| the candidate, ML-KEM-768 + FrodoKEM-640 (salted, `wallet-suites-5.json`) | 453 µs | 561 µs |
| the candidate with the round-3 FrodoKEM (`wallet-suites-3.json`) | 480 µs | 584 µs |

libcrux's X-Wing recomputes the X25519 public key on every decapsulation, so its time is
dominated by two X25519 scalar multiplications.

### Scenarios (all checks pass)

1. **A payment under X-Wing, scanned and spent.** Registering an entry that lists both suites,
   X-Wing then ML-KEM-1024 (2,825 bytes), cost 9,996,696 gas, almost all of it EIP-8037 state
   gas. With the candidate as the second suite, the entry was 12,061 bytes and cost 41,929,926
   gas (`wallet-scenarios-4.json`). Paying, which is a transfer plus the announcement, cost
   255,862 gas. The stealth key spent the payment. Gas
   varies by a few dozen between runs, with the zero bytes of random keys and ciphertexts.
2. **Deny X-Wing, fall back.** After the sender denied X-Wing, it paid under ML-KEM-1024:
   266,855 gas and a 1,591-byte envelope (with a 5-byte note). The receiver's nonce and registry
   entry were unchanged, it found the new payment and the earlier X-Wing one, and with both
   suites denied the sender refused to pay. Under the candidate, the same step cost 731,912 gas
   and a 10,863-byte envelope with the salted FrodoKEM (`wallet-scenarios-4.json`), and 729,864
   gas and 10,831 bytes with the round-3 one (`wallet-scenarios-2.json`).
3. **A new suite swapped in.** Commit `ce9b5f1` adds ML-KEM-1024. It changes two files: the new
   `suites/mlkem1024.rs` (74 lines: the `Kem` implementation and its correctness test) and one
   line of the suite list. A receiver listing it first was paid under it, found the payment and
   spent it. The scenario finds that commit as the one that added the suite's module.
4. **A relabelled envelope is refused.** An X-Wing envelope re-announced as suite `0x03` or as an
   unknown id is not found. On chain, a relabel between registered suites fails at parsing,
   because the ciphertext lengths differ. `tests/relabel.rs` isolates the KDF binding with two
   suites that share a key pair and a format (`0x01` and `0x7e`): the SAP's own check refuses
   the relabel. In a control without the binding, the relabelled envelope passes the SAP check
   and is reported as a payment, with its note marked invalid. The binding is what prevents
   that.
5. **A canary.** A challenge ciphertext under X-Wing went on chain with the keccak256 of its
   secret. A wrong secret does not claim it. Revealing the right one put X-Wing on the deny list
   of every watching wallet, from the chain alone, and their next payment used the second suite.
   Here each wallet trusts one poster (N = 1), which keeps its key as the test's stand-in for a
   break. Behaviour tests B and C use N = 3.
6. **A stealth frame account.** The receiver's entry lists spending scheme `0x02` before
   `0x01`, so the sender paid the not-yet-deployed EIP-8141 frame account, and the receiver
   found the payment under `0x02`. One frame transaction, paid by the account itself, then did
   four things: it deployed the account, verified the stealth key, rotated the signing key, and
   wrote the account's new ERC-6538 entry. Two forged `registerKeysOnBehalf` calls were mined and
   reverted with `ERC6538Registry__InvalidSignature`: one signed by the rotated-out stealth key,
   one by an unrelated key. In both cases the account answered `0xffffffff` to EIP-1271, while a
   signature by the current key was accepted through the same path. The new entry lists X-Wing
   then ML-KEM-1024 (2,825 bytes). The single transaction cost 10,181,656 gas, against 10,240,208
   for the same steps as three frame transactions: 58,552 saved. Most of it is the state gas of
   the entry; with the candidate's 10.8 KB entry it was 37,901,501 gas (`wallet-scenarios-4.json`).
   The transaction's validation
   prefix (deploy, then self-verify) meets the EIP's public-mempool structural rules: 92,800 of
   100,000 execution gas and 400,000 of 500,000 state gas.
7. **(optional) A canary in the account's validation.** Once the secp256k1 canary was claimed, the
   account's own VERIFY frame refused its ECDSA-signed transaction, and the chain rejected it as
   invalid (`FrameTransactionExecutionError: VERIFY frame failed`). By the EIP's mempool rules,
   that canary read is storage outside `tx.sender`, so the public mempool must reject such a
   transaction: the check can live only in a private mempool, or in the account's own storage.
   EELS implements no mempool, so this second part comes from the EIP's text, not from a run.
8. **No public-key encryption** (POST.md, "When no PKE is left"). Alice and Bob shared a seed
   once. Payment `i` went to Alice's spending key tweaked by `PRF(k_AB, "tweak", i)`, so only
   she can spend it. Four payments went to indices 0 and 7 under the first seed, then 0 and 19
   under the next one. Each was found by a 20-address gap-limit scan (44 ms, 312 ms, 44 ms and
   836 ms of balance reads), and swept with Alice's spending key plus the tweak.
   - Two payments carried a memo in their calldata, sealed under `PRF(k_AB, "memo", i)`: 26 and
     27 bytes, which Alice opened. A payment cost 204,600 gas, or about 205,000 with a memo.
     Nothing was announced, and no public-key ciphertext was published.
   - Both sides ratcheted the seed after every two payments, as agreed when they shared it. Alice
     then erased the old seed, whose payments she had swept. The current seed's addresses do not
     include the erased seeds' ones.
   - For every payment, none of the keys the sender holds or can derive opens the address: the
     tweak, the memo key, the seed, and the key of this scenario's previous construction.
   - Until `074fdbb`, each payment's key was derived from the shared seed alone, so the sender
     held it too (`wallet-scenarios-3.json` and earlier).

### The end-to-end run (PLAN.md section 5)

`cargo run --release --bin e2e` takes one receiver through prepare, pay, detect, decide, switch,
migrate and retire on one chain and one wallet state, with the Railgun legs
(`railgun/e2e-leg.mjs`) on the same chain. `bench/results/2026-12-01-e2e.json` (commit `4decb07`,
clean worktree) records every check passing, in 52 seconds. In it, Railgun's sender pays from
the suite list the receiver delivers off chain, after checking it against the 31-byte commitment in
the receiver's address (`railgun/README.md`, scenario 7). The earlier record,
`2026-11-30-e2e-4.json` at `ced7eea`, ran before that.

1. **Prepare.** The receiver's frame account registered X-Wing then ML-KEM-1024 in one frame
   transaction (10,178,678 gas), and Railgun was deployed with a receiver holding `0xf1` and
   `0xf2`, its experimental suites.
2. **Pay.** Payments under X-Wing in the SAP, and under Railgun ECDH + ML-KEM-768 in Railgun, were
   scanned and spent.
3. **Detect.** The X-Wing canary was claimed, and all three watching wallets saw it from the chain
   alone.
4. **Decide.** Each wallet denied X-Wing; no transaction was sent and no admin key exists.
5. **Switch.** The next payments used ML-KEM-1024 in the SAP and FrodoKEM-640 in Railgun, with no
   receiver transaction and no contract change.
6. **Migrate.** One frame transaction (935,239 gas) rotated the account's key and replaced its
   entry, and a forged write signed by the old key was refused.
7. **Retire.** The old X-Wing payment is still found, marked public, and nothing new arrives
   under X-Wing. No code was deployed after prepare.

### The ERC's behaviour tests

The ERC's Test Cases list eight behaviour tests. Scenarios 2, 3 and 4 above are the first three,
and `erc_behaviours` runs the other five on a local chain, with X-Wing and ML-KEM-1024 as the
receivers' suites, and a sixth, F, for the version 3 commitment of Section 4.1. All 27 checks
pass (`erc-behaviour-tests-5.json`, at `1f12ffc`).

- **A. An entry changed after an ECDSA-break notice, without surviving authentication.**
  - Each forged change pauses payments, so the sender pays no one: first a new key written with
    the receiver's broken key, then a removal that leaves only X-Wing.
  - The sender keeps the entry it trusted. When the registry shows that entry again, payments
    resume: the receiver gets the payment, and the forger never got one.
  - The earlier record, `erc-behaviour-tests.json`, ran `ade613c`'s rule, under which removals
    were accepted.
- **B. One of three canaries claimed by its own poster.** No wallet denies the suite, and
  senders still pay under it.
- **C. All three claimed.** Every wallet denies the suite. Wallet state beyond the deny list, the
  wallets' account nonces and the receiver's entry are unchanged.
- **D. Crafted X-Wing ciphertexts under a flagged implementation.**
  - None is decapsulated, as the decapsulation counter shows. All are kept, with a genuine
    X-Wing payment, and the other suite is still scanned.
  - Once a fixed implementation ships, the genuine payment is found and the crafted ones are
    skipped.
- **E. A receiver listing spending scheme `0x02`.**
  - The receiver registered a version 2 entry listing spending schemes `0x02` then `0x01`, and
    X-Wing then ML-KEM-1024 (2,865 bytes, 10,107,659 gas). The sender read it, paid under X-Wing
    at the account address, which had no code yet, and the receiver found the payment under
    `0x02` and opened its note.
  - One frame transaction (196,509 gas), paid by the account itself, deployed the account,
    verified the stealth key and rotated the validator. After that the stealth key was refused,
    and the new key authorized a transfer.
  - The account's validator is a replaceable secp256k1 signer (`contracts/FrameAccount.yul`), so
    the rotation is to another secp256k1 key. A post-quantum validator would take the same frame;
    this repository does not implement one.
- **F. Keys off chain.**
  - The receiver registered the 31-byte commitment to X-Wing then ML-KEM-1024 for 129,605 gas.
    On the same chain, another receiver's full 2,825-byte entry cost 9,996,732 gas (9,996,696 in
    scenario 1). The registry returns the 31 bytes. They sit in one storage slot with their
    length (low byte 62), and the data slot `keccak256(slot)` is empty.
  - The sender read the commitment. With no meta that matched, it did not use the entry. It
    refused another receiver's meta, then took the receiver's own meta, delivered as
    `st:eth:0x...`, and paid under X-Wing. The receiver found the payment and opened its note.
  - The receiver registered a new commitment, to ML-KEM-1024 then X-Wing, for 31,685 gas. The
    sender refused the old meta, which it still held, then paid from the new one under
    ML-KEM-1024, and the receiver found it.
  - Gas includes the devnode's EIP-8037 state gas, so it is not mainnet's.

### Against the plan's falsifiers

- **A differential trace differs:** no.
- **Scenario 2 needs a receiver transaction:** no.
- **Scenario 3 changes code outside the new suite and the suite list:** no.
- **Scenario 4 is accepted:** no.
- **Scenario 6's forged registry write is accepted:** no.

### Caveats

- The chain is the execution specification (`chain/`), not a client. Gas follows the bogota
  fork at execution-specs `21f50fe`, including EIP-8037's state gas: every payment to a fresh
  stealth address pays 183,600 state gas for the new account.
- No mempool runs here. The mempool statements in scenarios 6 and 7 are the EIP's structural
  rules checked statically (`FrameTx::mempool_static_check`) and its trace rules read off the
  account's code.
- Storing post-quantum viewing keys in ERC-6538 is expensive at bogota's state-gas price: about
  10M gas for the 2.8 KB entry of the ERC's two suites, and 42M for the 12 KB entry with the
  candidate. The plan's section 6 alternative (a hash of a suite list) would avoid it.
