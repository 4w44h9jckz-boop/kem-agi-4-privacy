# wallet: KEM swaps in a stealth-address wallet

## TLDR;

In this README we describe `wallet/`, a Rust crate that mirrors `spec/lean/PQSAP.lean`: a `Kem`
trait, the stealth address protocol (SAP) written once over it, a suite registry, and the envelope
`suite_id || kem_ciphertext || view_tag || sealed_note`. It is the reference implementation of
`erc/erc-agile-kem-suites.md` as of `1fd883a`.

We TL;DR:
- run eight scenarios of a KEM swap ([Scenarios](#scenarios)) on a local chain (`chain/`) with
  ERC-5564's announcer, ERC-6538's registry and EIP-8141 frame transactions
- test the crate against Lean's trace of the model, the conformance vectors and other KEM
  implementations ([Results](#results))
- list the proofs it relies on, about the model (`spec/lean/`) and about the Lean programs that its
  KEM code, `kem-ct`, is printed from (`spec/kem/`), and cover in Results the proofs of the code
  the suites ran before

`cargo test --release` in `wallet/` runs the tests, and [Run](#run) lists the rest.
`background/glossary.md` defines the terms.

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

In the specification, per-suite types keep one suite's ciphertext from being decapsulated under
another's key. On bytes, the KDF binding does that: `kem::Bound<K, ID>` hashes `K`'s shared secret
with the suite id, the receiver's public key (by digest) and the ciphertext. It is itself a `Kem`,
correct whenever `K` is, so the SAP and its proof apply to it unchanged. The tweak, the view tag
and the note key are three separate hashes of the bound secret (`spend::Kdf`), so the view tag
reveals nothing about the tweak.

The spend scheme is ERC-5564 scheme 1 over secp256k1, under one of the ERC's two spending schemes
(Section 10.2). Under `0x01` a stealth key receives at its own address; under `0x02`, at the
EIP-8141 frame account whose initial signer it is (`spend::frame_account_address`). A key carries
its scheme through the tweak (`spend::EthPub`), so the SAP code is the same for both.

## Suites

| Id | Suite | Implementation | Envelope bytes, 52-byte note |
|---|---|---|---|
| `0x01` | X-Wing (X25519 + ML-KEM-768, draft-06) | `kem-ct` (`spec/kem/rust`), Rust printed from spec/kem's constant-time programs, with the suite's input checks (see Results) | 1,190 |
| `0x03` | ML-KEM-1024 (added in scenario 3) | `kem-ct` (see Results) | 1,638 |
| `0x02`, only with the `candidate` feature | the ERC's candidate (Section 2.1): ML-KEM-768 + FrodoKEM-640-AES (salted), combined by the specification's `hybrid` | libcrux-ml-kem 0.0.12; FrodoKEM from liboqs 0.16.0 at `5a1a854` | 10,910 |
| `0xf3`, only with the `drill` feature | a Diffie-Hellman KEM over secp256k1, for the [KEM swap dry run](https://github.com/4w44h9jckz-boop/kohaku-rs/tree/experiment/kem-swap-drill/crates/kem-swap-drill) in kohaku-rs, local chains only | k256 | |

The ERC's suites, since `c43bf11`, are `0x01` and `0x03`. Its Section 2.2 admits a KEM only with
published proofs of IND-CCA and ANO-CCA, and the salted FrodoKEM has no anonymity proof, so `0x02`
is held for the candidate.
- a default build skips an entry listing `0x02` as an unknown suite, whatever its key's length,
  and the sender pays under the next suite (the ERC at `0bccfa2`); from `ced7eea` to `8a02e89` it
  rejected `0x02` as reserved, following `c43bf11`
- `kemtool` and Railgun's experimental `0xf2` use the candidate's FrodoKEM
- commit `bee85d7` adds `0xf3`, and is what the dry run counts as the cost of adding a suite

FrodoKEM-640-AES is the salted FrodoKEM of draft-longa-cfrg-frodokem, with a 9,752-byte
ciphertext. ISO/IEC 18033-2 Amd 2:2026 standardizes FrodoKEM but not its 640 parameter set. It
comes from liboqs 0.16.0 at `5a1a854`, the build the benchmarks used: `scripts/fetch-liboqs.sh`
fetches it by commit outside the repository, `build.rs` builds FrodoKEM-640-AES alone with CMake
and links it statically, taking the lengths from liboqs's header, and `oqs.rs` is a minimal FFI.
liboqs draws its own randomness, so a `randombytes` callback feeds it SHAKE256 of explicit coins,
which makes FrodoKEM a function of its coins, as the specification's KEMs are.

Until `4807c8e` the crate used liboqs 0.13.0, whose FrodoKEM was the unsalted round-3 design
(9,720-byte ciphertext). liboqs now offers it only as eFrodoKEM, which needs a fresh key pair
after a small number of executions, a bound that a registered key paid by strangers cannot keep.
Records from then are labeled round-3.

## Following the ERC draft

The draft split at `362d162` into a core (Sections 1 to 9) and an ERC-5564 profile (Section 10),
moving text without changing what the crate implements. The section numbers below are the new
ones, while the conformance vectors keep the old ones in their headers. Since 2026-12-21 the draft
is an extension of the delivery descriptor draft, and its Section 12 defines the descriptor's
agility part, which `checklist/descriptors/profiles/wallet.json` states for this crate.

| Section | What the crate does |
|---|---|
| 2, suites | `0x01` X-Wing and `0x03` ML-KEM-1024; `0x02` held for the candidate and skipped as unknown; `0x00` and `0xff` reserved |
| 10.2, spending schemes | `0x01` pays `address(stealth_pk)`; `0x02` pays the frame account whose initial signer that address is: CREATE2 from the devnode's factory at `0x00000000000000000000000000000000008141f0` with the init code of `contracts/FrameAccountProxy.yul` (`spend::one_time_address`). Both use the same tweak, and the sealed note binds `address(stealth_pk)` under both |
| 10.4, the tweak | `H(ss)` is `u256be(SHA3-256("pqsap/tweak/v1" \|\| ss))` if it is strictly between 0 and `n`, and a failure otherwise, never reduced mod `n` (`spend::tweak_from_base`). A failed tweak gives a key with no address, which the scanner skips; the sender draws fresh randomness |
| 4 and 10.5, the meta-address | version 1 lists one spending key, for `0x01`; version 2 lists spending schemes with their keys, then the suites; a receiver listing `0x01` alone is written as version 1. Version 3 is the 31-byte commitment `0x03 \|\| SHA3-256("pqsap/meta/v1" \|\| meta)[0..30]` (`wallet::commitment`), read by `Entry::decode` |
| 4.1, keys off chain | `Wallet::deliver` takes a meta as bytes or as `st:<shortName>:0x<hex>` (`parse_st`, `to_st`) and keeps it only if its commitment equals the trusted entry; `Wallet::entry` pays from it only while it still matches. The pause rule runs on the entry's bytes, so it covers commitments unchanged |
| 5 and 10.5, the sender's choice | the first listed suite it knows, has not denied, and whose key passes the suite's check (FIPS 203's encapsulation key check for ML-KEM); the first listed spending scheme it implements and has not denied (`Wallet::choose_spend`, `deny_spend`); with neither, no payment |
| 5, after a signature-break notice | the sender keeps the last trusted entry. Any change it cannot authenticate, removals and reorderings included, pauses payments to that receiver (`Wallet::update_entry`, `EntryUpdate::Paused`), since a forged removal could single the receiver out by the suite it forces. Payments resume when the registry shows the trusted entry again; a change whose authorization survives the break is taken; with no entry trusted before the notice, no payment. Until `4807c8e` the crate followed `ade613c`'s rule, which accepted removals |
| 7 and 10.7, scanning | after the view tag, one address per spending scheme the receiver has ever listed, each with its key, from one decapsulation (`DynSuite::scan_under`). A matched address is reported whatever the note says; the note is `Opened`, `Absent` or `Invalid` (`suite::Note`), and `Payment::spend` names the scheme paid |
| 8, deny lists and canaries | one deny list of suites and one of spending schemes. A wallet trusts N posters per suite and denies it once every one has a claimed canary; a claim changes only the deny list (`Wallet::observe_canary_claim`). A canary posts `keccak256(ss_kem)` of the suite's KEM, and `demo::post_canary` zeroizes its decapsulation key, encapsulation randomness and `ss_kem` |
| 9, a flagged implementation | announcements under the suite are kept without being decapsulated, and scanned once a fixed implementation ships (`Wallet::flag_implementation`, `scan_or_keep`, `implementation_fixed`) |

`MetaAddress::decode` rejects:
- a version other than 1 or 2, and an invalid or uncompressed spending key
- in version 2, a `spend_count` of 0, reserved (`0x00`, `0xff`) or duplicate spending scheme ids,
  and a known scheme's `spend_pk` of the wrong length or not on the curve
- an entry count of 0, reserved or duplicate suite ids, a known suite's `view_pk` of the wrong
  length, and trailing bytes
- a meta that is itself version 3 (`IsCommitment`); `Entry::decode` rejects a version 3 value of
  any other length (`CommitmentLength`)

It skips suite ids and spending scheme ids it does not know.

The crate implements draft-connolly-cfrg-xwing-kem-06, the version the draft pins. libcrux has no
later draft (libcrux-kem 0.0.11, and libcrux's main branch at `2433086`). Jazzline's files name
no draft, and its code gives libcrux's bytes. Draft-06 and draft-11 carry the same three test
vectors, and the suite, libcrux and Jazzline's code each pass both (`tests/xwing_drafts.rs`,
vectors extracted by `scripts/xwing_draft_vectors.py`).

The conformance vectors in `erc/assets/vectors/` come from `cargo run --release --bin vectors` at
`1f12ffc`, and `tests/vectors.rs` recomputes them. Regenerated at `2d0b411`, `24934bc` and
`4e71682`, they changed only in their `commit` field (`2026-12-16-vectors-regenerated.json`,
`2026-12-22-vectors-regenerated.json`, `2026-12-23-vectors-regenerated.json`), so they stay as
generated at `1f12ffc`.

## Run

```bash
chain/setup.sh                                          # the execution specs, in a venv
SOLC=/path/to/solc-0.8.30 wallet/contracts/build.sh     # only if the contracts change; contracts/build/ is committed
wallet/scripts/fetch-jazzline.sh                        # Jazzline's jkem.s, outside the repository; every x86-64 build needs it
wallet/scripts/fetch-fastpq.sh                          # note 000003's library, outside the repository; optional (Scanning on note 000003's library)
cd wallet && cargo test --release
cd wallet && KEM_VECTORS=<vector root> KEM_DIFF_N=1000 cargo test --release --test fastpq   # the library against kem-ct
python3 spec/kem/rust/scripts/scan_record.py --fastpq   # both backends' scans on one machine, after fetch-fastpq.sh
cd wallet && cargo run --release --bin measure          # bench/results/<date>-wallet-suites.json
cd wallet && cargo run --release --bin scenarios        # bench/results/<date>-wallet-scenarios.json
cd wallet && cargo run --release --bin erc_behaviours   # bench/results/<date>-erc-behaviour-tests.json; test letters as arguments run alone
cd wallet && cargo run --release --bin vectors          # erc/assets/vectors/
cd wallet && cargo run --release --bin e2e              # bench/results/<date>-e2e.json
python3 wallet/scripts/differential.py /root/.elan/bin/lake
wallet/scripts/fetch-boringssl.sh                       # BoringSSL at c22d9ea, outside the repository
cd wallet && cargo run --release --bin kemdiff -- run 1000   # bench/results/<date>-kem-differential.json
python3 wallet/scripts/libcrux_proofs.py                # bench/results/<date>-libcrux-mlkem-fstar.json; tools in /root/deps (the script lists them)
python3 wallet/scripts/libcrux_proofs.py --jobs 2 --check Libcrux_ml_kem.Ind_cpa.fst Libcrux_ml_kem.Sampling.fst   # ...-checked-admits.json
python3 wallet/scripts/libcrux_admits.py                # bench/results/<date>-libcrux-mlkem-fstar-inventory.json
python3 wallet/scripts/symcrypt_proofs.py               # bench/results/<date>-symcrypt-mlkem-lean.json; SymCrypt, Aeneas and Lean in /root/deps (the script lists them)
python3 wallet/scripts/symcrypt_wallet_proof.py         # bench/results/<date>-symcrypt-wallet-lean.json, after symcrypt_proofs.py
python3 wallet/scripts/jazzline_proofs.py               # bench/results/<date>-jazzline-xwing.json; the Jazzline artifact and its tools in /root/deps;
                                                        # JAZZLINE_EASYCRYPT_SWITCH and JAZZLINE_EASYCRYPT_REF choose the EasyCrypt
```

`scenarios` starts a fresh `chain/devnode.py` per scenario, and scenario numbers given as
arguments run alone. `differential.py` reruns Lean's trace and compares. Every command builds the
default registry. `--features candidate` adds the candidate for local experiments, and its records
are not the ERC's. Keys come from `PQSAP_RUN_SEED` (64 hex digits) or are random, and are never
printed or recorded.

`scenarios`, `erc_behaviours` and `e2e` also name, in their records, the delivery profile their
payments run under (`checklist/descriptors/profiles/wallet.json`, with its id) and list the bytes
they produced: every announcement and registry entry read back from the chain, each meta-address
delivered off chain, and scenario 8's payments as gaps. `src/produced.rs` does this, outside the
library, so the timing records stay current. Scenarios 6 and 7 start their own chain inside the
library, so the binary reads their logs from the file the chain appends them to when
`PQSAP_DEVNODE_LOGS` names one. `checklist/experiments/check.py` reads the bytes under the profile
(`checklist/README.md`, "Experiments under profile ids").

## Results

We take the numbers from these records in `bench/results/`, on shared Xeons at 2.1 GHz (2.3 GHz
for the `2026-12-11-*` records and
`2026-12-03-libcrux-mlkem-fstar-checked-admits.json`):

| Record | Commit | What |
|---|---|---|
| `2026-12-23-wallet-cargo-test.json`, `2026-12-23-vectors-regenerated.json`, `2026-12-23-differential-trace.json`, `2026-12-23-wallet-scenarios.json`, `2026-12-23-erc-behaviour-tests.json`, `2026-12-23-e2e.json` | `4e71682` | `cargo test --release`, the vectors, the crate against Lean's trace, scenarios 1 to 8, the behavior tests and the end-to-end run again, after PLAN 16.4 and 16.15: 61 tests pass, those of the scan on prepared viewing keys and of note 000003's library among them, the vectors change only in their `commit` field, the traces are equal, and the same checks pass |
| `2026-12-23-kem-differential.json`, `2026-12-23-wallet-suites.json` | `e49eff1` | the differential test and the suites' costs again, at the merge of PLAN 16.6: no mismatch, also for decapsulation on prepared keys (PLAN 16.4) and for note 000003's library in process (PLAN 16.15), no failure in 10,000 correctness cases per suite, and the scan also timed on prepared viewing keys |
| `2026-12-22-kem-differential.json`, `2026-12-22-wallet-suites.json`, `2026-12-22-wallet-cargo-test.json`, `2026-12-22-vectors-regenerated.json` | `24934bc` | the differential test, the suites' costs, `cargo test --release` and the vectors again, after PLAN 16.1 and 16.2 changed `kem-ct`: no mismatch, no failure in 10,000 correctness cases per suite, the same 50 tests pass, and the vectors change only in their `commit` field |
| `2026-12-21-wallet-scenarios.json`, `2026-12-21-erc-behaviour-tests.json`, `2026-12-21-e2e.json` | `4a307a8` | scenarios 1 to 8, the behavior tests and the end-to-end run again, after the delivery descriptor drafts' follow-up; the same checks pass, and test D's crafted announcements, whose 2-byte sealed note is shorter than the AEAD's tag, read as invalid under the profile, as the test now expects |
| `2026-12-21-wallet-cargo-test.json` | `9144a57` | `cargo test --release`: the same 50 tests pass |
| `2026-12-17-wallet-scenarios.json`, `2026-12-17-erc-behaviour-tests.json`, `2026-12-17-e2e.json`, `2026-12-17-wallet-cargo-test.json` | `b69026e` | scenarios 1 to 8, the behavior tests, the end-to-end run and `cargo test` again, each run listing the bytes it sends under its delivery profile; the same checks and the same 50 tests pass, with gas within 0.11% of the runs before |
| `2026-12-16-wallet-suites-2.json` | `13ffd48` | the same as `2026-12-16-wallet-suites.json`, on an otherwise idle machine; 10,000 correctness cases per suite, no failure |
| `2026-12-16-wallet-suites.json` | `c3eeb13` | the ERC's suites `0x01` and `0x03` on `kem-ct`, and decapsulation of X-Wing on `kem-ct`, Jazzline and libcrux-kem, and of ML-KEM-1024 on `kem-ct`, SymCrypt and libcrux |
| `2026-12-16-erc-behaviour-tests-2.json` | `96aa4ea` | the ERC's behavior tests A to F, with E run twice: with the secp256k1 validator and with the WOTS+ one |
| `2026-12-16-wallet-scenarios-2.json`, `2026-12-16-e2e-2.json` | `a2b30ea` | scenarios 1 to 8 and the end-to-end run, on the same suites, after the WOTS+ validator; gas within 0.07% of `c3eeb13`'s, since it moves with the run's random keys |
| `2026-12-16-wallet-cargo-test-2.json` | `e2df343` | `cargo test --release`: 50 tests, the conformance vectors, X-Wing's draft vectors and the WOTS+ signer among them |
| `2026-12-16-vectors-regenerated.json` | `2d0b411` | regenerating the conformance vectors changed only their `commit` field |
| `2026-12-16-wallet-scenarios.json`, `2026-12-16-erc-behaviour-tests.json`, `2026-12-16-e2e.json` | `c3eeb13` | scenarios 1 to 8, the ERC's behavior tests A to F, and the end-to-end run, on the same suites |
| `2026-12-16-wallet-cargo-test.json` | `c3eeb13` | `cargo test --release`: 46 tests, the conformance vectors and X-Wing's draft vectors among them; regenerating the vectors changed only their `commit` field |
| `2026-12-16-differential-trace.json` | `c3eeb13` | the crate against Lean's trace |
| `2026-12-16-kem-differential-2.json` | `a2b30ea` | the same as `2026-12-16-kem-differential.json` (`c3eeb13`), after the WOTS+ validator, with no mismatch |
| `2026-12-16-kem-differential.json` | `c3eeb13` | the wallet's KEMs, `kem-ct`'s X-Wing and ML-KEM-1024 among them, against Go's crypto/mlkem, BoringSSL and noble-post-quantum, and in process against SymCrypt, Jazzline and libcrux |
| `2026-12-11-wallet-suites.json`, `2026-12-11-kem-differential.json` | `c233c93` | the same two runs before `2f5b88c` and `c722a44` put `kem-ct`'s barriers on secret values only |
| `2026-11-30-wallet-scenarios-5.json`, `2026-11-30-erc-behaviour-tests-4.json`, `2026-11-30-e2e-4.json` | `ced7eea` | the same suites, X-Wing and ML-KEM-1024 from libcrux, which give the same public keys, ciphertexts and secrets as `kem-ct`'s, Jazzline's and SymCrypt's (tests `kem_ct_agrees_with_libcrux_and_jazzline` and `jazzline_agrees_with_libcrux` in `suites/xwing.rs`, `agrees_with_symcrypt` and `agrees_with_libcrux` in `suites/mlkem1024.rs`) |
| `2026-11-30-erc-behaviour-tests-5.json` | `1f12ffc` | adds test F, keys off chain; written from a dirty worktree (its `worktree_dirty` field) |
| `2026-12-01-e2e.json` | `4decb07` | the first run with Railgun's suite list checked against its commitment |
| `2026-11-30-differential-trace.json` | `ddee102` | the crate against Lean's trace, before the switch to `kem-ct` |
| `2026-12-03-kem-differential-4.json` | `1ec914d` | the same with Jazzline's X-Wing and SymCrypt's ML-KEM-1024 as the subjects |
| `2026-12-03-kem-differential-3.json` | `2269873` | the same with libcrux-kem's X-Wing |
| `2026-12-03-kem-differential-2.json` | `1f34e1e` | the same with libcrux's X-Wing and ML-KEM-1024 |
| `2026-12-03-kem-differential.json` | `2cbeccd` | the same without noble-post-quantum |
| `2026-12-03-libcrux-mlkem-fstar.json` | `1d8593d` | libcrux's ML-KEM proofs, run in full |
| `2026-12-03-libcrux-mlkem-fstar-inventory.json` | `1e16ffb` | what that run leaves unproved |
| `2026-12-03-libcrux-mlkem-fstar-checked-admits.json` | `10eda44` | the same proofs with `Ind_cpa` and `Sampling` checked, not admitted; two processes killed |
| `2026-12-03-symcrypt-mlkem-lean.json` | `ad82ed2` | SymCrypt's Lean proofs of ML-KEM and SHA-3, re-checked from an empty build |
| `2026-12-03-symcrypt-wallet-lean.json` | `9b1dd68` | the wallet's three calls into SymCrypt, proved in Lean |
| `2026-12-03-jazzline-xwing-3.json` | `6c8ebbf` | the Jazzline artifact's X-Wing rebuilt and tested, its CryptoLine models and EasyCrypt proofs re-run under EasyCrypt r2026.07, and what its X-Wing proofs load unproved |
| `2026-12-03-jazzline-xwing-4.json` | `6c8ebbf` | its EasyCrypt proofs under `0df85113`, the EasyCrypt its Dockerfile names |

The other records are clean, and each is for its own commit:

| Records | Commit | Differs in |
|---|---|---|
| `wallet-suites-3` (`2026-12-03-*.json`) | `002d843` | X-Wing from Jazzline and ML-KEM-1024 from SymCrypt |
| `wallet-suites-2`; `wallet-suites` (`2026-12-03-*.json`) | `e743e9e`; `69c1b07` | without the decapsulation timing; X-Wing from libcrux-kem, with its expanded 2,432-byte key |
| `jazzline-xwing`; `jazzline-xwing-2` (`2026-12-03-*.json`) | `c767a42`; `efc14e1` | the inventory alone; EasyCrypt `0df85113` alone, before the script recorded each file's result |
| `wallet-suites-6` (`2026-11-30-*.json`) | `ced7eea` | ML-KEM-1024 from libcrux |
| `wallet-scenarios-4`, `erc-behaviour-tests-3`, `wallet-suites-5`; `e2e-3` (all `2026-11-30-*.json`) | `074fdbb`; `3e5a4da` | the candidate is suite `0x02`, the receivers' second suite |
| `wallet-scenarios-3`, `erc-behaviour-tests-2`; `wallet-suites-4` | `3dd2072`; `02e43b0` | `233ad7f`'s draft: no spending schemes, scenario 8's previous construction |
| `wallet-scenarios-2`, `wallet-suites-3`, `e2e-2`, `erc-behaviour-tests` | `6db4049`, `82aee85` | `ade613c`'s draft: round-3 FrodoKEM, the removals rule |
| `wallet-suites`, `-2`, `wallet-scenarios`, `e2e` | before the ERC | round-3 |

The first `2026-12-16-*` records ran on `kem-ct` at `c3eeb13`, from a clean worktree. Their
`-2` re-runs ran at `a2b30ea` (the scenarios, the end-to-end run and the KEM differential),
`96aa4ea` (the behavior tests), `13ffd48` (the suites) and `e2df343` (`cargo test`), and
`vectors-regenerated` at `2d0b411`. The protocol
records before them (the scenarios, the behavior tests and the end-to-end run of 2026-11-30 and
2026-12-01) ran before suites `0x01` and `0x03` moved to `kem-ct` at `c233c93`;
`audit/evidence.md` ("The wallet's records on kem-ct") says what was re-run.

The specification's one hypothesis, that decapsulating an honest encapsulation returns the
encapsulated secret, held on all 10^4 random cases for each suite
(`2026-12-16-wallet-suites.json`), and for the candidate in `2026-11-30-wallet-suites-5.json`.
Note that this is evidence only: ML-KEM and FrodoKEM have small decryption failure probabilities,
which the specification's perfect correctness leaves out.

The differential trace runs the specification's toy suites through the crate's generic SAP and
pool code on 364 fixed inputs, and prints what Lean's `#eval` prints for the same inputs
(`tests/differential.rs`, and live in `scripts/differential.py`).

The KEM differential test (`src/bin/kemdiff.rs`, `2026-12-23-kem-differential.json`) checks the
wallet's KEMs, `kem-ct`'s X-Wing with the suite's checks, libcrux's ML-KEM-768 and `kem-ct`'s
ML-KEM-1024, against three other implementations, on 1,000 labeled cases per KEM and the two
receivers of the conformance vectors: Go 1.26.11's `crypto/mlkem` (`diff/go/`), BoringSSL at
`c22d9ea` through its EVP KEM API (`diff/boringssl/`), and noble-post-quantum 0.7.1 in JavaScript,
pinned by `diff/noble/package-lock.json`. Each recomputes the public key from the same keygen input,
the shared secret, the secrets of two tampered ciphertexts (implicit rejection), and the ciphertext
and secret from the same encapsulation input, and the wallet's KEM decapsulates 1,000 encapsulations
per KEM that each made with its own randomness, for X-Wing and ML-KEM-1024 also on a prepared key,
as the wallet's scan does. Every check agrees, 3,002 cases in all. In the same process, SymCrypt's
and libcrux's ML-KEM-1024 give the same results as `kem-ct` on all 1,001 cases, Jazzline's and
libcrux-kem's X-Wing (with the suite's checks) on all 1,001, and `kem-ct`'s ML-KEM-768 the same as
libcrux's on all 1,000. So do `kem-ct`'s X-Wing and ML-KEM-1024 on prepared keys, and note 000003's
library on its prepared keys (for X-Wing, its ML-KEM-768 part with `kem-ct`'s X25519 part and
combiner), on all 1,001 (`kem-differential-4.json` is the run with Jazzline's X-Wing and SymCrypt's
ML-KEM-1024 as the subjects, `-3` with libcrux-kem's X-Wing, `-2` with libcrux's ML-KEM-1024 too).
- each refuses an ML-KEM key that fails FIPS 203's modulus check, as the wallet's KEM does, while
  BoringSSL imports such an X-Wing key and refuses it when it encapsulates, and noble refuses at
  encapsulation
- for X-Wing, BoringSSL and noble fail on a ciphertext whose X25519 part is the all-zero point and
  refuse to encapsulate to a key whose X25519 part is, as the suite does with its own checks
  around `kem-ct`, which checks neither
- Go has X-Wing only inside `crypto/hpke`, which does not export the shared secret, so X-Wing is
  checked against BoringSSL and noble
- Go's and BoringSSL's deterministic encapsulation is for tests only (`crypto/mlkem/mlkemtest`,
  `EVP_KEM_encap_external_entropy_for_testing`), and BoringSSL makes no promise of API
  stability. noble takes a seed and fixed randomness in its regular API, but says it has not been
  independently audited and does not claim constant-time execution. None is a drop-in replacement
  for the wallet's KEMs

libcrux's ML-KEM proofs (`scripts/libcrux_proofs.py`, `2026-12-03-libcrux-mlkem-fstar.json`) were
run in full at libcrux `2433086`, the commit libcrux-ml-kem 0.0.12 was published from, with the
tools its CI names: hax 0.4.1, F* v2026.03.24 and Z3 4.13.3. That CI checks them only with every
SMT query admitted, and its job for the full check is commented out. In full, 101 of the 142
extracted modules verify, the Makefile admits 10, and 31 fail. Six of those report errors, in
`Polynomial` and the portable vector code (`ntt_multiply_binomials`, `barrett_reduce_element`,
`compress_message_coefficient`, `from_bytes` and two lemmas), as does the helper `BitVec.Utils`;
the other 25, every AVX2 module and the multiplexing layer, depend on one that failed. The failure
is the same when `BitVec.Utils` is checked alone. The wallet builds libcrux-ml-kem without its
SIMD features, so it runs the portable code, where the errors are.

Even where the check passes, the proofs do not connect the public API to FIPS 203
(`scripts/libcrux_admits.py`, `2026-12-03-libcrux-mlkem-fstar-inventory.json`):
- the Makefile admits `Ind_cpa` (K-PKE) and `Sampling` whole, besides the Neon code. Checked
  instead (`--check`, `2026-12-03-libcrux-mlkem-fstar-checked-admits.json`, two make jobs),
  `Sampling` verifies and `Ind_cpa` does not: in its first function, `serialize_vector`, three
  subtyping checks (lines 38 and 39) exhaust their resource limit, and a Z3 process F* then
  started was killed, which ended F* before the rest of the module. The F* checking
  `Rej_sample_table.fsti`, admitted in either run, was killed too
- ML-KEM-512's and ML-KEM-1024's public functions state libcrux's FIPS 203 specification as their
  postcondition, and admit it after checking only freedom from panics; ML-KEM-768's, and the
  multiplexing layer's under all three, state none. 28 functions have their postcondition
  admitted this way, and 49 are checked with every SMT query admitted
- the specification leaves G, H, J, PRF and XOF (SHA3-512, SHA3-256, SHAKE128 and SHAKE256) as
  assumed definitions, and libcrux's own SHA-3 proofs state freedom from panics, not that the code
  computes SHA-3
- the specification is libcrux's, written by hand in F*, and was not compared with FIPS 203 here

Thus the candidate's ML-KEM-768, and suite `0x01`'s until it moved to Jazzline at `9b82cf2`, are
tested, by the conformance vectors and the differential test, and are not verified end to end.

Suites `0x01` and `0x03` take X-Wing and ML-KEM-1024 from `kem-ct` (`spec/kem/rust`), since
`c233c93`: Rust that `lake exe emit-rust` prints from spec/kem's constant-time programs, the same
programs spec/kem prints as C. The same code runs on every target, WebAssembly included. Lean
proves, of the programs and not of the Rust (`bench/results/2026-12-23-kem-ct-families.json`, at
`e49eff1`, where none of spec/kem's 1,853 theorems depends on `sorry`, and the theorems below rest
on Lean's three standard axioms only):
- each program's trace (its branches, the addresses it reads and writes, its loop counts) is the
  same for any two values of its secret inputs, given its public inputs and the values it
  publishes on purpose (`spec/kem/REVIEW.md`, items 2 to 4)
- encapsulation's trace is the same for any two receivers' public keys, unless a bit that is set
  with probability 2^-261.24 per matrix entry, below 2^-257 per key, is set for one of them
  (`spec/kem/KemImpl/RecipientKey.lean`)
- the programs return what ML-KEM and X-Wing return, on every input where each entry of the
  matrix samples within 1,029 SHAKE128 blocks, which an entry exceeds with probability
  2^-275,393.57 (`spec/kem/KemImpl/Correct/Main.lean`; both probabilities are computed in
  `bench/results/2026-12-11-kem-loop-bounds-2.json`)
- after the caller's checks on the lengths, ML-KEM's input checks (`ekCheckProg`, `dkCheckProg`)
  return what FIPS 203's checks return, on every input (`mlkem_inputChecks`,
  `spec/kem/KemImpl/Correct/MLKEMChecks.lean`)

It does not prove that the printer and rustc keep the programs' meaning and trace. That the Rust
computes ML-KEM and X-Wing, and keeps the trace, is tested
(`bench/results/2026-12-23-kem-ct-rust.json`, and `spec/kem/rust/README.md`): NIST's ACVP vectors
and liboqs's, draft-06's X-Wing vectors, 1,000 random rounds per KEM against libcrux, valgrind's
memcheck with the secret inputs marked undefined, and the same tests built for wasm32-wasip1. Here,
the tests compare it with SymCrypt's ML-KEM-1024 and with Jazzline's and libcrux-kem's X-Wing, and
`kemdiff` with Go, BoringSSL and noble.

Note that this is a trade-off. SymCrypt's code has a Lean proof that it computes FIPS 203, and
Jazzline's an EasyCrypt proof that it computes X-Wing, while `kem-ct` has a Lean proof that the
programs it is printed from compute both, and the step from those programs to Rust is tested. On the
other hand, SymCrypt's proofs say nothing about timing, and Jazzline's three theorems are about the
values computed, while `kem-ct`'s programs are proved constant time, on the receiver's key too, in
the language they are written in. It is also slower when it decapsulates from the encoded key:
scanning an entry that is not the receiver's takes 4 times as long for X-Wing and 2.5 times for
ML-KEM-1024 (below). On a prepared viewing key, as the wallet's receiver scans, it takes about as
long as Jazzline's X-Wing did, and less time than SymCrypt's ML-KEM-1024, which imported the key
twice per entry (below). The suites ran SymCrypt's and Jazzline's code before `c233c93`; the tests
and `kemdiff` still run both.

Before `c233c93`, suite `0x03` took ML-KEM-1024 from SymCrypt's Rust code
(`src/suites/symcrypt.rs`), at commit `c2e575a` of its feature/verifiedcrypto branch. SymCrypt's
release v103.13.0 (its main branch at `286762b`) ships a Rust ML-KEM too, but the proofs are on the
branch, and the release's `SymCRust/src/mlkem` differs from the branch's. SymCrypt translates that
code to Lean with Charon and Aeneas and proves each public function against its Lean transcription
of FIPS 203 and FIPS 202. `scripts/symcrypt_proofs.py` re-checks those proofs from an empty build
directory (`2026-12-03-symcrypt-mlkem-lean.json`): the build passes in 27 minutes, the Lean
specification passes NIST's known-answer vectors (one per parameter set for `KeyGen_internal`,
`Encaps_internal` and `Decaps`), and none of the eight public theorems (ML-KEM's six, one-shot SHA-3
and SHAKE) depends on `sorry`. Four declarations of Aeneas's Lean library do, two in its model of
slices and two in its string iterators, and no theorem depends on them. `src/suites/symcrypt.rs`
calls SymCrypt in the shape of SymCrypt's own workflows (`src/mlkem/workflow.rs`), and
`symcrypt/WalletMlKem1024.lean` writes its three functions in Lean and proves, with SymCrypt's
proofs of those workflows adapted (`scripts/symcrypt_wallet_proof.py`,
`2026-12-03-symcrypt-wallet-lean.json`, no `sorry`):
- `keygen(d || z)` returns FIPS 203's `ML-KEM.KeyGen_internal(d, z)`, and fails only for lack of
  memory
- every key `encaps` accepts passes the modulus check, and it returns
  `ML-KEM.Encaps_internal(ek, m)`
- `decaps(dk, c)` returns `ML-KEM.Decaps(dk, c)`, hash check included

That rests on:
- the Lean being what rustc makes of the Rust: SymCrypt's translation is Aeneas's, not re-run here,
  and the wallet's three functions are transcribed by hand
- SymCrypt's Lean transcription of FIPS 203 and FIPS 202
- 19 axioms for the functions Aeneas leaves opaque (allocation, constant-time comparison and copy,
  wiping, CPU features, the build target) and the specifications SymCrypt states for them. Two
  call symbols the wallet defines: `SymCryptWipe` writes zeros, as the wiping specification
  assumes; the CPU features read as all present, which that specification leaves open, and ML-KEM
  asks only for SSE2 on x86-64 and NEON on AArch64
- 184 results of `native_decide` and `bv_decide`, computed by Lean's compiler, and SymCrypt's models
  of the SIMD intrinsics, proved against axioms transcribed from the vendors' manuals
- nothing about timing; `ek_valid` and `dk_valid` are tested, not proved

From `9b82cf2` to `c233c93`, suite `0x01` took X-Wing from Jazzline (`src/suites/jazzline.rs`):
`jkem.s`, the x86-64 assembly in the artifact of "Jazzline: Composable CryptoLine functional
correctness proofs for Jasmin programs" (ACM CCS 2025, Zenodo 10.5281/zenodo.16604164). The artifact
gives no license for its X-Wing, ML-KEM and Keccak code, so the repository does not include it:
`scripts/fetch-jazzline.sh` fetches the artifact and checks its hash, and `build.rs` checks
`jkem.s`'s SHA-256 and assembles it. The code needs AVX2, BMI2, ADX and POPCNT. On other CPUs, and
off x86-64, the suite ran libcrux-kem 0.0.11, which gives the same bytes on 2,000 random cases,
tampered ciphertexts among them (test `jazzline_agrees_with_libcrux`). Around each of the three,
`kem-ct` now, the suite:
- uses draft-06's 32-byte seed as the decapsulation key
- refuses a public key that fails FIPS 203's modulus check (`kem-ct`'s
  `check_encapsulation_key`, libcrux-ml-kem's `validate_public_key` before) or whose X25519 part is
  one of the seven low-order points, and decapsulates a ciphertext whose X25519 part is one to an
  all-zero secret, with which the scan finds nothing. `kem-ct` refuses to encapsulate to a key that
  fails the first and checks neither the second nor the ciphertext; Jazzline's code checks none,
  and draft-06's decapsulation does not check the ciphertext. libcrux fails on both, and the suite
  gave the same results when it ran libcrux alone (`x25519_low_order`, test
  `low_order_points_are_libcrux_failures`)
- issues `emms` after each call into Jazzline's code. The code keeps values in the MMX registers and
  returns without `emms`, which the x86-64 psABI requires of every function that uses them, so x87
  floating point afterwards gives NaN (test `x87_state_after_a_call`)

The artifact proves in EasyCrypt that the EasyCrypt extraction of its Jasmin X-Wing computes the
artifact's EasyCrypt specification of X-Wing (`xwing_kg_correct`, `xwing_enc_correct` and
`xwing_dec_correct` in `proof/X-Wing-Correction-Proof.ec`). 20 lemmas there, on X25519's field
arithmetic, are marked "Proven by Cryptoline", and Jasmin's compiler, proved correct in Coq, carries
the result to the assembly. `scripts/jazzline_proofs.py` re-ran what it could
(`2026-12-03-jazzline-xwing-3.json`, and `-4` for the Dockerfile's EasyCrypt):
- the artifact's Jasmin compiler rebuilds `jkem.s` byte for byte, and the artifact's C test passes
- CryptoLine's `cv` verifies all 12 models the artifact ships. Regenerated from the Jasmin code,
  8 verify, though none is byte for byte the shipped file, and `jazz2cl` rejects the four
  `tobytes` models for an option it does not know
- the EasyCrypt extraction regenerated from the Jasmin code differs from the shipped one, which the
  proofs are about
- no public EasyCrypt runs the three theorems. The Dockerfile names EasyCrypt `0df85113` but builds
  it from an `easycrypt.tar.gz` the artifact does not ship. `0df85113` cannot parse the proofs'
  `bind circuit` command (`specs/common/bindings.ec`, line 41), and four security files ask it for
  a theory `FMap` it lacks. EasyCrypt r2026.07, the first release with `bind`, spells the command
  differently and stops at line 1194. Under r2026.07 the five files that do not load it check
  (`KEM_ROM`, `NomGroup`, `ML-KEM-CCR`, `PKE_ROM`, `xkem_avx2_clean`), and the X-Wing security
  proofs stop on an EasyCrypt anomaly (`InvalidGoalShape`, `X-Wing-PQ.ec` line 241 and
  `X-Wing-Classical.ec` line 805)
- reading the files, the theories the correctness proof loads leave 59 lemmas unproved, all in the
  AVX2 Keccak proofs and ML-KEM's use of them, and state 94 axioms

Thus suite `0x01` ran code whose proofs are published but could not be re-checked here, tested by
both drafts' vectors, by libcrux in process, and by BoringSSL and noble-post-quantum.

Scan time per announcement entry (median; parse, decapsulate, bind, derive the view tag, and on a
match derive the stealth address and open the note):

| Suite | Entry not the receiver's | Entry the receiver's |
|---|---|---|
| X-Wing, `kem-ct` | 408 us | 531 us |
| ML-KEM-1024, `kem-ct` | 286 us | 412 us |
| X-Wing, `kem-ct`, prepared viewing key | 104 us | 224 us |
| ML-KEM-1024, `kem-ct`, prepared viewing key | 70 us | 191 us |
| X-Wing, Jazzline (`2026-12-03-wallet-suites-3.json`) | 102 us | 203 us |
| ML-KEM-1024, SymCrypt (`2026-12-03-wallet-suites-3.json`) | 113 us | 221 us |
| the candidate, salted FrodoKEM (`2026-11-30-wallet-suites-5.json`) | 453 us | 561 us |
| the candidate, round-3 FrodoKEM (`2026-11-30-wallet-suites-3.json`) | 480 us | 584 us |

The `kem-ct` rows are from `2026-12-23-wallet-suites.json`, at `e49eff1`, after PLAN 16.6. The
prepared rows scan on a viewing key prepared once, as the wallet's receiver does, and the other two
parse the encoded key and decapsulate from it for each entry. At `24934bc`, after PLAN 16.2, the
other two were 712 and 808 us for X-Wing and 266 and 366 us for ML-KEM-1024
(`2026-12-22-wallet-suites.json`). At `13ffd48`
they were 738 and 843 us for X-Wing and 318 and 357 us for ML-KEM-1024
(`2026-12-16-wallet-suites-2.json`), and at `c3eeb13` 727 and 851 us and 308 and 397 us
(`2026-12-16-wallet-suites.json`). At
`c233c93`, before
`2f5b88c` and `c722a44` put `kem-ct`'s barriers on secret values only, they were 1,338 us and
1,451 us for X-Wing, and 619 us and 732 us for ML-KEM-1024 (`2026-12-11-wallet-suites.json`, on a
2.3 GHz machine).

X-Wing's decapsulation key is the 32-byte seed, so every decapsulation derives the ML-KEM-768 key
pair and the X25519 public key again. On the same seed and ciphertexts, `kem-ct` decapsulates in
400 us, Jazzline's code in 105.1 us and libcrux-kem's in 135.2 us
(`xwing_decaps_by_implementation`). Before `9b82cf2` the suite kept libcrux's expanded 2,432-byte
key, which spares the ML-KEM-768 key generation, and the scan took 102 us and 211 us
(`2026-12-03-wallet-suites.json`). Keeping the expanded key would save `kem-ct` its key generation
too, about a third of the time (ML-KEM-768's key generation takes 140.6 us in
`2026-12-23-kem-ct-rust.json`). The crate offers that since `0b1a27d`:
with `prepare` and `decaps_prepared` X-Wing's decapsulation takes 1.37 million instructions
instead of 5.89 million (`2026-12-23-kem-ct-profile.json`, `spec/kem/rust/README.md`,
"Prepared keys"). The wallet's receiver holds its viewing keys of suites `0x01` and `0x03`
prepared (`wallet::SuiteKeys`, `tests/prepared.rs`), on `kem-ct` unless it asks for note
000003's library ("Scanning on note 000003's library", below).

On ML-KEM-1024, `kem-ct` decapsulates in 270 us, SymCrypt in 77.2 us and libcrux in 35.3 us
(`mlkem1024_decaps_by_implementation`; the SymCrypt call imports the key each time, and the libcrux
call does not check it). `kem-ct` checks the viewing key's hash when the scan parses it (8.4 us,
`view_sk_parse`) and again in `decaps`, as FIPS 203 asks of decapsulation.

On SymCrypt, ML-KEM-1024 imported the viewing key twice per entry: once when the scan parsed it
(33 us), and again in `decaps`. Each import checks the key as FIPS 203 asks, recomputes its hash
and expands its 4x4 matrix. With libcrux's ML-KEM-1024 the same scan took 38 us and 138 us
(`2026-11-30-wallet-suites-6.json`).

### Scanning on note 000003's library

The receiver can decapsulate suites `0x01` and `0x03` with a second backend while it scans:
the C and assembly library of note 000003 of anthropics/crypto-notes
(`notes/000003-fast-mlkem-mldsa/code` at commit `a9d52cd`, MIT or CC0 by that repository's
README), on its precomputed keys, which its interface calls prepared. `src/suites/fastpq.rs` is
the backend. It runs ML-KEM-1024 for `0x03`, and for `0x01` the ML-KEM-768 part of X-Wing, whose
X25519 part and combiner run on `kem-ct` (`kem_ct::xwing::combine_prepared`). A receiver asks for
it with `Receiver::with_backend(Backend::FastPq)`, and its keys are on `kem-ct` otherwise. The
scan is the same SAP code on either backend.

The backend only decapsulates. `src/suites/fastpq.rs` declares none of the library's key generation
or encapsulation functions, and its type `FastPq` implements `kem::PreparedDecaps` and has no
`kem::Kem` impl, so `sap::send` and a suite's `send` cannot be instantiated with it; a doc test
checks that `sap::send::<FastPq, _, _>` does not compile. A scan on its keys runs the SAP with
`PreparedKem<K, FastPq>`, whose encapsulation is `K`'s own, on `kem-ct`. The library's encapsulation
functions are linked in, as they share object files with its decapsulation, and nothing in the
wallet calls them. Its SOUNDNESS.md lists "ek" as the leakage of "encapsulation, precomputation of
ek", and `kem-ct`'s encapsulation is proved independent of the recipient's key up to a bit set with
probability below 2^-257, so the wallet sends with `kem-ct` alone.

What the library's SOUNDNESS.md states, not re-run here:
- "Lean's kernel and two independent kernels accept all 57 claims from Lean's three standard
  axioms." The theorems are about the assembly, as text and as machine code under models of
  x86-64 and AArch64, and about the C text under a model of C. "The machine code compiled from the
  C, including what it leaves on the stack, is tested but not proved, as are the processor
  detection in `cpu.c` and the Rust crate."
- the permitted leakage of "decapsulation, precomputed key" is "the ciphertext", and that of
  "decapsulation, precomputation of dk" is "the ciphertext; ek and its hash as stored in dk".
  `kem-ct`'s prepared decapsulation takes `ek`, the ciphertext and `Â` as public
  (`mlkem1024_decaps_prepared_ct`), and its combine program the ciphertext (`xwing_combine_ct`).
- among its assumptions, "instructions that the leakage model does not take to be variable-time
  run in constant time", which it says Intel guarantees for listed instructions under DOITM and
  Arm under DIT. "Speculation, data-dependent prefetching and power consumption lie outside the
  models."
- the claims about machine code "do not apply where a linker drops unused sections
  (`--gc-sections`, the default of rustc) or fills gaps with other bytes (gold, lld)". The
  wallet's programs are linked with rustc's defaults, which drop unused sections, and those built
  for this change name LLD as their linker in their `.comment` section. The claims about machine
  code therefore do not cover the wallet's programs as linked. Those about the assembly text and
  the C text do.

The library states its caller's rules in `include/fastpq.h` and in its README ("Requirements",
"Responsibilities of the caller"). The backend checks the lengths of keys and ciphertexts before
each call and uses no output of a call that returns 0. It keeps each prepared key 64-byte aligned in
a heap block of its own with 64 unused bytes before and after it, since glibc's allocator "may
speculatively follow the first 32 and the last 8 bytes of a live block as links". A prepared key has
no encoding and is not `Clone`, and the backend overwrites it when the last clone of the receiver's
key is dropped. `kem-ct` overwrites the buffer in which it lends X-Wing's ML-KEM-768 decapsulation
key to the library (`PreparedKey::with_mlkem768_dk`), and the backend overwrites the ML-KEM-768
secret after the combiner. It calls `fastpq_cpu` once per process. On ELF the wallet links with
`-Wl,-z,now`, which rustc also passes, so that no call runs the dynamic loader, and
`tests/fastpq.rs` reads the test program's dynamic section. A call writes 0x1fbf to MXCSR on x86-64,
or sets PSTATE.DIT on AArch64 where `fastpq_cpu` reports it, and puts the caller's mode back at exit
except that "The six flags of MXCSR stay set"; `kem-ct`'s guard then finds 0x1fbf after a call from
the default mode and leaves it. fastpq.h asks to "Allow 40 KiB for ML-KEM" of stack. The library
"does not set SSBD", and advises applications on some cores to set it for the whole process; the
wallet does not set it.

`build.rs` builds the library when `scripts/fetch-fastpq.sh` has fetched it. The script makes an
anonymous, shallow, sparse clone of that one directory at the commit, checked by its full id,
into `$FASTPQ_DIR` (default `/dev/shm/kemagi-ext-fastscan/crypto-notes`), outside the repository,
and nothing of it is copied in. `build.rs` checks that the checkout is at the commit with the
files it builds unchanged, checks the prepared key's size formula and the parameter sets in
`fastpq.h`, runs the library's Makefile (`-fwrapv`, `-fno-lto`, stack clash protection, and on
x86-64 the rewriting of loads by `tools/loads.awk`), links `libfastpq.a` statically, and sets
`cfg(fastpq)`. Without the checkout, or when cross-compiling, the wallet builds without it and
`suites::fastpq::available()` is false. A build made without it looks again when `$FASTPQ_DIR`
or `build.rs` changes, or something in the directory above `$FASTPQ_DIR` if that exists.

That the backend returns what `kem-ct` returns is tested, not proved. `tests/fastpq.rs` runs
`KEM_DIFF_N` random rounds (default 200) of ML-KEM-768, ML-KEM-1024 and X-Wing against `kem-ct`,
with flipped, random and other receivers' ciphertexts, whose secrets are implicit rejection's, keys
with a changed `z`, keys whose hash of `ek` the check refuses, wrong lengths, and for X-Wing changed
and low-order X25519 parts. With `KEM_VECTORS` it runs liboqs 0.16.0's ML-KEM vectors, NIST's ACVP
decapsulation and key-check tests and X-Wing draft-06's vectors on the library's prepared keys. It
also checks MXCSR around a call on x86-64 and that the test program binds at load time.
`tests/prepared.rs` runs its tests, the scan's among them, on both backends, and `kemdiff` adds the
backend to its in-process implementations. The tests run on the target that `fastpq_cpu` picks on
the machine at hand.

`spec/kem/rust/scripts/scan_record.py --fastpq` runs `examples/scan_backends.rs` after the
crate's scan example on the same machine: the same inputs and harness, with both backends for
ML-KEM-768, ML-KEM-1024, X-Wing as the suite decapsulates it, and the suites' scan of
announcements to another receiver. It would show the backend wrong if an output differed from
`kem-ct`'s, or if its scan were no faster than `kem-ct`'s prepared scan on the same machine. Its
record is `bench/results/2026-12-23-kem-ct-scan.json`, at `12df313`, where `fastpq_cpu` picked the
AVX-512 code. Every result there was checked and none differed, and on one thread the backend
scanned 16,904 announcements per second for suite `0x01` and 88,682 for `0x03`, against 9,319 and
13,398 on `kem-ct`'s prepared keys.

### Scenarios

Every check passes. Gas varies by up to about 200 between runs, with the zero bytes of random
keys and ciphertexts.

1. a payment under X-Wing, scanned and spent: registering an entry listing X-Wing then
   ML-KEM-1024 (2,825 bytes) cost 9,996,612 gas, almost all of it EIP-8037 state gas, and with the
   candidate as the second suite, 12,061 bytes and 41,929,926 gas (`wallet-scenarios-4.json`).
   Paying, a transfer plus the announcement, cost 255,862 gas
2. deny X-Wing, fall back: the sender paid under ML-KEM-1024, for 266,831 gas and a 1,591-byte
   envelope with a 5-byte note. The receiver's nonce and entry were unchanged, it found the new
   payment and the earlier X-Wing one, and with both suites denied the sender refused to pay. Under
   the candidate the step cost 731,912 gas and a 10,863-byte envelope with the salted FrodoKEM
   (`wallet-scenarios-4.json`), and 729,864 gas and 10,831 bytes with round-3
   (`wallet-scenarios-2.json`)
3. a new suite: commit `ce9b5f1` adds ML-KEM-1024 in two files, the new `suites/mlkem1024.rs` (74
   lines, the `Kem` implementation and its correctness test) and one line of the suite list. A
   receiver listing it first was paid, found the payment and spent it. The scenario finds that
   commit as the one that added the suite's module
4. a relabeled envelope: an X-Wing envelope re-announced as `0x03` or an unknown id is not found,
   and between registered suites the relabel fails at parsing, since the lengths differ.
   `tests/relabel.rs` isolates the KDF binding with two suites that share a key pair and a format
   (`0x01` and `0x7e`), and the SAP's check refuses the relabel. In a control without the binding,
   the relabeled envelope passes and is reported as a payment with an invalid note
5. a canary: a challenge ciphertext under X-Wing went on chain with the keccak256 of its secret. A
   wrong secret does not claim it. The right one put X-Wing on every watching wallet's deny list,
   from the chain alone, and their next payment used the second suite. Each wallet trusts one
   poster (N = 1), which keeps its key as the stand-in for a break, while behavior tests B and C
   use N = 3
6. a stealth frame account: the entry lists spending scheme `0x02` before `0x01`, so the sender
   paid the undeployed EIP-8141 account, and the receiver found the payment under `0x02`. One frame
   transaction, paid by the account, deployed it, verified the stealth key, rotated the signing key
   and wrote the new ERC-6538 entry (X-Wing then ML-KEM-1024, 2,825 bytes), for 10,181,680 gas
   against 10,240,112 as three frame transactions, 58,432 saved. With the candidate's 10.8 KB entry
   it was 37,901,501 gas (`wallet-scenarios-4.json`). Two forged `registerKeysOnBehalf` calls,
   signed by the rotated-out key and by an unrelated key, were mined and reverted with
   `ERC6538Registry__InvalidSignature`, since the account answered `0xffffffff` to EIP-1271. The
   current key's signature was accepted through the same path. The validation prefix (deploy, then
   self-verify) meets the EIP's public-mempool structural rules, with 92,800 of 100,000 execution
   gas and 400,000 of 500,000 state gas
7. (optional) a canary in the account's validation: once the secp256k1 canary was claimed, the
   account's VERIFY frame refused its ECDSA-signed transaction, and the chain rejected it
   (`FrameTransactionExecutionError: VERIFY frame failed`). The canary read is storage outside
   `tx.sender`, so by the EIP's mempool rules the public mempool must reject such a transaction,
   and the check fits only a private mempool or the account's own storage. EELS has no mempool, so
   this part is read from the EIP's text
8. no public-key encryption (POST.md, "When no PKE is left"): Alice and Bob shared a seed once.
   Payment `i` went to Alice's spending key tweaked by `PRF(k_AB, "tweak", i)`, so only she can
   spend it. Four payments went to indices 0 and 7 under the first seed, then 0 and 19 under the
   next. A 20-address gap-limit scan found each (44 ms, 306 ms, 44 ms and 836 ms of balance reads),
   and Alice swept it with her spending key plus the tweak
   - two payments carried a memo in their calldata, sealed under `PRF(k_AB, "memo", i)`: 26 and 27
     bytes, which Alice opened. A payment cost 204,600 gas, or about 205,000 with a memo. Nothing
     was announced and no public-key ciphertext was published
   - both sides ratcheted the seed after every two payments, as agreed, and Alice erased each old
     seed once its payments were swept; the current seed's addresses do not include the erased
     seeds' ones
   - no key the sender holds or can derive opens any payment's address: the tweak, the memo key,
     the seed, and the key of the previous construction, under which the sender held each
     payment's key too (`wallet-scenarios-3.json` and earlier, until `074fdbb`)

### The end-to-end run

`cargo run --release --bin e2e` takes one receiver through every step on one chain and one wallet
state, with the Railgun legs (`railgun/e2e-leg.mjs`) on the same chain.
`bench/results/2026-12-23-e2e.json` (`4e71682`, clean worktree) records all 19 checks passing, in 63
seconds (44 in `2026-12-21-e2e.json`, at `4a307a8`, 51 in `2026-12-17-e2e.json`, at `b69026e`, and
48 in `2026-12-16-e2e-2.json`, at `a2b30ea`). Railgun's sender pays from the suite list the
receiver delivers off chain, after checking it against the 31-byte commitment in the receiver's
address (`railgun/README.md`, scenario 7); `2026-11-30-e2e-4.json` at `ced7eea` ran before that,
and `2026-12-01-e2e.json` at `4decb07` was the first run with it.

| Step | What happened |
|---|---|
| prepare | the receiver's frame account registered X-Wing then ML-KEM-1024 in one frame transaction (10,178,666 gas), and Railgun was deployed with a receiver holding its experimental `0xf1` and `0xf2` |
| pay | payments under X-Wing in the SAP, and under Railgun ECDH + ML-KEM-768 in Railgun, were scanned and spent |
| detect | the X-Wing canary was claimed, and all three watching wallets saw it from the chain alone |
| decide | each wallet denied X-Wing; no transaction was sent and no admin key exists |
| switch | the next payments used ML-KEM-1024 in the SAP and FrodoKEM-640 in Railgun, with no receiver transaction and no contract change |
| migrate | one frame transaction (935,210 gas) rotated the account's key and replaced its entry, and a forged write signed by the old key was refused |
| retire | the old X-Wing payment is still found, marked public, and nothing new arrives under X-Wing; no code was deployed after prepare |

### The ERC's behavior tests

The ERC's Test Cases list nine behavior tests. Scenarios 2, 3 and 4 are the first three, and
`erc_behaviours` runs the other six, A to F, on a local chain with X-Wing and ML-KEM-1024 as the
receivers' suites. All 41 checks pass (`2026-12-16-erc-behaviour-tests-2.json`, at `96aa4ea`,
`2026-12-17-erc-behaviour-tests.json`, at `b69026e`, `2026-12-21-erc-behaviour-tests.json`, at
`4a307a8`, and `2026-12-23-erc-behaviour-tests.json`, at `4e71682`).
The 27 checks of `2026-12-16-erc-behaviour-tests.json` (`c3eeb13`) ran before E's WOTS+ run.

- A, an entry changed after an ECDSA-break notice without surviving authentication: each forged
  change, a new key written with the broken key and then a removal leaving only X-Wing, pauses
  payments. When the registry shows the trusted entry again, payments resume, and the forger never
  got one. The earlier `2026-11-30-erc-behaviour-tests.json` ran `ade613c`'s rule, which accepted
  removals
- B, one of three canaries claimed by its own poster: no wallet denies the suite, and senders
  still pay under it
- C, all three claimed: every wallet denies the suite; the rest of the wallet state, the account
  nonces and the receiver's entry are unchanged
- D, crafted X-Wing ciphertexts under a flagged implementation: none is decapsulated, as the
  decapsulation counter shows; all are kept with a genuine payment, and the other suite is still
  scanned. Once a fixed implementation ships, the genuine payment is found and the crafted ones
  are skipped
- E, a receiver listing spending scheme `0x02`, run once per validator: its version 2 entry lists
  `0x02` then `0x01`, and X-Wing then ML-KEM-1024 (2,865 bytes, 10,107,659 gas). The sender paid
  under X-Wing at the account address, which had no code yet, and the receiver found the payment
  under `0x02` and opened its note. With the account's replaceable secp256k1 signer
  (`contracts/FrameAccount.yul`), one frame transaction (196,497 gas), paid by the account,
  deployed it, verified the stealth key and rotated the validator to another secp256k1 key; the
  stealth key was then refused and the new key authorized a transfer. With the WOTS+ validator
  ([below](#the-wots-validator)), one frame transaction (10,183,356 gas) deployed the account,
  verified the stealth key, rotated it to WOTS+ one-time keys and wrote the account's registry
  entry. An update signed by the old ECDSA key was refused, both as a frame transaction and
  through `registerKeysOnBehalf`, where the account answered `0xffffffff` to EIP-1271. One-time
  key 0 then replaced the entry with ML-KEM-1024 alone (1,015,540 gas). Sent again, that
  transaction was refused as already known; its signature in a new transaction, and a new
  signature by key 0, were refused by the validator. Key 1 then authorized two transfers
- F, keys off chain: registering the 31-byte commitment to X-Wing then ML-KEM-1024 cost 129,605
  gas, against 9,996,600 for another receiver's full 2,825-byte entry on the same chain (9,996,612
  in scenario 1). The 31 bytes sit in one storage slot with their length (low byte 62), and the
  data slot `keccak256(slot)` is empty. With no matching meta, the sender did not use the entry;
  it refused another receiver's meta, took the receiver's own, delivered as `st:eth:0x...`, and
  paid under X-Wing, and the receiver found the payment. A new commitment, to ML-KEM-1024 then
  X-Wing, cost 31,685 gas; the sender then refused the old meta it still held and paid from the
  new one under ML-KEM-1024

### The WOTS+ validator

`contracts/WotsValidator.yul` verifies WOTS+ one-time signatures over keccak256, and `src/wots.rs`
makes them. `FrameAccount.yul` delegates to the validator when no secp256k1 signer matches in a
VERIFY frame, and for selectors it does not know; its secp256k1 paths run the same instructions as
before. The devnode puts the validator in genesis at `0x...8141a1`.

- n = 32 bytes, w = 16, len1 = 64, len2 = 3 and len = 67 (RFC 8391 Section 3.1.1). A signature
  is the key's public seed and 67 chain values, 2,176 bytes, carried as an ARBITRARY signature
  entry with an empty msg (100 gas of signature validation)
- the hash is SPHINCS+'s simple tweakable hash, the form FIPS 205 standardizes, with keccak256:
  `F(P, ADRS, X) = keccak256(P || ADRS || X)`, with a public seed `P` per key and FIPS 205's
  32-byte address `ADRS`. The signed digest is `keccak256(P || ADRS(16) || commitment || sigHash)`
- the sources claim 256 bits of classical and 128 bits of quantum security for WOTS+ with n = 32
  (RFC 8391 Section 5; FIPS 205 Table 2 uses n = 32 and lg w = 4 for its category 5 sets), with
  the hash modeled as a random function; unverified here. The account also relies on keccak256
  over the signature hash, as every scheme that signs it does: if an attacker can choose what the
  account signs, a collision costs 2^128 classically and about 2^85 quantum queries (Brassard,
  Hoyer and Tapp, 1998), which Bernstein (2009) argues costs no less than the classical attack
- the account's key slot holds one 32-byte commitment to the current public key. The VERIFY
  frame approves only when the next frame is a SENDER frame calling `wotsAdvance(next)` on the
  account with flags 0, value 0 and at least 20,000 execution gas, and no frame is POST_TX. The
  signature hash covers that frame, so every approved transaction moves the commitment to the
  next key, and a spent key's commitment is gone. VERIFY frames are static, so the write happens
  in the next frame (10,945 gas)

Gas of each frame, from `2026-12-16-erc-behaviour-tests-2.json`:

| Transaction | Frame | Execution gas used (limit) | State gas used |
|---|---|---|---|
| the one transaction, 10,183,356 gas | deploy | 27,248 (60,000) | 142,290 |
| | self_verify, secp256k1 stealth key | 5,599 (30,000) | 0 |
| | `wotsEnable`, rotate to WOTS+ | 3,699 (30,000) | 0 |
| | `registerKeys`, 2,825-byte entry | 1,126,216 (8,000,000) | 8,812,800 |
| update by key 0, 1,015,540 gas | self_verify, WOTS+ | 68,405 (99,900) | 0 |
| | `wotsAdvance` | 10,945 (20,000) | 0 |
| | `registerKeys`, 1,606-byte entry | 1,114,981 (8,000,000) | 0 |
| control by key 1, 167,760 gas | self_verify, WOTS+ | 69,909 (99,900) | 0 |
| | `wotsAdvance` | 10,945 (20,000) | 0 |
| | two transfers | 3,000 each (30,000) | 0 |

The update's intrinsic execution gas was 75,093, and its calldata floor 266,133.

The VERIFY frame fits EIP-8141's public-mempool limits. The wallet sets its execution limit to
99,900, which with the signature's 100 gas is `MAX_VERIFY_GAS`, 100,000, and the validation prefix
is the recognized `[self_verify]` with no state gas. Its gas depends on the digest: each chain
runs its 15 - d_i steps in unrolled blocks of 8, 4, 2 and 1 steps, costing 613, 317, 177 and 79
gas. The wallet's model of it (`frame::wots_verify_gas`) gave the gas each WOTS+ VERIFY frame
used, to the unit: 68,405 for 480 chain steps and 69,909 for 495. Over all digests, for a
three-frame transaction, the model gives a mean of 70,533 and a most of 108,805, for the all-zero
digest, so the worst case does not fit. A digest needs more than 99,900 with probability
6.615e-29; the wallet then lowers the limit by one, which changes the signature hash and the
digest, and checks again before it signs anything.

The VERIFY frames also keep the EIP's validation trace rules as `chain/devnode.py` reads them:
they read only the account's own storage (slots 1 and 0), their GAS opcodes stand right before a
DELEGATECALL, and the trace found no violation in the WOTS+ run's three validation prefixes.

Thus the rotation fits one frame transaction, and verification fits the VERIFY frame for every
digest but a fraction of 6.6e-29, which the wallet steers around before signing. This is the
devnode's reading of the EIP, at execution-specs `21f50fe`; no client mempool has run it.

### What would show the claim wrong

We fixed the claim, and what would show it wrong, before the work. The claim is that swapping the
KEM needs only the new suite's KEM and its correctness test, with the SAP code and its checked
proof unchanged, and that falling back needs no transaction from the receiver.

| Would show it wrong | Result |
|---|---|
| a differential trace differs | no |
| scenario 2 needs a receiver transaction | no |
| scenario 3 changes code outside the new suite and the suite list | no |
| scenario 4 is accepted | no |
| scenario 6's forged registry write is accepted | no |

### Caveats

- the chain is the execution specification (`chain/`). Gas follows the bogota fork
  at execution-specs `21f50fe`, with EIP-8037's state gas: every payment to a fresh stealth address
  pays 183,600 state gas for the new account, so no figure here is mainnet's
- no mempool runs here. The mempool statements in scenarios 6 and 7 are the EIP's structural
  rules checked statically (`FrameTx::mempool_static_check`) and its trace rules read off the
  account's code. Behavior test E also checks the trace rules on the devnode's trace of each
  validation prefix (`chain/README.md`, The mempool rules), which flags and rejects nothing
- a WOTS+ key signs once. `KeyChain` never signs twice with one index, so a WOTS+ transaction that
  is dropped before it is mined leaves the account's commitment at a key the wallet has spent, and
  replacing a pending transaction, for a fee bump, would sign twice with one key. Nothing here
  handles either case
- post-quantum viewing keys in ERC-6538 are expensive at bogota's state-gas price: about 10M gas
  for the 2.8 KB entry of the ERC's two suites, and 42M for the 12 KB entry with the candidate. A
  version 3 commitment takes one slot instead (test F, 129,605 gas)
- the wallet stores no viewing key. `Receiver::from_seed` derives each from a 32-byte seed with
  SHAKE256 and keeps it in memory. A wallet or a scanning service that stores the seed or a
  viewing key has to authenticate it, with an AEAD or a MAC under a key stored apart from it, and
  check it before the first scan. Someone who can overwrite a stored X-Wing seed, or the secret
  part of a stored ML-KEM key, and who sees whether the scan still finds a payment they sent,
  learns one bit of the key per scan, and FIPS 203's hash check does not cover that part
  (`spec/kem/rust/README.md`, "The caller's rules"). A stored seed can also be checked by
  deriving the public keys again and comparing them with the receiver's registry entry
