# wallet: KEM swaps in a stealth-address wallet

A Rust crate that mirrors `spec/lean/PQSAP.lean`: a `Kem` trait, the stealth address protocol
(SAP) written once over it, a suite registry, and the envelope
`suite_id || kem_ciphertext || view_tag || sealed_note`. It also covers PLAN.md section 4's
scenarios on a local chain with ERC-5564's announcer, ERC-6538's registry and EIP-8141 frame
transactions.

## How it mirrors the specification

| Specification (`spec/lean/PQSAP.lean`) | Crate |
|---|---|
| `KEM`, `KEM.Correct` | `kem::Kem`, `kem::correct_at` |
| `hybrid`, `hybrid_correct` | `kem::Hybrid<K1, K2, C>` |
| `SpendScheme`, `Derive` | `sap::SpendScheme`, `sap::Derive` |
| `MetaAddress`, `Announcement`, `send`, `scan`, `stealthKey`, `metaOf` | the same names in `sap.rs`, generic in `K`, `S`, `D` |
| `AEAD`, `NoteCiphertext`, `poolSend`, `poolReceive` | `sap::Aead`, `sap::NoteCiphertext`, `sap::pool_send`, `sap::pool_receive` |
| `Agile`, `Envelope`, `agileSend` | `suite::DynSuite` (implemented once for every suite), `suite::Envelope`, `suites::SUITES` |
| the toy suites and `#eval` lines | `toy.rs`, compared with `spec/lean/Trace.lean` |

In the specification, per-suite types keep one suite's ciphertext from being decapsulated
under another's key. On bytes, the KDF binding does that job. `kem::Bound<K, ID>` hashes `K`'s
shared secret with the suite id, the receiver's public key (by digest) and the ciphertext. It is
itself a `Kem`, correct whenever `K` is, so the SAP and its checked proof apply to it unchanged.
The tweak, the view tag and the note key are three separate hashes of that bound secret
(`spend::Kdf`), so the view tag reveals nothing about the tweak.

The spend scheme is ERC-5564 scheme 1 over secp256k1. A stealth key receives at its own
address, or at the EIP-8141 frame account whose initial signer it is (`spend::frame_account_address`).
The SAP code is the same for both.

## Suites

| Id | Suite | Implementation | Envelope bytes, 52-byte note |
|---|---|---|---|
| `0x01` | X-Wing (X25519 + ML-KEM-768, draft-06) | libcrux-kem 0.0.11 over libcrux-ml-kem 0.0.12 (formally verified ML-KEM) | 1,190 |
| `0x02` | ML-KEM-768 + FrodoKEM-640-AES, combined by the specification's `hybrid` | libcrux-ml-kem 0.0.12; FrodoKEM from liboqs 0.13.0 (`oqs-sys` 0.11.0) | 10,878 |
| `0x03` | ML-KEM-1024 (added in scenario 3) | libcrux-ml-kem 0.0.12 | 1,638 |

liboqs draws its own randomness. A `randombytes` callback feeds it SHAKE256 of explicit coins
(`oqs.rs`), which makes FrodoKEM a function of its coins, as the specification's KEMs are. The
repository's benchmarks used liboqs 0.16.0, while `oqs-sys` bundles 0.13.0.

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
python3 wallet/scripts/differential.py /root/.elan/bin/lake
```

`chain/setup.sh` installs the execution specs into a venv, and `contracts/build.sh` is needed
only if the contracts change; `contracts/build/` is committed. `measure` writes
`bench/results/<date>-wallet-suites.json`. `scenarios` writes
`bench/results/<date>-wallet-scenarios.json`: it starts a fresh `chain/devnode.py` per scenario,
and any scenario numbers given as arguments run alone. `differential.py` reruns Lean's trace
and compares.

Keys come from `PQSAP_RUN_SEED` (64 hex digits) or are random. They are never printed or
recorded.

## Results

All numbers are from `bench/results/2026-11-30-wallet-suites-2.json`,
`2026-11-30-wallet-scenarios.json` and `2026-11-30-differential-trace.json`, at commit `68a3059`
with a clean worktree, on one shared 2.1 GHz Xeon.

**The specification's one hypothesis.** For each suite's KEM, decapsulating an honest
encapsulation returned the encapsulated secret on all 10⁴ random cases: 0 failures for each of
the three suites. That is evidence, not a proof. ML-KEM and FrodoKEM have small decryption
failure probabilities, which the specification's perfect-correctness model leaves out.

**Differential trace.** The specification's toy suites, run through the crate's generic SAP and
pool code on 364 fixed inputs, print exactly what Lean's `#eval` prints for the same inputs
(`tests/differential.rs`, and live in `scripts/differential.py`).

**Scan time per announcement entry** (median; parse, decapsulate, bind, derive the view tag, and
on a match derive the stealth address and open the note):

| Suite | Entry not the receiver's | Entry the receiver's |
|---|---|---|
| X-Wing | 98 µs | 204 µs |
| ML-KEM-768 + FrodoKEM-640 | 479 µs | 587 µs |
| ML-KEM-1024 | 39 µs | 144 µs |

libcrux's X-Wing recomputes the X25519 public key on every decapsulation, so its time is
dominated by two X25519 scalar multiplications.

### Scenarios (all checks pass)

1. **A payment under X-Wing, scanned and spent.** Registering an entry that lists both suites
   (12,061 bytes) cost 41,929,890 gas, almost all of it EIP-8037 state gas. Paying, which is a
   transfer plus the announcement, cost 255,814 gas. The stealth key spent the payment.
2. **Deny X-Wing, fall back.** After the sender denied X-Wing, it paid under
   ML-KEM-768 + FrodoKEM-640 (729,864 gas, a 10,831-byte envelope). The receiver's nonce and
   registry entry were unchanged, it found the new payment and the earlier X-Wing one, and with
   both suites denied the sender refused to pay.
3. **A new suite swapped in.** Commit `ce9b5f1` adds ML-KEM-1024. It changes two files: the new
   `suites/mlkem1024.rs` (74 lines: the `Kem` implementation and its correctness test) and one
   line of the suite list. A receiver listing it was paid under it, found the payment and spent it.
4. **A relabelled envelope is refused.** An X-Wing envelope re-announced as suite `0x02` or as an
   unknown id is not found. On chain, a relabel between registered suites fails at parsing,
   because the ciphertext lengths differ. `tests/relabel.rs` isolates the KDF binding with two
   suites that share a key pair and a format (`0x01` and `0x7e`): the SAP's own check refuses
   the relabel. A control without the binding passes the SAP check, and only the sealed note's
   associated data refuses it.
5. **A canary.** A challenge ciphertext under X-Wing went on chain with the keccak256 of its
   secret. A wrong secret does not claim it. Revealing the right one put X-Wing on the deny list
   of every watching wallet, from the chain alone, and their next payment used the second suite.
   A wallet trusts the canaries of posters it chooses.
6. **A stealth frame account.** A sender paid a stealth address that is a not-yet-deployed
   EIP-8141 frame account. One frame transaction, paid by the account itself, then did four
   things: it deployed the account, verified the stealth key, rotated the signing key, and wrote
   the account's new ERC-6538 entry. Two forged `registerKeysOnBehalf` calls were mined and
   reverted with `ERC6538Registry__InvalidSignature`: one signed by the rotated-out stealth key,
   one by an unrelated key. In both cases the account answered `0xffffffff` to EIP-1271, while a
   signature by the current key was accepted through the same path. The single transaction cost
   37,901,441 gas, against 37,960,041 for the same steps as three frame transactions: 58,600
   saved. Almost all of it is the state gas of the 10.8 KB entry. The transaction's validation
   prefix (deploy, then self-verify) meets the EIP's public-mempool structural rules: 92,800 of
   100,000 execution gas and 400,000 of 500,000 state gas.
7. **(optional) A canary in the account's validation.** Once the secp256k1 canary was claimed, the
   account's own VERIFY frame refused its ECDSA-signed transaction, and the chain rejected it as
   invalid (`FrameTransactionExecutionError: VERIFY frame failed`). By the EIP's mempool rules,
   that canary read is storage outside `tx.sender`, so the public mempool must reject such a
   transaction: the check can live only in a private mempool, or in the account's own storage.
   EELS implements no mempool, so this second part comes from the EIP's text, not from a run.
8. **No public-key encryption.** Two wallets shared a seed once. Payments went to PRF-derived
   addresses at indices 0, 7 and 19, and each was found by a 20-address gap-limit scan
   (44 ms, 354 ms and 900 ms of balance reads), swept, and followed by a seed ratchet on both
   sides. Each payment cost 204,600 gas, nothing was announced, and no ciphertext was published.

### The end-to-end run (PLAN.md section 5)

`cargo run --release --bin e2e` takes one receiver through prepare, pay, detect, decide, switch,
migrate and retire on one chain and one wallet state, with the Railgun legs
(`railgun/e2e-leg.mjs`) on the same chain. `bench/results/2026-11-30-e2e.json` (commit `260ea8e`,
clean worktree) records 19 checks and 18 transactions, all passing, in 51 seconds.

1. **Prepare.** The receiver's frame account registered X-Wing then
   ML-KEM-768 + FrodoKEM-640 in one frame transaction, and Railgun was deployed with a receiver
   holding `0x11` and `0x12`.
2. **Pay.** Payments under X-Wing in the SAP, and under Railgun ECDH + ML-KEM-768 in Railgun, were
   scanned and spent.
3. **Detect.** The X-Wing canary was claimed, and all three watching wallets saw it from the chain
   alone.
4. **Decide.** Each wallet denied X-Wing; no transaction was sent and no admin key exists.
5. **Switch.** The next payments used ML-KEM-768 + FrodoKEM-640 in the SAP and FrodoKEM-640 in
   Railgun, with no receiver transaction and no contract change.
6. **Migrate.** One frame transaction (4,459,759 gas) rotated the account's key and replaced its
   entry, and a forged write signed by the old key was refused.
7. **Retire.** The old X-Wing payment is still found, marked public, and nothing new arrives
   under X-Wing. No code was deployed after prepare.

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
- Storing post-quantum viewing keys in ERC-6538 is expensive at bogota's state-gas price. That
  is about 42M gas for a 12 KB entry, which the plan's section 6 alternative (a hash of a suite
  list) would avoid.
