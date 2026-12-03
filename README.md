# KEM agility for privacy protocols: companion repository

Measurements, data, a formal specification and demonstrations for a post on KEM agility for
privacy protocols: swapping the key encapsulation mechanism (KEM) that carries a secret from a
sender to a receiver, quickly and without a new circuit or contract, and keeping its ciphertexts
out of centralized and permanent storage as a hedge for when a KEM is broken. The post's draft is
`POST.md`; its link is added here when it is published. `APPENDIX.md` walks through this
repository in the post's style, and `spec/TUTORIAL.md` walks a reader new to Lean through the
specification and its proofs.

The plan for this repository lives on the `PLAN` branch, which is never merged.

## Status

| Part | Where | Status |
|---|---|---|
| The post | `POST.md` | draft, not yet published |
| An ERC for agile KEM suites in privacy protocols: a core for any protocol and a profile for ERC-5564 stealth addresses | `erc/erc-agile-kem-suites.md` | draft, not filed; split into the core (Sections 1 to 9) and the ERC-5564 profile (Section 10) at `362d162` |
| An ERC for threshold delivery of payment ciphertexts, for any privacy protocol | `erc/erc-threshold-envelope-delivery.md`, `delivery/` | draft, not filed; the ciphertext wrapped under a fresh key, the key split t-of-n and the wrapped ciphertext erasure-coded across the same servers or published, shares blinded, servers drawn by the beacon chain's shuffle under the sender's seed, in epochs; simulated in memory, all 37 checks pass (`bench/results/2026-12-03-delivery-sim-5.json`, at `9936b22`, under the draft at `c72564c`) |
| The delivery draft over real servers and a local chain | `delivery-node/` | a standalone share server, a sender and receiver client and a demo in Rust, following the draft at `c72564c` (key split, `C'` erasure-coded or published, length-prefixed pointer metadata, `retentionEpochs` 17, `maxShareBytes`): the vectors at `c3e5e32` reproduced; delivery in both placements and modes, withholding, corruption, a second suite, `maxShareBytes`, a set change, retention, harvest after a break in both placements, the pointer with or apart from the payment, and malformed bodies skipped, on the devnode with twelve servers; all 117 checks pass (`bench/results/2026-12-03-delivery-node-3.json`, at `4f9bee1`) |
| A KEM swap drill: how fast senders leave a broken suite | [`kohaku-rs` `experiment/kem-swap-drill`](https://github.com/4w44h9jckz-boop/kohaku-rs/tree/experiment/kem-swap-drill/crates/kem-swap-drill), on the wallet at `bee85d7` (suite `0xf3`, a secp256k1 DH-KEM behind the `drill` feature) | 100 receivers (90 list `0xf3` then X-Wing, 10 only `0xf3`), three canary posters; the break modelled as a decapsulation oracle for `0xf3` only, not a break of X-Wing. Last canary claim to deny: 0 blocks; to the first X-Wing payment: 1 block (0.67 s; one block per transaction on the devnode); receiver transactions in the switch: 0 for the 90 prepared, 10 for the 10 unprepared, against 100 with a fixed scheme; the attacker reads exactly the 100 payments made under `0xf3` before the deny and none after; adding `0xf3`: 126 wallet lines, 0 contract, 0 circuit (19 in Lean, `75ec0de`). All 17 checks pass (`bench/results/2026-12-03-kem-swap-drill.json` in `kohaku-rs`, at `4ad502e`). Upstream `kohaku-rs` is MIT; no upstream PR opened |
| KEM benchmarks (liboqs 0.16.0, X25519, secp256k1 ECDH) | `bench/data/bench_kems.py`, `bench/data/ecdh_speed.c` | measured 2026-11-26 |
| Ciphertexts already on mainnet (ERC-5564, Umbra, Railgun) | `bench/data/fetch_erc5564_announcements.py`, `bench/data/fetch_privacy_ciphertext_census.py` | collected 2026-11-26 |
| Per-KEM costs, best and worst | `bench/analysis/kem_privacy_costs.py`, `bench/analysis/kem_best_worst_excluding.py` | derived here |
| PQ-SAP specification, generic in the KEM, with the ERC's lists | `spec/lean/` | checked by Lean 4.36.0, standard axioms only: every payment found and spendable for any deny list, the pause rule, non-interference, both spending schemes, the commitment check; a fourth suite swapped in with 19 lines in one file |
| The ERC's suite type and privacy terms, in VCVio | `spec/vcvio/` | on VCVio `0ac1b41`: `ERCSuite` with IND-CCA and ANO-CCA as reductions to stated assumptions; the lists on it; X25519's ciphertext proved independent of the receiver's key; a hybrid in X-Wing's shape proved IND-CCA from its first half, and from its second half given the first half's C2PRI (standard model, the combiner a PRF); key-revealing ANO-CCA proved from IND-CCA and ciphertext-only anonymity, for any KEM and for the hybrid; ML-KEM's terms and X-Wing's ANO-CCA cited; X-Wing's suite record built on the random-oracle hybrid, its IND-CCA field proved from either half: from ML-KEM-768's IND-CCA alone, or from X25519's strong Diffie-Hellman and ML-KEM-768's C2PRI, up to guessing terms proved at most q/\|SS\| and q/\|F\| (classical random oracle, not the quantum one); the hybrid's ciphertext-only anonymity from its halves and SAP unlinkability stated, not proved (`spec/vcvio/README.md`, `bench/results/2026-12-03-lean-spec-check-4.json`) |
| Swaps in a wallet, scenarios 1–8 | `wallet/`, `chain/` | built; every check passes (`wallet/README.md`) |
| The ERC draft's reference implementation, conformance vectors and behaviour tests | `wallet/`, `erc/assets/vectors/` | follows `erc/erc-agile-kem-suites.md` at `1fd883a`: suites `0x01` X-Wing and `0x03` ML-KEM-1024, the candidate's `0x02` skipped as an unknown suite (implemented only behind the `candidate` feature), spending schemes `0x01` and `0x02` with version 2 meta-addresses, version 3 commitments with the meta-address delivered off chain; vectors generated at `1f12ffc` without the candidate, all eight behaviour tests pass, and a ninth for keys off chain; open: the X-Wing version to pin (`wallet/README.md`) |
| A local chain with EIP-8141 frame transactions | `chain/` | the execution specs at `21f50fe`, behind JSON-RPC |
| A KEM swap in Railgun, scenarios 1–7 | `railgun/` | built on Railgun's contracts at `36bcf5e`, fetched, never copied; the receiver's address carries the ERC's 31-byte version 3 commitment to its suite list (`railgun/README.md`) |
| The end-to-end run | `wallet/src/bin/e2e.rs`, `railgun/e2e-leg.mjs` | one chain, prepare to retire, SAP and Railgun |

## Reproduce

Every script writes a dated JSON file to `bench/results/` with the commit, the command and its
inputs, and never overwrites an earlier one.

- KEM benchmark: build liboqs at tag 0.16.0 (commit `5a1a854`) with its `tests/speed_kem`, then
  `python3 bench/data/bench_kems.py <liboqs-build-dir> 5a1a854 [seconds]`. It also needs OpenSSL
  and a C compiler for `ecdh_speed.c`.
- Census: `python3 bench/data/fetch_erc5564_announcements.py`, and
  `python3 bench/data/fetch_privacy_ciphertext_census.py umbra` (or `railgun`, `railgun-state`).
  Both read Blockscout's public API; `railgun-state` reads Railgun's tree size by `eth_call`.
- Costs: `python3 bench/analysis/kem_privacy_costs.py`, then, to leave a family out of best and
  worst, `python3 bench/analysis/kem_best_worst_excluding.py bench/results/<kem-privacy-costs>.json Classic-McEliece`.
  Both use the standard library only.
- Specification: `cd spec/lean && lake build`, with Lean 4.36.0, then `lake env lean Axioms.lean`
  for the axioms each theorem rests on. `PQSAP.lean` is the SAP generic in the KEM; `Lists.lean`
  adds the ERC's lists, the sender's choice, the scanner, the pause rule and non-interference.
  `python3 spec/check_spec.py [path-to-lake] [--swap COMMIT]` runs both, checks the `#eval`
  output and the axioms, and records the result in `bench/results/`. With `--swap 75ec0de`, it
  also records that commit's diff, the swap of a fourth toy suite, and runs `Swap.lean`. With
  `--privacy` (and `--erc-swap 346722b`), it also builds the privacy layer in `spec/vcvio/`
  (VCVio and Mathlib, see `spec/vcvio/README.md`), checks its axioms and records which terms are
  proved, assumed or open.
- Local chain: `chain/setup.sh` installs the execution specs (branch `devnets/frames/1`, commit
  `21f50fe`) into a venv; `chain/test_devnode.py` checks the node. See `chain/README.md`.
- Wallet (in `wallet/`, with Rust and the chain's venv): `cargo test --release`;
  `cargo run --release --bin measure` (suites); `cargo run --release --bin scenarios` (PLAN.md
  section 4); `cargo run --release --bin e2e` (section 5);
  `python3 wallet/scripts/differential.py [path-to-lake]` (the crate against Lean's trace).
  See `wallet/README.md`.

## Notes on the data

- The measured inputs were collected on 2026-11-26, before this repository existed, by the same
  scripts. Their `commit` field names the workspace they were collected in. In the KEM benchmark,
  the liboqs build path is replaced by `<liboqs-build-dir>`.
- One shared cloud machine (x86-64, 2.10 GHz Xeon), so the timings are a scale, not a benchmark of
  record. liboqs ships only HQC's reference implementation, so HQC's times are upper bounds.
  secp256k1 ECDH is timed through OpenSSL, not libsecp256k1.
- The census uses one indexer, Blockscout, not checked against a node. Railgun's count is an upper
  bound read from its commitment tree's state.
- Classic McEliece is measured but left out of the comparison: it has no unconditional anonymity
  proof, so it is not a suite for ciphertexts that hide their receiver.

## Third-party code

- liboqs (MIT) is built by the user and not included. The wallet fetches liboqs 0.16.0 by commit
  (`wallet/scripts/fetch-liboqs.sh`) and builds FrodoKEM-640-AES from it (`wallet/build.rs`).
- The execution specs (CC0) are installed by commit into a venv, not copied. The ERC-5564
  announcer and ERC-6538 registry in `wallet/contracts/` are the ERCs' CC0 reference
  implementations, with only their pragma widened.
- Railgun's contracts carry `UNLICENSED` and are not included. Demonstrations fetch them at commit
  `36bcf5e` for a local deployment. Railgun's engine is MIT.
- VCVio and Mathlib (Apache-2.0) are not included. `spec/vcvio/lake-manifest.json` pins them by
  commit (VCVio `0ac1b41`), and `lake update` fetches them into the ignored `.lake/`.

## License

Apache-2.0, see `LICENSE`.
