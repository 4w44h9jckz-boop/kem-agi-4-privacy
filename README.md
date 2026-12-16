# KEM agility for privacy protocols

Companion repository for a post on KEM agility for privacy protocols: swapping the KEM that
carries a secret from a sender to a receiver, quickly and without a new circuit or contract, and
keeping its ciphertexts out of centralized and permanent storage as a hedge for when a KEM breaks.

## What this repository adds

The Ethereum standards surveyed in `STATE-OF-KEM-AGILITY.md` tie each KEM to a scheme of its own.
ERC-5564 specifies one scheme per `schemeId`, ERC-6538 keeps one entry per registrant and scheme,
with no order across schemes, and ERC-8441 adds one post-quantum scheme, so a later KEM needs
another ERC and a new entry from every receiver. This repository adds:

- a draft standard for KEM agility in a privacy protocol (`erc/`): suite ids, the receiver's
  ordered list of suites in one registry entry, the sender's deny list and pause rule, canaries
  that signal a break from the chain alone, and an envelope that binds the suite id into the key
  derivation. It comes with conformance vectors (`erc/assets/vectors/`), a reference
  implementation (`wallet/`) and nine behavior tests.
- dry runs of a swap that anyone can re-run: one receiver from prepare to retire, on a chain with
  EIP-8141 frame transactions; a KEM swap inside Railgun, with the post-quantum ciphertext in its
  memo and its circuit and contracts unchanged; and 100 receivers leaving a broken suite, in a
  fork of Kohaku's `kohaku-rs`, where the 90 prepared receivers send no transaction.
- machine-checked proofs about the suites and the protocol around them: every payment is found
  and spendable under any deny list (`spec/lean/`); X-Wing's IND-CCA from either half and its
  ANO-CCA from stated assumptions on ML-KEM-768, in the classical random oracle model; and the
  unlinkability of one stealth payment from the suite's IND-CCA and ANO-CCA (`spec/vcvio/`).
- a Lean specification of ML-KEM and X-Wing that a faster implementation can later be proved
  against (`RefinesOn` in `spec/kem/KemSpec/Refine.lean`), and `kem-ct`, Rust printed from Lean
  programs. Lean proves those programs constant time in its leakage model, with encapsulation's
  timing independent of the receiver's public key except with probability 2^-261.24 per matrix
  entry, and proves that they compute the specification on every input where each matrix entry
  samples within 1,029 SHAKE128 blocks, which an entry exceeds with probability 2^-275,393.57.
  libcrux (F*), SymCrypt (Lean) and Jazzline (EasyCrypt) verify ML-KEM or X-Wing code too; here
  the specification, both proofs and the code come from one Lean development. The printer from
  Lean to Rust has no proof, so its output is tested against the programs and six other
  implementations.
- re-runs of those projects' published proofs, and a census of the ciphertexts that ERC-5564,
  Umbra and Railgun have already stored on Ethereum, each with its record in `bench/results/`.

Nobody outside this repository has reviewed this work yet. The KEMs, X-Wing's combiner and stealth
addresses themselves come from the works cited in the report.

- `STATE-OF-KEM-AGILITY.md`: a report on where KEM agility for privacy protocols stands in
  December 2026: deployments, standards, proofs, implementations, the dry runs here and what is
  open
- `POST.md`: the post's draft, copied from the authors' working copy; its link goes here once it
  is published
- `APPENDIX.md`: the draft of an appendix post on the KEM swap dry runs
- `erc/erc-agile-kem-suites.md`: an ERC draft for agile KEM suites, not filed
- `spec/TUTORIAL.md`: the Lean specification and its proofs, for a reader new to Lean
- `spec/kem/`: KEM specifications and constant-time programs in Lean, with a proof that the
  ML-KEM and X-Wing programs compute their specifications, and the Rust the wallet runs, printed
  from those programs; `spec/kem/REVIEW.md` is the place to start
- `audit/`: for an auditor, from the cited papers to the wallet's bytes: each claim with its
  proof, code and records, where one layer meets the next without a proof, what the results rest
  on, and where to look first
- `background/`: notes on stealth addresses, KEMs, the earlier post-quantum proposals, what
  others have deployed and the tools used here, so the rest can be read without other sources
  open; start at its README

Each directory's README walks through its part. The plan lives on the `PLAN` branch, which is
never merged.

## Status

| Part | Where | Status |
|---|---|---|
| the post | `POST.md` | draft |
| the ERC draft: a core for any privacy protocol (Sections 1 to 9) and an ERC-5564 profile (Section 10) | `erc/erc-agile-kem-suites.md` | not filed |
| its reference implementation, vectors and behavior tests | `wallet/`, `erc/assets/vectors/` | suites `0x01` X-Wing and `0x03` ML-KEM-1024, with the candidate `0x02` skipped as unknown (built only behind the `candidate` feature); spending schemes `0x01` and `0x02`; meta-address versions 1 to 3; all nine behavior tests pass; vectors generated at `1f12ffc`; X-Wing pinned at draft-06, whose test vectors draft-11 shares |
| KEM benchmarks: liboqs 0.16.0, X25519, secp256k1 ECDH | `bench/data/` | measured 2026-11-26 |
| ciphertexts already on mainnet: ERC-5564, Umbra, Railgun | `bench/data/` | collected 2026-11-26 |
| per-KEM costs, best and worst | `bench/analysis/` | derived |
| the SAP specification, generic in the KEM, with the ERC's lists | `spec/lean/` | Lean 4.36.0, standard axioms only: every payment found and spendable under any deny list, the pause rule, non-interference, both spending schemes, the commitment check; a fourth suite added with 19 lines in one file |
| the suites' privacy terms, on VCVio | `spec/vcvio/` | X-Wing's IND-CCA proved from either half and its ANO-CCA from its IND-CCA and a strong form of ML-KEM-768's anonymity, or from ML-KEM-768's anonymity with a plaintext-checking oracle and the collision resistance of ML-KEM's shared-secret derivation, in the classical random oracle model; SAP unlinkability of one payment proved for suites in the standard model and for X-Wing's in the random oracle model; ML-KEM-768's open anonymity bounded by its IND-CCA, ANO-CCA and rejection pseudorandomness, the last assumed, and both proved on paper by Bao and Pan (ePrint 2026/396); ML-KEM's terms cited (`bench/results/2026-12-12-lean-spec-check.json`, `80cbb4c`) |
| KEM specifications and constant-time programs, on core Lean | `spec/kem/` | ten families (ML-KEM, X25519 and X-Wing, NTRU, sntrup761, Kopis and Xiphos, CSIDH, FrodoKEM, HQC, Classic McEliece, BIKE), each with an executable specification checked on vectors and a constant-time program with a theorem per parameter set, from a checker proved sound; the ML-KEM-512, -768 and -1024 and X-Wing programs proved to compute their specifications on every input where each matrix entry samples within 1,029 SHAKE128 blocks; 1,545 theorems on the three standard axioms, none with `sorry` (`bench/results/2026-12-15-kem-ct-families-2.json`, `75113cf`). Not proved: the input checks, the other families' correctness, and the C and Rust printers |
| `kem-ct`, the Rust printed from the ML-KEM-768, ML-KEM-1024 and X-Wing programs | `spec/kem/rust/` | runs the wallet's suites `0x01` and `0x03`; tested against the Lean interpreter, the vectors, 1,000 random rounds per KEM against libcrux and memcheck with secrets undefined (`bench/results/2026-12-15-kem-ct-rust.json`, `c722a44`). Not reviewed outside this repository |
| KEM swaps in a wallet, scenarios 1 to 8 | `wallet/`, `chain/` | all pass |
| a local chain with EIP-8141 frame transactions | `chain/` | the execution specs at `21f50fe`, behind JSON-RPC |
| a KEM swap in Railgun, scenarios 1 to 7 | `railgun/` | all pass, on Railgun's contracts at `36bcf5e`, fetched and never copied |
| the end-to-end run, prepare to retire | `wallet/src/bin/e2e.rs`, `railgun/e2e-leg.mjs` | all pass, SAP and Railgun on one chain |
| a dry run: 100 receivers leave a broken suite | [`kohaku-rs`, `experiment/kem-swap-drill`](https://github.com/4w44h9jckz-boop/kohaku-rs/tree/experiment/kem-swap-drill/crates/kem-swap-drill) | all 17 checks pass: no transaction from the 90 prepared receivers, one each from the 10 others, and the attacker reads the 100 payments made before the deny and none after (`bench/results/2026-12-03-kem-swap-drill.json`, copied from the fork, run at its `4ad502e`; `background/kohaku-drill.md`). Upstream is MIT; no pull request opened |

## Reproduce

Every script writes a dated JSON file to `bench/results/` with the commit, the command and its
inputs, and never overwrites an earlier one.

- KEM benchmark: build liboqs at tag 0.16.0 (commit `5a1a854`) with its `tests/speed_kem`, then
  `python3 bench/data/bench_kems.py <liboqs-build-dir> 5a1a854 [seconds]`. It also needs OpenSSL
  and a C compiler for `ecdh_speed.c`.
- census: `python3 bench/data/fetch_erc5564_announcements.py`, and
  `python3 bench/data/fetch_privacy_ciphertext_census.py umbra` (or `railgun`, `railgun-state`),
  through Blockscout's public API.
- costs: `python3 bench/analysis/kem_privacy_costs.py`, then
  `python3 bench/analysis/kem_best_worst_excluding.py bench/results/<kem-privacy-costs>.json Classic-McEliece`.
- specification: `cd spec/lean && lake build` with Lean 4.36.0, and `lake env lean Axioms.lean`
  for each theorem's axioms. `python3 spec/check_spec.py [path-to-lake] --swap 75ec0de --privacy --erc-swap 346722b`
  runs both layers, checks the output and the axioms, and records the result.
- KEM programs: `cd spec/kem && lake build` with Lean 4.36.0 (core only, no Mathlib), then
  `python3 check.py lake` for the generated files and records. `python3 record.py ...` runs every
  vector check and both C printings and records the result; `python3 rust/record.py <vector root>`
  does the same for `kem-ct` (`spec/kem/REVIEW.md`, "How to check it again").
- local chain: `chain/setup.sh` installs the execution specs (branch `devnets/frames/1`, commit
  `21f50fe`) into a venv, and `chain/test_devnode.py` checks the node.
- wallet, in `wallet/` with Rust and the chain's venv: `cargo test --release`;
  `cargo run --release --bin measure` (suites); `cargo run --release --bin scenarios` (PLAN.md
  section 4); `cargo run --release --bin e2e` (section 5);
  `python3 wallet/scripts/differential.py [path-to-lake]` (the crate against Lean's trace).

## Notes on the data

- the inputs of 2026-11-26 were collected before this repository existed, by the same scripts, so
  their `commit` names the workspace they ran in. The liboqs build path is replaced by
  `<liboqs-build-dir>`.
- the timings come from one shared cloud machine (x86-64, 2.10 GHz Xeon), so read them as a scale.
  liboqs ships only HQC's reference implementation, so HQC's times are upper bounds. secp256k1
  ECDH is timed through OpenSSL, not libsecp256k1.
- the census uses one indexer, Blockscout, without a check against a node. Railgun's count is an
  upper bound read from its commitment tree.
- Classic McEliece is measured but left out of the comparison: it has no unconditional anonymity
  proof, so it cannot be a suite for ciphertexts that hide their receiver.

## Third-party code

- liboqs (MIT) is fetched by commit (`wallet/scripts/fetch-liboqs.sh`) and built locally.
- the execution specs (CC0) are installed by commit into a venv. The ERC-5564 announcer and
  ERC-6538 registry in `wallet/contracts/` are the ERCs' CC0 reference implementations, with only
  their pragma widened.
- `erc/eip-5564.md`, `erc/eip-6538.md` and `erc/eip-8441.md` are copies of the ERCs (CC0) from
  ethereum/ERCs at `b336f7b`.
- Railgun's contracts carry `UNLICENSED` and are not included: the demonstrations fetch them at
  commit `36bcf5e` for a local deployment. Railgun's engine is MIT.
- VCVio and Mathlib (Apache-2.0) are pinned by commit in `spec/vcvio/lake-manifest.json` (VCVio
  `0ac1b41`) and fetched into the ignored `.lake/`.

## License

Apache-2.0, see `LICENSE`.
