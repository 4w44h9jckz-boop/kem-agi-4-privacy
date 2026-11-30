# KEM agility for privacy protocols: companion repository

Measurements, data, a formal specification and demonstrations for a post on KEM agility for
privacy protocols: swapping the key encapsulation mechanism (KEM) that carries a secret from a
sender to a receiver, quickly and without a new circuit or contract, and keeping its ciphertexts
out of centralized and permanent storage as a hedge for when a KEM is broken. The post's draft is
`POST.md`; its link is added here when it is published.

The plan for this repository lives on the `PLAN` branch, which is never merged.

## Status

| Part | Where | Status |
|---|---|---|
| The post | `POST.md` | draft, not yet published |
| KEM benchmarks (liboqs 0.16.0, X25519, secp256k1 ECDH) | `bench/data/bench_kems.py`, `bench/data/ecdh_speed.c` | measured 2026-11-26 |
| Ciphertexts already on mainnet (ERC-5564, Umbra, Railgun) | `bench/data/fetch_erc5564_announcements.py`, `bench/data/fetch_privacy_ciphertext_census.py` | collected 2026-11-26 |
| Per-KEM costs, best and worst | `bench/analysis/kem_privacy_costs.py`, `bench/analysis/kem_best_worst_excluding.py` | derived here |
| PQ-SAP specification, generic in the KEM | `spec/lean/` | checked by Lean 4.36.0, standard axioms only |
| Swaps in a wallet, scenarios 1–8 | `wallet/`, `chain/` | built; every check passes (`wallet/README.md`) |
| A local chain with EIP-8141 frame transactions | `chain/` | the execution specs at `21f50fe`, behind JSON-RPC |
| A KEM swap in Railgun | `railgun/` | planned |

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
  for the axioms each theorem rests on. `python3 spec/check_spec.py [path-to-lake]` runs both,
  checks the `#eval` output and the axioms, and records the result in `bench/results/`.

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

- liboqs (MIT) is built by the user and not included.
- Railgun's contracts carry `UNLICENSED` and are not included. Demonstrations fetch them at commit
  `36bcf5e` for a local deployment. Railgun's engine is MIT.

## License

Apache-2.0, see `LICENSE`.
