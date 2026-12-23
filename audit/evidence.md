# Evidence

Every number and test result the claims cite is in a JSON record under `bench/results/`, with the
commit it ran on, the command and its inputs. Note that a record is evidence for the code at its
commit. `python3 audit/check.py` says, for each record below, whether the files it ran on changed
since.

## The records

| Record | Commit | What it shows | Claims |
|---|---|---|---|
| `2026-12-23-lean-spec-check.json` | `e49eff1` | `spec/lean` and `spec/vcvio` build; every listed theorem and its axioms; the pins of VCVio and Mathlib; the privacy layer's 62 terms (51 proved, 9 assumed, 2 defined) and its 1,128 declarations, each resting only on Lean's standard axioms | C1 to C7 |
| `2026-12-23-kem-ct-families.json` | `e49eff1` | `spec/kem` builds with its checks; every vector check; the theorem inventory and axioms (1,853 theorems, none on `sorryAx`, 28 on `bv_decide`'s axioms), the correctness theorems and the input checks among them, with FrodoKEM's SHAKE parameter sets (`frodo_refines`) added; the C printed from the programs under memcheck and the sanitizers | C9 to C12 |
| `2026-12-23-kem-ct-rust.json` | `12df313` | kem-ct against the Lean interpreter, the vectors and libcrux, prepared keys included; memcheck with and without the barriers; WebAssembly; speed | C9, C11, C13 |
| `2026-12-23-kem-loop-bounds.json` | `e49eff1` | the probability that SampleNTT's five blocks fall short, and the other loop bounds | C9 |
| `2026-12-10-kem-constants.json` | `b538f3b` | the constants of the specifications recomputed from their definitions | C11 (S3) |
| `2026-12-23-kem-differential.json` | `e49eff1` | the wallet's KEMs against Go, BoringSSL and noble-post-quantum, and in process against SymCrypt, Jazzline and libcrux | C11, C12 |
| `2026-12-23-wallet-suites.json` | `e49eff1` | suites `0x01` and `0x03` on kem-ct: correctness on 10,000 cases, sizes, timings | C1 |
| `2026-12-23-wallet-cargo-test.json` | `4e71682` | the wallet's 61 tests, the conformance vectors, X-Wing's draft vectors, the WOTS+ signer and the scan on prepared viewing keys among them | C3, C14 |
| `2026-12-23-vectors-regenerated.json` | `4e71682` | the conformance vectors regenerated: only their `commit` field changed | C14 |
| `2026-12-23-differential-trace.json` | `4e71682` | the wallet's protocol code against the Lean model's trace, on the toy suites | C14 (S8) |
| `2026-12-23-erc-behaviour-tests.json` | `4e71682` | the draft's behavior tests on the test chain, E with a secp256k1 and a WOTS+ validator | C3, C14 |
| `2026-12-23-wallet-scenarios.json` | `4e71682` | the swap scenarios on the test chain | C3 |
| `2026-12-23-e2e.json` | `4e71682` | the end-to-end run on the test chain | C14 |

## The wallet's records on kem-ct

We re-ran the wallet's records and `cargo test` in `wallet/` on kem-ct after suites `0x01` and
`0x03` moved to it (`c233c93`) and `1592a91`, `2f5b88c` and `c722a44` changed
`spec/kem/rust/src/lib.rs`. The first run was at `c3eeb13` (the `2026-12-16` records without a
suffix), and the second later the same day: the differential test at `a2b30ea`, the vectors at
`2d0b411` and the suites' costs at `13ffd48`, each from a clean worktree. The scenarios, the
behavior tests, the end-to-end run and `cargo test` ran again at `b69026e` on 2026-12-17 (the
`2026-12-17` records of those names), when they began to list the bytes they send for
`checklist/experiments/check.py`, with the same checks and tests. They ran again on 2026-12-21,
after the delivery profiles' ids changed with the descriptor draft's format and test D of the
behavior tests named its crafted note invalid: the scenarios, the behavior tests and the end-to-end
run at `4a307a8` and `cargo test` at `9144a57` (the `2026-12-21` records), with the same checks and
tests; gas differs from the earlier runs by tens of units, since the keys and ciphertexts in the
calldata are random. The differential trace did not run again until 2026-12-23. The differential
test, the suites' costs, `cargo test` and the vectors ran again at `24934bc` on 2026-12-22, after
PLAN 16.1 and 16.2 changed `spec/kem/rust` (the `2026-12-22` records of those names). On
2026-12-23, after the wallet's scan moved to prepared viewing keys (PLAN 16.4), the differential
test and the suites' costs ran again at `e49eff1`, and `cargo test`, the vectors, the differential
trace, the behavior tests, the scenarios and the end-to-end run at `4e71682` (the `2026-12-23`
records of those names); `cargo test` now runs 61 tests, with tests of the scan on prepared viewing
keys and of note 000003's library (PLAN 16.15) among them. Every check and test in these records
passed. The earlier records stay in `bench/results/`, and `wallet/README.md` lists them.

## Re-running

Each command runs from the repository root.

The Lean protocol model and the privacy proofs (fetches VCVio and Mathlib's cache):

```bash
cd spec/vcvio && lake update
```

```bash
python3 spec/check_spec.py "$(command -v lake)" --privacy
```

The constant-time programs, their checks and their record (the vector root is described at the
top of `spec/kem/record.py`; `spec/kem/vectors/` has the scripts that build it):

```bash
cd spec/kem && lake build && python3 check.py "$(command -v lake)"
```

```bash
cd spec/kem && python3 record.py "$(command -v lake)" ../../bench/results/DATE-kem-ct-families.json VECTORS
```

```bash
cd spec/kem && python3 analysis/bounds.py
```

```bash
cd spec/kem && python3 analysis/constants.py "$(command -v lake)"
```

kem-ct (needs valgrind, the wasm32-wasip1 target and Node):

```bash
python3 spec/kem/rust/record.py VECTORS
```

The wallet (the differential test also needs Go, Node and the sources its scripts in
`wallet/scripts/` fetch; the scenarios, behavior tests and end-to-end run need `chain/setup.sh`):

```bash
cd wallet && cargo test --release
```

```bash
cd wallet && cargo run --release --bin kemdiff -- run 1000
```

```bash
cd wallet && cargo run --release --bin measure
```

```bash
cd wallet && cargo run --release --bin erc_behaviours
```

```bash
cd wallet && cargo run --release --bin scenarios
```

```bash
cd wallet && cargo run --release --bin e2e
```

```bash
python3 wallet/scripts/differential.py "$(command -v lake)"
```
