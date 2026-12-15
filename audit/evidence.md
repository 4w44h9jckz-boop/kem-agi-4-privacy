# Evidence

Every number and test result the claims cite is in a JSON record under `bench/results/`, with the
commit it ran on, the command and its inputs. A record is evidence for the code at its commit.
`python3 audit/check.py` says, for each record below, whether the files it ran on changed since.

## The records

| Record | What it shows | Claims |
|---|---|---|
| `2026-12-12-lean-spec-check.json` | `spec/lean` and `spec/vcvio` build; every listed theorem and its axioms; the pins of VCVio and Mathlib | C1 to C7 |
| `2026-12-15-kem-ct-families-2.json` | `spec/kem` builds with its checks; every vector check; the theorem inventory and axioms, the correctness theorems among them; the C printed from the programs under memcheck and the sanitizers | C9 to C11 |
| `2026-12-15-kem-ct-rust.json` | kem-ct against the Lean interpreter, the vectors and libcrux; memcheck with and without the barriers; WebAssembly; speed | C9, C11, C13 |
| `2026-12-11-kem-loop-bounds-2.json` | the probability that SampleNTT's five blocks fall short, and the other loop bounds | C9 |
| `2026-12-10-kem-constants.json` | the constants of the specifications recomputed from their definitions | C11 (S3) |
| `2026-12-11-kem-differential.json` | the wallet's KEMs against Go, BoringSSL and noble-post-quantum, and in process against SymCrypt, Jazzline and libcrux | C11, C12 |
| `2026-12-11-wallet-suites.json` | suites `0x01` and `0x03` on kem-ct: correctness on 10,000 cases, sizes, timings | C1 |
| `2026-11-30-differential-trace.json` | the wallet's protocol code against the Lean model's trace, on the toy suites | C14 (S8) |
| `2026-11-30-erc-behaviour-tests-5.json` | the draft's behavior tests on the test chain; written from a dirty worktree | C3, C14 |
| `2026-11-30-wallet-scenarios-5.json` | the swap scenarios on the test chain | C3 |
| `2026-12-01-e2e.json` | the end-to-end run on the test chain | C14 |

## Records that predate the code they describe

When this folder was written, the wallet's protocol records ran before suites `0x01` and `0x03`
moved to kem-ct (`c233c93`), and the files they ran on have changed since:
- `2026-11-30-differential-trace.json` (`ddee102`): `spec/lean/PQSAP.lean`, `wallet/src/sap.rs`
  and `wallet/src/kem.rs` changed
- `2026-11-30-erc-behaviour-tests-5.json` (`1f12ffc`), `2026-11-30-wallet-scenarios-5.json`
  (`ced7eea`) and `2026-12-01-e2e.json` (`4decb07`): `wallet/src` changed, the suites among it

kem-ct gives the same bytes as libcrux, which those runs used (C11), so they would be expected to
pass again, but that is not shown. The last three need the test chain's Python environment
(`chain/setup.sh`), which is not installed where this folder was written. No record holds a run of
`cargo test` in `wallet/` after `c233c93`.

`2026-12-11-kem-differential.json` and `2026-12-11-wallet-suites.json` ran at `c233c93`, before
`1592a91` restructured `spec/kem/rust/src/lib.rs` into macros so that the same API could also be
built without the barriers, and `2f5b88c` and `c722a44` put the barriers on secret values only.
The default build after those changes is what `2026-12-15-kem-ct-rust.json` tests against the
vectors and libcrux; the wallet's own runs have not been repeated on it.

## Re-running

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
python3 wallet/scripts/differential.py "$(command -v lake)"
```
