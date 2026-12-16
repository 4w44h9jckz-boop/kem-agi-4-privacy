# Kohaku, and the KEM swap drill

The third dry run in `APPENDIX.md` ("100 receivers leave a broken suite") ran in a fork of
`kohaku-rs`, not in this repository. This note says what Kohaku is, what the drill does and where
its code and record are, so the appendix can be checked from here.

## Kohaku

[Kohaku](https://github.com/ethereum/kohaku), in the `ethereum` GitHub organization, is
privacy-first wallet tooling for using privacy protocols from a wallet.
[`kohaku-rs`](https://github.com/ethereum/kohaku-rs) (MIT) is its Rust side: crates for Tornado
Cash, ERC-4337 user operations, Merkle trees and a forking kit for tests, plus experimental
branches. Its README marks it as work in progress and unaudited. The drill lives on an
experimental branch of a fork, because it measures how a wallet built on these tools would leave a
broken KEM suite.

## What the drill does

The drill (`crates/kem-swap-drill` on branch `experiment/kem-swap-drill` of
[the fork](https://github.com/4w44h9jckz-boop/kohaku-rs/tree/experiment/kem-swap-drill/crates/kem-swap-drill))
is a single program that runs this repository's wallet as a git dependency pinned at `bee85d7`,
with the wallet's `drill` feature, and reimplements no suite. On the local chain of `chain/`, with
the ERC-5564 announcer, the ERC-6538 registry and the draft's canary contract:

| Phase | What happens |
|---|---|
| setup | 100 receivers register. 90 list an experimental suite first and X-Wing (`0x01`) second; 10 list only the experimental suite. Three posters each post a canary for it. |
| steady state | four senders pay all 100 receivers under the experimental suite, the first one each knows. |
| break | the attacker claims all three canaries. |
| detection | after each claim every sender reads the canary contract, and denies the suite once every poster it trusts has a claimed canary (the draft's N-poster rule). |
| switch | senders pay the 90 prepared receivers under X-Wing with no transaction from them, and refuse the 10 others until each registers X-Wing with one transaction. |
| harvest | the attacker reads every registry entry and tries every listed key on every announcement. |
| baseline | without agility, leaving a fixed scheme needs a new entry from every receiver; the drill posts those 100 entries under a stand-in id and counts the transactions. |

The experimental suite is `0xf3`, a Diffie-Hellman KEM over secp256k1, in the range `0xf0` to
`0xfe` that the draft keeps for experiments that must not appear on public networks (`0xf1` and
`0xf2` are Railgun's in `railgun/`). A default build of the wallet does not know it.

The drill models the break and does not perform one. The attacker gets a decapsulation oracle
that answers for `0xf3` keys only and refuses every other query. This is not a break of X-Wing,
for which the oracle never answers, or of secp256k1 discrete logarithms, which would also expose
spending keys. The drill measures what the attacker reads, not what it could steal.

## Results

The run at the fork's commit `4ad502e` (clean tree, 268 s) passed all 17 checks. Its record is in
this repository as `bench/results/2026-12-03-kem-swap-drill.json`, a byte-for-byte copy of the one
committed in the fork at `b5ba40a`.

| Metric | Measured |
|---|---|
| blocks from the last canary claim to every sender's deny / to the first X-Wing payment | 0 / 1 (0.668 s) |
| receiver transactions in the switch: 90 prepared / 10 unprepared | 0 / 10 |
| the same move from a fixed scheme | 100 transactions |
| payments under the broken suite after the deny | 0 |
| payments the attacker reads | the 100 made before the deny; none of the 100 under X-Wing |
| lines changed to add the suite: wallet / contracts / circuits | 126 / 0 / 0 |
| lines changed to add a suite to the Lean specification (`75ec0de`) | 19 |

The devnode mines one block per transaction, so "0 blocks" holds by construction: in practice the
delay is how often wallets read the canary contract. The run also does not measure the privacy
cost of being among the 10 unprepared receivers, or on a rarely used suite.

## Reproduce

In the fork, on branch `experiment/kem-swap-drill` at `4ad502e`. The wallet needs liboqs 0.16.0
sources (`wallet/scripts/fetch-liboqs.sh`, found at `LIBOQS_SRC`), and the devnode needs the
Python environment that `chain/setup.sh` makes (found at `DEVNODE_PYTHON`). Then:

```bash
cd crates/kem-swap-drill && cargo run --release
```

`PQSAP_RUN_SEED` (64 hex digits) fixes the run's accounts and keys; otherwise they are random. The
fork's `crates/kem-swap-drill/README.md` lists every check and metric. The crate declares MIT to
match upstream, and no pull request has been opened there.

## Sources

- [ethereum/kohaku](https://github.com/ethereum/kohaku) and [ethereum/kohaku-rs](https://github.com/ethereum/kohaku-rs), READMEs
- the fork's [`crates/kem-swap-drill/README.md`](https://github.com/4w44h9jckz-boop/kohaku-rs/blob/experiment/kem-swap-drill/crates/kem-swap-drill/README.md)
- `bench/results/2026-12-03-kem-swap-drill.json`
