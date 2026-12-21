# Kohaku, and the KEM swap drill

The third dry run in `APPENDIX.md` ("100 receivers leave a broken suite") ran in a fork of
`kohaku-rs`, outside this repository. In this note we say what Kohaku is, what the drill does and
where its code and record are, so that the appendix can be checked from here.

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
is a single program that runs our wallet as a git dependency pinned at `bee85d7`,
with the wallet's `drill` feature, and reimplements no suite. On the local chain of `chain/`, with
the ERC-5564 announcer, the ERC-6538 registry and the draft's canary contract:

| Phase | What happens |
|---|---|
| setup | 100 receivers register. 90 list an experimental suite first and X-Wing (`0x01`) second, and 10 list only the experimental suite. Three posters each post a canary for it |
| steady state | four senders pay all 100 receivers under the experimental suite, the first one each knows |
| break | the attacker claims all three canaries |
| detection | after each claim every sender reads the canary contract, and denies the suite once every poster it trusts has a claimed canary (the draft's N-poster rule) |
| switch | senders pay the 90 prepared receivers under X-Wing with no transaction from them, and refuse the 10 others until each registers X-Wing with one transaction |
| harvest | the attacker reads every registry entry and tries every listed key on every announcement |
| baseline | without agility, leaving a fixed scheme needs a new entry from every receiver, and the drill posts those 100 entries under a stand-in id and counts the transactions |

The experimental suite is `0xf3`, a Diffie-Hellman KEM over secp256k1, in the range `0xf0` to
`0xfe` that the draft keeps for experiments that must not appear on public networks (`0xf1` and
`0xf2` are Railgun's in `railgun/`). A default build of the wallet does not know it.

The drill models the break and does not perform one. The attacker gets a decapsulation oracle
that answers for `0xf3` keys only and refuses every other query. This models neither a break of
X-Wing, for which the oracle never answers, nor one of secp256k1 discrete logarithms, which would
also expose spending keys. The drill measures what the attacker reads, and does not measure what it
could steal.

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

A second run at the fork's `f681525` (clean tree, 287 s) passed the same 17 checks and an 18th
that compares it with the first record and finds no difference. It ran under the delivery profile
`checklist/experiments/profiles/kohaku-drill.json` (the wallet's profile with the drill's suite
`0xf3` as default and X-Wing as backup) and lists every announcement and registry entry on the
chain. `checklist/experiments/check.py` reads the 200 announcements and 110 entries as valid under
the profile, and the fixed-scheme baseline's 100 entries, under its stand-in scheme id, as outside
it. Its record is `bench/results/2026-12-17-kem-swap-drill.json`, a copy of the one committed in
the fork at `937ed24`.

A third run at the fork's `937ed24` (clean tree, 264 s) passed the same 18 checks. It ran after the
delivery descriptor drafts' follow-up, which changed the profile's text and so its id, and its
record is `bench/results/2026-12-21-kem-swap-drill.json`.

The devnode mines one block per transaction, so "0 blocks" holds by construction, and in practice
the delay is how often wallets read the canary contract. The run also does not measure the privacy
cost of being among the 10 unprepared receivers, or on a rarely used suite.

### The sweep

At the fork's `bf04163` the drill takes the ship delay of the backup suite and the canary read
interval as parameters, both in blocks. The delay applies to every wallet that lacks the backup:
the 4 senders and the 10 unprepared receivers. Sender `s` reads the canary contract after every
block `b` with `b mod k = floor(s * k / 4)`. A third input says what a sender that has seen the
break does before its backup ships: `refuse` is the wallet's rule, which denies the suite on the
read and refuses while no other suite is known; `pay` keeps paying under the broken suite until
the backup ships. Senders pay one receiver per block until every receiver has been paid under
X-Wing. The run with a fixed seed (clean tree, 3,074 s) passed every check in 15 settings and is
in this repository as `bench/results/2026-12-16-kem-swap-drill-sweep.json`, a copy of the one
committed in the fork at `8ef8ce7`. With no delay and a read every block, an 18th check compared
it with the `4ad502e` record and found no difference outside gas, wall-clock time and code
hashes; the registry's code hash follows from its address, which follows from the seed.

| Until shipped | Ship delay | Read every | After the last claim: under the broken suite / all | Refused attempts to prepared receivers | Last receiver paid under X-Wing, blocks after the claim |
|---|---|---|---|---|---|
| refuse | 0 | 1 / 10 / 100 | 0/100, 3/103, 53/153 | 0, 0, 0 | 110, 113, 163 |
| refuse | 10 | 1 / 10 / 100 | 0/100, 3/103, 53/153 | 10, 7, 0 | 120, 120, 163 |
| refuse | 100 | 1 / 10 / 100 | 0/100, 3/103, 53/153 | 90, 87, 37 | 210, 210, 210 |
| pay | 10 | 1 / 10 / 100 | 10/110, 14/114, 53/153 | 0, 0, 0 | 120, 124, 163 |
| pay | 100 | 1 / 10 / 100 | 100/200, 103/203, 153/253 | 0, 0, 0 | 210, 213, 263 |

The attacker read every payment under the broken suite, the 100 before the break among them, and
none under X-Wing, in every setting. The prepared receivers sent no transaction in any setting.
The counts hold at one payment per block, with four senders and one delay for every wallet. The
seed fixes accounts and receiver keys, while canary keys and encapsulation randomness come from
the operating system, so bytes and gas vary between runs, and counts and blocks do not.

## Reproduce

Run it in the fork, on branch `experiment/kem-swap-drill` at `4ad502e`. The wallet needs liboqs
0.16.0 sources (`wallet/scripts/fetch-liboqs.sh`, found at `LIBOQS_SRC`), and the devnode needs
the Python environment that `chain/setup.sh` makes (found at `DEVNODE_PYTHON`). Then:

```bash
cd crates/kem-swap-drill && cargo run --release
```

The run under the delivery profile, on the same branch at `f681525`, from a checkout of this
repository:

```bash
cd crates/kem-swap-drill && cargo run --release -- --profile <this repository>/checklist/experiments/profiles/kohaku-drill.json
```

The sweep, on the same branch at `8ef8ce7`:

```bash
cd crates/kem-swap-drill && cargo run --release -- --seed 0000000000000000000000000000000000000000000000000000000000000107 --ship-delay 0,10,100 --read-interval 1,10,100 --until-shipped refuse,pay
```

`PQSAP_RUN_SEED` (64 hex digits) fixes the run's accounts and keys, and without it they are
random. The fork's `crates/kem-swap-drill/README.md` lists every check and metric. The crate
declares MIT to match upstream, and no pull request has been opened there.

## Sources

- [ethereum/kohaku](https://github.com/ethereum/kohaku) and [ethereum/kohaku-rs](https://github.com/ethereum/kohaku-rs), READMEs
- the fork's [`crates/kem-swap-drill/README.md`](https://github.com/4w44h9jckz-boop/kohaku-rs/blob/experiment/kem-swap-drill/crates/kem-swap-drill/README.md)
- `bench/results/2026-12-03-kem-swap-drill.json`
