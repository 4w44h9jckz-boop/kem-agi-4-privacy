# bench: KEM benchmarks, the census and the derived costs

`bench/data/` measures and collects, and `bench/analysis/` derives; nothing here is proved or
tested. Every script writes a dated JSON record to `bench/results/` with its commit, command and
inputs, and never overwrites one. The commands to re-run them are below the list.

- `bench_kems.py` runs liboqs 0.16.0's `speed_kem` and, through `ecdh_speed.c`, X25519 and
  secp256k1 ECDH: `2026-11-26-bench-kems.json`
- the two census scripts count ciphertexts on mainnet through Blockscout, and Railgun's tree size
  by `eth_call`: `2026-11-26-erc5564-announcements.json` (296 announcements),
  `2026-11-26-privacy-ciphertext-census-umbra.json` (25,556) and
  `2026-11-26-railgun-commitment-tree-size.json` (at most 316,091 Railgun leaves)
- `count_rnd_archive.py` counts the messages in a checkout of ethereum/eth-rnd-archive since a
  date, per channel, and lists the messages in the post-quantum channels that match encryption,
  stealth-address, shielded-pool, KEM or "pqai" patterns, without author names:
  `2026-12-10-rnd-archive-pq-count.json` (archive commit `920606d`, since 2026-11-01)
- `kem_privacy_costs.py` derives each KEM's download, scan time, calldata, blob share and registry
  gas into `2026-11-30-kem-privacy-costs.json` (commit `40a0570`), and
  `kem_best_worst_excluding.py` the best and worst cases without Classic McEliece, which has no
  unconditional anonymity proof, into `2026-11-30-kem-best-worst-without-classic-mceliece.json`
  (same commit)
- `hidden-suite/` measures an envelope with no suite id, its ciphertext padded to 1,568 bytes,
  scanned by trying each listed suite, against today's: bytes, scan time, checks on 20,000
  payments, and two tests that tell the suites apart from the padded bytes:
  `2026-12-16-hidden-suite.json` (commit `0afc608`), and again on an otherwise idle machine in
  `2026-12-16-hidden-suite-2.json` (commit `13ffd48`), after PLAN 16.1 and 16.2 changed `kem-ct`
  in `2026-12-22-hidden-suite.json` (commit `24934bc`), and with the wallet's scan of today's
  envelope on prepared viewing keys in `2026-12-23-hidden-suite.json` (commit `4e71682`). Its
  README gives the results and the command

The four records of 2026-11-26 were collected by the same scripts before this repository existed,
so their `commit` names that workspace (`8ae98b7`, and `abc5932` for Umbra). The post's tables
round the derived records, e.g. ML-KEM-768's scan is 12.568 microseconds, and its download at a
million entries a day 1,114.85 MiB. The timings come from one shared cloud machine, so read them
as a scale.

```bash
python3 bench/data/bench_kems.py <liboqs-build-dir> 5a1a854
python3 bench/data/fetch_privacy_ciphertext_census.py umbra     # or railgun-state; and fetch_erc5564_announcements.py
python3 bench/analysis/kem_privacy_costs.py
python3 bench/analysis/kem_best_worst_excluding.py bench/results/<date>-kem-privacy-costs.json Classic-McEliece
python3 bench/data/count_rnd_archive.py <eth-rnd-archive checkout> 2026-11-01 bench/results/<date>-rnd-archive-pq-count.json
```

`2026-12-03-kem-swap-drill.json` is a byte-for-byte copy of the dry run's record, kept here so the
appendix's third table has its source in this repository. The drill ran in the `kohaku-rs` fork,
branch `experiment/kem-swap-drill`, where the record was committed at `b5ba40a`. Its `commit`
field, `4ad502e`, is that repository's commit, which pins this repository's wallet at `bee85d7`.
`2026-12-17-kem-swap-drill.json` is a byte-for-byte copy of the second run's record, committed in
the fork at `937ed24`. Its `commit` field, `f681525`, is the fork's commit. That run lists every
announcement and registry entry under the drill's delivery profile.
`2026-12-21-kem-swap-drill.json` is the record of a third run, at the fork's `937ed24`, under the
profile's current id. `background/kohaku-drill.md` describes the three runs.
