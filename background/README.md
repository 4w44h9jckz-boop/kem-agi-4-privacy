# Background

The post, the appendix and the KEM agility draft (`erc/erc-agile-kem-suites.md`) assume a reader
who knows stealth addresses, KEMs and the post-quantum proposals before them. In these notes we
give that background, so that the repository can be read without the earlier work open next to
it. The notes summarize public sources and link each one. Nothing in this folder is proved, tested
or run, and where we measured something the notes point to its record in `bench/results/`.

## Reading order

1. `stealth-addresses.md`: ERC-5564 and ERC-6538, scheme 1 on secp256k1, view tags, and what a
   quantum computer reads from what is already onchain
2. `pq-stealth-schemes.md`: the post-quantum schemes numbered 1 to 6 in a public ethresear.ch
   series, ERC-8441's scheme 3 in detail, and how the draft here builds on it
3. `kems.md`: what a KEM is, IND-CCA and anonymity, ML-KEM, X-Wing and the KEMs off structured
   lattices, what is known about their anonymity, and why agility
4. `spending.md`: why the KEM protects who was paid and does not protect the funds, the draft's
   two spending schemes, post-quantum signatures for spending, and what accounts can do today
5. `frame-transactions.md`: EIP-8141, why `chain/` and `wallet/` use it, and what public testnet
   experiments found
6. `kohaku-drill.md`: Kohaku, and the dry run with 100 receivers that ran outside this
   repository
7. `formal-verification.md`: the terms and tools behind the proof re-runs in `wallet/README.md`
   and the proofs in `spec/`
8. `pq-deployments.md`: what browsers, clouds, messengers, SSH, VPNs and OpenPGP deployed, what
   governments ask for, what blockchain and privacy projects published, and how the KEM changes
   made so far went
9. `pq-privacy-kit.md`: the parts of a post-quantum private payment protocol, after a public note
   on decomposing Zerocash and Zexe, where the KEM sits among them, and which keys rotate and what
   that buys
10. `glossary.md`: the terms of all of the above and of the draft, in one list

## What was copied in, and from where

- `erc/eip-5564.md`, `erc/eip-6538.md` and `erc/eip-8441.md` are copies of the three ERCs from
  [ethereum/ERCs](https://github.com/ethereum/ERCs) at commit `b336f7b`, unchanged. They are CC0,
  like every ERC. With them the draft's relative links (`./eip-5564.md` and the others) resolve
  in this repository
- `bench/results/2026-12-03-kem-swap-drill.json`, `2026-12-17-kem-swap-drill.json` and
  `2026-12-21-kem-swap-drill.json` are byte-for-byte copies of the drill's three records from the
  `kohaku-rs` fork (`kohaku-drill.md`)
- the ERC-5564 announcer and the ERC-6538 registry in `wallet/contracts/` are the ERCs' CC0
  reference implementations, with only their pragma widened (the root `README.md` of the
  repository, "Third-party code")

Nothing else is copied, and we wrote the notes here from their sources.

## Numbers

The numbers we measured are in `bench/results/`, each with its commit, command and inputs.
Numbers from elsewhere (ERC-8441's gas figures, the frame transaction experiments, the papers on
anonymity) are quoted with their source and were not re-run here. A source that was only partly
read, e.g. a paper's abstract, is marked as such where it is cited.
