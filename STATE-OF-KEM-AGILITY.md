# The state of KEM agility for privacy protocols, December 2026

This report is for a reader who wants to know where things stand: what has been deployed, what
is standardized or drafted, what is proved and implemented, what this repository has shown, and
what is still open. It draws on public sources, read between 2026-11-26 and 2026-12-12, and on
this repository's records in `bench/results/`. Numbers from outside sources are quoted with their
source and were not re-run here; numbers from this repository name the record that holds them,
with its commit and command. A claim marked "not re-checked" was not read again in its primary
source. Nothing here has been reviewed outside this repository.

## TLDR

KEM agility means being able to swap the key encapsulation mechanism (KEM) that carries a secret
from a sender to a receiver quickly, without a new circuit or contract. This report:
- explains why private payments to strangers need a KEM ciphertext, and why a stored ciphertext
  stays exposed to any later break of its KEM
- summarizes what TLS, messaging, governments and standards bodies chose, and how earlier KEM
  changes went
- lists what blockchains and privacy protocols have published
- describes the Ethereum standards for stealth addresses and the agile suites draft in this
  repository
- gives what is known about each candidate KEM's anonymity, and which implementations are
  verified and released
- reports what the dry runs here measured, from one receiver to 100 receivers leaving a broken
  suite
- ends with the open problems and what can be done now

In short: ML-KEM, alone or in a hybrid with X25519, is the consensus KEM, and the web has mostly
moved to it. Privacy protocols are behind: their stored ciphertexts are still elliptic curve, and
apart from one chain that runs pre-standard Kyber, post-quantum encryption is in drafts and
proofs of concept. The pieces for an agile design exist and work on a local chain. What is
missing is a released, verified X-Wing for every platform a wallet runs on, a second suite that
does not rest on structured lattices and is proved anonymous, a registry whose updates survive an
ECDSA break, and an answer for where ciphertexts should be stored.

## 1. Why privacy protocols need KEM agility

A sender who pays a stranger in one pass, with no invoice and no shared key, has to publish
something derived from its fresh randomness that only the receiver's secret key can use, i.e. a
ciphertext. The argument is in `POST.md`, "Ciphertext is necessary". Stealth addresses
(ERC-5564, Umbra) and shielded pools with transfers (Railgun, Aztec) all work this way, and today
their ciphertexts are elliptic curve Diffie-Hellman values.

A ciphertext stored on a public ledger stays there. A later break of its KEM, by a quantum
computer for elliptic curves or by cryptanalysis for a post-quantum KEM (SIKE fell to "an
efficient key recovery attack on SIDH" in the fourth round of NIST's process), exposes who was
paid and what, for every ciphertext anyone kept. A swap of KEM protects only payments made after
it. Thus the hedge is to switch early, to keep the KEM where it can be swapped quickly (wallets
and registry entries, not circuits and contracts), and to leave less in permanent storage.

In the week of 2026-11-30:
- a quantum, quasi-polynomial-time algorithm was announced for "some versions of Ring- and
  Module-LWE" over the power-of-two cyclotomic rings that ML-KEM uses. Its reviewers
  ([CIRG](https://cirg.org/statements/1/)) find it "galactic" at the standardized sizes but expect
  it to improve, and recommend hybrids of "different mathematical foundations" and "agile systems
  so that individual schemes can be replaced quickly"
- an [NSA advisory](https://media.defense.gov/2026/Dec/01/2004039413/-1/-1/0/CSA_Immediate_Actions_Push_Toward_PQC.PDF)
  listed immediate actions toward post-quantum cryptography, with ML-KEM-1024 for key
  establishment in national security systems, a hybrid where one is needed, and no non-PQC
  defaults left in place

## 2. What the rest of the world chose

Details and links are in `background/pq-deployments.md`.

Almost every deployment pairs ML-KEM (FIPS 203) with an elliptic curve. On the web one TLS group,
X25519MLKEM768, carries nearly all of it: Chrome, Apple's OS 26, Go 1.24, OpenSSL 3.5, JDK 27 and
Cloudflare offer it by default, and Cloudflare reported 73% of human traffic post-quantum on
1 Dec 2026, but about 15% of the origin servers it connects to on 29 Sep 2026 (not re-run here).
OpenSSH made mlkem768x25519-sha256 its default in 10.0. Signal (PQXDH, then SPQR), iMessage PQ3,
Mullvad and OpenPGP (RFC 9980) also moved. XMTP wraps its MLS Welcome messages with X-Wing.

Two patterns carry over to privacy protocols:
- systems that encrypt to keys published for a long time went to level 5 or offer it: iMessage
  registers Kyber-1024 keys, and OpenPGP defines ML-KEM-1024+X448 next to its mandatory
  ML-KEM-768+X25519
- every system that encrypts to a published key carries the KEM's identity in the key (Signal's
  key type bytes, OpenPGP's algorithm IDs, HPKE's KEM IDs), and a change gets a new identifier

Governments agree on ML-KEM and differ on hybrids and on ML-KEM-768 against ML-KEM-1024. NIST IR
8547 (final, 27 Oct 2026) makes ML-KEM-768 the default, deprecates quantum-vulnerable public-key
cryptography after 2030 and disallows it after 2035. US Executive Order 14412 and OMB M-26-15 ask
for post-quantum key establishment in high-value systems by 31 Dec 2030. NSA's CNSA 2.0 allows
only ML-KEM-1024 (not re-checked). The EU roadmap, BSI and the UK's NCSC accept or prefer hybrids
during the transition. Two lines speak to agility: OMB asks that the scheme be "specified in
external configuration files, not compiled into the application binary", and the EU roadmap warns
that agility "must not be confused with a requirement to negotiate the cipher suite during
protocol execution", which fits a stealth payment, where nothing is negotiated.

The record of KEM changes so far is short. Chrome moved from the Kyber draft to ML-KEM in one
release and refused to offer both. Servers had to accept both while old clients updated, and RFC
10024 marked the draft codepoints obsolete in August 2026, about two years after Chrome dropped
them. OpenSSH changed its default, kept
sntrup761 and added warnings for key agreement that is not post-quantum. No deployment checked has
removed a post-quantum KEM; only classical algorithms and pre-standard drafts were removed. The
slow side is always the one that holds keys or serves others, and for a privacy protocol that is
the receiver, who has to register new keys.

## 3. Blockchains and privacy protocols

Among the projects checked, one privacy chain runs a post-quantum KEM on mainnet: Abelian, since
2022, with pre-standard Kyber768 and no elliptic curve half. Everything else is a draft, a proof
of concept, a pre-mainnet network or a plan.

| Project | Published | Status |
|---|---|---|
| Ethereum | the Ethereum Foundation aims for post-quantum security "before the end of 2027"; its roadmap is about signatures and consensus | goal |
| ERC-8441 | ERC-5564 scheme 3: ML-KEM-768 with secp256k1 | draft |
| ZKNOX, PQP Railgun | ML-KEM-768 with Railgun's ECDH on unchanged contracts, one fixed format | proof of concept on Sepolia |
| Abelian | liboqs Kyber768 behind a 4-byte KEM version | mainnet since 2022 |
| Logos | private-account contents encrypted with ML-KEM-768 and ChaCha20 onchain; chat on X-Wing | before mainnet |
| Zcash | ZIP 2005 (Final) makes funds quantum-recoverable and states that note encryption is open to harvest-now-decrypt-later; drafts for hybrid note encryption with Xiphos (a diversifiable variant of the Kopis KEM) and, for the Tachyon pool, fresh ML-KEM keys per sender | ZIP 2005 final, the rest drafts |
| Monero | the Jamtis draft uses CSIDH-1024; research issues propose other isogeny KEMs and a per-address choice of KEM (not re-checked) | research drafts |
| Firo | a post-quantum KEM "sidecar" discussed as an interim option | forum discussion |
| Aztec | "full PQ security by the end of 2027" | goal |

Signatures are further along than encryption in every project checked. The KEMs named for
encryption also differ more than on the web: ML-KEM-768 with an elliptic curve, ML-KEM-768 alone,
pre-standard Kyber768 alone, a Kopis-based hybrid, and isogenies. The Kopis-family KEMs have
specifications in `spec/kem` (section 6), but no anonymity result was checked here.

What is already stored cannot be removed. On 2026-11-26 the ledger held at most 316,091 Railgun
note ciphertexts (an upper bound read from its commitment tree), 25,556 Umbra announcements and
296 ERC-5564 announcements, all on elliptic curves except one ERC-5564 announcement under an
unregistered scheme id (`bench/results/2026-11-26-railgun-commitment-tree-size.json`,
`2026-11-26-privacy-ciphertext-census-umbra.json`, `2026-11-26-erc5564-announcements.json`;
one indexer, Blockscout, with no check against a node).

## 4. Standards for agility on Ethereum

- [ERC-5564](https://eips.ethereum.org/EIPS/eip-5564) has a `schemeId`, but the only scheme it
  specifies is secp256k1. In its one-key form the viewing key is the spending key, so a key
  recovery break of the KEM also gives the spending key; the two-key form keeps them apart.
- [ERC-6538](https://eips.ethereum.org/EIPS/eip-6538) is the registry of stealth meta-addresses,
  one per `schemeId`. Its `registerKeysOnBehalf` accepts EIP-712 ECDSA signatures, which a quantum
  computer can forge.
- [ERC-8441](https://ercs.ethereum.org/ERCS/erc-8441) adds scheme 3, ML-KEM-768 with secp256k1,
  with a 1,250-byte meta-address, 69,330 gas per announcement and 964,737 gas to register (its
  numbers, not re-run here). It is one fixed scheme, not a list.
- the agile suites draft in this repository (`erc/erc-agile-kem-suites.md`, not filed) has a core
  for any privacy protocol and an ERC-5564 profile. A one-byte suite id names the KEM, the KDF
  (SHA3-256) and the AEAD (ChaCha20-Poly1305) together. A receiver lists the suites it accepts,
  in order, in one registry entry, and a sender takes the first one it supports and has not
  denied. The envelope is `suite_id || kem_ciphertext || view_tag || sealed_note`, and a note or
  announcement commits only to its hash, so the KEM stays out of circuits and contracts. Deny
  lists are each wallet's own, with canaries as a public trigger, and an entry can hold a 31-byte
  commitment to the keys instead of the keys. Suites `0x01` (X-Wing, pinned at
  draft-connolly-cfrg-xwing-kem-06) and `0x03` (ML-KEM-1024) are defined; `0x02` (ML-KEM-768 with
  salted FrodoKEM-640) is a candidate until its anonymity is shown.

X-Wing is still an Internet-Draft. IANA's HPKE registry cites draft-06 for its KEM id, and
draft-11 has the same test vectors; the draft says to cite the RFC once there is one.

## 5. What a privacy protocol needs from a KEM, and what is known

A privacy protocol needs two properties from each KEM it plugs in (`background/kems.md`):
- IND-CCA, since a scanner decapsulates every announcement, the attacker's included
- ANO-CCA, i.e. a ciphertext does not show which registered key it was made for. FIPS 203 claims
  IND-CCA for ML-KEM, not anonymity

| KEM | IND-CCA | Anonymity |
|---|---|---|
| ML-KEM | FIPS 203 | round-3 Kyber in the QROM (Maram and Xagawa, ePrint 2022/1696), to be carried over to FIPS 203; CRYPTREC's evaluation reports it for ML-KEM under stated conditions, as ERC-8441 cites it (this repository has not read that report) |
| X-Wing | if SHA3 holds and either half holds, with ML-KEM-768's C2PRI for the X25519 branch | in the classical random oracle model, if ML-KEM-768 is IND-CCA, weakly anonymous and pseudorandom under the wrong key (Bao and Pan, ePrint 2026/396, Corollary 1); X25519's half does not depend on the receiver, so X-Wing's anonymity rests on ML-KEM-768's alone. The quantum random oracle model is open |
| salted FrodoKEM | claimed by its specification | not shown; round-3 FrodoKEM is anonymous (Grubbs, Maram and Paterson, ePrint 2021/708) |
| HQC | claimed by its specification; NIST selected HQC in 2025 | no clean result |
| Classic McEliece | claimed by its specification | no unconditional anonymity proof, so it is left out here |

This repository machine-checks parts of this in Lean, on VCVio, in the classical random oracle
model (`spec/vcvio/`, `bench/results/2026-12-12-lean-spec-check.json` at `80cbb4c`): X-Wing's
IND-CCA from either half; X-Wing's ANO-CCA by two routes, with ML-KEM-768's open anonymity
cited to Bao and Pan or with its wANO-PCA and the collision resistance of its key derivation
assumed; and the unlinkability of one stealth payment, for the suites in the standard model and
for X-Wing's in the random oracle model. ML-KEM's own IND-CCA and anonymity are cited, not proved,
and the quantum random oracle model is not modeled. `notes/erc-and-post.md`, "What the texts may
say about the Lean proofs", gives the exact wording these results support.

## 6. Implementations and their verification

A wallet needs more than a correct KEM: key generation from a seed, so keys can be recovered, and
fixed encapsulation randomness for test vectors. As of December 2026 (`POST.md`, "Implementations
today"; `background/formal-verification.md`):

| Implementation | KEMs | Verified | Fit for a wallet |
|---|---|---|---|
| AWS-LC, from mlkem-native | ML-KEM | C memory safety (CBMC), assembly correctness and constant time (HOL Light), per its README; FIPS 140-3 certificate #5595 | its Rust bindings take no seed and no fixed randomness |
| Go, BoringSSL | ML-KEM; BoringSSL also X-Wing | Go's ML-KEM is in FIPS 140-3 certificate #5581; proofs not checked here | Go fixes randomness only in a testing package; BoringSSL advises against depending on it |
| libcrux | ML-KEM, X-Wing | claims F* proofs; re-run here, its build admits every SMT query, and in full 101 of 142 modules verify, 10 are admitted and 31 fail (`wallet/README.md`) | seed and fixed randomness; its X-Wing is marked pre-verification |
| SymCrypt's Rust ML-KEM | ML-KEM | Lean proofs that each public function computes its transcription of FIPS 203; re-run here from empty with no `sorry` in the public theorems; not leakage resistance | on a branch; the release has different code |
| Jazzline | X-Wing | Jasmin for x86-64 AVX2, EasyCrypt and CryptoLine proofs; the theories leave 59 Keccak lemmas unproved, and no public EasyCrypt runs its correctness theorems (`wallet/README.md`) | no license for its X-Wing, ML-KEM and Keccak code |
| noble-post-quantum | ML-KEM, X-Wing | "has not been independently audited yet", "does not claim constant-time execution" | seed and fixed randomness, in JavaScript |
| liboqs | FrodoKEM, HQC, and others | none claimed | "WE DO NOT CURRENTLY RECOMMEND RELYING ON THIS LIBRARY IN A PRODUCTION ENVIRONMENT" |
| `kem-ct`, this repository (`spec/kem/rust`) | ML-KEM-768, ML-KEM-1024, X-Wing | see below | runs the wallet's suites here; not reviewed outside this repository |

`kem-ct` is printed as Rust from constant-time programs written in Lean (`spec/kem`). In Lean,
with core Lean only and on its three standard axioms:
- a checker for constant-time programs is proved sound, and the kernel runs it on each program,
  for ten KEM families (ML-KEM, X25519 and X-Wing, NTRU, sntrup761, Kopis and Xiphos, CSIDH,
  FrodoKEM, HQC, Classic McEliece, BIKE)
- encapsulation's timing does not depend on the receiver's public key, up to a bit set with
  probability 2^-261.24 per matrix entry, so a sender's timing does not say whom it pays
- the ML-KEM-512, -768 and -1024 and X-Wing programs compute their specifications, on every input
  where each matrix entry samples within 1,029 SHAKE128 blocks (`mlkem_refines`, `xwing_refines`)

The full run has 1,545 theorems, none with `sorry`
(`bench/results/2026-12-15-kem-ct-families-2.json`, `75113cf`). Not proved: FIPS 203's input
checks, the other families' correctness, and the printers, so the Rust is tested: against the
Lean interpreter, the vectors, 1,000 random rounds per KEM against libcrux, and memcheck with the
secrets undefined (`bench/results/2026-12-15-kem-ct-rust.json`, `c722a44`).

Thus ML-KEM nearly meets the bar: SymCrypt's proved code has the interface a wallet needs but is
not in a release. X-Wing does not: its one verified implementation runs on one platform, carries
no license and leaves its hashing partly unproved. No fallback off structured lattices has a
production implementation. `kem-ct` has the opposite gap from the libraries: its timing and, for
the Lean programs, its function are proved, and the step to Rust is tested only.

## 7. What the dry runs here showed

The runs use a local chain with EIP-8141 frame transactions and EIP-8037 state gas, so gas
differs from mainnet's. `APPENDIX.md` tells them in full.

| Run | Result | Record |
|---|---|---|
| one receiver, prepare to retire | registering X-Wing and ML-KEM-1024 in one 2,825-byte entry: 10,178,678 gas; after a canary claim, the next payment used ML-KEM-1024 with no transaction from the receiver; migrating the account key and entry: 935,239 gas; no payment lost; 19 checks | `bench/results/2026-12-01-e2e.json` (`4decb07`) |
| Railgun, post-quantum ciphertext in the memo | circuit and contracts unchanged; per output, 30,252 added gas for an ML-KEM-768 hybrid and 269,440 for a FrodoKEM-640 hybrid (Hardhat, Osaka); a tampered envelope fails the proof; a decrypted note cannot be spent; a shield to another user and the address format need changes | `bench/results/2026-12-01-railgun-scenarios-hardhat-2.json` (`9a8836a`) |
| 100 receivers leave a broken suite | 90 prepared receivers sent no transaction, 10 sent one each; the attacker reads the 100 payments made before the deny and none after; contracts and circuits unchanged; 126 wallet lines and 19 Lean lines to add a suite | `bench/results/2026-12-03-kem-swap-drill.json` (fork of `kohaku-rs`, `4ad502e`) |
| a registry entry that holds a commitment | 129,605 gas against 9,996,732 for an entry listing X-Wing and ML-KEM-1024 | `bench/results/2026-11-30-erc-behaviour-tests-5.json` |

None of them shows a real break (each run plays the attacker), mainnet gas, how long a step takes
in practice, or the privacy cost of being on a rare suite while others switch.

## 8. Storage

Nobody has a good answer yet (`POST.md`, "Storage: a hedge for broken KEMs"). A ciphertext is
there for data availability, and only its receiver needs it. On L1 it sits in event logs, which
archives keep forever. Blobs keep data for "around 18 days", but anyone can archive them within
that window. A mailbox, indexer or L2 trades permanent storage for an operator who can keep,
withhold or watch it. Delivery out of band can lose a payment. Against a collector who copies
every ciphertext as it appears, no storage choice helps: at 10^6 X-Wing entries a day that is
about 0.4 TiB a year. Thus, for now the hedge is mostly agility itself, i.e. switching to a
hybrid suite early, so that what is harvested stays unreadable.

## 9. Open problems

Implementations:
- no released, verified X-Wing for every platform a wallet ships on, including WebAssembly in a
  browser, where no engine promises constant time
- no released, verified ML-KEM with seeded key generation and fixed randomness
- no production implementation of a KEM off structured lattices (FrodoKEM, HQC)
- for `kem-ct`, a verified printer, the input checks, and a review by someone outside this
  repository

Proofs:
- anonymity of salted FrodoKEM and of HQC, so that a second suite can rest on another family. Both
  of the draft's defined suites rest on Module-LWE, so they are not the two independent options
  RFC 7696 calls ideal
- the quantum random oracle model for X-Wing's IND-CCA and anonymity
- ML-KEM's anonymity carried over from round-3 Kyber to FIPS 203 in a published, checked proof
- unlinkability of several payments to one receiver, and against an adversary who watches scans

Protocol and deployment:
- registry updates that survive an ECDSA break: until then, a sender has to keep the entry it
  trusted before forgery became possible
- the visible suite id narrows the receivers a payment could be for, and a rare suite stands out
- the spending key has to survive a quantum computer too, which is a signature problem
- where ciphertexts should live, and how a wallet restored from its seed finds payments if they
  leave permanent storage
- how wallets ship a backup suite before day 0, and how often they read canaries
- X-Wing's RFC, and the version every implementation pins until then
- the suites draft, the post and this repository have had no outside review, and the draft is not
  filed

## 10. What can be done now

This is this repository's reading of the record above, not a claim any source makes.
- switch the default to a hybrid early: when one half breaks, the other keeps the content of every
  ciphertext secret, and the migration can be planned. IMHO a rushed swap after a break, which
  moves everyone at once to a suite few receivers have registered, is the worse outcome
- name the KEM by an identifier in the receiver's key, and keep it out of circuits, contracts and
  permanent storage, so a swap is a wallet release and a registry entry
- have every receiver register a backup suite ahead of time, so a break of one needs no
  transaction on day 0, provided the backup survives that break
- ship implementations of every listed suite in advance, switched off where needed, since code
  written on day 0 cannot be audited on day 0
- keep the decision local: each wallet's deny list, with canaries as a public trigger that only
  starts steps that can be undone
- require a published proof of IND-CCA and anonymity before a KEM becomes a suite
- keep spending on a key the KEM never touches, so that a KEM break reads payments but does not
  steal them

## Sources

Outside sources, each read on the date given in the note that cites it:
- `background/pq-deployments.md` for deployments, government guidance and projects
- `background/kems.md` for the KEMs and their anonymity results
- `background/formal-verification.md` and `wallet/README.md` for the implementations and the
  re-runs of their proofs
- `POST.md` for the argument, the benchmarks and storage
- [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final),
  [draft-connolly-cfrg-xwing-kem](https://datatracker.ietf.org/doc/draft-connolly-cfrg-xwing-kem/),
  [RFC 7696](https://www.rfc-editor.org/rfc/rfc7696),
  [NIST IR 8547](https://doi.org/10.6028/NIST.IR.8547),
  [Bao and Pan, ePrint 2026/396](https://eprint.iacr.org/2026/396),
  [Maram and Xagawa, ePrint 2022/1696](https://eprint.iacr.org/2022/1696),
  [Grubbs, Maram and Paterson, ePrint 2021/708](https://eprint.iacr.org/2021/708)

This repository:
- `erc/erc-agile-kem-suites.md`, the suites draft
- `APPENDIX.md`, the dry runs
- `spec/kem/README.md` and `spec/kem/REVIEW.md`, the KEM programs and their proofs
- `spec/vcvio/README.md`, the privacy proofs
- `audit/claims.md`, each claim with its proof, code and records
- `bench/results/`, every record cited above
