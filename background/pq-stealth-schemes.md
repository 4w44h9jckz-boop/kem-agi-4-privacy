# Post-quantum stealth address schemes, and ERC-8441

`stealth-addresses.md` ends with the problem that, under ERC-5564's scheme 1, a future quantum
computer reads every stored announcement. In this note we cover the schemes proposed to fix that,
numbered as in a public ethresear.ch series, and the one that became a draft standard, ERC-8441's
`schemeId` 3. The KEM agility draft, `erc/erc-agile-kem-suites.md`, builds on it.

## The numbering

The series ([PQ anonymity](https://ethresear.ch/t/pq-anonymity-for-stealth-address-protocol/26094),
[PQ spending](https://ethresear.ch/t/pq-spending-for-stealth-address-protocol/26095), both
2026-09-28) upgrades the two parts of scheme 1 that a quantum computer breaks: the ECDH that
finds payments, and the ECDSA that spends them.

| Scheme | Announcement layer | Spending | Status |
|---|---|---|---|
| 1 | secp256k1 ECDH | secp256k1 ECDSA | ERC-5564, Final |
| 2 | ML-KEM alone in place of ECDH | ECDSA | proposal in the series |
| 3 | ML-KEM-768 and ECDH, combined by one hash | ECDSA | ERC-8441, Draft |
| 4 | scheme 2 once, then a pairwise secret per sender and receiver | ECDSA | proposal in the series |
| 5 | scheme 3 once, then a pairwise secret | ECDSA | proposal in the series |
| 6 | a KEM | a post-quantum signature | proposal in the series (`spending.md`) |

Schemes 2 to 5 keep ECDSA, so they protect who was paid and leave the funds under ECDSA. Only
scheme 6 changes both.

## Scheme 2: replace ECDH with a KEM

The receiver registers `(K, ek)`: the spending public key `K = k·G` and an ML-KEM encapsulation
key `ek`. For a payment the sender runs `(r, c) = Encaps(ek)`, computes `h = H(r)` and pays
`P = K + h·G`, then publishes `c`. The receiver, or a scanner given the decapsulation key `dk`,
computes `r' = Decaps(dk, c)` and checks whether `K + H(r')·G = P`. Only the holder of `k` can
spend, with the one-time key `k + h`.

Two things the series points out:

- the KEM must hide its receiver. The registry hands an adversary every candidate `ek`. If a
  ciphertext showed which `ek` it was made for, payments would be linked without decrypting
  anything. This property is anonymity, ANO-CCA (`kems.md`)
- a naive view tag leaks. If the view tag is the first byte of the same `h` that tweaks the
  key, a quantum adversary who sees `P` (an ECDSA spend reveals it) can compute `p = log P` and
  `k_i = log K_i` for every registered `K_i`, then test `(p − k_i)[0]` against the tag. The right
  receiver always passes and a wrong one with probability about 1/256. The fix is to derive the
  tweak and the tag from `r` under separate domain labels. This applies to every scheme that keeps
  ECDSA

## Scheme 3, as ERC-8441

Scheme 3 keeps scheme 1's ECDH next to ML-KEM-768, as a hedge in case ML-KEM or an implementation
of it is broken classically. [ERC-8441](https://eips.ethereum.org/EIPS/eip-8441) (Draft, created
2026-08-28, copy in `erc/eip-8441.md`) specifies it as `schemeId` 3 on the deployed ERC-5564
announcer and ERC-6538 registry, with no new contract.

### Keys

The meta-address is `spending_pk (33) || viewing_pk_ec (33) || ek (1184)`, 1,250 bytes.
The receiver's tracking key holds the ECDH viewing key and ML-KEM's 64-byte seed `(d, z)`, in
place of the 2,400-byte expanded decapsulation key.

### Sender

```text
epk         = compressed(esk·G)                                   33 B
ss_ec       = ECDH(esk, viewing_pk_ec).x                          32 B
(ct, ss_pq) = ML-KEM-768.Encaps(ek)                               1088 B / 32 B
ss          = SHA3-256("pq-stealth/hybrid-payment/v1" || ss_ec || ss_pq || epk || ct || viewing_pk_ec || ek)
stealth_pk  = spending_pk + H(ss)·G
announce(3, address(stealth_pk), epk || ct, view_tag(ss))
```

The combiner has the shape of `KeyCombineCCA_H` in NIST SP 800-227. With the hash modeled as a
random oracle, hashing both secrets with both ciphertexts gives an IND-CCA KEM if either half is.
The offset `H` and the view tag are separate, domain-separated SHA-256 digests of `ss`, and an
offset of 0 or at least the group order is refused, and not reduced, since reducing could make the
stealth address equal the registered spending key's.

### Scanner

For each announcement the scanner computes one ECDH, one ML-KEM-768 decapsulation and one hash
over about 2.4 kB, then checks the view tag, then the address. The view tag comes after the KEM on
purpose, since a tag computed from `ss_ec` alone would let a quantum adversary rule out 255 of 256
candidate receivers per announcement. Decapsulation never fails, so a successful one is no match
by itself, and only the address comparison is.

### Wire format

`ephemeralPubKey = epk || ct` (1,121 bytes) and `metadata = view_tag || …`, so the
announcement is 1,122 bytes. Carrying `ct` in `ephemeralPubKey` leaves ERC-5564's metadata layout
and method signatures unchanged.

### Cost

ERC-8441 measured these on a local node at the Prague fork, against the contracts' deployed
bytecode. They were not re-run in this repository.

| | scheme 1 | scheme 3 |
|---|---:|---:|
| announcement, bytes | 34 | 1,122 |
| `announce()` gas | 28,313 | 69,330 (the EIP-7623 calldata floor) |
| meta-address, bytes | 66 | 1,250 |
| first `registerKeys`, gas | 115,310 | 964,737 |
| scan per announcement, microseconds | about 55 (one ECDH) | about 150, or 100 with the expanded key cached |

### What it assumes and what it leaves open

From ERC-8441's Security Considerations:

- ML-KEM-768 must be anonymous as well as IND-CCA. FIPS 203 does not claim anonymity, so the ERC
  states it as an assumption, citing a CRYPTREC evaluation (`kems.md`)
- a receiver registered under schemes 1 and 3 can be paid under 1 by any sender, which has no
  post-quantum privacy. The ERC asks senders that know scheme 3 to prefer it, and receivers who
  need the protection to register only scheme 3
- spending stays secp256k1. Once a CRQC exists, it recovers `spending_sk` from the registry, and
  anyone holding a payment's `ss`, including a delegated scanner, can then spend it
- a sender that reuses its randomness links its announcements, and reusing both `esk` and the KEM
  randomness for one receiver merges two payments onto one key

### Reference implementation

A public repository by one of the ERC's authors,
[`namnc/pq-stealth-scheme3-public`](https://github.com/namnc/pq-stealth-scheme3-public) (Apache-2.0
code, CC0 specification), has the scheme in Rust over the `ml-kem` crate, checked against NIST's
own ACVP vectors, test vectors generated by a separate Python implementation, and gas harnesses
that send real transactions to a local node.

## Schemes 4 and 5: a pairwise secret

The first payment from a sender to a receiver runs scheme 2 (or 3) and establishes a shared
secret `r`. Later payments from the same sender use `P̃ = K + H(r || r̃)·G` with a short fresh `r̃`
and no KEM ciphertext, which makes them cheaper than even scheme 1. The receiver keeps one secret
per sender, and can delegate it instead of `dk`. If `r̃` is a counter that is never published, the
receiver only has to track the counter. This is the "pairwise pre-shared key" that
`POST.md` mentions as a way to mix in a second secret where two parties are already in contact.

## Two extensions from the series

- a stealthier payment. The spending key `K` can carry a second shared secret at the cost of
  one more ephemeral key, so that the announcement (made from one address, with `P` for matching)
  and the payment (from another address to `P_K = K + H(S_K)·G`) are no longer visibly linked.
  The post-quantum version combines `S_K` with the KEM secret, as scheme 3 does
- post-quantum recovery. If `k` is derived as `H(s)` from a seed `s` that no stealth
  operation uses, an owner could later prove knowledge of `s` in zero knowledge to win back an
  address after a quantum incident, given a recovery policy agreed in advance. The series leaves
  this as future work, and `spending.md` has a related building block

## How this repository builds on it

Scheme 3 fixes its KEM. If ML-KEM-768 were broken, leaving it would need a new `schemeId`, a new
ERC, a wallet release and a new registry entry from every receiver. The draft in
`erc/erc-agile-kem-suites.md` keeps scheme 3's choices (the separate offset and tag digests, the
range check, the tag after the KEM, the ciphertext in `ephemeralPubKey`) and puts an ordered list
of KEM suites, each with its own key, in one registry entry under one `schemeId`. A sender takes
the first suite it supports and has not denied, so a broken suite is dropped by wallets with no
transaction from receivers who listed a backup. `APPENDIX.md` and `kohaku-drill.md` measure that.

## Sources

- [PQ anonymity for Stealth Address Protocol](https://ethresear.ch/t/pq-anonymity-for-stealth-address-protocol/26094)
  and [PQ spending for Stealth Address Protocol](https://ethresear.ch/t/pq-spending-for-stealth-address-protocol/26095),
  ethresear.ch, 2026-09-28
- [ERC-8441: Hybrid post-quantum stealth address scheme](https://eips.ethereum.org/EIPS/eip-8441), copy
  in `erc/eip-8441.md` (ethereum/ERCs at `b336f7b`)
- [namnc/pq-stealth-scheme3-public](https://github.com/namnc/pq-stealth-scheme3-public), at `d233f77`
- [NIST SP 800-227](https://doi.org/10.6028/NIST.SP.800-227), Recommendations for Key-Encapsulation Mechanisms
