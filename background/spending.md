# Spending after a quantum computer

Our KEM work protects *who was paid*. It does not protect *the funds*, since every stealth address
in ERC-5564, ERC-8441 and our draft is spent with a secp256k1 key. In this note we explain why the
two problems are separated, and what is known about the spending side.

## Two deadlines

- privacy fails retroactively. Announcements and registry entries are public and permanent,
  so an adversary can store them today and read them once it has a cryptographically relevant
  quantum computer (CRQC). The announcement layer has to be post-quantum before a CRQC exists
- theft needs the CRQC to exist while the funds are still at a vulnerable address. Spending can
  move later, but it has to move before that point, and moving existing accounts off ECDSA needs
  account or protocol changes that do not exist yet (below)

ERC-8441 states the consequence for its scheme 3, and it holds for the draft here as well: once a
CRQC exists, it recovers the registered spending key, and from then on anyone holding a payment's
shared secret, a delegated scanner included, can spend that payment. What survives is the privacy
of announcements already published, for as long as the KEM holds.

## What this repository's draft does

The draft's ERC-5564 profile has two spending schemes, chosen by the sender from the receiver's
entry:

- `0x01`: the one-time key is a secp256k1 key controlling an ordinary account (an EOA), as in
  ERC-5564's scheme 1 and ERC-8441
- `0x02`: the same key is the initial signer of a counterfactual smart account that can rotate its
  validator. The draft asks the receiver to rotate it, in the account's first transaction, to a
  validator that survives the breaks it plans for, so that the secp256k1 key signs only once

`0x01` is not post-quantum at all. `0x02` becomes post-quantum after its first transaction, if a
post-quantum validator is available to rotate to. Note that the first signature is still ECDSA.
`wallet/` has one such validator, WOTS+ over keccak256, which behavior test E rotates to in the
account's first transaction. The draft keeps the spending scheme separate from the KEM suite, so a
new spending scheme can be added without touching the suites.

## Scheme 6: a post-quantum signature for spending

The ethresear.ch post [PQ spending for Stealth Address Protocol](https://ethresear.ch/t/pq-spending-for-stealth-address-protocol/26095)
asks what a signature scheme needs to replace ECDSA in a stealth address. Besides key generation,
signing and verification, it needs three operations that ECDSA gets from its group structure, with
the one-time key unlinkable to `K`:

- `PKeyGen(K, r)`: the sender derives a one-time public key from the receiver's key and the shared
  secret, as `K + H(r)·G` does today
- `PMatch(dk, c, K)`: the scanner recomputes that key from the ciphertext
- `SKeyDer(k, r)`: the receiver derives the one-time signing key, as `k + H(r)` does today

The post reviews these candidates:
- isogeny-based schemes, whose security it calls questionable and which are not standardized
- variants of ML-DSA (FIPS 204), with SPIRIT (ePrint 2023/1148) as an example of deriving a fresh
  lattice public key from a KEM secret
- hash-based spending

It notes that its gas figures will change as the field moves.

## The account has to be able to use the signature

A one-time key that is post-quantum only helps if the account can be authorized by it. The
public frame transaction experiments (`frame-transactions.md`) measured where Ethereum stands for
the Hegota upgrade, as read on 2026-10-08:

- a new contract account can be post-quantum. An account of 1,024 one-time Winternitz (WOTS,
  hash-based) keys under a Merkle root cost 73,481 gas per transfer, against 27,382 for ECDSA. Its
  signature is checked in the EVM, cannot be aggregated, and post-quantum verification in the EVM
  (150,000 to 200,000 gas by EIP-8288's figures) is above the 100,000 gas that public mempool
  nodes must carry for validation
- an existing EOA cannot drop its ECDSA key through anything scheduled. EIP-7702 delegation
  adds code but leaves the key with full power. Two Considered proposals would together give an
  exit: EIP-8298 (`SETCODEFROM`) lets the account adopt ordinary code, after which EIP-3607 refuses
  the old key's transactions, and EIP-8151 makes `ecRecover` return zero for it, which closes
  signed approvals such as ERC-2612 `permit`. Each alone leaves the old key with power

These figures are the experiments' own, and were not re-run here.

## Proving knowledge of a seed instead of a key

Another route keeps the ECDSA account but stops relying on ECDSA to prove ownership. The
[zkboo-bip32](https://github.com/zkboo/zkboo-bip32) library (LGPL-3.0) expresses BIP-32 and BIP-39
key derivation as circuits for ZKBoo, an MPC-in-the-head proof system built from symmetric
primitives, which the library's README describes as quantum-resistant. A holder can prove that it
knows the seed, or an intermediate key, from which an account was derived, without revealing it.
The HMAC-only statements are cheap, while the ones with an elliptic-curve multiplication produce
large proofs. The prover's memory is small enough to run on a hardware wallet's secure element, and the
proof is not succinct.

This is the building block for the "post-quantum recovery" idea in `pq-stealth-schemes.md`: if
each spending key is derived from a seed that no stealth operation uses, its owner could later
prove knowledge of the seed to recover an address after a quantum incident, given a recovery rule
agreed in advance. No such rule exists on Ethereum today.

## Sources

- [ERC-8441](https://eips.ethereum.org/EIPS/eip-8441), Security Considerations, "Spending once a CRQC exists"
  (copy in `erc/eip-8441.md`)
- [PQ spending for Stealth Address Protocol](https://ethresear.ch/t/pq-spending-for-stealth-address-protocol/26095), ethresear.ch, 2026-09-28
- [Is EIP-8141 Done? Frame Transactions after 30 Experiments and Four Clients](https://github.com/4w44h9jckz-boop/exp-frames/blob/main/posts/frame-transactions-in-practice.md),
  section 6, `exp-frames` at `4da238c`
- [zkboo-bip32](https://github.com/zkboo/zkboo-bip32), version 1.3.0, README
- [FIPS 204](https://csrc.nist.gov/pubs/fips/204/final), ML-DSA
