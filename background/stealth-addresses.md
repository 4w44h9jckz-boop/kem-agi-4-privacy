# Stealth addresses on Ethereum: ERC-5564 and ERC-6538

In this note we explain the two standards the rest of the repository builds on. Both are Final
ERCs, and copies of their text, pinned at ethereum/ERCs `b336f7b`, are in `erc/eip-5564.md` and
`erc/eip-6538.md`.

## The idea

A stealth address lets a sender pay a receiver at a fresh address that only the receiver can
find and spend from, with no interaction between them. Two payments to the same receiver land at
two addresses that an outside observer cannot link to each other or to the receiver. Note that the
sender is not hidden, since the sender's account funds the address and, usually, publishes the
announcement.

The receiver holds two key pairs (the "dual-key" design):

- a **spending key** `p_spend`, with public key `P_spend`, and only it can spend
- a **viewing key** `p_view`, with public key `P_view`. It finds payments, and can be given to a
  scanning service, which then sees every payment but cannot spend any

The two public keys together are the **stealth meta-address**. On Ethereum it is written
`st:eth:0x<spendingPubKey><viewingPubKey>`, and the prefix is dropped before any computation.

## ERC-5564: the announcer and scheme 1

ERC-5564 (Final, 2022) has two parts: a scheme-independent announcer contract, and the first
scheme, `schemeId` 1, on secp256k1.

The announcer is a singleton at `0x55649E01B5Df198D18D95b5cc5051630cfD45564` on every chain
(deployed with `CREATE2`). It has one function and one event:

```solidity
function announce(uint256 schemeId, address stealthAddress, bytes memory ephemeralPubKey, bytes memory metadata) external;
event Announcement(uint256 indexed schemeId, address indexed stealthAddress, address indexed caller,
                   bytes ephemeralPubKey, bytes metadata);
```

It stores nothing, only emits the event, and anyone may call it. `metadata` must start with
the one-byte **view tag**. For a native ETH payment the recommended layout continues with
`0xeeeeeeee` (bytes 2 to 5), the placeholder address `0xEeee…EEeE` (6 to 25) and the amount (26 to
57). For a token, bytes 2 to 5 are the function selector, 6 to 25 the token contract and 26 to 57
the amount or token id. These bytes are the sender's claim, and nothing checks them.

`schemeId` is a 256-bit integer naming the scheme. The ERC that standardizes a scheme must declare
its id. A scheme with `n`-byte public keys uses an `n`-byte meta-address (one key for both roles)
or a `2n`-byte one (spending key, then viewing key).

In scheme 1 (secp256k1 with view tags), the sender:

1. draws an ephemeral key `p_eph` and computes `P_eph = p_eph·G`
2. computes the shared secret `s = p_eph·P_view` and hashes it, `s_h = h(s)`
3. takes the view tag `v = s_h[0]`, the most significant byte
4. computes `P_stealth = P_spend + s_h·G`, and the stealth address from `P_stealth`
5. calls `announce(1, address, P_eph, v || …)` and pays the address

The receiver, for each announcement, computes `s = p_view·P_eph` and `s_h`, compares the view tag,
and only on a match derives `P_stealth` and compares the address. The spending key of a found
payment is `p_stealth = p_spend + s_h`. The view tag lets a scanner skip one scalar
multiplication, one point addition and one hash for 255 of 256 foreign announcements, which the
ERC puts at about a 6x faster scan. Publishing the tag gives away one byte of `s_h`, which the ERC
says lowers the security margin from 128 to 124 bits, for privacy only.

The ERC's security section names two issues that every later scheme inherits:

- spam: anyone can announce, and scanning costs the receiver work that no gas pays for
- funding: a stealth address that receives tokens needs ETH for gas. Whoever funds it is linked
  to it, so the ERC suggests that senders attach a little ETH

## ERC-6538: the registry

ERC-6538 (Final, 2023) stores meta-addresses so that a sender can look one up from an ordinary
address. It is a singleton at `0x6538E6bf4B0eBd30A8Ea093027Ac2422ce5d6538`:

```solidity
mapping(address registrant => mapping(uint256 schemeId => bytes)) public stealthMetaAddressOf;
function registerKeys(uint256 schemeId, bytes calldata stealthMetaAddress) external;
function registerKeysOnBehalf(address registrant, uint256 schemeId, bytes memory signature,
                              bytes calldata stealthMetaAddress) external;   // EIP-712 or EIP-1271 signature
function incrementNonce() external;                                          // voids signed registrations
event StealthMetaAddressSet(address indexed registrant, uint256 indexed schemeId, bytes stealthMetaAddress);
```

There is one entry per registrant and `schemeId`, with no order across schemes. Both `announce`
and `registerKeys` take unbounded `bytes`, which is what lets a post-quantum scheme use the
deployed contracts unchanged (`pq-stealth-schemes.md`).

## What is public, and for how long

Everything above is onchain, permanently, in one place: every meta-address ever registered and
every announcement ever made. Under scheme 1, the privacy of every past payment rests on the
discrete logarithm problem on secp256k1. An adversary who can later compute discrete logarithms,
e.g. with a cryptographically relevant quantum computer (CRQC), can take each registered
viewing key, recompute the shared secret of every stored announcement, and learn who was paid.
The loss is retroactive and no fork can undo it, since the data is already public. This is why
the announcement layer has to change before such a computer exists, while spending only has to
change before the funds are stolen (`spending.md`).

Two further limits hold for every scheme in this repository:

- a stealth address hides the receiver only, and does nothing to hide the sender, the amount or
  the timing
- a receiver who spends from several stealth addresses into one account links them

## Where this repository goes from here

- `pq-stealth-schemes.md`: replacing the ECDH of scheme 1 with a post-quantum KEM, including
  ERC-8441's `schemeId` 3
- `kems.md`: what a KEM is, and which security properties a stealth address needs from it
- `erc/erc-agile-kem-suites.md`: this repository's draft, which puts a list of KEM suites under one
  `schemeId` so that a broken KEM can be dropped without a new scheme

## Sources

- [ERC-5564: Stealth Addresses](https://eips.ethereum.org/EIPS/eip-5564), copy in `erc/eip-5564.md`
- [ERC-6538: Stealth Meta-Address Registry](https://eips.ethereum.org/EIPS/eip-6538), copy in
  `erc/eip-6538.md`
