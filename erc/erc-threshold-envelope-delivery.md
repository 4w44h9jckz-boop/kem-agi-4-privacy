---
eip: TBD
title: Threshold delivery of stealth-payment envelopes
description: Split a stealth payment's envelope among randomly chosen servers and announce only an encrypted locator, so the public channel never carries the envelope
author: TBD
discussions-to: TBD
status: Draft
type: Standards Track
category: ERC
created: 2026-12-03
requires: 5564, 6538
---

<!-- Draft, not filed. The number, authors, discussion link and copyright waiver are set at filing. It builds on the agile KEM suites draft in this directory, erc-agile-kem-suites.md, cited below as "the suites ERC". -->

## Abstract

A stealth payment needs a ciphertext that only its receiver can open, and today that ciphertext is announced on a public channel, where anyone can copy it and keep it until its KEM breaks.
This ERC keeps the payment's envelope off the public channel: it is an out-of-band delivery channel for the suites ERC.
The sender encrypts the envelope under a fresh key, splits the key t-of-n with Shamir's scheme, erasure-codes the encrypted envelope, and gives one share to each of n servers chosen at random from an onchain registry.
On the public channel it announces only a locator: which servers hold the shares and under which handles, encrypted to the receiver under one of the receiver's KEM suites.
The receiver opens the locator, fetches any t shares, rebuilds the envelope and processes it as the suites ERC specifies.
Servers delete a share when the receiver asks or when it expires.

A later break of the receiver's KEM then exposes, from the public channel, the locator: which servers held shares for a receiver, and when.
It exposes the payment only to someone who also holds t shares of it, which needs t servers that kept them or a recording of the traffic to t servers, made at the time.

## Motivation

Every one-pass private payment to a stranger rides on a ciphertext under the receiver's public key, and anyone who stores that ciphertext can open it once the KEM breaks.
On a permanent public channel that is everyone, forever.
Expiring storage helps only against late collectors, and a single mailbox or indexer becomes a party that holds every ciphertext, can withhold it, and sees who fetches it.

A threshold of independent servers sits between the two: no server alone holds an envelope, any t of n can deliver it, and each deletes its share after delivery or expiry.
The public channel still carries one ciphertext per payment, as it must, but only a locator whose value lapses with the shares it points to.

The design follows the shape of LUCID (EIP-8184), the encrypted mempool, in which a sender picks off-protocol parties that hold what is needed to open a sealed object on the public channel.
Here the opening goes privately to the receiver, not publicly after a deadline, and it is deleted afterwards.

## Specification

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in RFC 2119 and RFC 8174.

### 1. Definitions

- The suites ERC is the agile KEM suites draft. Its suite table, meta-address, sender's choice, derivations, envelope and scanner apply unchanged unless this ERC says otherwise.
- A server is a party registered in the registry of Section 2 that stores shares and returns them on request.
- `t` is the threshold and `n` the number of servers per payment, with `1 <= t <= n <= 32`.
- `H` is SHA3-256, and `KDF(label, x)` is `H(label || x)`.

### 2. Server registry

```solidity
interface IShareServerRegistry {
    event ServerRegistered(uint32 indexed id, address indexed operator);
    event ServerRetired(uint32 indexed id);

    /// endpoint: where shares are uploaded and fetched, as a UTF-8 URI.
    /// transportKeys: a version 1 or 2 meta-address of the suites ERC, whose KEM entries are the
    ///   server's transport keys. Its spending entries are unused and MAY be empty keys.
    /// maxRetention: the longest the server keeps a share, in seconds.
    function register(bytes calldata endpoint, bytes calldata transportKeys, uint32 maxRetention)
        external returns (uint32 id);
    function update(uint32 id, bytes calldata endpoint, bytes calldata transportKeys, uint32 maxRetention) external;
    function retire(uint32 id) external;
    function server(uint32 id) external view returns (
        address operator, bytes memory endpoint, bytes memory transportKeys, uint32 maxRetention, bool active);
    function activeIds() external view returns (uint32[] memory);
}
```

- Only a server's operator MAY update or retire it.
- A retired id is never reused.
- The registry holds no shares and checks nothing about servers.
- This ERC does not specify bonds, stake or payment, and Section 9 says why a deployment needs some of them.

### 3. Splitting the envelope

The sender builds the envelope exactly as the suites ERC does for the receiver's meta-address: `suite_id || kem_ciphertext || view_tag || sealed_note`.
It then:

1. draws a 32-byte key `K` and a 12-byte nonce from a cryptographically secure random number generator;
2. computes `c = nonce || ChaCha20-Poly1305(K, nonce, envelope, ad = "pqsap/share-envelope/v1")`;
3. splits `K` with Shamir's scheme over GF(2^8), byte by byte, into shares `k_1 .. k_n` at the points `x = 1 .. n`, any `t` of which recover `K`;
4. erasure-codes `c` with a systematic Reed-Solomon code over GF(2^8) into fragments `f_1 .. f_n`, any `t` of which recover `c`, padding `c` with zero bytes to a multiple of `t` and recording its length `len(c)`;
5. sets share `i` to `x_i || k_i || f_i`, with `x_i = i` as one byte.

The share's key part is information-theoretically hidden below `t` shares, and its fragment reveals at most `ceil(len(c) / t)` bytes of a ciphertext under `K`.
Each share is about `32 + len(c) / t` bytes, so the servers together store about `n / t` times the envelope: for a 1,190-byte X-Wing envelope, 439-byte shares and 2,195 bytes in all at 3-of-5 (1.845 times), and 277-byte shares and 2,493 bytes at 5-of-9 (2.095 times), measured in the simulation of the Reference Implementation section.

### 4. Choosing servers and uploading

The sender:

1. reads the registry's active servers at the latest block it can verify;
2. removes servers it has denied, servers whose `maxRetention` is shorter than the expiry it wants, and servers whose transport keys list no suite it implements and does not deny;
3. picks `n` distinct servers uniformly at random among the rest, with fresh randomness, and MUST NOT pick two servers of the same operator;
4. for each picked server `i`, draws a 16-byte handle `h_i` and derives the deletion secret `d_i` (Section 5), and uploads `(h_i, H(d_i), expiry, share_i)` to the server's endpoint over a channel that is confidential and forward secret under one of the server's transport suites;
5. waits for an acknowledgement from each server before it announces the locator, and picks a replacement server for any that refuses.

A sender MUST NOT publish a share on any public channel, encrypted or not: a later break of that encryption would expose it to anyone who copied it.
A server MUST refuse an upload whose `expiry` exceeds its `maxRetention`, and MAY refuse one for any other reason, such as missing payment.

### 5. The locator

```
locator  = t(1) || n(1) || u32be(len(c)) || u64be(expiry) || H(c)(32)
           || n x ( u32be(server_id) || h_i(16) )
pointer  = suite_id(1) || kem_ciphertext || view_tag(1) || sealed_locator
```

- The sender encapsulates to the receiver's chosen `view_pk` with fresh randomness, separately from the envelope's own encapsulation, and derives `ss` as the suites ERC does.
- `view_tag` is derived from `ss` as in the suites ERC; `k_loc = KDF("pqsap/locator/v1", ss)`; `sealed_locator = ChaCha20-Poly1305(k_loc, zero nonce, locator, ad = suite_id || kem_ciphertext || view_tag)`. The key is used once.
- `d_i = KDF("pqsap/delete/v1", ss || u32be(server_id_i) || h_i)`, so the sender and the receiver can delete a share and nobody else can.
- The pointer is announced through ERC-5564's `announce(POINTER_SCHEME_ID, address(0), suite_id || kem_ciphertext, view_tag || sealed_locator)`.

The sender SHOULD NOT announce the pointer in the transaction that pays the stealth address, and SHOULD let some time and other announcements pass between the two: a later break of the pointer's KEM tells who the pointer was for, and an announcement in the paying transaction would tell which payment.
Any account MAY announce a pointer on the sender's behalf.

### 6. Receiving

A scanner processes pointers under `POINTER_SCHEME_ID` as the suites ERC processes announcements, up to the view tag, then opens `sealed_locator`.
A pointer whose locator fails to open is skipped.
For an opened locator, the receiver:

1. fetches shares by `(server_id, h_i)` from the servers' endpoints, over a channel confidential and forward secret under the server's transport suite, and SHOULD do so through an anonymity network;
2. stops after any `t` valid shares, recovers `K` and `c` (using more shares, and Reed-Solomon error correction, if a share is corrupt), and checks `H(c)` against the locator;
3. decrypts the envelope and processes it as an announcement under the suites ERC, whose stealth address and payment are on chain;
4. sends `d_i` to each server that holds a share, which then deletes it.

If fewer than `t` servers return a share before `expiry`, the envelope is lost; the suites ERC's re-delivery of the opening applies.

### 7. Servers

A server:

- stores `(h_i, H(d_i), expiry, share_i)` and returns `share_i` to anyone who presents `h_i` before `expiry`;
- deletes the share on receiving `d_i` with `H(d_i)` matching, and at `expiry` in any case;
- keeps no record of who uploaded or fetched a share beyond what its transport needs;
- MUST NOT forward a share to another server.

A server cannot prove that it deleted a share; Section 9 says what the threshold does about that.

### 8. Constants

| name | value |
|---|---|
| `POINTER_SCHEME_ID` | TBD at filing; the reference implementation uses `0x50514150` |
| RECOMMENDED `(t, n)` | `(3, 5)` |
| RECOMMENDED expiry | at most 18 days, the blob retention period of EIP-4844 |

## Rationale

### Why split a key and erasure-code the envelope

Splitting the whole envelope with Shamir's scheme would make every share as large as the envelope, `n` times in all.
Splitting only a 32-byte key and erasure-coding the encrypted envelope, as Krawczyk's "secret sharing made short" does, stores about `n / t` times the envelope, and its secrecy below `t` shares rests on the AEAD, a symmetric primitive that a quantum computer weakens only by Grover's square root.

### Why the envelope keeps its own KEM ciphertext

The shared envelope is the suites ERC's envelope, with its own encapsulation to the receiver.
`t` colluding servers then learn an envelope they still cannot open or link without breaking the receiver's KEM, and the receiver's scanner needs no new path after reconstruction.
A design that shared only a random seed would be smaller, but `t` colluding servers would learn the stealth address and the note at once.

### Why a locator on the public channel

The receiver has to learn which servers hold its shares, and a one-pass payment to a stranger can tell it only through a ciphertext under its public key.
The locator is that ciphertext: what it reveals after a break, servers and handles, is worth nothing once the shares are deleted.
Selecting servers from the receiver's own list would avoid the locator's server ids, but would tie each server to the receivers that list it.

### What it does not save

The public channel carries as much as before: a pointer holds one KEM ciphertext, as the envelope did, and is 1,284 bytes for X-Wing at 3-of-5, against an X-Wing envelope of 1,190 bytes with a 52-byte note.
What changes is what the public copy is worth after a break, not its size.

### Why random servers

A sender that picks servers at random spreads the shares of different payments across the registry, so no server sees a receiver's payments as a stream.
With a fraction `f` of the registry controlled by one adversary, and a registry large enough that picks are near independent, the adversary holds at least `t` of the `n` shares with probability `P[Bin(n, f) >= t]`, and can block delivery with probability `P[Bin(n, f) >= n - t + 1]`.
At `(t, n) = (3, 5)` both are 0.0579 for `f = 0.2` and 0.2099 for `f = 1/3`; at `(5, 9)`, 0.0196 and 0.1448.
Drawn without replacement from a registry of 100 servers, a simulation gives 0.0531 and 0.1996 at `(3, 5)`, and 0.0152 and 0.1313 at `(5, 9)`.
Raising `t` toward `n` trades liveness for secrecy.
A permissionless registry lets one operator register many servers under several addresses, so a deployment needs a cost per server, such as a bond, or a selection weighted by one.

### Relation to LUCID

In LUCID the sender also chooses who can open its sealed object, and the network checks that the opening arrives on time.
Here no deadline is public and no opening is published: the receiver fetches privately and the servers delete.
A deployment could reuse LUCID's key-publisher machinery for accountability, such as bonds and timeliness checks, but this ERC does not depend on it.

## Backwards Compatibility

This ERC adds a registry contract and a `schemeId` for pointers. It uses ERC-5564's announcer and ERC-6538's registry as deployed, and the suites ERC's meta-addresses and envelopes unchanged.
Scanners that do not know `POINTER_SCHEME_ID` skip pointers.

## Test Cases

Vectors are TBD: the split (key shares, fragments, padding), the locator encoding, the deletion secrets, and reconstruction with a corrupt share.

Behaviour, as the simulation of the Reference Implementation section checks it at 3-of-5:

| test | outcome |
|---|---|
| all servers honest, or two withholding | the receiver finds the payment |
| three servers withholding, or the receiver fetching after expiry | the envelope is lost |
| one server returns a corrupt share | the receiver rebuilds from another subset |
| an adversary later breaks the receiver's KEM, with the public channel and the shares of fewer than three of a payment's servers | it links no payment and reads no note |
| the same, with three of a payment's servers having kept their shares | it links that payment and reads its note |
| the pointer announced in the paying transaction, shares deleted | the break links the payment without reading the note |

## Reference Implementation

The companion repository's `delivery/sim.py` simulates this ERC in memory (`5380e3b`, record `bench/results/2026-12-03-delivery-sim.json`, all checks passing): Shamir sharing and a systematic Reed-Solomon code over GF(2^8), the locator, random selection, retrieval, deletion and expiry, and an adversary that later breaks the receiver's KEM.
Its ChaCha20-Poly1305 and X25519 are written from RFC 8439 and RFC 7748 and checked against their test vectors; its KEM is a Diffie-Hellman stand-in under an experimental suite id, and its payment address is a hash, so it checks the delivery layer, not the suites.
A wallet implementation and test vectors are not written yet.

## Security Considerations

### What a later KEM break exposes

From the public channel, a break of the pointer's KEM gives the locator: which servers held shares for which receiver, and when the pointer was announced.
It gives the payment only together with `t` shares, so only to an adversary that kept them or recorded them.
A break of the envelope's KEM needs the envelope, which never reaches a public channel.
If the pointer is announced in the paying transaction, the break also tells which payment went to the receiver, which is why Section 5 says not to.

### Collusion and retention

`t` servers that keep their shares past deletion rebuild the envelope, but still need to break the receiver's KEM to open it or link it.
Deletion cannot be proved, so this ERC relies on fewer than `t` of the `n` servers keeping shares, and Section 2's lack of a Sybil cost is the main gap.

### Transport

Shares travel from the sender to the servers and from the servers to the receiver.
An adversary that records that traffic for `t` servers and later breaks the transport suites rebuilds the envelope.
Transport channels SHOULD use a hybrid post-quantum suite and erase their keys after the session.
This is a narrower adversary than one that copies a public channel, since it has to be recording at the time, on the paths to `t` chosen servers.

### Withholding and loss

More than `n - t` withholding servers lose the envelope, and a receiver offline past `expiry` loses it too.
The suites ERC's re-delivery of the opening, and a protocol's reclaim after a timeout, are the recovery paths.

### Retrieval privacy

A server learns when a handle is fetched and from which network address.
The handles of one payment are independent and differ across servers, so servers learn nothing from comparing handles, but the fetch times of one receiver can be correlated across servers unless the receiver fetches through an anonymity network and spreads its fetches in time.

### Denial of service

Uploads cost a server storage, so servers SHOULD require payment per upload, for example prepaid blind tickets, which also keep the payer unlinked from the share.
A sender can upload bad shares; the receiver detects them with `H(c)` and the AEAD, and the payment's own value is the sender's incentive not to.

## Copyright

To be waived via CC0 by the authors at filing, as EIP-1 requires.
