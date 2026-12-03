---
eip: TBD
title: Threshold delivery of stealth-payment envelopes
description: Split a stealth payment's envelope among servers sampled by stake, and announce only a short encrypted locator, so the public channel never carries the envelope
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

The sender encrypts the envelope under a fresh key, splits the key t-of-n with Shamir's scheme, erasure-codes the encrypted envelope, and gives one share to each of n servers.
The servers are sampled by weight from an onchain registry, from a seed the sender draws; in the main deployment the registry's servers are validators and the weight is their stake.
On the public channel the sender announces only an 86-byte locator, encrypted to the receiver under one of the receiver's KEM suites: the seed, the registry block it applies to, the threshold and a hash.
The receiver opens the locator, recomputes the servers and handles, fetches any t shares, rebuilds the envelope and processes it as the suites ERC specifies.
Servers delete a share when the receiver asks or when it expires.

A later break of the receiver's KEM then exposes, from the public channel, which servers held shares for a receiver, and when.
It exposes the payment only to someone who also holds t shares of it.
That takes t servers that kept them, or a recording of the traffic to t servers made at the time.
The shares themselves rest on no KEM: below the threshold they reveal nothing, and nothing stored needs to be re-encrypted when a KEM breaks.

## Motivation

Every one-pass private payment to a stranger rides on a ciphertext under the receiver's public key, and anyone who stores that ciphertext can open it once the KEM breaks.
On a permanent public channel that is everyone, forever.
Expiring storage helps only against late collectors, and a single mailbox or indexer becomes a party that holds every ciphertext, can withhold it, and sees who fetches it.

A threshold of independent servers sits between the two: no server alone holds an envelope, any t of n can deliver it, and each deletes its share after delivery or expiry.
The public channel still carries one ciphertext per payment, as it must, but only a locator whose value lapses with the shares it points to.

A threshold is only as good as its servers' independence, and a registry anyone can join lets one party register many servers.
Validators already carry a cost per unit of weight, their stake, and the beacon chain already samples them by it for its committees.
Sampling share servers the same way gives the threshold a Sybil cost without a new token or bond.

This is simpler than a threshold encrypted mempool, such as LUCID (EIP-8184) with threshold key publishers.
There is no distributed key generation, no common key, no deadline and no per-slot duty: each payment draws its own servers and shares, a failing server loses only the payments it holds shares of, and nothing sits on the chain's critical path.
Validators opt in, and no fork is needed.

## Specification

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in RFC 2119 and RFC 8174.

### 1. Definitions

- The suites ERC is the agile KEM suites draft. Its suite table, meta-address, sender's choice, deny lists, canaries, derivations, envelope and scanner apply unchanged unless this ERC says otherwise.
- A server is an entry of the registry of Section 2 that stores shares and returns them on request.
- `t` is the threshold and `n` the number of servers per payment, with `1 <= t <= n <= 255`.
- `H` is SHA3-256, `KDF(label, x)` is `H(label || x)`, and `XOF(label, x)` is SHAKE256 of `label || x`.

### 2. Server registry

```solidity
interface IShareServerRegistry {
    event ServerRegistered(uint64 indexed id, address indexed operator);
    event ServerUpdated(uint64 indexed id);
    event ServerRetired(uint64 indexed id);

    /// endpoint: where shares are uploaded and fetched, as a UTF-8 URI.
    /// transportKeys: a version 1 or 2 meta-address of the suites ERC, whose KEM entries are the
    ///   server's transport keys in its order of preference. Its spending entries are unused and
    ///   MAY be empty keys.
    /// maxRetention: the longest the server keeps a share, in seconds.
    function register(bytes calldata endpoint, bytes calldata transportKeys, uint32 maxRetention,
                      bytes calldata binding) external returns (uint64 id);
    function update(uint64 id, bytes calldata endpoint, bytes calldata transportKeys, uint32 maxRetention) external;
    function retire(uint64 id) external;
    /// weight: the server's selection weight, such as its validator's effective balance in gwei.
    function server(uint64 id) external view returns (
        address operator, bytes memory endpoint, bytes memory transportKeys, uint32 maxRetention,
        uint64 weight, bool active);
    function activeIds() external view returns (uint64[] memory);
}
```

- Only a server's operator MAY update or retire it. A retired id is never reused.
- A registry whose servers are validators MUST bind each entry to one active validator and MUST set its weight to that validator's effective balance, keeping both current. How `binding` proves this, for example a signature of the validator's BLS key checked with the EIP-2537 precompiles against a proof of the validator under the beacon block root of EIP-4788, is the registry's choice, and the registry states it.
- A registry whose servers are not validators SHOULD take a bond per server and set the weight to it.
- The registry holds no shares and checks nothing about the service.

### 3. Splitting the envelope

The sender builds the envelope exactly as the suites ERC does for the receiver's meta-address: `suite_id || kem_ciphertext || view_tag || sealed_note`.
It then:

1. draws a 32-byte key `K` and a 12-byte nonce from a cryptographically secure random number generator;
2. computes `c = nonce || ChaCha20-Poly1305(K, nonce, envelope, ad = "pqsap/share-envelope/v1")`;
3. splits `K` with Shamir's scheme over GF(2^8), byte by byte, into shares `k_1 .. k_n` at the points `x = 1 .. n`, any `t` of which recover `K`;
4. erasure-codes `c` with a systematic Reed-Solomon code over GF(2^8) into fragments `f_1 .. f_n`, any `t` of which recover `c`, padding `c` with zero bytes to a multiple of `t` and recording its length `len(c)`;
5. sets share `i` to `x_i || k_i || f_i`, with `x_i = i` as one byte.

The share's key part is information-theoretically hidden below `t` shares, and its fragment reveals at most `ceil(len(c) / t)` bytes of a ciphertext under `K`.
A share is `1 + 32 + ceil(len(c) / t)` bytes. For a 1,190-byte X-Wing envelope (`len(c)` = 1,218) the servers store 2,195 bytes at 3-of-5, 3,360 at 17-of-32 and 4,480 at 33-of-64, 1.8, 2.8 and 3.8 times the envelope: the 32-byte key share per server is what grows.

### 4. Choosing servers and uploading

The servers of a payment follow from a 32-byte seed and a registry block `B`:

```
Select(seed, B, n, expiry):
    E = active entries at block B whose maxRetention >= expiry - timestamp(B), by ascending id
    R = XOF("pqsap/select/v1", seed), read as consecutive 8-byte big-endian integers r
    picked = []
    while len(picked) < n:
        W = sum of the weights in E
        x = (r * W) >> 64, for the next r
        e = the first entry of E whose running sum of weights exceeds x
        remove e from E
        if no entry in picked has e's endpoint: append e to picked
    return picked
h_i = KDF("pqsap/handle/v1", seed || u32be(i))[0..16]    for the i-th entry of picked, from 1
```

A selection that runs out of entries fails, and the sender picks other parameters.
The sender:

1. picks `B`, the latest block it can verify, and an `expiry`;
2. draws `seed` from a cryptographically secure random number generator and computes `Select`;
3. for each picked server, takes the first transport suite in the server's list that it implements and has not denied, as the suites ERC's sender does for a receiver; if a picked server has none, or refuses the upload, the sender draws a new seed and starts again;
4. uploads `(h_i, H(d_i), expiry, share_i)` to each picked server over a channel that is confidential and forward secret under that suite, with `d_i` from Section 5;
5. waits for an acknowledgement from every picked server before it announces the locator.

A sender MUST NOT publish a share on any public channel, encrypted or not: a later break of that encryption would expose it to anyone who copied it.
A server MUST refuse an upload whose `expiry` exceeds its `maxRetention`, and MAY refuse one for any other reason, such as missing payment.

### 5. The locator

```
locator  = t(1) || n(1) || u32be(len(c)) || u64be(expiry) || H(c)(32) || u64be(B) || seed(32)    86 bytes
pointer  = suite_id(1) || kem_ciphertext || view_tag(1) || sealed_locator
```

- The sender encapsulates to the receiver's chosen `view_pk` with fresh randomness, separately from the envelope's own encapsulation, and derives `ss` as the suites ERC does.
- `view_tag` is derived from `ss` as in the suites ERC; `k_loc = KDF("pqsap/locator/v1", ss)`; `sealed_locator = ChaCha20-Poly1305(k_loc, zero nonce, locator, ad = suite_id || kem_ciphertext || view_tag)`. The key is used once.
- `d_i = KDF("pqsap/delete/v1", ss || seed || u32be(i))`, so the sender and the receiver can delete a share and nobody else can.
- The pointer is announced through ERC-5564's `announce(POINTER_SCHEME_ID, address(0), suite_id || kem_ciphertext, view_tag || sealed_locator)`.

The sender SHOULD NOT announce the pointer in the transaction that pays the stealth address, and SHOULD let some time and other announcements pass between the two: a later break of the pointer's KEM tells who the pointer was for, and an announcement in the paying transaction would tell which payment.
Any account MAY announce a pointer on the sender's behalf.

### 6. Receiving

A scanner processes pointers under `POINTER_SCHEME_ID` as the suites ERC processes announcements, up to the view tag, then opens `sealed_locator`.
A pointer whose locator fails to open is skipped.
For an opened locator, the receiver:

1. recomputes `Select(seed, B, n, expiry)` and the handles from the registry at block `B`;
2. fetches shares from the servers' endpoints, choosing each server's transport suite as the sender does, over a channel confidential and forward secret under it, and SHOULD do so through an anonymity network;
3. stops after any `t` valid shares, recovers `K` and `c` (using more shares if one is corrupt), and checks `H(c)` against the locator;
4. decrypts the envelope and processes it as an announcement under the suites ERC, whose stealth address and payment are on chain;
5. sends `d_i` to each server that holds a share, which then deletes it.

If fewer than `t` servers return a share before `expiry`, the envelope is lost; the suites ERC's re-delivery of the opening applies.

### 7. Servers

A server:

- stores `(h_i, H(d_i), expiry, share_i)` and returns `share_i` to anyone who presents `h_i` before `expiry`;
- deletes the share on receiving `d_i` with `H(d_i)` matching, and at `expiry` in any case;
- keeps no record of who uploaded or fetched a share beyond what its transport needs;
- MUST NOT forward a share to another server.

A server cannot prove that it deleted a share; Security Considerations say what the threshold does about that.

### 8. Agility

Each part of a delivery rests on a different primitive, and each can be swapped on its own:

| part | rests on | when that primitive breaks |
|---|---|---|
| shares at rest | nothing below `t` shares (Shamir); the fragments, on a 256-bit symmetric key | nothing stored needs re-encryption |
| transport to and from a server | that server's transport suite | traffic recorded under it is exposed to whoever recorded it |
| the locator | the receiver's suite | the seed, so the servers and handles, are exposed |
| the envelope | the receiver's suite, under the suites ERC | exposed only together with `t` shares |

- A server's transport keys are an ordered suite list, and senders and receivers choose among them with their deny lists, as the suites ERC's senders do among a receiver's suites. A server adds or drops a transport suite with one registry update.
- A claimed canary under the suites ERC denies a suite for transport as it does for payments.
- When a transport suite breaks, servers re-key under a surviving suite, senders stop uploading under the broken one, and receivers SHOULD fetch and delete pending shares early, since uploads made under it are exposed to anyone who recorded them.
- `t`, `n`, `B` and `expiry` travel in each locator, so a deployment changes them without a contract change, and each payment can choose its own.

### 9. Constants

| name | value |
|---|---|
| `POINTER_SCHEME_ID` | TBD at filing; the reference implementation uses `0x50514150` |
| RECOMMENDED `(t, n)`, validator registry | `(17, 32)` |
| RECOMMENDED `(t, n)`, small bonded registry | `(3, 5)` |
| RECOMMENDED expiry | at most 18 days, the blob retention period of EIP-4844 |

## Rationale

### Why split a key and erasure-code the envelope

Splitting the whole envelope with Shamir's scheme would make every share as large as the envelope, `n` times in all.
Splitting only a 32-byte key and erasure-coding the encrypted envelope, as Krawczyk's "secret sharing made short" does, stores about `n / t` times the envelope plus 32 bytes a server.
Its secrecy below `t` shares rests on the AEAD, a symmetric primitive that a quantum computer weakens only by Grover's square root.

### Why the envelope keeps its own KEM ciphertext

The shared envelope is the suites ERC's envelope, with its own encapsulation to the receiver.
`t` colluding servers then learn an envelope they still cannot open or link without breaking the receiver's KEM, and the receiver's scanner needs no new path after reconstruction.
A design that shared only a random seed would be smaller, but `t` colluding servers would learn the stealth address and the note at once.

### Why a locator, and why a seed in it

The receiver has to learn which servers hold its shares, and a one-pass payment to a stranger can tell it only through a ciphertext under its public key.
The locator is that ciphertext: what it reveals after a break, servers and handles, is worth nothing once the shares are deleted.
Deriving the servers and handles from a seed keeps the locator at 86 bytes whatever `n` is; a list of ids and handles would take 20 more bytes a server, 640 at `n = 32`.
The pointer is then 1,224 bytes with X-Wing, against 1,190 for an X-Wing envelope with a 52-byte note: the public channel carries about as much as before, and what changes is what the public copy is worth after a break.
Selecting servers from the receiver's own list would avoid the locator altogether, but would tie each server to the receivers that list it.

### Why validators, sampled by stake

With selection weighted by stake, an adversary holding a fraction `f` of the weight holds at least `t` of the `n` shares with probability about `P[Bin(n, f) >= t]`, and can block delivery with probability about `P[Bin(n, f) >= n - t + 1]`:

| `(t, n)` | stored, X-Wing envelope | `f = 0.2`: collude, withhold | `f = 1/3`: collude, withhold |
|---|---|---|---|
| (3, 5) | 1.8 times | 0.0579, 0.0579 | 0.2099, 0.2099 |
| (17, 32) | 2.8 times | 3.3e-5, 1.4e-4 | 0.0164, 0.0377 |
| (33, 64) | 3.8 times | 1.9e-8, 8.2e-8 | 0.0020, 0.0043 |

A large `n` costs a few kilobytes per payment, which a set of validators can absorb, and with weights drawn from stake, raising `f` costs stake.
The beacon chain had 837,405 active validators at epoch 482,120 (read from public beacon APIs on 2026-10-14); one node often runs many of them, so `Select` skips a second entry at an endpoint it has already picked.
A simulation of `Select` over a registry of 300 entries of mixed weight agrees at `(3, 5)` (0.0587 against 0.0578 for `f = 0.2`) and gives less than the binomial at `(17, 32)` (0.0033 against 0.0164 for `f = 1/3`), since drawing without replacement from a small registry runs the adversary's entries out.
Raising `t` toward `n` trades liveness for secrecy.
Stake gives a Sybil cost, not accountability: withholding and retention cannot be proved on chain, so this ERC defines no slashing.

### Grinding

A sender may try seeds until it likes the servers, as Section 4 lets it when a server refuses.
Against its own payment that gains nothing, since the sender already knows it; the receiver checks only that the servers follow from the seed.

### Relation to LUCID

In LUCID the sender also chooses who can open its sealed object, and the network checks that the opening arrives on time.
Here no deadline is public and no opening is published: the receiver fetches privately and the servers delete.
A deployment could reuse LUCID's key-publisher machinery for accountability, such as bonds and timeliness checks, but this ERC does not depend on it.

## Backwards Compatibility

This ERC adds a registry contract and a `schemeId` for pointers. It uses ERC-5564's announcer and ERC-6538's registry as deployed, and the suites ERC's meta-addresses and envelopes unchanged.
Scanners that do not know `POINTER_SCHEME_ID` skip pointers.

## Test Cases

Vectors are TBD: the split (key shares, fragments, padding), `Select` on a fixed registry and seed, the locator encoding, the handles and deletion secrets, and reconstruction with a corrupt share.

Behaviour, as the simulation of the Reference Implementation section checks it:

| test | outcome |
|---|---|
| at 3-of-5 and 17-of-32: all servers honest, or `n - t` withholding | the receiver finds the payment |
| `n - t + 1` withholding, or the receiver fetching after expiry | the envelope is lost |
| one server returns a corrupt share | the receiver rebuilds from another subset |
| the receiver recomputes `Select` from the locator | it gets the sender's servers and handles |
| a sender denies a transport suite that some servers offer alone | it draws seeds until every picked server offers another suite |
| an adversary later breaks the receiver's KEM, with the public channel and the shares of fewer than `t` of a payment's servers | it links no payment and reads no note |
| the same, with `t` of a payment's servers having kept their shares | it links that payment and reads its note |
| the pointer announced in the paying transaction, shares deleted | the break links the payment without reading the note |

## Reference Implementation

The companion repository's `delivery/sim.py` simulates this ERC in memory: Shamir sharing and a systematic Reed-Solomon code over GF(2^8), `Select` over a stake-weighted registry, the locator, transport suites with a deny list, retrieval, deletion and expiry, and an adversary that later breaks the receiver's KEM.
Its record at `9bcf241` is `bench/results/2026-12-03-delivery-sim-2.json`, with all 17 checks passing.
Its ChaCha20-Poly1305 and X25519 are written from RFC 8439 and RFC 7748 and checked against their test vectors; its KEM is a Diffie-Hellman stand-in under an experimental suite id, and its payment address is a hash, so it checks the delivery layer, not the suites.
A wallet implementation, a registry contract and test vectors are not written yet.

## Security Considerations

### What a later KEM break exposes

From the public channel, a break of the pointer's KEM gives the locator, so the seed: which servers held shares for which receiver, and when the pointer was announced.
It gives the payment only together with `t` shares, so only to an adversary that kept them or recorded them.
A break of the envelope's KEM needs the envelope, which never reaches a public channel.
If the pointer is announced in the paying transaction, the break also tells which payment went to the receiver, which is why Section 5 says not to.

### Collusion and retention

`t` servers that keep their shares past deletion rebuild the envelope, but still need to break the receiver's KEM to open it or link it.
Deletion cannot be proved, so this ERC relies on fewer than `t` of the `n` servers keeping shares.
With stake-weighted sampling the odds are those of the Rationale, where `f` is the largest share of stake that colludes; with a registry whose entries cost nothing, `f` is whatever one party chooses to register.

### Transport

Shares travel from the sender to the servers and from the servers to the receiver.
An adversary that records that traffic for `t` servers and later breaks their transport suites rebuilds the envelope.
Transport channels SHOULD use a hybrid post-quantum suite and erase their keys after the session, and Section 8 says what to do when a transport suite breaks.
This is a narrower adversary than one that copies a public channel, since it has to be recording at the time, on the paths to `t` servers.

### Withholding and loss

More than `n - t` withholding servers lose the envelope, and a receiver offline past `expiry` loses it too.
The suites ERC's re-delivery of the opening, and a protocol's reclaim after a timeout, are the recovery paths.

### Retrieval privacy

A server learns when a handle is fetched and from which network address.
Handles differ across servers and follow from a seed only the locator carries, so servers learn nothing from comparing handles, but the fetch times of one receiver can be correlated across servers unless the receiver fetches through an anonymity network and spreads its fetches in time.

### Denial of service

Uploads cost a server storage, so servers SHOULD require payment per upload, for example prepaid blind tickets, which also keep the payer unlinked from the share.
A sender can upload bad shares; the receiver detects them with `H(c)` and the AEAD, and the payment's own value is the sender's incentive not to.

## Copyright

To be waived via CC0 by the authors at filing, as EIP-1 requires.
