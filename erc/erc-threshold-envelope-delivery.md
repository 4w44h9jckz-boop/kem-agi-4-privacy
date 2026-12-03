---
eip: TBD
title: Threshold delivery of payment ciphertexts
description: Split a payment's ciphertext t-of-n among servers the sender picks at random from an epoch's set, and announce only an encrypted pointer
author: TBD
discussions-to: TBD
status: Draft
type: Standards Track
category: ERC
created: 2026-12-03
requires: 5564
---

<!-- Draft, not filed. The number, authors, discussion link and copyright waiver are set at filing. -->

## Abstract

A one-pass private payment to a stranger needs a ciphertext that only its receiver can open, and today that ciphertext goes on a public channel, where anyone can copy it and keep it until the receiver's key breaks.
This ERC keeps the ciphertext off the public channel.

The sender encrypts the payment to the receiver's key as the payment protocol already does, giving a ciphertext `C`.
It encrypts `C` under a fresh symmetric key `K`, splits `K` t-of-n with Shamir's scheme, and either erasure-codes the encrypted `C` across the same servers or publishes it. It blinds each server's share under a key derived from a secret seed and uploads one share to each of `n` servers: the first `n` of the current epoch's server set, shuffled under that seed with the beacon chain's swap-or-not shuffle.
On the public channel it announces only a pointer, encrypted to the receiver's key: the epoch, the seed, the threshold and hashes.
The receiver opens the pointer, recomputes the servers and handles, fetches `t` shares, checks each one, rebuilds `K` and the encrypted `C`, decrypts it and processes `C` as the payment protocol would.
Servers delete a share when the receiver asks, or after a fixed number of epochs.

Servers only store, return and delete.
They hold no keys, decrypt nothing and never talk to each other, so the set can be as large as a deployment wants.
Before a break of the receiver's key, servers learn nothing about a payment even if all `n` of its servers collude.
After a break, the pointer names the servers, and the payment is exposed only if `t` of them kept their shares past retention.

## Motivation

Every one-pass private payment to a stranger rides on a ciphertext under the receiver's public key, and anyone who stores that ciphertext can open it once the key breaks.
On a permanent public channel that is everyone, forever.
Expiring storage helps only against late collectors, and a single mailbox or indexer becomes a party that holds every ciphertext, can withhold it, and sees who fetches it.

A threshold of independent servers sits between the two: no server alone holds a ciphertext, any `t` of `n` deliver it, and each deletes its share after delivery or retention.
The public channel still carries one ciphertext per payment, as it must for a stranger to find the payment, but only a pointer whose value lapses with the shares it names.

Threshold decryption, which a LUCID key publisher (EIP-8184) may run for sealed transactions, needs a common key, its distributed generation, published decryption shares and a deadline.
None of that is needed here: each payment has its own shares, servers never coordinate, and nothing sits on the chain's critical path.
Each payment costs `n` uploads, `t` fetches, `n` deletions and one public pointer, so the load on each of `N` servers is about `n / N` of the payments.

This ERC is for any privacy protocol that carries a ciphertext to a receiver, and is independent of how the receiver's key is chosen or swapped.
It takes `C` as opaque bytes and encrypts the pointer to the receiver's key, under any KEM that is IND-CCA and anonymous.

## Specification

The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in RFC 2119 and RFC 8174.

### 1. Definitions

- `C`, the payment's ciphertext: the bytes a payment protocol would otherwise put on the public channel for the receiver, made under the receiver's key, such as an ERC-5564 announcement's ephemeral public key and metadata or a shielded pool's note ciphertext. This ERC treats `C` as opaque.
- The receiver's key: a public key the receiver publishes for the payment protocol, wherever that protocol keeps it (an ERC-6538 entry, a shielded pool's receiving address), with its KEM's `Encaps` and `Decaps`. That KEM MUST be IND-CCA and anonymous under chosen-ciphertext attack in the key-revealing sense (a ciphertext does not reveal which public key it was made for, even to an adversary who also gets the encapsulated key), each with a published proof for the version used, as the agile KEM suites draft in this directory requires of a suite. With a KEM that is not anonymous, a pointer may reveal its receiver.
- `t` is the threshold and `n` the number of servers per payment, with `1 <= t <= n <= 255`.
- `H` is SHA3-256, `KDF(label, x)` is `H(label || x)`, and `XOF(label, x, len)` is `len` bytes of SHAKE256 of `label || x`.
- `u32be` and `u64be` are big-endian encodings. An epoch is a period of `epochSeconds` fixed by the server set.

### 2. The server set

This ERC specifies the cryptography of delivery. Of the network it needs only this:

- for every epoch `e`, an ordered list `S_e` of server ids, each with an endpoint where shares are stored, fetched and deleted (Section 7), fixed before `e` begins and the same for every party;
- `retentionEpochs`, the number of epochs a server keeps a share after the share's epoch `e` (Section 7), the epoch length, and `maxShareBytes`, the largest blinded share a server accepts, the same for every party;
- that a server which leaves the set keeps serving and deleting the shares it accepted until their retention ends.

How the set is run is a deployment's choice, independent of this ERC: how servers are admitted and what keeps one party from controlling many of them, how they are discovered, how they are reached and with what transport security, and how they are paid for storage. Security Considerations say what each choice must not break.

The following contract interface is one way to provide the set (informative):

```solidity
interface IShareServerSet {
    event ServerJoined(uint64 indexed id, uint64 activationEpoch);
    event ServerExiting(uint64 indexed id, uint64 exitEpoch);

    function epochSeconds() external view returns (uint64);
    function retentionEpochs() external view returns (uint64);
    function maxShareBytes() external view returns (uint64);
    function currentEpoch() external view returns (uint64);
    /// The ids active in `epoch`, ascending; fixed before `epoch` begins.
    function activeServers(uint64 epoch) external view returns (uint64[] memory);
    /// Where shares are uploaded and fetched, as a UTF-8 URI; readable until the server's
    /// exit epoch plus `retentionEpochs`, since an exited server still serves (Section 2).
    function endpoint(uint64 id) external view returns (bytes memory);
}
```

With it, a join or exit requested in epoch `e` takes effect at `e + LOOKAHEAD`, so the set of an epoch is fixed before it begins, and senders and receivers read `activeServers(e)` from finalized state.
Such a deployment might take a bond per server, cap joins per epoch, hold a bond for at least `retentionEpochs` after exit, or derive the set from the validator set; another might publish `S_e` off chain under an onchain commitment.

### 3. Splitting and blinding

The sender:

1. pads `C` to `c = C || 0x80 || 0x00 ... 0x00`, of the smallest length that is a multiple of `PAD`;
2. draws a 32-byte key `K` and a 12-byte nonce from a cryptographically secure random number generator, and wraps `c`: `C' = nonce || ChaCha20-Poly1305(K, nonce, c, ad = "pqsap/delivery/v2")`;
3. splits `K` with Shamir's scheme over GF(2^8) with polynomial `0x11d`, byte by byte, with fresh random coefficients of degree `t - 1`, into key shares `K_1 .. K_n` at the points `x = 1 .. n`;
4. chooses where `C'` lives, its placement:
   - placement 0, on the servers: erasure-codes `C'` with a systematic Reed-Solomon code over the same field, padding it with zero bytes to `t` equal chunks, which are the values at `x = 1 .. t` of one polynomial per byte position, fragment `F_x` being its value at `x`; share `s_i = K_i || F_i`;
   - placement 1, published: share `s_i = K_i`, and `C'` goes on the public channel with the pointer (Section 5);
5. draws a 32-byte `seed` from a cryptographically secure random number generator, and takes `e`, the current epoch;
6. derives, for `i = 1 .. n`:
   - `h_i = KDF("pqsap/handle/v1", seed || u32be(i))[0..16]`, the share's handle;
   - `k_i = KDF("pqsap/blind/v1", seed || u32be(i))`, its blinding key;
   - `d_i = KDF("pqsap/delete/v1", seed || u32be(i))`, its deletion secret;
7. blinds each share, in one of two modes:
   - mode 0, hashed: `b_i = s_i XOR XOF("pqsap/blind-stream/v1", k_i, len(s_i))`;
   - mode 1, sealed: `b_i = ChaCha20-Poly1305(k_i, zero nonce, s_i, ad = h_i)`.

### 4. Choosing servers and uploading

```
Select(seed, e, n):
    S = S_e;  N = len(S)                      # fails if n > N
    sel = KDF("pqsap/select/v1", seed || u64be(e))
    return [S[compute_shuffled_index(j, N, sel)] for j in 0 .. n-1]
```

`compute_shuffled_index` is the function of the consensus-specs phase0 beacon chain: the swap-or-not shuffle with SHA-256 and `SHUFFLE_ROUND_COUNT` rounds.
The `i`-th server of the payment is entry `i - 1` of `Select(seed, e, n)`, and it receives share `i`.

The sender:

1. uploads `(h_i, H(d_i), e, b_i)` to the `i`-th server, over a confidential channel, and SHOULD do so through an anonymity network, with an independent delay per share;
2. waits for an acknowledgement from every server before it announces the pointer; if a server refuses or does not answer, it sends `d_i` to every server that acknowledged, so that they delete what they stored, and starts again from Section 3 step 2, so with a new `K`, nonce and seed, a bounded number of times.

A sender chooses `t`, the mode and the placement so that every `b_i` is at most `maxShareBytes`: a server refuses a larger one, and a new seed does not change its size.

A sender MUST NOT publish a share on any public channel, blinded or not.

### 5. The pointer

```
body    = 0x02 || mode(1) || placement(1) || t(1) || n(1) || u32be(len(C')) || u64be(e) || seed(32) || H(C)(32)
          || [H(b_1) || .. || H(b_n)]
pointer = kem_ct || view_tag(1) || ChaCha20-Poly1305(KDF("pqsap/pointer/v1", ss), zero nonce, body, ad = kem_ct || view_tag)
```

- The share hashes are present in mode 0 only, so `body` is 81 bytes in mode 1 and `81 + 32n` in mode 0.
- `(kem_ct, ss) = Encaps(receiver's key)`, with fresh randomness, apart from any encapsulation inside `C`; `view_tag = KDF("pqsap/pointer-tag/v1", ss)[0]`. The pointer key is used once.
- When the receiver publishes several keys under one suite list, as under the agile KEM suites draft in this directory, `kem_ct` is preceded by the chosen `suite_id`, in `ad` too, the sender chooses the suite as that draft's Section 5 says, and `ss` is that draft's `ss` (its Section 3) for the suite. The view tag and the pointer key then follow from it as above.
- The pointer goes on a public channel the receiver scans. On Ethereum this ERC uses ERC-5564's announcer as that channel for every payment protocol, stealth addresses or not: `announce(POINTER_SCHEME_ID, address(0), [suite_id ||] kem_ct, view_tag || u16be(len(sealed_body)) || sealed_body || [C'])`, with `suite_id` as in the previous bullet and `C'` in placement 1 only, so that a scanner splits the metadata before it opens the body. The announcer checks no key format, so a shielded pool's receivers scan pointers there as a stealth-address wallet does. A deployment MAY use another public channel that its receivers scan. Any account MAY announce a pointer on the sender's behalf.

The sender SHOULD NOT announce the pointer in the transaction that pays the receiver, and SHOULD let some time and other announcements pass between the two: after a break of the receiver's key the pointer tells who it was for, and its place in the paying transaction would tell which payment.

### 6. Receiving

A scanner processes pointers under `POINTER_SCHEME_ID` as it processes announcements of the receiver's scheme, up to the view tag, which for a pointer is `KDF("pqsap/pointer-tag/v1", ss)[0]` (Section 5), not the scheme's own, then opens `body`.
A pointer that fails to open is skipped, and so is one that opens but is malformed:

- a version other than `0x02`, a mode or placement other than 0 or 1, `t = 0`, `t > n`, or `n` above `len(S_e)`;
- a body of other than 81 bytes in mode 1, or `81 + 32n` in mode 0;
- a `len(C')` that is not 28 bytes more than a positive multiple of `PAD`;
- in placement 1, a `C'` whose length is not `len(C')`, and in placement 0, any bytes after the sealed body.

For an opened pointer, the receiver:

1. computes `Select(seed, e, n)` from `S_e` and the handles, blinding keys and deletion secrets;
2. fetches blinded shares from the servers, in any order, and SHOULD do so through an anonymity network;
3. checks each one, against `H(b_i)` in mode 0 or by opening it in mode 1, discards any that fails, and fetches from another server until it holds `t` valid shares;
4. unblinds them; recovers `K` from the key shares by Lagrange interpolation at 0, and `C'` from the fragments by interpolation at `x = 1 .. t`, cut to `len(C')`, or, in placement 1, from the announcement; decrypts `C'`, removes the padding and checks `H(C)`;
5. processes `C` as the payment protocol processes the ciphertext it would otherwise have announced;
6. sends `d_i` to each of the `n` servers, which then delete the share.

If fewer than `t` valid shares can be fetched before the end of epoch `e + retentionEpochs`, the payment's ciphertext is lost; the payment protocol's re-delivery or reclaim applies.

### 7. Servers

A server offers three operations at its endpoint: store, fetch and delete. Their wire encoding is a deployment's; the reference implementation's is HTTP with JSON. A server:

- stores `(h_i, H(d_i), e, b_i)`, accepting `e` only for the current epoch or the one before, and refusing a handle it already holds or a `b_i` above `maxShareBytes`;
- returns `b_i` to anyone who presents `h_i`, until the end of epoch `e + retentionEpochs`;
- deletes the share on receiving `d_i` with `H(d_i)` matching, and at the end of that epoch in any case;
- keeps no record of who uploaded or fetched a share beyond what its transport needs;
- MUST NOT forward a share, and sends no message to another server.

A server cannot prove that it deleted a share; Security Considerations say what the threshold does about that.

### 8. A commitment for third parties

A contract that must hold a payer to a payment, such as an escrow, MAY take a public commitment `com = KDF("pqsap/commit/v1", salt || C)` with `salt = KDF("pqsap/salt/v1", seed)`.
The salt keeps `com` from matching `C` for anyone who does not hold the pointer, so a public commitment does not let shares be matched to a payment.
Where the payment protocol's encryption is a function of the receiver's public key, the encryption randomness and the plaintext, the sender opens `com` on a challenge by revealing the salt, the randomness and the plaintext, from which anyone recomputes `C`.
Opening exposes that payment, so the commitment is for disputes, and the receiver checks its own payment directly.

### 9. Constants

| name | value |
|---|---|
| `POINTER_SCHEME_ID` | TBD at filing; the reference implementation uses `0x50514150` |
| `PAD` | 256 bytes |
| `LOOKAHEAD` | 2 epochs |
| `SHUFFLE_ROUND_COUNT` | 90, as in the consensus-specs phase0 |
| RECOMMENDED `(t, n)` | `(3, 5)` |
| RECOMMENDED `epochSeconds`, `retentionEpochs` | 86,400 and 17: a share is accepted from the start of its epoch `e` and kept to the end of `e + 17`, so it lives at most 18 days, within the 4,096 epochs (about 18.2 days) for which EIP-4844 keeps blobs, and the receiver has at least 16 days to fetch it |
| RECOMMENDED mode | 0 for `n <= 9`, 1 above |
| RECOMMENDED placement | 0, on the servers |

## Rationale

### Why split a key, not the ciphertext

Splitting `C` itself with Shamir's scheme makes every share as large as the padded ciphertext. Encrypting `C` under a fresh key, splitting only the 32-byte key and erasure-coding the encrypted ciphertext, as Krawczyk's "secret sharing made short" does, stores about `n / t` times the ciphertext plus 32 bytes a server.
For a 1,190-byte X-Wing envelope, padded to 1,280 bytes and wrapped to 1,308:

| `(t, n)` | splitting `C` itself | placement 0 | placement 1, on servers | placement 1, published |
|---|---|---|---|---|
| (3, 5) | 6,400 bytes | 2,340 | 160 | 1,308 |
| (5, 9) | 11,520 | 2,646 | 288 | 1,308 |
| (17, 32) | 40,960 | 3,488 | 1,024 | 1,308 |

Mode 1 adds 16 bytes a share.
Below `t` shares, `K` stays hidden with no assumption, and `C'`, as fragments or published, rests on ChaCha20-Poly1305 under a 256-bit key, which a quantum computer weakens only by Grover's square root: the same symmetric layer the payment protocol already uses for its note.
Placement 1 suits a public store whose cost or expiry a deployment prefers, such as blobs: a harvester then holds `C'` for good, but without `t` key shares it holds nothing it can open.
The receiver's scanner still gets back exactly the ciphertext it would otherwise have read from the public channel.

### Why blind the shares

Plain shares link themselves: any `t + 1` Shamir shares of one key lie on one polynomial, as do any `t + 1` fragments of one erasure-coded `C'`, and shares of different payments almost never do.
In the reference simulation a coalition holding `t + 1` plain shares of each of four payments at 3-of-5, mixed and labelled with their points, tested 480 subsets and found exactly the four payments; with blinded shares it found no consistent subset.
Blinding under keys derived from the seed makes the stored shares pseudorandom and independent, so linking or rebuilding a payment's shares needs the seed, which only the pointer carries, encrypted to the receiver.
All `n` servers of a payment pooling their blinded shares rebuild nothing.

### Why per-share hashes and one over the ciphertext

A hash per share in the pointer lets the receiver reject a corrupt share on its own, at the cost of one more fetch, rather than trying subsets.
The hash of `C` checks the result after unblinding, interpolation and padding removal.
The share hashes cost 32 bytes a server in the pointer, 1,379 bytes with X-Wing and a suite id at 3-of-5 and 2,243 at 17-of-32; mode 1 keeps the same per-share check in a tag the server stores, and the pointer at 1,219 bytes whatever `n` is.
Either way the pointer is about as large as the ciphertext it replaces: this ERC changes what a public copy is worth after a break, not how much the public channel carries.
On a local chain, at 3-of-5 under X-Wing (the companion repository's `bench/results/2026-12-03-delivery-node-2.json`, at `a6ddb78`, under this draft at `b2111f6`, whose placement 0 metadata had no length prefix):

| announced | gas |
|---|---|
| `C` itself, 1,190 bytes, as the payment protocol would | 107,416 |
| the pointer, placement 0, mode 0 | 119,704 |
| the pointer, placement 0, mode 1 | 109,464 |
| the pointer and `C'`, placement 1 | 201,624 |

### Why the sender's seed and the beacon chain's shuffle

The beacon chain draws its committees with a swap-or-not shuffle: the first `n` positions of the shuffle are `n` distinct members, computed in `O(n)` hash rounds without shuffling the whole set, and a seed encodes them in 32 bytes whatever `n` is.
The beacon chain seeds its shuffle publicly, from RANDAO, an epoch ahead, because its committees must be known to be held to account.
Here the seed is the sender's and stays secret: a committee known in advance would let an adversary bribe or corrupt the servers that will hold a payment's shares before the payment is made, while a secret seed tells the servers only to the receiver, and to an adversary only after it breaks the receiver's key, by when retention should have removed the shares.
A sender may try seeds until it likes the servers; against its own payment that gains nothing.

### Why epochs

Epochs give sender and receiver one ordered set to agree on, which the pointer names by its epoch, let servers join and leave without breaking the shares they hold, and give retention a clock that does not depend on the receiver.
The lookahead on joins and exits and the bond held past retention follow the beacon chain's activation and withdrawal delays.

### Odds

With servers picked uniformly from a large set of which one party controls a fraction `f`, that party holds at least `t` of a payment's `n` shares (collusion) with probability about `P[Bin(n, f) >= t]`, and at least `n - t + 1` (withholding) with `P[Bin(n, f) >= n - t + 1]`:

| `(t, n)` | stored, X-Wing | `f = 0.1`: collude, withhold | `f = 0.2` | `f = 1/3` |
|---|---|---|---|---|
| (3, 5) | 2,340 bytes | 0.0086, 0.0086 | 0.0579, 0.0579 | 0.2099, 0.2099 |
| (5, 9) | 2,646 bytes | 8.9e-4, 8.9e-4 | 0.0196, 0.0196 | 0.1448, 0.1448 |
| (17, 32) | 3,488 bytes | 1.3e-9, 1.2e-8 | 3.3e-5, 1.4e-4 | 0.0164, 0.0377 |

A Monte Carlo of `Select` over 1,000 servers, 3,000 trials each, agrees with the exact hypergeometric odds: 0.0507 against 0.0575 at 3-of-5 with `f = 0.2`, and 0.017 and 0.036 against 0.0148 and 0.0349 at 17-of-32 with `f = 1/3`.
Collusion only matters after a break of the receiver's key, and only for servers that kept their shares past retention; withholding matters at once.

### Admission is out of scope

The odds hold only if one party cannot cheaply become a large `f`, which is a property of how servers are admitted, not of this ERC.
FOCIL (EIP-7805) gets it from stake: its inclusion list committee is the first 16 validators of each slot's beacon committees, drawn per epoch by a RANDAO-seeded shuffle of the active validators (consensus-specs, `get_inclusion_list_committee`, read 2026-12-03).
LUCID (EIP-8184, read 2026-10-08) leaves it to the sender, who encrypts to a key publisher of its choice "following the key publisher's off-protocol instructions", with "no protocol-level mechanism" for key publishers to assume liability.
This ERC follows LUCID in leaving the choice of set to a deployment, and a deployment that wants FOCIL's Sybil cost can derive its set from the validators.

### No broadcast

The only broadcast is the pointer on the public channel, which a one-pass payment to a stranger cannot avoid.
Everything else is point to point, so servers need no consensus, no common clock beyond the epoch and no simultaneous presence, and a sender that deals inconsistent shares only breaks its own payment, which the receiver detects with the hashes.

## Backwards Compatibility

This ERC adds a `schemeId` for pointers and uses ERC-5564's announcer as deployed; a deployment may add a server set contract (Section 2).
A payment protocol that adopts it stops publishing `C` and announces the pointer instead; scanners that do not know `POINTER_SCHEME_ID` skip pointers.

A protocol can adopt it only where the pointer can be posted apart from the paying transaction, and where nothing in the paying transaction commits to `C` in a way that later identifies it:

- A stealth-address payment pays the stealth address in one transaction and lets anyone announce the pointer in another; the receiver derives the stealth address from `C` and finds the payment on chain.
- A protocol that binds its ciphertext into the paying transaction's proof, as a shielded pool binds a variable memo by hash, has to stop binding `C` there, binding at most the hiding commitment of Section 8. A hash of `C` in the paying transaction would let whoever later collects `t` shares match `C` to its payment, and a pointer posted in that transaction would tell, after a break, which payment went to the receiver.
- The receiver then recognizes its payment from `C` as before, for a shielded pool by recomputing the output note's commitment from the opened note.

## Test Cases

Vectors are in the companion repository's `erc/assets/delivery-vectors/`, with each file's SHA3-256, the command and the commit in its README: the padding, `compute_shuffled_index` and `Select` on a fixed set and seed, the wrap under a fixed key and nonce, the key split at fixed coefficients, the fragments and the shares, the handles, blinding keys and deletion secrets, both blinding modes in both placements, the pointer body for three mode and placement pairs, and the salt and commitment.
Every input comes from a labelled SHAKE256 stream, so they regenerate byte for byte. The pointer vectors seal the body under the simulation's stand-in KEM; the body does not depend on the KEM.

Behaviour, as the simulation of the Reference Implementation section checks it:

| test | outcome |
|---|---|
| at 3-of-5 and 17-of-32, in both modes, and at 3-of-5 in placement 1: all servers honest, or `n - t` withholding | the receiver finds the payment |
| `n - t + 1` withholding | the ciphertext is lost |
| one server returns a corrupt share | it is rejected on its own; the receiver makes `t + 1` fetches |
| the set changes between the payment's epoch and the fetch | the receiver resolves the servers from the pointer's epoch, and an exited server still serves |
| the receiver fetches after `retentionEpochs` | the ciphertext is lost, and honest servers hold nothing |
| five payments | `n` uploads, `t` fetches and `n` deletions each, one pointer each, no message between servers |
| a coalition with `t + 1` shares of each of several payments, plain or blinded | plain: every payment's shares found; blinded: none |
| an adversary later breaks the receiver's key, with the public channel (and `C'` in placement 1) and the shares that servers kept | it links and reads a payment only if `t` of its servers kept their shares |
| `C` on the public channel; the pointer in the paying transaction; the pointer apart, shares deleted | all four payments linked and read; all linked, none read; none linked |
| a body that opens but has a wrong version, mode, placement, threshold, length or `len(C')`; `n` above the set; a published `C'` of the wrong length | skipped, as a pointer that fails to open |
| a commitment to `C`, and its opening | it does not match without the salt; an honest opening verifies; a commitment to garbage cannot be opened |

## Reference Implementation

The companion repository's `delivery/sim.py` simulates this ERC in memory, with the shuffle transcribed from the consensus-specs phase0 and checked against a separate transcription of its full-permutation form.
Its record at `9936b22` is `bench/results/2026-12-03-delivery-sim-5.json`, with all 37 checks passing.
Its ChaCha20-Poly1305 and X25519 are written from RFC 8439 and RFC 7748 and checked against their test vectors; its KEM is a Diffie-Hellman stand-in and its payment address a hash, so it checks the delivery layer, not a payment protocol.
`delivery/vectors.py` generates the test vectors from it; those of `c3e5e32` are in `erc/assets/delivery-vectors/`.
The companion repository's `delivery-node/` is a standalone share server, sender and receiver over HTTP, in Rust, with a demo of twelve servers on a local chain.
It reproduces every vector of `c3e5e32`, and its record at `a6ddb78`, `bench/results/2026-12-03-delivery-node-2.json`, passes all 111 checks under this draft at `b2111f6`, before the length prefix in placement 0, the `retentionEpochs` of 17 and `maxShareBytes`.
A server set contract is not written: the demo reads the set from a file per epoch.

## Security Considerations

### What a later break of the receiver's key exposes

From the public channel, a break of the receiver's key opens the pointer: the epoch, the seed and so the servers, the handles and the blinding keys.
It exposes the payment only together with `t` shares, so only to an adversary whose servers kept them, or that recorded them in transit; in placement 1 it also holds `C'`, which it still cannot open without `t` key shares.
If the pointer was announced in the paying transaction, the break also tells which payment went to the receiver, which is why Section 5 says not to.

### Collusion and retention

Before a break, servers learn nothing from their shares, even all `n` together.
After a break, `t` servers that kept their shares past retention give the payment away.
Deletion cannot be proved, so this ERC relies on fewer than `t` of a payment's servers keeping shares, with the odds of the Rationale; a set whose entries cost nothing makes `f` whatever one party chooses to register.

### Recorded traffic

An adversary that records the uploads or fetches of `t` shares of a payment, and later breaks both their transport and the receiver's key, rebuilds the payment.
Transport channels SHOULD use a hybrid post-quantum key exchange and erase their keys after the session.
This adversary has to be recording at the time, on the paths to `t` servers, which is narrower than one that copies a public channel.

### Withholding and loss

More than `n - t` withholding servers lose the ciphertext, and so does a receiver offline past retention.
The payment protocol's re-delivery of the opening, or a reclaim after a timeout, is the recovery path.

### Retrieval and upload privacy

A server learns when a handle is uploaded and fetched, and from which network address.
Handles, blinding keys and stored shares differ across a payment's servers and follow from a seed only the pointer carries, so servers learn nothing from comparing them, but times and addresses can be correlated across servers unless senders and receivers go through an anonymity network and spread their requests in time.
Padding to `PAD` hides the length of `C` up to its class; a coarser padding hides more at a higher cost.

### Denial of service

Uploads cost a server storage, so servers SHOULD require payment, and how they are paid is a deployment's choice.
A payment made at upload that identifies the sender, such as an onchain transaction per upload, links a payment's shares to each other and to the sender, undoing what the blinding hides; prepaid blind tickets, bought in bulk and redeemed off chain, do not.
A ticket that names its server lets each server stop double spending on its own, with no message between servers; a ticket that names none needs a spent list shared among them, for example onchain.
A sender can upload bad shares; the receiver rejects them with the hashes or tags, and the payment's own value is the sender's incentive not to.

## Copyright

To be waived via CC0 by the authors at filing, as EIP-1 requires.
