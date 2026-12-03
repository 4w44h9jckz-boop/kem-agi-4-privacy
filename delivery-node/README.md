# delivery-node: threshold delivery over real servers and a local chain

A Rust implementation of `erc/erc-threshold-envelope-delivery.md` (at `c72564c`, body version 2:
`C` wrapped under a fresh key, the key split t-of-n, the wrapped `C'` erasure-coded across the same
servers or published with the pointer; `retentionEpochs` 17 and `maxShareBytes`): a standalone share server, a sender and receiver client,
and a demo that runs both on the local chain with twelve servers as separate processes. The draft, `delivery/sim.py`, `delivery/vectors.py`,
`delivery/README.md` and `erc/assets/delivery-vectors/` belong to the draft's owner and are not
edited here; problems found while building are in `notes/erc-and-post.md`.

```text
cd delivery-node
cargo build --release --bins
cargo test --release                  # unit tests, and the vectors under erc/assets/delivery-vectors/
./target/release/delivery-demo        # writes bench/results/<date>-delivery-node.json
```

The crate depends on `../wallet` for the suites, the envelope, the receiver's keys and the
chain helpers, so it builds as the wallet does (liboqs from source, see `wallet/README.md`), and
the demo needs the devnode's Python environment (`chain/setup.sh`).

## What is where

| module | what it does |
|---|---|
| `src/scheme.rs` | Sections 3 to 5 and 8: padding to `PAD`, the wrap `C' = nonce \|\| ChaCha20-Poly1305(K, nonce, pad(C), "pqsap/delivery/v2")`, Shamir over GF(2^8) with `0x11d` at `x = 1..n` for `K`, the systematic Reed-Solomon fragments of `C'`, the shares of both placements, `compute_shuffled_index` and `Select`, the handle, blinding key and deletion secret from the seed, both blinding modes, the pointer body, the salt and commitment |
| `src/pointer.rs` | the pointer to a receiver with several suites: `suite_id` before `kem_ct`, in `ad` too; the suite chosen by the wallet's rule (the suites draft's Section 5); `ss` the suites draft's Section 3 `ss`, the bound secret the wallet's suites decapsulate to; the view tag `KDF("pqsap/pointer-tag/v1", ss)[0]`; the metadata `view_tag \|\| u16be(len(sealed_body)) \|\| sealed_body \|\| [C']` in both placements, split before the body is opened, and a body skipped that does not match what follows it (`C'` of length `len(C')` in placement 1, nothing in placement 0) |
| `src/set.rs` | the server set as a static file per epoch, with `retentionEpochs` and `maxShareBytes` |
| `src/server.rs`, `src/bin/share-server.rs` | the share server of Section 7 |
| `src/client.rs` | the sender (wrap, split the key, erasure-code `C'` in placement 0, blind, select, upload, wait for every acknowledgement; nothing sent if a blinded share would exceed `maxShareBytes`, and the smallest `t` that fits on offer; on a refusal, `d_i` to every server that acknowledged and a new `K`, nonce and seed, at most four attempts, but no retry of a 413) and the receiver (skip a body naming more servers than `S_e`; fetch, check, unblind, rebuild `K` and `C'`, unwrap, unpad, check `H(C)`, delete) |
| `src/payment.rs` | `C` as the wallet's envelope, and the receiver's processing of it: derive the stealth address from `C`, then the wallet's scan |
| `src/conformance.rs`, `tests/vectors.rs` | every value of `erc/assets/delivery-vectors/` recomputed, and each file's SHA3-256 against the vectors' README |
| `src/bin/delivery-demo.rs` | the end-to-end run and its record |

## The share server

It holds no key, decrypts nothing, sends nothing to another server, and logs no request; it
keeps counts by kind and status. HTTP with JSON, bytes in hex:

| request | answers |
|---|---|
| `PUT /v1/share/<handle, 32 hex>` `{"del_hash": hex32, "epoch": int, "blob": hex}` | 201 stored; 400 malformed; 409 handle already held; 413 above `maxShareBytes` (`--max-share-bytes`, the set's value, default 65,536 bytes); 422 epoch neither the current one nor the one before |
| `GET /v1/share/<handle>` | 200 `{"blob": hex}` until the end of epoch `e + retention`; 404 otherwise |
| `POST /v1/delete/<handle>` `{"d": hex32}` | 204 if `SHA3-256(d)` is the stored deletion hash; 403 if not; 404 unknown |
| `GET /v1/epoch` | `{"epoch": int, "retention": int, "max_share_bytes": int}` |

A share is dropped once the current epoch passes `e + retention`. The clock is
`(unix time - genesis) / epochSeconds`. With `--test-mode` the clock is manual and four routes
are added: `POST /test/epoch`, `POST /test/behaviour` (`honest`; `withhold`, which accepts and
never returns; `corrupt`, which flips the last byte of every blob it returns; `retain`, which
keeps a copy of every share it should delete, on request or at expiry), `GET /test/dump` (what it
holds and what it kept) and `GET /test/counts`. Without `--test-mode` those routes are 404.

## The server set file

```json
{ "epoch_seconds": 86400, "retention_epochs": 17, "max_share_bytes": 65536,
  "epochs": { "482120": [ { "id": 1, "endpoint": "http://127.0.0.1:4101" } ] } }
```

`S_e` is the list for epoch `e`, ascending by id. A server that exits keeps its entry in the
epochs it served, which is where a receiver resolves it from (Section 6 resolves the servers of
the pointer's epoch, not the current one), so its endpoint stays readable until its exit epoch
plus `retentionEpochs`, as Section 2's `endpoint(id)` must. No contract, Sybil resistance or payment for storage:
those are a deployment's (Section 2), and out of scope here.

## The demo

One devnode with the ERC-5564 announcer and the ERC-6538 registry, twelve share servers in test
mode (ids 1 to 9 the set, 10 and 11 joining later, 12 outside the set for the interface checks),
a receiver registered with suites `0x01` (X-Wing) and `0x03`, a sender wallet reading the
registry. Each payment is a value transfer to the stealth address; other traffic follows; then a
relayer account announces the pointer as
`announce(POINTER_SCHEME_ID = 0x50514150, address(0), suite_id || kem_ct, view_tag || u16be(len(sealed_body)) || sealed_body || [C'])`, with `C'` in placement 1 only.
`C` is the payment's envelope, which is not announced.

| scenario | checks |
|---|---|
| conformance | every vector file |
| server interface | every status of the table above, 201 at `maxShareBytes` and 413 one byte above; each server reports the set's epoch, retention and `maxShareBytes`; the test routes absent without `--test-mode` |
| delivery 3-of-5: placement 0 in modes 0 and 1, placement 1 in mode 0 | separate transactions; the pointer's fields, with `C'` in placement 1; the share sizes; one seed; the receiver opens only this pointer, recovers `C`, finds the paid address and the note with the wallet's scan, sees the balance; `t` fetches; `n` deletions |
| withholding, both modes | found with `n - t` servers withholding (`n` fetches); lost with `n - t + 1` |
| one corrupt share, both modes | rejected on its own (hash in mode 0, tag in mode 1); `t + 1` fetches |
| second suite | a sender denying `0x01` seals envelope and pointer under `0x03`; the receiver finds it |
| `maxShareBytes` | a 65,400-byte `C` at 1-of-5: its 65,596-byte share is above the limit, and the sender uploads nothing; the smallest `t` that fits, 2, delivers it (one seed, two fetches, `C` recovered); a sender reading a larger limit than the servers' gets 413 from all five and does not draw a new seed |
| set change | share 1's server exits and two join at `e + LOOKAHEAD`; at `e + 3` the receiver resolves from `S_e`, the exited server serves share 1, and `Select` over the current set would name other servers |
| retention | share 1 served in epoch `e + 17`; in `e + 18` every fetch misses and no server holds a share |
| harvest after a break, both placements | the adversary has the receiver's viewing keys, the chain (so `C'` in placement 1) and the retaining servers' dumps: in each placement it reads the payment whose `t` servers retained (address and note), not the one whose `t - 1` did, and none of the others |
| pointer with or apart from the payment | after a break with shares deleted, neither `C` is read; the pointer in the paying transaction links the payment, the pointer apart does not |
| malformed bodies | thirteen pointers sealed to the receiver, each decrypting to a body Section 6 skips (version, mode, placement, `t = 0`, `t > n`, `n` above `len(S_e)`, both wrong lengths, two bad `len(C')`, a short `C'`, no `C'`, bytes after a placement 0 body), and a well-formed control: the scan processes only the control, and sends no request for the others |
| accounting | five payments: `5n` uploads, `5t` fetches, `5n` deletions, five pointers, and the servers received exactly those |
| whole run | per server and kind, requests received equal requests sent by the sender, the receiver and the test driver: no server sent another a message |

The run at `4f9bee1` passes all 117 checks: `bench/results/2026-12-03-delivery-node-3.json`,
with the command, each check's pass flag and detail, and every transaction. Its sizes and gas, at
3-of-5 on the devnode:

| | placement 0, mode 0 | placement 0, mode 1 | placement 1, mode 0 |
|---|---|---|---|
| `C`, the X-Wing envelope with a 52-byte note; padded; wrapped `C'` | 1,190; 1,280; 1,308 bytes | same | same |
| one blinded share | 468 bytes | 484 bytes | 32 bytes |
| stored over the five servers | 2,340 bytes | 2,420 bytes | 160 bytes |
| pointer body | 241 bytes | 81 bytes | 241 bytes |
| pointer announced (`ephemeralPubKey` and `metadata`) | 1,381 bytes, 119,704 gas | 1,221 bytes, 109,464 gas | 2,689 bytes with `C'`, 201,624 gas |
| announcing an envelope of `C`'s length instead | 1,190 bytes, 107,416 gas | | |

Under suite `0x03` the envelope is 1,638 bytes, a share 639 and the placement 0 mode 0 pointer
1,829 bytes for 148,376 gas. The payment itself, a value transfer to a fresh address, used 204,600
gas on the devnode's fork.

The length prefix adds two bytes to the placement 0 pointer and no gas: the devnode runs the
execution specification's `bogota` fork, where each of these announcements pays the EIP-7623
calldata floor, 15,000 gas (`TX_BASE` and a cold account) plus 64 a calldata byte whatever its
value (EIP-7976), and the metadata stays within the same 32-byte ABI words (258 to 260 bytes, nine
words; 98 to 100 in mode 1, four). The formula gives all four pointer figures above exactly
(1,636, 1,476, 2,916 and 2,084 calldata bytes). The prefix would cost 2,048 gas only where it
crossed a word.

Earlier runs: under the draft at `8825a5b` (body version 1, `C` itself split),
`bench/results/2026-12-03-delivery-node.json` at `4e88c76`, 94 checks; under `b2111f6` (no length
prefix in placement 0, `retentionEpochs` 18, no `maxShareBytes`),
`bench/results/2026-12-03-delivery-node-2.json` at `a6ddb78`, 111 checks.

The "pointer in the paying transaction" case needs one transaction that pays and announces, so
the demo deploys a 59-byte helper (its code is listed in `delivery-demo.rs`) that sends the
call's value to the stealth address and forwards the announce call; an observer indexes its
payments from its calldata. The adversary links a payment to a receiver when the payment is in
the transaction of a pointer it opened, the rule of `delivery/sim.py`.

Not modelled: TLS, an anonymity network and per-share delays (the client uploads and fetches in
order over plain HTTP to local servers), Sybil resistance, the registry contract and storage
payment.
