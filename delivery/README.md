# Threshold delivery: a simulation

`sim.py` runs the out-of-band delivery of `erc/erc-threshold-envelope-delivery.md` end to end, in
memory: a sender builds an envelope as the agile suites draft does, encrypts it under a fresh key,
splits the key 3-of-5 with Shamir's scheme and erasure-codes the ciphertext over five servers
picked at random, and announces only an encrypted locator on a simulated public channel. The
receiver scans the pointers, fetches three shares, rebuilds the envelope, checks the payment and
deletes the shares.

```bash
python3 -I -B delivery/sim.py [seed]
```

It needs only the standard library and writes `bench/results/<date>-delivery-sim.json` with the
commit and command. Run it from the repository root on a clean worktree, so the record's commit
is the code that produced it.

## What is real and what stands in

| Part | In the simulation |
|---|---|
| Shamir sharing, Reed-Solomon erasure code | real, over GF(2^8) with polynomial 0x11d |
| SHA3-256, the suites draft's `ss`, view tag, note key and tweak | real |
| ChaCha20-Poly1305, X25519 | real, written from RFC 8439 and RFC 7748 in `prims.py`, checked against the RFCs' test vectors on every run; not constant time |
| the KEM | a stand-in: a Diffie-Hellman KEM over X25519, under the experimental suite id `0xf0`; `wallet/` implements the real suites |
| the payment's address | a stand-in: a hash of the spending key and the tweak |
| transport to and from servers, payment for servers, a chain | not modelled |

## What it checks

- **Delivery:** found with all five servers honest, with two withholding, and with one returning a
  corrupt share (another subset is tried and the hash decides); lost with three withholding, and
  lost after expiry.
- **Harvest:** an adversary that later breaks the receiver's KEM, and holds the whole public
  channel and whatever servers kept, links no payment and reads no note while fewer than three of
  a payment's servers kept their shares, and links and reads that payment once three did. With
  the envelope announced publicly, as the suites draft alone does, it links and reads all four.
  With the pointer in the paying transaction it links all four without reading them, which is why
  the draft says to announce the pointer apart.
- **Selection:** a Monte Carlo of five servers drawn without replacement from a registry of 100,
  with an adversary holding 10, 20 or 33 of them, against the binomial odds the draft quotes.
- **Sizes:** the split of a 1,190-byte envelope, the size of an X-Wing envelope with a 52-byte
  note in the wallet's records, and the pointer's length for X-Wing's 1,120-byte ciphertext.
