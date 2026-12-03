# Threshold delivery: a simulation

`sim.py` runs the delivery of `erc/erc-threshold-envelope-delivery.md` end to end, in memory. A
sender encrypts a payment to the receiver's registered key, as the payment protocol would, giving
a ciphertext C. It pads C and encrypts it under a fresh symmetric key K, giving C'. It splits K
t-of-n with Shamir's scheme and either erasure-codes C' across the same servers, so each share is a
key share and a fragment, or publishes C', so each share is a key share alone. It blinds each share
under a key derived from a secret seed, and uploads the shares to n servers: the first n of the
epoch's server set, shuffled under the seed with the beacon chain's swap-or-not shuffle. On a
simulated public channel it announces only a pointer, encrypted to the receiver, apart from the
paying transaction. The receiver opens the pointer, recomputes the servers and handles, fetches t
shares, checks each one, unblinds them, rebuilds K and C', decrypts, checks the hash of C,
processes the payment and deletes the shares.
Servers delete what is left after a fixed number of epochs.

```bash
python3 -I -B delivery/sim.py [seed]
```

It needs only the standard library and writes `bench/results/<date>-delivery-sim.json` with the
commit and command. Run it from the repository root on a clean worktree, so the record's commit
is the code that produced it.

## What is real and what stands in

| Part | In the simulation |
|---|---|
| the wrap under K, Shamir sharing of K, a systematic Reed-Solomon code for C' | real, ChaCha20-Poly1305 and GF(2^8) with polynomial 0x11d |
| the server choice | real: `compute_shuffled_index` of consensus-specs phase0 (SHA-256, 90 rounds), checked against a separate transcription of `compute_shuffled_permutation` |
| blinding: a SHAKE256 stream (hashed mode) or ChaCha20-Poly1305 (sealed mode) | real |
| handles, deletion secrets, the pointer, the hiding commitment | real, as the draft specifies |
| the server set: epochs, joins and exits with a lookahead, retention in epochs | real, as the draft specifies; admission is not modelled |
| SHA3-256, SHAKE256, ChaCha20-Poly1305, X25519 | real, the last two written from RFC 8439 and RFC 7748 in `prims.py` and checked against the RFCs' test vectors on every run; not constant time |
| the KEM, for C and for the pointer | a stand-in: a Diffie-Hellman KEM over X25519 |
| C | a stand-in for a stealth payment's announcement: a KEM ciphertext, a view tag and a sealed note |
| the payment's address | a stand-in: a hash of the spending key and the tweak |
| transport, payment for storage, a chain | not modelled |

## What it checks

- **Delivery, at 3-of-5 and 17-of-32, in both blinding modes, and at 3-of-5 with C' published:** found with all servers honest and with
  `n - t` withholding; lost with `n - t + 1` withholding; a corrupt share is rejected on its own,
  by its hash or its tag, at the cost of one more fetch. The receiver recomputes the sender's `n`
  distinct servers from the pointer.
- **Rotation:** servers join and leave between the payment's epoch and the fetch; the receiver
  resolves the servers from the epoch in the pointer, and an exited server still serves what it
  accepted. After the retention period the payment is lost and honest servers hold nothing.
- **No broadcast:** for five payments, `n` uploads, `t` fetches and `n` deletions each, one
  pointer each on the public channel, and no message from a server to a server.
- **Linkage before a break:** a coalition holding `t + 1` plain Shamir shares of each of four
  payments, mixed and labelled with their points, finds every payment's shares by checking which
  subsets lie on one polynomial; with blinded shares it finds no consistent subset. All `n`
  servers of a payment pooling their blinded shares do not rebuild C.
- **Harvest after a break:** an adversary that later breaks the receiver's KEM, and holds the whole
  public channel and whatever servers kept, links and reads a payment only if `t` of its servers
  kept their shares past retention (0 to 5 keepers at 3-of-5; 16 and 17 at 17-of-32; 2 and 3 at
  3-of-5 with C' published, which a harvester also holds). With C on
  the public channel it links and reads all four payments; with the pointer in the paying
  transaction it links all four without reading them; with the pointer apart it links none.
- **Commitment:** a public commitment to C, salted from the seed, does not match C without the
  salt; on a challenge, an honest sender's opening (the salt, its encapsulation randomness and the
  note) verifies, and a sender that committed to garbage cannot open it.
- **Malformed pointers:** a body that opens but has a wrong version, mode, placement, threshold,
  length or `len(C')` is skipped, as is one whose `n` exceeds the epoch's set or whose published
  C' has the wrong length; well-formed bodies in both modes and placements open.
- **Sizes and odds:** storage with C' on the servers or published, against splitting C itself, and
  pointer sizes, for a 1,190-byte X-Wing envelope at 3-of-5, 5-of-9 and 17-of-32; binomial odds of one party holding `t` (collusion) or `n - t + 1` (withholding) of
  a payment's servers; and a Monte Carlo of the shuffle over 1,000 servers against the exact
  hypergeometric odds.

`vectors.py` writes the draft's test vectors to `erc/assets/delivery-vectors/` from the same
functions, with every input from a labelled SHAKE256 stream.
