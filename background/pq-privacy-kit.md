# A post-quantum privacy kit

In this note we list the parts that a private payment protocol needs once it moves to
post-quantum cryptography, and the keys in each part that have to rotate. The parts follow a
public note by Kukreti, Gupta, Kaptchuk and Miers, "A note on decomposing Zerocash and Zexe-style
protocols for post-quantum and post-compromise security" (version 0.3.1, December 12, 2026; "the
Miers note" below). The KEM layer and the section on key rotation add our own work.

The Miers note calls itself a planning document. It has no formal definitions, no security proofs
and no implementation by its authors, and it labels its picks as opinion. It is not the plan of
Zcash or of any other project, and Zcash's own drafts are in `pq-deployments.md`.

## The fixed core

The Miers note fixes three things in consensus and in the proof statement, and leaves the rest to
choices that can be made, and changed later, one at a time:
- an account state that only its owner rewrites. The ledger holds a commitment to the balance, a
  master secret `msk`, a verification key `vk` and the set of note nullifiers the account has
  taken in. Each update reveals the old account nullifier and `vk`, and commits to new ones that
  the owner picks
- an address that is a string bound to one account: by default `H1(msk, sk_addr)` for a secret
  `sk_addr` per address, which has to be binding and hiding; or a name such as `user@domain`; or a
  post-quantum public key, where notification stays on the ledger
- a spend authorization that the proof does not inspect. The proof checks only that `vk` matches
  the commitment, and validators verify the signature outside it, so the signature scheme can
  change without changing the proof statement

A payment is a note `Com(addr, amt, nonce; r)` that the payer posts. The recipient takes it into
the account with an update that proves the note is on the ledger, that the address is theirs, and
that the note's nullifier is not yet in the account's set. In the variant the Miers note
recommends, that nullifier stays inside the account, so no output of a pseudorandom function
appears on the ledger.

## The modules

| Module | Options | The Miers note's pick |
|---|---|---|
| payment notification | a post-quantum ciphertext per payment on the ledger; off the ledger, through a messenger, the recipient's mailbox, or a data-availability layer that deletes after a fixed time | off the ledger |
| address | a hash; a name; a post-quantum public key or its hash | a name of the form `user@domain`, whose domain also tells the payer where to send the notification |
| note nullifier | public, as in Zerocash; private, inside the account | private |
| spend authorization | a post-quantum signature such as ML-DSA-44; that plus a legacy hardware wallet's elliptic-curve signature, checked inside the proof; a threshold key or other logic | ML-DSA-44 plus the legacy hardware wallet |
| where the signature is verified | by validators; inside the spending proof; inside an aggregate proof | by validators, while proofs are not aggregated |
| proof system | hash-based with zero knowledge (GordieHowe); hash-based without it (BinarySpartan, Flock); STARKs, WHIR-based, VOLE-in-the-head, lattice-based | GordieHowe |
| hash inside the proof | SHA-256; SHA3-256; an arithmetization-friendly hash such as Poseidon | SHA-256; the authors would not use Poseidon |
| aggregation | none; later, in the mempool or by block producers | none at first |
| redundancy | Sapling's proof in parallel, over both trees; a second post-quantum proof system | Sapling in parallel, if engineering allows |
| devices and recovery | one device with seed recovery; several devices, synced onchain or through a third party | one device with seed recovery |

The Miers note quotes measurements by GordieHowe's authors, taken on December 11, 2026 on an AMD
EPYC 9754, on a stand-in circuit of 150 SHA-256 compressions. The complete update circuit has not
been benchmarked. Not re-run here.

| GordieHowe V2, one thread (eight) | Prove | Verify | Proof |
|---|---|---|---|
| without the signature | 67.4 ms (18.5) | 10.2 ms (4.6) | 55.5 KiB |
| with the ML-DSA-44 signature verified inside | 129.4 ms (28.2) | 31.8 ms (10.0) | 123.9 KiB |

Aggregating a block of 256 payments is projected at 7.4 to 9.0 KiB per payment. That aggregate has
not been built or timed end to end.

## Where the KEM sits

Every notification option needs a KEM somewhere:
- on the ledger, the KEM ciphertext is the notification. This is the option that the suites draft
  in `erc/` standardizes, with a suite id in every envelope and an ordered list of suites per
  receiver. An ML-KEM-768 ciphertext is 1,088 bytes (FIPS 203), and on a permanent log it opens
  for whoever later obtains the receiver's key
- in a data-availability layer that deletes, such as Ethereum's blobs, which the network keeps for
  "around 18 days" (EIP-4844, quoted in `POST.md`), a ciphertext stays readable to anyone who
  archived it within the window. Thus its forward privacy is limited by the lifetime of the
  receiver's key: an archived copy opens for whoever obtains the key before the receiver deletes it
  (Miers note, Section 7.1)
- off the ledger, the channel runs a KEM of its own. The Miers note points to Signal and MLS,
  which ratchet their keys and are adding post-quantum key exchange, and to a self-certifying
  address `(H1(msk, sk_addr), H3(desc))`, whose channel description `desc` can name a
  post-quantum key

In the last two cases the KEM leaves consensus, and the suite id belongs in the list or the
channel description that the payer checks against the address. `railgun/` already does this for
one case, in its scenario 7, which delivers a suite list off chain and checks it against a 31-byte
commitment in the address (`railgun/README.md`).

## Key rotation

Every key in the kit has a lifetime. Rotating a key does three things:
- it bounds what one compromise reveals: a stolen key opens what was sent to it while it was in
  use
- once the old secret key is deleted, it gives forward privacy: a later compromise does not open
  what was sent before
- after the next rotation, it gives post-compromise privacy, provided the new key comes from fresh
  randomness. A key derived from the stolen state, by a hash chain for example, is known to the
  thief too

Note that rotation does not help against a break of the algorithm itself. A broken KEM gives up
the secret key from the public key, so every stored ciphertext under that key opens whether or not
the receiver deleted it. Against a break, only a suite change helps, and only for payments made
after it (draft, "What this ERC protects, and what it does not"). Against an attack that has to
run once per key, rotation multiplies its cost by the number of keys.

### The spend authorization key

ERC-5564's scheme 1, ERC-8441 and the draft's spending scheme `0x01` spend each stealth address
with a secp256k1 key derived from one registered spending key. In the Miers note's design, the
owner installs a new `vk` at every update, outside the proof, and a hardware wallet signs only
after checking that the new commitment holds its next key. Under the draft's `0x02`, the stealth
address is a smart account, and the receiver should rotate its validator in the account's first
transaction, so that the secp256k1 key signs once (`spending.md`). We ran this in `wallet/`, and
a registry write signed with the rotated-out key was refused (scenario 6 in
`bench/results/2026-12-16-wallet-scenarios.json`, at `c3eeb13`).

Rotating this key at every update, as the Miers note does, gives post-compromise control of funds:
a thief who does not spend before the owner's next update loses the ability to. Rotating it once,
as `0x02` does, is how spending moves to a post-quantum signature without a new address.

### Account nullifiers and commitment randomness

Zcash derives nullifiers from a long-lived key, so one compromise of a device identifies every
past and future spend (Miers note, Section 1). In the Miers note's design both are fresh and
random at every update, so earlier updates cannot be recognized after a compromise. This needs no
schedule, since it happens with every update.

### Address secrets

A recipient makes a new address per payer or per use, offline and at no cost, since nobody scans
the chain. Deleting `sk_addr` retires an address. The account's stored nullifiers can then no
longer be tied to the payments it received, but a note sent to it later is lost. The Miers note
offers two remedies: notes that the payer can reclaim after an expiry height, and addresses that
commit to their own expiry, `H1(msk, sk_addr, T)`, so the account can prune its set of nullifiers.

### Viewing keys

ERC-5564, ERC-8441 and the draft use long-lived viewing keys, and the draft says so ("What this
ERC protects, and what it does not"): "there is no forward secrecy: whoever later obtains one reads
every envelope sent to it". The draft already has the pieces to rotate them:
- the receiver publishes a new list in its registry entry. Where the address carries a commitment
  to the list, a sender "MUST NOT pay from keys that match the old one" once the published
  commitment changes (Section 4.1)
- the scanner tries every viewing key it holds for a suite, newest first (Section 7), so the
  receiver can keep old keys while payments under them may still arrive. In the Lean model,
  `pay_found` (`spec/lean/Lists.lean`) proves that a payment from the current list is found
  while the receiver also holds older keys
- the end-to-end run rotated a frame account's key and replaced its registry entry in one
  transaction of 935,239 gas, and a forged write signed by the old key was refused
  (`bench/results/2026-12-16-e2e.json`, at `c3eeb13`)

The draft does not say how long a list lives, how long a sender may cache it, or when the receiver
may delete an old key. Those three choices set the forward-privacy window, since the receiver can
delete a key only after every sender has stopped paying to it. Each rotation is also a public
registry write tied to the registrant, so the times of rotations are public. It also publishes a
new key, of 1,184 bytes for ML-KEM-768 (FIPS 203) and 1,216 for X-Wing (draft-06). Off the ledger,
the channel's ratchet rotates per message, and the Miers note suggests that `desc` name a
long-term identity key that signs the rotating ones.

### Pairwise seeds

Where two parties are already in contact, payments can use a shared seed and no public-key
ciphertext (`POST.md`, "When no PKE is left"). Scenario 8 in `wallet/` ratcheted the seed after
every two payments, with `k <- SHA3-256("pqsap/no-pke/ratchet" || k)`, and Alice erased each old
seed once its payments were swept (`bench/results/2026-12-16-wallet-scenarios.json`). Erasing
old seeds gives forward privacy. Each seed is a hash of the one before, so the ratchet gives no
post-compromise privacy, which needs fresh randomness mixed in, as a KEM ratchet does.

### The registry's authorization key

An ERC-6538 entry written by an externally owned account is authorized by ECDSA, which a quantum
computer forges. The draft's pause rule bounds a forged list to stopping payments, as long as the
sender's trusted list predates the forgery (Section 5). After the break, a receiver can change its
list, to rotate or for any other reason, only with an authorization that survives the break. Thus
this key has to rotate first, to a post-quantum validator, as the frame account's key rotated in
the end-to-end run above. In behavior test E it rotates to WOTS+ one-time keys over keccak256 in
the transaction that deploys the account and writes its entry
(`bench/results/2026-12-16-erc-behaviour-tests-2.json`).

### The seed and recovery

Recovery from a seed works against forward privacy, since whatever the seed recovers, a thief of
the seed recovers too. The Miers note lists four answers:
- derive keys from the seed by a ratchet and keep the seed offline, so that a device compromise
  has the properties above and a theft of the seed reveals the history, as in Zcash today
- split each key 2-of-2 with a deletion service that discards its shares of old keys
- build a separate backup mechanism
- leave backup to wallets

### What does not rotate

In the Miers note's design, `msk` is fixed for the life of an account, since the ledger admits one
account per `msk`. A new `msk` is a new account, and a busy user can hold several.

## Rotation and suite changes

In the draft, a key rotation and a suite change use one mechanism, a new list. A rotation answers
a compromised device or a schedule, and protects against a later compromise. On the other hand, a
suite change answers cryptanalysis, and protects payments made after it. A rotation that keeps
the suites is a new list with the same ids and new keys, so the senders' choices and deny lists
are unaffected. After a notice that the list's authorization broke, the pause rule treats a
rotation like any other change: the sender pauses unless the new list is authenticated by
something that survives.

## Open items

- a schedule: how long a list lives, how long senders cache it, and when old viewing keys are
  deleted. The draft sets none
- the Lean model holds older viewing keys but does not model deletion, and no theorem states
  forward or post-compromise privacy
- the Miers note argues its security properties informally (its Section 5)
- an end-to-end formal specification, which the Miers note ranks high among priorities outside its
  scope. `spec/kem` gives one for the KEM module, with the programs proved to compute ML-KEM and
  X-Wing on inputs where each matrix entry samples within 1,029 SHAKE128 blocks, and FrodoKEM with
  SHAKE on every input (`spec/kem/README.md`, "Functional correctness"); GordieHowe's Lean results are stated
  per statement, and the payment circuit is not yet among them

## Sources

- Kukreti, Gupta, Kaptchuk and Miers, [A note on decomposing Zerocash and Zexe-style protocols for
  post-quantum and post-compromise security](https://secparam.com/pq_zcash_zexe.pdf), version
  0.3.1 (77a8926), December 12, 2026. All versions are linked from
  [secparam.com](http://secparam.com/). We read it on December 15, 2026, and the PDF we read has
  SHA-256 `fcdb4e0ad03fb69f2b306f0ee3dbc5eddb89ecf77bf542cd6e28fb94c1e46677`
- [ZIP 2005](https://zips.z.cash/zip-2005), quantum recoverability, which the Miers note
  describes as Zcash's first step
- [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) for ML-KEM sizes, and
  [draft-connolly-cfrg-xwing-kem](https://datatracker.ietf.org/doc/draft-connolly-cfrg-xwing-kem/)
  for X-Wing's
- the suites draft, `erc/erc-agile-kem-suites.md`: Sections 4.1, 5 and 7, and "What this ERC
  protects, and what it does not"
