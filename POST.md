<!-- Draft of the post, not yet published. Copied from the authors' working copy on 2026-11-30; changes are made there and copied here. -->

# KEM Agility and Ciphertext Storage for Privacy Protocols

## TLDR;

In this post we discuss KEM agility for privacy protocols, i.e. being able to swap the KEM that carries a secret from a sender to a receiver ASAP, without a new circuit or contract, and where KEM ciphertexts should be stored as a hedge for when a KEM is broken. It follows up on our earlier post, [PQ anonymity for Stealth Address Protocol](https://ethresear.ch/t/pq-anonymity-for-stealth-address-protocol/26094), and its [ERC-8441](https://ercs.ethereum.org/ERCS/erc-8441).

We:
- show that a one-pass private payment to a stranger depends on a KEM ciphertext, which stays exposed to any later attack on that KEM that recovers its secret or identifies its receiver
- abstract crypto agility as a process (prepare, detect, decide, switch, migrate, retire), argue that formal verification can make a swap both fast and safe, and compare how agile each level can be, from wallets to L1
- make it concrete for the KEM: an envelope, a list of suites per receiver and a hybrid default
- require two properties of every KEM a privacy protocol plugs in (IND-CCA and ANO-CCA), and rank KEMs by the assumptions they rely on
- walk through a KEM break, including day 0 and a world with no PKE left
- benchmark candidate KEMs natively, with the best and the worst case
- argue that, as a hedge for broken KEMs, ciphertexts should stay out of centralized and permanent storage, for example split among randomly chosen servers. Mainnet already holds at most 316,091 Railgun note ciphertexts, 25,556 Umbra and 296 ERC-5564 announcements, all on elliptic curves except one announcement of unknown scheme

## Recalling KEM and private payments

Privacy protocols use key exchange (or key encapsulation) and encrypted notes so that a sender can agree on a secret with a receiver non-interactively: the receiver publishes public meta information, the sender combines it with its own secret randomness, and only the receiver (and the sender) can recover what the receiver needs to recognize the payment and spend it (the witness). This matters most for anonymous payment for a service, where the payer and the provider have never talked before.

A KEM (Key-Encapsulation Mechanism) consists of three algorithms:
- KeyGen gives the receiver a public encapsulation key and a secret decapsulation key
- Encaps, run by the sender on the encapsulation key, outputs a shared secret and a ciphertext
- Decaps, run by the receiver with its decapsulation key on the ciphertext, gives the same shared secret

Elliptic curve Diffie-Hellman (ECDH) works the same way, with the sender's ephemeral public key as the ciphertext.

```text
Alice (receiver)                :                 Bob (sender)
                                :
+--------------------+          :
|       KeyGen       |          :
+--------------------+          :
     |         |                :
     |         +----------------:--------------------+
     v                          :                    v
+--------------------+          :          +--------------------+
| decapsulation key  |          :          | encapsulation key  |
+--------------------+          :          +--------------------+
     |                          :                    |
     v                          :                    v
+--------------------+   +------:-----+    +--------------------+
|       Decaps       |<--| ciphertext |<---|  Encaps (fresh r)  |
+--------------------+   +------:-----+    +--------------------+
     |                          :                    |
     v                          :                    v
 shared secret                  :               shared secret
 find the payment, spend it     :               build the payment
```

Alice does not know in advance which payments are hers, so she scans: she decapsulates every announced ciphertext and checks a 1-byte view tag derived from the shared secret.

Protocols of this form include:
- Stealth Address Protocols (SAP): with [ERC-5564](https://eips.ethereum.org/EIPS/eip-5564) or [ERC-8441](https://ercs.ethereum.org/ERCS/erc-8441) the sender pays a fresh stealth address and announces the ciphertext through a singleton announcer contract. With [ERC-6538](https://eips.ethereum.org/EIPS/eip-6538) the receiver registers its stealth meta address, one per schemeId. Umbra is an earlier stealth payment protocol with its own contract
- shielded pools with private transfers: in Railgun, and in Aztec on L2, a transfer creates new notes for other users, each with an encrypted note for its owner
- Tornado Cash and Privacy Pools have no transfers: the depositor withdraws to a new address, and below we see why they need no ciphertext

## Ciphertext is necessary

One may attempt to think of the receiver "magically" getting the sender's randomness without any ciphertext (by "magic" we mean some cryptographic black box, as in a common ELI5). Unfortunately that is impossible, and we can show it by contradiction.

> Alice publishes some public meta information $\mathit{pk}$ and keeps its associated meta secret $\mathit{sk}$. Bob, who has never talked to Alice, picks fresh secret randomness $\rho$, his advantage over a public observer, and pays her in one pass. Let $P$ be the public data fixed before Bob picks $\rho$ (the chain so far, the registry, Alice's public keys), and $D$ everything the payment publishes. Alice finds the payment with a value $w$ computed from $(\mathit{sk}, P, D)$, e.g. the view tag and the stealth address tweak, or a note's secrets, and Bob knows $w$, since he builds the payment from it. Alice's own spending key is not part of $w$.

> The property we need is secrecy of $w$: an observer with $(\mathit{pk}, P, D)$, running in time $t$, computes $w$ with probability at most $2^{-\lambda}$. Anonymity needs it, since whoever has $w$ can test the stealth address against each candidate receiver, but it is weaker: a payment that names its receiver can still keep $w$ secret.

> Suppose Alice could compute $w = F(\mathit{sk}, P)$ without $D$. Bob computes $w = G(\mathit{pk}, \rho, P)$ for every $\rho$ he may pick, and $w$ does not depend on $\rho$, so $w = G(\mathit{pk}, \rho_0, P)$ for a fixed public $\rho_0$, i.e. anyone can compute $w$, which contradicts privacy.

> Thus the payment has to carry something derived from $\rho$ that only $\mathit{sk}$ can use, i.e. a ciphertext under $\mathit{pk}$, in a field of its own or folded into other payment data. It also has at least $\lambda$ bits. Anyone can run Bob's algorithm, which takes less than time $t$, on a fresh $\rho'$, and its $w'$ equals $w$ with probability $2^{-A_2(w \mid \mathit{pk}, P)}$, so privacy needs the collision entropy $A_2(w \mid \mathit{pk}, P) \ge \lambda$, and hence the Shannon entropy $A(w \mid \mathit{pk}, P) \ge \lambda$ (we write $A$, since $H$ is a hash below). Given $\mathit{pk}$, $w$ depends only on $\rho$, which is independent of $\mathit{sk}$, so $A(w \mid \mathit{sk}, P) = A(w \mid \mathit{pk}, P)$, and Alice recovers $w$, so $A(w \mid \mathit{sk}, P, D) = 0$. With $|D|$ the length of $D$ in bits (fixed, or the expected length of a prefix-free encoding),

> $$|D| \ge I(w; D \mid \mathit{sk}, P) = A(w \mid \mathit{sk}, P) - A(w \mid \mathit{sk}, P, D) \ge \lambda$$

> For $\lambda = 128$ that is 16 bytes, while X25519 sends 32 bytes and ML-KEM-768 1,088.

There are three ways around the argument:
- self-payment: if the payer is the payee, Alice already knows $\rho$, which is why Tornado Cash and Privacy Pools have no ciphertext, and no private transfers either
- interaction: Alice first gives Bob fresh randomness in an invoice, which, unless handed over in person, is itself encrypted to Bob
- state: later secrets come from a shared key and a counter, as the pairwise schemes in our earlier post do, but the shared key comes from a first-contact ciphertext, from meeting in person, or from static non-interactive key exchange (NIKE) keys both published in advance (static-static Diffie-Hellman, say), which gives Bob a long-term secret beyond $\rho$ and moves the key material from the payment to registration

Hence a one-pass payment to a stranger that keeps $w$ secret, as an anonymous one has to, depends on a KEM ciphertext, and so do the ways around it that we know of, unless the two have met, share a trusted introducer or have both published static NIKE keys. An archived payment then stays exposed to any later attack on that KEM (or NIKE) that recovers its shared secret or identifies its receiver.

The elliptic curve KEMs used today fall to a cryptographically relevant quantum computer (CRQC), and a post-quantum (PQ) KEM can fall classically too: SIKE reached the fourth round of the NIST PQ process before "an efficient key recovery attack on SIDH" broke it. Structured lattices are no exception: on 2026-11-30 Anthropic announced a quantum, quasi-polynomial-time algorithm for "some versions of Ring- and Module-LWE" over the power-of-two cyclotomic rings that ML-KEM uses. Its reviewers ([CIRG](https://cirg.org/statements/1/)) find it "galactic" at the standardized sizes but expect it to improve, and recommend hybrids of "different mathematical foundations" and "agile systems so that individual schemes can be replaced quickly". Since we cannot tell which KEM breaks next, or when, a privacy protocol should be able to swap its KEM quickly, i.e. be KEM-agile.

## Crypto agility as a process

Before being concrete about the KEM, let us abstract the swap. Any primitive a privacy protocol relies on can break (the KEM, the signature, the hash, the proof system), and swapping it goes through the same steps:

```text
   prepare ---->  detect ---->  decide ---->  switch ---->  migrate ---->  retire
   before         day 0         day 0         day 0         weeks          months
```

- prepare: refer to the primitive by an identifier wherever it is used, keep it out of what is hard to change (circuits, contracts, permanent storage), give every user options from at least two hardness families, and ship their implementations in advance, switched off, since code written on day 0 cannot be audited on day 0. Formal verification makes such a swap both fast and safe: with the protocol's proofs generic in the primitive and the code around it verified once, a swap adds only the new primitive's own obligations (its assumptions, for a KEM IND-CCA and ANO-CCA, and a verified implementation), all met before day 0. In the companion repository's Lean specification, adding a fourth suite took 19 lines in one file and changed no proof
- detect: learn of the break from a source the attacker cannot fake, such as a notice signed with an emergency key on another assumption (e.g. a hash-based [SLH-DSA](https://csrc.nist.gov/pubs/fips/205/final) key, FIPS 205, committed in advance and held by several parties), or a canary. For a KEM, $N$ parties each encapsulate to a fresh key pair, publish the public key, the ciphertext and the hash of the shared secret, and erase everything else, including the encapsulation randomness, since the encapsulator knows the shared secret. Claiming the bounty for all $N$ secrets then shows, with $N$ hash checks, that the KEM broke or that every party's setup failed (e.g. one bad random number generator), as long as the hash holds. It only fires if the attacker prefers the bounty to exploiting the break quietly
- decide: a vendor release is fast but makes the vendor a gatekeeper, an onchain registry needs an admin key, and each user deciding alone is slow. IMHO the decision can stay local: wallets ship deny lists, each user orders their own options, and a canary gives a publicly verifiable trigger, with no global switch for anyone to capture. A claimed canary should only trigger steps that can be undone, such as no longer sending under a suite
- switch: stop producing anything under the broken primitive, treat what exists as public, fall back to the next option, and stop feeding attacker input to an implementation whose flaw leaks keys. Freeze ONLY the broken path, which includes any exit whose authorization or proof rests on the failed property, and keep the other exits open, since a CRQC break is the worst moment to stop people from moving funds safely. An admin-controlled pause also needs a key whose signature survives the break
- migrate: re-key under a surviving option and upgrade whatever hard-codes the primitive, through an upgrade and deploy path that is agile TOO: every authorization on it (releases, admin keys, registry updates, notices) has to survive the break, e.g. through a hash-based companion committed in advance
- retire: delete what is no longer needed, e.g. a pending ciphertext once the receiver has verified its payment or it is refunded, since deleting the only copy of a pending payment loses it

What a swap can save depends on the primitive. After a signature break, a hard fork can still save most users' funds, by reverting the blocks after large-scale theft starts, disabling EOA transactions and letting users prove knowledge of their seed with a STARK ([Vitalik's proposal](https://ethresear.ch/t/how-to-hard-fork-to-save-most-users-funds-in-a-quantum-emergency/18901)). A KEM break can be retroactive instead: one that recovers keys or shared secrets offline exposes who was paid and what for every ciphertext anyone stored (a break of anonymity alone exposes who), and no fork can restore privacy once a ciphertext has been read.

How agile we can be depends on the level where the primitive is fixed: fast at the edge (users and wallets), slow at the core (contracts, circuits, L1), and zero for the past. Thus a primitive should stay at the edge wherever it can, which for the KEM means only in wallets and registry entries, out of circuits, contracts and permanent storage.

Account abstraction moves the signature from the core (L1) to the edge (the user). An EOA's signature is fixed by L1 (ECDSA), and an EIP-7702 delegation does not revoke its ECDSA key, while a smart account, or an account validated by its own code in a frame transaction ([EIP-8141](https://eips.ethereum.org/EIPS/eip-8141)), chooses its signature scheme and can rotate it in one transaction. For agility, this means:
- a stealth address that is a smart account can swap its spending key, which a KEM break should never reach but a CRQC does
- registry entries follow the account's own scheme, since ERC-6538 accepts "a valid EIP-712 or EIP-1271 signature". A forged ECDSA signature then cannot replace them, provided the account's validator, and whatever can recover or upgrade it, already uses a scheme that survives the break. An account whose EIP-1271 check is itself ECDSA is as forgeable as an EOA
- under the same proviso, a key rotation, the new registry entries and moving funds can go in one frame transaction

The rest of this post makes the process concrete for the KEM.

## KEM agility

Today the KEM is a constant. ERC-5564 has a schemeId, but the only scheme it specifies is secp256k1 (our [ERC-8441](https://ercs.ethereum.org/ERCS/erc-8441), a Draft, adds a hybrid PQ one), and Railgun fixes the layout of its note ciphertexts in its structs and binds their hash into its proofs, so replacing the KEM in those fields means a contract upgrade and new wallets. For the prepare step, we propose:
1. one envelope, `suite_id || kem_ciphertext || view_tag || sealed_note`, where `suite_id` names the KEM, the key derivation function (KDF) and the authenticated encryption (AEAD) together
2. a note or an announcement commits only to the hash of the envelope, so the KEM stays outside the circuit and the contract. A new KEM then needs no new circuit, trusted setup or contract upgrade, as long as the payer wants the receiver paid
3. a receiver lists the suites it accepts, with one key each and in its preferred order, in a single ERC-6538 entry under one schemeId, and the sender picks the first suite it supports and has not denied. A sender can still pick any listed suite, so a receiver drops a suite as soon as it stops trusting it, and a sender reads the entry at the chain head rather than from a stale copy, until registry signatures can be forged (see day 0 below)
4. the KDF hashes the shared secret with `suite_id`, the receiver's public key and the ciphertext, so that a ciphertext cannot be replayed under another suite, and the view tag is derived separately from the stealth address tweak, as in our earlier post, so that a CRQC that recovers the tweak cannot test the tag
5. a hybrid is the default during the transition: [X-Wing](https://datatracker.ietf.org/doc/draft-connolly-cfrg-xwing-kem/) (an IETF draft) combines X25519 and ML-KEM-768 in a 1,120-byte ciphertext, and "is secure if SHA3 is secure, and either X25519 is secure, or ML-KEM-768 is secure"

```text
 Alice's ERC-6538 entry, suites in her preferred order
   [ X-Wing ]   [ ML-KEM-1024 ]   [ ... ]
        |
        |  Bob picks the first one he supports
        v
 +----------+----------------+----------+-------------+
 | suite_id | kem_ciphertext | view_tag | sealed_note |
 +----------+----------------+----------+-------------+
                         |
                         v
        H(envelope) goes into the note or the announcement,
        the circuit and the contract never see the layout
```

The costs of agility:
- a visible `suite_id` narrows the receivers a payment could be for to those who accept its suite, and makes a rare suite stand out (on mainnet, one ERC-5564 announcement uses an unregistered schemeId). Hiding it needs trial decapsulation under every accepted suite plus padding to the largest one, since the ciphertext length also shows the suite
- a proof that commits only to the envelope's hash binds the bytes, but does not guarantee that they decrypt to the note. A contract that must hold a malicious payer to a payment, such as an escrow, still needs the encryption proved. With the encryption in a fixed circuit, as in Aztec's constrained delivery, each suite needs its own circuit, while a proof that an approved encryption program ran (in a zkVM, say) keeps one verifier at a higher proving cost
- every suite is one more constant-time decapsulation for a wallet to get right

## What a privacy protocol needs from a KEM

Agility only helps if the suites a receiver falls back to are sound. A privacy protocol needs two properties from each:
- IND-CCA: the KEM stays secure even when the attacker can have chosen ciphertexts decapsulated. A scanner decapsulates every announced ciphertext, including the attacker's, and the attacker can watch how the wallet reacts, which is the access that key-recovery attacks on IND-CPA KEMs use
- ANO-CCA: a ciphertext does not reveal which public key it was made for, even to someone who also learns the shared secret it carries (from which the view tag is derived). Without it, an observer who reads every candidate key from ERC-6538 can link each announcement to its receiver, which is the linkage a SAP exists to prevent

We propose to require both before a KEM is plugged in: a published proof of each for the version used, with its model, assumptions and conditions stated. A suite that only keeps the content secret does not qualify, since falling back to it would show who was paid. The companion repository's Lean specification enforces this with a suite type that carries the KEM's correctness, IND-CCA and ANO-CCA, the obligations of the prepare step: a suite cannot be built without naming them, and a property proved only on paper enters as a named assumption that appears in every bound.

For a hybrid that sends both ciphertexts side by side, IND-CCA holds if either half holds, given a combiner proven for that pair: the generic one of [NIST SP 800-227](https://doi.org/10.6028/NIST.SP.800-227) hashes both secrets, both ciphertexts and both public keys, while X-Wing's leaves out ML-KEM's ciphertext, which its draft says is safe only because of ML-KEM's own construction, so it "cannot be assumed to be secure, when used with different KEMs". Anonymity needs both halves, since the pair reveals the receiver if either ciphertext does. [Bao and Pan](https://eprint.iacr.org/2026/396) prove, in the random oracle model, that X-Wing is anonymous if both halves are weakly anonymous (from the ciphertext alone, which for an IND-CCA KEM gives full anonymity), and that X25519 is so without any hardness assumption, so X-Wing is as anonymous as ML-KEM-768. A combiner that also hides the ciphertexts, as [Guenther, Rosenberg, Stebila and Veitch](https://eprint.iacr.org/2025/408) build for obfuscated KEMs, could keep a hybrid anonymous with one half broken.

The table below ranks the KEMs by the assumptions they rely on, keeping the criteria separate. All target a NIST level from 1 to 5 (levels 1, 3 and 5 are roughly AES-128, AES-192 and AES-256), so they differ in how much we trust the hard problem: LWE (learning with errors) asks to recover a secret from noisy linear equations, its ring and module variants add structure for smaller keys, and code-based schemes rely on decoding a random-looking linear code.

| KEM | Hard problem, structure | Since | IND-CCA | Anonymity | Standard |
|---|---|---|---|---|---|
| FrodoKEM | plain LWE, "generic, algebraically unstructured lattices" | 2005 | "could remain secure even in a future world where structured lattices are broken" | proven for round 3 ([Grubbs, Maram and Paterson](https://eprint.iacr.org/2021/708)), not yet for the salted version that liboqs implements | ISO/IEC 18033-2 Amd 2:2026 per its authors, without FrodoKEM-640 |
| HQC | random quasi-cyclic codes, "no hidden structure" in the public key | | more confidence in it than in BIKE's | shown for one of three round-3 parameter sets ([Xagawa](https://eprint.iacr.org/2021/1323)), while liboqs implements the 2025 specification | selected, to be standardized |
| ML-KEM | module LWE | 2010 to 2011 | the general purpose choice, though a quantum algebraic attack on its ring was announced in 2026, "galactic" at the standardized sizes | proven for round-3 Kyber ([Maram and Xagawa](https://eprint.iacr.org/2022/1696)), and for FIPS 203 under conditions, per ERC-8441 | FIPS 203 |
| NTRU | the NTRU problem, ring lattices | 1996 | | conditional (Xagawa) | not selected |
| NTRU Prime (sntrup761) | ring lattices | | its ring argument "not particularly convincing", and a "technical obstacle" for its IND-CCA proof in the QROM (Xagawa) | not shown | not selected |
| BIKE | QC-MDPC codes, a hidden sparse trapdoor | | its decryption failure analysis is not "as mature as that for HQC", and liboqs claims only IND-CPA | conditional (Xagawa) | not selected |
| CSIDH | isogeny group action | 2018 | young, and SIKE (same broad family) was broken classically | the ephemeral key does not depend on the receiver | none |
| X25519, secp256k1 | discrete logarithm | | broken by a CRQC | the ephemeral key does not depend on the receiver | everywhere |

By assumption alone (our judgment), FrodoKEM is the most conservative, ML-KEM and HQC are standard and structured, NTRU, NTRU Prime and BIKE less settled, and CSIDH and the elliptic curve schemes not for secrets that have to last. Under the requirement above, a receiver can list X-Wing, the default during the transition, and ML-KEM-1024 for more margin, both anonymous as far as ML-KEM is (proven for round-3 Kyber, for FIPS 203 under conditions). The backups we would want are still candidates, each missing an anonymity proof:
- ML-KEM-768 + FrodoKEM-640, at level 1, a confidentiality hedge against a break of structured lattices: the receiver stays hidden only while the ML-KEM half stays anonymous, and both halves are lattices. FrodoKEM's anonymity proof covers its unsalted round-3 version (10,808 bytes per hybrid ciphertext), which its authors now offer only as [eFrodoKEM](https://frodokem.org/), needing "a fresh key pair after a fairly small number (e.g., $2^8$) of protocol executions". A key that strangers reuse needs the salted version we measured (10,840 bytes), whose anonymity is not yet shown
- a code-based suite, once one has a clean anonymity result, with HQC as the candidate (ML-KEM-768 + HQC-1 is 5,521 bytes)

So the envelope has room for a backup outside module lattices, which the 2026 attack above makes more pressing, but none qualifies today.

## When a KEM is broken

Let us now walk through the kinds of break and what each gives the attacker:

| Break | Example | What the attacker gets | What a swap saves |
|---|---|---|---|
| key recovery from the public key | Shor's algorithm against ECDH, "an efficient key recovery attack on SIDH" | every receiver's decapsulation key under the suite, so every ciphertext ever sent to them | future payments only |
| decapsulation without the key | a general offline break of one-wayness | the shared secret of each affected ciphertext it holds | future payments only |
| loss of anonymity | a way to tell which key a ciphertext was made for | who the affected stored ciphertexts were for, without reading them | future payments only |
| leakage under chosen ciphertexts | a decryption failure or timing attack against a scanner | the scanner's key, through the scanning itself | whatever has not leaked yet, if scanning stops right away |
| slow erosion of the security margin | cryptanalysis that lowers a parameter set's estimated security without breaking it | nothing yet | future payments, before an attack works, while stored ones keep their exposure |

IMPORTANT: breaking the KEM should only let the attacker find and read payments, and spending should need another key that the KEM never touches. ERC-5564 scheme 1 does this ($p_{stealth} = p_{spend} + s_h$), so does Umbra (the stealth key is the spending key multiplied by the random number), and Railgun's notes appear to follow it, since a note commits to its owner's spending public key. That spending key also has to survive a CRQC, which is a signature problem out of the scope of this post. A design that encrypts bearer secrets to a recipient (e.g. a pool note's nullifier and secret sent to a friend) breaks the rule, since whoever breaks the KEM can then spend.

```text
 KEM shared secret ------> find the payment, read the note ------> privacy
 spending key      ----------------------------------------------> spend

 bearer design:    KEM shared secret ---> note secrets ---> spend   (a KEM break is a theft)
```

### Day 0 for a KEM

For a KEM, the prepare step means, beyond the envelope:
- a registered backup: every receiver lists a second suite ahead of time, so that a break of one needs no registration on day 0, provided the backup survives that break (no suite outside module lattices qualifies yet)
- verified implementations already shipped, with test vectors, e.g. for ML-KEM libcrux-ml-kem (verified with hax and F*) and mlkem-native (CBMC for memory safety, HOL-Light for its assembly's correctness and constant time)
- pairwise pre-shared keys mixed into the KDF where two parties already have contact, as in [Pair-wise-SAP](https://ethresear.ch/t/pq-anonymity-for-stealth-address-protocol/26094#p-62656-pair-wise-kem-sap-schemeid-45-12) or as [WireGuard](https://www.wireguard.com/protocol/) does with its optional pre-shared key "for, say, post-quantum resistance", so that their payments' content stays secret even if every listed KEM breaks, as long as the PSK, the KDF and the AEAD hold. The receiver stays hidden only while the KEM stays anonymous, so a pair that wants that too drops the KEM ciphertext and uses the pairwise mode below
- entries cached by senders: a CRQC also forges the ECDSA signatures that ERC-6538's `registerKeysOnBehalf` accepts (EIP-712), so after such a break any change to an entry may be the attacker's. Even a forged removal does harm, since it can push one receiver onto a suite that others do not use and single them out. A sender keeps the entry it trusted before forgery became possible (assuming no forgery came before the public notice), and when the registry shows a change it cannot authenticate, it pauses payments to that receiver through the registry rather than choose again

On day 0 itself, payments to prepared receivers switch locally, with nothing onchain: their backup is registered, both sides implement it, the sender trusts the entry, and the backup stays private under this break. Others are paid as in the next subsection. The swap then goes in this order (times are approximate, and fragile in the PQ and AI era):

| When | Who | What | Chain change |
|---|---|---|---|
| hour 0 | wallets | stop encapsulating to the broken suite. If the math broke, keep decapsulating it, but treat whatever arrives as public. If the implementation leaks, or the cause is unknown, stop decapsulating it and keep what arrives unopened until a fixed implementation ships | no |
| hours | receivers without a registered backup | register keys under a surviving suite, on every chain they receive on, with an authorization that survives the break, since senders refuse any other change | one transaction per chain |
| hours to days | senders | re-read receivers' entries under the cached-entry rule above, and refuse the suite | no |
| days | senders, receivers, then mailboxes | the sender re-delivers the opening of each payment not yet opened (the note's secrets, or the stealth address tweak) under a surviving suite, and the mailbox deletes the old copy once the receiver has checked it against the existing commitment or address. Otherwise the old copy waits for a safe decoder, or the payment is refunded | no, where the protocol can check a re-delivered opening |
| weeks to months | protocols that fix the KEM layout in a contract, or prove the encryption inside a circuit | upgrade the contract, or build a new circuit and its setup | yes |

IMPORTANT: DO NOT PANIC UPGRADE! A rushed swap moves everyone at once to a suite that few receivers have registered yet, and those left on the broken suite are exposed and easy to spot. This is why we suggest a hybrid from the start: when one half breaks, the other still keeps every ciphertext's content secret, and the receiver stays hidden as long as the broken half's ciphertext does not point to it, which an X25519 ephemeral key never does. The migration can then be planned.

### When no PKE is left

In the worst case every PQ KEM we trust is broken, or no public-key encryption (PKE) is left at all. Signatures MIGHT STILL survive, since hash-based ones such as SLH-DSA need only a hash function, so funds and upgrades can still be authorized. Direct private payments between strangers do not, by the argument above, so first contact moves to symmetric keys, exchanged in person or through people both already share keys with:
- Alice and Bob exchange a 32-byte seed $k_{AB}$ once in person (e.g. a QR code), or over a channel already protected by a symmetric key
- payment $i$ goes to Alice's spending key tweaked by $\mathrm{PRF}(k_{AB}, \mathtt{tweak}, i)$, for a pseudorandom function (PRF), as the pairwise schemes in our earlier post do, so only Alice can spend, and she watches the next few addresses, like the gap limit of an HD wallet. Nothing else goes onchain, except a memo if one is sent: its length plus a 16-byte tag, under the separately labeled key $\mathrm{PRF}(k_{AB}, \mathtt{memo}, i)$, which a quantum computer does not break retrospectively. The tweak needs a spending scheme that survives the break and allows such a derivation, a signature question outside this post
- the seed ratchets, $k_{AB} \leftarrow H(k_{AB})$, at points both sides agree on, and Alice erases an old seed once she no longer needs it to recover a payment. A stolen phone then does not give the addresses of erased seeds, while the current seed, any seed kept for pending payments and the stored history stay exposed, and the current seed gives future addresses until the pair exchanges a new one
- a stranger pays through an introducer who shares a symmetric key with both and hands them a fresh seed, as in Kerberos. With $n$ introducers the seed can be the XOR of their shares, secret unless all $n$ collude, although each still learns who is in contact with whom

```text
 Alice                                                       Bob
   |  ---- k_AB, exchanged once in person (QR code) ---->    |
   |                                                         |
   |  watches addresses i, i+1, ... from PRF(k_AB, tweak, i) |  pays to address i
   |  <------------- payment i, no announcement -----------  |
   |                                                         |
   |  k_AB <- H(k_AB) at agreed points, old seed erased      |
```

Note that TLS, Tor and libp2p also start from a public-key exchange, so the p2p channel itself needs pre-shared keys, and hiding who talks to whom gets harder. On the other hand, this mode posts no public-key ciphertext, so it has nothing to store.

## KEM benchmarks: the best and the worst case

Below, we measure candidate KEMs and their costs for privacy protocols, with the best and the worst measured case; which of them a protocol may use follows from the requirements above. Scripts, raw results and block numbers are in the companion repository, [kem-agi-4-privacy](https://github.com/4w44h9jckz-boop/kem-agi-4-privacy). We ran liboqs 0.16.0's `speed_kem`, and OpenSSL for X25519 and secp256k1 ECDH, on one core of a shared 2.10 GHz Xeon. An entry is what a scanner downloads per payment: the KEM ciphertext, a 1-byte view tag and an 80-byte sealed note (plus the 1-byte suite id), and scanning costs one decapsulation per entry and key held. Hybrid rows are estimates: measured parts plus a 3.7 $\mu$s stand-in for the combiner, at the lower level of their PQ halves, except X-Wing, whose draft targets level 1 with ML-KEM-768 for margin. At $10^6$ entries a day, the scan time in $\mu$s per entry equals the receiver's core-seconds per day.

| KEM | Level | Public key, bytes | Ciphertext, bytes | Scan, $\mu$s per entry | Entries per blob | Download of $10^6$ a day, MiB |
|---|---|---:|---:|---:|---:|---:|
| X25519 | classical | 32 | 32 | 38.6 | 1,123 | 108 |
| secp256k1 ECDH | classical | 33 | 33 | 626.6 | 1,113 | 109 |
| ML-KEM-512 | 1 | 800 | 768 | 8.1 | 149 | 810 |
| ML-KEM-768 | 3 | 1,184 | 1,088 | 12.6 | 108 | 1,115 |
| ML-KEM-1024 | 5 | 1,568 | 1,568 | 17.6 | 76 | 1,573 |
| X-Wing, derived | 1, PQ half 3 | 1,216 | 1,120 | 54.9 | 105 | 1,145 |
| ML-KEM-768 + HQC-1, derived | 1 | 3,425 | 5,521 | 4,843.6 | 22 | 5,342 |
| ML-KEM-768 + FrodoKEM-640-AES, derived | 1 | 10,800 | 10,840 | 439.3 | 11 | 10,415 |
| NTRU-HPS-2048-677 | 3 | 930 | 930 | 15.6 | 125 | 964 |
| sntrup761 | 2 | 1,158 | 1,039 | 213.5 | 113 | 1,068 |
| BIKE-L1 | 1 | 1,541 | 1,573 | 416.5 | 76 | 1,577 |
| HQC-1 | 1 | 2,241 | 4,433 | 4,827.3 | 28 | 4,305 |
| HQC-5 | 5 | 7,237 | 14,421 | 34,218.9 | 8 | 13,830 |
| FrodoKEM-640-AES | 1 | 9,616 | 9,752 | 423.0 | 12 | 9,377 |
| FrodoKEM-1344-AES | 5 | 21,520 | 21,696 | 1,429.0 | 5 | 20,768 |

Best and worst among the listed PQ KEMs, as measured for these implementations on this machine:

| Metric | Best | Worst |
|---|---|---|
| Ciphertext, bytes | ML-KEM-512, 768 | FrodoKEM-1344-AES, 21,696 |
| Public key, bytes | ML-KEM-512, 800 | FrodoKEM-1344-AES, 21,520 |
| Scan, $\mu$s | ML-KEM-512, 8.1 | HQC-5, 34,218.9 |
| Keygen, $\mu$s | ML-KEM-512, 6.7 | HQC-5, 12,754.5 |
| Calldata floor per entry, gas | ML-KEM-512, 54,336 | FrodoKEM-1344-AES, 1,393,728 |
| Registry state gas for the key, EIP-8037 | ML-KEM-512, 2,448,000 | FrodoKEM-1344-AES, 65,900,160 |

The last row prices keeping the public key in contract storage under EIP-8037, a proposed repricing (in Last Call when we read it) that charges for state growth per byte. Some observations:
- bandwidth matters much more than computation for ML-KEM: $10^6$ ML-KEM-768 entries a day take 12.6 core-seconds to scan, but about 1.1 GiB to download. In a hybrid the classical half costs the most: 38.6 $\mu$s of X-Wing's 54.9 $\mu$s for X25519, and 627 $\mu$s for secp256k1 ECDH through OpenSSL, likely slower than the libsecp256k1 that wallets use
- registration is the expensive step: on a local chain running the execution specifications with EIP-8037's state gas, registering an entry that lists X-Wing and ML-KEM-1024 (2,825 bytes) took 9,996,696 gas, against 255,862 for a payment under X-Wing, so the backup every receiver should list costs mostly at registration, unless the entry holds only a hash (see the storage section)
- the price of a more conservative assumption is size: FrodoKEM-640's ciphertext is 9,752 bytes, about 9 times ML-KEM-768's
- FrodoKEM and HQC are the heavy end: FrodoKEM-1344 fits 5 entries in a blob, and HQC took milliseconds per decapsulation (liboqs only ships HQC's reference implementation, so an optimized one is likely faster)
- a PQ NIKE such as CSIDH could make a PQ ephemeral key small, but two analyses find that its original 64-byte parameters (CSIDH-512) fall short of their claimed quantum security ([Bonnetain and Schrottenloher](https://eprint.iacr.org/2018/537), [Peikert](https://eprint.iacr.org/2019/725)), the parameters proposed since for NIST levels 1 to 3 are larger, and CSIDH is not standardized. We did not measure it

## Storage: a hedge for broken KEMs

We do not have a good answer for storage yet. A swap only protects the payments made after it, so the hedge for the past is to keep ciphertexts out of centralized and permanent storage, leaving less to harvest for whoever starts collecting after the fact. No storage choice helps against a collector who copies every ciphertext as it appears: at $10^6$ X-Wing entries a day that is about 0.4 TiB a year, and 7.2 TiB for FrodoKEM-1344.

Unlike commitments, nullifiers and proofs, which move the state forward, a ciphertext is there for data availability (DA), and only its receiver needs it. A proof rarely takes it as part of its statement, and a protocol that binds it binds a hash. On L1 it sits in event logs, which full nodes keep until they prune history ([EIP-4444](https://eips.ethereum.org/EIPS/eip-4444), a draft) and archives keep forever. On mainnet, counted on 2026-11-26:

| Protocol | Key agreement | Ciphertext per payment | Stock on mainnet |
|---|---|---|---|
| Railgun | Ed25519 scalar multiplication with a blinded viewing key, SHA-256, AES-256-GCM | one per output, 128 bytes per shield | at most 316,091 since 2022-05-08, read from its commitment tree |
| Umbra | secp256k1 ECDH, hashed and XORed with a 32-byte random number | 64 bytes | 25,556 since 2021-05-18 |
| ERC-5564 singleton | secp256k1 ECDH (scheme 1) | a 33-byte ephemeral key and a view tag | 296 since 2024-11-08 (1 of them under an unregistered schemeId, with a 1,184-byte key) |
| Aztec | Grumpkin ECDH, AES-128 | private logs, in blobs by default, or delivered offchain | not counted |
| Privacy Pools, Tornado Cash | none | none | - |

This stock cannot be removed, anyone who copied it keeps it, and Railgun alone adds about 190 notes a day on average. Hence, putting ciphertexts into L1, or any permanent storage, makes less and less sense day by day. The places we could move them to:

| Where | Kept for | Who can harvest it | Who can withhold it | Cost |
|---|---|---|---|---|
| L1 calldata or logs | by full nodes until pruned, by archives forever | anyone, anytime | nobody while widely replicated, after pruning whoever still serves the history | calldata at 64 gas per byte where the [EIP-7976](https://eips.ethereum.org/EIPS/eip-7976) floor applies (in Last Call) |
| blobs ([EIP-4844](https://eips.ethereum.org/EIPS/eip-4844)) | "around 18 days", by the network | anyone who archives it within the window | nobody within the window, the archiver after it | a share of 131,072 blob gas, in its own fee market (a lone sender pays for the whole blob) |
| an L2 or a DA layer | the layer's policy | whoever reads the layer | the layer's operators | the layer's trust assumption |
| a mailbox or indexer service | the operator's policy | the operator, and whoever it lets read | the operator | trust in one operator, who also sees who fetches what |
| a mailbox or scanner in a trusted execution environment (TEE) | the enclave's policy, but the host can keep sealed copies, so expiry rests on the enclave's key lifecycle and on protection against restoring older state | whoever breaks the enclave or records what is sent to it, and, from a scanner, the viewing keys, which open ciphertexts archived elsewhere | the operator | trust in the hardware vendor, whose attestation is classical today (Intel's SGX attestation uses ECDSA) |
| out of band (an invoice, pairwise tags) | until delivered, unless the transport keeps copies | the transport | the transport | delivery can fail |
| out of band, split among $n$ servers sampled by stake, say from validators, any $t$ of which rebuild it | until the receiver fetches it or it expires | $t$ servers that kept their shares, or whoever recorded the traffic to $t$ of them at the time | more than $n - t$ servers | 1.8 times the entry stored at 3 of 5, 2.8 at 17 of 32 (simulated), and a locator on the public channel as large as the ciphertext it replaces |

Each option is only as good as its policy on who can read a ciphertext, how long it stays readable, and who sees which receiver fetches it, so an L2 that posts its data to blobs is as readable as blobs. None of these is good yet:
- leaving permanent storage moves a duty to the receiver: today a wallet recovers from its seed by rescanning the chain, while with expiring or delivered ciphertexts it has to back up what it received, and a receiver offline longer than the window depends on an archiver
- blobs remove the permanence, at a price set in their own market: an X-Wing entry takes at least 76,864 gas as calldata under the EIP-7976 floor, or about 1,248 blob gas, 1/105 of a blob shared with other senders
- a mailbox or indexer service, and to a lesser degree an L2 or a DA layer with few operators, trades permanent storage for centralized storage, where a few parties hold every ciphertext, can harvest them, can withhold them, and can see who fetches which one, which may reveal the receiver even if the KEM holds
- out of band delivery hides ciphertexts from everyone but the transport, but a lost ciphertext is a lost payment, unless the protocol lets the sender reclaim an unclaimed note after a timeout, with a rule for a reclaim that races the receiver's spend. Splitting the entry among random servers makes the transport a threshold: the public channel keeps only a locator encrypted to the receiver, so a later break of the receiver's KEM finds server names whose shares are gone, and the shares themselves rest on no KEM. Sampling the servers by stake, from the validator set, prices the many servers one party would need to collude: with one party holding a third of the stake, it holds 17 of 32 shares with probability about 0.016. This is simpler than a threshold encrypted mempool, with no common key and no deadline, and a failing server loses only the shares it holds. A simulation in the companion repository checks it, and shows that a locator announced in the paying transaction gives the link back

The receiver's keys can leave permanent storage too: a registry entry can hold only a hash of the meta-address, with the keys delivered to senders privately. The hash keeps the entry authentic and the same for every sender, at a fraction of a full entry's cost (on our local chain, 129,605 gas against 9,996,732 for an entry listing X-Wing and ML-KEM-1024), and whoever never sees the keys can neither recover a decapsulation key from them nor test archived ciphertexts against a public list. Every sender who paid still holds them, so this helps a receiver paid by a few, and a single leak exposes the past again.

Thus, for now the hedge is mostly agility itself, i.e. switching to a hybrid PQ suite early, so that what is harvested stays unreadable. Keeping new ciphertexts out of permanent storage, where a protocol can, helps only against late collectors.

## What each protocol would need

| Protocol | Where the KEM is fixed today | How to add agility |
|---|---|---|
| ERC-5564 and ERC-6538 | nowhere, schemeId already exists | one agile schemeId whose entry lists suites in order, or hybrid schemes such as ERC-8441, and optionally envelopes in blobs behind the announcer |
| Umbra | the `bytes32 pkx` and `bytes32 ciphertext` fields of its event | a new version of the event |
| Railgun | its ciphertext structs: four fixed words and two fixed blinded keys per transfer output, and fixed fields only per shield | a KEM ciphertext in the transfer's variable `memo`, which the proof binds through the hash of its bound parameters and the `Transact` event emits. The companion repository shows it with Railgun's own contracts and circuit artifacts on a local chain, with no circuit or contract change. Shields to another user need a contract change |
| Aztec | constrained delivery proves the encryption inside the circuit | offchain and unconstrained delivery can switch suites freely, while constrained delivery needs a new circuit per suite |
| Privacy Pools, Tornado Cash | no ciphertext | nothing, but if private transfers are added, the note should get an owner key instead of encrypting its bearer secrets to the recipient |

## Open questions

- where to keep ciphertexts so that they are neither permanent nor centralized, and who keeps them for a late receiver: validators sampled by stake and holding shares are one answer, if they can be paid for it and trusted to delete
- how a receiver delivers its keys privately to senders, and updates them, without a server that learns who intends to pay whom
- whether a mailbox or scanner in a TEE, once its attestation is PQ, does better than the other storage options, given that its hardware vendor becomes a point of capture
- an anonymity result for the salted FrodoKEM, which would give a backup outside module lattices, and for the versions actually standardized (FIPS 203, the 2025 HQC)
- a code-based KEM with a clean anonymity result, for a cross-family hybrid
- the anonymity of a hybrid of two PQ KEMs under the generic combiner of NIST SP 800-227, or under one that also hides the ciphertexts
- a machine-checked privacy proof generic in the KEM, including that adding a suite cannot weaken payments under the others (the companion repository proves that a hybrid in X-Wing's shape is IND-CCA if its ML-KEM half is, and states the rest)
- how to hide the suite without multiplying the scanning cost
- an authenticated, current list of a receiver's suites that survives the break it is meant for
- a way for each protocol to re-deliver a pending payment's opening under a new suite, so that a swap needs no refund
- forward secrecy against a compromised decapsulation key, which none of the schemes here has

