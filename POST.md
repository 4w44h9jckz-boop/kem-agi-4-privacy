<!-- Draft of the post, not yet published. Copied from the authors' working copy on 2026-12-03, plus edits made here and not yet in that copy: on 2026-12-03 the paragraph on the IETF and NIST guidance after the six steps, the Bao and Pan line, and the section on implementations; on 2026-12-12 the Bao and Pan line again, the TLDR's first item, the paragraphs on which payments need a ciphertext (after the three ways around the argument), and the sentence on Merkle's puzzles in "When no PKE is left". Other changes are made there and copied here. -->

# KEM Agility and Ciphertext Storage for Privacy Protocols

## TLDR;

In this post we discuss KEM agility for privacy protocols, i.e. being able to swap the KEM that carries a secret from a sender to a receiver ASAP, without a new circuit or contract. We also discuss where KEM ciphertexts should be stored, as a hedge for when a KEM is broken. It follows up on our earlier post, [PQ anonymity for Stealth Address Protocol](https://ethresear.ch/t/pq-anonymity-for-stealth-address-protocol/26094), and its [ERC-8441](https://ercs.ethereum.org/ERCS/erc-8441).

We TL;DR:
- show that a one-pass private payment to a stranger depends on a KEM ciphertext, exposed to any later break of that KEM's secrecy or anonymity, and which payments in practice are of that kind
- abstract crypto agility as a process, made fast and safe by formal verification, and compare how agile each level can be, from wallets to L1
- make it concrete for the KEM: an envelope, a list of suites per receiver and a hybrid default
- require IND-CCA and ANO-CCA of every KEM a privacy protocol plugs in
- walk through a KEM break, including day 0 and a world with no PKE left
- benchmark candidate KEMs natively, with the best and the worst case
- argue that, as a hedge for broken KEMs, ciphertexts should stay out of centralized and permanent storage

## Recalling KEM and private payments

Privacy protocols use key exchange (or key encapsulation) and encrypted notes so that a sender can agree on a secret with a receiver non-interactively. The receiver publishes public meta information, the sender combines it with its own secret randomness, and only the two of them can recover what the receiver needs to recognize the payment and spend it (the witness). This matters most for anonymous payment for a service, where the payer and the provider have never talked before.

In a KEM (Key-Encapsulation Mechanism), KeyGen gives the receiver an encapsulation key and a decapsulation key, Encaps gives the sender a shared secret and a ciphertext, and Decaps gives the receiver the same secret from the ciphertext. Elliptic curve Diffie-Hellman (ECDH) works the same way, with the sender's ephemeral public key as the ciphertext.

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
- Stealth Address Protocols (SAP): with [ERC-5564](https://eips.ethereum.org/EIPS/eip-5564) or [ERC-8441](https://ercs.ethereum.org/ERCS/erc-8441) the sender pays a fresh stealth address and announces the ciphertext through a singleton announcer contract. With [ERC-6538](https://eips.ethereum.org/EIPS/eip-6538) the receiver registers its stealth meta-address, one per schemeId. Umbra is an earlier stealth payment protocol with its own contract
- shielded pools with private transfers: in Railgun, and in Aztec on L2, a transfer creates new notes for other users, each with an encrypted note for its owner
- Tornado Cash and Privacy Pools have no transfers: the depositor withdraws to a new address, and below we see why they need no ciphertext

## Ciphertext is necessary

One may attempt to think of the receiver "magically" getting the sender's randomness without any ciphertext (by "magic" we mean some cryptographic black box, as in a common ELI5). Unfortunately that is impossible, and we can show it by contradiction.

> Alice publishes some public meta information $\mathit{pk}$ and keeps its associated meta secret $\mathit{sk}$. Bob, who has never talked to Alice, picks fresh secret randomness $\rho$, his advantage over a public observer, and pays her in one pass. Let $P$ be the public data fixed before Bob picks $\rho$ (the chain so far, the registry, Alice's public keys), and $D$ everything the payment publishes. Alice finds the payment with a value $w$ computed from $(\mathit{sk}, P, D)$, e.g. the view tag and the stealth address tweak, or a note's secrets, and Bob knows $w$, since he builds the payment from it. Alice's own spending key is not part of $w$.

> The property we need is secrecy of $w$: an observer with $(\mathit{pk}, P, D)$, running in time $t$, computes $w$ with probability at most $2^{-\lambda}$. Anonymity needs it, since whoever has $w$ can test the stealth address against each candidate receiver, but it is weaker: a payment that names its receiver can still keep $w$ secret.

> Suppose Alice could compute $w = F(\mathit{sk}, P)$ without $D$. Bob computes $w = G(\mathit{pk}, \rho, P)$ for every $\rho$ he may pick, and $w$ does not depend on $\rho$, so $w = G(\mathit{pk}, \rho_0, P)$ for a fixed public $\rho_0$, i.e. anyone who runs Bob's algorithm once computes $w$, which contradicts privacy as long as $t$ allows one such run.

> Thus the payment has to carry something derived from $\rho$ that only $\mathit{sk}$ can use, i.e. a ciphertext under $\mathit{pk}$, in a field of its own or folded into other payment data.

There are three ways around the argument:
- self-payment: if the payer is the payee, Alice already knows $\rho$, which is why Tornado Cash and Privacy Pools have no ciphertext, and no private transfers either
- interaction: Alice first gives Bob fresh randomness in an invoice, which, unless handed over in person, is itself encrypted to Bob
- state: later secrets come from a shared key and a counter, as the pairwise schemes in our earlier post do. The shared key itself comes from a first-contact ciphertext, from meeting in person, or from static non-interactive key exchange (NIKE) keys both published in advance (static-static Diffie-Hellman, say), which gives Bob a long-term secret beyond $\rho$ and moves the key material from the payment to registration

Hence a one-pass anonymous payment to a stranger depends on a KEM ciphertext, and so do the ways around it that we know of, unless the two have met, share a trusted introducer or have both published static NIKE keys. An archived payment then stays exposed to any later attack on that KEM (or NIKE) that recovers its shared secret or identifies its receiver.

In practice, the payments that need a ciphertext onchain are those where no way around applies: the payee is someone else, is not online to answer with an invoice, and shares no key with the payer yet. For example:
- a static address shown to strangers, such as a donation or tip page, or a name that anyone can pay without asking first. Stealth addresses serve this on Ethereum (ERC-5564, Umbra). With [Monero's stealth addresses](https://www.getmonero.org/resources/moneropedia/stealthaddress.html) the sender creates a one-time address for every transaction on the recipient's behalf, and Bitcoin's [Silent Payments](https://github.com/bitcoin/bips/blob/master/bip-0352.mediawiki) need no notification onchain, since the sum of the sender's input public keys serves as the ciphertext, folded into the payment as above; the receiver scans every eligible transaction
- payouts to many receivers who registered once, such as grants, airdrops or payroll for contributors who run no server, where no receiver answers an invoice per payout
- receivers who stay offline for long or are hard to reach, such as a cold wallet, or a user whose messaging apps are blocked
- a wallet restored from its seed, which finds every payment by scanning the chain

Other payments fit a way around:
- merchants, exchanges and payment processors are online and issue invoices anyway. [BIP32](https://github.com/bitcoin/bips/blob/master/bip-0032.mediawiki) lets a merchant's webserver "generate fresh addresses (public key hashes) for each order or for each customer" from an extended public key, with no ciphertext onchain and no scanning, while the invoice itself travels encrypted, e.g. over TLS
- repeat payments between the same two parties, such as salary, rent or subscriptions, can take the state route after the first one. Bitcoin's [payment codes](https://github.com/bitcoin/bips/blob/master/bip-0047.mediawiki) send one notification transaction per payer and payee, after which "Alice will never again need to send a notification transaction to Bob", and derive each later address from an ECDH shared secret and a counter

No post-quantum NIKE is standardized: [NIST's post-quantum standards and selections](https://csrc.nist.gov/projects/post-quantum-cryptography) are KEMs (ML-KEM, HQC) and signatures (ML-DSA, SLH-DSA, Falcon). After migration, the state route therefore starts from a first-contact ciphertext or a meeting in person, which moves the ciphertext from every payment to the first one.

The elliptic curve KEMs used today fall to a cryptographically relevant quantum computer (CRQC), and a post-quantum (PQ) KEM can fall classically too: SIKE reached the fourth round of the NIST PQ process before "an efficient key recovery attack on SIDH" broke it.

> On 2026-11-30, Anthropic announced a quantum, quasi-polynomial-time algorithm for "some versions of Ring- and Module-LWE" over the power-of-two cyclotomic rings that ML-KEM uses. Its reviewers ([CIRG](https://cirg.org/statements/1/)) find it "galactic" at the standardized sizes but expect it to improve, and recommend hybrids of "different mathematical foundations" and "agile systems so that individual schemes can be replaced quickly".

> In the same week, an [NSA advisory](https://media.defense.gov/2026/Dec/01/2004039413/-1/-1/0/CSA_Immediate_Actions_Push_Toward_PQC.PDF) listed immediate actions toward post-quantum cryptography, with ML-KEM-1024 for key establishment at every classification level of national security systems, a hybrid where one is needed, and no non-PQC defaults left in place.

Since we cannot tell which KEM breaks next, or when, a privacy protocol should be able to swap its KEM quickly, i.e. be KEM-agile.

## Crypto agility as a process (conceptually)

Before being concrete about the KEM, let us conceptualize the swap. Any primitive a privacy protocol relies on can break (the KEM, the signature, the hash, the proof system), and swapping it goes through the same steps:

```text
   prepare ---->  detect ---->  decide ---->  switch ---->  migrate ---->  retire
   before         day 0         day 0         day 0         weeks          months
```

- prepare: refer to the primitive by an identifier wherever it is used, keep it out of what is hard to change (circuits, contracts, permanent storage), give every user options from at least two hardness families, and ship their implementations in advance, switched off, since code written on day 0 cannot be audited on day 0. Formal verification makes the swap fast and safe: once the protocol's proofs are generic in the primitive and the code around it is verified, a new primitive only has to meet its own obligations (for a KEM, IND-CCA, ANO-CCA and a verified implementation), all before day 0
- detect: learn of the break from a source the attacker cannot fake, such as a notice signed with an emergency key on another assumption (e.g. a hash-based [SLH-DSA](https://csrc.nist.gov/pubs/fips/205/final) key, FIPS 205, committed in advance and held by several parties), or a canary. For a KEM canary, $N$ parties each encapsulate to a fresh key pair, publish the public key, the ciphertext and the hash of the shared secret, and erase the rest, encapsulation randomness included. Claims for all $N$ secrets then show, by $N$ hash checks, that the KEM broke or that every party's setup failed (e.g. a shared bad random number generator), as long as the hash holds, and only if the attacker prefers the bounty to exploiting the break quietly
- decide: IMHO the decision can stay local, with wallets shipping deny lists, each user ordering their own options and a canary as a publicly verifiable trigger, so there is no global switch for anyone to capture. A claimed canary should only trigger steps that can be undone, such as no longer sending under a suite
- switch: stop producing anything under the broken primitive, treat what exists as public, fall back to the next option, and stop feeding attacker input to an implementation whose flaw leaks keys. Freeze ONLY the broken path, including any exit whose authorization or proof relies on the failed property, and keep the other exits open: a CRQC break is the worst moment to stop people moving funds. An admin pause also needs a key whose signature survives the break
- migrate: re-key under a surviving option and upgrade whatever hard-codes the primitive, through an upgrade and deploy path that is agile TOO: every authorization on it (releases, admin keys, registry updates, notices) has to survive the break, e.g. through a hash-based companion committed in advance
- retire: delete what is no longer needed, e.g. a pending ciphertext once the receiver has verified its payment or it is refunded, since deleting the only copy of a pending payment loses it

These steps follow the practice that the IETF ([RFC 7696](https://www.rfc-editor.org/rfc/rfc7696), BCP 201) and NIST ([CSWP 39](https://doi.org/10.6028/NIST.CSWP.39-upd1)) set out for algorithm agility: name each algorithm by an identifier from a registry, make strong options mandatory to implement, ideally two independent sets so that the second "is widely deployed if a flaw is found in the primary one", let each installation pick its own date to stop using an algorithm, and keep an old algorithm only to recover stored data. Two things a privacy protocol needs are not in it:
- the guidance counts an extra option as code to get wrong and attack surface, but here it also splits users into smaller anonymity sets, so the options should be few
- a standards body or an operator dates the transition, e.g. [NIST IR 8547](https://doi.org/10.6028/NIST.IR.8547) deprecates quantum-vulnerable public-key algorithms after 2030 and disallows them after 2035, while a break nobody announces has to be detected, hence the canary

What a swap can save depends on the primitive:
- after a quantum break of ECDSA, a hard fork can still save most users' funds, by reverting the blocks after large-scale theft starts, disabling EOA transactions and letting users prove with a STARK that they know the still-secret seed behind their key, as long as the hash and the proof system hold ([Vitalik's proposal](https://ethresear.ch/t/how-to-hard-fork-to-save-most-users-funds-in-a-quantum-emergency/18901))
- a KEM break can be retroactive instead: one that recovers keys or shared secrets offline exposes who was paid and what for every ciphertext anyone stored (a break of anonymity alone exposes who), and no fork can restore privacy once a ciphertext has been read

How agile we can be depends on the level where the primitive is fixed: fast at the edge (users and wallets), slow at the core (contracts, circuits, L1), and zero for the past. Thus a primitive should stay at the edge wherever it can, which for the KEM means only in wallets and registry entries, out of circuits, contracts and permanent storage.

## KEM agility

Today the KEM is a constant. ERC-5564 has a schemeId, but the only scheme it specifies is secp256k1 (our [ERC-8441](https://ercs.ethereum.org/ERCS/erc-8441) adds a hybrid PQ one). Railgun fixes the layout of its note ciphertexts in its structs and binds their hash into its proofs, so replacing the KEM in those fields means a contract upgrade and new wallets.

For the prepare step, we suggest:
1. one envelope, `suite_id || kem_ciphertext || view_tag || sealed_note`, where `suite_id` names the KEM, the key derivation function (KDF) and the authenticated encryption (AEAD) together
2. a note or an announcement commits only to the hash of the envelope, so the KEM stays outside the circuit and the contract. A new KEM then needs no new circuit, trusted setup or contract upgrade, as long as the payer wants the receiver paid
3. a receiver lists the suites it accepts, with one key each and in its preferred order, in a single ERC-6538 entry under one schemeId, and the sender picks the first suite it supports and has not denied. A sender can still pick any listed suite, so a receiver drops a suite as soon as it stops trusting it, and senders read the current entry (but see day 0 below)
4. the KDF hashes the shared secret with `suite_id`, the receiver's public key and the ciphertext, so that a ciphertext cannot be replayed under another suite. The view tag is derived separately from the stealth address tweak, as in our earlier post, so that a CRQC that recovers the tweak cannot test the tag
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
- a proof that commits only to the envelope's hash binds the bytes, not that they decrypt to the note, so a contract that must hold a malicious payer to a payment, such as an escrow, still needs the encryption proved. In a fixed circuit, as in Aztec's constrained delivery, that is one circuit per suite; a proof that an approved encryption program ran (in a zkVM, say) keeps one verifier at a higher proving cost
- every suite is one more constant-time decapsulation for a wallet to get right

## What a privacy protocol needs from a KEM

Agility only helps if the suites a receiver falls back to are sound. A privacy protocol needs two properties from each:
- IND-CCA: the KEM stays secure even when the attacker can have chosen ciphertexts decapsulated. A scanner decapsulates every announcement, the attacker's included, and the attacker can watch how the wallet reacts
- ANO-CCA: a ciphertext does not reveal which public key it was made for, even to someone who also learns the shared secret it carries. Without it, a ciphertext may leak which of the keys registered in ERC-6538 it was made for, the linkage a SAP exists to prevent

We propose to require a published proof of both, for the version used, before a KEM is plugged in, since confidentiality alone does not keep the receiver hidden, and a fallback has to keep both.

For a hybrid that sends both ciphertexts, IND-CCA holds if either half holds, given a combiner proven for that pair. X-Wing's combiner leaves out ML-KEM's ciphertext, and its draft says it "cannot be assumed to be secure, when used with different KEMs"; other pairs need a combiner such as the generic one of [NIST SP 800-227](https://doi.org/10.6028/NIST.SP.800-227), which hashes both ciphertexts and both public keys. Anonymity needs both halves, since either ciphertext can reveal the receiver.

Examples of hybrids:
- X-Wing (X25519 + ML-KEM-768), the default: [Bao and Pan](https://eprint.iacr.org/2026/396) prove, in the random oracle model, that it is anonymous if ML-KEM-768 is IND-CCA, weakly anonymous and pseudorandom when decapsulating under the wrong key, X25519 needing no hardness assumption
- ML-KEM-768 + FrodoKEM-640, a confidentiality hedge against a break of structured lattices, whose receiver stays hidden only while both halves stay anonymous; the salted FrodoKEM that a reused key needs still lacks an anonymity proof
- ML-KEM-768 + HQC-1 (5,521 bytes), once HQC has a clean anonymity result

## Implementations today

A suite also needs a verified implementation, and a wallet needs two things most libraries do not offer: key generation from a seed, so that keys can be recovered, and a way to fix the encapsulation randomness for test vectors. As of December 2026:
- ML-KEM is production-ready. AWS-LC takes it from [mlkem-native](https://github.com/pq-code-package/mlkem-native), "without changing it" ([AWS](https://aws.amazon.com/blogs/security/make-post-quantum-cryptography-updates-routine-with-aws-lc/)), whose C code is proved memory- and type-safe with CBMC and whose AArch64 and x86_64 assembly is proved correct and constant-time in HOL Light, and AWS-LC's FIPS 140-3 certificate ([#5595](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/5595)) includes ML-KEM. Go's standard library ([#5581](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/5581)) and BoringSSL have it too. However, AWS-LC's Rust bindings take neither a seed nor randomness, Go fixes the randomness only in its testing package, and BoringSSL says "We don't recommend that third parties depend upon it"
- in Rust, two ML-KEM libraries take a seed and fixed randomness and claim proofs. [libcrux](https://github.com/cryspen/libcrux), which OpenSSH imports, says its portable and AVX2 code is "formally verified using hax and F*", but its own [status table](https://github.com/cryspen/libcrux/blob/24330863b3d1d4179e4bcea8cef6bf6fa313057e/libcrux-ml-kem/proofs/verification_status.md) lists none of the 21 IND-CPA functions and none of the 5 sampling functions as proved, its Makefile [admits those modules](https://github.com/cryspen/libcrux/blob/24330863b3d1d4179e4bcea8cef6bf6fa313057e/libcrux-ml-kem/proofs/fstar/extraction/Makefile#L3-L4), and its CI [checks the proofs](https://github.com/cryspen/libcrux/blob/24330863b3d1d4179e4bcea8cef6bf6fa313057e/.github/workflows/mlkem-hax.yml#L73) with every SMT query admitted, at the commit libcrux-ml-kem 0.0.12 was published from as on [main](https://github.com/cryspen/libcrux/blob/1d6a3ddd667d23fba8980c86a3eef177aa01e929/.github/workflows/mlkem-hax.yml#L73). [SymCrypt](https://github.com/microsoft/SymCrypt/blob/c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be/README-VERIFIEDCRYPTO.md) proves in Lean that every public function of its Rust ML-KEM computes its transcription of FIPS 203, which it runs on standard test vectors. It verifies "functional correctness but not leakage resistance", and the proofs are on a branch: the Rust ML-KEM in its release v103.13.0 is different code
- X-Wing has one verified implementation, in research code. BoringSSL and noble-post-quantum offer it as a KEM, Go and Tink's Go library only inside HPKE, which keeps the KEM's shared secret to itself, and libcrux marks its X-Wing (draft-06) as pre-verification. [Jazzline](https://doi.org/10.5281/zenodo.16604164) (CCS 2025) presents "the first formally verified implementation" of X-Wing, in Jasmin for x86-64 with AVX2, with keys from a seed and fixed encapsulation randomness. However, its artifact gives no license for the X-Wing, ML-KEM and Keccak code, and the EasyCrypt theories its correctness proof loads leave 59 lemmas about Keccak unproved and take the correctness of some of its SHA-3 calls as axioms. Its specification is still an Internet-Draft
- in JavaScript, where browser wallets run, [noble-post-quantum](https://github.com/paulmillr/noble-post-quantum), by the author of the noble curves and hashes that ethers and viem depend on, has ML-KEM and X-Wing with keys from a seed and fixed encapsulation randomness. However, it "has not been independently audited yet" and "does not claim constant-time execution", since JavaScript engines give no such guarantee
- FrodoKEM and HQC, the hedges against a break of structured lattices, are in none of BoringSSL, Go or noble-post-quantum. [liboqs](https://github.com/open-quantum-safe/liboqs) has both and says "WE DO NOT CURRENTLY RECOMMEND RELYING ON THIS LIBRARY IN A PRODUCTION ENVIRONMENT"

Thus ML-KEM nearly meets the bar today: SymCrypt's proved code has the interface a wallet needs, but is not in a release. X-Wing does not: its one verified implementation runs on one platform, carries no license, and leaves its hashing partly unproved. A released verified ML-KEM, a verified X-Wing for every platform a wallet runs on, and a production implementation of a fallback off lattices are needed before day 0 and not on it.

## When a KEM is broken

Let us now walk through the kinds of break and what each gives the attacker:

| Break | Example | What the attacker gets | What a swap saves |
|---|---|---|---|
| key recovery from the public key | Shor's algorithm against ECDH, "an efficient key recovery attack on SIDH" | every receiver's decapsulation key under the suite, so every ciphertext ever sent to them | future payments only |
| decapsulation without the key | a general offline break of one-wayness | the shared secret of each affected ciphertext it holds | future payments only |
| loss of anonymity | a way to tell which key a ciphertext was made for | who the affected stored ciphertexts were for, without reading them | future payments only |
| leakage under chosen ciphertexts | a decryption failure or timing attack against a scanner | the scanner's key, through the scanning itself | whatever has not leaked yet, if scanning stops right away |
| slow erosion of the security margin | cryptanalysis that lowers a parameter set's estimated security without breaking it | nothing yet | future payments, before an attack works, while stored ones keep their exposure |

IMPORTANT: breaking the KEM should only let the attacker find and read payments, and spending should need another key that the KEM never touches. ERC-5564 scheme 1 does this ($p_{stealth} = p_{spend} + s_h$) when the meta-address carries two keys; in its one-key form the viewing key is the spending key, so a key recovery break also gives the spending key. Umbra does it too (the stealth key is the spending key multiplied by the random number), and Railgun's notes appear to follow it, since a note commits to its owner's spending public key. That spending key also has to survive a CRQC, which is a signature problem out of the scope of this post. A bearer design, e.g. a pool note's nullifier and secret sent to a friend, breaks the rule:

```text
 KEM shared secret ------> find the payment, read the note ------> privacy
 spending key      ----------------------------------------------> spend

 bearer design:    KEM shared secret ---> note secrets ---> spend   (a KEM break is a theft)
```

### Day 0 for a KEM

For a KEM, the prepare step means, beyond the envelope:
- a registered backup: every receiver lists a second suite ahead of time, so that a break of one needs no registration on day 0, provided the backup survives that break
- verified implementations already shipped, with test vectors
- if possible, pairwise pre-shared keys mixed into the KDF where two parties already have contact, as in [Pair-wise-SAP](https://ethresear.ch/t/pq-anonymity-for-stealth-address-protocol/26094#p-62656-pair-wise-kem-sap-schemeid-45-12), so that their payments' content stays secret even if every listed KEM breaks, as long as the PSK, the KDF and the AEAD hold. The receiver stays hidden only while the KEM stays anonymous, so a pair that wants that too drops the KEM ciphertext and uses the pairwise mode below
- entries cached by senders (can be fragile): a CRQC also forges the EIP-712 ECDSA signatures that ERC-6538's `registerKeysOnBehalf` accepts, so after such a break any change to an entry may be the attacker's, and even a forged removal can push one receiver onto a rare suite and single them out. A sender keeps the entry it trusted before forgery became possible (assuming none came before the public notice), and pauses payments through the registry to a receiver whose entry changed in a way it cannot authenticate

On day 0 itself, payments to prepared receivers switch locally, with nothing onchain, provided both sides implement the backup, it survives this break and the sender trusts the entry; others wait until they register a surviving suite. The swap goes in this order (times are approximate, and fragile in the PQ and AI era):

| When | Who | What | Chain change |
|---|---|---|---|
| hour 0 | wallets | stop encapsulating to the broken suite. If the math broke, keep decapsulating it, but treat whatever arrives as public. If the implementation leaks, or the cause is unknown, stop decapsulating it and keep what arrives unopened until a fixed implementation ships | no |
| hours | receivers without a registered backup | register keys under a surviving suite, on every chain they receive on, with an authorization that survives the break, since senders refuse any other change | one transaction per chain |
| hours to days | senders | re-read receivers' entries under the cached-entry rule above, and refuse the suite | no |
| days | senders, receivers, then mailboxes | the sender re-delivers the opening (the note's secrets, or the stealth address tweak) of each unopened payment under a surviving suite, and the mailbox deletes the old copy once the receiver has checked it against the commitment or address; otherwise the old copy waits for a safe decoder, or the payment is refunded | no, where the protocol can check a re-delivered opening |
| weeks to months | protocols that fix the KEM layout in a contract, or prove the encryption inside a circuit | upgrade the contract, or build a new circuit and its setup | yes |

IMPORTANT: DO NOT PANIC UPGRADE!

A rushed swap moves everyone at once to a suite that few receivers have registered yet, and those left on the broken suite are exposed and easy to spot. This is why we suggest a hybrid from the start: when one half breaks, the other still keeps every ciphertext's content secret, so the migration can be planned. The receiver also stays hidden as long as the broken half's ciphertext does not point to it, which an X25519 ephemeral key never does.

### When no PKE is left

In the worst case every PQ KEM we trust is broken, or no public-key encryption (PKE) is left at all. Signatures MIGHT STILL survive, since hash-based ones such as SLH-DSA need only a hash function, so funds and upgrades can still be authorized. Key agreement does not survive that way: built from a hash function alone, as in Merkle's puzzles, it gives the honest parties a quadratic advantage at most, since in the random oracle model an attacker making $O(n^2)$ queries breaks any key agreement in which the honest parties make $n$ ([Barak and Mahmoody](https://arxiv.org/abs/0801.3669)). Direct private payments between strangers do not, by the argument above, so first contact moves to symmetric keys:
- Alice and Bob exchange a 32-byte seed $k_{AB}$ once in person (e.g. a QR code), or over a channel already protected by a symmetric key
- payment $i$ goes to Alice's spending key tweaked by $\mathrm{PRF}(k_{AB}, \mathtt{tweak}, i)$, for a pseudorandom function (PRF), as the pairwise schemes in our earlier post do, so only Alice can spend, and she watches the next few addresses, like the gap limit of an HD wallet. Nothing else goes onchain, except a memo if one is sent: its length plus a 16-byte tag, under the separately labeled key $\mathrm{PRF}(k_{AB}, \mathtt{memo}, i)$, so a later break of public-key cryptography does not expose it, as long as the seed, the PRF and the AEAD hold. The tweak needs a spending scheme that survives the break and allows such a derivation, a signature question outside this post

## KEM benchmarks: the best and the worst case

We ran liboqs 0.16.0's `speed_kem`, and OpenSSL for X25519 and secp256k1 ECDH, on one core of a shared 2.10 GHz Xeon. An entry is what a scanner downloads per payment: the KEM ciphertext, a 1-byte view tag and an 80-byte sealed note, counted here without the 1-byte suite id. A blob carries 126,945 bytes of entries, 31 in each of 4,095 field elements, one kept for a header. Scanning costs one decapsulation per entry and key held, so at $10^6$ entries a day the scan time in $\mu$s per entry equals the receiver's core-seconds per day. Hybrid rows add a 3.7 $\mu$s stand-in for the combiner to the measured parts.

| KEM | Level | Public key, bytes | Ciphertext, bytes | Scan, $\mu$s per entry | Entries per blob |
|---|---|---:|---:|---:|---:|
| X25519 | classical | 32 | 32 | 38.6 | 1,123 |
| secp256k1 ECDH | classical | 33 | 33 | 626.6 | 1,113 |
| ML-KEM-512 | 1 | 800 | 768 | 8.1 | 149 |
| ML-KEM-768 | 3 | 1,184 | 1,088 | 12.6 | 108 |
| ML-KEM-1024 | 5 | 1,568 | 1,568 | 17.6 | 76 |
| X-Wing, derived | 1, PQ half 3 | 1,216 | 1,120 | 54.9 | 105 |
| ML-KEM-768 + HQC-1, derived | 1 | 3,425 | 5,521 | 4,843.6 | 22 |
| ML-KEM-768 + FrodoKEM-640-AES, derived | 1 | 10,800 | 10,840 | 439.3 | 11 |
| NTRU-HPS-2048-677 | 3 | 930 | 930 | 15.6 | 125 |
| sntrup761 | 2 | 1,158 | 1,039 | 213.5 | 113 |
| BIKE-L1 | 1 | 1,541 | 1,573 | 416.5 | 76 |
| HQC-1 | 1 | 2,241 | 4,433 | 4,827.3 | 28 |
| HQC-5 | 5 | 7,237 | 14,421 | 34,218.9 | 8 |
| FrodoKEM-640-AES | 1 | 9,616 | 9,752 | 423.0 | 12 |
| FrodoKEM-1344-AES | 5 | 21,520 | 21,696 | 1,429.0 | 5 |

## Storage: a hedge for broken KEMs

We do not have a good answer for storage yet. A swap only protects the payments made after it, so the hedge for the past is to keep ciphertexts out of centralized and permanent storage, leaving less to harvest for whoever starts collecting after the fact. No storage choice helps against a collector who copies every ciphertext as it appears: at $10^6$ X-Wing entries a day that is about 0.4 TiB a year, and 7.2 TiB for FrodoKEM-1344.

Unlike commitments, nullifiers and proofs, which move the state forward, a ciphertext is there for data availability (DA), and only its receiver needs it. A proof rarely takes it as part of its statement, and a protocol that binds it binds a hash. On L1 it is in event logs, which full nodes keep until they prune history (cf. [EIP-4444](https://eips.ethereum.org/EIPS/eip-4444)) and archives keep forever. What is already there cannot be removed, and anyone who copied it keeps it: at most 316,091 Railgun note ciphertexts, 25,556 Umbra and 296 ERC-5564 announcements, counted on 2026-11-26, all on elliptic curves except one announcement of unknown scheme. Railgun alone adds about 190 notes a day on average. The places we could move them to:

| Where | Kept for | Who can harvest it | Who can withhold it | Cost |
|---|---|---|---|---|
| blobs ([EIP-4844](https://eips.ethereum.org/EIPS/eip-4844)) | "around 18 days", by the network | anyone who archives it within the window | nobody within the window, the archiver after it | a share of 131,072 blob gas, in its own fee market (a lone sender pays for the whole blob) |
| an L2 or a DA layer | the layer's policy | whoever reads the layer | the layer's operators | the layer's trust assumption |
| a mailbox or indexer service | the operator's policy | the operator, and whoever it lets read | the operator | trust in one operator, who also sees who fetches what |
| a mailbox or scanner in a trusted execution environment (TEE) | the enclave's policy, but the host can keep sealed copies, so expiry rests on key lifecycle and rollback protection | whoever breaks the enclave or records what is sent to it; from a scanner, also the viewing keys, which open ciphertexts archived elsewhere | the operator | trust in the hardware vendor, whose attestation is classical today (SGX's uses ECDSA) |
| out of band (an invoice, pairwise tags) | until delivered, unless the transport keeps copies | the transport | the transport | delivery can fail |

An L2 that posts its data to blobs is as readable as blobs. The trade-offs:
- leaving permanent storage moves a duty to the receiver: today a wallet recovers from its seed by rescanning the chain, while with expiring or delivered ciphertexts it has to back up what it received, and a receiver offline longer than the window depends on an archiver
- an X-Wing entry takes at least 76,864 gas as calldata under the floor proposed in [EIP-7976](https://eips.ethereum.org/EIPS/eip-7976), or about 1,248 blob gas, 1/105 of a shared blob, priced in a separate market
- a mailbox or indexer service, and to a lesser degree an L2 or DA layer with few operators, trades permanent storage for centralized storage, and seeing who fetches which ciphertext may reveal the receiver even if the KEM holds
- out of band, a lost ciphertext is a lost payment, unless the protocol lets the sender reclaim an unclaimed note after a timeout, with a rule for a reclaim that races the receiver's spend

The receiver's keys can leave permanent storage too: a registry entry can hold only a hash of the stealth meta-address, with the keys delivered to senders privately. The hash keeps the entry authentic and the same for every sender, at a fraction of a full entry's cost: 129,605 gas against 9,996,732 for an entry listing X-Wing and ML-KEM-1024, on our local chain with the state gas proposed in EIP-8037. Whoever never sees the keys can neither recover a decapsulation key from them nor test archived ciphertexts against a public list. Every sender who paid may keep or disclose them, so this helps most when the receiver has few payers, and a single leak exposes the past again.

A ciphertext announced apart from the paying transaction, without the stealth address and at another time, can limit a break of anonymity alone to who was paid something, not which payment. That holds only if nothing public ties the two, e.g. a hash of the ciphertext committed in the payment, or the account that announces it. A break that recovers the payment's opening, i.e. the stealth address tweak or the note's secrets, links them anyway.

Thus, for now the hedge is mostly agility itself, i.e. switching to a hybrid PQ suite early, so that what is harvested stays unreadable.
