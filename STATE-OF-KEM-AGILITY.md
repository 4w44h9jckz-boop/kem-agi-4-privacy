# The state of KEM agility for privacy protocols, December 2026

## TLDR;

In this report we say where KEM agility for privacy protocols stands in December 2026: why it is
needed, what others have deployed and require, what is standardized or drafted on Ethereum, what
is proved about the candidate KEMs, which implementations exist and what is verified about them,
what dry runs of a KEM swap measured, and what is still open. The report is written to be read on
its own: Section 1 defines every term, and every claim carries its source.

We TL;DR:
- find that ML-KEM (FIPS 203), mostly in a hybrid with X25519, is the consensus KEM. The web has
  largely moved to the TLS group X25519MLKEM768
- find that privacy protocols are behind. The ciphertexts already stored on Ethereum by stealth
  address and shielded pool protocols are elliptic curve values. Apart from Abelian, which has run
  pre-standard Kyber768 on its mainnet since 2022, post-quantum encryption in blockchain privacy
  protocols is in drafts, proofs of concept and pre-mainnet networks
- show that a design that keeps the KEM swappable exists as a draft standard and works on a local
  chain. In a dry run with 100 receivers, the 90 who had listed a backup suite left a broken suite
  with no transaction, contracts and circuits unchanged
- list what is missing:
  - a released, verified implementation of X-Wing for every platform a wallet runs on
  - a released, verified ML-KEM with the interface a wallet needs
  - a second suite that does not rest on structured lattices and has a published anonymity proof
  - registry updates whose authorization survives a quantum break of ECDSA
  - an answer to where ciphertexts should be stored

Section by section, we:
- define the terms we use: KEMs, their security properties, hybrids, stealth addresses
- explain why a private payment to a stranger needs a KEM ciphertext, why a stored ciphertext
  stays exposed to any later break of its KEM, and what each kind of break gives an attacker
- describe KEM agility as a six-step process, from prepare to retire
- summarize what TLS, messaging, governments and standards bodies chose, and how earlier KEM
  changes went
- list what blockchains and privacy protocols have published
- describe ERC-5564, ERC-6538 and ERC-8441, and an agile suites draft in detail
- give what is proved about each candidate KEM's IND-CCA security and anonymity, with the
  conditions, and what is machine-checked
- compare the candidate KEMs' sizes and scan costs
- survey the implementations a wallet could use and what is verified about each
- report three dry runs of a KEM swap on a local chain, with what each does and does not show
- discuss where ciphertexts should be stored
- end with the open problems and what each party can do now

## How the sources are marked

We mark the sources as follows:
- an outside source is linked where it is used and listed in the References. Numbers taken from
  one are quoted as its authors give them and were not re-run here. We read outside sources
  between 2026-11-26 and 2026-12-12
- a claim marked "not re-checked" was taken from a research summary and not read again in its
  primary source
- numbers we measured for this report's companion repository
  ([`4w44h9jckz-boop/kem-agi-4-privacy`](https://github.com/4w44h9jckz-boop/kem-agi-4-privacy))
  name the record that holds them, a JSON file in its `bench/results/` with the commit, the
  command and the inputs of the run. Section 15 lists them

IMPORTANT: nobody outside our companion repository has reviewed this report, the draft standard it
describes, or the code and proofs it reports on.

## 1. Terms

### KEMs

A key encapsulation mechanism (KEM) has three algorithms:
- `KeyGen() -> (ek, dk)`: the receiver makes an encapsulation key `ek`, which it publishes, and a
  decapsulation key `dk`, which it keeps
- `Encaps(ek) -> (ct, ss)`: the sender, using fresh randomness, gets a shared secret `ss` and a
  ciphertext `ct`, which it sends or publishes
- `Decaps(dk, ct) -> ss`: the receiver gets the same `ss` back

Elliptic curve Diffie-Hellman (ECDH) fits the same shape: the receiver's public key is `ek`, the
sender's ephemeral public key is `ct`, and the hashed Diffie-Hellman value is `ss`.

ML-KEM ([FIPS 203](https://csrc.nist.gov/pubs/fips/203/final), August 2024) is NIST's
standardized lattice KEM, descended from Kyber. Its security rests on the Module Learning With
Errors problem (Module-LWE) over polynomials of degree 256. Its sizes, in bytes:

| Parameter set | NIST category | `ek` | `dk` | `ct` | `ss` |
|---|---:|---:|---:|---:|---:|
| ML-KEM-512 | 1 | 800 | 1,632 | 768 | 32 |
| ML-KEM-768 | 3 | 1,184 | 2,400 | 1,088 | 32 |
| ML-KEM-1024 | 5 | 1,568 | 3,168 | 1,568 | 32 |

ML-KEM rejects implicitly: decapsulating an invalid ciphertext raises no error and returns a
pseudorandom value derived from a secret. Thus a receiver cannot treat a successful decapsulation
as a sign that a ciphertext was meant for it.

### Security properties

- IND-CCA (indistinguishability under chosen-ciphertext attack): given `ek` and a challenge
  ciphertext, an adversary cannot tell its `ss` from random, even if it may have any other
  ciphertext decapsulated
- ANO-CCA (anonymity under chosen-ciphertext attack, also called key privacy): given two
  encapsulation keys and a challenge ciphertext made under one of them, an adversary cannot tell
  which, even with decapsulation queries under both keys. In the key-revealing form of Grubbs,
  Maram and Paterson ([ePrint 2021/708](https://eprint.iacr.org/2021/708)), the adversary also
  gets the challenge's shared secret. Weak anonymity (wANO) is the form without that. FIPS 203
  claims IND-CCA for ML-KEM and makes no claim of anonymity
- C2PRI (ciphertext second-preimage resistance): it is hard to find a second ciphertext that
  decapsulates to the same secret as a given one
- WCPR-CCA: decapsulating a ciphertext under a key it was not made for gives a pseudorandom value
- proofs are stated in a model. In the standard model nothing is idealized. In the random oracle
  model (ROM) a hash function is treated as a random function. In the quantum random oracle model
  (QROM) the adversary may also query it in superposition, which is the model for a quantum
  adversary

### Hybrids and X-Wing

A hybrid KEM runs two KEMs and combines their shared secrets, so that it stays secure while either
one does. X-Wing
([draft-connolly-cfrg-xwing-kem](https://datatracker.ietf.org/doc/draft-connolly-cfrg-xwing-kem/),
an IETF Internet-Draft that has not become an RFC) is a fixed hybrid of ML-KEM-768 and X25519 with
a 32-byte seed as its secret key, a 1,216-byte public key and a 1,120-byte ciphertext:

```text
ss = SHA3-256(ss_M || ss_X || ct_X || pk_X || XWingLabel)
```

where `ss_M` is ML-KEM-768's shared secret, `ss_X`, `ct_X` and `pk_X` are X25519's shared secret,
ephemeral public key and receiver key, and `XWingLabel` is the 6 bytes `5c 2e 2f 2f 5e 5c`. The
combiner leaves out ML-KEM's ciphertext, which is sound only because ML-KEM is C2PRI, and the
draft says it "cannot be assumed to be secure, when used with different KEMs". The draft states
that X-Wing "is secure if SHA3 is secure, and either X25519 is secure, or ML-KEM-768 is secure".

### Stealth addresses

A stealth address lets a sender pay a receiver at a fresh address that only the receiver can find
and spend from, with no interaction. In [ERC-5564](https://eips.ethereum.org/EIPS/eip-5564)
(Final) scheme 1, on secp256k1, the receiver publishes a spending public key `P_spend` and a
viewing public key `P_view`. The sender:
1. draws an ephemeral key `p_eph` and computes `P_eph = p_eph*G`
2. computes `s = p_eph*P_view` and `s_h = hash(s)`
3. takes the view tag, the first byte of `s_h`
4. pays the address of `P_stealth = P_spend + s_h*G`
5. calls the singleton announcer's `announce(schemeId, stealthAddress, ephemeralPubKey,
   metadata)`, with `P_eph` as `ephemeralPubKey` and the view tag as the first byte of `metadata`

The receiver scans every announcement: it computes `s = p_view*P_eph`, skips the announcement if
the view tag differs, and otherwise checks the address. The spending key of a found payment is
`p_spend + s_h`. [ERC-6538](https://eips.ethereum.org/EIPS/eip-6538) (Final) is a singleton
registry that maps a registrant's address and a `schemeId` to its "stealth meta-address", one
entry per `schemeId`, settable by the registrant or by anyone holding the registrant's EIP-712
signature (`registerKeysOnBehalf`).

In this report the KEM is what carries the secret: in scheme 1 it is ECDH, `P_view` is `ek` and
`P_eph` is `ct`.

### Other terms

- CRQC: a cryptographically relevant quantum computer, one that runs Shor's algorithm at a size
  that breaks deployed elliptic curve cryptography
- harvest now, decrypt later: copying ciphertexts today to decrypt them once a break exists
- suite: in the draft of Section 6, a KEM together with its key derivation and authenticated
  encryption, named by a one-byte suite id
- deny list: a wallet's local list of suites it no longer uses to send
- canary: a published KEM ciphertext whose secret nobody holds, with a bounty for revealing it;
  a claim shows that the KEM, or every poster's setup, failed
- constant time: running time and memory access pattern that do not depend on secrets
- functional correctness: the code computes what its specification says on every input
- `sorry` (Lean), `admit` (F*, EasyCrypt): a gap a proof checker accepts without proof

## 2. The problem

### 2.1 A payment to a stranger needs a ciphertext

Alice publishes public information `pk` and keeps a secret `sk`. Bob, who has never talked to
Alice, picks fresh randomness `rho` and pays her in one pass. Let `P` be the public data fixed
before Bob picks `rho` (the chain so far, the registry, Alice's keys) and `D` everything the
payment publishes. Alice finds the payment with a value `w` computed from `(sk, P, D)`, e.g. the
view tag and the stealth address tweak, or a note's secrets, and Bob knows `w`, since he builds the
payment from it. Privacy needs `w` to stay secret from an observer who sees `(pk, P, D)` and runs
in time `t`.

Suppose Alice could compute `w = F(sk, P)` without `D`. Bob computes `w = G(pk, rho, P)`, and `w`
does not depend on `rho`, so `w = G(pk, rho_0, P)` for any fixed public `rho_0`, i.e. anyone who
runs Bob's algorithm once computes `w`, which breaks privacy as long as `t` allows one such run.
Thus the payment has to carry something derived from `rho` that only `sk` can use, i.e. a
ciphertext under `pk`, in a field of its own or folded into other payment data.

There are three ways around the argument:
- self-payment: if the payer is the payee, it already knows `rho`. This is why Tornado Cash and
  Privacy Pools need no ciphertext, and also why they have no private transfers
- interaction: the receiver first sends fresh randomness in an invoice, which, unless handed over
  in person, is itself encrypted
- state: later secrets come from a shared key and a counter. The shared key comes from a first
  ciphertext, a meeting in person, or static non-interactive key exchange (NIKE) keys both parties
  published in advance. No post-quantum NIKE is standardized:
  [NIST's post-quantum standards and selections](https://csrc.nist.gov/projects/post-quantum-cryptography)
  are KEMs (ML-KEM, HQC) and signatures (ML-DSA, SLH-DSA, Falcon)

The payments that need a ciphertext onchain are those where no way around applies: a static
address shown to strangers (a donation page, a name anyone can pay), payouts to many receivers who
registered once, receivers who stay offline for long, and a wallet restored from its seed, which
finds its payments by scanning the chain. On the other hand, merchants who issue invoices, and
repeat payments between the same two parties after the first, fit a way around.

### 2.2 A stored ciphertext stays exposed

A ciphertext posted on a public ledger stays there. The elliptic curve KEMs used today fall to a
CRQC, and a post-quantum KEM can fall classically: SIKE reached the fourth round of NIST's process
before "an efficient key recovery attack on SIDH" broke it. A swap of KEM protects only payments
made after it, and no fork restores privacy once a ciphertext has been read. Let us now walk
through the kinds of break and what each gives an attacker:

| Break | Example | What the attacker gets | What a swap saves |
|---|---|---|---|
| key recovery from the public key | Shor's algorithm against ECDH; the attack on SIDH | every receiver's decapsulation key under the KEM, so every ciphertext ever sent to them | future payments only |
| decapsulation without the key | a general offline break of one-wayness | the shared secret of each affected ciphertext it holds | future payments only |
| loss of anonymity | a way to tell which key a ciphertext was made for | who the stored ciphertexts were for, without reading them | future payments only |
| leakage under chosen ciphertexts | a decryption failure or timing attack against a scanner | the scanner's key, through the scanning itself | whatever has not leaked yet, if scanning stops at once |
| erosion of the security margin | cryptanalysis that lowers a parameter set's estimated security | nothing yet | future payments, before an attack works |

### 2.3 Spending needs a key the KEM never touches

IMPORTANT: a KEM break should let an attacker find and read payments, and never spend them.
ERC-5564 scheme 1 keeps the two apart when the meta-address carries two keys. In its one-key form
the viewing key is the spending key, so a key recovery break of the KEM also gives the spending
key. A bearer design, in which the note's secrets alone let anyone spend (e.g. a pool note's
nullifier and secret sent to a friend), turns a KEM break into theft. The spending key itself also
has to survive a CRQC, which is a signature problem.

### 2.4 Recent results and guidance

In the week of 2026-11-30:
- a quantum, quasi-polynomial-time algorithm was announced for "some versions of Ring- and
  Module-LWE" over the power-of-two cyclotomic rings that ML-KEM uses. Its reviewers, the
  [CIRG](https://cirg.org/statements/1/), find it "galactic" at the standardized sizes but expect
  it to improve, and recommend hybrids of "different mathematical foundations" and "agile systems
  so that individual schemes can be replaced quickly". It is not a break of ML-KEM
- an [NSA advisory](https://media.defense.gov/2026/Dec/01/2004039413/-1/-1/0/CSA_Immediate_Actions_Push_Toward_PQC.PDF)
  listed immediate actions toward post-quantum cryptography, with ML-KEM-1024 for key
  establishment at every classification level of national security systems, a hybrid where one is
  needed, and no non-PQC defaults left in place

[NIST IR 8547](https://doi.org/10.6028/NIST.IR.8547) (final, 27 Oct 2026) deprecates
quantum-vulnerable public-key cryptography after 2030 and disallows it after 2035.

## 3. KEM agility as a process

Swapping any primitive (a KEM, a signature, a hash, a proof system) goes through six steps:

| Step | When | What it means for a KEM |
|---|---|---|
| prepare | before | name the KEM by an identifier wherever it is used; keep it out of circuits, contracts and permanent storage; give every user options from at least two hardness families; ship their implementations in advance, since code written on the day of a break cannot be audited that day |
| detect | day 0 | learn of the break from a source the attacker cannot fake: a notice signed by an emergency key on another assumption (for example a hash-based SLH-DSA key, [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final), committed in advance and held by several parties), or a canary |
| decide | day 0 | keep the decision local: each wallet ships a deny list, each user orders their own options, and a canary is a public trigger, so there is no global switch to capture. A claimed canary should trigger only steps that can be undone |
| switch | day 0 | stop producing anything under the broken KEM, treat what exists as public, fall back to the next option, and stop feeding attacker input to an implementation whose flaw leaks keys. Freeze only the broken path |
| migrate | weeks | re-key under a surviving option and upgrade whatever hard-codes the KEM, through an upgrade path whose authorizations also survive the break |
| retire | months | delete what is no longer needed, such as a pending ciphertext once its receiver has verified the payment |

These steps follow the IETF's [RFC 7696](https://www.rfc-editor.org/rfc/rfc7696) (BCP 201) and
NIST's [CSWP 39](https://doi.org/10.6028/NIST.CSWP.39-upd1) on algorithm agility: name each
algorithm by an identifier from a registry, make strong options mandatory to implement, ideally
two independent sets so that the second "is widely deployed if a flaw is found in the primary
one", let each installation pick its own date to stop using an algorithm, and keep an old
algorithm only to recover stored data. Two things a privacy protocol needs are not in that
guidance:
- every extra option splits users into smaller anonymity sets, so the options should be few
- a break that nobody announces has to be detected, hence the canary

How agile a protocol can be depends on where the KEM is fixed: fast at the edge (wallets and
registry entries), slow at the core (contracts, circuits, the base layer), and zero for the past.
Thus the KEM belongs at the edge.

A canary works as follows. `N` parties each generate a key pair, encapsulate to it, publish the
public key, the ciphertext and the hash of the shared secret, and erase everything else,
encapsulation randomness included. A claim of all `N` secrets shows, by `N` hash checks, that the
KEM broke or that every party's setup failed (e.g. a shared bad random number generator), as long
as the hash holds. It works only if the attacker prefers the bounty to using the break quietly.

## 4. What others deployed and require

We read the sources for this section on 2026-12-09.

### 4.1 Deployments

| Who | KEM | Default | Since | Source |
|---|---|---|---|---|
| Chrome | X25519 + Kyber-768 draft (codepoint `0x6399`), then X25519MLKEM768 (`0x11EC`) | yes | ML-KEM in Chrome 131, which dropped `0x6399` in the same release | [Google, 13 Sep 2024](https://security.googleblog.com/2024/09/a-new-path-for-kyber-on-web.html) |
| Apple OS 26 | X25519MLKEM768 in TLS | yes | iOS, iPadOS, macOS and visionOS 26 (2025) | [Apple Support 122756](https://support.apple.com/en-gb/122756) |
| Go | X25519MLKEM768 | yes | Go 1.24 (Feb 2025), which removed the Kyber draft | [Go 1.24 release notes](https://go.dev/doc/go1.24) |
| OpenSSL | X25519MLKEM768 and X25519 as default key shares | yes | 3.5.0 (8 Apr 2025) | [OpenSSL 3.5 notes](https://github.com/openssl/openssl/blob/openssl-3.5/NEWS.md) |
| Java | X25519MLKEM768 first in the TLS 1.3 key shares | yes | JDK 27 (JEP 527) | [JEP 527](https://openjdk.org/jeps/527) |
| Cloudflare | X25519MLKEM768 | yes, to clients | 73% of human traffic post-quantum on 1 Dec 2026; about 15% of the origin servers it connects to on 29 Sep 2026 | [1 Dec 2026](https://blog.cloudflare.com/pq-is-still-safe/), [29 Sep 2026](https://blog.cloudflare.com/post-quantum-visibility/) |
| OpenSSH | sntrup761x25519, then mlkem768x25519-sha256 | yes | sntrup761 default in 9.0 (Apr 2022); ML-KEM default in 10.0 (Apr 2025); a warning on key agreement that is not post-quantum in 10.1 | [release notes](https://www.openssh.org/releasenotes.html) |
| Signal | PQXDH: X25519 + Kyber; SPQR: ML-KEM-768 in a "Triple Ratchet" | yes | PQXDH Sep 2023; SPQR Oct 2025 | [PQXDH](https://signal.org/blog/pqxdh/), [SPQR](https://signal.org/blog/spqr/) |
| iMessage PQ3 | Kyber-1024 for initial keys, Kyber-768 for rekeying, with P-256 | yes | Feb 2024 | [Apple, 21 Feb 2024](https://security.apple.com/blog/imessage-pq3/) |
| Mullvad | Classic McEliece and ML-KEM, for WireGuard's pre-shared key | yes, on desktop | 9 Jan 2025 | [Mullvad](https://mullvad.net/en/blog/2025/1/9/quantum-resistant-tunnels-are-now-the-default-on-desktop) |
| OpenPGP | ML-KEM-768+X25519 (algorithm 35, MUST), ML-KEM-1024+X448 (36, SHOULD) | n/a | RFC 9980, June 2026 | [RFC 9980](https://www.rfc-editor.org/rfc/rfc9980.txt) |
| XMTP | X-Wing draft-06 for the outer wrapper of MLS Welcome messages; messages inside a group stay on X25519 | not stated | live; date not checked | [XMTP security](https://xmtp.org/protocol/security) |

Not re-checked: Firefox has offered X25519MLKEM768 by default since late 2024, and Mozilla reported
52% of Firefox TLS handshakes protected on 3 Dec 2026. Apple's CryptoKit in OS 26 adds ML-KEM and
an X-Wing HPKE ciphersuite.

Two patterns carry over to privacy protocols:
- systems that encrypt to keys published for a long time chose or offer level 5: iMessage
  registers Kyber-1024 keys, and OpenPGP defines ML-KEM-1024+X448 next to its mandatory
  ML-KEM-768+X25519. On the other hand, interactive protocols chose ML-KEM-768, the web because
  one key share has to fit in the first handshake message
- every system that encrypts to a published key carries the KEM's identity in the key: Signal's
  key type bytes, OpenPGP's algorithm IDs, HPKE's KEM IDs. A change gets a new identifier

### 4.2 What governments and standards bodies ask for

| Body (date) | KEM | Hybrid | Deadline | Source |
|---|---|---|---|---|
| NIST IR 8547, final (27 Oct 2026) | ML-KEM-768 "as the default parameter set" | allowed | quantum-vulnerable public-key cryptography deprecated after 2030, disallowed after 2035 | [IR 8547](https://nvlpubs.nist.gov/nistpubs/ir/2026/NIST.IR.8547.pdf) |
| US Executive Order 14412 (22 Jun 2026) and OMB M-26-15 | FIPS 203 | a "stopgap" | post-quantum key establishment for high value assets and high-impact systems by 31 Dec 2030, signatures by 31 Dec 2031 | [EO 14412](https://www.whitehouse.gov/wp-content/uploads/2026/06/eo-14412.pdf), [M-26-15](https://www.whitehouse.gov/wp-content/uploads/2026/06/M-26-15-Execution-of-the-Migration-to-Post-Quantum-Cryptography.pdf) |
| NSA CNSA 2.0 (not re-checked) | ML-KEM-1024 only | not required | new national security system acquisitions from 2027 | [CNSA 2.0 FAQ](https://media.defense.gov/2022/Sep/07/2003071836/-1/-1/0/CSI_CNSA_2.0__FAQ_v2.2.PDF) |
| EU coordinated roadmap (June 2025) | none named | "standardised and tested hybrid solutions, whenever feasible" | first steps by end-2026, high-risk uses by end-2030, medium-risk by end-2035 | [EU roadmap](https://ec.europa.eu/newsroom/dae/redirection/document/117507) |
| BSI TR-02102-1 (2026-01) | ML-KEM-768/1024, FrodoKEM-976/1344; Classic McEliece "no longer" for new developments (29 Sep 2026) | yes | classical-only key agreement until end-2031 | [BSI](https://www.bsi.bund.de/EN/Themen/Unternehmen-und-Organisationen/Standards-und-Zertifizierung/Technische-Richtlinien/TR-nach-Thema-sortiert/tr02102/tr02102_node.html) |
| UK NCSC (Mar 2025) | ML-KEM-768 | an interim measure | discovery by 2028, highest-priority migration by 2031, all by 2035 | [NCSC](https://www.ncsc.gov.uk/guidance/pqc-migration-timelines) |
| IETF RFC 10024 (Aug 2026) | X25519MLKEM768, SecP256r1MLKEM768, SecP384r1MLKEM1024 | yes | obsoletes the Kyber draft codepoints | [RFC 10024](https://www.rfc-editor.org/rfc/rfc10024.txt) |

Two lines speak to agility. OMB M-26-15 asks that the scheme be "specified in external
configuration files, not compiled into the application binary". The EU roadmap says agility "must
not be confused with a requirement to negotiate the cipher suite during protocol execution; the
latter often leads to downgrade attacks". Note that a stealth payment has no negotiation at all.

### 4.3 How KEM changes went

Two changes between post-quantum KEMs have a full public record: the move from pre-standard Kyber
to ML-KEM, and OpenSSH's change from sntrup761 to ML-KEM.
- Chrome switched codepoints in one release and did not offer both: keeping Kyber "risks
  ossification", and two post-quantum key shares are "too big". Go removed the draft one release
  after enabling it
- servers had to accept both codepoints while old clients updated. RFC 10024 marked the draft
  codepoints obsolete in August 2026, about two years after Chrome dropped them
- OpenSSH changed its default, kept sntrup761, and added warnings when a connection negotiates
  key agreement that is not post-quantum, "due to the risk of 'store now, decrypt later'
  attacks"
- Signal lets SPQR downgrade so that a new client can still talk to an old one, and stops a
  middleman from forcing the downgrade: the SPQR data is covered by "the message-wide
  authentication code"
- no deployment we checked has removed a post-quantum KEM. Only classical algorithms and
  pre-standard drafts were removed

The slow side is always the one that holds keys or serves others: clients changed in a release,
while about 15% of the origins Cloudflare connects to used hybrid ML-KEM in September 2026.
Earlier transitions show the same spread: SHA-1 certificates (issuance stopped from 2016 by
[CA/Browser Forum Ballot 118](https://cabforum.org/2014/10/16/ballot-118-sha-1-sunset-passed/),
browsers stopped trusting them in early 2017), RC4 in TLS (prohibited by
[RFC 7465](https://www.rfc-editor.org/rfc/rfc7465) in Feb 2015, disabled in Firefox 44 in Jan
2016), and the DNS root key rollover (planned for 11 Oct 2017,
[postponed](https://www.icann.org/news/announcement-2017-09-27-en) because some validators lacked
the new key, done a year later). For a privacy protocol the slow side is the receiver, who has to
register new keys.

## 5. Blockchains and privacy protocols

Among the projects we checked, one privacy chain runs a post-quantum KEM on its mainnet. Everything
else is a draft, a proof of concept, a pre-mainnet network or a plan.

| Project | What is published | Status | Source |
|---|---|---|---|
| Ethereum | the Ethereum Foundation "aims to help Ethereum reach post-quantum security before the end of 2027" (2 Dec 2026); its roadmap page is about signatures and consensus | goal | [pq.ethereum.org](https://pq.ethereum.org/) |
| ERC-8441 | ERC-5564 scheme 3, ML-KEM-768 with secp256k1 (Section 6.1) | draft | [ERC-8441](https://ercs.ethereum.org/ERCS/erc-8441) |
| ZKNOX, PQP Railgun | ML-KEM-768 with Railgun's ECDH, on unchanged contracts; one fixed format | proof of concept on Sepolia (5 Nov 2026) | [ZKNOX blog](https://github.com/ZKNoxHQ/blog), branch `zknox/dev-pq` of [ZKNoxHQ/kohaku-rs](https://github.com/ZKNoxHQ/kohaku-rs) |
| Abelian | a lattice-based privacy chain; both transaction libraries set the KEM to liboqs "Kyber768" behind a 4-byte KEM version, with no elliptic curve half | mainnet since 2022 | [pqabelian.io](https://pqabelian.io/), [pqringct param.go](https://github.com/pqabelian/pqringct/blob/main/param.go) |
| Logos | private-account contents "encrypted with ML-KEM-768 and ChaCha20 and stored on-chain", with no elliptic curve half; chat uses X-Wing | before mainnet (26 Oct 2026) | [Logos forum](https://forum.research.logos.co/t/logos-readiness-for-security-threats/736) |
| Zcash | ZIP 2005 (Final) makes funds quantum-recoverable and states that note encryption in every pool "is subject to 'Harvest Now, Decrypt Later' attacks". A statement of 4 Dec 2026 plans post-quantum encryption "within the existing shielded protocol", then a new pool. Drafts: hybrid note encryption with Xiphos, a diversifiable variant of the Kopis KEM; for the proposed Tachyon pool, fresh ML-KEM keys per sender | ZIP 2005 final; the rest drafts | [ZIP 2005](https://zips.z.cash/zip-2005), [statement](https://forum.zcashcommunity.com/t/zcash-s-transition-to-post-quantum-security/59915), [Xiphos draft](https://github.com/zcash/zips/pull/1499), [Tachyon book](https://github.com/tachyon-zcash/tachyon/blob/main/book/src/revisit.md), [Kopis, ePrint 2026/2268](https://eprint.iacr.org/2026/2268) |
| Monero | the Jamtis draft uses CSIDH-1024. Not re-checked: research-lab issue #167 proposes X448 with the MIKE isogeny key exchange, and #171 proposes letting each address choose its KEM from a fixed list | research drafts | [Jamtis draft](https://gist.github.com/tevador/639d083c994c1ef9401832c08e2b7832), [#167](https://github.com/monero-project/research-lab/issues/167), [#171](https://github.com/monero-project/research-lab/issues/171) |
| Firo | "attaching a post-quantum KEM sidecar to current encryption paths" listed among interim options; a later post says Spark "is not yet PQ secure" | forum discussion | [Firo forum](https://forum.firo.org/t/firo-s-future-private-digital-money-in-a-post-quantum-world/4260) |
| Aztec | "full PQ security by the end of 2027" (3 Dec 2026) | goal | [Aztec](https://aztec.network/blog/accelerating-post-quantum-aztec) |

Signatures are further along than encryption in every project we checked. The KEMs named for
encryption differ more than on the web: ML-KEM-768 with an elliptic curve (ERC-8441, ZKNOX),
ML-KEM-768 alone (Logos, the Tachyon sketch), pre-standard Kyber768 alone (Abelian), a hybrid with
the Kopis-based Xiphos (the Zcash draft), and isogenies in Monero's drafts.

What is already stored cannot be removed. On 2026-11-26 Ethereum held at most 316,091 Railgun note
ciphertexts (an upper bound read from its commitment tree), 25,556 Umbra announcements and 296
ERC-5564 announcements, all elliptic curve except one ERC-5564 announcement under an unregistered
`schemeId`. Railgun adds about 190 notes a day on average. The Umbra and ERC-5564 counts come
from one indexer, Blockscout, with no check against a node, and the Railgun bound from one RPC
node at one block (records `2026-11-26-railgun-commitment-tree-size.json`,
`2026-11-26-privacy-ciphertext-census-umbra.json`, `2026-11-26-erc5564-announcements.json` and
`2026-11-30-kem-privacy-costs.json`).

## 6. Standards on Ethereum

### 6.1 ERC-5564, ERC-6538 and ERC-8441

ERC-5564 names schemes by a 256-bit `schemeId`, but specifies only scheme 1, on secp256k1. The
announcer and the registry take unbounded `bytes`, so a post-quantum scheme can use the deployed
contracts unchanged. ERC-6538 keeps one entry per registrant and `schemeId`, with no order across
schemes.

[ERC-8441](https://ercs.ethereum.org/ERCS/erc-8441) adds scheme 3: ML-KEM-768 with secp256k1 ECDH,
with a combiner that hashes a domain separator, both shared secrets, the ephemeral elliptic curve
key, the ML-KEM ciphertext and the receiver's two viewing keys. Its own measurements, on a local
node at the Prague fork against the contracts' deployed bytecode:

| | scheme 1 | scheme 3 |
|---|---:|---:|
| `ephemeralPubKey` and `metadata`, bytes | 34 | 1,122 |
| `announce()` gas | 28,313 | 69,330 (the EIP-7623 calldata floor) |
| meta-address, bytes | 66 | 1,250 |
| first `registerKeys`, gas | 115,310 | 964,737 |

It is one fixed scheme: a later KEM needs another `schemeId`, another ERC and new entries from
every receiver.

### 6.2 The agile suites draft

Our companion repository holds an ERC draft, "agile KEM suites", which is not filed and which
nobody outside the repository has reviewed. It has a core for any privacy protocol (its Sections 1
to 9) and a profile for ERC-5564 (its Section 10).

Suites. A suite id is one byte. The draft defines two suites, both mandatory in the ERC-5564
profile, and holds `0x02` for a candidate:

| `suite_id` | KEM | HPKE KEM id | `view_pk`, bytes | `ct`, bytes | `ss_kem`, bytes | specification |
|---|---|---|---:|---:|---:|---|
| `0x01` | X-Wing | `0x647A` | 1,216 | 1,120 | 32 | draft-connolly-cfrg-xwing-kem-06 |
| `0x02` | held for ML-KEM-768 with salted FrodoKEM-640-AES, not assigned | | 10,804 | 10,840 | 32 | until its anonymity is shown from LWE and in the QROM |
| `0x03` | ML-KEM-1024 | `0x0042` | 1,568 | 1,568 | 32 | FIPS 203 |

The `0x02` key is the two halves' keys, 1,184 and 9,616 bytes, after a 4-byte length prefix, thus
10,804 bytes, while Section 8 gives the 10,800 bytes of the two keys alone.

X-Wing is pinned at draft-06, the version IANA's HPKE KEM registry cites for `0x647A`; draft-11
has the same three test vectors. `0x00` and `0xff` are reserved, and `0xf0` to `0xfe` are for
experiments that must not appear on a public network. A new suite needs a later ERC with a
published proof of IND-CCA and of key-revealing ANO-CCA for the version it specifies, with the
proof's model and assumptions. For a hybrid, IND-CCA needs a proof that the combiner preserves it
from either half, and ANO-CCA a proof for the hybrid.

Derivations. From a suite's shared secret `ss_kem`, the receiver's key `view_pk` and the
ciphertext `ct`:

```text
ss       = SHA3-256("pqsap/kdf/v1" || suite_id || SHA3-256(view_pk) || u32be(len(ct)) || ct || ss_kem)
view_tag = SHA3-256("pqsap/tag/v1" || ss)[0..1]
note_key = SHA3-256("pqsap/note/v1" || ss)
```

Binding the suite id, the key and the ciphertext into `ss` stops a ciphertext from being replayed
under another suite. Each value comes from its own digest of `ss`, so the view tag says nothing
about the others.

The receiver's list. `suites = count || (suite_id || u16be(len(view_pk)) || view_pk)*`, in the
receiver's order of preference. A decoder skips an entry whose suite it does not know, so a
receiver can list a suite before every sender supports it. Each viewing key is generated
independently, and a receiver should list suites that rest on different hard problems. A receiver
may publish a 31-byte commitment to its list instead of the keys, and deliver the keys to its
senders privately; a sender pays only from keys that match the published commitment.

The sender reads the receiver's list at the latest state it can verify, and picks the first entry
whose suite it implements, has not denied, and whose key passes the suite's key checks. It draws
fresh randomness for every payment. After a break of the scheme that authorizes the list (e.g.
ECDSA, which a CRQC forges), the sender keeps using the list it trusted before forgery became
possible, and pauses payments to a receiver whose list changed in a way it cannot authenticate,
removals and reorderings included. A forged removal could otherwise push one receiver onto a suite
nobody else uses and single them out.

The envelope:

```text
envelope    = suite_id || ct || view_tag || sealed_note
sealed_note = ChaCha20-Poly1305(key = note_key, nonce = 12 zero bytes,
                                aad = suite_id || ct || view_tag || bind, plaintext = note)
```

`bind` is what the profile ties the note to, such as the stealth address or a shielded pool's note
commitment. A contract or circuit that has to commit to the envelope commits only to its hash and
never to its layout, so adding a suite changes no contract or circuit. This hash shows only that
the bytes are intact; it does not show that they decrypt to a usable note.

The scanner reads the suite id, skips the envelope if it holds no key for that suite or the
ciphertext has the wrong length, decapsulates with each key it holds for the suite (newest first),
compares the view tag, then applies the profile's match rule. A decapsulation never fails, so it
is never itself a match. A receiver keeps scanning with the keys of every suite it has ever listed.

Deny lists and canaries. A sender never encapsulates to a suite on its deny list. A wallet adds a
suite to it on a notice it trusts, or when the canaries of all `N` posters it trusts for that suite
have been claimed. The canary contract has `post(suite, publicKey, ciphertext, secretHash)` and
`claim(id, secret)`, which reverts unless `keccak256(secret)` equals the posted hash. A poster
erases the decapsulation key, the encapsulation randomness and the shared secret after posting.

When a suite breaks:

| What broke | Wallets |
|---|---|
| the KEM's mathematics, implementations still sound | deny the suite; keep scanning it, and treat payments under it as public |
| an implementation (chosen ciphertexts, timing, malformed input) | deny the suite; stop decapsulating with that implementation, keep the envelopes, scan them once a fixed implementation ships |
| unknown | as for an implementation, until the cause is known |

A receiver with a surviving suite listed needs no transaction. A receiver without one publishes a
new list, with an authorization that survives the break.

The ERC-5564 profile puts the list and the receiver's spending keys in one ERC-6538 entry under one
`schemeId`. It has two spending schemes: `0x01` pays the address of `stealth_pk = spending_pk +
H(ss)*G` as an externally owned account, and `0x02` pays a counterfactual smart account whose
initial signer is that address, which can rotate its validator to one that survives a break of
secp256k1. The tweak is `H(ss) = u256be(SHA3-256("pqsap/tweak/v1" || ss))`, refused, and never
reduced, when it is 0 or at least the group order. The announcement is ERC-5564's `announce`
unchanged, with `suite_id || ct` as `ephemeralPubKey` and the view tag, optionally followed by the
sealed note, as `metadata`.

The costs of agility:
- a visible suite id narrows the receivers a payment could be for to those who accept its suite,
  and makes a rare suite stand out. The ciphertext length shows the suite too. In our companion
  repository we measured a form with no id, the ciphertext padded to 1,568 bytes, and a scanner
  that tries each suite it lists (record `2026-12-23-hidden-suite.json`): an entry grows from
  1,414 bytes on average to 1,637, and a wallet listing X-Wing and ML-KEM-1024 scans an entry that
  is not its own in 773 microseconds, against 412 for today's form, both through a scanner that
  decapsulates on the encoded keys. The wallet's own scan, on viewing keys it prepared once, reads
  today's form in 149 microseconds. Of 20,000 payments none was missed or found under the wrong suite. However,
  the padded bytes still show the suite. X-Wing's ciphertext ends with an X25519 u-coordinate,
  whose top bit is always 0, and ML-KEM-1024's compressed values are not uniform bytes; two simple
  tests labeled 9,945 of 9,984 ML-KEM-1024 fields correctly and 151 of 10,016 X-Wing fields
  wrongly. Hiding the suite also needs ciphertexts that look alike as bytes, which neither
  suite's encoding gives
- a contract that commits only to the envelope's hash cannot hold a malicious payer to a usable
  note. A protocol that needs that, such as an escrow, still has to prove the encryption
- every suite is one more constant-time decapsulation for a wallet to get right

Note that both mandatory suites rest on Module-LWE, so neither hedges a quantum break of it. X-Wing
hedges a break of ML-KEM alone, since its X25519 half still holds against classical adversaries.
RFC 7696 calls two independent mandatory sets ideal; the draft does not have them yet.

## 7. What is proved about the candidate KEMs

A privacy protocol needs IND-CCA from every KEM it plugs in, since a scanner decapsulates every
announcement, the attacker's included. It also needs ANO-CCA: a stealth address registry hands an
adversary every candidate key, and a KEM that is IND-CCA but shows which key a ciphertext was made
for links every payment to its receiver without decrypting anything.

| KEM | IND-CCA | Anonymity |
|---|---|---|
| ML-KEM | claimed by FIPS 203 | round-3 Kyber is anonymous in the QROM (Maram and Xagawa, [ePrint 2022/1696](https://eprint.iacr.org/2022/1696)); FIPS 203 changed Kyber, so the result has to be carried over. As ERC-8441 reports, CRYPTREC's evaluation of ML-KEM (CRYPTREC-EX-3502-2025, Section 4) concludes that ML-KEM yields anonymity in the QROM when used with a symmetric scheme, under stated conditions (not read here) |
| X-Wing | in the ROM, if ML-KEM-768 is IND-CCA, or if X25519's strong Diffie-Hellman holds and ML-KEM-768 is C2PRI | in the classical ROM, if ML-KEM-768 is IND-CCA, weakly anonymous and WCPR-CCA (Bao and Pan, [ePrint 2026/396](https://eprint.iacr.org/2026/396), Corollary 1, which also proves WCPR-CCA for ML-KEM-768). X25519's ciphertext does not depend on the receiver's key, so X-Wing's anonymity rests on ML-KEM-768's alone: the hybrid gives no fallback for anonymity. The QROM is open |
| salted FrodoKEM-640-AES | claimed by its specification; machine-checked in the classical random oracle model from decision LWE and its correctness error, as for anonymity | machine-checked in the classical random oracle model over an abstract encryption, from its IND-CPA, pseudorandom ciphertexts, correctness error and spread (`SaltedFO.saltedFO_ano_bound`), and for FrodoKEM's encryption the first two from decision LWE and the spread proved, with the matrix `A` uniform where FrodoKEM expands it from a seed; the correctness error is cited, and the QROM is not shown here. Round-3 FrodoKEM is anonymous (Grubbs, Maram and Paterson, ePrint 2021/708) |
| HQC | claimed by its specification; NIST selected HQC in 2025 | no result checked here |
| Classic McEliece | claimed by its specification | no unconditional anonymity proof, so it is not a candidate |

A hybrid that sends both ciphertexts side by side is anonymous only if each half is, since either
ciphertext can point to the receiver. Thus ML-KEM-768 with FrodoKEM-640 would hedge
confidentiality against a break of structured lattices, but its receiver stays hidden only while
both halves stay anonymous.

What is machine-checked. In our companion repository we check parts of this in Lean 4 (version
4.36.0), on the cryptography library VCVio (at `0ac1b41`), in the standard model or the classical
random oracle model as each item says. The record lists 62 named terms of these proofs, of which
51 are proved, 9 assumed and 2 defined, and none of their 1,128 declarations rests on an axiom
beyond Lean's three standard ones, so none uses `sorry` (record `2026-12-23-lean-spec-check.json`,
at `e49eff1`):
- X-Wing's IND-CCA from either half: from ML-KEM-768's IND-CCA alone, or from X25519's strong
  Diffie-Hellman and ML-KEM-768's C2PRI, with the combiner a random oracle
- key-revealing ANO-CCA from IND-CCA and anonymity from the ciphertext alone, for any KEM
- X-Wing's ANO-CCA by two routes: from its IND-CCA and ML-KEM-768's anonymity with the challenge
  ciphertext also decapsulated under both keys, which is bounded by ML-KEM-768's IND-CCA, its
  ANO-CCA and its rejection pseudorandomness, the last assumed and proved on paper by Bao and Pan;
  or from its IND-CCA, ML-KEM-768's weak anonymity with a plaintext-checking oracle (wANO-PCA)
  and a decapsulation-collision term, which is bounded for ML-KEM by the collision resistance of
  its shared-secret derivation and of its hash of the encapsulation key. wANO-PCA and the
  collision resistance are assumed
- ML-KEM's decryption failures: the route from ML-KEM-768's IND-CCA to X-Wing's IND-CCA, and the
  first route to its ANO-CCA, also hold when the first half fails to decapsulate with probability
  `delta`, which is added once to the IND-CCA bound and twice to the ANO-CCA bound. The IND-CCA
  bound holds whatever the second half is. The ANO-CCA bound needs the second half's ciphertext
  to be independent of the receiver's key, as X25519's is; without that it is false, since a
  second ciphertext that contains its public key links the payment whatever the first half is
- X-Wing as specified, i.e. draft-06 over FIPS 203's ML-KEM-768 and X25519 on bytes as RFC 7748
  writes it, is the hybrid of the previous item with those two halves on every input of the right
  lengths, with SHA3-256 as the combiner and SHAKE256 expanding the 32-byte seed into both halves'
  key-generation coins. With SHA3-256 a random oracle, its IND-CCA and ANO-CCA rest on
  ML-KEM-768's IND-CCA and its anonymity with the challenge ciphertext decapsulated under both
  keys (both cited), ML-KEM-768's correctness error, SHAKE256 as a pseudorandom generator (a named
  term) and the guessing terms. Its correctness bound is the two halves' errors plus SHAKE256's
  advantage against a check of one encapsulation, since ML-KEM-768's error is taken over uniform
  coins and X-Wing derives them from the seed. ML-KEM-1024's specification is a suite the same
  way, with its IND-CCA and ANO-CCA cited
- the constant-time programs of Section 9, as KEMs with uniform coins: the ML-KEM-512, -768 and
  -1024 and X-Wing programs have IND-CCA advantages within `2 eps_dom` of their specifications',
  ANO-CCA advantages within `4 eps_dom` and correctness errors within `eps_dom`, where `eps_dom` is
  the probability that key generation gives a matrix seed for which some entry needs more than
  1,029 SHAKE128 blocks. The factor 2 comes from the advantage being a bias,
  `2 |Pr[win] - 1/2|`, and cannot be removed in general. Thus ML-KEM-1024's programs form a suite
  whose terms are the specification's plus these, and the hybrid of ML-KEM-768's programs with
  X25519 on bytes, with the combiner a random oracle and independent coins for its halves, is
  bounded the same way
- unlinkability of one stealth payment to its receiver, from the suite's IND-CCA and ANO-CCA,
  with the derivations a random oracle and the tweak acting transitively on spending keys: in the
  standard model for suites such as ML-KEM-1024's, and for X-Wing's suite with its combiner also a
  random oracle. For `n` payments to one of two receivers, a hybrid over the payments gives `n`
  times the one-payment bound, each term counting the adversary's derivation queries plus `n - 1`
  for the payments the reduction computes. The proofs never use the suite's correctness, so they
  carry over to suites with a correctness error, and they are applied to X-Wing's and
  ML-KEM-1024's specifications and to ML-KEM-1024's programs as suites
- unlinkability of one payment against an adversary who may also ask, for either receiver and any
  announcement, whether that receiver's scan accepts it, which models a scanning server or anyone
  who sees which announcements a wallet acts on. Every scan is allowed before the challenge, and
  scans of the challenge ciphertext are refused after it, since a receiver acting on the payment
  itself shows that it is the receiver, and that is outside the model. The bound is the
  one-payment bound with the scan queries added to the guessing term, in the standard model and
  for X-Wing's suite in the random oracle model
- unlinkability of `n` payments on a pairwise channel: a sender and a receiver who already share a
  uniform key derive each payment's secret from it with a pseudorandom function (PRF), at a label
  and counter used once, in place of a KEM ciphertext; how the key is established is outside the
  theorem. The adversary sees both spending keys and each payment's view tag and stealth key, and
  with the same condition on the tweak its advantage is at most two PRF advantages for the whole
  channel plus `(2 n Q + n (n - 1))/|SS|` for `Q` derivation queries, with no KEM term.
  Separately, with SHA-256 a random oracle, SHA-256 keyed by a uniform key is a PRF with advantage
  at most `qH/|K|` against a distinguisher that makes `qH` queries to it
- the same channel with its key derived from an opening payment: the opening is a payment under a
  suite whose KEM is taken in the standard model, and one random oracle on its shared secret gives
  the opening's tweak and view tag and the channel key. The adversary sees the opening, then the
  `n` payments on the channel. Its advantage is at most the KEM's IND-CCA for each receiver and
  its ANO-CCA once, `2 q_O/|SS_kem|` for `q_O` queries to the opening's oracle, and the channel's
  two PRF advantages and `(2 n Q + n (n - 1))/|SS|`; the KEM terms appear once, whatever `n` is.
  The model keeps the opening's and the channel's derivations as two random oracles, where the
  drafts use one hash under the same labels
- on a list of suites, every payment under any deny list is found under the spending scheme
  chosen, and its key and note open
- salted FrodoKEM's IND-CCA in the classical random oracle model, from its encryption's IND-CPA,
  expected correctness error `delta` and spread `gamma`: at most
  `2 * (delta * (qG1 + 1 + qG2 + qD1 + qD2) + gamma * (qD1 + qD2)) + 2 * (IND-CPA + (qG1 + qG2) / |Msg| + (qH1 + qD1 + qH2 + qD2) / |Seed|)`
  for `qG`, `qH` and `qD` queries to its two oracles and decapsulation before and after the
  challenge (`SaltedFO.saltedFO_indcca`)
- salted FrodoKEM's ciphertext-only anonymity in the classical random oracle model, from the same
  and its encryption's pseudorandom ciphertexts: at most
  `2 * (delta * (qG + 1 + qD) + gamma * qD) + 2 * (delta * (qG + qD) + gamma * qD) + 2 * (qG / |Msg| + qH / |Seed|)`
  plus, for each bit, an IND-CPA and a pseudorandom-ciphertext advantage of named reductions,
  each decapsulation query counted once more for each oracle (`SaltedFO.saltedFO_wano`); and its
  key-revealing anonymity with every term bounded (`SaltedFO.saltedFO_ano_bound`). IND-CPA
  follows from pseudorandom ciphertexts (`SaltedFO.cpa_le_prct`)
- salted FrodoKEM's encryption over matrices mod `q`, with the matrix `A` uniform and the errors
  drawn by its sampler: the advantage against its pseudorandom ciphertexts is at most three
  decision-LWE advantages, its IND-CPA advantage at most four, and its spread `gamma` at most the
  error distribution's largest probability to the power `mbar * n`. Thus salted FrodoKEM's
  IND-CCA and key-revealing anonymity rest on decision LWE, its correctness error `delta` and the
  query terms. Counted outside Lean, the largest probabilities are 9288/65536, 11278/65536 and
  18286/65536 for FrodoKEM-640, -976 and -1344, so `gamma` is below 2^-14,432, 2^-19,822 and
  2^-19,800

What is assumed or open:
- ML-KEM's own IND-CCA and ANO-CCA are cited and not proved. ML-KEM's correctness error is a
  hypothesis: FIPS 203 (Table 1) lists decryption failure rates of 2^-164.8 for ML-KEM-768 and
  2^-174.8 for ML-KEM-1024, and that these bound the error in the model is not proved. The route
  through X25519's strong Diffie-Hellman still assumes a perfectly correct ML-KEM-768
- the QROM is not modeled, so "X-Wing's post-quantum security is machine-checked" would be wrong;
  "machine-checked from ML-KEM-768's IND-CCA in the classical random oracle model" is accurate
- in the route through X25519's strong Diffie-Hellman, X25519 is modeled as a group with a
  generator, and the curve and its encodings are not modeled. Raw X25519 is not IND-CCA:
  decapsulating `2*c` returns `2*ss` for a challenge `c`. The specification's suites use X25519 on
  bytes as RFC 7748 writes it and rely only on its ciphertext being independent of the receiver's
  key; its correctness on bytes is a hypothesis and is not proved
- SHAKE256 as a pseudorandom generator is a named term and is assumed. `eps_dom` is a named term
  too: FIPS 203 (Appendix B) bounds the probability that one entry needs more than 5 blocks by
  2^-261, and that value is cited and not proved
- X-Wing's programs as one suite, with the seed's expansion, are not proved; the bound for the
  hybrid of ML-KEM-768's programs takes independent coins for its halves
- unlinkability against an adversary who sees the scans is proved for one payment; over `n`
  payments it is open
- for the pairwise channel, the game in which the adversary also queries the hash, the opening's
  KEM with its combiner as a random oracle (X-Wing's case), the opening's and the channel's
  derivations as one oracle, and the deployed tweak range `[1, N - 1]`, which would add at most
  `n/(N - 1)`, are not proved
- for salted FrodoKEM, decision LWE and the correctness error `delta` are assumed; its
  specification reports decryption failure probabilities of 2^-138.7, 2^-199.6 and 2^-252.5 for
  FrodoKEM-640, -976 and -1344. The model takes the matrix `A` uniform where FrodoKEM expands it
  from a seed, works over integers mod `q` with the byte encodings left out, uses one random
  oracle for both SHAKE calls, takes the coins directly and lets the public key stand in for its
  hash. The transform's own correctness is not stated

## 8. Sizes and costs

We measured KEM speed with liboqs 0.16.0's `speed_kem`, and with OpenSSL for X25519 and secp256k1
ECDH, on one core of a shared 2.10 GHz Xeon, so the numbers only give a scale and do not benchmark
any deployed code. Note that liboqs ships only HQC's reference implementation, so HQC's times are
upper bounds.

An entry is what a scanner downloads per payment: the KEM ciphertext, a 1-byte view tag and an
80-byte sealed note, counted without the 1-byte suite id. Scanning costs one decapsulation per
entry and key held, so at 10^6 entries a day the scan time in microseconds per entry equals the
receiver's core-seconds per day. A blob carries 126,945 bytes of entries (31 bytes in each of
4,095 field elements, one kept for a header).

A hybrid's level is the lower of its post-quantum halves' levels, as in the record; X-Wing's
X25519 half has none, so its row gives ML-KEM-768's. Hybrid rows add a 3.7 microsecond stand-in
for the combiner to the measured parts (records `2026-11-26-bench-kems.json`, at `8ae98b7`, and
`2026-11-30-kem-privacy-costs.json`, at `40a0570`).

| KEM | Level | Public key, bytes | Ciphertext, bytes | Scan, microseconds per entry | Entries per blob |
|---|---|---:|---:|---:|---:|
| X25519 | classical | 32 | 32 | 38.6 | 1,123 |
| secp256k1 ECDH | classical | 33 | 33 | 626.6 | 1,113 |
| ML-KEM-512 | 1 | 800 | 768 | 8.1 | 149 |
| ML-KEM-768 | 3 | 1,184 | 1,088 | 12.6 | 108 |
| ML-KEM-1024 | 5 | 1,568 | 1,568 | 17.6 | 76 |
| X-Wing | 3 | 1,216 | 1,120 | 54.9 | 105 |
| ML-KEM-768 + HQC-1 | 1 | 3,425 | 5,521 | 4,843.6 | 22 |
| ML-KEM-768 + FrodoKEM-640-AES | 1 | 10,800 | 10,840 | 439.3 | 11 |
| NTRU-HPS-2048-677 | 3 | 930 | 930 | 15.6 | 125 |
| sntrup761 | 2 | 1,158 | 1,039 | 213.5 | 113 |
| BIKE-L1 | 1 | 1,541 | 1,573 | 416.5 | 76 |
| HQC-1 | 1 | 2,241 | 4,433 | 4,827.3 | 28 |
| HQC-5 | 5 | 7,237 | 14,421 | 34,218.9 | 8 |
| FrodoKEM-640-AES | 1 | 9,616 | 9,752 | 423.0 | 12 |
| FrodoKEM-1344-AES | 5 | 21,520 | 21,696 | 1,429.0 | 5 |

Classic McEliece was measured but is left out: it has no unconditional anonymity proof.

Other costs:
- an X-Wing entry is 1,201 bytes. As calldata it costs at least 76,864 gas under the floor of 64
  gas per byte proposed in [EIP-7976](https://eips.ethereum.org/EIPS/eip-7976); in a blob it is
  about 1,248 blob gas, 1/105 of a blob's 131,072, priced in a separate market
- a collector who copies every ciphertext as it appears stores about 0.4 TiB a year at 10^6 X-Wing
  entries a day, and 7.2 TiB for FrodoKEM-1344
- registering an ERC-6538 entry that lists X-Wing then ML-KEM-1024 (2,825 bytes) cost 9,996,708
  gas, and an entry holding the 31-byte commitment instead cost 129,593 gas, on a local chain with
  the state gas proposed in [EIP-8037](https://eips.ethereum.org/EIPS/eip-8037), which mainnet
  does not have (record `2026-12-16-erc-behaviour-tests.json`, at `c3eeb13`). Gas varies by up to
  about 200 between runs, with the zero bytes of random keys
- with a 52-byte note, the draft's envelopes are 1,190 bytes under X-Wing and 1,638 under
  ML-KEM-1024

## 9. Implementations and what is verified

A wallet needs more than a correct KEM: key generation from a seed, so that keys can be recovered,
and a way to fix the encapsulation randomness, for test vectors. It also needs constant time on
every platform it ships on, including WebAssembly in a browser, where no engine promises constant
time. As of December 2026:

| Implementation | KEMs | What is verified | Fit for a wallet |
|---|---|---|---|
| [mlkem-native](https://github.com/pq-code-package/mlkem-native), in AWS-LC | ML-KEM | per its README, C memory and type safety proved with CBMC, AArch64 and x86_64 assembly proved correct and constant time in HOL Light; AWS-LC takes it "without changing it" ([AWS](https://aws.amazon.com/blogs/security/make-post-quantum-cryptography-updates-routine-with-aws-lc/)), and AWS-LC's FIPS 140-3 certificate [#5595](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/5595) includes ML-KEM. Not re-run | AWS-LC's Rust bindings take neither a seed nor fixed randomness |
| Go standard library | ML-KEM; X-Wing only inside HPKE | FIPS 140-3 certificate [#5581](https://csrc.nist.gov/projects/cryptographic-module-validation-program/certificate/5581); no proofs checked | fixes randomness only in a testing package; HPKE keeps the KEM's shared secret to itself |
| BoringSSL | ML-KEM, X-Wing | no proofs checked | its README says "We don't recommend that third parties depend upon it" |
| [libcrux](https://github.com/cryspen/libcrux) | ML-KEM, X-Wing | claims its portable and AVX2 ML-KEM is "formally verified using hax and F*", but its [status table](https://github.com/cryspen/libcrux/blob/24330863b3d1d4179e4bcea8cef6bf6fa313057e/libcrux-ml-kem/proofs/verification_status.md) lists none of the 21 IND-CPA functions and none of the 5 sampling functions as proved, and its CI checks the proofs with every SMT query admitted. Re-run in full at `2433086` (the commit libcrux-ml-kem 0.0.12 was published from): 101 of 142 extracted modules verify, 10 are admitted by the Makefile, 31 fail (record `2026-12-03-libcrux-mlkem-fstar.json`) | takes a seed and fixed randomness; its X-Wing (draft-06) is marked pre-verification |
| SymCrypt's Rust ML-KEM | ML-KEM | Lean proofs that every public function computes SymCrypt's transcription of FIPS 203; it verifies "functional correctness but not leakage resistance" ([README-VERIFIEDCRYPTO](https://github.com/microsoft/SymCrypt/blob/c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be/README-VERIFIEDCRYPTO.md)). Re-run from empty with no `sorry` in the public theorems (record `2026-12-03-symcrypt-mlkem-lean.json`) | the proofs are on a branch; the Rust ML-KEM in release v103.13.0 is different code |
| [Jazzline](https://doi.org/10.5281/zenodo.16604164) (CCS 2025) | X-Wing, ML-KEM | "the first formally verified implementation" of X-Wing, in Jasmin for x86-64 with AVX2; EasyCrypt correctness proofs and CryptoLine models. The EasyCrypt theories its correctness proof loads leave 59 Keccak lemmas unproved and take the correctness of some SHA-3 calls as axioms, and no public EasyCrypt version runs its three correctness theorems; CryptoLine verifies all 12 shipped models (records `2026-12-03-jazzline-xwing.json` to `-4`) | keys from a seed and fixed randomness; no license for its X-Wing, ML-KEM and Keccak code; one platform |
| [noble-post-quantum](https://github.com/paulmillr/noble-post-quantum) | ML-KEM, X-Wing | it "has not been independently audited yet" and "does not claim constant-time execution" | seed and fixed randomness, in JavaScript, where browser wallets run |
| [liboqs](https://github.com/open-quantum-safe/liboqs) 0.16.0 | FrodoKEM, HQC, many others | none claimed | "WE DO NOT CURRENTLY RECOMMEND RELYING ON THIS LIBRARY IN A PRODUCTION ENVIRONMENT" |
| `kem-ct`, in the companion repository | ML-KEM-768, ML-KEM-1024, X-Wing | below | runs the companion wallet's suites `0x01` and `0x03`; not reviewed outside the repository |

`kem-ct` is Rust printed by a Lean program from constant-time programs written in Lean, in a small
language whose leakage Lean models: every branch condition, loop bound, memory index, operand of a
variable-time operation (division and remainder) and published value goes into a trace. With core
Lean only (no Mathlib), on Lean's three standard axioms:
- a checker for that language is proved sound: if it accepts a program, two runs from states that
  agree on the public inputs give the same trace. Lean's kernel runs the checker on each program,
  for ten KEM families: ML-KEM, X25519 and X-Wing, NTRU, sntrup761, Kopis and Xiphos, CSIDH,
  FrodoKEM, HQC, Classic McEliece and BIKE. Each family also has an executable specification
  written from its standard, and both are run on test vectors
- encapsulation's trace is the same for any two receivers' public keys, so a sender's timing does
  not say whom it pays. For ML-KEM and X-Wing this holds unless a bit that the matrix sampler
  publishes is set, with probability 2^-261.24 per matrix entry. FrodoKEM-AES encapsulation does
  depend on the receiver's key
- the ML-KEM-512, -768 and -1024 and X-Wing programs compute their specifications: key
  generation, encapsulation and decapsulation return the specification's bytes on every input
  where each matrix entry samples within 1,029 SHAKE128 blocks (`mlkem_refines`, `xwing_refines`).
  An entry needs more than 1,029 blocks with probability 2^-275,393.57
  (record `2026-12-11-kem-loop-bounds-2.json`, at `e478505`)
- the FrodoKEM-640, -976 and -1344 programs with SHAKE, salted and ephemeral, compute their
  specification on every input of the right lengths, with no further condition on the inputs
  (`frodo_refines`). The parameter sets with AES are not covered
- ML-KEM's input-check programs, after the caller's checks on the lengths, return what FIPS
  203's checks return on every input: the modulus check on the encapsulation key (Section 7.2)
  and the hash check on the decapsulation key (Section 7.3) (`mlkem_inputChecks`)

The full run has 1,853 theorems, none depending on `sorry`; 176 of them are constant-time
theorems. Of the 1,853, 15 lemmas proved with `bv_decide` and 13 theorems built on them also rest
on an axiom that `bv_decide` adds for its compiled proof checker; none of the results above does
(record `2026-12-23-kem-ct-families.json`, at `e49eff1`). Not proved: the correctness of the other
families and of FrodoKEM with AES, and the printers to C and Rust.

Thus the Rust is tested: against the Lean interpreter on 49 cases (encapsulation on a prepared key
and X-Wing's combiner among them), NIST's ACVP vectors (80 per parameter set), the X-Wing draft's
three vectors, 1,000 random rounds per KEM against libcrux, and valgrind's memcheck with the
secrets and the receiver's key marked undefined, which reports nothing while two control functions
are reported (record `2026-12-23-kem-ct-rust.json`, at `12df313`). In
a differential test of 1,000 cases per KEM it gave the same bytes as BoringSSL, Go (ML-KEM only)
and noble-post-quantum, and in process as SymCrypt (ML-KEM-1024 only) and libcrux for ML-KEM and as
Jazzline's code and libcrux for X-Wing (record `2026-12-16-kem-differential.json`, at `c3eeb13`,
again at `a2b30ea`, record `2026-12-16-kem-differential-2.json`, at `24934bc`, record
`2026-12-22-kem-differential.json`, and at `e49eff1`, record `2026-12-23-kem-differential.json`,
where it also gave the same bytes decapsulating on prepared keys). Each operation takes 2.3 to
7.5 times libcrux's time, by medians on a 4-core 2.10 GHz Xeon (record
`2026-12-23-kem-ct-rust.json`). A receiver that scans can prepare its key once: X-Wing's
decapsulation then takes 1.37 million instructions instead of 5.89 million (record
`2026-12-23-kem-ct-profile.json`).

Thus ML-KEM nearly meets the bar: SymCrypt's proved code has the interface a wallet needs but is
not in a release. X-Wing does not: its one verified implementation runs on one platform, carries no
license and leaves its hashing partly unproved. No KEM off structured lattices has a production
implementation. `kem-ct` has its timing proved in its own language and, for ML-KEM and X-Wing, its
function proved for the Lean programs; the step from those programs to Rust and machine code is
tested only.

## 10. Dry runs of a KEM swap

Three runs in our companion repository test the process of Section 3 on a local chain. The chain
runs the Ethereum execution specification behind JSON-RPC, at a fork with
[EIP-8141](https://eips.ethereum.org/EIPS/eip-8141) frame transactions, mines one block per
transaction, has no mempool, and charges the state gas of EIP-8037, so its gas differs from
mainnet's. The ERC-5564 announcer, an ERC-6538 registry and a canary contract are deployed, none
with an owner or admin function. The wallet implements the draft's envelope and suite lists, with
X-Wing and ML-KEM-1024. Each run plays the attacker itself.

### 10.1 One receiver, from prepare to retire

Alice lists X-Wing then ML-KEM-1024 in her registry entry; in Railgun her wallet lists a hybrid of
Railgun's ECDH with ML-KEM-768, then one with FrodoKEM-640. Registering both suites took one frame
transaction of 10,178,678 gas, most of it state gas for the 2,825-byte entry. Bob pays her under
X-Wing and in Railgun under the first hybrid; both payments are found and spent. Then X-Wing's
canary is claimed.

| Step | What happened |
|---|---|
| detect | every watching wallet saw the claim from the chain alone |
| decide | each wallet put X-Wing on its own deny list; no transaction, and no contract has an admin key |
| switch | the next payment used ML-KEM-1024 and was found, with no transaction from Alice and no contract change; in Railgun, with the first hybrid denied too, the post-quantum half moved to FrodoKEM-640 with the same circuit and contracts |
| migrate | one frame transaction of 935,239 gas verified Alice's old account key, rotated it and replaced the registry entry; a forged `registerKeysOnBehalf` signed by the rotated-out key was refused |
| retire | no X-Wing announcement after the claim; the old X-Wing payment is still found and marked public; no payment lost |

All 19 checks passed in 52 seconds (record `2026-12-01-e2e.json`, at `4decb07`), and passed again
at `c3eeb13`, with the wallet on `kem-ct` (record `2026-12-16-e2e.json`), and at `a2b30ea`, after
the WOTS+ validator was added (record `2026-12-16-e2e-2.json`), and at `b69026e`, `4a307a8` and
`4e71682`, listing the bytes it sends under its delivery profiles (records `2026-12-17-e2e.json`,
`2026-12-21-e2e.json` and `2026-12-23-e2e.json`). The run does not show a real break, how long
any step takes in practice, or more than one receiver.

### 10.2 Railgun, with the post-quantum ciphertext in the memo

Railgun's transaction has a variable `memo` whose hash its contract binds into the proof's public
input. The run keeps Railgun's ECDH ciphertext in the note and carries `suite_id ||
kem_ciphertext` in the memo, with suite ids `0xf1` (ML-KEM-768 hybrid) and `0xf2` (salted
FrodoKEM-640 hybrid) from the experimental range. Railgun's contracts carry no license
(`UNLICENSED`), so the run fetches them at commit `36bcf5e` and deploys them unchanged, and never
copies them.

| Per output, against the same spend today | ML-KEM-768 hybrid | FrodoKEM-640 hybrid |
|---|---:|---:|
| envelope in the memo, bytes | 1,089 | 9,753 |
| added calldata, bytes | 1,120 | 9,760 |
| added gas, local chain | 30,271 | 269,482 |
| added gas, Hardhat at the Osaka fork | 30,252 | 269,440 |
| scanning a note addressed to you, ms, local chain (mean of 50; today 0.53) | 0.98 | 2.05 |

Today's transfer, one input and two outputs, costs 1,069,469 gas on Hardhat. Proving takes about a
second with or without the envelope. All 30 checks pass on both chains (records
`2026-12-01-railgun-scenarios-devnode-2.json` and `2026-12-01-railgun-scenarios-hardhat-2.json`, at
`9a8836a`, and again at `b69026e` and `4a307a8`, `2026-12-17-railgun-scenarios-*.json` and
`2026-12-21-railgun-scenarios-*.json`, which also list the bytes each transfer sent):
- the transfer was proved with Railgun's circuit and mined by its contract, both unchanged. The
  receiver found it, a wallet that knows only today's scheme skipped it without an error, and a
  bystander did not find it
- a relayer that flipped one byte of the KEM ciphertext, relabeled the suite id or stripped the
  envelope made the proof fail
- an attacker holding a decrypted note (value, randomness, token, note public key) but not the
  spending key could not produce an accepted proof, so a KEM break costs privacy only

The run has two limits. A shield to another user has no room for a post-quantum ciphertext (the
shield's ciphertext is fixed at `(bytes32[3] encryptedBundle, bytes32 shieldKey)`), so it needs a
contract change. An address carrying the suite list's keys is 17,420 characters against the 127
that Railgun's engine accepts. A 31-byte commitment to the list, with the list delivered off
chain, keeps the address at 177 characters, which still needs a new address version. The run does
not touch Railgun's other quantum exposure, its Groth16 proofs over BN254 and its BabyJubJub keys.

### 10.3 100 receivers leave a broken suite

This run is a program in a fork of Kohaku's `kohaku-rs`
([branch `experiment/kem-swap-drill`](https://github.com/4w44h9jckz-boop/kohaku-rs/tree/experiment/kem-swap-drill/crates/kem-swap-drill)),
which uses the companion wallet as a pinned dependency. 100 receivers register: 90 list an
experimental suite `0xf3` (a Diffie-Hellman KEM over secp256k1) then X-Wing, and 10 list only
`0xf3`. Three posters each post a canary for `0xf3`, and four senders pay all 100 receivers under
it. The break is modeled as a decapsulation oracle for `0xf3` keys only, and the attacker claims
all three canaries.

| Measure | Result |
|---|---|
| blocks from the last canary claim to every sender's deny | 0 |
| blocks from it to the first X-Wing payment | 1 |
| senders denying after the first, second and third claim | 0, 0, 4 |
| receiver transactions in the switch, 90 prepared | 0 |
| receiver transactions in the switch, 10 unprepared | 1 each, payable only after it |
| the same move from a fixed scheme | 100 transactions, none payable before its own |
| payments under the broken suite after the deny | 0 |
| payments the attacker reads | the 100 made before the deny, each linked to its receiver; none of the 100 under X-Wing |
| lines to add the experimental suite: wallet, contracts, circuits | 126, 0, 0 |
| lines to add a suite to the Lean specification | 19 |

All 17 checks pass (record `2026-12-03-kem-swap-drill.json`, at the fork's `4ad502e`), and again at
the fork's `f681525` and `937ed24`, where an 18th check finds no difference from the first record
outside gas, time and code hashes, and each record lists every announcement and registry entry under
the drill's delivery profile (records `2026-12-17-kem-swap-drill.json` and
`2026-12-21-kem-swap-drill.json`). In each run the contracts' code hashes after the switch were
those at deployment. Note that "0 blocks" holds by
construction, since a deny is each wallet's own decision; in practice the time is how often
wallets read the canary contract. The run does not show a break of a deployed KEM, or the privacy
cost of the switch: the 10 unprepared receivers, and anyone left on a rarely used suite, stand
out.

A second run sweeps that time (record `2026-12-16-kem-swap-drill-sweep.json`, at the fork's
`bf04163`, every check passing in 15 settings). It takes two parameters: the blocks between the
last claim and the backup suite shipping to the 4 senders and the 10 unprepared receivers, and
the blocks between a sender's canary reads, the four senders' reads spread over each interval.
With no delay and a read every block it reproduces the first run's checks, metrics and block
counts. Senders pay one receiver per block until every receiver has been paid under X-Wing.

| Read every | Ship delay | Payments after the last claim under the broken suite | Last receiver paid under X-Wing, blocks after the claim |
|---|---|---|---|
| 1 block | 0 / 10 / 100 | 0 of 100 in each | 110 / 120 / 210 |
| 10 blocks | 0 / 10 / 100 | 3 of 103 in each | 113 / 120 / 210 |
| 100 blocks | 0 / 10 / 100 | 53 of 153 in each | 163 / 163 / 210 |

These follow the wallet's rule: a read denies the broken suite, and a wallet with no other suite
refuses to pay. Thus the read interval sets how many payments go under the broken suite, and a
late backup only delays the switch: with the backup 100 blocks late and a read every block, 90
attempts to prepared receivers were refused. A wallet that instead keeps paying until its backup
ships made 10 and 100 such payments with the backup 10 and 100 blocks late and a read every
block, and 153 with the backup 100 blocks late and a read every 100 blocks. The attacker read
every payment under the broken suite and none under X-Wing in every setting. The counts hold at
one payment per block, with four senders and one delay for every wallet.

### 10.4 Other scenarios

The companion wallet also runs eight scenarios (record `2026-11-30-wallet-scenarios-5.json`, at
`ced7eea`, before the wallet moved to `kem-ct`):
1. a payment under X-Wing, scanned and spent; paying, a transfer plus the announcement, cost
   255,862 gas
2. deny X-Wing and fall back to ML-KEM-1024, with no change to the receiver's entry; with both
   suites denied the sender refuses to pay
3. a new suite: adding ML-KEM-1024 took one new 74-line file and one line in the suite list
4. a relabeled envelope is not found; with the suite binding removed, as a control, it is
5. a canary claim puts X-Wing on every watching wallet's deny list from the chain alone
6. a stealth frame account (spending scheme `0x02`) is deployed, verifies its stealth key,
   rotates its signing key and writes a new registry entry in one frame transaction; forged
   `registerKeysOnBehalf` calls signed by the rotated-out key and by an unrelated key revert
7. a canary checked in the account's own validation refuses its ECDSA-signed transaction once the
   secp256k1 canary is claimed (the public mempool would reject such a check, so it fits only a
   private mempool)
8. payments with no public-key encryption at all, from a seed Alice and Bob shared once: payment
   `i` goes to Alice's spending key tweaked by `PRF(k_AB, "tweak", i)`, found by a 20-address
   gap-limit scan, with nothing announced

All eight pass again at `c3eeb13`, on `kem-ct`, with the same 255,862 gas for scenario 1 (record
`2026-12-16-wallet-scenarios.json`), at `a2b30ea` (record `2026-12-16-wallet-scenarios-2.json`),
at `b69026e` (record `2026-12-17-wallet-scenarios.json`), at `4a307a8` (record
`2026-12-21-wallet-scenarios.json`) and at `4e71682` (record `2026-12-23-wallet-scenarios.json`).
Scenario 1's payment took 255,886, 255,862, 255,922 and 255,838 gas in those four runs, since its
gas moves by a few tens with the zero bytes of the run's random keys.

## 11. Day 0 for a KEM

Before a break, the prepare step means, beyond the envelope:
- every receiver lists a second suite, so that a break of one needs no registration on day 0,
  provided the backup survives that break
- verified implementations of every listed suite are already shipped, with test vectors
- where two parties already have contact, a pairwise pre-shared key mixed into the key derivation
  keeps their payments' content secret even if every listed KEM breaks, as long as the pre-shared
  key, the KDF and the AEAD hold. The receiver stays hidden only while the KEM stays anonymous
- senders cache receivers' entries, since a CRQC also forges the EIP-712 ECDSA signatures that
  `registerKeysOnBehalf` accepts

On day 0 itself, the swap goes in this order (times are approximate):

| When | Who | What | Chain change |
|---|---|---|---|
| hour 0 | wallets | stop encapsulating to the broken suite. If the mathematics broke, keep decapsulating it but treat whatever arrives as public. If an implementation leaks, or the cause is unknown, stop decapsulating it and keep what arrives unopened until a fixed implementation ships | no |
| hours | receivers without a registered backup | register keys under a surviving suite, on every chain they receive on, with an authorization that survives the break | one transaction per chain |
| hours to days | senders | re-read receivers' entries under the cached-entry rule, and refuse the suite | no |
| days | senders, receivers | re-deliver the opening (the note's secrets, or the stealth address tweak) of each unopened payment under a surviving suite, where the protocol can check it against the commitment or address; otherwise wait for a safe decoder, or refund | no, where the protocol can check a re-delivered opening |
| weeks to months | protocols that fix the KEM layout in a contract or prove the encryption in a circuit | upgrade the contract, or build a new circuit and its setup | yes |

A rushed swap moves everyone at once to a suite few receivers have registered, and those left on the
broken suite are exposed and easy to spot. A hybrid from the start avoids that: when one half
breaks, the other still keeps every ciphertext's content secret, so the migration can be planned.
The receiver also stays hidden as long as the broken half's ciphertext does not point to it, which
an X25519 ephemeral key never does.

If every trusted post-quantum KEM breaks, or no public-key encryption is left, hash-based
signatures may still survive, so funds and upgrades can still be authorized. Key agreement does
not survive that way: from a hash function alone, as in Merkle's puzzles, the honest parties get a
quadratic advantage at most ([Barak and Mahmoody](https://arxiv.org/abs/0801.3669)). First contact
then moves to symmetric keys exchanged once in person, as in scenario 8 of Section 10.4.

## 12. Storage

Nobody has a good answer yet. A swap protects only payments made after it, so the hedge for the
past is to keep ciphertexts out of centralized and permanent storage, leaving less to harvest for
whoever starts collecting after the fact. No storage choice helps against a collector who copies
every ciphertext as it appears.

Unlike commitments, nullifiers and proofs, which move the state forward, a ciphertext is there for
data availability, and only its receiver needs it. On Ethereum it sits in event logs, which full
nodes keep until they prune history ([EIP-4444](https://eips.ethereum.org/EIPS/eip-4444)) and
archives keep forever.

| Where | Kept for | Who can harvest it | Who can withhold it | Cost |
|---|---|---|---|---|
| blobs ([EIP-4844](https://eips.ethereum.org/EIPS/eip-4844)) | "around 18 days", by the network | anyone who archives it within the window | nobody within the window, the archiver after it | a share of 131,072 blob gas, in its own fee market |
| an L2 or a data-availability layer | the layer's policy | whoever reads the layer | the layer's operators | the layer's trust assumption |
| a mailbox or indexer service | the operator's policy | the operator, and whoever it lets read | the operator | trust in one operator, who also sees who fetches what |
| a mailbox or scanner in a trusted execution environment | the enclave's policy, but the host can keep sealed copies | whoever breaks the enclave or records what is sent to it | the operator | trust in the hardware vendor, whose attestation is classical today |
| out of band (an invoice, pairwise tags) | until delivered, unless the transport keeps copies | the transport | the transport | delivery can fail |

The trade-offs:
- leaving permanent storage moves a duty to the receiver. Today a wallet recovers from its seed by
  rescanning the chain; with expiring or delivered ciphertexts it has to back up what it received
- a mailbox or indexer trades permanent storage for centralized storage, and seeing who fetches
  which ciphertext may reveal the receiver even if the KEM holds
- out of band, a lost ciphertext is a lost payment, unless the sender can reclaim an unclaimed
  note after a timeout
- a registry entry that holds only a commitment to the receiver's keys keeps the keys off public
  storage, at a fraction of the gas (Section 8). Every sender who paid may keep or disclose the
  keys, so this helps most when the receiver has few payers
- a ciphertext announced apart from the paying transaction can limit a break of anonymity alone to
  who was paid something, without showing which payment, but only if nothing public ties the two

Thus, for now the hedge is mostly agility itself, i.e. switching to a hybrid suite early, so that
what is harvested stays unreadable.

## 13. Open problems

Implementations:
- a released, verified X-Wing for every platform a wallet ships on, WebAssembly included
- a released, verified ML-KEM with seeded key generation and fixed encapsulation randomness
- a production implementation of a KEM off structured lattices (FrodoKEM, HQC)
- for `kem-ct`: a verified printer and outside review

Proofs:
- anonymity of HQC, and salted FrodoKEM's in the QROM, with its matrix expanded from a seed and
  its correctness error proved, so that a second suite can rest on another family. Salted
  FrodoKEM's anonymity from decision LWE in the classical random oracle model is machine-checked
  (Section 7)
- the QROM for X-Wing's IND-CCA and anonymity
- ML-KEM's anonymity carried over from round-3 Kyber to FIPS 203 in a published, checked proof
- ML-KEM's correctness error and `eps_dom` bounded in the model; the machine-checked bounds take
  the first as a hypothesis and cite the second (Section 7)
- unlinkability against an adversary who watches scans, over `n` payments; one payment is
  machine-checked (Section 7)
- unlinkability on a pairwise channel whose key comes from an opening payment, against an
  adversary who also queries the hash
- a link between the proofs about the algorithms and the verified code wallets run. ML-KEM's Lean
  programs inherit its specification's bounds up to multiples of `eps_dom` (Section 7); X-Wing's
  programs as one suite with the seed's expansion, and the step from the programs to Rust and
  machine code, are open

Protocol and deployment:
- registry updates whose authorization survives a break of ECDSA; until then a sender has to keep
  the entry it trusted before forgery became possible
- the visible suite id, which narrows the receivers a payment could be for; padding without the
  id does not hide it, since the two suites' ciphertexts differ as bytes (Section 6)
- spending keys that survive a CRQC; for an existing externally owned account, no scheduled
  Ethereum change removes the ECDSA key's power
- where ciphertexts should live, and how a wallet restored from its seed finds payments if they
  leave permanent storage
- how fast real wallets read canaries and ship a backup suite; the drill measures what each
  costs (Section 10.3, record `2026-12-16-kem-swap-drill-sweep.json`)
- Railgun's shield path and address format, which need changes the memo route does not cover
- X-Wing's RFC, and the version every implementation pins until then
- outside review of the draft, the code and the proofs; the draft is not filed

## 14. What can be done now

This section is our reading of the record above; none of the sources makes these claims.
- wallets: ship a hybrid suite as the default now, and ship the backup suite's implementation
  before it is needed. IMHO a rushed swap after a break is the worse outcome
- receivers: list a backup suite ahead of time, on a different hard problem where one is
  available, and register from an account whose authorization survives a break of ECDSA
- protocol designers: name the KEM by an identifier in the receiver's key, keep it out of
  circuits, contracts and permanent storage, commit to the envelope's hash, and keep spending on a
  key the KEM never touches
- standards authors: require a published proof of IND-CCA and anonymity before a KEM becomes a
  suite, and keep the decision to deny a suite local, with canaries as a public trigger that
  starts only steps that can be undone
- implementers: offer seeded key generation and fixed encapsulation randomness, and publish proofs
  that anyone can re-run with pinned tools

### 14.1 A checklist for a privacy protocol

Here is the same reading as steps for a team that runs a privacy protocol today. The first three
need no new cryptography. Each step names the sections it rests on.

Audit what is fixed:

1. list every place the protocol fixes its KEM: a ciphertext field of fixed size in a contract
   (Railgun's shield takes `bytes32[3]` plus a 32-byte key), encryption proved inside a circuit, an
   address format with a length limit, and a registry entry tied to one scheme. On day 0 each of
   these takes weeks to months to change, and the rest of the swap does not (Sections 6.1, 10.2
   and 11)
2. count the ciphertexts the protocol has already stored on chain and how many it adds a day. No
   later change protects them (Sections 2.2 and 5)
3. give a test attacker a decrypted note without the spending key and check that nothing it signs
   or proves is accepted. If that holds, a KEM break costs privacy and leaves funds alone
   (Sections 2.3 and 10.2)

Change the format once:

4. put a 1-byte suite id in front of every ciphertext, bind it into the key derivation, and have
   wallets skip an unknown suite without an error (Sections 6.2 and 10.2)
5. carry the post-quantum ciphertext in a variable-length field that the contract binds by its
   hash. In Railgun's memo this added 1,120 calldata bytes and 30,271 gas per output on the local
   chain for an ML-KEM-768 hybrid, with the circuit and contracts unchanged (Section 10.2)
6. let a receiver's key or address carry an ordered list of suites, with a new address version
   where the length limit requires it. The list's keys made a Railgun address 17,420 characters,
   and a 31-byte commitment to them keeps it at 177 (Section 10.2)
7. authorize registry updates from an account that can rotate to a validator that survives a
   break of ECDSA, and have senders cache the entries they trusted before forgery became possible
   (Sections 6.2 and 11). In behavior test E the account rotates to WOTS+ one-time keys over
   keccak256 in the transaction that deploys it and writes its entry (records
   `2026-12-16-erc-behaviour-tests-2.json`, at `96aa4ea`, `2026-12-17-erc-behaviour-tests.json`,
   at `b69026e`, `2026-12-21-erc-behaviour-tests.json`, at `4a307a8`, and
   `2026-12-23-erc-behaviour-tests.json`, at `4e71682`)

Ship:

8. make a hybrid the default: X-Wing, or the protocol's current ECDH combined with ML-KEM-768
   where its curve is fixed. When one half breaks, the other keeps the content secret, so the
   migration can be planned (Sections 10.2 and 11)
9. ship the backup suite's implementation now and ask receivers to list it ahead of time. In the
   drill, the 90 prepared receivers switched with no transaction, and the 10 unprepared each
   needed one and stood out (Section 10.3)
10. keep to two suites. The suite id is visible, so each extra suite splits receivers into smaller
    anonymity sets (Sections 3 and 6.2)
11. use only KEMs with a published proof of IND-CCA and anonymity for ciphertexts that hide their
    receiver, and implementations with seeded key generation and fixed encapsulation randomness.
    Test them on NIST's ACVP vectors and the X-Wing draft's vectors and against a second
    implementation, and check that encapsulation's timing does not depend on the receiver's key
    (Sections 7 and 9)

Rehearse day 0:

12. watch a canary for each listed suite, decide how often wallets read it, and let a claim
    trigger only steps each wallet can undo locally (Sections 3 and 6.2)
13. write the runbook of Section 11 for the protocol, and run it once on a test chain with the
    team playing the attacker; the dry runs of Section 10 are one template
14. before moving ciphertexts out of permanent storage, decide where they go and how a wallet
    restored from its seed finds its payments (Section 12)

Our companion repository's `checklist/` runs these checks against a protocol's own code, through
an adapter that answers up to 23 kinds of request, one JSON object per line. Steps 3 to 12 are
tested through the adapter; steps 2, 9 and 10 are also measured from a chain; steps 4, 8, 10 and
11 are also checked against descriptors of the protocol's KEMs and suites; and steps 1, 13 and 14
are declared, with evidence that a script checks for presence only.

A control, the companion wallet with four faults, fails the 9 checks those faults target and
passes the other 65. The wallet passes all 74 of its checks. Each member of the agility part maps
to checks, profile rules or a declared step, and each of ten mutants of the adapters, which break
one member each (eight apply to Railgun), fails only checks mapped to that member. The Railgun
drill passes all 43 of
its adapter's checks; its declaration leaves step 11 open, since the drill's combiner has no proof
of IND-CCA or anonymity and FrodoKEM-640 has no seeded inputs or second implementation there, and
its adapter has no registry or canary operations, so step 7 is declared not applicable and step 12
open (records `2026-12-17-checklist.json`, at `53b0d63`, `2026-12-17-checklist-2.json`, at
`b69026e`, `2026-12-21-checklist.json`, at `31fd9a8`, `2026-12-22-checklist.json`, at
`7438d0e`, and `2026-12-23-checklist.json`, at `4e71682`, with the same adapter results).

The kit's descriptors follow a second draft in our companion repository,
`erc/erc-delivery-descriptor.md`, which puts what a sender needs to deliver a ciphertext to a
receiver in one document. A profile there makes one delivery choice: one KEM, a pairwise channel, or
a member that another ERC defines. The suites draft is such an extension: its Section 12 defines the
agility part, and the two are meant to be filed as two ERCs, with the descriptor as the base. The
kit's 11 KEM descriptors and 8 delivery profiles meet both drafts, each receiver's part matches the
receiver's address, and all 34 valid and 89 invalid cases of the two drafts' vectors read as they
should (record `2026-12-22-delivery-descriptor.json`). A Lean specification of the two drafts' rules
(`spec/descriptor/`) gives the kit's verdicts on all 562 cases of a differential test, and
recomputes the 19 files' ids (record `2026-12-22-descriptor-lean.json`).

Every experiment in our companion repository that sends a ciphertext names the delivery profile it
runs under and lists the bytes it sent, and `checklist/experiments/check.py` reads them under that
profile. The wallet's scenarios, the suites draft's behavior tests, dry run 1, dry run 2 on two
chains with today's Railgun transfer beside it, and dry run 3 under a profile of its own produce 561
items, and each reads as its experiment expects, with every profile id matching (record
`2026-12-22-experiments-under-profiles.json`). One delivery has no profile, a Railgun shield to
another user, since a shield has no room for a KEM ciphertext. Wallet scenario 8 and the memos of
the public scheme 5 drafts have channel profiles that no experiment names yet. The reading also
found where the profiles and the code parted: the wallet refused meta-addresses that its profile
allowed, the behavior tests sent notes shorter than the AEAD's tag, and in Railgun's hybrid profile
the whole envelope sits in one event field, so an envelope of the FrodoKEM-640 hybrid relabeled as
the ML-KEM-768 hybrid's reads as well formed there. The profiles now refuse those meta-addresses and
short notes, and the suites draft states that the binding and the match rule reject a relabeled
envelope.

On mainnet on 2026-12-17, the kit's monitor counts 329 ERC-5564 announcements (Section 5 gives 296
on 2026-11-26) and 16 current ERC-6538 registry entries by scheme id, and none is under `0x50514147`, the experimental scheme id under which the
companion wallet's announcements carry a suite id (records `2026-12-16-mainnet-monitor.json`,
`2026-12-16-mainnet-monitor-2.json` and `2026-12-17-mainnet-monitor.json`, the last up to block 26,648,813). A team runs the kit on its own code, and our repository
publishes no declaration for a deployed protocol.

## 15. How to check this report

Every record named here is in `bench/results/` of our companion repository. Each holds the commit
it ran at, the command and its inputs, and none is overwritten by a later run.

| Record | Commit | What it holds |
|---|---|---|
| `2026-11-26-bench-kems.json` | `8ae98b7`, in the workspace before the repository existed | KEM timings (liboqs 0.16.0 at `5a1a854`, OpenSSL) |
| `2026-11-26-erc5564-announcements.json`, `2026-11-26-privacy-ciphertext-census-umbra.json`, `2026-11-26-railgun-commitment-tree-size.json` | `8ae98b7` and `abc5932`, in the same workspace | the census of stored ciphertexts |
| `2026-11-30-kem-privacy-costs.json` | `40a0570` | the size and scan-cost table |
| `2026-11-30-wallet-scenarios-5.json` | `ced7eea` | the eight wallet scenarios |
| `2026-12-01-e2e.json` | `4decb07` | dry run 1 |
| `2026-12-01-railgun-scenarios-devnode-2.json`, `2026-12-01-railgun-scenarios-hardhat-2.json` | `9a8836a` | dry run 2 |
| `2026-12-03-kem-swap-drill.json` | `4ad502e` (fork) | dry run 3 |
| `2026-12-16-kem-swap-drill-sweep.json` | `bf04163` (fork) | dry run 3 over the ship delay and the canary read interval, 15 settings |
| `2026-12-03-libcrux-mlkem-fstar.json` | `1d8593d` | libcrux's F* proofs in full |
| `2026-12-03-symcrypt-mlkem-lean.json` | `ad82ed2` | SymCrypt's Lean proofs |
| `2026-12-03-jazzline-xwing.json`, `-2`, `-3` and `-4` | `c767a42`, `efc14e1`, `6c8ebbf`, `6c8ebbf` | Jazzline's build, CryptoLine and EasyCrypt runs |
| `2026-12-11-kem-loop-bounds-2.json` | `e478505` | the sampler's probabilities |
| `2026-12-12-lean-spec-check.json` | `80cbb4c` | the protocol and privacy proofs |
| `2026-12-16-lean-spec-check.json` | `58bd67e` | the same, with unlinkability for `n` payments |
| `2026-12-16-lean-spec-check-3.json` | `6d13f15` | the same, with salted FrodoKEM's decapsulation simulation |
| `2026-12-16-lean-spec-check-4.json` | `bed0452` | the same, with salted FrodoKEM's IND-CCA |
| `2026-12-16-lean-spec-check-5.json` | `8e42584` | the same, with salted FrodoKEM's anonymity |
| `2026-12-17-lean-spec-check.json` | `fad854e` | the same, with the specification's ML-KEM-1024 and X-Wing as suites with a correctness error, the programs' bounds, unlinkability with a scan oracle and on a pairwise channel, and salted FrodoKEM's encryption from decision LWE |
| `2026-12-17-lean-spec-check-2.json` | `654aeb8` | the same terms and declarations, with one term's text updated |
| `2026-12-22-lean-spec-check.json` | `aabf96e` | the same, with the channel key derived from an opening payment |
| `2026-12-23-lean-spec-check.json` | `e49eff1` | the same terms and declarations, with the same results |
| `2026-12-15-kem-ct-families-2.json` | `75113cf` | the KEM programs' proofs and vector checks |
| `2026-12-16-kem-ct-families.json` | `88ae0fc` | the same, with ML-KEM's input checks proved |
| `2026-12-17-kem-ct-families.json` | `6e82634` | the same, with the FrodoKEM programs with SHAKE proved to compute their specification |
| `2026-12-15-kem-ct-rust.json` | `c722a44` | `kem-ct`'s tests and speed |
| `2026-12-22-kem-ct-families.json` | `8ac068f` | the KEM programs' proofs and vector checks, with the prepared-key programs |
| `2026-12-22-kem-ct-rust-2.json` | `8ac068f` | `kem-ct`'s tests and speed, with ML-KEM-512, prepared keys and stack arrays |
| `2026-12-22-kem-ct-profile-3.json` | `8ac068f` | `kem-ct`'s instruction counts, prepared keys included |
| `2026-12-23-kem-ct-families.json` | `e49eff1` | the KEM programs' proofs and vector checks, with the sender's prepared-key programs, X25519 in five limbs and Keccak-f on 25 lane variables |
| `2026-12-23-kem-ct-rust.json` | `12df313` | `kem-ct`'s tests and speed, with encapsulation on prepared keys and the processor modes checked |
| `2026-12-23-kem-ct-profile.json` | `e49eff1` | `kem-ct`'s instruction counts, encapsulation on prepared keys included |
| `2026-12-16-e2e.json` | `c3eeb13` | dry run 1 again, with the wallet on `kem-ct` |
| `2026-12-16-erc-behaviour-tests.json` | `c3eeb13` | registry gas for a full entry and a commitment |
| `2026-12-16-erc-behaviour-tests-2.json` | `96aa4ea` | the same, with test E also run on a WOTS+ validator |
| `2026-12-16-kem-differential.json` | `c3eeb13` | `kem-ct` against six other implementations |
| `2026-12-16-wallet-scenarios.json` | `c3eeb13` | the eight wallet scenarios again, on `kem-ct` |
| `2026-12-16-checklist.json` | `7fa20d7` | the checklist kit on the wallet, the control and the Railgun drill |
| `2026-12-16-mainnet-monitor.json` | `0737ce3` | the kit's monitor on mainnet's ERC-5564 announcer and ERC-6538 registry, counted by scheme id |
| `2026-12-16-checklist-2.json` | `7da2bb4` | the checklist kit again, with descriptors in the delivery descriptor draft's format |
| `2026-12-16-mainnet-monitor-2.json` | `7da2bb4` | the monitor again, with the same counts |
| `2026-12-16-wallet-cargo-test-2.json` | `e2df343` | the wallet's 50 crate tests, the WOTS+ signer's among them |
| `2026-12-16-vectors-regenerated.json` | `2d0b411` | the conformance vectors regenerated: only their `commit` field changed |
| `2026-12-16-wallet-scenarios-2.json`, `2026-12-16-e2e-2.json`, `2026-12-16-kem-differential-2.json` | `a2b30ea` | the scenarios, dry run 1 and the differential test again, after the WOTS+ validator, with the same results and gas within 0.07%, which moves with the run's random keys |
| `2026-12-16-checklist-3.json` | `b89feab` | the checklist kit again, with the same results |
| `2026-12-17-checklist.json` | `53b0d63` | the checklist kit with the agility module, ten mutants and claims that name Lean declarations |
| `2026-12-16-hidden-suite.json` | `0afc608` | envelopes with no suite id, padded: bytes, scan time, checks, and two tests that tell the suites apart |
| `2026-12-16-wallet-suites-2.json`, `2026-12-16-hidden-suite-2.json` | `13ffd48` | the suites' costs and the hidden-suite measurement again, on an otherwise idle machine |
| `2026-12-16-delivery-descriptor.json` | `7da2bb4` | the delivery descriptor draft's vectors, ids and invalid cases, checked by two JSON Schema validators |
| `2026-12-17-delivery-descriptor.json` | `8ea3efc` | the same, after the vectors were regenerated for the KEM descriptors' new claims, with the same ids and results |
| `2026-12-17-mainnet-monitor.json` | `8ea3efc` | the monitor again: 329 announcements, one more under scheme id 1, and the same 16 registry entries |
| `2026-12-17-wallet-scenarios.json`, `2026-12-17-erc-behaviour-tests.json`, `2026-12-17-e2e.json`, `2026-12-17-wallet-cargo-test.json` | `b69026e` | the scenarios, the behavior tests, dry run 1 and the crate tests again, each experiment listing the bytes it sends; the same checks and tests pass, with gas within 0.11% |
| `2026-12-17-railgun-scenarios-devnode.json`, `2026-12-17-railgun-scenarios-hardhat.json`, `2026-12-17-railgun-baseline-devnode.json`, `2026-12-17-railgun-baseline-hardhat.json` | `b69026e` | dry run 2 and today's transfer again, listing each output's envelope and each address |
| `2026-12-17-kem-swap-drill.json` | `f681525` (fork) | dry run 3 again, with every announcement and registry entry listed under the drill's profile |
| `2026-12-17-checklist-2.json` | `b69026e` | the checklist kit again, with the same results |
| `2026-12-17-experiments-under-profiles.json` | `402936e` | every experiment's bytes read under the delivery profile it names |
| `2026-12-21-wallet-scenarios.json`, `2026-12-21-erc-behaviour-tests.json`, `2026-12-21-e2e.json` | `4a307a8` | the scenarios, the behavior tests and dry run 1 again, after the drafts' follow-up; the same checks pass, and test D now expects its crafted announcements invalid |
| `2026-12-21-railgun-scenarios-devnode.json`, `2026-12-21-railgun-scenarios-hardhat.json`, `2026-12-21-railgun-baseline-devnode.json`, `2026-12-21-railgun-baseline-hardhat.json` | `4a307a8` | dry run 2 and today's transfer again |
| `2026-12-21-kem-swap-drill.json` | `937ed24` (fork) | dry run 3 again, under the drill profile's current id |
| `2026-12-21-delivery-descriptor.json` | `bc41048` | the two drafts' vectors after the follow-up: 11 KEM descriptors, 8 profiles, 34 valid and 89 invalid cases |
| `2026-12-21-experiments-under-profiles.json` | `bc41048` | every experiment's bytes read under its profile again, from the records above |
| `2026-12-21-descriptor-lean.json` | `3069a52` | the Lean specification of the two drafts against the kit's library: 562 cases, no disagreement |
| `2026-12-21-checklist.json` | `31fd9a8` | the checklist kit again, on 11 KEM descriptors and 8 profiles, with the same adapter results |
| `2026-12-22-delivery-descriptor.json`, `2026-12-22-descriptor-lean.json`, `2026-12-22-experiments-under-profiles.json` | `372a2ab` | the same three, after the channel profile's claim named the opening theorems and its id changed; the same results |
| `2026-12-22-checklist.json` | `7438d0e` | the checklist kit again; the same adapter results, with the claims naming 66 Lean declarations |
| `2026-12-21-wallet-cargo-test.json` | `9144a57` | the wallet's 50 crate tests again |
| `2026-12-22-kem-differential.json`, `2026-12-22-wallet-suites.json`, `2026-12-22-wallet-cargo-test.json`, `2026-12-22-vectors-regenerated.json`, `2026-12-22-hidden-suite.json` | `24934bc` | the differential test, the suites' costs, the crate tests, the vectors and the hidden-suite measurement again, after PLAN 16.1 and 16.2 changed `kem-ct`: no mismatch, no failure, the same 50 tests, only the vectors' `commit` field changed, and every hidden-suite payment found by its receiver alone |
| `2026-12-23-kem-differential.json`, `2026-12-23-wallet-suites.json` | `e49eff1` | the differential test and the suites' costs again, at the merge of PLAN 16.6: no mismatch, also decapsulating on prepared keys, no failure in 10,000 correctness cases per suite, and the scan also timed on prepared viewing keys |
| `2026-12-23-wallet-cargo-test.json`, `2026-12-23-vectors-regenerated.json`, `2026-12-23-differential-trace.json`, `2026-12-23-erc-behaviour-tests.json`, `2026-12-23-wallet-scenarios.json`, `2026-12-23-e2e.json`, `2026-12-23-checklist.json`, `2026-12-23-hidden-suite.json` | `4e71682` | the crate tests, the vectors, the trace against Lean, the behavior tests, the scenarios, dry run 1, the checklist kit and the hidden-suite measurement again, after PLAN 16.4 and 16.15 changed the wallet: all 61 crate tests pass, the scan on prepared viewing keys among them, only the vectors' `commit` field changed, the traces are equal, the same checks pass with the same adapter results, and every hidden-suite payment is found by its receiver alone, with the wallet's own scan now on prepared viewing keys |

The draft standard is `erc/erc-agile-kem-suites.md` in the same repository, the delivery descriptor
draft is `erc/erc-delivery-descriptor.md`, and copies of ERC-5564, ERC-6538 and ERC-8441 (CC0) are
next to them.

## References

Standards and drafts:
- FIPS 203, Module-Lattice-Based Key-Encapsulation Mechanism Standard: https://csrc.nist.gov/pubs/fips/203/final
- FIPS 205, Stateless Hash-Based Digital Signature Standard: https://csrc.nist.gov/pubs/fips/205/final
- X-Wing, draft-connolly-cfrg-xwing-kem: https://datatracker.ietf.org/doc/draft-connolly-cfrg-xwing-kem/
- NIST SP 800-227, Recommendations for Key-Encapsulation Mechanisms: https://doi.org/10.6028/NIST.SP.800-227
- NIST IR 8547, Transition to Post-Quantum Cryptography Standards: https://doi.org/10.6028/NIST.IR.8547
- NIST CSWP 39, Considerations for Achieving Cryptographic Agility: https://doi.org/10.6028/NIST.CSWP.39-upd1
- RFC 7696, Guidelines for Cryptographic Algorithm Agility: https://www.rfc-editor.org/rfc/rfc7696
- RFC 9980 (OpenPGP post-quantum): https://www.rfc-editor.org/rfc/rfc9980.txt
- RFC 10024 (TLS hybrid groups): https://www.rfc-editor.org/rfc/rfc10024.txt
- ERC-5564, Stealth Addresses: https://eips.ethereum.org/EIPS/eip-5564
- ERC-6538, Stealth Meta-Address Registry: https://eips.ethereum.org/EIPS/eip-6538
- ERC-8441: https://ercs.ethereum.org/ERCS/erc-8441
- EIP-4444, EIP-4844, EIP-7976, EIP-8037, EIP-8141: https://eips.ethereum.org/
- NIST post-quantum cryptography project: https://csrc.nist.gov/projects/post-quantum-cryptography

Papers:
- Bao and Pan, ePrint 2026/396: https://eprint.iacr.org/2026/396
- Maram and Xagawa, Post-Quantum Anonymity of Kyber, ePrint 2022/1696: https://eprint.iacr.org/2022/1696
- Grubbs, Maram and Paterson, Anonymous, Robust Post-Quantum Public Key Encryption, ePrint 2021/708: https://eprint.iacr.org/2021/708
- Barak and Mahmoody, Merkle's Key Agreement Protocol is Optimal, arXiv 0801.3669: https://arxiv.org/abs/0801.3669
- Kopis, ePrint 2026/2268: https://eprint.iacr.org/2026/2268
- Jazzline artifact, ACM CCS 2025: https://doi.org/10.5281/zenodo.16604164

Statements and guidance: the CIRG statement, the NSA advisory and CNSA 2.0 FAQ, EO 14412 and OMB
M-26-15, the EU roadmap, BSI TR-02102-1 and the NCSC timelines, linked in Sections 2.4 and 4.2.
Deployments and projects: linked in the tables of Sections 4.1 and 5.

Implementations: mlkem-native, libcrux, SymCrypt, noble-post-quantum and liboqs, linked in
Section 9.
