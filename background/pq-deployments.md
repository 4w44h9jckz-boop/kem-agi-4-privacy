# Post-quantum KEMs elsewhere: deployments, roadmaps and changes so far

This note records what other organizations have deployed for post-quantum key agreement, what
governments ask for, what blockchain and privacy projects have published, and how the KEM
changes made so far actually went. It closes with what that record means for payments encrypted
to long-lived keys and stored onchain. Sources were read on 2026-12-09. Numbers from them are
quoted with their source and were not re-measured here. A claim marked "not re-checked" was
taken from a research summary and not read again in its primary source.

## 1. What has been deployed

Almost every deployment pairs ML-KEM with an elliptic-curve Diffie-Hellman. On the web one TLS
group, X25519MLKEM768, carries nearly all of it.

| Who | KEM | Default | Since | Source |
|---|---|---|---|---|
| Chrome | X25519 + Kyber-768 draft (codepoint `0x6399`), then X25519MLKEM768 (`0x11EC`) | yes | ML-KEM in Chrome 131, which dropped `0x6399` in the same release | [Google, 13 Sep 2024](https://security.googleblog.com/2024/09/a-new-path-for-kyber-on-web.html) |
| Apple OS 26 | X25519MLKEM768 in TLS | yes, advertised automatically | iOS, iPadOS, macOS and visionOS 26 (2025) | [Apple Support 122756](https://support.apple.com/en-gb/122756) |
| Go | X25519MLKEM768 | yes | Go 1.24 (Feb 2025), which removed the Kyber draft | [Go 1.24 release notes](https://go.dev/doc/go1.24) |
| OpenSSL | X25519MLKEM768 and X25519 as default key shares | yes | 3.5.0 (8 Apr 2025) | [OpenSSL 3.5 notes](https://github.com/openssl/openssl/blob/openssl-3.5/NEWS.md) |
| Java | X25519MLKEM768 first in the TLS 1.3 key shares | yes | JDK 27 (JEP 527) | [JEP 527](https://openjdk.org/jeps/527) |
| Cloudflare | X25519MLKEM768 | yes, to clients | 73% of human traffic post-quantum on 1 Dec 2026; about 15% of the origin servers it connects to on 29 Sep 2026 | [1 Dec 2026](https://blog.cloudflare.com/pq-is-still-safe/), [29 Sep 2026](https://blog.cloudflare.com/post-quantum-visibility/) |
| OpenSSH | sntrup761x25519, then mlkem768x25519-sha256 | yes | sntrup761 default in 9.0 (Apr 2022); ML-KEM default in 10.0 (Apr 2025); a warning on non-post-quantum key agreement in 10.1, and `WarnWeakCrypto` in sshd later | [release notes](https://www.openssh.org/releasenotes.html) |
| Signal | PQXDH: X25519 + Kyber; SPQR: ML-KEM-768 in a "Triple Ratchet" | yes | PQXDH Sep 2023; SPQR Oct 2025 | [PQXDH](https://signal.org/blog/pqxdh/), [SPQR](https://signal.org/blog/spqr/) |
| iMessage PQ3 | Kyber-1024 for initial keys, Kyber-768 for rekeying, with P-256 | yes | Feb 2024 | [Apple, 21 Feb 2024](https://security.apple.com/blog/imessage-pq3/) |
| Mullvad | Classic McEliece and ML-KEM, for WireGuard's pre-shared key | yes, on desktop | 9 Jan 2025, when it also moved from Kyber to ML-KEM | [Mullvad](https://mullvad.net/en/blog/2025/1/9/quantum-resistant-tunnels-are-now-the-default-on-desktop) |
| OpenPGP | ML-KEM-768+X25519 (algorithm 35, MUST), ML-KEM-1024+X448 (36, SHOULD) | n/a | RFC 9980, June 2026 | [RFC 9980](https://www.rfc-editor.org/rfc/rfc9980.txt) |
| XMTP | X-Wing draft-06 with ML-KEM-768 for the outer wrapper of MLS Welcome messages, which carry the group secrets; messages inside a group stay on X25519 | not stated | live; date not checked | [XMTP security](https://xmtp.org/protocol/security) |

Two patterns matter here. Interactive protocols chose ML-KEM-768, the web because one key share
has to fit in the first handshake message. Systems that encrypt to keys published for a long
time went higher: iMessage registers Kyber-1024 keys, and OpenPGP defines ML-KEM-1024+X448 next
to its mandatory ML-KEM-768+X25519. And every system that encrypts to a published key carries the
KEM's identity in the key: Signal's key type bytes, OpenPGP's algorithm IDs, HPKE's KEM IDs.
ERC-5564's `schemeId` and the draft's suite ids play the same role.

Not re-checked: Firefox has offered X25519MLKEM768 by default since late 2024, and Mozilla
reported 52% of Firefox TLS handshakes protected on 3 Dec 2026 (its page refused our fetch).
Apple's CryptoKit in OS 26 adds ML-KEM and an X-Wing HPKE ciphersuite, the only shipped X-Wing
the research found, outside TLS.

## 2. What governments and standards bodies ask for

They agree on ML-KEM. They differ on hybrids and on ML-KEM-768 against ML-KEM-1024.

| Body (date) | KEM | Hybrid | Deadline | Source |
|---|---|---|---|---|
| NIST IR 8547, final (27 Oct 2026) | ML-KEM-768 "as the default parameter set" | allowed | quantum-vulnerable public-key cryptography deprecated after 2030, disallowed after 2035 | [IR 8547](https://nvlpubs.nist.gov/nistpubs/ir/2026/NIST.IR.8547.pdf), [NIST news](https://csrc.nist.gov/news/2026/transition-to-pqc-standards-nist-ir-8547) |
| US Executive Order 14412 (22 Jun 2026) and OMB M-26-15 | FIPS 203 | a "stopgap" | post-quantum key establishment for high value assets and high-impact systems by 31 Dec 2030, signatures by 31 Dec 2031 | [EO 14412](https://www.whitehouse.gov/wp-content/uploads/2026/06/eo-14412.pdf), [M-26-15](https://www.whitehouse.gov/wp-content/uploads/2026/06/M-26-15-Execution-of-the-Migration-to-Post-Quantum-Cryptography.pdf) |
| NSA CNSA 2.0 (not re-checked: NSA's site refused our fetch) | ML-KEM-1024 only | not required | new national security system acquisitions from 2027 | [NSA CNSA 2.0 FAQ](https://media.defense.gov/2022/Sep/07/2003071836/-1/-1/0/CSI_CNSA_2.0__FAQ_v2.2.PDF) |
| EU coordinated roadmap (June 2025) | none named | "standardised and tested hybrid solutions, whenever feasible" | first steps by end-2026, high-risk uses by end-2030, medium-risk by end-2035 | [EU roadmap](https://ec.europa.eu/newsroom/dae/redirection/document/117507) |
| BSI TR-02102-1 (2026-01) | ML-KEM-768/1024, FrodoKEM-976/1344; Classic McEliece "no longer" for new developments (29 Sep 2026) | yes | classical-only key agreement until end-2031 | [BSI](https://www.bsi.bund.de/EN/Themen/Unternehmen-und-Organisationen/Standards-und-Zertifizierung/Technische-Richtlinien/TR-nach-Thema-sortiert/tr02102/tr02102_node.html) |
| UK NCSC (Mar 2025) | ML-KEM-768 | an interim measure | discovery by 2028, highest-priority migration by 2031, all by 2035 | [NCSC](https://www.ncsc.gov.uk/guidance/pqc-migration-timelines) |
| IETF RFC 10024 (Aug 2026) | X25519MLKEM768, SecP256r1MLKEM768, SecP384r1MLKEM1024 | yes | obsoletes the Kyber draft codepoints | [RFC 10024](https://www.rfc-editor.org/rfc/rfc10024.txt) |

Two lines speak to agility directly. OMB M-26-15 asks that the scheme to use be "specified in
external configuration files, not compiled into the application binary". The EU roadmap says
agility "must not be confused with a requirement to negotiate the cipher suite during protocol
execution; the latter often leads to downgrade attacks". The second fits a stealth payment,
which has no negotiation at all.

Not re-checked: ANSSI prefers security level 5 and stresses hybrids for protection lasting past
2030; the Netherlands recommends ML-KEM-1024; Australia's ASD recommends ML-KEM-1024 and plans to
stop traditional asymmetric cryptography by end-2030; Canada targets high-priority systems by
end-2031.

## 3. Blockchains and privacy protocols

Among the projects checked, one privacy chain runs a post-quantum KEM on its mainnet: Abelian,
since 2022, with the pre-standard Kyber768 and no elliptic-curve half. Everything else is drafts,
proofs of concept, pre-mainnet networks and plans.

| Project | What is published | Status | Source |
|---|---|---|---|
| Ethereum | the Ethereum Foundation "aims to help Ethereum reach post-quantum security before the end of 2027" (statement of 2 Dec 2026); its roadmap page is about signatures and consensus | goal | [pq.ethereum.org](https://pq.ethereum.org/) |
| ERC-8441 | ERC-5564 scheme 3, ML-KEM-768 with secp256k1: a 1,250-byte meta-address, 69,330 gas per announcement, 964,737 gas to register | draft | `erc/eip-8441.md` |
| ZKNOX, PQP Railgun | ML-KEM-768 with Railgun's ECDH, on unchanged contracts; one fixed format | proof of concept on Sepolia (blog post of 5 Nov 2026) | [ZKNOX blog](https://github.com/ZKNoxHQ/blog), branch `zknox/dev-pq` of [ZKNoxHQ/kohaku-rs](https://github.com/ZKNoxHQ/kohaku-rs) |
| Abelian | a lattice-based privacy chain; both of its transaction libraries, pqringct and pqringctx, set the KEM to liboqs "Kyber768" behind a 4-byte KEM version; a planned "Blanc Fork" adds a choice of signature schemes | mainnet since 2022 | [pqabelian.io](https://pqabelian.io/), [pqringct param.go](https://github.com/pqabelian/pqringct/blob/main/param.go), [pqringctx kem config](https://github.com/pqabelian/pqringctx/blob/main/pqringctxkem/config.go) |
| Logos | private-account contents "encrypted with ML-KEM-768 and ChaCha20 and stored on-chain", with no elliptic-curve half; chat uses X-Wing | before mainnet (forum post of 26 Oct 2026) | [Logos forum](https://forum.research.logos.co/t/logos-readiness-for-security-threats/736) |
| Zcash | ZIP 2005 (Final) makes funds quantum-recoverable and states that note encryption in every pool "is subject to 'Harvest Now, Decrypt Later' attacks". ZODL's statement of 4 Dec 2026, which names the other Zcash teams as contributors, plans post-quantum encryption "within the existing shielded protocol", then a new pool. Two designs are drafted: hybrid note encryption with Xiphos, a diversifiable variant of the Kopis KEM (draft ZIPs "Full Post-Quantum Privacy" and "Xiphos", owner Jack Grigg), and, for the proposed Tachyon pool, a payment protocol with fresh ML-KEM keys per sender, sketched in the Tachyon book; Tachyon's own draft ZIP leaves note encryption to such protocols | ZIP 2005 final; the rest drafts, "specifications and activation schedules are still being finalized" | [ZIP 2005](https://zips.z.cash/zip-2005), [statement](https://forum.zcashcommunity.com/t/zcash-s-transition-to-post-quantum-security/59915), [Xiphos draft](https://github.com/zcash/zips/pull/1499), [Tachyon book](https://github.com/tachyon-zcash/tachyon/blob/main/book/src/revisit.md), [Kopis, ePrint 2026/2268](https://eprint.iacr.org/2026/2268) |
| Monero | the Jamtis draft uses CSIDH-1024. Not re-checked (GitHub refused our fetch): research-lab issue #167 (5 Dec 2026) proposes X448 with the MIKE isogeny key exchange, and #171 (6 Dec 2026) proposes letting each address choose its KEM from a fixed list | research drafts | [Jamtis draft](https://gist.github.com/tevador/639d083c994c1ef9401832c08e2b7832), [#167](https://github.com/monero-project/research-lab/issues/167), [#171](https://github.com/monero-project/research-lab/issues/171) |
| Firo | its project steward lists "attaching a post-quantum KEM sidecar to current encryption paths" among interim options; a later post in the thread says Spark "is not yet PQ secure" | forum discussion | [Firo forum](https://forum.firo.org/t/firo-s-future-private-digital-money-in-a-post-quantum-world/4260) |
| Aztec | "full PQ security by the end of 2027" (3 Dec 2026) | goal | [Aztec](https://aztec.network/blog/accelerating-post-quantum-aztec) |

Signatures are further along than encryption in every project checked. The KEMs named for
encryption differ more than on the web: ML-KEM-768 with an elliptic curve (ERC-8441, ZKNOX),
ML-KEM-768 alone (Logos, the Tachyon sketch), pre-standard Kyber768 alone (Abelian), a hybrid
with the Kopis-based Xiphos (the Zcash draft, which keeps diversified addresses), and isogenies in
Monero's drafts, chosen for Diffie-Hellman-like non-interactive use.

## 4. How KEM changes actually went

The move from pre-standard Kyber to ML-KEM is the only change between two post-quantum KEMs with
a full public record. OpenSSH's change from sntrup761 to ML-KEM is the other.

- Chrome switched codepoints in one release. Google gave two reasons for not offering both:
  keeping Kyber "risks ossification", and it is "too big" to send two post-quantum key shares
  ([Google, 13 Sep 2024](https://security.googleblog.com/2024/09/a-new-path-for-kyber-on-web.html)).
  Go removed the draft one release after enabling it.
- Servers carried the overlap: they had to accept both codepoints while old clients updated. The
  IETF marked the draft codepoints obsolete in RFC 10024 in August 2026, about two years after
  Chrome dropped them.
- OpenSSH changed its default and kept sntrup761. It then added warnings when a connection
  negotiates key agreement that is not post-quantum, "due to the risk of 'store now, decrypt
  later' attacks" ([release notes](https://www.openssh.org/releasenotes.html)).
- Signal let SPQR downgrade, so that a new client can still talk to an old one, and stops a
  middleman from forcing it: the SPQR data is covered by "the message-wide authentication code"
  ([Signal](https://signal.org/blog/spqr/)).
- No deployment checked has removed a post-quantum KEM. Only classical algorithms and pre-standard
  drafts were removed.

The slow side is always the one that holds keys or serves others. Clients changed in a release;
about 15% of the origins Cloudflare connects to used hybrid ML-KEM in September 2026. Earlier
transitions show the same spread:

| Transition | From decision to enforcement | Source |
|---|---|---|
| SHA-1 certificates | CA/Browser Forum Ballot 118 (Oct 2014) stopped issuance from 2016; Chrome and Firefox stopped trusting them in early 2017 | [Ballot 118](https://cabforum.org/2014/10/16/ballot-118-sha-1-sunset-passed/) |
| RC4 in TLS | RFC 7465 (Feb 2015) prohibited it; Firefox disabled it in version 44 (Jan 2016) | [RFC 7465](https://www.rfc-editor.org/rfc/rfc7465) |
| TLS 1.0 and 1.1 | browsers removed them around 2020; RFC 8996 deprecated them in Mar 2021 | [RFC 8996](https://www.rfc-editor.org/rfc/rfc8996) |
| DNS root key rollover | planned for 11 Oct 2017, postponed on 27 Sep 2017 because some validators did not have the new key; done a year later | [ICANN](https://www.icann.org/news/announcement-2017-09-27-en) |

## 5. What this means for onchain payments

This section is our reading of the record above, not a claim any source makes.

- **The first scheme is the one that counts.** TLS and SSH could switch quickly because their
  keys are ephemeral and every connection negotiates again. Signal and OpenPGP can ratchet
  forward or re-encrypt. A payment posted onchain can do neither, so the scheme used when it is
  posted protects it for as long as the chain exists. A KEM change protects future payments only.
- **The scheme belongs in the receiver's key.** Every store-and-forward system above puts the
  KEM's identity in the published key and gives a change a new identifier. The draft's suite ids
  do the same.
- **Receivers are the slow side.** A receiver's registration plays the role the server plays on
  the web. ERC-8441 measured 964,737 gas for a first registration. Wallets that register a new
  suite when they update, as Signal clients upload new prekeys, would shorten the slow side.
- **The registration is the downgrade policy.** A sender has no handshake to protect. What the
  receiver registered is the only authenticated statement of what it accepts, which matches the
  EU roadmap's warning about negotiation and the draft's sender rules.
- **Long-lived keys point to level 5.** iMessage and OpenPGP define level-5 options for keys that
  stay published; NSA allows only ML-KEM-1024. The draft already lists ML-KEM-1024 as suite
  `0x03`.
- **A replacement KEM needs its anonymity checked.** TLS needs only IND-CCA from a KEM. A stealth
  payment also needs the ciphertext not to point at its receiver (`kems.md`), so each new suite
  needs that result before it is listed.
