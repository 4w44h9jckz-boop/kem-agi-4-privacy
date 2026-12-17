# KEMs for stealth addresses: what they are and what a stealth address needs from them

A key encapsulation mechanism (KEM) is how a sender and a receiver who have never talked agree
on a secret. Every stealth address scheme after ERC-5564's scheme 1 uses one
(`pq-stealth-schemes.md`), and the KEM agility draft (`erc/erc-agile-kem-suites.md`) makes the
KEM swappable. In this note we give the definitions and the KEMs that the rest of the repository
uses.

## The three algorithms

- `KeyGen() -> (ek, dk)`: the receiver makes an encapsulation key `ek`, which it publishes, and a
  decapsulation key `dk`, which it keeps
- `Encaps(ek) -> (ct, ss)`: the sender gets a shared secret `ss` and a ciphertext `ct`, which it
  sends or publishes
- `Decaps(dk, ct) -> ss`: the receiver gets the same `ss` back

A KEM is *correct* if `Decaps` returns the sender's `ss` for honestly made keys and ciphertexts.
ECDH fits the same shape: the receiver's viewing key is `ek`, the sender's ephemeral public key is
`ct`, and the Diffie-Hellman value, hashed, is `ss`.

## Two security properties, and why a stealth address needs both

- IND-CCA (indistinguishability under chosen-ciphertext attack): given `ek` and a challenge
  ciphertext, an adversary cannot tell its `ss` from random, even if it may ask for the
  decapsulation of any other ciphertext. This keeps `ss`, and so the stealth address, secret
- ANO-CCA (anonymity, also called key privacy or IK-CCA): given two encapsulation keys and a
  challenge ciphertext made under one of them, an adversary cannot tell which, even with
  decapsulation queries under both keys

A stealth address needs anonymity because the ERC-6538 registry gives the adversary every
candidate key. A KEM that is IND-CCA but leaks which key a ciphertext was made for would let
anyone link every announcement to its receiver without learning a single secret. FIPS 203 claims
IND-CCA for ML-KEM and makes no claim of anonymity, so a scheme either proves anonymity or assumes
it. The
draft's Section 2.2 admits a KEM as a suite only with published proofs of both.

Two more properties come up in the repository:

- implicit rejection: ML-KEM's `Decaps` never fails, and on an invalid ciphertext it returns a
  pseudorandom value derived from a secret `z`. Thus a scanner cannot treat a successful
  decapsulation as a match, and it has to compare the derived address
- C2PRI (ciphertext second-preimage resistance): it is hard to find a second ciphertext that
  decapsulates to the same secret as a given one. X-Wing relies on it for ML-KEM so that its
  combiner can leave out ML-KEM's ciphertext (below)

Security proofs are stated in a model. In the *standard model* nothing is idealized. In the
*random oracle model* (ROM) a hash function is treated as a random function, and in the *quantum
random oracle model* (QROM) the adversary may also query it in superposition, which is the right
model for a quantum adversary. `spec/vcvio/README.md` lists which model each of our
machine-checked results uses.

## ML-KEM (FIPS 203)

ML-KEM is NIST's standardized lattice KEM (FIPS 203, August 2024), descended from Kyber. Its
security rests on the Module Learning With Errors problem (Module-LWE) over polynomials of
degree 256. It has three parameter sets:

| Parameter set | NIST category | `ek`, bytes | `dk`, bytes | `ct`, bytes | `ss`, bytes |
|---|:---:|---:|---:|---:|---:|
| ML-KEM-512 | 1 | 800 | 1,632 | 768 | 32 |
| ML-KEM-768 | 3 | 1,184 | 2,400 | 1,088 | 32 |
| ML-KEM-1024 | 5 | 1,568 | 3,168 | 1,568 | 32 |

FIPS 203 allows storing the 64-byte seed `(d, z)` instead of the expanded `dk` and expanding it
when needed. It also defines input checks: a modulus check on `ek` before encapsulating, and a
hash check on `dk`. ERC-8441 uses ML-KEM-768. Our suite `0x03` is ML-KEM-1024, and our suite
`0x01`, X-Wing, contains ML-KEM-768.

## X-Wing

X-Wing (IETF draft `draft-connolly-cfrg-xwing-kem`, not yet an RFC) is a fixed hybrid of
ML-KEM-768 and X25519, with a 32-byte seed as its secret key:

```text
ss = SHA3-256(ss_M || ss_X || ct_X || pk_X || XWingLabel)
```

where `ss_M` is ML-KEM-768's secret, and `ss_X`, `ct_X` and `pk_X` are X25519's secret, ephemeral
public key and receiver key. It hashes neither ML-KEM's ciphertext nor its key, which relies on
ML-KEM being C2PRI. Its public key is 1,216 bytes and its ciphertext 1,120. In the random oracle
model it is IND-CCA if ML-KEM-768 is, or if X25519's strong Diffie-Hellman holds and ML-KEM-768
is C2PRI, and we prove both in Lean (`spec/vcvio/`). X-Wing's draft versions 06 and 11 have the
same test vectors. The KEM agility draft pins draft-06, as IANA's HPKE registry cites it.

ERC-8441's scheme 3 combines ML-KEM-768 with secp256k1 ECDH in the same spirit, with a combiner
that also hashes the ML-KEM ciphertext and both keys (the shape of NIST SP 800-227's
`KeyCombineCCA_H`).

## KEMs off structured lattices

ML-KEM and X-Wing both rest on Module-LWE, so one break of structured lattices would take out both
of the draft's suites. The candidates from other foundations are:

- FrodoKEM, on plain LWE (no ring structure). The salted variant, FrodoKEM-640-AES, has a
  9,752-byte ciphertext and a 16-byte secret, and allows reusing a key pair, which a registry
  needs. ISO/IEC 18033-2 Amd 2:2026 standardizes FrodoKEM but not the 640 parameter set, so the
  draft follows the FrodoKEM Internet-Draft. The draft's candidate suite pairs it with
  ML-KEM-768 (Section 2.1), and it stays a candidate until the salted variant is shown anonymous
- HQC, a code-based KEM that NIST selected for standardization in 2025
- Classic McEliece, also code-based. It is measured in `bench/` but left out of the comparison,
  since it has no unconditional anonymity proof

## What is known about anonymity

Here we summarize the draft's Security Considerations ("Anonymity of each suite"), which give
each result's conditions:

- round-3 Kyber is anonymous in the QROM (Maram and Xagawa, ePrint 2022/1696). FIPS 203 changed
  Kyber, so the result needs to be carried over
- as ERC-8441 reports, CRYPTREC's evaluation of ML-KEM (CRYPTREC-EX-3502-2025, Section 4)
  concludes that ML-KEM yields anonymity in the QROM when used with a symmetric scheme, under
  stated conditions. We have not read the report
- X-Wing is anonymous in the classical random oracle model if ML-KEM-768 is IND-CCA, weakly
  anonymous and WCPR-CCA (Bao and Pan, ePrint 2026/396, Corollary 1). WCPR-CCA, which they prove
  for ML-KEM-768, says that decapsulating a ciphertext under the wrong key gives a pseudorandom
  key. Without ML-KEM-768's IND-CCA, X-Wing is anonymous if ML-KEM-768 is weakly anonymous under
  plaintext checking and C2PRI, and X25519's strong Diffie-Hellman holds (Corollary 2). X25519's
  ciphertext does not depend on the receiver's key, so X-Wing's anonymity rests on ML-KEM-768's
  alone, and the hybrid gives no fallback for it. With IND-CCA, weak anonymity gives full anonymity
  (their Lemma 1). The quantum random oracle model is open. `spec/vcvio` machine-checks two routes
  in the classical random oracle model, neither using X25519: from ML-KEM-768's anonymity with the
  challenge also decapsulated under both keys, and from its wANO-PCA and the collision resistance
  of its shared-secret derivation and of its hash of the encapsulation key
  (`spec/vcvio/README.md`)
- round-3 FrodoKEM is anonymous (Grubbs, Maram and Paterson, ePrint 2021/708). For the salted
  variant, `spec/vcvio` machine-checks IND-CCA and key-revealing anonymity from decision LWE and
  its correctness error, both assumed, in the classical random oracle model with the matrix `A`
  uniform; the quantum random oracle model is open (`spec/vcvio/README.md`)

## Why agility

A KEM can fail in its mathematics, in its parameters or in an implementation. The IETF's
[RFC 7696](https://www.rfc-editor.org/rfc/rfc7696) (BCP 201) and NIST's
[CSWP 39](https://doi.org/10.6028/NIST.CSWP.39-upd1) ask protocols to name algorithms by an
identifier, to have strong mandatory-to-implement options, ideally two independent ones, and to
be able to move off one without redesigning the protocol.
[NIST IR 8547](https://doi.org/10.6028/NIST.IR.8547) deprecates quantum-vulnerable public-key
algorithms after 2030 and disallows them after 2035. On 2026-11-30, a review group assessed a new
quantum algorithm against some module-lattice problems as far from practical at ML-KEM's sizes.
The draft's "Structured lattices" section quotes it and explains why it is not a break under the
draft's rules. For stealth addresses the stakes are higher than for a live connection, since the
ciphertexts are public and permanent, so a break exposes every payment ever announced, and a swap
protects only payments made after it.

## Sources

- [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final), Module-Lattice-Based Key-Encapsulation Mechanism Standard
- [draft-connolly-cfrg-xwing-kem](https://datatracker.ietf.org/doc/draft-connolly-cfrg-xwing-kem/), X-Wing
- [NIST SP 800-227](https://doi.org/10.6028/NIST.SP.800-227), Recommendations for Key-Encapsulation Mechanisms
- [NIST IR 8545](https://doi.org/10.6028/NIST.IR.8545), the fourth-round status report that selects HQC
- [draft-longa-cfrg-frodokem](https://datatracker.ietf.org/doc/draft-longa-cfrg-frodokem/), FrodoKEM
- [Maram and Xagawa, Post-Quantum Anonymity of Kyber](https://eprint.iacr.org/2022/1696)
- [Grubbs, Maram and Paterson, Anonymous, Robust Post-Quantum Public Key Encryption](https://eprint.iacr.org/2021/708)
- [RFC 7696](https://www.rfc-editor.org/rfc/rfc7696), [NIST CSWP 39](https://doi.org/10.6028/NIST.CSWP.39-upd1),
  [NIST IR 8547](https://doi.org/10.6028/NIST.IR.8547)
- `erc/erc-agile-kem-suites.md`, Sections 2.1 and 2.2 and Security Considerations, for the exact
  conditions each result needs
