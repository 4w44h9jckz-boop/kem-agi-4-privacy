# Notes on the suites draft, the post and its appendix

These are the open items for `erc/erc-agile-kem-suites.md`, `POST.md` and `APPENDIX.md`. Every
earlier note was checked against the draft and the post on 2026-12-03 and dropped once they carried
it, or once it was out of date; this file's history keeps them.

## Where the appendix's numbers come from

`APPENDIX.md`, the appendix post on the KEM swap dry runs, links no code until the authors decide
whether it should. Its numbers come from these records, each with its commit, command and inputs:

| Appendix | Record | Commit |
|---|---|---|
| setup: the 1,190- and 1,638-byte envelopes | `bench/results/2026-11-30-wallet-suites-6.json` | `ced7eea` |
| dry run 1: 10,178,678 gas to register, the 2,825-byte entry, three wallets, 935,239 gas to migrate, 19 checks in 52 seconds | `bench/results/2026-12-01-e2e.json` | `4decb07` |
| dry run 2: envelopes, calldata, gas, scan means, today's transfer, proving times, the address lengths, the shield finding, 30 checks, local chain | `bench/results/2026-12-01-railgun-scenarios-devnode-2.json` | `9a8836a` |
| dry run 2: Hardhat at Osaka (30,252 and 269,440 added gas, 1,069,469 for today's transfer), 30 checks | `bench/results/2026-12-01-railgun-scenarios-hardhat-2.json` | `9a8836a` |
| dry run 3: every row of the table, the code hashes and suite tables, 17 checks | `bench/results/2026-12-03-kem-swap-drill.json` in the `kohaku-rs` fork, branch `experiment/kem-swap-drill` | `4ad502e` |
| dry run 3: 19 Lean lines for a fourth toy suite | `spec/lean/Swap.lean`, checked in `bench/results/2026-12-03-lean-spec-check-5.json` | `75ec0de`, `dee6c33` |
| dry run 3: 74 and 1 lines to add ML-KEM-1024 | `bench/results/2026-11-30-wallet-scenarios-5.json`, scenario 3 | `ced7eea` |

The end-to-end run was re-run on `kem-ct` at `c3eeb13` (`bench/results/2026-12-16-e2e.json`): 19
checks in 54 seconds, 10,178,714 gas to register and 935,239 to migrate. Dry run 1 still quotes the
2026-12-01 run; whether it moves to the new record is the authors' decision. The envelope sizes and
the 74 and 1 lines are the same in `2026-12-16-wallet-suites.json` and
`2026-12-16-wallet-scenarios.json`.

The walk through this repository that `APPENDIX.md` held before the dry runs replaced it is now in
each directory's README, `bench/README.md` and `spec/TUTORIAL.md`.

## Where the draft's and the post's gas figures come from

The suites draft's Cost section and `POST.md`'s keys-off-chain paragraph quote these, updated on
2026-12-16 to the re-run on `kem-ct`. Within that run the same 2,825-byte entry cost 9,996,612 to
9,996,768 gas, hence "up to about 200 gas between runs".

| Figure | Record | Commit |
|---|---|---|
| draft: 9,996,612 to register; 255,862 and 266,831 to pay; 10,181,680 for the first frame transaction | `bench/results/2026-12-16-wallet-scenarios.json`, scenarios 1, 2 and 6 | `c3eeb13` |
| draft: 196,497 without the registry write and 10,107,671 for a version 2 entry (test E); 129,593, 9,996,708 and 31,685 for the commitment (test F), which `POST.md` also quotes | `bench/results/2026-12-16-erc-behaviour-tests.json` | `c3eeb13` |
| draft: 41,929,926 and 731,912 with the candidate, which the default build leaves out | `bench/results/2026-11-30-wallet-scenarios-4.json` | `074fdbb` |

## Open in the suites draft

- the suites draft pins X-Wing at draft-connolly-cfrg-xwing-kem-06 (the owner's choice,
  2026-12-12), as the crate implements and as IANA's HPKE KEM Identifiers registry cites for
  `0x647A` (registry last updated 2026-11-10, read 2026-12-03); draft-11's three test vectors
  equal draft-06's byte for byte. Section 2 says to cite the RFC once X-Wing is published as one
- the ERC-5564 profile makes suites `0x01` and `0x03` mandatory (Section 10.1), following RFC 7696.
  Both rest on Module-LWE, so they are not the two independent suites RFC 7696 calls ideal. The
  profile names no mandatory spending scheme. Whether `0x01` should be one, and whether `0x03`
  stays mandatory once a suite from another family meets Section 2.2, are the authors' decisions
- the conformance vectors' headers cite the draft's section numbers from before the split at
  `362d162`: the meta-address is Section 4 there and 10.5 now, the wire mapping 6 and 10.6, the
  commitments 4 and 4.1 against 4.1 and 10.5, the scan rows 7.1 against 7.1 and 10.7.
  `wallet/src/bin/vectors.rs` gives the map. The values are unchanged. Regenerating the set
  rewrites every header, its commit and each file's SHA3-256 in `erc/assets/vectors/README.md`, so
  it waits for the next regeneration, or for filing, whichever comes first
- the table of obligations in Security Considerations (the row "the implementation matches its
  KEM, is memory safe and constant time") names `kem-ct`, which the wallet runs for `0x01` and
  `0x03` since `c233c93` (`spec/kem/rust`). Since `c3eeb13` it adds the Lean result: the programs
  compute ML-KEM and X-Wing (`mlkem_refines`, `xwing_refines`,
  `spec/kem/KemImpl/Correct/Main.lean`), while the input checks and the printer to Rust are not
  proved, so the Rust is tested. It cites `bench/results/2026-12-15-kem-ct-families-2.json`,
  `2026-12-11-kem-loop-bounds-2.json`, `2026-12-15-kem-ct-rust.json` and
  `2026-12-16-kem-differential.json`, and names the code the suites ran before, SymCrypt's
  ML-KEM-1024 and Jazzline's X-Wing, with their proofs. Whether the row keeps both, and its text,
  are the authors' decisions. Since `88ae0fc` (PLAN 10.2), the input checks are proved for the Lean
  programs too (`mlkem_inputChecks`, `bench/results/2026-12-16-kem-ct-families.json`), so the
  row's "FIPS 203's input checks and" and its citation of `2026-12-15-kem-ct-families-2.json` are
  out of date. So is its citation of `2026-12-15-kem-ct-rust.json`: the latest crate record is
  `2026-12-23-kem-ct-rust.json` (at `12df313`, with ML-KEM-512 and prepared keys for
  decapsulation and encapsulation). That edit waits for the authors
- the suites draft's Security Considerations say the validator a `0x02` account rotates to "has to
  survive the break" (`erc/erc-agile-kem-suites.md`, near line 577). Since `96aa4ea` (PLAN 10.4)
  `wallet/` has one, WOTS+ over keccak256, and behavior test E rotates to it in the transaction
  that deploys the account and writes its entry (`bench/results/2026-12-16-erc-behaviour-tests-2.json`).
  A WOTS+ key signs once, so a dropped or replaced transaction is a hazard the draft could name.
  Citing it is the authors' decision. The gas figures in the table above stay with the `c3eeb13`
  record, which the draft and the post quote
- the suites draft's "The suite id is visible" (Security Considerations) and the post's costs of
  agility say hiding the suite needs trial decapsulation and padding to the largest ciphertext.
  `bench/results/2026-12-16-hidden-suite.json` (PLAN 10.3) adds that this is not enough for
  X-Wing and ML-KEM-1024: their ciphertexts differ as bytes (X25519's top bit, ML-KEM's compressed
  values), and two simple tests tell them apart after padding. Adding that caveat to the draft and
  the post is the authors' decision; the report and README carry it
- the suites draft's Reference Implementation paragraph on `spec/vcvio/` and its obligations
  table (the unlinkability row) say unlinkability is machine-checked for one payment and cite the
  2026-12-12 Lean record. Since `58bd67e` (PLAN 10.5) it holds for `n` payments to one of two
  receivers at `n` times the one-payment bound (`Privacy/UnlinkabilityMulti.lean`, record
  `2026-12-16-lean-spec-check.json`). The edit waits for the authors, with the other draft edits
- the suites draft holds `0x02` because "the salted FrodoKEM has none yet", an anonymity proof
  (`erc/erc-agile-kem-suites.md` lines 94 and 590). Since `8e42584` (PLAN 10.6) its IND-CCA and
  key-revealing anonymity are machine-checked in the classical random oracle model over an
  abstract encryption, with the encryption's IND-CPA, pseudorandom ciphertexts, correctness error
  and spread assumed for FrodoKEM's LWE encryption, and the QROM not covered
  (`bench/results/2026-12-16-lean-spec-check-5.json`). Whether that meets Section 2.2, and how
  the two lines read, is the authors' decision; the report keeps `0x02` held

## Open in the delivery descriptor draft

- the owner approved PLAN 10.8's text on 2026-12-21 and chose two ERCs:
  `erc/erc-delivery-descriptor.md` is the base, and `erc/erc-agile-kem-suites.md` requires it and
  defines its agility part (Section 12). `notes/descriptor-gaps.md` lists what the follow-up
  changed and what stays open
- the draft's ids hash RFC 8785 canonical JSON with keccak256. The vectors check two
  canonicalizers and two JSON Schema validators (`bench/results/2026-12-22-delivery-descriptor.json`),
  and the Lean specification computes the ids a third time
  (`bench/results/2026-12-22-descriptor-lean.json`). A canonicalizer that disagrees on numbers is
  the known risk, so the draft allows only integers below 2^53 written as decimal digits, and a
  reader rejects any other number before schema validation

## What the texts may say about the Lean proofs

These hold for every text that cites `spec/vcvio/`: the draft, the post, the appendix and the
slides. The current record is `bench/results/2026-12-23-lean-spec-check.json`, at `e49eff1`.
- X-Wing's IND-CCA is machine-checked from either half in the CLASSICAL random oracle model. The
  quantum random oracle model is not modeled, so "X-Wing's post-quantum security is
  machine-checked" would be wrong; "machine-checked from ML-KEM-768's IND-CCA in the classical
  random oracle model" is accurate
- the X25519 branch also needs ML-KEM-768's ciphertext second-preimage resistance (C2PRI), since
  X-Wing's combiner does not read ML-KEM's ciphertext. X25519 is modeled as a group with a
  generator, without the curve and its encodings, and raw X25519 is not IND-CCA: decapsulating
  `2*c` returns `2*ss` for the challenge `c`. A text that treats X25519 as an IND-CCA KEM would be
  wrong
- perfect correctness stands in for ML-KEM's decryption failures. The commitment of Section 4.1
  is an abstract function in `spec/lean/Lists.lean`, so its collision resistance is not modeled
- ML-KEM's IND-CCA and ANO-CCA (Maram and Xagawa; CRYPTREC's conditions for FIPS 203) are cited,
  not proved
- X-Wing's ANO-CCA is machine-checked in the classical random oracle model from its IND-CCA and
  ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys. That
  term is now bounded by ML-KEM-768's IND-CCA, its ANO-CCA and its rejection pseudorandomness
  (`Privacy/OpenAno.lean`), and the last is assumed in Lean. Plain anonymity of the halves does
  not suffice: a first half that rejects with one fixed secret makes X-Wing linkable. Bao and
  Pan's full text (read 2026-12-11 from the Open Cryptology mirror's copy dated 2026-02-26)
  proves on paper both ML-KEM-768's open anonymity (Theorem 4, wANO-CCA*) and its rejection
  pseudorandomness (Theorem 6, WCPR-CCA), in the classical random oracle model with `J` a PRF.
  A second route is also machine-checked: X-Wing's IND-CCA, ML-KEM's anonymity with a
  plaintext-checking oracle (wANO-PCA) and a decapsulation-collision term
  (`Privacy/XWingPCA.lean`), the last bounded for FIPS 203's internal algorithms by the collision
  resistance of ML-KEM's shared-secret derivation and of `H` on honest keys
  (`Privacy/MLKEMCollision.lean`); it does not use ML-KEM's correctness or rejection
  pseudorandomness. Thus "X-Wing's anonymity is machine-checked" needs, next to it, "with ML-KEM-768's
  open anonymity cited to Bao and Pan, or with its wANO-PCA and the collision resistance of its
  key derivation assumed" (`audit/claims.md` C6)
- SAP receiver unlinkability of one payment is machine-checked for suites in the standard model
  (ML-KEM-1024's, the toys'), with the derivations a random oracle and the tweak acting
  transitively on spending keys, and for X-Wing's suite in the classical random oracle model with
  its combiner as the oracle (`Privacy/UnlinkabilityROM.lean`), on the terms above. For `n`
  payments to one of two receivers the bound is `n` times the one-payment bound, each term with
  the adversary's derivation queries plus `n - 1` (`Privacy/UnlinkabilityMulti.lean`). The quantum
  random oracle model and an adversary who sees the scans are not covered
- salted FrodoKEM's IND-CCA and anonymity are machine-checked in the CLASSICAL random oracle
  model over an abstract encryption, from its IND-CPA, pseudorandom ciphertexts, correctness
  error and spread (`Privacy/SaltedFOCCA.lean`, `Privacy/SaltedFOANO.lean`). Those four are
  assumed for FrodoKEM's LWE encryption, and the quantum random oracle model is not covered, so
  "salted FrodoKEM's anonymity is machine-checked" needs "in the classical random oracle model,
  with its encryption's properties assumed" next to it
- `POST.md` followed Bao and Pan's abstract from 2026-12-03 (the eprint PDF refused automated
  downloads then): X-Wing is anonymous if ML-KEM-768 is "weakly anonymous", X25519 needing no
  assumption; on 2026-12-12 it moved to their Corollary 1 (below). That first edit, the paragraph
  on RFC 7696, NIST CSWP 39-upd1 and NIST IR 8547 after the six steps, and the section
  "Implementations today" were made in `POST.md` on 2026-12-03 and wait for the owner to copy them
  to HackMD. The section's sources, read that day: AWS's AWS-LC blog of
  2026-11-25, CMVP certificates #5595 and #5581, mlkem-native's README, the READMEs of
  libcrux-ml-kem 0.0.12 and libcrux-kem 0.0.11, OpenSSH's `mlkem_mldsa.sh`, aws-lc-rs's
  `src/kem.rs`, Go 1.26.11's `crypto/hpke` and `crypto/mlkem/mlkemtest`, BoringSSL's README at
  `c22d9ea`, liboqs 0.16.0's README, tink-go v2.7.0 from the Go module proxy, noble-post-quantum's
  README and its 0.7.1 package, and ethers 6.17.0's and viem 2.58.8's dependencies on npm
- the section "Implementations today" was corrected on 2026-12-03 and waits for the owner to copy
  it to HackMD. It no longer says libcrux's ML-KEM is verified without qualification, nor that no
  X-Wing is verified. Sources:
  libcrux at `2433086` (the commit of libcrux-ml-kem 0.0.12): `verification_status.md` (`ind_cpa`
  0/21, `sampling` 0/5), the extraction Makefile's `ADMIT_MODULES` (lines 3-4) and
  `mlkem-hax.yml` line 73 (`./hax.py prove --admit`), all unchanged on main at `1d6a3dd`;
  SymCrypt's `README-VERIFIEDCRYPTO.md` at `c2e575a` ("functional correctness but not leakage
  resistance") and its release v103.13.0 at `286762b`, whose `SymCRust/src/mlkem` differs; the
  Jazzline artifact on Zenodo (10.5281/zenodo.16604164, md5 checked against Zenodo's): its abstract
  ("the first formally verified implementation"), X-Wing's `jkem.jazz` (AVX2,
  `keypair_derand` and `enc_derand`), its licenses (Apache-2.0 for `x25519/`, CC0 for `specs/`,
  none for the X-Wing, ML-KEM and Keccak code), and the inventory of
  `wallet/scripts/jazzline_proofs.py` (`bench/results/2026-12-03-jazzline-xwing.json`): the
  theories `X-Wing-Correction-Proof.ec` loads leave 59 lemmas unproved, all in the Keccak and
  ML-KEM Keccak proofs, and state SHA-3 calls' correctness as axioms (`MLKEM_keccak_avx2.ec`,
  `MLKEM_keccak_ref.ec`); 20 more are marked "Proven by Cryptoline". That inventory reads the
  files. The EasyCrypt runs since (`2026-12-03-jazzline-xwing-3.json` under r2026.07, `-4` under
  `0df85113`, the Dockerfile's pin) found that no public EasyCrypt runs the correctness theorems:
  `0df85113` cannot parse the proofs' `bind circuit`, and r2026.07, the first release with `bind`,
  spells it differently.
  CryptoLine verifies all 12 shipped models, and `jkem.s` rebuilds byte for byte. The post gives
  neither this nor the full libcrux run's 31 failing modules (`wallet/README.md`), since it cannot
  cite this repository; the owner decides whether to add them
- Bao and Pan's full text against the texts' lines about it. On 2026-12-12 the owner chose to
  bring these in line, and they were edited: `POST.md`'s X-Wing line now gives Corollary 1's
  conditions (ML-KEM-768 IND-CCA, weakly anonymous and pseudorandom under the wrong key, nothing on
  X25519), and waits for the owner to copy it to HackMD; the suites draft's "Anonymity of each
  suite" (Security Considerations) now cites Corollary 1, names both machine-checked routes and
  Theorem 4, and drops "whether a published proof covers this form is open"; its obligations table
  (Security Considerations, "Adding a suite") now has X-Wing's unlinkability proved in the random
  oracle model, the second route, and `kem-ct` as what suites `0x01` and `0x03` run; its Reference
  Implementation paragraph on `spec/vcvio/` names both routes, X-Wing's unlinkability and the
  2026-12-12 Lean record. At the same time Section 2 gained a sentence letting suite `0x01`'s
  decapsulation fail on a low-order X25519 ciphertext, as BoringSSL, noble-post-quantum and
  libcrux do and the wallet does
  - the suites draft's Section 2.2 (Lemma 1) and its Rationale, "Why these two suites, and why the
    anonymity requirement", agree with the full text
- on 2026-12-12, at the owner's word, `POST.md`'s "Ciphertext is necessary" gained paragraphs on
  which payments need a ciphertext onchain and which fit a way around, the TLDR's first item says
  so, and "When no PKE is left" gained a sentence on Merkle's puzzles. They wait for the owner to
  copy them to HackMD. Sources, read that day: BIP352 (status Complete), BIP47 (Deployed) and
  BIP32 (Deployed) on GitHub, Moneropedia's "Stealth Address", NIST's post-quantum project page
  (updated 2026-12-10; it lists no NIKE) and Barak and Mahmoody's arXiv record 0801.3669 (v4,
  whose title is "Merkle's Key Agreement Protocol is Optimal"; its venue was not checked).
  Impagliazzo and Rudich's STOC 1989 paper is not cited, since its ACM page refused the fetch
- two findings about Jazzline's code are the authors' to hear, and telling them is the owner's
  act: `jkem.s` uses the MMX registers and returns without `emms`, against the x86-64 psABI, so
  x87 floating point fails after a call (`wallet/src/suites/jazzline.rs`, test
  `x87_state_after_a_call`; the wallet issues `emms` itself); and the proofs need an EasyCrypt
  that is not public (`wallet/README.md`)

## Stated without proof

- the hybrid's anonymity from the ciphertext alone in the standard model, with a PRF combiner.
  Switching the first half's ciphertext needs answers to `(c1*, c2')` under the key that did not
  encapsulate `c1*`; the first half's wrong-key decapsulation must be pseudorandom, which ML-KEM's
  implicit rejection gives under a PRF assumption on its rejection hash
- ML-KEM-768's rejection pseudorandomness, from robustness and a PRF assumption on its rejection
  hash; and salted FrodoKEM's encryption properties from LWE (IND-CPA, pseudorandom
  ciphertexts, correctness error, spread), on which its IND-CCA and anonymity, proved in the
  classical random oracle model (`SaltedFO.saltedFO_indcca`, `SaltedFO.saltedFO_wano`,
  `SaltedFO.saltedFO_ano_bound`), rest
- non-interference, the reduction. Its two functional facts are machine-checked
  (`pay_noninterference`, `scan_noninterference`); the reduction that generates the other suites'
  keys itself is on paper
