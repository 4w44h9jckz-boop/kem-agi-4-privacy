# Claims

For each claim we give the draft's text it comes from, its status in the words of `README.md`, and
lists of the Lean declarations, the code, the records under `bench/results/` and what is missing,
with the evidence, the proof or the cited results where a claim has them. `check.py` checks that every declaration exists in the file named, that every path
exists, and that every record exists.

"The draft" is `erc/erc-agile-kem-suites.md`, and section numbers are the draft's.

## Protocol

### C1. Scanning finds every honest payment, and its one-time key spends

Draft: Sections 5 to 7 and 10.7; Security Considerations, "Adding a suite", the first row of the
obligations table.

Status: proved for the model, over any KEM that is correct; tested for the code.

- Lean: `spec/lean/PQSAP.lean` `scan_correct` `spend_correct` `hybrid_correct` `agile_scan_correct`; `spec/lean/Lists.lean` `pay_found` `pay_found_under_chosen`; `spec/vcvio/Privacy/Suite.lean` `erc_pay_found` `erc_pay_found_under_chosen` `ERCSuite.perfectlyCorrect`; `spec/vcvio/Privacy/XWing.lean` `hybridFn_correct` `dhKEM_correct`
- code: `wallet/src/sap.rs` `wallet/src/wallet.rs` `wallet/src/kem.rs`
- records: `2026-12-23-wallet-suites.json` `2026-12-23-kem-ct-rust.json` `2026-12-23-lean-spec-check.json`
- missing: ML-KEM's correctness, i.e. that decapsulation returns the encapsulated secret, is a
  hypothesis (C11 is about the programs computing FIPS 203). The theorems above take it as
  perfect, so ML-KEM's rare decryption failures are outside them. X-Wing is correct if ML-KEM-768
  is (`hybridFn_correct`). The privacy layer has the failures as a term: the correctness error
  `KEM.corrErr` (`spec/vcvio/Privacy/XWingErr.lean`), bounded in `ERCSuiteErr`
  (`spec/vcvio/Privacy/SuiteErr.lean`) and in the suites of `spec/vcvio/Privacy/SpecSuites.lean`,
  with each bound a hypothesis (`trust-base.md`, "Assumptions stated in Lean"). The Rust mirrors
  the model by hand (`seams.md`, S8)

### C2. Adding or breaking one suite does not weaken payments under another

Draft: Security Considerations, "Adding a suite".

Status: the two functional facts proved; the reduction on paper; the KDF binding tested.

- Lean: `spec/lean/Lists.lean` `pay_noninterference` `scan_noninterference`
- code: `wallet/src/kem.rs` (`Bound`, `bind`) `wallet/tests/relabel.rs`
- records: `2026-12-23-lean-spec-check.json`
- missing: the reduction (a simulator for the other suites' keys and scanner answers) is on paper.
  The relabel tests show that an envelope relabeled to another suite decapsulates to a different
  secret, while nothing proves that `ss` binds `suite_id` beyond SHA3-256 being collision
  resistant

### C3. Deny lists, the pause rule and the commitment behave as Sections 4, 5 and 8 say

Draft: Sections 4, 4.1, 5 and 8; Security Considerations, "Downgrade and freshness".

Status: proved for the model; tested for the code on the test chain.

- Lean: `spec/lean/Lists.lean` `pay_not_denied` `no_payment_if_all_denied` `no_payment_if_all_spends_denied` `pay_eq` `pause` `pause_resumes` `payCommitted_matches` `payCommitted_none_of_mismatch` `pay_found_committed` `pause_committed` `ercSpending_separated`
- code: `wallet/src/wallet.rs` `wallet/src/sap.rs` `wallet/src/bin/erc_behaviours.rs`
- records: `2026-12-23-lean-spec-check.json` `2026-12-23-erc-behaviour-tests.json` `2026-12-23-wallet-scenarios.json` `2026-12-23-wallet-cargo-test.json`
- missing: the chain is the execution specification at a draft fork, with no mempool, so the gas
  and the mempool rules are not mainnet's (`wallet/README.md`, Caveats)

## Privacy of the suites

### C4. Payments do not reveal their receiver (unlinkability)

Draft: Section 2.2; Security Considerations, "What this ERC protects", and the third row of the
obligations table.

Status: proved, for one payment and, by a hybrid over the payments, for `n` payments to one of
two receivers at `n` times the one-payment bound, in the classical random oracle model for
X-Wing's suite and in the standard model, with the derivations a random oracle, for a suite's KEM.

Also proved: one payment against an adversary that may ask, for either receiver and any
announcement, whether that receiver's scan accepts it, with its scan queries `qs1` and `qs2` added
to the guessing term `2 (q1 + q2 + qs1 + qs2) / |SS|` (`UnlinkabilityScan.lean`,
`UnlinkabilityScanROM.lean`); and the one-payment, `n`-payment and scan bounds for a suite whose
KEM has a correctness error (`ERCSuiteErr`; `UnlinkabilityErr.lean`, `UnlinkabilityScanErr.lean`),
which does not enter them, and for X-Wing's suite on its specification and ML-KEM-1024's on its
specification and programs (`UnlinkabilitySpec.lean`).

A pairwise channel replaces the KEM in every payment after the first. The draft does not specify
one, and `background/pq-privacy-kit.md` describes it ("Pairwise seeds"). For `n` payments on a
channel whose key is established, uniform and independent, the advantage is at most
`PRF(redPRF true) + PRF(redPRF false) + (2 n Q + n (n - 1)) / |SS|` for an abstract PRF and `Q`
derivation queries, with no KEM term (`UnlinkabilityChannel.lean`). With the channel key derived
from an opening payment under the suite's KEM, the opening's IND-CCA, guessing and ANO-CCA terms
are added once, whatever `n` is (`UnlinkabilityChannelOpen.lean`); the model keeps the opening's
and the channel's derivations as two random oracles, where the drafts use one hash.

- Lean: `spec/vcvio/Privacy/Unlinkability.lean` `unlinkability` `unlinkabilityBound_ofCited` `tweakHides_of_transitive`; `spec/vcvio/Privacy/UnlinkabilityROM.lean` `unlinkabilityR` `xwing_unlinkability` `xwingSuite_unlinkability`; `spec/vcvio/Privacy/UnlinkabilityMulti.lean` `multi_le_sum` `multi_unlinkability` `multi_le_mul` `multi_unlinkability_ofCited` `multi_unlinkabilityR` `multi_le_mulR` `xwing_multi_unlinkability` `xwingSuite_multi_unlinkability`; `spec/vcvio/Privacy/UnlinkabilityScan.lean` `scan_unlinkability` `scanUnlinkabilityBound_ofCited`; `spec/vcvio/Privacy/UnlinkabilityScanROM.lean` `scan_unlinkabilityR` `xwing_scan_unlinkability` `xwingSuite_scan_unlinkability`; `spec/vcvio/Privacy/UnlinkabilityErr.lean` `unlinkability` `multi_unlinkability` `unlinkabilityBound_ofCited`; `spec/vcvio/Privacy/UnlinkabilityScanErr.lean` `scan_unlinkability` `scanUnlinkabilityBound_ofCited`; `spec/vcvio/Privacy/UnlinkabilitySpec.lean` `xwingSpecSuite_unlinkability` `xwingSpecSuite_multi_unlinkability` `xwingSpecSuite_scan_unlinkability` `mlkem1024SpecSuite_unlinkability` `mlkem1024ProgSuite_unlinkability` `mlkem1024ProgSuite_unlinkability_spec`; `spec/vcvio/Privacy/UnlinkabilityChannel.lean` `chan_unlinkability` `chan_unlinkability_le` `chan_real_or_random` `romPrf_le`; `spec/vcvio/Privacy/UnlinkabilityChannelOpen.lean` `open_chan_unlinkability` `open_real_or_fresh`
- records: `2026-12-23-lean-spec-check.json`
- missing: the quantum random oracle model, and scans over `n` payments: the scan oracle is in the
  one-payment game only, and the `n`-payment game has no scanning or decapsulation oracle. After
  the challenge, a scan of the challenge ciphertext is refused, as a CCA game refuses its
  decapsulation; a receiver that acts on the payment, e.g. by spending from the stealth address,
  shows that it is the receiver, which is outside the model. Note that the tweak must hide the
  spending key (`TweakHides`), which follows from the tweaks acting transitively on the spending
  keys. For `n` payments, each of the `n` terms counts `Q + n - 1` derivation queries, i.e. the
  adversary's `Q` and one for each of the `n - 1` payments the reduction computes. For the
  channel, the game with the adversary given the hash, the opening's KEM with its combiner as a
  random oracle, the opening's and the channel's derivations as one oracle, and the range-checked
  tweak on `[1, N - 1]`, which would add at most `n / (N - 1)`, are not proved

### C5. X-Wing is IND-CCA if either half holds

Draft: Section 2.2 ("For a hybrid, IND-CCA needs a proof that the combiner preserves it from
either half"); Security Considerations, "Anonymity of each suite".

Status: proved in the classical random oracle model, the combiner the oracle.

The route through ML-KEM-768 is also proved for any second KEM, X25519 on byte strings included,
and a first KEM with a correctness error, which enters the bound once (`XWingErr.lean`). On it
stand X-Wing's suite with a correctness error (`xwingSuiteErr`) and X-Wing's suite on its
specification (`xwingSpecSuite`), whose key generation expands the 32-byte seed with SHAKE256
(`SeedPRG.lean`) and whose algorithms, with the oracle answered by SHA3-256, are `XWing.det`'s.
`LinkXWing.lean` proves that `XWing.det` is the hybrid over ML-KEM-768's specification, X25519 on
byte strings and SHA3-256 with draft-06's input order and label.

- Lean: `spec/vcvio/Privacy/XWingSuite.lean` `xwingSuite` `xwingSuite_ind_bound`; `spec/vcvio/Privacy/XWingROM.lean` `xwing_indcca_of_x25519` `preHit_le`; `spec/vcvio/Privacy/XWingMLKEM.lean` `xwing_indcca_of_mlkem` `mlHit_le`; `spec/vcvio/Privacy/HybridINDCCA.lean` `hybrid_indcca_of_first`; `spec/vcvio/Privacy/HybridINDCCASecond.lean` `hybrid_indcca_of_second`; `spec/vcvio/Privacy/XWingErr.lean` `hyb_indcca_of_first` `hyb_indcca_of_first_bound` `xwing_indcca_of_mlkem_err`; `spec/vcvio/Privacy/SuiteErr.lean` `xwingSuiteErr` `xwingSuiteErr_ind_bound` `corrErr_hybridFn_le`; `spec/vcvio/Privacy/SeedPRG.lean` `seeded_indcca` `hybSeeded_indcca`; `spec/vcvio/Privacy/SpecSuites.lean` `xwingSpecSuite` `xwingSeeded_keyGen_spec` `xwingSeeded_encaps_spec` `xwingSeeded_decaps_spec` `xwingProg_indcca`; `spec/vcvio/Privacy/LinkXWing.lean` `xwing_keyGen_eq_hybrid` `xwing_encaps_eq_hybrid` `xwing_decaps_eq_hybrid` `xwing_ind`
- records: `2026-12-23-lean-spec-check.json`
- missing: the quantum random oracle model. The X25519 route assumes strong Diffie-Hellman and
  ML-KEM-768's C2PRI as named terms, over X25519 as a module over a field with a generator, and
  still asks for a perfectly correct first half. The suites with a correctness error carry only
  the ML-KEM route, which assumes ML-KEM-768's IND-CCA (cited, C7). On the specification it also
  rests on SHAKE256 as a pseudorandom generator (`SeedPRG.prgAdvantage`, assumed) and on
  ML-KEM-768's correctness error `delta1` (a hypothesis; FIPS 203, Table 1, lists `2^-164.8`).
  `xwingProg_indcca` bounds the hybrid on ML-KEM-768's programs, with `2 eps_dom` and `eps_dom`
  added (`eps_dom` cited, C7) and independent coins for the halves. X-Wing's programs as one
  suite, with the seed's expansion, are not done

### C6. X-Wing is anonymous (key-revealing ANO-CCA)

Draft: Section 2.2; Security Considerations, "Anonymity of each suite".

Status: proved in the classical random oracle model by two routes, both from X-Wing's IND-CCA and
with nothing on X25519.

The suite's field uses ML-KEM-768's open anonymity, which Lean bounds by its IND-CCA, ANO-CCA and
rejection pseudorandomness for a perfectly correct KEM, the last of these assumed. Bao and Pan
prove open anonymity and rejection pseudorandomness for ML-KEM-768 on paper.

The second route uses ML-KEM's anonymity with a plaintext-checking oracle (wANO-PCA), assumed, and
a decapsulation-collision term. Lean bounds that term for FIPS 203's internal algorithms (VCVio's
model, the hash functions abstract) by the collision resistance of ML-KEM's shared-secret
derivation and of `H` on honest keys, both assumed against named programs. Note that the second
route does not use ML-KEM's correctness.

The first route is also proved for any second KEM whose ciphertext does not depend on the public
key (`KEM.CtIndep`, which X25519 on byte strings has, `x25519KEM_ctIndep`) and a first KEM with a
correctness error, which enters twice (`XWingANOErr.lean`). Without `CtIndep` that bound is false:
a second KEM whose ciphertext contains its public key makes the hybrid linkable. X-Wing's suite on
its specification (`xwingSpecSuite`, C5) takes its ANO-CCA field from it, with SHAKE256's
generator terms added for the seed (`SeedPRG.hybSeeded_anocca`).

- Lean: `spec/vcvio/Privacy/MLKEMCollision.lean` `xwing_anocca_mlkem` `dc_bound` `collides_imp` `decaps_eq` `keyFn`; `spec/vcvio/Privacy/XWingPCA.lean` `xwing_anocca_pca` `xwing_wano_pca` `hop_pca` `pcaAdvantage` `dcAdvantage`; `spec/vcvio/Privacy/XWingANO.lean` `xwing_anocca` `wano_eq` `openAnoAdvantage`; `spec/vcvio/Privacy/OpenAno.lean` `openAno_le` `xwing_anocca_std` `xwingSuite_ano_bound` `rpAdvantage`; `spec/vcvio/Privacy/AnoROM.lean` `ano_of_ind_wanoR`; `spec/vcvio/Privacy/HybridANOCCA.lean` `ano_of_ind_wano` `hybrid_anocca_of_first`; `spec/vcvio/Privacy/XWingANOErr.lean` `hyb_anocca` `hyb_anocca_of_first` `xwing_anocca_err`; `spec/vcvio/Privacy/SeedPRG.lean` `seeded_anocca` `hybSeeded_anocca`; `spec/vcvio/Privacy/SpecSuites.lean` `x25519KEM_ctIndep` `hybSeedSuiteErr` `xwingProg_anocca` `mlkem_open_le`; `spec/vcvio/Privacy/LinkXWing.lean` `xwing_ano`
- records: `2026-12-23-lean-spec-check.json`
- cited, not machine-checked: Bao and Pan (ePrint 2026/396, full version, read 2026-12-11 from
  the Open Cryptology mirror's copy dated 2026-02-26) prove on paper, with `G` a classical random
  oracle and `J` a PRF:
  - Theorem 6: ML-KEM-768's WCPR-CCA, which is `rpAdvantage` up to two changes. Their game has
    one stage and gives the adversary the bit, so carrying it over adds a term for decapsulation
    queries at `c*` before the challenge, and their advantage is half our distance
  - Theorem 4: ML-KEM-768's wANO-CCA*, which is `openAnoAdvantage` itself, from K-PKE's OW-CPA
    and wANO-CPA, a collision term for `H(pk)`, `δ` and K-PKE's spread. With this, the X-Wing
    chain does not need `openAno_le` or `rpAdvantage`
  - Corollary 1: X-Wing's ANO-CCA from ML-KEM-768's IND-CCA, WCPR-CCA and wANO-CCA, nothing on
    X25519 (its ciphertext does not depend on the key, Lemma 4). Corollary 2 does without
    ML-KEM-768's IND-CCA, using its wANO-PCA and C2PRI and X25519's strong Diffie-Hellman
  - Lemma 3 (used by Corollary 2): a hybrid's anonymity from wANO-PCA of both halves.
    `XWingPCA.lean` proves X-Wing's from ML-KEM-768's wANO-PCA alone, with a
    decapsulation-collision term that its reduction needs
- missing: ML-KEM-768's wANO-PCA, assumed here; a link from VCVio's ML-KEM model, whose
  primitives are abstract, to `spec/kem` or an implementation; a machine-checked proof of either
  theorem (the proofs were read, not checked step by step). The paper's X-Wing (its Figure 27)
  draws the two halves' keys independently and puts the label first, while draft-06 derives
  both from one seed with SHAKE256 (seam S2) and puts the label last, which changes nothing with
  the combiner a random oracle; `SeedPRG.lean` covers the seed with SHAKE256's advantage as a
  named term. `OpenAno.lean`'s bound on ML-KEM-768's open anonymity still asks for a perfectly
  correct KEM. The quantum random oracle model is open (the paper says so). Note that
  Corollary 1's statement says "IND-CCA security of X-Wing" where its bound is on ANO-CCA

### C7. ML-KEM-1024 (suite `0x03`) is IND-CCA and anonymous

Draft: Security Considerations, "Anonymity of each suite".

Status: cited. The suite is built with `ERCSuite.ofCited`, so each property is its own assumption
and appears by name in every bound.

`mlkem1024SpecSuite` puts the same citations on FIPS 203's specification in `spec/kem`, with a
bound `delta` on the correctness error in place of perfect correctness. `mlkem1024ProgSuite`
carries them to the constant-time programs: its IND-CCA and ANO-CCA fields are the
specification's advantages plus `2 eps_dom` and `4 eps_dom`, and its correctness bound is
`delta + eps_dom` (`LinkMLKEM.lean`, from `mlkem_refines`, C11).

- Lean: `spec/vcvio/Privacy/XWing.lean` `mlkem1024Suite`; `spec/vcvio/Privacy/Suite.lean` `ERCSuite.ofCited` `SecModel.standard`; `spec/vcvio/Privacy/Unlinkability.lean` `unlinkabilityBound_ofCited`; `spec/vcvio/Privacy/SuiteErr.lean` `mlkem1024SuiteErr`; `spec/vcvio/Privacy/SpecSuites.lean` `mlkem1024SpecSuite` `mlkem1024ProgSuite` `mlkem_corrErr_le`; `spec/vcvio/Privacy/Link.lean` `refines_ind` `refines_ano` `refines_corr`; `spec/vcvio/Privacy/LinkMLKEM.lean` `mlkem_ind` `mlkem_ano` `mlkem_corr` `mlkemClosed` `specLengths`
- records: `2026-12-23-lean-spec-check.json`
- missing: Maram and Xagawa (ePrint 2022/1696) cover round-3 Kyber, not FIPS 203. For FIPS 203
  the draft relies on CRYPTREC-EX-3502-2025, Section 4, as ERC-8441 reports it, which holds under
  conditions (strong collision-freeness under chosen-ciphertext attack; a strongly
  disjoint-simulatable, correct K-PKE) that nothing here proves (see `trust-base.md`). `delta`
  is a hypothesis: FIPS 203 (Table 1) lists `2^-174.8` for ML-KEM-1024, and that it bounds
  `KEM.corrErr` of the specification is not proved. `eps_dom` (`mlkemEpsDom`) is a named term
  cited from FIPS 203, Appendix B (Table 4), which bounds by `2^-261` the probability that one
  matrix entry needs more than 5 SHAKE128 blocks; the step from that to `mlkemEpsDom` is not
  proved

### C8. The sealed note stays confidential

Draft: Section 6; the third row of the obligations table.

Status: open.

- code: `wallet/src/sap.rs`
- records: none beyond the vectors (`erc/assets/vectors/`)
- missing: a proof. `note_key` is a SHA3-256 digest of `ss`, and the note is ChaCha20-Poly1305
  under a fixed nonce, so reused sender randomness to one receiver repeats the key and nonce
  (Security Considerations, "Sender randomness")

## Implementation

### C9. The KEM programs' timing does not depend on secrets

Draft: Section 2.2 (SHOULD name an implementation verified for constant time); Security
Considerations, "Implementations".

Status: proved for the programs in the constant-time language, under the leakage model
`LeakModel.std`; tested for the Rust.

- Lean: `spec/kem/CT/Check.lean` `ct_sound` `ct_sound_noDeclass` `ct_sound_declassPub` `ConstantTime.of_checkPub`; `spec/kem/KemImpl/MLKEM.lean` `mlkem768_keygen_ct` `mlkem768_encaps_ct` `mlkem768_decaps_ct` `mlkem1024_keygen_ct` `mlkem1024_encaps_ct` `mlkem1024_decaps_ct` `mlkem1024_dkcheck_ct`; `spec/kem/KemImpl/XWing.lean` `xwing_keygen_ct` `xwing_encaps_ct` `xwing_decaps_ct`
- code: `spec/kem/rust/src/gen/mlkem768.rs` `spec/kem/rust/src/gen/mlkem1024.rs` `spec/kem/rust/src/gen/xwing.rs` `spec/kem/rust/src/ct.rs` `spec/kem/CT/EmitRust.lean`
- records: `2026-12-23-kem-ct-families.json` `2026-12-23-kem-ct-rust.json` `2026-12-23-kem-loop-bounds.json`
- missing: the printer is not verified (`seams.md`, S5); rustc and the value barriers are tested
  with memcheck on one input per operation, not proved (S6); WebAssembly gets `black_box`, which
  Rust documents as best effort. ML-KEM's sampler publishes one bit per matrix entry, set with
  probability 2^-261.24 (`spec/kem/KemImpl/MLKEM/Sample.lean`). The model leaves out speculation,
  power, caches below the exact index, and variable-time multipliers (`spec/kem/REVIEW.md`, item 1)

### C10. A sender's timing does not depend on whom it pays

Draft: Security Considerations, "Implementations", the second paragraph.

Status: proved for the encapsulation programs and for ML-KEM's encapsulation key check; not
covered for the wallet's own check on the X25519 part.

- Lean: `spec/kem/KemImpl/RecipientKey.lean` `mlkem768_encaps_keySecret_check` `mlkem768_encaps_trace` `mlkem1024_encaps_keySecret_check` `mlkem1024_encaps_trace` `xwing_encaps_keySecret_check` `xwing_encaps_trace` `mlkem768_ekcheck_keySecret` `mlkem768_ekcheck_trace` `mlkem1024_ekcheck_keySecret` `mlkem1024_ekcheck_trace`
- code: `spec/kem/rust/src/lib.rs` `wallet/src/suites/xwing.rs:71` `wallet/src/suites/xwing.rs:115`
- records: `2026-12-23-kem-ct-families.json`
- missing: the wallet's suite `0x01` refuses a key whose X25519 part is one of seven low-order
  points with `LOW_ORDER.contains`, a byte comparison that stops at the first difference, so its
  time depends on the receiver's key (`focus.md`). The trace theorems hold up to the sampler's
  bit (C9). The scanner's decapsulation reads its own key, which C9 covers

### C11. kem-ct computes ML-KEM-768, ML-KEM-1024 and X-Wing

Draft: Section 2 (FIPS 203; X-Wing draft-06, which the draft pins and the code follows).

Status: proved for the programs in the constant-time language, for ML-KEM-512, -768 and -1024 and
X-Wing, on every input where each entry of the matrix samples within 1,029 SHAKE128 blocks; tested
for the Rust.

- Lean: `spec/kem/KemImpl/Correct/Main.lean` `mlkem_refines` `xwing_refines`; `spec/kem/KemSpec/Refine.lean` `RefinesOn` `MatrixWithin` `domain` `det`
- code: `spec/kem/KemSpec/MLKEM.lean` `spec/kem/KemSpec/XWing.lean` `spec/kem/KemImpl/MLKEM.lean` `spec/kem/KemImpl/XWing.lean` `spec/kem/rust/tests` `wallet/src/bin/kemdiff.rs`
- records: `2026-12-23-kem-ct-families.json` `2026-12-23-kem-ct-rust.json` `2026-12-23-kem-differential.json`
- evidence: the Lean specifications and programs reproduce the vectors (liboqs, NIST ACVP, X-Wing
  draft-06 Appendix C). The Rust agrees with the Lean interpreter on 49 cases (the sender's
  prepared keys and X-Wing's combiner included), with the same vectors, and with libcrux on 1,000
  random rounds per KEM. The wallet's suites agree with Go's crypto/mlkem, BoringSSL and
  noble-post-quantum, and in process with SymCrypt, Jazzline and libcrux, on 1,000 or 1,001 cases
  per KEM, tampered ciphertexts and bad keys included
- proof: `mlkem_refines` says that the programs `progMLKEM p` return what `MLKEM.det p` returns
  (FIPS 203 Algorithms 16 to 18, with the randomness passed in as bytes), and `xwing_refines` says
  the same for `progXWing` and draft-06, on every input of the right lengths in the domain. The
  domain asks that each entry of the matrix get its 256 coefficients from the first 1,029 SHAKE128
  blocks, since the programs squeeze 5 blocks and then up to 1,024 more, one at a time
  (`spec/kem/KemImpl/MLKEM/Sample.lean`). With SHAKE128's output taken as uniform, an entry needs
  more than 5 blocks with probability 2^-261.24 and more than 1,029 with probability 2^-275,393.57
  (`2026-12-23-kem-loop-bounds.json`). Both theorems rest only on Lean's three standard axioms
  (`2026-12-23-kem-ct-families.json`). The proof runs through Keccak-f, the sponge, the codecs,
  the polynomial and NTT builders, SampleNTT, K-PKE and ML-KEM's internal algorithms, and X25519
  (`spec/kem/README.md`, "Functional correctness"). `spec/vcvio/Privacy/LinkMLKEM.lean` and
  `spec/vcvio/Privacy/LinkXWing.lean` use both theorems to carry the privacy bounds from the
  specifications to the programs (C5 to C7)
- missing: the specifications are written from the standards by hand (`seams.md`, S3), and the
  printer is not verified (S5), so the Rust is tested only

### C12. Input checks and implicit rejection

Draft: Section 2 ("Every ML-KEM encapsulation key MUST pass FIPS 203's encapsulation key check";
"Decapsulation of every suite rejects implicitly").

Status: proved for the programs in the constant-time language, for ML-KEM-512, -768 and -1024:
the two key checks compute FIPS 203's checks on every input, and they are constant time (C9);
tested for the Rust and the wallet.

- Lean: `spec/kem/KemImpl/Correct/MLKEMChecks.lean` `mlkem_inputChecks` `mlkem_ekCheck` `mlkem_dkCheck` `progCheckEk` `progCheckDk`; `spec/kem/KemSpec/MLKEM.lean` `checkEncapsKey` `checkDecapsInput`; `spec/kem/KemImpl/MLKEM.lean` `mlkem1024_ekcheck_ct` `mlkem1024_dkcheck_ct`
- code: `spec/kem/rust/src/lib.rs` `wallet/src/suites/xwing.rs:130` `wallet/src/suites/xwing.rs:157` `wallet/src/suites/mlkem1024.rs`
- records: `2026-12-23-kem-ct-families.json` `2026-12-23-kem-differential.json` `2026-12-23-kem-ct-rust.json`
- proof: `mlkem_inputChecks` says that the type checks on the lengths followed by `ekCheckProg` or
  `dkCheckProg` (`progCheckEk`, `progCheckDk`) return what the specification's `checkEncapsKey`
  (Section 7.2: the length and the modulus check) and `checkDecapsInput` (Section 7.3: the
  lengths of the ciphertext and the key, and the hash check) return, on every input.
  `mlkem_ekCheck` and `mlkem_dkCheck` give the programs' result on keys of the right length, i.e.
  1 if the check passes and 0 if not. The proofs run ByteDecode_12, ByteEncode_12 and SHA3-256
  through the lemmas under C11, and the three theorems rest only on Lean's three standard axioms
  (`2026-12-23-kem-ct-families.json`). Implicit rejection is part of `Decaps_internal` and of
  X-Wing's `Decapsulate`, which C11 proves the programs compute on its domain
- missing: the type checks on the lengths are the caller's, written by hand in Lean
  (`progCheckEk`, `progCheckDk`) and in `spec/kem/rust/src/lib.rs`, and the Rust printed from the
  programs is tested only (S5). Suite `0x01` maps a ciphertext whose X25519 part is a low-order
  point to 32 zero bytes, not to a pseudorandom value (`focus.md`). Section 2 allows this
  failure, and the value does not depend on the key, so it does not tell keys apart. The Lean
  model of X-Wing returns the combiner's output instead

### C13. Memory safety, panics and erasure

Draft: Section 2.2 (SHOULD name an implementation verified for memory safety).

Status: by construction and tested for kem-ct; not addressed for the wallet.

- code: `spec/kem/rust/src/ct.rs` `spec/kem/rust/src/lib.rs` `wallet/src/suites/xwing.rs` `wallet/src/suites/mlkem1024.rs` `wallet/src/demo.rs`
- records: `2026-12-23-kem-ct-rust.json` `2026-12-23-kem-ct-families.json`
- evidence: the generated code has no `unsafe`. Every index is bounds-checked, and the theorems
  make every index public, so a panic can come only from public data. `ct.rs` has three `unsafe`
  uses (the barrier and the volatile writes). Internal buffers are overwritten before each
  function returns. The C printed from the same programs ran under memcheck, AddressSanitizer and
  UBSan (`spec/kem/README.md`, "C and memcheck")
- missing: the wallet keeps secret keys as `Vec<u8>` values that are cloned and dropped without
  being overwritten, and `zeroize` is used only in `wallet/src/demo.rs`. Sender randomness comes
  from `rand::random()` (`wallet/src/wallet.rs:466`, `wallet/src/suite.rs:189`)

### C14. The wallet's bytes are the draft's

Draft: Sections 3, 6, 10.5 and 10.6; Test Cases.

Status: tested.

- code: `erc/assets/vectors` `wallet/src/bin/vectors.rs` `wallet/tests/vectors.rs` `wallet/tests/xwing_drafts.rs`
- records: `2026-12-23-wallet-cargo-test.json` `2026-12-23-vectors-regenerated.json` `2026-12-23-differential-trace.json` `2026-12-23-erc-behaviour-tests.json` `2026-12-23-e2e.json`
- missing: the vectors were generated by the wallet itself at `1f12ffc`, and no second
  implementation produced them. On `kem-ct` at `e2df343` the wallet's tests pass them, and at
  `2d0b411`, `24934bc` and `4e71682` regenerating them changes only their `commit` field
  (`2026-12-23-vectors-regenerated.json`). The differential trace against Lean runs on toy suites
  only (`seams.md`, S8)
