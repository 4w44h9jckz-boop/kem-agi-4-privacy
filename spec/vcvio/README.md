# spec/vcvio: the ERC's suite type and privacy terms, in VCVio

## TLDR;

In this README we describe a Lake package on [VCVio](https://github.com/Verified-zkEVM/VCV-io) at
`0ac1b41` (Lean 4.36.0, Mathlib through VCVio's pin) that imports the core model in `spec/lean`
and the byte-level specifications and programs of `spec/kem` by path. It follows Section 2.2 of
`erc/erc-agile-kem-suites.md`, which requires every suite's KEM to be IND-CCA and ANO-CCA with
published proofs.

We TL;DR:
- define the ERC's suite type, `ERCSuite`, and `ERCSuiteErr`, the same type with a bound on the
  KEM's correctness error in place of perfect correctness
- prove, in the classical random oracle model and from named assumptions, X-Wing's IND-CCA from
  either half and its ANO-CCA, and the route through ML-KEM-768 for any second KEM and a first
  KEM with a correctness error
- prove, in the same model and from named assumptions, receiver unlinkability for one payment,
  also against an adversary that queries the receivers' scans, and, by a hybrid over the
  payments, for `n` payments
- prove unlinkability for `n` payments on a pairwise channel whose key is established, from a PRF
  and with no KEM term, and for an opening payment with the `n` payments on the channel whose key
  it derives, the KEM's terms added once
- carry IND-CCA, ANO-CCA and correctness-error bounds from `spec/kem`'s specifications of ML-KEM
  and X-Wing to its programs, within a term `eps_dom` cited from FIPS 203, and show that X-Wing's
  specification is the hybrid over ML-KEM-768, X25519 on byte strings and SHA3-256
- build the ERC's suites on these specifications and programs, with SHAKE256's expansion of
  X-Wing's seed as a named generator term, and prove unlinkability for them
- prove salted FrodoKEM's IND-CCA and ANO-CCA in the classical random oracle model from decision
  LWE, with its correctness error a hypothesis
- cite ML-KEM's own IND-CCA and ANO-CCA as assumptions

The table under "Proved, assumed and open" gives each term's status, and `spec/TUTORIAL.md` walks
through the package for a reader new to Lean.

## Building and checking

```bash
cd spec/vcvio && lake update && lake build
```

```bash
python3 spec/check_spec.py "$(command -v lake)" --privacy
```

`lake update` fetches VCVio and Mathlib's prebuilt cache. `check_spec.py --privacy` builds the
package (`PrivacyChecks/Axioms.lean` fails the build if any declaration under `Privacy/` rests on
an axiom other than Lean's standard three), runs `Axioms.lean` and records the table of terms
below in `bench/results/`. The latest record is `bench/results/2026-12-23-lean-spec-check.json`,
at `e49eff1`, where every check passes. It lists 62 terms (51 proved, 9 assumed, 2 defined), and
each of the layer's 1,128 declarations rests only on Lean's standard axioms.
Note that no assumption is an `axiom` or a `sorry`.

## Files

| file | contents |
|---|---|
| `Privacy/Suite.lean` | a core KEM as a VCVio `KEMScheme`; the security model `SecModel`; `ERCSuite`; the list-level model on `ERCSuite`s |
| `Privacy/XWing.lean` | X25519 as a Diffie-Hellman KEM, the random-oracle hybrid and the same hybrid with a function combiner, ML-KEM-1024 as an `ERCSuite` |
| `Privacy/HybridINDCCA.lean` | the hybrid in X-Wing's shape, and its IND-CCA from the first half's, proved |
| `Privacy/HybridINDCCASecond.lean` | its IND-CCA from the second half's and the first half's C2PRI, proved |
| `Privacy/XWingROM.lean` | X-Wing's X25519 side, with a random oracle: IND-CCA from strong Diffie-Hellman and the first half's C2PRI, and the guessing term at most `q / \|F\|`, proved |
| `Privacy/XWingMLKEM.lean` | X-Wing's ML-KEM side, with a random oracle: IND-CCA from the first half's IND-CCA alone, and the guessing term at most `q / \|SS\|`, proved |
| `Privacy/XWingSuite.lean` | X-Wing as an `ERCSuite` in the random oracle model, its IND-CCA field proved from either half and its ANO-CCA field from `XWingANO.lean` |
| `Privacy/XWingErr.lean` | a core KEM's correctness error (`KEM.corrErr`); the hybrid's IND-CCA from its first half's, with a random oracle, for any second KEM and a first KEM with a correctness error, proved |
| `Privacy/XWingANOErr.lean` | the hybrid's ANO-CCA with a random oracle, for a second KEM whose ciphertext does not depend on the public key and a first KEM with a correctness error, proved |
| `Privacy/SuiteErr.lean` | `ERCSuiteErr`, the suite type with a bound on the correctness error, and X-Wing's suite on it for any such second KEM, proved |
| `Privacy/SeedPRG.lean` | key generation from a seed expanded by a pseudorandom generator: the IND-CCA and ANO-CCA hops to uniform coins, for any KEM and for the hybrid, proved |
| `Privacy/OpenAno.lean` | a KEM's open anonymity (`openAnoAdvantage`) from its IND-CCA, ANO-CCA and rejection pseudorandomness, proved; X-Wing's ANO-CCA with that bound in place |
| `Privacy/HybridANOCCA.lean` | key-revealing ANO-CCA from IND-CCA and ciphertext-only anonymity, for any KEM and for the hybrid, proved |
| `Privacy/AnoROM.lean` | the same split for any KEM that queries a random oracle, proved |
| `Privacy/XWingANO.lean` | X-Wing's ANO-CCA in the random oracle model, from its IND-CCA and its first half's anonymity, proved |
| `Privacy/XWingPCA.lean` | the same from its IND-CCA, its first half's anonymity with a plaintext-checking oracle (wANO-PCA) and a decapsulation-collision term, proved |
| `Privacy/MLKEMCollision.lean` | that collision term for ML-KEM, on VCVio's model of FIPS 203's internal algorithms, from the collision resistance of ML-KEM's shared-secret derivation, and X-Wing's ANO-CCA with it in place, proved |
| `Privacy/Unlinkability.lean` | SAP receiver unlinkability for one payment, proved for a suite's KEM in the standard model |
| `Privacy/UnlinkabilityROM.lean` | the same for a KEM that queries a random oracle, and for X-Wing's suite, proved |
| `Privacy/UnlinkabilityMulti.lean` | SAP receiver unlinkability for `n` payments to one of two receivers, `n` times the one-payment bound by a hybrid over the payments, in both models and for X-Wing's suite, proved |
| `Privacy/UnlinkabilityScan.lean` | SAP receiver unlinkability for one payment against an adversary that may also query either receiver's scan, proved for a suite's KEM in the standard model |
| `Privacy/UnlinkabilityScanROM.lean` | the same for a KEM that queries a random oracle, and for X-Wing's suite, proved |
| `Privacy/UnlinkabilityChannel.lean` | SAP receiver unlinkability for `n` payments on a pairwise channel whose key is established, from a PRF and `TweakHides`, standard model, proved |
| `Privacy/UnlinkabilityChannelOpen.lean` | SAP receiver unlinkability for an opening payment and the `n` payments on the pairwise channel whose key it derives, from the suite's KEM's IND-CCA and ANO-CCA, a PRF and `TweakHides`, standard model, the opening's and the channel's derivations two random oracles, proved |
| `Privacy/SaltedFO.lean` | salted FrodoKEM's transform as a KEM in the random oracle model; its key-revealing ANO-CCA from its IND-CCA and ciphertext-only anonymity, proved |
| `Privacy/FOTools.lean` | generic tools for those proofs: swapping independent draws, simulating one stateful handler by another through a randomized filling of its state, and a potential bound on a bad state |
| `Privacy/SaltedFOSim.lean`, `Privacy/SaltedFODecaps.lean` | salted FrodoKEM's decapsulation answered from the random oracle's table without the secret key, within `δ * (qG + qD) + γ * qD` in total variation, classical random oracle model, proved |
| `Privacy/SaltedFOCCA.lean` | salted FrodoKEM's IND-CCA from the encryption's IND-CPA, correctness error and spread, classical random oracle model, proved |
| `Privacy/SaltedFOANO.lean` | salted FrodoKEM's ciphertext-only and key-revealing anonymity from the encryption's pseudorandom ciphertexts, IND-CPA, correctness error and spread, classical random oracle model, proved |
| `Privacy/FrodoPKE.lean` | FrodoPKE over `ZMod q` with a uniform `A` and the error distribution the image of uniform 16-bit strings under a sampler; a decision-LWE game; the spread of encryption, at most `chiMax ^ (mbar * n)`, proved |
| `Privacy/FrodoLWE.lean` | FrodoPKE's IND-CPA and pseudorandom ciphertexts from decision LWE, and salted FrodoKEM's IND-CCA and ANO-CCA from decision LWE and the correctness error, classical random oracle model, proved |
| `Privacy/Toy.lean` | a toy family of `ERCSuite`s, and a measured swap into it (`SwapERC.lean`) |
| `Privacy/Link.lean` | two KEMs that agree on all but a set of key-generation coins: IND-CCA, ANO-CCA and correctness error within that set's probability, proved; core KEMs over fixed-length byte strings from `spec/kem`'s `DetKEM`s, and the bounds for a program that refines its specification |
| `Privacy/LinkMLKEM.lean` | ML-KEM-512, -768 and -1024: FIPS 203's internal algorithms and `spec/kem`'s programs as core KEMs, and the bounds from `mlkem_refines` |
| `Privacy/LinkXWing.lean` | the same for X-Wing from `xwing_refines`, and X-Wing's specification as the hybrid `hybridFn` over ML-KEM-768, X25519 on byte strings and SHA3-256 |
| `Privacy/SpecSuites.lean` | the ERC's suites on the specifications and the programs as `ERCSuiteErr`s, proved: X-Wing's specification with key generation from its seed (`xwingSpecSuite`), ML-KEM-1024's specification and programs, X25519 on byte strings as a second half, and the hybrid on ML-KEM-768's programs |
| `Privacy/UnlinkabilityErr.lean`, `Privacy/UnlinkabilityScanErr.lean` | SAP receiver unlinkability for one payment, for `n` payments and with a scan oracle, for an `ERCSuiteErr` in the standard model, proved |
| `Privacy/UnlinkabilitySpec.lean` | the same for the suites of `SpecSuites.lean`, X-Wing's in the random oracle model, proved |

## The suite type

`ERCSuite` bundles a KEM with explicit coins, its correctness, and its IND-CCA and ANO-CCA, in
VCVio's games `KEMScheme.IND_CCA_Game` and the key-revealing `KEMScheme.ANO_CCA_Game`. Each
property is an assumption's adversaries and advantage, a named reduction from the suite's game, a
slack term and the proved bound. A suite cannot be built without naming them. Note that nothing
checks that they hold. A cited property is its own assumption, through the identity reduction
(`ERCSuite.ofCited`), so its advantage appears by name in every bound built on the suite.

The games run in the suite's model, `SecModel`, i.e. the scheme, the oracles it may query besides
coins, and the runtime. `ofCited` uses the standard model. X-Wing uses the random oracle model,
where the scheme queries a random oracle for its combiner. A model carries a function `real` that
answers its oracles as the suite does, and three equations that make key generation,
encapsulation and decapsulation under `real` the suite's KEM. Thus a model can replace the suite's
hash by a random oracle, but cannot swap in another KEM.

## Proved, assumed and open

| term | status |
|---|---|
| a suite's correctness gives VCVio's perfect correctness of its KEM | proved |
| a suite's security terms are stated in a model (`SecModel`): the standard model, or one whose scheme also queries oracles, with equations that make the scheme the suite's KEM when its oracles are answered by the suite's functions | defined (`SecModel.standard`) |
| on lists of `ERCSuite`s, every payment under any deny lists is found, under the spending scheme chosen, and its key and note open | proved |
| X25519 (a DH KEM over a module) is correct | proved |
| X25519's ciphertext does not depend on the receiver's key; the ciphertext-only ANO-CPA experiment is the same computation for both keys | proved, no hardness assumption |
| X-Wing is correct if ML-KEM-768 is | proved |
| `hybridRO` with its oracle answered by the function `H` is `hybridFn` with combiner `H`, step for step (the equations of X-Wing's random-oracle model) | proved (`fn_keygen`, `fn_encaps`, `fn_decaps`, `xwingModel`) |
| ML-KEM's correctness | assumed (a hypothesis): perfect correctness of an abstract KEM (`xwingSuite`, `mlkem1024Suite`), or a bound `δ` on its correctness error `KEM.corrErr` (`xwingSuiteErr`, `mlkem1024SuiteErr`). FIPS 203 (Table 1) lists decryption failure rates of `2^-164.8` for ML-KEM-768 and `2^-174.8` for ML-KEM-1024; that these bound `corrErr` of an ML-KEM in the core model is not proved. `spec/kem` proves that its ML-KEM programs compute FIPS 203's algorithms, which gives neither property |
| ML-KEM-768's and ML-KEM-1024's IND-CCA and ANO-CCA | assumed, cited: FIPS 203 and HHK17; Maram and Xagawa (ePrint 2022/1696) and the FIPS 203 conditions of CRYPTREC-EX-3502-2025 |
| X-Wing's IND-CCA, the suite record's field, in the random oracle model | proved (`xwingSuite`, from `XWingROM.xwing_indcca_of_x25519` and `XWingROM.xwing_indcca_of_mlkem`), from either half: ML-KEM-768's IND-CCA alone, or X25519's strong Diffie-Hellman with ML-KEM-768's C2PRI; the slack is the larger guessing term, at most `max (q₁ / \|F\|) ((q₁ + q₂) / \|SS\|)` (`xwingSuite_ind_bound`); the oracle is classical |
| X-Wing's ANO-CCA, the suite record's field, in the random oracle model | proved (`xwingSuite`, from `XWingROM.xwing_anocca`), from X-Wing's IND-CCA and ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys (`openAnoAdvantage`), nothing on X25519; the oracle is classical. With `openAnoAdvantage` bounded as in the next row, it rests on X-Wing's IND-CCA and ML-KEM-768's IND-CCA, ANO-CCA and rejection pseudorandomness (`OpenAno.xwing_anocca_std`, and on the suite's terms `OpenAno.xwingSuite_ano_bound`). Bao and Pan (ePrint 2026/396, full version) prove it on paper in the classical random oracle model: from ML-KEM-768's IND-CCA, WCPR-CCA and weak anonymity (their Corollary 1), or, without ML-KEM-768's IND-CCA, from its wANO-PCA and C2PRI and X25519's strong Diffie-Hellman (Corollary 2) |
| X-Wing's ANO-CCA in the random oracle model from ML-KEM-768's wANO-PCA | proved (`XWingROM.xwing_anocca_pca`): at most `IND-CCA(redANOR true) + (DC(redDC true) + wANO-PCA(redPCA) + DC(redDC false)) + IND-CCA(redANOR false)`, nothing on X25519, the oracle classical. wANO-PCA (`pcaAdvantage`) is Bao and Pan's game in two stages, as the full distance. DC (`dcAdvantage`) is the probability that the reduction's decapsulation queries hold two distinct first-half pairs that decapsulate to one secret, each under the key it names; the next row bounds it for ML-KEM. The suite's ANO-CCA field keeps `XWingROM.xwing_anocca` |
| ML-KEM's decapsulation-collision term (`dcAdvantage`), for FIPS 203's internal algorithms with the primitives abstract, any parameter set | proved (`MLKEMColl.dc_bound`): at most `CR_keyFn(redCR B) + CR_hk(redKey) + 2 / 2^256`, CR being VCVio's `crAdvantage`. `keyFn` is ML-KEM's shared-secret derivation, the first half of `G(m, H(ek))` or `J(z, c)`, and `hk d` is `H(ek)` for the key generated from the seed `d`. Both are fixed functions, so their collision resistance is assumed against the named programs `redCR B` and `redKey`, not against every adversary. ML-KEM's correctness is not used. With the row above, X-Wing's ANO-CCA with ML-KEM as its first half is at most `IND-CCA(redANOR true) + IND-CCA(redANOR false) + wANO-PCA(redPCA) + CR_keyFn(redCR (redDC true)) + CR_keyFn(redCR (redDC false)) + 2 CR_hk(redKey) + 4 / 2^256` (`MLKEMColl.xwing_anocca_mlkem`) |
| ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys (`openAnoAdvantage`) | proved for any KEM of the core model with perfect correctness (`OpenAno.openAno_le`): at most `IND-CCA(redOI true) + RP(redOR true) + ANO-CCA(redOA) + RP(redOR false) + IND-CCA(redOI false)`, with IND-CCA and ANO-CCA VCVio's standard-model games, the ones cited for ML-KEM-768 above. Plain anonymity of the halves does not give X-Wing's: a first half that rejects with one fixed secret makes X-Wing linkable (`XWingANO.lean`'s header). Cited for ML-KEM-768 on paper: Bao and Pan's Theorem 4 (wANO-CCA*, the same game in one stage, half this distance), from K-PKE's OW-CPA and wANO-CPA, `J` a PRF, `G` a classical random oracle |
| ML-KEM-768's rejection pseudorandomness (`OpenAno.rpAdvantage`, RP above): an encapsulation under one key, decapsulated under another, looks uniform | assumed, cited, not proved: Bao and Pan's Theorem 6 (WCPR-CCA of ML-KEM-768), from a collision term for `H(pk)`, `J`'s PRF advantage and K-PKE's spread, `G` a classical random oracle. Their game has one stage and gives the bit, so carrying it over adds a term for decapsulation queries at `c*` before the challenge and a factor 2. `OpenAno.lean`'s KEM is abstract, and `MLKEMCollision.lean` uses its ML-KEM model only for the collision term, so none of it is proved here |
| a hybrid in X-Wing's shape is IND-CCA if its first half is correct and IND-CCA and the combiner is a one-point PRF keyed by the first half's secret, standard model | proved (`hybrid_indcca_of_first`), with three named reductions |
| the same hybrid is IND-CCA if its second half is correct and IND-CCA, its first half is correct and ciphertext second-preimage resistant (C2PRI), and the combiner keyed by the second half's secret is a one-point PRF, standard model | proved (`hybrid_indcca_of_second`), with four named reductions; false without C2PRI |
| X-Wing's X25519 side: `hybridRO` with a correct first half and X25519 is IND-CCA if X25519's strong Diffie-Hellman holds and the first half is C2PRI, the combiner a random oracle | proved (`XWingROM.xwing_indcca_of_x25519`), with two named reductions and a guessing term `preHit`; `preHit ≤ q / \|F\|` for `q` oracle and decapsulation queries before the challenge and a generator of order `\|F\|` is proved (`XWingROM.preHit_le`, `XWingROM.xwing_indcca_of_x25519_bound`); raw X25519 is not IND-CCA, so the row above does not cover it |
| X-Wing's ML-KEM side: `hybridRO` with a correct first half and X25519 is IND-CCA if the first half is, the combiner a classical random oracle, nothing assumed of X25519 | proved (`XWingROM.xwing_indcca_of_mlkem`), with one named reduction `redMLKEM` and a guessing term `mlHit`; `mlHit ≤ (q₁ + q₂) / \|SS\|` for `q₁` and `q₂` oracle and decapsulation queries before and after the challenge (`XWingROM.mlHit_le`, `XWingROM.xwing_indcca_of_mlkem_bound`) |
| a core KEM's correctness error (`KEM.corrErr`): the probability, over uniform key-generation and encapsulation coins, that decapsulation does not return the encapsulated secret; it is `0` for a correct KEM | defined and proved (`KEM.corrErr_eq`, `KEM.corrErr_eq_zero`) |
| the hybrid with any second KEM, the combiner a classical random oracle, is IND-CCA if its first half is, for a first half with correctness error `corrErr` | proved (`XWingErr.hyb_indcca_of_first`): at most `Adv1(redFirst A) + mlHit A + corrErr`, with `mlHit ≤ (q₁ + q₂) / \|SS₁\|` (`XWingErr.hyb_indcca_of_first_bound`); `corrErr` enters once, with no factor for the number of queries; nothing assumed of the second KEM. `XWingROM.xwing_indcca_of_mlkem`'s statement is its instance at X25519 with a correct first half (`XWingErr.xwing_indcca_of_mlkem'`) |
| the same hybrid's ANO-CCA, the combiner a classical random oracle, for a second KEM whose ciphertext does not depend on the public key (`KEM.CtIndep`, true of X25519) | proved (`XWingErr.hyb_anocca_of_first`): at most `(Adv1(redFirst A₁) + mlHit A₁ + corrErr) + openAnoAdvantage(redOpenG A) + (Adv1(redFirst A₀) + mlHit A₀ + corrErr)` for `A₁` and `A₀` the two IND-CCA reductions; `XWingROM.xwing_anocca`'s statement is its instance at X25519 (`XWingErr.xwing_anocca'`). False without `CtIndep`: a second KEM whose ciphertext contains its public key makes the hybrid linkable |
| X-Wing's suite record with a correctness error (`xwingSuiteErr`, an `ERCSuiteErr`), for any second KEM as above | proved: correctness error at most `δ₁ + δ₂` (`corrErr_hybridFn_le`), IND-CCA and ANO-CCA fields from the two rows above with `δ₁` in place of `corrErr`. Its IND-CCA field has only the route through the first half |
| key generation from a uniform seed expanded by a generator `G` (X-Wing's 32-byte seed and SHAKE256) | proved for any KEM whose key generation is a function of uniform coins, in the random oracle model or the standard model (`SeedPRG.seeded_indcca`, `SeedPRG.seeded_anocca`): the seeded advantage is at most the one with uniform coins plus `2 PRG(redPRGInd A)` for IND-CCA and `2 (PRG(redPRGAno₀ A) + PRG(redPRGAno₁ A))` for ANO-CCA; for the hybrid, added to the two bounds above (`SeedPRG.hybSeeded_indcca`, `SeedPRG.hybSeeded_anocca`). The generator's security (`prgAdvantage`) is assumed |
| for any KEM, key-revealing ANO-CCA is at most twice IND-CCA plus ciphertext-only anonymity | proved (`ano_of_ind_wano`), with the reduction `redANO` |
| the hybrid's key-revealing ANO-CCA from its first half's IND-CCA, the combiner's PRF assumption and the hybrid's ciphertext-only anonymity | proved (`hybrid_anocca_of_first`) |
| for any KEM that queries a random oracle, key-revealing ANO-CCA is at most twice IND-CCA plus ciphertext-only anonymity | proved (`AnoROM.ano_of_ind_wanoR`), with the reduction `AnoROM.redANOR` |
| the hybrid's ciphertext-only anonymity from its halves' (Bao and Pan's structure) | proved for X-Wing in the random oracle model, from the first half's `openAnoAdvantage` (`XWingROM.wano_eq`), or from its wANO-PCA and a decapsulation-collision term (`XWingROM.xwing_wano_pca`). Bao and Pan's Lemma 3 bounds it from wANO-PCA of both halves with no collision term; the reduction here needs one. In the standard model, with a PRF combiner, stated, not proved |
| SAP receiver unlinkability for one payment, the derivations a random oracle: at most `IND-CCA(redInd true) + IND-CCA(redInd false) + 2 (q₁ + q₂) / \|SS\| + ANO-CCA(redAno)` for `q₁` and `q₂` derivation queries | proved (`unlinkability`) for a suite's KEM in the standard model, when the tweak hides the spending key (`TweakHides`), which follows from the tweaks acting transitively on the spending keys (`tweakHides_of_transitive`); on the suite's own terms for ML-KEM-1024's and the toy suites (`unlinkabilityBound_ofCited`) |
| the same bound for a KEM that queries a random oracle, every advantage in the random oracle model, the reductions passing the adversary's oracle queries through | proved (`UnlinkROM.unlinkabilityR`) for a KEM whose key generation makes no oracle query, under `TweakHides`; for X-Wing's suite with the combiner as the oracle (`UnlinkROM.xwing_unlinkability`), and on the suite's own terms, through its `ind_cca` and `ano_cca` fields (`UnlinkROM.xwingSuite_unlinkability`); the oracle is classical |
| SAP receiver unlinkability for `n` payments to one of two receivers: at most the sum over `i < n` of the one-payment bound for the reduction `redHyb A n i`, each term with `Q + n - 1` derivation queries for an adversary that makes `Q` in all | proved (`UnlinkMulti.multi_unlinkability`, and as `n` times a one-payment bound `UnlinkMulti.multi_le_mul`) for a suite's KEM in the standard model, from `unlinkability` with its assumptions and no other; on the suite's own terms for the cited suites (`UnlinkMulti.multi_unlinkability_ofCited`); in the random oracle model from `unlinkabilityR` (`UnlinkMulti.multi_unlinkabilityR`, `UnlinkMulti.multi_le_mulR`), and for X-Wing's suite (`UnlinkMulti.xwing_multi_unlinkability`, `UnlinkMulti.xwingSuite_multi_unlinkability`). No scanning oracle; the oracle is classical |
| SAP receiver unlinkability for one payment with a scan oracle for either receiver, scans of the challenge ciphertext refused after the challenge: at most `IND-CCA(redIndS true) + IND-CCA(redIndS false) + 2 (q₁ + q₂ + qs₁ + qs₂) / \|SS\| + ANO-CCA(redAnoS)` for `qs₁` and `qs₂` scan queries beside `q₁` and `q₂` derivation queries | proved (`UnlinkScan.scan_unlinkability`) for a suite's KEM in the standard model, under `TweakHides`; on the suite's own terms for the cited suites (`UnlinkScan.scanUnlinkabilityBound_ofCited`); in the random oracle model (`UnlinkScan.scan_unlinkabilityR`) and for X-Wing's suite (`UnlinkScan.xwing_scan_unlinkability`, `UnlinkScan.xwingSuite_scan_unlinkability`). One payment; the oracle is classical |
| SAP receiver unlinkability for `n` payments on a pairwise channel with an established key `k`, uniform and independent, each payment's stream secret `F k x` at an input `x` (label and counter) the adversary names, inputs distinct: at most `PRF(redPRF true) + PRF(redPRF false) + (2 n Q + n (n - 1)) / \|SS\|` for an adversary making `Q` derivation queries | proved (`UnlinkChannel.chan_unlinkability`) for an abstract PRF `F` in the standard model, under `TweakHides`; the PRF term once for the channel and no KEM term; at most `PRF + PRF + 2 n q / \|SS\|` with `q = Q + n` (`UnlinkChannel.chan_unlinkability_le`). The `n (n - 1) / \|SS\|` term is the probability that two of the channel's secrets collide. With the hash a random oracle, `H(k, ·)` for a uniform `k` is a PRF with advantage at most `qH / \|K\|` against a distinguisher that makes `qH` hash queries (`UnlinkChannel.romPrf_le`). Not proved: the channel game with the adversary given the hash, and the deployed tweak range `[1, N - 1]`, which would add at most `n / (N - 1)`. The key derived from the opening payment is the next row |
| SAP receiver unlinkability for an opening payment to the receiver a hidden bit picks and `n` payments on the channel whose key `k` the opening's oracle derives from the KEM's shared secret, each payment's stream secret `F k x` at an input `x` the adversary names, inputs distinct: at most `IND-CCA(redIndO true) + IND-CCA(redIndO false) + 2 q_O / \|SS_kem\| + PRF(redPRF (chanOf true true)) + PRF(redPRF (chanOf false false)) + (2 n Q + n (n - 1)) / \|SS\| + ANO-CCA(redAnoO)` for an adversary making `q_O` queries to the opening's oracle and `Q` channel derivation queries | proved (`UnlinkChannelOpen.open_chan_unlinkability`) for the suite's KEM in the standard model and an abstract PRF `F`, under `TweakHides`; the KEM terms once, whatever `n` is. For each receiver, the opening and the `n` payments are within `IND-CCA + q_O / \|SS_kem\| + PRF` and the guessing term of payments with fresh tweaks and view tags (`UnlinkChannelOpen.open_real_or_fresh`). The drafts derive the opening's tweak and view tag and those of the channel payments with one hash under the same labels, and the model keeps the two oracles apart, a modeling simplification. Not proved: the KEM with its combiner as a random oracle, the two derivations as one oracle, the range-checked tweak, and the adversary given the hash behind `F` |
| salted FrodoKEM's transform (`SaltedFO.saltedFO`, an abstract model of `spec/kem/KemSpec/Frodo.lean`'s encapsulation): key-revealing ANO-CCA at most twice IND-CCA plus ciphertext-only anonymity, random oracle model | proved (`SaltedFO.saltedFO_ano`) |
| salted FrodoKEM's decapsulation from the oracle's table without the secret key, at a key pair where decryption of an encryption with uniform coins fails with probability at most `δ` and encryption with uniform coins hits any fixed ciphertext with probability at most `γ`: within `δ * (qG + qD) + γ * qD` in total variation for `qG` queries at `(pk, u, salt)` points and `qD` decapsulation queries, classical random oracle model; over a key generation `γ`-spread at every key pair, with `δ` the expected correctness error (`expCorrErr`) | proved (`SaltedFO.decaps_sim`, `SaltedFO.decaps_sim_kg`) |
| salted FrodoKEM's IND-CCA over an encryption that is delta-correct (`expCorrErr` at most delta) and gamma-spread, for an adversary whose two phases make `qG1`, `qH1`, `qD1` and `qG2`, `qH2`, `qD2` queries to the first oracle, the second oracle and decapsulation: at most `2 * (delta * (qG1 + 1 + qG2 + qD1 + qD2) + gamma * (qD1 + qD2)) + 2 * (IND-CPA(cpaRed B) + (qG1 + qG2) / \|Msg\| + (qH1 + qD1 + qH2 + qD2) / \|Seed\|)`, classical random oracle model | proved (`SaltedFO.saltedFO_indcca`), with the reduction `SaltedFO.cpaRed` to the encryption's one-time IND-CPA (`SaltedFO.cpaAdvantage`) |
| salted FrodoKEM's ciphertext-only anonymity over the same encryption, for an anonymity adversary whose two phases make `qG1`, `qH1`, `qD1` and `qG2`, `qH2`, `qD2` queries to the first oracle, the second oracle and decapsulation under either key: with `qG = qG1 + qD1 + qG2 + qD2`, `qD = qD1 + qD2` and `qH = qH1 + 2 * qD1 + qH2 + 2 * qD2`, at most `2 * (delta * (qG + 1 + qD) + gamma * qD) + 2 * (delta * (qG + qD) + gamma * qD) + 2 * (qG / \|Msg\| + qH / \|Seed\|)` plus, for each bit `b`, `IND-CPA(cpaRed (redANOR b A)) + PRCT(prctRed (redANOR b A))`, classical random oracle model | proved (`SaltedFO.saltedFO_wano`), with the reduction `SaltedFO.prctRed` to the encryption's pseudorandom ciphertexts (`SaltedFO.prctAdvantage`); IND-CPA is at most two such advantages (`SaltedFO.cpa_le_prct`) |
| salted FrodoKEM's key-revealing ANO-CCA under the same hypotheses: at most `6 * (delta * (qG + 1 + qD) + gamma * qD) + 2 * (delta * (qG + qD) + gamma * qD) + 6 * (qG / \|Msg\| + qH / \|Seed\|)` plus, for each bit `b`, `3 * IND-CPA(cpaRed (redANOR b A)) + PRCT(prctRed (redANOR b A))`, classical random oracle model | proved (`SaltedFO.saltedFO_ano_bound`): `SaltedFO.saltedFO_ano` with its three terms bounded |
| FrodoPKE (`FrodoPKE.kg`, `FrodoPKE.enc`, `FrodoPKE.dec`: `spec/kem/KemSpec/Frodo.lean`'s PKE over `ZMod q`, with `A` uniform and `χ` the image of a uniform 16-bit string under a sampler `smp`) is gamma-spread with `gamma = chiMax smp ^ (mbar * n)`, `χ`'s largest probability to the power `mbar * n` | proved (`FrodoPKE.enc_spread`); computed, not proved: `chiMax = 9288/65536` for FrodoKEM-640's table, so `gamma ≤ 2^-14432`, and `11278/65536` and `18286/65536` for FrodoKEM-976 and -1344, so `gamma` below `2^-19822` and `2^-19800` |
| FrodoPKE's pseudorandom ciphertexts and one-time IND-CPA from decision LWE, with LWE1 for `n` samples and `nbar` secrets of dimension `n` and LWE2 for `n + nbar` samples and `mbar` secrets, `A` uniform and secrets and errors from `χ`: `PRCT(A) ≤ LWE1(keyRed A true) + LWE2(ctRed A) + LWE1(keyRed A false)` and `IND-CPA(A) ≤ LWE1(keyRed A_t true) + LWE2(ctRed A_t) + LWE2(ctRed A_f) + LWE1(keyRed A_f true)`, `A_b` the adversary that keeps message `b` | proved (`FrodoPKE.prct_le_lwe`, `FrodoPKE.cpa_le_lwe`), the reductions `keyRed` and `ctRed` written as VCVio programs that use only their samples and the public sampler |
| salted FrodoKEM (`saltedFO` over FrodoPKE): IND-CCA and key-revealing ANO-CCA with gamma `chiMax ^ (mbar * n)` and the IND-CPA and PRCT terms replaced by the LWE terms above (`cpaLWE`, `prctLWE`), classical random oracle model, for a correctness error at most delta | proved (`FrodoPKE.saltedFrodo_indcca`, `FrodoPKE.saltedFrodo_ano`): they rest on decision LWE and delta alone |
| FrodoPKE's correctness error delta (`expCorrErr`), the expansion of `A` from `seedA`, the hardness of decision LWE, and `saltedFO`'s correctness | delta assumed, cited, not proved: a hypothesis of the theorems above; the FrodoKEM specification reports decryption failure probabilities `2^-138.7`, `2^-199.6` and `2^-252.5` for FrodoKEM-640, -976 and -1344. `A` is taken as uniform, as FrodoKEM's own argument treats its expansion; LWE's advantages are terms of the bounds; `saltedFO`'s correctness is not stated |
| two core KEMs that agree on a set `Good` of key-generation coins, `ε = Pr[coins ∉ Good]`: the IND-CCA and ANO-CCA games within `ε` and `2ε` in total variation; VCVio's advantages, a bias `2 \|Pr[win] - 1/2\|`, within `2ε` and `4ε`; correctness errors within `ε` | proved (`Link.ind_etv`, `Link.ano_etv`, `Link.ind_transfer`, `Link.ano_transfer`, `Link.corr_transfer`) |
| a program that refines a specification (`KemSpec.RefinesOn`) on a domain that the specification's key generation keeps (`Link.Closed`), both as core KEMs over byte strings of fixed lengths with uniform coins: IND-CCA advantages within `2 epsDom`, ANO-CCA within `4 epsDom`, correctness errors within `epsDom`, the probability that uniform key-generation coins fall outside the domain | proved (`Link.refines_ind`, `Link.refines_ano`, `Link.refines_corr`) |
| `spec/kem`'s ML-KEM-512, -768, -1024 and X-Wing programs against their specifications, as core KEMs over byte strings: IND-CCA advantages within `2 eps_dom`, ANO-CCA within `4 eps_dom`, correctness errors within `eps_dom` | proved (`Link.mlkem_ind`, `Link.mlkem_ano`, `Link.mlkem_corr`, `Link.xwing_ind`, `Link.xwing_ano`, `Link.xwing_corr`) from `mlkem_refines` and `xwing_refines`, the specifications' output lengths and their domains kept by key generation proved here |
| `eps_dom`: the probability that uniform coins give a matrix seed for which SampleNTT needs more than 1029 SHAKE128 blocks (`Link.mlkemEpsDom p`, `Link.xwingEpsDom`) | assumed, cited: FIPS 203, Appendix B (Table 4), which bounds by `2^-261` the probability that one entry needs more than 5 blocks; a named term, not proved |
| X-Wing's specification (`KemSpec.XWing.det`) is `hybridFn` over ML-KEM-768's specification, X25519 on byte strings and SHA3-256 with X-Wing's label, the seed's SHAKE256 expansion giving the halves' key-generation coins | proved (`Link.xwing_keyGen_eq_hybrid`, `Link.xwing_encaps_eq_hybrid`, `Link.xwing_decaps_eq_hybrid`) |
| X25519 on byte strings (`Link.x25519KEM`): its ciphertext `X25519(e, 9)` does not depend on the receiver's key (`KEM.CtIndep`) | proved (`SpecSuites.x25519KEM_ctIndep`); its correctness (RFC 7748) is not proved and enters only the correctness bound, as a hypothesis `δ₂` |
| a hybrid with both halves' key-generation coins computed by a generator `G`, as an `ERCSuiteErr` in the random oracle model (`SpecSuites.hybSeedSuiteErr`) | proved: correctness bound `δ₁ + δ₂ + prgAdvantage G (corrPRG ...)` (`corrErr_hybridSeedFn_le`), IND-CCA and ANO-CCA fields from `SeedPRG.hybSeeded_indcca` and `SeedPRG.hybSeeded_anocca` |
| X-Wing's specification as an `ERCSuiteErr` (`SpecSuites.xwingSpecSuite`, suite `0x01`): ML-KEM-768's specification, X25519 on byte strings, SHA3-256 as the random oracle, key generation from the 32-byte seed by SHAKE256 | proved: its algorithms are `XWing.det`'s (`xwingSeeded_keyGen_spec`, `xwingSeeded_encaps_spec`, `xwingSeeded_decaps_spec`), and its generator term is SHAKE256's advantage (`prgAdvantage_xwingSeedG`). Its correctness bound is `δ₁ + δ₂ + prgAdvantage`; `δ₁ + δ₂` does not follow from the hypotheses (below) |
| ML-KEM-1024 on FIPS 203's specification and on `spec/kem`'s programs as `ERCSuiteErr`s (`SpecSuites.mlkem1024SpecSuite`, `SpecSuites.mlkem1024ProgSuite`) | proved: the programs' IND-CCA and ANO-CCA fields are the specification's advantages plus `2 eps_dom` and `4 eps_dom`, their correctness bound `δ + eps_dom`; the specification's IND-CCA and ANO-CCA are cited |
| the hybrid on ML-KEM-768's programs and X25519 on byte strings, the combiner a random oracle | proved (`SpecSuites.xwingProg_indcca`, `SpecSuites.xwingProg_anocca`): the specification's ML-KEM-768 terms plus `2 eps_dom` for IND-CCA and `4 eps_dom` for open anonymity, and `δ₁ + eps_dom` for the correctness error |
| the correctness errors of the specifications: ML-KEM-768 at most `δ₁`, ML-KEM-1024 at most `δ`, X25519 on byte strings at most `δ₂` | assumed (hypotheses of `SpecSuites.lean`'s suites); FIPS 203 (Table 1) lists `2^-164.8` and `2^-174.8`, cited, not proved; `δ₂ = 0` if `x25519KEM.Correct` |
| SHAKE256 as a pseudorandom generator from a uniform 32-byte seed to the 96 bytes of X-Wing's key coins | assumed: the named term `SeedPRG.prgAdvantage`, which nothing here proves |
| SAP receiver unlinkability for one payment, for `n` payments and with a scan oracle, for an `ERCSuiteErr` in the standard model | proved (`UnlinkErr.unlinkability`, `UnlinkErr.multi_unlinkability`, `UnlinkErr.scan_unlinkability`), with the bounds of the `ERCSuite` theorems; the correctness error does not enter |
| SAP receiver unlinkability for `xwingSpecSuite` in the random oracle model, and for `mlkem1024SpecSuite` and `mlkem1024ProgSuite` in the standard model: one payment, `n` payments and with a scan oracle | proved on the suites' own terms (`Privacy/UnlinkabilitySpec.lean`); for the programs also on the specification's advantages (`mlkem1024ProgSuite_unlinkability_spec`) |

Note that the proofs of `XWing*.lean` leave out the curve and its encodings (X25519 is a module
over `F` with a generator `g`), and `SpecSuites.lean` takes X25519 on byte strings from
`spec/kem` with its correctness a hypothesis. Every proof leaves out SHA3-256 itself (a function,
or a random oracle). ML-KEM's decryption failures are a correctness error `corrErr` in
`XWingErr.lean`, `XWingANOErr.lean`, `SuiteErr.lean`, `SeedPRG.lean`, `SpecSuites.lean` and the
unlinkability theorems for `ERCSuiteErr`, and elsewhere perfect correctness stands in for them
where correctness is used.
`MLKEMCollision.lean` models ML-KEM's internal algorithms but keeps SHA-3, SHAKE and the encoding
abstract. The random oracle is classical. A quantum adversary may query SHA3-256 in superposition,
i.e. the quantum random oracle model, which is not modeled.

## The hybrid's IND-CCA from either half, standard model

`Privacy/HybridINDCCA.lean` defines `hybridKEM`, whose key is `F ss₁ (ss₂, c₂, pk₂)`: X-Wing's
shape, with `F` for its labeled SHA3-256 keyed by ML-KEM-768's secret.
`hybrid_indcca_of_first` proves, for every IND-CCA adversary `A`:

```
Adv(A) ≤ Adv₁(redFirst true A) + prfAdvantage F (redPRF A) + Adv₁(redFirst false A)
```

Here `Adv₁` is the first half's IND-CCA advantage and `prfAdvantage` the combiner's one-point
pseudorandomness, which standard PRF security implies. The proof is four equalities of output
distributions and two triangle inequalities. It uses the first half's perfect correctness and
nothing about the second half, and `spec/TUTORIAL.md`, section 10, walks through it.

The combiner does not read the first half's ciphertext, so the other direction also needs the
first half's C2PRI. `Privacy/HybridINDCCASecond.lean` proves it (`hybrid_indcca_of_second`):

```
Adv(A) ≤ Adv₂(redSecond true A) + prfAdvantage (combSecond F) (redPRFSecond A)
         + c2priAdvantage K₁ (redC2PRI A) + Adv₂(redSecond false A)
```

Here `combSecond F` is the combiner keyed by the second half's secret, and `c2priAdvantage` asks,
given both keys and an honest `c₁*`, for `c₁' ≠ c₁*` with the same shared secret. The C2PRI term
comes from an identical-until-bad step: a recording oracle (`flagImpl`) keeps the bad query, and
VCVio's `prEvent_simulateQ_run_and_not_bad_eq` and `measureETVDist_map_le_prEvent_of_agree` bound
the distance. The first half's IND-CCA is not assumed.

Note that neither theorem reaches X-Wing as built. `xwingSuite`'s combiner is a random oracle on
X-Wing's input, not a PRF keyed by one half's secret, and X-Wing's X25519 half is a raw
Diffie-Hellman KEM, which is not IND-CCA: decapsulating `2 • c*` returns `2 • ss*`. The second
theorem covers a second half that is IND-CCA on its own, e.g. a hashed Diffie-Hellman KEM.

## X-Wing in the random oracle model

`Privacy/XWingROM.lean` takes `hybridRO` with a first half `K₁` and the Diffie-Hellman KEM, the
key `H (ss₁, ss₂, c₂, pk₂)` with `H` VCVio's lazily sampled random oracle. The X25519 side
(`XWingROM.xwing_indcca_of_x25519`):

```
Adv(A) ≤ preHit A + strongDHAdvantage (redSDH A) + c2priAdvantage K₁ (redC2PRIrom A)
```

Here `strongDHAdvantage` is X25519's strong Diffie-Hellman problem: given `x • g`, `y • g` and an
oracle that says whether `B = x • A`, output `(x * y) • g`. `preHit A` is the chance that the
adversary asks for the challenge's input `(ss₁*, x • Y, Y, X)` before the challenge exists. The
only hypothesis is the first half's perfect correctness. The proof goes as follows:
- `hop`: the game's two experiments differ only in the oracle's answer at the challenge input, so
  VCVio's programming lemma bounds their distance by the chance that a middle game ends with that
  input in the table
- `mid_le_flag`: that needs `preHit`, or a later query that a recording oracle (`flagR`) stores:
  a group element, or a decapsulation query `(c₁, Y)` with `c₁ ≠ c₁*` and the same first-half
  secret
- `flag_ro_le`: a stored group element answers strong Diffie-Hellman. `redSDH` plays without `x`
  and answers queries from a table keyed by `(ss₁, c₂)`, kept consistent by the decision oracle;
  `pre_proj` and `post_proj` prove these are the real oracle's answers
- `flag_dec_le`: a stored ciphertext is a second preimage of `c₁*`, which `redC2PRIrom` outputs
- `preHit_le`: with at most `q` counted queries before the challenge (VCVio's `IsQueryBoundP`,
  coin flips not counted) and `r ↦ r • g` injective, `preHit A ≤ q / |F|`. Each query adds at most
  one table entry (`pre_step`, `pre_keys`), and only `q` values of `r` can land on them (`hit_le`).
  `xwing_indcca_of_x25519_bound` puts `q / |F|` in place of `preHit A`

On the other hand, the ML-KEM side, in `Privacy/XWingMLKEM.lean` (`XWingROM.xwing_indcca_of_mlkem`),
assumes nothing of X25519, which a quantum adversary breaks:

```
Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redMLKEM A) + mlHit A
```

- `hop` bounds the advantage by the chance that the middle game ends with `(ss₁*, r • X, r • g, X)`
  in the table
- `redMLKEM` plays the middle game around its own challenge `(c₁*, k)`: it draws the X25519 key and
  `r`, samples the oracle lazily, and answers decapsulation with its own oracle, or with `k` at
  `c₁*`. With `k` real its game is the middle game (`ml_real`); with `k` uniform the chance is
  `mlHit A`
- with `k = u` uniform, VCVio's `HiddenSeed` lemma `prEvent_realImpl_le_add_mul` treats `(u, p)`
  as a derivation under a hidden seed (`seedEnc`) and bounds the event by an ideal game's plus
  `q / |SS|` for `q₁ + q₂` queries (`hsGame_bound`). In the ideal game the event has probability
  zero (`hs_ideal`)
- `mlHit_le` and `xwing_indcca_of_mlkem_bound` put `(q₁ + q₂) / |SS|` in place of `mlHit A`

## X-Wing's suite record

`Privacy/XWingSuite.lean` builds `xwingSuite`, suite `0x01`. Its KEM is
`hybridFn M (dhKEM F g) Key H` from `XWing.lean`: the key is `H (ss₁, ss₂, c₂, pk₂)` with `H` a
function standing for SHA3-256, and the secret key keeps X25519's public key, as X-Wing's does. Its
correctness follows from ML-KEM-768's and X25519's (`hybridFn_correct`). Its model, `xwingModel`,
runs `xwingRO` under `ProbCompRuntime.rom`, and `fn_keygen`, `fn_encaps` and `fn_decaps` prove that
`xwingRO` with its oracle answered by `H` is `hybridFn`. Its IND-CCA field:

```
Adv(A) ≤ min (strongDHAdvantage (redSDH A) + c2priAdvantage M (redC2PRIrom A))
             (Adv^{IND-CCA}_M (redMLKEM A))
         + max (preHit A) (mlHit A)
```

The assumption is a triple of problems, X25519's strong Diffie-Hellman, ML-KEM-768's C2PRI and
ML-KEM-768's IND-CCA, with one reduction each, and its advantage is the smaller route's, so the
bound is small if either half holds. `min_add_le_add_max` gives this form, and
`xwingSuite_ind_bound` replaces the slack by `max (q₁ / |F|) ((q₁ + q₂) / |SS|)`. Its ANO-CCA field
is proved in the same model (`XWingANO.lean`):

```
ANO-CCA(A) ≤ IND-CCA(redANOR true A) + openAnoAdvantage (redOpen A) + IND-CCA(redANOR false A)
```

X-Wing's ciphertext is `(c₁, r • g)`, and `r • g` does not depend on the receiver, so only `c₁` can
tell the two keys apart. `redOpen` plays the first half's anonymity game and answers X-Wing's
decapsulation queries from its own oracle and a lazily sampled cache. A query `(j, (c₁*, c₂))`
with the challenge's `c₁*` needs the first half's decapsulation of `c₁*` under both keys, which
VCVio's anonymity game refuses, so the first half's assumption is `openAnoAdvantage`, which
answers it. `OpenAno.lean` bounds `openAnoAdvantage` in turn (next section).

`XWingPCA.lean` asks less of the first half: anonymity with a plaintext-checking oracle under
either key and nothing refused (`pcaAdvantage`, Bao and Pan's wANO-PCA), plus a collision term
(`XWingROM.xwing_anocca_pca`):

```
ANO-CCA(A) ≤ IND-CCA(redANOR true A)
             + (dcAdvantage (redDC A true) + pcaAdvantage (redPCA A) + dcAdvantage (redDC A false))
             + IND-CCA(redANOR false A)
```

`redPCA` keeps the oracle points and the decapsulation queries it has answered, and links a new
one to the other table by plaintext checks. It links two decapsulation queries to each other only
when they are the same query, so two different queries with one oracle point get independent
answers where X-Wing's oracle gives one. Such a pair is a decapsulation collision of the first
half, and VCVio's identical-until-bad lemma charges it to `dcAdvantage`: the probability that
`redDC`, which runs the same simulation, lists two distinct first-half pairs that decapsulate to
one secret. The term counts collisions under either key.

`MLKEMCollision.lean` bounds that term for ML-KEM, on VCVio's model of FIPS 203's internal
algorithms with the encoding and the primitives `G`, `H`, `J` abstract (`MLKEMColl.mlkem`).
Decapsulation computes one function, `keyFn`, of one input: `(m', H(ek))` when re-encryption
returns the ciphertext and `(z, c)` otherwise, and `keyFn` gives the first half of `G(m', H(ek))`
or `J(z, c)` (`MLKEMColl.decaps_eq`). Under one key different ciphertexts give different inputs,
and under two keys equal inputs need equal `H(ek)` or equal `z`. Thus two pairs with one
decapsulation give a collision of `keyFn`, or two keys that share `H(ek)` or `z`
(`MLKEMColl.collides_imp`), and

```
dcAdvantage B ≤ crAdvantage keyFn (redCR B) + crAdvantage hk redKey + 2 / 2^256
```

(`MLKEMColl.dc_bound`). Here `redCR B` runs `B` on two fresh key pairs and returns the first two
distinct inputs in its list with one `keyFn` value. `redKey` returns the seeds `d` of two fresh
key pairs, so its term is the chance that two honest keys with different seeds hash alike. Last,
`2 / 2^256` is the chance that the seeds `d` or `z` repeat. `MLKEMColl.xwing_anocca_mlkem` puts
the bound into `xwing_anocca_pca`.

Thus X-Wing's anonymity has two machine-checked routes, both from X-Wing's IND-CCA with nothing on
X25519, in the classical random oracle model:
- the first, which the suite's field uses, takes ML-KEM-768's open anonymity, which `OpenAno.lean`
  bounds by its IND-CCA, ANO-CCA and rejection pseudorandomness for a perfectly correct KEM, and
  which Bao and Pan prove on paper (their Theorem 4)
- the second takes ML-KEM's wANO-PCA, as Bao and Pan's Corollary 2 does, and the collision
  resistance of `keyFn` and `hk`. It uses neither ML-KEM's correctness nor its rejection
  pseudorandomness

The unlinkability game of `Unlinkability.lean` runs the suite's KEM with `H` as a function;
`UnlinkabilityROM.lean` runs it in the random oracle model and covers X-Wing.

## A correctness error, any second KEM, and seeded key generation

`Privacy/XWingErr.lean` defines a core KEM's correctness error, `KEM.corrErr`: the probability,
over uniform key-generation and encapsulation coins, that decapsulation does not return the
encapsulated secret. It is the probability that VCVio's correctness experiment outputs `false`
(`KEM.corrErr_eq`), and `0` for a correct KEM (`KEM.corrErr_eq_zero`). The file proves the route
of `XWingMLKEM.lean` for `XWingErr.hybRO K₁ K₂ Key`, `hybridRO` with any core KEM `K₂` as its
second half (`XWingErr.hyb_indcca_of_first`):

```
Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redFirst A) + mlHit A + K₁.corrErr
```

Here `redFirst` draws `K₂`'s coins itself and answers its decapsulation with `K₂.decaps`. The only
use of the first half's correctness is in answering decapsulation queries that reuse the
challenge's `c₁*`, which the reduction answers with its challenge key and the game with
`decaps(c₁*)`. All of them read that one value, so the error enters once, with factor 1
(`XWingErr.ml_real_le`). Nothing is assumed of `K₂`. `xwingRO` is `hybRO K₁ (dhKEM F g) Key` by
definition, and `XWingErr.xwing_indcca_of_mlkem'` derives `XWingROM.xwing_indcca_of_mlkem`'s
statement from the theorem.

`Privacy/XWingANOErr.lean` does the same for ANO-CCA (`XWingErr.hyb_anocca`,
`XWingErr.hyb_anocca_of_first`), with `K₂.CtIndep`: `K₂`'s ciphertext does not depend on the public
key, as X25519's `r • g` does not. The reduction `redOpenG` then computes the challenge's second
ciphertext from its own coins under either key. Without `CtIndep` the bound is false: if `K₂`'s
ciphertext contains its public key, comparing it with the two keys wins the anonymity game.

```
ANO-CCA(A) ≤ (Adv1(redFirst A₁) + mlHit A₁ + corrErr) + openAnoAdvantage (redOpenG A)
             + (Adv1(redFirst A₀) + mlHit A₀ + corrErr)
```

`Privacy/SuiteErr.lean` adds `ERCSuiteErr`, `ERCSuite` with the correctness field a bound
`kem.corrErr ≤ corrBound`, a map `ERCSuite.toErr` (bound `0`), `ERCSuiteErr.ofCited` and
`mlkem1024SuiteErr`. `xwingSuiteErr` is X-Wing's suite on it, for a first half with
`corrErr ≤ δ₁` and a second half with `corrErr ≤ δ₂` and `CtIndep`: its correctness bound is
`δ₁ + δ₂` (`corrErr_hybridFn_le`), and its two security fields are the bounds above with `δ₁`.
`xwingSuiteErrDH` is the case of X25519.

`Privacy/SeedPRG.lean` covers X-Wing's key generation from a 32-byte seed that SHAKE256 expands
into both halves' coins. For any KEM whose key generation is `f c` on uniform coins `c`, and the
same KEM with key generation `f (G s)` on a uniform seed `s` (`SeedPRG.seeded`), in the random
oracle model or the standard model (`SeedPRG.LiftRun`):

```
IND-CCA_seeded(A) ≤ IND-CCA(A) + 2 · prgAdvantage G (redPRGInd A)
ANO-CCA_seeded(A) ≤ ANO-CCA(A) + 2 · (prgAdvantage G (redPRGAno₀ A) + prgAdvantage G (redPRGAno₁ A))
```

Each reduction runs the game on the coins it is given and outputs its result. For ANO-CCA the two
key pairs are replaced one at a time, the reduction generating the other key pair itself. The
factor 2 converts VCVio's advantage, `|Pr[win] - Pr[lose]|`, to a difference of two
probabilities. `SeedPRG.hybSeeded_indcca` and `SeedPRG.hybSeeded_anocca` put these terms into the
hybrid's bounds above. SHAKE256's pseudorandomness is the assumed term `prgAdvantage`.

## ML-KEM's open anonymity

`Privacy/OpenAno.lean` proves, for every KEM `K` of the core model with perfect correctness and
every adversary `A` against the open experiment (`OpenAno.openAno_le`):

```
openAnoAdvantage K A ≤ IND-CCA(redOI true A) + rpAdvantage (redOR true A) + ANO-CCA(redOA A)
                       + rpAdvantage (redOR false A) + IND-CCA(redOI false A)
```

IND-CCA and ANO-CCA are VCVio's standard-model games, the ones `ERCSuite.ofCited` cites for
ML-KEM-768. For each key `b`, the challenge ciphertext's decapsulation under key `b` is replaced
by a uniform key (an IND-CCA hop, using perfect correctness), then its decapsulation under the
other key by a second uniform key (rejection pseudorandomness, `rpAdvantage`). After that only
the ciphertext depends on `b`, an ANO-CCA hop. `rpAdvantage` gives the adversary two honest key
pairs' decapsulation oracles and asks it to tell an encapsulation under the first key,
decapsulated under the second, from a uniform key. It is a named term: the core KEM does not
model ML-KEM's implicit rejection `J(z, c)`, so its reduction to `J`'s pseudorandomness and to
the second key rejecting `c*` is not proved. `OpenAno.xwing_anocca_std` and
`OpenAno.xwingSuite_ano_bound` put the bound into X-Wing's ANO-CCA.

## The hybrid's ANO-CCA, in part

`Privacy/HybridANOCCA.lean` splits VCVio's key-revealing ANO-CCA for any KEM (`ano_of_ind_wano`):

```
ANO-CCA(A) ≤ IND-CCA(redANO true A) + wanoAdvantage A + IND-CCA(redANO false A)
```

Here `wanoAdvantage` is the same game with a uniform key in place of the encapsulated one, so only
the ciphertext can depend on the hidden bit. `redANO b` plays the anonymity game around its IND-CCA
challenge, with key `b` as the challenge key, and generates the other key pair. For the hybrid,
`hybrid_anocca_of_first` bounds both IND-CCA terms by `hybrid_indcca_of_first`.

## Receiver unlinkability

`Privacy/Unlinkability.lean` proves, for every adversary whose two phases make at most `q₁` and
`q₂` derivation queries,

```
unlinkAdvantage A ≤ IND-CCA(redInd true A) + IND-CCA(redInd false A)
                    + 2 (q₁ + q₂) / |SS| + ANO-CCA(redAno A)
```

For each receiver, the derivations are first read at a uniform secret instead of the encapsulated
one (an IND-CCA hop), then made fresh (VCVio's hidden-seed lemma, the `q / |SS|` term), then the
stealth key is built from one fixed spending key (`TweakHides`), which leaves only the ciphertext
depending on the receiver (an ANO-CCA hop). The reductions make no decapsulation query.

`TweakHides` holds for a tweak uniform on `ZMod N`, the order of secp256k1's group
(`tweakHides_of_transitive`). The suites draft, like ERC-8441, accepts the tweak `H(ss)` only if
`0 < H(ss) < N` and skips the payment otherwise, so the deployed tweak is uniform on `[1, N - 1]`.
That distribution is within `1/N` of the uniform one in statistical distance, so each payment adds
at most `1/N` to the probability of a correct guess, about `2^-256`. Note that the theorems here do
not carry that term.

`Privacy/UnlinkabilityROM.lean` proves the same bound (`UnlinkROM.unlinkabilityR`) for a KEM that
queries a random oracle `D →ₒ R`, with the adversary given that oracle beside the derivations and
every advantage in the random oracle model. The reductions pass the adversary's queries to `D →ₒ R`
through to their own oracle and sample the derivations themselves. VCVio's hidden-seed lemma has
one public oracle; `nest_swap` shows that two lazily sampled oracles give the same run in either
nesting order, so the hidden-seed step applies with `D →ₒ R` sampled inside. Key generation must
make no oracle query. `UnlinkROM.xwing_unlinkability` instantiates it for `xwingRO`, the scheme of
`xwingSuite`'s model, and `UnlinkROM.xwingSuite_unlinkability` bounds the IND-CCA and ANO-CCA
terms by the suite's fields.

`Privacy/UnlinkabilityMulti.lean` extends both to `n` payments to one of the two receivers. The
adversary sees the receivers' meta-addresses, then each payment's ciphertext, view tag and stealth
key in turn (a step per payment, told its index), and guesses which receiver was paid all `n`
times. Hybrid `k` pays receiver 1 for the first `k` payments and receiver 0 for the rest. The
reduction for hybrid `i`, `redHyb A n i`, computes payments `0, ..., i - 1` to receiver 1 from the
public keys, passes its own challenge on as payment `i`, and computes payments `i + 1, ..., n - 1`
to receiver 0; its game is hybrid `i + 1` with receiver 1 paid and hybrid `i` with receiver 0
(`UnlinkMulti.oneFixed_red`). VCVio's `Measure.boolDist_le_sum_range` sums the `n` steps
(`UnlinkMulti.multi_le_sum`). For an adversary whose first phase, step `j` and guess make at most
`q₀`, `qs j` and `qg` derivation queries, with `Q = q₀ + ∑_{j < n} qs j + qg`
(`UnlinkMulti.multi_unlinkability`):

```
multiUnlinkAdvantage A n ≤ ∑_{i < n} (IND-CCA(redInd true (redHyb A n i))
                                      + IND-CCA(redInd false (redHyb A n i))
                                      + 2 (Q + n - 1) / |SS| + ANO-CCA(redAno (redHyb A n i)))
```

Each reduction makes the adversary's derivation queries and one for each of the `n - 1` payments
it computes, `Q + n - 1` in all whatever `i` is (`UnlinkMulti.budget_sum`).
`UnlinkMulti.multi_le_mul` states the result as `n` times a one-payment bound: if every
one-payment adversary that makes `q` derivation queries has advantage at most `δ q`, an adversary
against `n` payments has advantage at most `n * δ (Q + n - 1)`. The hybrid uses no assumption
beyond the one-payment theorem's.
`UnlinkMulti.multi_unlinkabilityR` and `UnlinkMulti.xwing_multi_unlinkability` do the same in the
random oracle model, where the reductions' encapsulations also query the model's oracle.

`Privacy/UnlinkabilityScan.lean` gives the one-payment adversary a scan oracle in both phases. A
scan query names a receiver and an announcement; the receiver decapsulates the ciphertext,
derives the tweak and view tag, and accepts if the view tag matches and the stealth key is its
spending key tweaked, as `scan` in `spec/lean/PQSAP.lean`. After the challenge, scans of the
challenge ciphertext are refused under either receiver, as the CCA games refuse decapsulation of
the challenge ciphertext. For an adversary whose phases also make at most `qs₁` and `qs₂` scan
queries (`UnlinkScan.scan_unlinkability`):

```
scanAdvantage A ≤ IND-CCA(redIndS true A) + IND-CCA(redIndS false A)
                  + 2 (q₁ + q₂ + qs₁ + qs₂) / |SS| + ANO-CCA(redAnoS A)
```

The hops are the four above. `redIndS b` answers receiver `b`'s scans through its decapsulation
oracle and the other receiver's with the key pair it generated; `redAnoS` answers every scan
through its decapsulation oracle. Each scan makes one derivation query, which the hidden-seed step
counts. A refused scan would tell which receiver was paid. In a deployment it corresponds to a
receiver that acts on the payment itself, e.g. by spending from the stealth address, which shows
that it is the receiver, and that is outside the model. `Privacy/UnlinkabilityScanROM.lean`
proves the same bound in the random oracle model (`UnlinkScan.scan_unlinkabilityR`) and for
X-Wing's suite, whose decapsulation in a scan queries the combiner's oracle
(`UnlinkScan.xwing_scan_unlinkability`, `UnlinkScan.xwingSuite_scan_unlinkability`).

`Privacy/UnlinkabilityChannel.lean` covers payments on a pairwise channel, as in the pairwise
channels of the public repository pq-stealth-scheme5-public and "Pairwise seeds" in
`background/pq-privacy-kit.md`. Sender and receiver share a key `k`, and each payment's stream
secret is `F k x` for a PRF `F` and an input `x`, the stream label and a counter; the tweak and
view tag are derived from the secret as from a KEM's shared secret. The adversary sees both
receivers' spending keys, names the input of each of `n` payments to the receiver a hidden bit
picks, sees each payment's view tag and stealth key, and guesses the bit. A payment at an input
already used is refused. For an adversary whose first phase, step `j` and guess make at most
`q₀`, `qs j` and `qg` derivation queries, with `Q = q₀ + ∑_{j < n} qs j + qg`
(`UnlinkChannel.chan_unlinkability`):

```
chanAdvantage F A n ≤ PRF(redPRF A n true) + PRF(redPRF A n false)
                      + (2 n Q + n (n - 1)) / |SS|
```

`F k` is first replaced by a lazily sampled random function, which gives each payment a fresh
uniform secret since the inputs are distinct (`UnlinkChannel.hop_prf`). The `n` derivations are
then made fresh one payment at a time, each step VCVio's hidden-seed lemma with that payment's
secret as the seed (`UnlinkChannel.hs_le`), and `TweakHides` removes the receiver
(`UnlinkChannel.hop_tweak`). Step `j` also counts the derivation queries of the payments after
`j`, which gives the `n (n - 1) / |SS|` term. With `q = Q + n` the guessing term is at most
`2 n q / |SS|` (`UnlinkChannel.chan_unlinkability_le`). There is no KEM term, and the PRF term
appears once for the channel.

`TweakHides` holds for a tweak uniform on `ZMod N`, while the range-checked tweak of the drafts
and of the suites draft is uniform on `[1, N - 1]`, which would add at most `n / (N - 1)`, not
proved here. With SHA-256 as a random oracle `(K × X) →ₒ SS`, `H(k, ·)` for a uniform `k` is a
PRF against a distinguisher that also queries the hash, with advantage at most `qH / |K|` for
`qH` hash queries (`UnlinkChannel.romPrf_le`, VCVio's hidden-seed lemma with `k` as the seed).
The channel game with the adversary given the hash is not proved, and its first hop would be this
lemma.

`Privacy/UnlinkabilityChannelOpen.lean` adds the opening payment that establishes the channel key.
The opening is a payment with a ciphertext of the suite's KEM to the receiver a hidden bit picks,
and one random oracle on the KEM's shared secret gives its tweak and view tag and the channel key
`k`. The adversary sees both receivers' meta-addresses, the opening's ciphertext, view tag and
stealth key, and then the `n` channel payments as above, and may query the opening's oracle and
the channel's derivation oracle in every phase. For an adversary that makes at most `q_O` queries
to the opening's oracle and `Q` channel derivation queries over its four phases
(`UnlinkChannelOpen.open_chan_unlinkability`):

```
openChanAdvantage F A n ≤ IND-CCA(redIndO F A n true) + IND-CCA(redIndO F A n false)
                            + 2 q_O / |SS_kem|
                            + PRF(redPRF (chanOf A true true) n true)
                            + PRF(redPRF (chanOf A false false) n false)
                            + (2 n Q + n (n - 1)) / |SS| + ANO-CCA(redAnoO A n)
```

For each receiver, IND-CCA replaces the encapsulated secret by a uniform one
(`UnlinkChannelOpen.hop_indO`), and VCVio's hidden-seed lemma makes the opening's tweak, view tag
and channel key fresh within `q_O / |SS_kem|` (`UnlinkChannelOpen.hop_hitO`). The game is then the
channel game above with a uniform key, played by an adversary `chanOf A b b` that runs the opening
itself (`UnlinkChannelOpen.ideal_chan`), and `UnlinkChannel.chan_real_or_fresh` gives the PRF and
guessing terms (`UnlinkChannelOpen.open_real_or_fresh`). `TweakHides` moves every stealth key to
receiver 0's spending key (`UnlinkChannelOpen.hop_tweakO`), and the opening's ciphertext is left
to ANO-CCA (`UnlinkChannelOpen.hop_anoO`). The KEM terms appear once, whatever `n` is. In the
drafts the opening's tweak and view tag and those of the channel payments come from one hash under
the same labels; the model keeps the opening's oracle and the channel's derivation oracle apart, a
modeling simplification. Not proved: the opening with the KEM's combiner as a random oracle, which
X-Wing's suite needs, the two derivations as one oracle, the range-checked tweak, and the
adversary given the hash behind `F`.

## Salted FrodoKEM

`Privacy/SaltedFO.lean` models salted FrodoKEM's encapsulation (`spec/kem/KemSpec/Frodo.lean`)
over an abstract encryption scheme with explicit coins: `(r, k)` from the oracle at
`(pk, u, salt)`, the key from the oracle at `(c, salt, k)`, and implicit rejection with a secret
seed. The two SHAKE calls are one random oracle on the sum of their inputs, the oracle gives the
coins directly, and the public key stands in for its hash. `SaltedFO.saltedFO_ano` is
`AnoROM.ano_of_ind_wanoR` for it:

```
ANO-CCA(A) ≤ IND-CCA(redANOR true A) + wanoAdvantageR A + IND-CCA(redANOR false A)
```

Its IND-CCA is proved in `Privacy/SaltedFOCCA.lean` and its ciphertext-only anonymity in
`Privacy/SaltedFOANO.lean` (below).

`Privacy/SaltedFOSim.lean` and `Privacy/SaltedFODecaps.lean` prove the first step of the route to
them, in the classical random oracle model. `SaltedFO.decaps_sim` answers decapsulation of
`(c, salt)` from the oracle's table alone: an entry `(pk, u, salt) ↦ (r, k, _)` with
`enc pk u r = c` gives `k`, and the rejection seed is used if there is none. For a key pair at
which decryption of an encryption with uniform coins fails with probability at most `δ`, and
encryption with uniform coins hits any fixed ciphertext with probability at most `γ`, every
program making at most `qG` queries at `(pk, u, salt)` points and `qD` decapsulation queries sees
the two answerings within

```
δ * (qG + qD) + γ * qD
```

in total variation. The proof joins the two games until a flag or a table entry with wrong
decryption at `pk` (identical until bad), draws the oracle's values at points the program did not
query only when it queries them, with the pending re-encryption checks as constraints on that draw
(`kernel_step`), and bounds the bad event by a potential (`d_bad_le`). `SaltedFO.decaps_sim_kg`
averages this over key generation, with a uniform rejection seed: `δ` becomes `expCorrErr`, the
expected value over the key pair of the largest probability, over messages, that decryption of an
encryption with uniform coins fails, which is the `δ` of `δ`-correctness.

`Privacy/SaltedFOCCA.lean` proves IND-CCA, in the classical random oracle model
(`SaltedFO.saltedFO_indcca`). Let the encryption be delta-correct (`expCorrErr` at most delta)
and gamma-spread at every key pair, and let the adversary's two phases make at most `qG1`, `qH1`,
`qD1` and `qG2`, `qH2`, `qD2` queries to the first oracle, the second oracle and decapsulation.
Then

```
IND-CCA(B) <= 2 * (delta * (qG1 + 1 + qG2 + qD1 + qD2) + gamma * (qD1 + qD2))
            + 2 * (IND-CPA(cpaRed B) + (qG1 + qG2) / |Msg| + (qH1 + qD1 + qH2 + qD2) / |Seed|)
```

IND-CPA is the one-time IND-CPA advantage of the encryption with uniform coins (`cpaAdvantage`),
in the form VCVio's two-phase game takes at the `ProbComp` runtime. The proof writes VCVio's game
with the bit fixed as one program over the adversary's oracles (`indExp_run`) and moves it to
decapsulation from the table with `decaps_sim_kg`. Identical until bad, the challenge's two oracle
values then become fresh uniform values left out of the table, and the real key a uniform one
(`chal_hop`, `sf_hop`). The bad event is that the final table holds one of the challenge's two
oracle points. The first is reached with the IND-CPA advantage of `cpaRed B`, a VCVio program
that simulates the oracle and decapsulation without the secret key, plus a guess of a uniform
message (`badG_eq`, `cpa_false_le`). The second needs a guess of a uniform seed that nothing else
uses (`badH_le`).

`Privacy/SaltedFOANO.lean` proves ciphertext-only anonymity, in the classical random oracle model
(`SaltedFO.saltedFO_wano`). Let the anonymity adversary's two phases make at most `qG1`, `qH1`,
`qD1` and `qG2`, `qH2`, `qD2` queries to the first oracle, the second oracle and decapsulation
under either key, and write `qG = qG1 + qD1 + qG2 + qD2`, `qD = qD1 + qD2` and
`qH = qH1 + 2 * qD1 + qH2 + 2 * qD2`. Then

```
wANO(A) <= 2 * (delta * (qG + 1 + qD) + gamma * qD) + 2 * (delta * (qG + qD) + gamma * qD)
         + 2 * (qG / |Msg| + qH / |Seed|)
         + sum over b of (IND-CPA(cpaRed (redANOR b A)) + PRCT(prctRed (redANOR b A)))
```

Here PRCT is the advantage against the encryption's pseudorandom ciphertexts (`prctAdvantage`),
i.e. the adversary chooses a message from the public key and tells its encryption with uniform
coins from a uniform ciphertext. IND-CPA is at most two such advantages (`cpa_le_prct`). The
proof uses `AnoROM.hopR` to write each fixed-bit game as the IND-CCA game with a uniform key
against `redANOR b A`, which decapsulates under the other key itself. For any IND-CCA adversary,
`rnd_hop` moves that game to `rndFO`, the transform with a uniform challenge ciphertext and salt:
the decapsulation simulation for each game, the fresh-challenge hop and bad event of the IND-CCA
proof, and the fresh challenge's ciphertext made uniform by `prctRed`, a VCVio program that
simulates the oracle and decapsulation without the secret key. Against `rndFO` the anonymity game
does not depend on the bit (`anoExp_rnd`). Each hop concerns one key pair, so no term for a
collision of the two public keys enters. `red_boundG`, `red_boundH` and `red_boundD` derive
`redANOR`'s query bounds from the adversary's: each decapsulation query under the other key adds
one query to each oracle. With them, `SaltedFO.saltedFO_ano_bound` bounds the key-revealing
advantage, its two IND-CCA terms by `saltedFO_indcca` and its ciphertext-only term by
`saltedFO_wano`.

`Privacy/FrodoPKE.lean` defines FrodoPKE as `spec/kem/KemSpec/Frodo.lean` writes it, over
`ZMod q` with dimensions `n`, `nbar` and `mbar`: key generation draws `A` uniform and `S`, `E` from
`χ` and publishes `(A, A S + E)`; encryption draws `S'`, `E'`, `E''` from `χ` and returns
`(S' A + E', S' B + E'' + Encode m)`; decryption decodes `C - B' S`. `χ` is the image of a uniform
16-bit string under a sampler `smp`, a parameter (FrodoKEM's is `Sample` with its table `T_X`),
and the coins are those strings. `Encode` and `Decode` are parameters. `A` is uniform, where
FrodoKEM expands it from `seedA`, and FrodoKEM's own security argument treats that expansion as
ideal. The file states decision LWE (`lweExp`, `lweAdvantage`) for a uniform `κ × μ` matrix `A`
and `ν × κ` secrets and `ν × μ` errors from `χ`: tell `(A, S A + E)` from `(A, U)`. It proves the
spread (`enc_spread`): encryption with uniform coins hits any fixed ciphertext with probability
at most `chiMax smp ^ (mbar * n)`, since `S' A + E'` fixes `E'` once `S'` is drawn. For
FrodoKEM-640's table the largest probability of `χ` is that of 0, `2 * (T_X(0) + 1) / 2^16 =
9288/65536 ≈ 0.1417`, so the spread is at most `(9288/65536)^5120 ≈ 2^-14432` (computed by
counting the 65536 inputs of `Sample`; not proved in Lean). For FrodoKEM-976 and -1344 the same
count gives `11278/65536` and `18286/65536`, and spreads below `2^-19822` and `2^-19800`.

`Privacy/FrodoLWE.lean` proves, with LWE1 the advantage for `n` samples and `nbar` secrets of
dimension `n` and LWE2 for `n + nbar` samples and `mbar` secrets,

```
PRCT(A)    <= LWE1(keyRed A true) + LWE2(ctRed A) + LWE1(keyRed A false)
IND-CPA(A) <= LWE1(keyRed A_t true) + LWE2(ctRed A_t) + LWE2(ctRed A_f) + LWE1(keyRed A_f true)
```

(`prct_le_lwe`, `cpa_le_lwe`), where `A_b` is the IND-CPA adversary that keeps its message `b`.
`keyRed` reads LWE1 samples `(A0, S0 A0 + E0)` transposed as the public key
`(A0ᵀ, A0ᵀ S0ᵀ + E0ᵀ)`, which has the distribution of `(A, A S + E)`, and with uniform samples
gives a uniform key (`key_real`, `key_rand`). With the key `(A, U)` uniform, `ctRed` reads LWE2
samples over the uniform matrix `[A | U]` as the ciphertext `(S' A + E', S' U + E'' + Encode m)`,
and with uniform samples gives a uniform ciphertext, a uniform matrix plus a fixed one being
uniform (`ct_real`, `ct_rand`). Both reductions use their samples, the public sampler and the
adversary, nothing secret, and both LWE instances have a uniform matrix. PRCT's experiment with a
uniform ciphertext keeps the real key, so its bound adds a key hop back. IND-CPA's bound has a key
hop and a ciphertext hop for each message. `cpaAdvantage` is the distance between the two
messages' experiments, twice `|Pr[b' = b] - 1/2|`, and the reductions are not merged by a random
bit.

`saltedFrodo_indcca` and `saltedFrodo_ano` put these and the spread into `saltedFO_indcca` and
`saltedFO_ano_bound`. Thus salted FrodoKEM's IND-CCA and key-revealing ANO-CCA, in the classical
random oracle model, rest on these two decision-LWE instances and on the correctness error delta,
a hypothesis (`expCorrErr ≤ delta`). The FrodoKEM specification reports decryption failure
probabilities of `2^-138.7`, `2^-199.6` and `2^-252.5` for FrodoKEM-640, -976 and -1344, which
are cited here, not proved.

## The link to spec/kem

`spec/kem` proves that its constant-time programs return what the specifications return on a
domain of inputs (`KemImpl.Correct.mlkem_refines`, `xwing_refines`): the inputs whose matrix
seed lets SampleNTT finish within the programs' `sampleBlocks + sampleFuel = 1029` SHAKE128
blocks. `Privacy/Link.lean` turns that into the privacy terms. `core D sz ss h` is the core KEM
of a `DetKEM` over byte strings of the lengths `sz`, with uniform coins split between key
generation and encapsulation; `h` says that `D`'s outputs have those lengths, which
`specLengths`, `progLengths`, `xwingSpecLengths` and `xwingProgLengths` prove, so no adapter is
needed. When key generation keeps the domain (`mlkemClosed`, `xwingClosed`: the matrix seed that
encapsulation and decapsulation read from the keys is key generation's), the program and the
specification agree on every key-generation coin in the domain, and an identical-until-bad step
bounds the games' distance by the probability `eps_dom` of coins outside it.

VCVio's advantage is the bias `|Pr[true] - Pr[false]| = 2 |Pr[win] - 1/2|`, so the advantages
differ by twice the distance of the games: `2 eps_dom` for IND-CCA and `4 eps_dom` for ANO-CCA,
whose game generates two key pairs. The probabilities of winning differ by at most `eps_dom` and
`2 eps_dom` (`Link.ind_etv`, `Link.ano_etv`). `eps_dom` is a named term, cited from FIPS 203,
Appendix B, not proved.

`Privacy/LinkXWing.lean` also shows that X-Wing's specification is the hybrid of
`Privacy/XWing.lean`: with first half ML-KEM-768's specification as a core KEM, second half
X25519 on byte strings (the key pair of `x` is `(X25519(x, 9), x)`), and combiner SHA3-256 of
`ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ label`, its key generation, encapsulation and decapsulation are the
hybrid's on all inputs of the right lengths, the seed's SHAKE256 expansion giving the halves'
key-generation coins.

However, the privacy theorems of `XWing*.lean` are about `hybridRO`, with X25519 as the
Diffie-Hellman KEM `dhKEM` and the combiner a random oracle, and with the halves' coins
independent. The factorization alone does not close that gap. `Privacy/SpecSuites.lean`, below,
closes it for the theorems that take any second KEM and seeded key generation.

## The suites on the specifications

`Privacy/SpecSuites.lean` builds the ERC's suites on the specifications and on the programs that
refine them, as `ERCSuiteErr`s, from the theorems for any second KEM (`XWingErr.lean`,
`XWingANOErr.lean`) and for seeded key generation (`SeedPRG.lean`).

X25519 on byte strings (`x25519KEM`) is a second half whose ciphertext `X25519(e, 9)` does not
depend on the public key (`x25519KEM_ctIndep`), so the hybrid's ANO-CCA theorem applies to it. Its
correctness is not proved and enters only the correctness bound, as `δ₂`.

`hybSeedSuiteErr K₁ K₂ Key H G` is the hybrid `hybridFn K₁ K₂ Key H` with key generation
`hybKG (G c)` on its uniform coins `c`, in the random oracle model of `SeedPRG.hybSeeded`. The
halves' correctness errors are over uniform key coins, and replacing those by `G`'s output moves
the probability of a decapsulation failure by at most the generator's advantage against the
distinguisher `corrPRG`, which checks one encapsulation at the coins it is given:

```
corrErr ≤ δ₁ + δ₂ + prgAdvantage G (corrPRG K₁ K₂ Key H)          (corrErr_hybridSeedFn_le)
```

`xwingSpecSuite δ₁ δ₂ h₁ h₂` is that suite with FIPS 203's ML-KEM-768, X25519 on byte strings,
32-byte keys, SHA3-256 and `G = xwingSeedG`, which reads the seed from X25519's key-coin slot and
replaces both halves' key coins by its SHAKE256 expansion. With the oracle answered by
SHA3-256, its key generation, encapsulation and decapsulation are `XWing.det`'s
(`xwingSeeded_keyGen_spec`, `xwingSeeded_encaps_spec`, `xwingSeeded_decaps_spec`), and the
generator term is SHAKE256's own advantage on 32-byte seeds against a distinguisher that draws
the encapsulation coins itself (`prgAdvantage_xwingSeedG`). The correctness bound carries the
generator term because `δ₁` bounds ML-KEM-768's error over uniform `d ‖ z`: a generator whose
outputs all fail to decapsulate would leave `δ₁` small and the suite's error large. It is the same
named assumption as in the IND-CCA and ANO-CCA fields.

`mlkem1024SpecSuite δ hδ` is ML-KEM-1024's specification with its IND-CCA and ANO-CCA cited, and
`mlkem1024ProgSuite δ hδ` the programs, whose fields are the specification's advantages on
`coreInd A` and `coreAno A` plus `2 eps_dom` and `4 eps_dom`, with correctness bound
`δ + eps_dom`. `xwingProg_indcca` and `xwingProg_anocca` bound the hybrid on ML-KEM-768's
programs the same way; the open-anonymity term moves by `4 eps_dom` (`mlkem_open_le`).

The unlinkability theorems for an `ERCSuite` never use its correctness field, so
`UnlinkabilityErr.lean` and `UnlinkabilityScanErr.lean` carry them over to `ERCSuiteErr`, and
`UnlinkabilitySpec.lean` applies them to these suites. For ML-KEM-1024's programs, one payment:

```
unlinkAdvantage A ≤ (IND-CCA_spec(coreInd (redInd true A)) + 2 eps_dom)
                    + (IND-CCA_spec(coreInd (redInd false A)) + 2 eps_dom)
                    + 2 (q₁ + q₂) / 2^256 + (ANO-CCA_spec(coreAno (redAno A)) + 4 eps_dom)
```

## What remains

The headers of `XWing.lean`, `XWingANO.lean`, `XWingPCA.lean`, `MLKEMCollision.lean`,
`OpenAno.lean`, `Unlinkability.lean`, `UnlinkabilityROM.lean`, `SaltedFO.lean`,
`FrodoLWE.lean`, the `Link*.lean` files and `SpecSuites.lean` list what remains:
- the hybrid's ciphertext-only anonymity from its halves' in the standard model. The hop that
  switches the first half's ciphertext must answer decapsulation queries `(c₁*, c₂')` under the
  key that did not encapsulate `c₁*`; the first half's wrong-key decapsulations would need to be
  pseudorandom
- ML-KEM-768's rejection pseudorandomness (`OpenAno.rpAdvantage`), and ML-KEM's correctness
  error in place of perfect correctness in `OpenAno.lean`, in the X25519 route
  (`XWingROM.xwing_indcca_of_x25519`) and in `xwingSuite`; the route through the first half and
  `xwingSuiteErr` take it (`XWingErr.lean`, `SuiteErr.lean`). Bao and Pan's Theorem 4 bounds
  `openAnoAdvantage` for ML-KEM-768 on paper, which is not machine-checked here
- SHAKE256's pseudorandomness as X-Wing's seed expander (`SeedPRG.prgAdvantage`), assumed; it
  enters `xwingSpecSuite`'s correctness bound and both security fields
- ML-KEM-768's wANO-PCA (`pcaAdvantage`) and the collision resistance of `keyFn` and `hk`
  (`MLKEMCollision.lean`), assumed; and a link from VCVio's model of FIPS 203's internal
  algorithms, with its primitives abstract, to the bytes of `spec/kem` or an implementation
- salted FrodoKEM's correctness error delta (cited from the specification, a hypothesis of
  `FrodoLWE.lean`'s theorems), the expansion of `A` from `seedA` (taken as uniform), the
  transform's correctness, and its bounds in the quantum random oracle model
- `eps_dom`'s value (`Link.lean`, `LinkMLKEM.lean`, `LinkXWing.lean`), cited from FIPS 203; the
  specifications' correctness errors (`δ₁`, `δ`: FIPS 203's `2^-164.8` and `2^-174.8`, cited) and
  X25519's correctness on byte strings (`δ₂`, RFC 7748), hypotheses of `SpecSuites.lean`; and
  X-Wing's programs as one suite: `xwingProg_indcca` and `xwingProg_anocca` cover the hybrid on
  ML-KEM-768's programs with independent coins for the halves, without the seed's expansion

`HybridINDCCA.lean` and `HybridINDCCASecond.lean` show reductions as VCVio programs, the
decapsulation-oracle simulation and an identical-until-bad step in the standard model, and
`XWingROM.lean` shows the random oracle's bad event at the challenge's point.
