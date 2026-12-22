"""Check the Lean specification against PLAN.md section 3 and record the result.

Usage: python3 spec/check_spec.py [path-to-lake] [--swap COMMIT] [--privacy] [--erc-swap COMMIT]

Runs `lake build` in spec/lean (PQSAP.lean and Lists.lean, then Checks/Axioms.lean, which
fails the build if any declaration rests on an axiom outside the standard three or the
kernel's checking is off), then `lake env lean Axioms.lean`, and checks that the build succeeds
with no warnings, that the #eval lines print what they should, and that every theorem in
Axioms.lean rests only on Lean's standard axioms.

With `--swap COMMIT`, it also records the diff of that commit, the swap of a new suite
into the specification (files and lines, from `git diff --numstat`), checks that it
changed only spec/lean/PQSAP.lean, and runs `lake env lean Swap.lean`, whose #eval lines
use the new suite through the list-level definitions of Lists.lean.

With `--privacy`, it also builds the privacy layer in spec/vcvio (VCVio and Mathlib at the
commits its lake-manifest.json pins), runs its `Axioms.lean`, and records which terms are
proved, which are assumed (cited), and which are stated and open (`TERMS`). Its build
includes PrivacyChecks/Axioms.lean, the same check for every declaration under Privacy/, and
the modules of spec/kem that Privacy/Link*.lean imports; warnings that Lake replays for those
are recorded as `kem_warnings` and do not fail the check. With
`--erc-swap COMMIT`, it records that commit's diff, the swap of a toy suite into the family of
`ERCSuite`s, checks that it changed only spec/vcvio/Privacy/Toy.lean, and runs
`SwapERC.lean`.

Writes bench/results/<date>-lean-spec-check.json. Exits non-zero on any failure.
"""
import json, os, re, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "bench", "data"))
from _snapshot import write_snapshot  # noqa: E402

ARGS = sys.argv[1:]


def take(flag, with_value):
    if flag not in ARGS:
        return None
    i = ARGS.index(flag)
    value = ARGS[i + 1] if with_value else True
    del ARGS[i:i + (2 if with_value else 1)]
    return value


SWAP = take("--swap", True)
ERC_SWAP = take("--erc-swap", True)
PRIVACY = take("--privacy", False)
LAKE = ARGS[0] if ARGS else os.environ.get("LAKE", "lake")
SPEC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lean")
VCVIO = os.path.join(os.path.dirname(os.path.abspath(__file__)), "vcvio")
KEM = os.path.join(os.path.dirname(os.path.abspath(__file__)), "kem")

# The privacy layer's terms (spec/vcvio): proved, assumed (cited, as a hypothesis or through
# the identity reduction of `ERCSuite.ofCited`), or stated and open. Every name under
# "proved" or "defined" must appear in spec/vcvio/Axioms.lean with standard axioms only.
TERMS = [
    {"term": "a suite's functional correctness gives VCVio's perfect correctness of its KEM",
     "status": "proved", "lean": ["KEM.toScheme_correctnessExperiment", "KEM.toScheme_perfectlyCorrect",
                                  "ERCSuite.perfectlyCorrect"]},
    {"term": "a suite's security terms are stated in a model (SecModel): the standard model, or one whose scheme also queries oracles, with equations that make the scheme the suite's KEM when its oracles are answered by the suite's functions",
     "status": "defined", "lean_defined": ["SecModel.standard"]},
    {"term": "on lists of ERCSuite: every payment under any deny lists is found, under the spending scheme chosen, and its key and note open",
     "status": "proved", "lean": ["erc_pay_found", "erc_pay_found_under_chosen", "toy_erc_pay_found",
                                  "toy_erc_pay_found_under_chosen", "toy_erc_pay_noninterference"]},
    {"term": "X25519, as a Diffie-Hellman KEM, is correct", "status": "proved", "lean": ["dhKEM_correct"]},
    {"term": "X25519's ciphertext does not depend on the receiver's key; the ciphertext-only ANO-CPA experiment is the same computation for both keys (weak anonymity, no hardness assumption)",
     "status": "proved", "lean": ["dhKEM_ciphertext_eq", "dhKEM_ciphertext_indep", "dhKEM_ano_experiment_ciphertextOnly"]},
    {"term": "X-Wing (hybridFn: the key H(ss1, ss2, c2, pk2)) is correct if ML-KEM-768 is (hybridFn_correct with dhKEM_correct)", "status": "proved",
     "lean": ["hybridFn_correct", "xwingSuite"]},
    {"term": "hybridRO with its oracle answered by the function H is hybridFn with combiner H, step for step (the link equations of X-Wing's random-oracle model)", "status": "proved",
     "lean": ["fn_keygen", "fn_encaps", "fn_decaps", "xwingModel"]},
    {"term": "ML-KEM-768 and ML-KEM-1024 are correct", "status": "assumed: hypothesis hM of xwingSuite and mlkem1024Suite"},
    {"term": "ML-KEM-1024's IND-CCA and ANO-CCA", "status": "assumed, cited: mlkem1024Suite through ERCSuite.ofCited (FIPS 203 and HHK17; Maram and Xagawa, ePrint 2022/1696, and the FIPS 203 conditions of CRYPTREC-EX-3502-2025)",
     "lean": ["mlkem1024Suite", "ERCSuite.ofCited"]},
    {"term": "ML-KEM-768's IND-CCA and ANO-CCA", "status": "assumed, cited: the same sources"},
    {"term": "X-Wing's IND-CCA, the suite record's field, in the random oracle model, secure if either half is: Adv <= min(strongDHAdvantage(redSDH) + c2priAdvantage(redC2PRIrom), Adv768(redMLKEM)) + max(preHit, mlHit), and max(preHit, mlHit) <= max(q1/|F|, (q1+q2)/|SS|)",
     "status": "proved (Privacy/XWingSuite.lean, xwingSuite's ind_cca from XWingROM.xwing_indcca_of_x25519 and XWingROM.xwing_indcca_of_mlkem; xwingSuite_ind_bound with preHit_le and mlHit_le); one route rests on X25519's strong Diffie-Hellman and ML-KEM-768's C2PRI, the other on ML-KEM-768's IND-CCA alone. Classical random oracle, not the quantum one",
     "lean": ["xwingSuite", "xwingSuite_ind_bound", "min_add_le_add_max"]},
    {"term": "X-Wing's ANO-CCA, the suite record's field, in the random oracle model: Adv <= (indAdv(redANOR true) + openAnoAdvantage(redOpen) + indAdv(redANOR false)) + (slack(redANOR true) + slack(redANOR false)), with indAdv and slack the IND-CCA field's",
     "status": "proved (Privacy/XWingANO.lean and Privacy/XWingSuite.lean, xwingSuite's ano_cca from XWingROM.xwing_anocca and xwing_ind_cca); redOpen written as a VCVio program. It rests on X-Wing's IND-CCA and on ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys (openAnoAdvantage), nothing on X25519. Classical random oracle, not the quantum one",
     "lean": ["xwing_ind_cca", "xwing_ano_cca", "XWingROM.anoR_pre", "XWingROM.anoR_post", "XWingROM.c_run", "XWingROM.open_eq", "XWingROM.rom_run", "XWingROM.rom_eq", "XWingROM.wano_eq", "XWingROM.keygen_lift", "XWingROM.xwing_anocca"],
     "lean_defined": ["openExp", "openAnoAdvantage", "XWingROM.anoR", "XWingROM.redOpen"]},
    {"term": "X-Wing's ANO-CCA in the random oracle model from ML-KEM-768's anonymity with a plaintext-checking oracle (wANO-PCA) and a decapsulation-collision term: Adv <= IND-CCA(redANOR true) + (dcAdvantage(redDC true) + pcaAdvantage(redPCA) + dcAdvantage(redDC false)) + IND-CCA(redANOR false)",
     "status": "proved (Privacy/XWingPCA.lean, xwing_anocca_pca and xwing_wano_pca), redPCA and redDC written as VCVio programs that use only coins and plaintext checks, the step from X-Wing's oracles to the reduction's by VCVio's identical-until-bad lemma. It rests on X-Wing's IND-CCA, on ML-KEM-768's wANO-PCA (Bao and Pan, ePrint 2026/396; two stages and the distance here, one stage and half the distance there) and on the probability that the reduction's decapsulation queries hold two distinct pairs that decapsulate to one secret, each under the key it names (either key); nothing on X25519. Privacy/MLKEMCollision.lean bounds the collision term for ML-KEM (next term). Classical random oracle, not the quantum one",
     "lean": ["simulateQ_findM", "prEvent_bind_prop_le_add", "pco_liftM", "XWingROM.agree", "XWingROM.mid_preserves", "XWingROM.real_proj", "XWingROM.bad_coll", "XWingROM.real_step", "XWingROM.mid_step", "XWingROM.refuse_ano", "XWingROM.prog_run", "XWingROM.seq_eq_joint", "XWingROM.wanoX_eq_seq", "XWingROM.joint_real_eq", "XWingROM.chk_pco", "XWingROM.simRO_bridge", "XWingROM.simDec_bridge", "XWingROM.sim_run", "XWingROM.redPCA_pre", "XWingROM.redPCA_post", "XWingROM.pca_eq_seq", "XWingROM.redDC_run", "XWingROM.dc_eq", "XWingROM.joint_le", "XWingROM.joint_win", "XWingROM.coll_eq", "XWingROM.hop_pca", "XWingROM.xwing_wano_pca", "XWingROM.xwing_anocca_pca"],
     "lean_defined": ["pcoImpl", "pcaExp", "pcaAdvantage", "Collides", "dcAdvantage", "XWingROM.realT", "XWingROM.midT", "XWingROM.bad", "XWingROM.decList", "XWingROM.refuse", "XWingROM.seqG", "XWingROM.jointG", "XWingROM.simImpl", "XWingROM.redPCA", "XWingROM.redDC"]},
    {"term": "ML-KEM's decapsulation-collision term, for FIPS 203's internal algorithms with abstract primitives and any parameter set: DC(B) <= CR_keyFn(redCR B) + CR_hk(redKey) + 2/2^256; with it, X-Wing's ANO-CCA with ML-KEM as its first half: Adv <= IND-CCA(redANOR true) + IND-CCA(redANOR false) + wANO-PCA(redPCA) + CR_keyFn(redCR (redDC true)) + CR_keyFn(redCR (redDC false)) + 2 CR_hk(redKey) + 4/2^256",
     "status": "proved (Privacy/MLKEMCollision.lean, dc_bound and xwing_anocca_mlkem) on VCVio's model of ML-KEM.KeyGen_internal, ML-KEM.Encaps_internal and ML-KEM.Decaps_internal (LatticeCrypto/MLKEM/Internal.lean); redCR and redKey written as VCVio programs; ML-KEM's correctness not used. It rests on the collision resistance of keyFn (the first half of G(m, H(ek)), or J(z, c)) against redCR and of hk (H of the key generated from d) against redKey; both are fixed functions, so the assumption is about these programs. For X-Wing it also rests on X-Wing's IND-CCA and ML-KEM's wANO-PCA, as above. Not modeled: the primitives (abstract), FIPS 203's input checks, X-Wing's derivation of ML-KEM's seeds. Classical random oracle, not the quantum one",
     "lean": ["prEvent_bind_prop_le", "crAdvantage_eq", "findPair_spec", "MLKEMColl.decaps_eq", "MLKEMColl.kin_inj", "MLKEMColl.kin_cross", "MLKEMColl.collides_imp", "MLKEMColl.dc_le", "MLKEMColl.key_le", "MLKEMColl.dc_bound", "MLKEMColl.card_seed", "MLKEMColl.xwing_anocca_mlkem"],
     "lean_defined": ["CollIn", "findPair", "MLKEMColl.mlkem", "MLKEMColl.keyFn", "MLKEMColl.kin", "MLKEMColl.kins", "MLKEMColl.redCR", "MLKEMColl.hk", "MLKEMColl.redKey"]},
    {"term": "ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys (openAnoAdvantage), for a perfectly correct KEM: Adv <= IND-CCA(redOI true) + rp(redOR true) + ANO-CCA(redOA) + rp(redOR false) + IND-CCA(redOI false), in the standard model",
     "status": "proved (Privacy/OpenAno.lean, openAno_le), the three reductions written as VCVio programs; it rests on ML-KEM-768's IND-CCA and ANO-CCA and its rejection pseudorandomness (next term). Plain anonymity of the halves does not give X-Wing's (a first half that rejects with a fixed secret makes X-Wing linkable, Privacy/XWingANO.lean's header). Bao and Pan (ePrint 2026/396, full version, Theorem 4, wANO-CCA*) bound the same quantity for ML-KEM-768 on paper: classical random oracle G, J a PRF, from K-PKE's OW-CPA and wANO-CPA",
     "lean": ["OpenAno.patch_self", "OpenAno.openExp_eq", "OpenAno.openPost_compose", "OpenAno.indExp_redOI", "OpenAno.indExp_redOI_true", "OpenAno.hop1",
              "OpenAno.relabel_compose", "OpenAno.rpPost_compose", "OpenAno.rpExp_redOR", "OpenAno.hop2", "OpenAno.anoOpenPost_compose", "OpenAno.hop3_eq", "OpenAno.hop3",
              "OpenAno.openAno_le"],
     "lean_defined": ["OpenAno.h1Exp", "OpenAno.h2Exp", "OpenAno.redOI", "OpenAno.redOR", "OpenAno.redOA"]},
    {"term": "ML-KEM-768's rejection pseudorandomness (rpAdvantage): an encapsulation under one honest key, decapsulated under another, looks uniform to an adversary with decapsulation oracles under both keys that refuse the challenge",
     "status": "assumed, cited, not proved: Bao and Pan (ePrint 2026/396, full version, Theorem 6) prove it for ML-KEM-768 as WCPR-CCA, with G a classical random oracle and J a PRF, from a collision term for H(pk) and K-PKE's spread; their game has one stage and gives the bit, so carrying it over adds a term for decapsulation queries at c* before the challenge and a factor 2. The core KEM does not model ML-KEM's implicit rejection J(z, c), so none of it is proved here",
     "lean_defined": ["OpenAno.rpExp", "OpenAno.rpAdvantage"]},
    {"term": "X-Wing's ANO-CCA with ML-KEM-768's open anonymity replaced by the bound above: Adv <= IND-CCA_X(redANOR true) + openBound + IND-CCA_X(redANOR false), and the same on xwingSuite's own terms",
     "status": "proved (Privacy/OpenAno.lean, xwing_anocca_std, xwingSuite_ano_bound). Classical random oracle, not the quantum one",
     "lean": ["OpenAno.xwing_anocca_std", "OpenAno.xwingSuite_ano_bound"], "lean_defined": ["OpenAno.openBound"]},
    {"term": "a core KEM's correctness error (KEM.corrErr): the probability, over uniform key-generation and encapsulation coins, that decapsulation does not return the encapsulated secret; it is the probability that VCVio's correctness experiment outputs false, and 0 for a correct KEM",
     "status": "defined and proved (Privacy/XWingErr.lean)",
     "lean": ["KEM.corrErr_eq", "KEM.corrErr_eq_zero"], "lean_defined": ["KEM.corrErr"]},
    {"term": "ML-KEM-768's and ML-KEM-1024's correctness errors are at most delta",
     "status": "assumed: hypotheses h1 of xwingSuiteErr and hdelta of mlkem1024SuiteErr. FIPS 203 (Table 1) lists decryption failure rates of 2^-164.8 for ML-KEM-768 and 2^-174.8 for ML-KEM-1024; that these bound KEM.corrErr of an ML-KEM in the core model is not proved"},
    {"term": "the hybrid in X-Wing's shape with any second KEM, the combiner a random oracle, is IND-CCA if its first half is, for a first half with correctness error corrErr: Adv <= Adv1(redFirst) + mlHit + corrErr, mlHit <= (q1+q2)/|SS1|; corrErr = 0 for a correct first half; XWingROM.xwing_indcca_of_mlkem's statement is the instance at the Diffie-Hellman KEM",
     "status": "proved (Privacy/XWingErr.lean, hyb_indcca_of_first, hyb_indcca_of_first_bound, hyb_indcca_of_first_correct, xwing_indcca_of_mlkem_err, xwing_indcca_of_mlkem'), redFirst written as a VCVio program that draws the second half's coins and answers its decapsulation itself. The correctness error enters once with factor 1: every decapsulation query that reuses the challenge's first ciphertext reads the one value decaps(c1*), which equals the challenge key unless the correctness experiment at the game's coins fails (ml_real_le). Nothing is assumed of the second KEM. Classical random oracle, not the quantum one",
     "lean": ["XWingErr.decaps_eq", "XWingErr.pre_compose", "XWingErr.post_compose", "XWingErr.rom_lift", "XWingErr.keygen_run", "XWingErr.encaps_run", "XWingErr.game_run", "XWingErr.advantage_eq", "XWingErr.xr_lo", "XWingErr.xr_up", "XWingErr.hop", "XWingErr.mlPre_compose", "XWingErr.mlPost_compose", "XWingErr.postK_real", "XWingErr.redPre_run", "XWingErr.redPost_run", "XWingErr.indccaExp_ml", "XWingErr.mlExp_true", "XWingErr.prEvent_bind_le_add_of_support", "XWingErr.ml_real_le", "XWingErr.hsPre_real", "XWingErr.hsPost_real", "XWingErr.real_liftM", "XWingErr.hs_run", "XWingErr.mlExp_false", "XWingErr.ml_rand_eq", "XWingErr.hsPre_step", "XWingErr.hsPost_step", "XWingErr.hsGame_bound", "XWingErr.ideal_none", "XWingErr.hsPre_noDeriv", "XWingErr.hsPost_noDeriv", "XWingErr.hs_ideal", "XWingErr.ml_rand_le", "XWingErr.hyb_indcca_of_first", "XWingErr.mlHit_le", "XWingErr.hyb_indcca_of_first_bound", "XWingErr.hyb_indcca_of_first_correct", "XWingErr.xwingRO_eq", "XWingErr.xwing_indcca_of_mlkem_err", "XWingErr.mlExp_dh", "XWingErr.xwing_indcca_of_mlkem'"],
     "lean_defined": ["XWingErr.roSpec", "XWingErr.hybRO", "XWingErr.romI", "XWingErr.preR", "XWingErr.postR", "XWingErr.cSt", "XWingErr.tSt", "XWingErr.postP", "XWingErr.preRun", "XWingErr.xrBody", "XWingErr.xrExp", "XWingErr.midRun", "XWingErr.k1Spec", "XWingErr.onDec", "XWingErr.mlPre", "XWingErr.mlPost", "XWingErr.redFirst", "XWingErr.postK", "XWingErr.mlExp", "XWingErr.seedEnc", "XWingErr.wdSpec", "XWingErr.hsPre", "XWingErr.hsPost", "XWingErr.hsGame", "XWingErr.mlHit"]},
    {"term": "the same hybrid's ANO-CCA in the random oracle model, for a second KEM whose ciphertext does not depend on the public key (KEM.CtIndep, which X25519 and dhKEM satisfy) and a first half with correctness error corrErr: Adv <= (Adv1(redFirst A1) + mlHit A1 + corrErr) + openAnoAdvantage(redOpenG) + (Adv1(redFirst A0) + mlHit A0 + corrErr) for A1, A0 = redANOR true, false; XWingROM.xwing_anocca's statement is the instance at the Diffie-Hellman KEM",
     "status": "proved (Privacy/XWingANOErr.lean, hyb_anocca, hyb_anocca_of_first, xwing_anocca', xwing_anocca_err), redOpenG written as a VCVio program that draws both second-half key pairs and the challenge's second ciphertext itself. Without CtIndep the bound is false: a second KEM whose ciphertext contains its public key gives advantage 1 whatever the first half is. Classical random oracle, not the quantum one",
     "lean": ["dhKEM_ctIndep", "XWingErr.anoR_pre", "XWingErr.anoR_post", "XWingErr.c_bridge", "XWingErr.c_run", "XWingErr.redOpenG_pre_bind", "XWingErr.redOpenG_post", "XWingErr.open_eq", "XWingErr.rom_run", "XWingErr.rom_eq", "XWingErr.wano_eq", "XWingErr.keygen_lift", "XWingErr.hyb_anocca", "XWingErr.hyb_anocca_of_first", "XWingErr.openAno_dh", "XWingErr.xwing_anocca'", "XWingErr.xwing_anocca_err"],
     "lean_defined": ["KEM.CtIndep", "XWingErr.anoR", "XWingErr.cImpl", "XWingErr.redOpenG", "XWingErr.wanoX"]},
    {"term": "a suite type with a correctness-error bound in place of perfect correctness (ERCSuiteErr), with a map from ERCSuite (bound 0), ofCited and ML-KEM-1024 on it; X-Wing's suite on it for any second KEM with correctness error at most delta2 whose ciphertext does not depend on the key and a first KEM with correctness error at most delta1: correctness bound delta1 + delta2 (the hybrid's correctness error is at most the sum of its halves'), IND-CCA Adv <= Adv1(redFirst) + (mlHit + delta1), ANO-CCA Adv <= (Adv1(redFirst A1) + openAnoAdvantage(redOpenG) + Adv1(redFirst A0)) + ((mlHit A1 + delta1) + (mlHit A0 + delta1))",
     "status": "proved (Privacy/SuiteErr.lean, xwingSuiteErr from XWingErr.hyb_indcca_of_first and XWingErr.hyb_anocca_of_first, corrErr_hybridFn_le; xwingSuiteErrDH at the Diffie-Hellman KEM). The X25519 strong Diffie-Hellman route is not part of this suite's IND-CCA field. Classical random oracle, not the quantum one",
     "lean": ["ERCSuiteErr.correctnessExperiment_le", "mlkem1024Suite_toErr", "prEvent_uniformSample_prod_fst₂", "prEvent_uniformSample_prod_snd₂",
              "corrErr_hybridFn_le", "xwingSuiteErr_ind_bound", "xwingSuiteErrDH_corrBound"],
     "lean_defined": ["ERCSuiteErr", "ERCSuite.toErr", "ERCSuiteErr.ofCited", "mlkem1024SuiteErr", "xwingModelErr", "xwingSuiteErr", "xwingSuiteErrDH"]},
    {"term": "key generation from a uniform seed expanded by a generator G, for any KEM whose key generation is f on uniform coins, in the random oracle model or the standard model: IND-CCA(seeded, A) <= IND-CCA(A) + 2 PRG(redPRGInd A) and ANO-CCA(seeded, A) <= ANO-CCA(A) + 2 (PRG(redPRGAno0 A) + PRG(redPRGAno1 A)); for the hybrid with seeded key generation (X-Wing's 32-byte seed), these terms added to the bounds of the two rows above",
     "status": "proved (Privacy/SeedPRG.lean, seeded_indcca, seeded_anocca, hybSeeded_indcca, hybSeeded_anocca), the reductions written as VCVio programs that run the game on the coins they are given and generate the other key pair themselves; ANO-CCA by two hops, one key pair each. The factor 2 is the advantage's normalization (VCVio's advantage is |Pr[win] - Pr[lose]|, the generator's a difference of two probabilities). The generator's security (SHAKE256's) is the named term prgAdvantage, assumed",
     "lean": ["SeedPRG.boolBias_le_add", "SeedPRG.bias_hop", "SeedPRG.ind_game", "SeedPRG.ano_game", "SeedPRG.seeded_indcca", "SeedPRG.seeded_anocca", "SeedPRG.toScheme_keygen", "SeedPRG.hybRO_keygen", "SeedPRG.hybSeeded_indcca", "SeedPRG.hybSeeded_anocca"],
     "lean_defined": ["SeedPRG.prgAdvantage", "SeedPRG.LiftRun", "SeedPRG.LiftRun.rom", "SeedPRG.LiftRun.probComp", "SeedPRG.withKeygen", "SeedPRG.castInd", "SeedPRG.castAno", "SeedPRG.indRest", "SeedPRG.anoRest", "SeedPRG.seeded", "SeedPRG.redPRGInd", "SeedPRG.redPRGAno₀", "SeedPRG.redPRGAno₁", "SeedPRG.hybKG", "SeedPRG.hybSeeded", "SeedPRG.hybL", "SeedPRG.hybPRGInd", "SeedPRG.hybPRGAno₀", "SeedPRG.hybPRGAno₁"]},
    {"term": "a hybrid in X-Wing's shape (key F ss1 (ss2, c2, pk2)) is IND-CCA if its first half is correct and IND-CCA and F is a one-point PRF keyed by the first half's secret, in the standard model: Adv <= Adv1(redFirst true) + prfAdvantage(redPRF) + Adv1(redFirst false)",
     "status": "proved (Privacy/HybridINDCCA.lean), the three reductions written as VCVio programs",
     "lean": ["indcca_advantage_eq", "indccaExp_true", "prfExp_true", "redPre_compose", "redPost_compose",
              "hybPost_eq", "prfPost_compose", "hop_real", "hop_prf_real", "hop_prf_rand", "hop_rand",
              "hybrid_indcca_of_first"]},
    {"term": "the same hybrid is IND-CCA if its second half is correct and IND-CCA, its first half is correct and C2PRI, and F keyed by the second half's secret is a one-point PRF, in the standard model: Adv <= Adv2(redSecond true) + prfAdvantage(redPRFSecond) + c2priAdvantage(redC2PRI) + Adv2(redSecond false)",
     "status": "proved (Privacy/HybridINDCCASecond.lean), the four reductions written as VCVio programs, the C2PRI step by VCVio's identical-until-bad lemma",
     "lean": ["run'_simulateQ_of_fst", "reorder_keys", "redPreSecond_compose", "redPostSecond_compose",
              "hybPostSecond_eq", "postBad_real", "prfPostSecond_compose", "flagImpl_fst", "flagImpl_agree",
              "flagImpl_mono", "flagImpl_inv", "hopSecond_real", "hopSecond_prf_real", "hopSecond_rand",
              "prfExp_false_eq_flagGame", "indccaExp_false_eq_flagGame", "flagGame_agree", "flagGame_bad_eq",
              "flagGame_bad_le", "prf_false_boolDist_le", "hybrid_indcca_of_second"]},
    {"term": "X-Wing's X25519 side, the combiner a random oracle: hybridRO with a correct first half and the Diffie-Hellman KEM is IND-CCA, Adv <= preHit + strongDHAdvantage(redSDH) + c2priAdvantage(redC2PRIrom), where preHit is the probability that the phase before the challenge caches the challenge's combiner input (raw X25519 is not IND-CCA as a KEM, so the standard-model theorem above does not apply to it)",
     "status": "proved (Privacy/XWingROM.lean), both reductions written as VCVio programs, the challenge step by VCVio's random-oracle programming lemma; preHit <= q/|F| proved for q random-oracle and decapsulation queries before the challenge and a generator of order |F| (preHit_le, xwing_indcca_of_x25519_bound)",
     "lean": ["XWingROM.advantage_eq", "XWingROM.hop", "XWingROM.mid_le_flag", "XWingROM.flag_pre_eq", "XWingROM.flag_inv", "XWingROM.rec_inv", "XWingROM.flag_dec_le", "XWingROM.merge_ro_P", "XWingROM.merge_ro_T", "XWingROM.simulateQ_lookup", "XWingROM.pre_proj", "XWingROM.post_proj", "XWingROM.pre_sim", "XWingROM.post_sim", "XWingROM.flag_ro_le", "XWingROM.xwing_indcca_of_x25519", "XWingROM.pre_step", "XWingROM.pre_keys", "XWingROM.hit_le", "XWingROM.preHit_le", "XWingROM.xwing_indcca_of_x25519_bound"],
     "lean_defined": ["hybridRO", "XWingROM.xwingRO", "XWingROM.strongDHExp", "XWingROM.strongDHAdvantage",
                      "XWingROM.preHit", "XWingROM.flagR", "XWingROM.redSDH", "XWingROM.redC2PRIrom", "XWingROM.counted"]},
    {"term": "X-Wing's ML-KEM side, the combiner a random oracle: hybridRO with a correct first half and the Diffie-Hellman KEM is IND-CCA, Adv <= Adv1(redMLKEM) + mlHit, where mlHit is the probability that the run caches the challenge's combiner input when ML-KEM's secret in it is replaced by an independent uniform one; mlHit <= (q1+q2)/|SS| for q1 and q2 random-oracle and decapsulation queries before and after the challenge. No assumption on X25519",
     "status": "proved (Privacy/XWingMLKEM.lean), the reduction redMLKEM written as a VCVio program that answers the adversary's random oracle by lazy sampling and its decapsulation queries with its own; the random world by VCVio's hidden-seed lemma (prEvent_realImpl_le_add_mul)",
     "lean": ["XWingROM.mlPre_compose", "XWingROM.mlPost_compose", "XWingROM.postK_real", "XWingROM.redPre_run", "XWingROM.redPost_run", "XWingROM.indccaExp_ml", "XWingROM.mlExp_true", "XWingROM.ml_real", "XWingROM.hsPre_real", "XWingROM.hsPost_real", "XWingROM.real_liftM", "XWingROM.hs_run", "XWingROM.mlExp_false", "XWingROM.ml_rand_eq", "XWingROM.hsPre_step", "XWingROM.hsPost_step", "XWingROM.hsGame_bound", "XWingROM.ideal_none", "XWingROM.hsPre_noDeriv", "XWingROM.hsPost_noDeriv", "XWingROM.isQueryBoundP_false", "XWingROM.hs_ideal", "XWingROM.ml_rand_le", "XWingROM.pr_le_add_boolDist", "XWingROM.xwing_indcca_of_mlkem", "XWingROM.mlHit_le", "XWingROM.xwing_indcca_of_mlkem_bound"],
     "lean_defined": ["XWingROM.k1Spec", "XWingROM.onDec", "XWingROM.mlPre", "XWingROM.mlPost", "XWingROM.redMLKEM", "XWingROM.postK", "XWingROM.mlExp",
                      "XWingROM.seedEnc", "XWingROM.hsPre", "XWingROM.hsPost", "XWingROM.hsGame", "XWingROM.mlHit", "XWingROM.pubQ", "XWingROM.derivQ"]},
    {"term": "for any KEM, key-revealing ANO-CCA <= IND-CCA(redANO true) + ciphertext-only ANO-CCA + IND-CCA(redANO false), in the standard model",
     "status": "proved (Privacy/HybridANOCCA.lean), redANO written as a VCVio program",
     "lean": ["ano_advantage_eq", "anoExp_true", "anoPre_compose", "anoPost_compose", "redANO_pre_bind",
              "hopANO_real", "hopANO_rand", "ano_of_ind_wano"]},
    {"term": "the hybrid's key-revealing ANO-CCA from its first half's IND-CCA, the combiner's PRF assumption and the hybrid's ciphertext-only anonymity",
     "status": "proved (hybrid_anocca_of_first)", "lean": ["hybrid_anocca_of_first"]},
    {"term": "for any KEM whose algorithms query a random oracle and whose key generation does not, key-revealing ANO-CCA <= IND-CCA(redANOR true) + ciphertext-only ANO-CCA + IND-CCA(redANOR false), in the random oracle model; and a query to the lazily sampled oracle whose answer is never used does not change a program's distribution",
     "status": "proved (Privacy/AnoROM.lean), redANOR written as a VCVio program",
     "lean": ["AnoROM.evalDist_ro_dummy", "AnoROM.boolBias_coin", "AnoROM.ind_advantage_eqR", "AnoROM.ano_advantage_eqR",
              "AnoROM.anoPre_composeR", "AnoROM.anoPost_composeR", "AnoROM.hopR", "AnoROM.ano_of_ind_wanoR"],
     "lean_defined": ["AnoROM.anoExpR", "AnoROM.wanoAdvantageR", "AnoROM.redANOR"]},
    {"term": "X-Wing's ciphertext-only anonymity from its first half's (Bao and Pan's structure), the combiner a random oracle",
     "status": "proved with the first half's anonymity strengthened to openAnoAdvantage (XWingROM.wano_eq), and from the first half's wANO-PCA with a decapsulation-collision term (XWingROM.xwing_wano_pca); in the standard model, for the hybrid with a PRF combiner, stated, not proved (Privacy/HybridANOCCA.lean)",
     "lean": ["XWingROM.wano_eq"]},
    {"term": "SAP receiver unlinkability, one payment, the derivations a random oracle: Adv <= IND-CCA(redInd true) + IND-CCA(redInd false) + 2(q1 + q2)/|SS| + ANO-CCA(redAno), for an adversary making q1 and q2 derivation queries in its two phases and a tweak that hides the spending key (TweakHides)",
     "status": "proved for the suite's KEM in the standard model (Privacy/Unlinkability.lean), redInd and redAno written as VCVio programs that make no decapsulation query; on the suite's own terms for every suite cited in the standard model (ML-KEM-1024's and the toys'). TweakHides follows from the tweaks acting transitively on the spending keys. For X-Wing's suite see the next term. Classical random oracle, one payment",
     "lean": ["unlinkAdvantage_eq", "hop_ind", "hit_le", "hop_hit", "tweakHides_of_transitive", "hop_tweak", "ano_eq", "hop_ano",
              "unlinkability", "unlinkabilityBound_ofCited"],
     "lean_defined": ["unlinkGame", "unlinkAdvantage", "redInd", "redAno", "TweakHides", "UnlinkabilityBound"]},
    {"term": "the same unlinkability bound for a KEM whose algorithms query a random oracle beside the derivation oracle, each advantage in the random oracle model, and for X-Wing's suite with its combiner as that oracle, the IND-CCA and ANO-CCA terms bounded by the suite's fields",
     "status": "proved (Privacy/UnlinkabilityROM.lean, unlinkabilityR, xwing_unlinkability, xwingSuite_unlinkability), the three reductions written as VCVio programs that make no decapsulation query; the derivation step uses two lazily sampled oracles nested in either order (nest_swap). Assumes key generation makes no oracle query, TweakHides and query bounds. Classical random oracle, one payment, SHA3-256 taken as a random oracle",
     "lean": ["UnlinkROM.nest_swap", "UnlinkROM.hs_leR", "UnlinkROM.unlinkAdvantageR_eq", "UnlinkROM.hop_indR", "UnlinkROM.hop_hitR", "UnlinkROM.hop_tweakR", "UnlinkROM.hop_anoR",
              "UnlinkROM.unlinkabilityR", "UnlinkROM.xwing_unlinkability", "UnlinkROM.xwingSuite_unlinkability"],
     "lean_defined": ["UnlinkROM.unlinkGameR", "UnlinkROM.unlinkAdvantageR", "UnlinkROM.redIndR", "UnlinkROM.redAnoR"]},
    {"term": "SAP receiver unlinkability for n payments to one of two receivers, by a hybrid over the payments: Adv_n <= the sum over i < n of the one-payment bound for the reduction redHyb i, each term with the derivation queries of all n payments (Q + n - 1, for Q the adversary's), that is n times the one-payment bound; for a suite's KEM in the standard model, for a KEM that queries a random oracle, and for X-Wing's suite",
     "status": "proved (Privacy/UnlinkabilityMulti.lean, multi_unlinkability, multi_le_mul, multi_unlinkability_ofCited, multi_unlinkabilityR, multi_le_mulR, xwing_multi_unlinkability, xwingSuite_multi_unlinkability) from the one-payment theorems, with their assumptions and no other; the reductions compute the other n - 1 payments from the public keys with their own derivation queries. No scanning oracle, classical random oracle",
     "lean": ["UnlinkMulti.oneFixed_red", "UnlinkMulti.multi_le_sum", "UnlinkMulti.budget_sum", "UnlinkMulti.multiUnlinkAdvantage_one",
              "UnlinkMulti.multi_le_sum_std", "UnlinkMulti.multi_unlinkability", "UnlinkMulti.multi_le_mul",
              "UnlinkMulti.multi_unlinkability_of_bound", "UnlinkMulti.multi_unlinkability_ofCited",
              "UnlinkMulti.multi_le_sumR", "UnlinkMulti.multi_unlinkabilityR", "UnlinkMulti.multi_le_mulR",
              "UnlinkMulti.xwing_multi_unlinkability", "UnlinkMulti.xwingSuite_multi_unlinkability"],
     "lean_defined": ["UnlinkMulti.MultiAdversary", "UnlinkMulti.multiGame", "UnlinkMulti.hyb", "UnlinkMulti.redPre",
                      "UnlinkMulti.redPost", "UnlinkMulti.multiUnlinkGame", "UnlinkMulti.multiUnlinkAdvantage",
                      "UnlinkMulti.redHyb", "UnlinkMulti.multiUnlinkGameR", "UnlinkMulti.multiUnlinkAdvantageR",
                      "UnlinkMulti.redHybR"]},
    {"term": "SAP receiver unlinkability, one payment, with a scan oracle for either receiver (decapsulate any announcement, derive its tweak and view tag, accept if both match), scans of the challenge ciphertext refused after the challenge: Adv <= IND-CCA(redIndS true) + IND-CCA(redIndS false) + 2(q1 + q2 + qs1 + qs2)/|SS| + ANO-CCA(redAnoS), for an adversary making q1, q2 derivation queries and qs1, qs2 scan queries in its two phases, and TweakHides",
     "status": "proved for the suite's KEM in the standard model (Privacy/UnlinkabilityScan.lean), redIndS and redAnoS written as VCVio programs that answer scans with the IND-CCA and ANO-CCA games' decapsulation oracles or with a key they generated; on the suite's own terms for every suite cited in the standard model. The refusal is of a receiver acting on the payment itself, which is outside the model. Classical random oracle, one payment",
     "lean": ["UnlinkScan.redImpl_run", "UnlinkScan.scanAdvantage_eq", "UnlinkScan.hop_indS", "UnlinkScan.hit_leS", "UnlinkScan.hop_hitS",
              "UnlinkScan.hop_tweakS", "UnlinkScan.ano_eqS", "UnlinkScan.hop_anoS", "UnlinkScan.scan_unlinkability",
              "UnlinkScan.scanUnlinkabilityBound_ofCited"],
     "lean_defined": ["UnlinkScan.ScanAdversary", "UnlinkScan.scanCheck", "UnlinkScan.scanImpl", "UnlinkScan.scanGame",
                      "UnlinkScan.scanAdvantage", "UnlinkScan.redIndS", "UnlinkScan.redAnoS", "UnlinkScan.ScanUnlinkabilityBound"]},
    {"term": "the same scan-oracle unlinkability bound for a KEM whose algorithms query a random oracle beside the derivation oracle, each advantage in the random oracle model, and for X-Wing's suite, whose decapsulation in a scan queries the combiner oracle, the IND-CCA and ANO-CCA terms bounded by the suite's fields",
     "status": "proved (Privacy/UnlinkabilityScanROM.lean, scan_unlinkabilityR, xwing_scan_unlinkability, xwingSuite_scan_unlinkability), the three reductions written as VCVio programs that answer scans with the games' decapsulation oracles or a key they generated. Assumes key generation makes no oracle query, TweakHides and query bounds. Classical random oracle, one payment, SHA3-256 taken as a random oracle",
     "lean": ["UnlinkScan.redImplR_run", "UnlinkScan.scanAdvantageR_eq", "UnlinkScan.hop_indSR", "UnlinkScan.hop_hitSR",
              "UnlinkScan.hop_tweakSR", "UnlinkScan.hop_anoSR", "UnlinkScan.scan_unlinkabilityR",
              "UnlinkScan.xwing_scan_unlinkability", "UnlinkScan.xwingSuite_scan_unlinkability"],
     "lean_defined": ["UnlinkScan.ScanAdversaryR", "UnlinkScan.scanImplR", "UnlinkScan.scanGameR", "UnlinkScan.scanAdvantageR",
                      "UnlinkScan.redIndSR", "UnlinkScan.redAnoSR"]},
    {"term": "SAP receiver unlinkability for n payments on a pairwise channel with an established key k (uniform, independent), each payment's stream secret F k x at a (label, counter) input x the adversary names, inputs distinct, the adversary seeing both spending keys and each payment's view tag and stealth key: Adv <= PRF(redPRF true) + PRF(redPRF false) + (2 n Q + n (n - 1))/|SS| for an adversary making Q derivation queries, under TweakHides; at most PRF + PRF + 2 n q/|SS| with q = Q + n",
     "status": "proved for an abstract PRF F in the standard model (Privacy/UnlinkabilityChannel.lean, chan_unlinkability, chan_unlinkability_le), redPRF written as a VCVio program that uses only its oracle and the adversary; the PRF term once for the channel, no KEM term. The n (n - 1)/|SS| term, a collision between two of the channel's secrets, is beyond the claim's 2 n q/|S| when q counts the adversary's queries alone. Real or random: each receiver's n payments are within the PRF term of n payments with fresh uniform secrets (chan_real_or_random), and within it plus the guessing term of n payments with fresh tweaks and view tags (chan_real_or_fresh). With the hash a random oracle, H(k, .) for a uniform k is a PRF with advantage at most qH/|K| against a distinguisher making qH hash queries (romPrf_le). Not proved: the channel game with the adversary given the hash, and the deployed tweak range [1, N - 1], which would add at most n/(N - 1). The key derived from the opening payment is the next term",
     "lean": ["UnlinkChannel.chanAdvantage_eq", "UnlinkChannel.rf_loop", "UnlinkChannel.hop_prf", "UnlinkChannel.hyb_avg",
              "UnlinkChannel.hs_real", "UnlinkChannel.hs_ideal", "UnlinkChannel.hsJ_bound", "UnlinkChannel.hs_le",
              "UnlinkChannel.hop_fresh", "UnlinkChannel.guess_sum", "UnlinkChannel.tweak_loop", "UnlinkChannel.hop_tweak",
              "UnlinkChannel.chan_real_or_random", "UnlinkChannel.chan_real_or_fresh", "UnlinkChannel.chan_unlinkability",
              "UnlinkChannel.chan_unlinkability_le", "UnlinkChannel.romPrf_le"],
     "lean_defined": ["UnlinkChannel.ChanAdversary", "UnlinkChannel.pay", "UnlinkChannel.chanGame", "UnlinkChannel.chanAdvantage",
                      "UnlinkChannel.realExp", "UnlinkChannel.prfAdvantage", "UnlinkChannel.redPRF", "UnlinkChannel.derFS",
                      "UnlinkChannel.derFD", "UnlinkChannel.hyb", "UnlinkChannel.hsJ", "UnlinkChannel.romPrfAdvantage"]},
    {"term": "SAP receiver unlinkability for an opening payment and n payments on the pairwise channel whose key the opening derives: the opening a ciphertext of the suite's KEM to the receiver a hidden bit picks, one random oracle on the KEM's shared secret giving the opening's tweak, view tag and the channel key k, then n payments to the same receiver, each payment's stream secret F k x at a (label, counter) input x the adversary names, inputs distinct, its tweak and view tag from a second random oracle, the adversary seeing both meta-addresses, the opening's ciphertext, view tag and stealth key and each payment's view tag and stealth key: Adv <= IND-CCA(redIndO true) + IND-CCA(redIndO false) + 2 q_O/|SS_kem| + PRF(redPRF (chanOf true true)) + PRF(redPRF (chanOf false false)) + (2 n Q + n (n - 1))/|SS| + ANO-CCA(redAnoO) for an adversary making q_O queries to the opening's oracle and Q channel derivation queries, under TweakHides",
     "status": "proved for the suite's KEM in the standard model and an abstract PRF F (Privacy/UnlinkabilityChannelOpen.lean, open_chan_unlinkability), the reductions written as VCVio programs, redIndO and redAnoO making no decapsulation query; the KEM terms once, whatever n is. Real or fresh: for each receiver the opening and the n payments are within IND-CCA + q_O/|SS_kem| + PRF + (n Q + n (n - 1)/2)/|SS| of the opening and n payments with fresh tweaks and view tags (open_real_or_fresh). Modeling simplification: the drafts derive the opening's tweak and view tag and those of the channel payments with the same hash under the same labels, and this model keeps the opening's oracle and the channel's derivation oracle apart. Not proved: the KEM with its combiner as a random oracle (X-Wing's suite), the two derivations as one oracle, the range-checked tweak [1, N - 1], and the channel game with the adversary given the hash behind F",
     "lean": ["UnlinkChannelOpen.openChanAdvantage_eq", "UnlinkChannelOpen.runN_expO", "UnlinkChannelOpen.hop_indO",
              "UnlinkChannelOpen.rand_dist", "UnlinkChannelOpen.hop_hitO", "UnlinkChannelOpen.ideal_chan",
              "UnlinkChannelOpen.inner_loop", "UnlinkChannelOpen.chanOf_pre_bound", "UnlinkChannelOpen.chanOf_step_bound",
              "UnlinkChannelOpen.chanOf_guess_bound", "UnlinkChannelOpen.tweak_open", "UnlinkChannelOpen.hop_tweakO",
              "UnlinkChannelOpen.ano_eqO", "UnlinkChannelOpen.hop_anoO", "UnlinkChannelOpen.open_real_or_fresh",
              "UnlinkChannelOpen.open_chan_unlinkability"],
     "lean_defined": ["UnlinkChannelOpen.openSpec", "UnlinkChannelOpen.OpenChanAdversary", "UnlinkChannelOpen.openChanGame",
                      "UnlinkChannelOpen.openChanAdvantage", "UnlinkChannelOpen.expO", "UnlinkChannelOpen.redIndO",
                      "UnlinkChannelOpen.randO", "UnlinkChannelOpen.chanOf", "UnlinkChannelOpen.redAnoO"]},
    {"term": "salted FrodoKEM's Fujisaki-Okamoto transform with implicit rejection, in the random oracle model over an abstract PKE: key-revealing ANO-CCA <= IND-CCA(redANOR true) + ciphertext-only ANO-CCA + IND-CCA(redANOR false)",
     "status": "proved (Privacy/SaltedFO.lean, saltedFO_ano, from AnoROM.ano_of_ind_wanoR). The model takes the two SHAKE calls as one random oracle, gives the coins directly and uses pk for pkh",
     "lean": ["SaltedFO.saltedFO_ano"], "lean_defined": ["SaltedFO.saltedFO"]},
    {"term": "salted FrodoKEM's transform over an abstract PKE, for a key pair (pk, sk) at which decryption of an encryption with uniform coins fails with probability at most delta and encryption with uniform coins hits any fixed ciphertext with probability at most gamma: decapsulation answered from the random oracle's table without sk is within delta * (qG + qD) + gamma * qD in total variation, for a program making qG queries at (pk, u, salt) points and qD decapsulation queries, in the classical random oracle model; over a key generation gamma-spread at every key pair it outputs, with delta the expected correctness error (delta-correctness)",
     "status": "proved (Privacy/SaltedFOSim.lean, Privacy/SaltedFODecaps.lean, decaps_sim at a key pair, decaps_sim_kg over key generation): identical until bad, the values at points the program did not query drawn late with the pending re-encryption checks as constraints, and a potential bound on the bad event",
     "lean": ["SaltedFO.x_agree", "SaltedFO.kernel_step", "SaltedFO.x_sim_fill", "SaltedFO.d_run", "SaltedFO.d_bad_le", "SaltedFO.decaps_sim", "SaltedFO.decaps_sim_kg"],
     "lean_defined": ["SaltedFO.realImpl", "SaltedFO.simImpl", "SaltedFO.corrErr", "SaltedFO.expCorrErr"]},
    {"term": "salted FrodoKEM's transform over an abstract PKE that is delta-correct (expCorrErr at most delta) and gamma-spread at every key pair it outputs: IND-CCA <= 2 * (delta * (qG1 + 1 + qG2 + qD1 + qD2) + gamma * (qD1 + qD2)) + 2 * (IND-CPA(cpaRed) + (qG1 + qG2) / |Msg| + (qH1 + qD1 + qH2 + qD2) / |Seed|), for an adversary whose two phases make qG1, qH1, qD1 and qG2, qH2, qD2 queries to the first oracle, the second oracle and decapsulation, in the classical random oracle model",
     "status": "proved (Privacy/SaltedFOCCA.lean, saltedFO_indcca): VCVio's game with the bit fixed as one program (indExp_run), decapsulation from the table (decaps_sim_kg), the challenge's two oracle values made fresh, identical until bad (chal_hop, sf_hop), the first oracle's point reduced to the encryption's one-time IND-CPA (cpaExp, cpaAdvantage) by cpaRed, a VCVio program that simulates the oracle and decapsulation without the secret key (badG_eq, cpa_false_le), and the second oracle's point guessed (badH_le). The model is SaltedFO.lean's. Classical random oracle",
     "lean": ["SaltedFO.indExp_run", "SaltedFO.sf_run", "SaltedFO.post_hop", "SaltedFO.chal_hop", "SaltedFO.sf_hop",
              "SaltedFO.gameP_boundG", "SaltedFO.gameP_boundD", "SaltedFO.adv_le_bad", "SaltedFO.run_keys",
              "SaltedFO.badH_le", "SaltedFO.badG_eq", "SaltedFO.cpa_false_le", "SaltedFO.badF_le", "SaltedFO.saltedFO_indcca"],
     "lean_defined": ["SaltedFO.gameP", "SaltedFO.chalF", "SaltedFO.fGame", "SaltedFO.badF", "SaltedFO.cpaExp",
                      "SaltedFO.cpaAdvantage", "SaltedFO.cpaRed"]},
    {"term": "salted FrodoKEM's transform over an abstract PKE that is delta-correct and gamma-spread at every key pair it outputs: ciphertext-only ANO-CCA (wanoAdvantageR) <= 2 * (delta * (qG + 1 + qD) + gamma * qD) + 2 * (delta * (qG + qD) + gamma * qD) + 2 * (qG / |Msg| + qH / |Seed|) + the sum over b of IND-CPA(cpaRed (redANOR b)) + PRCT(prctRed (redANOR b)), where PRCT is the advantage against the encryption's pseudorandom ciphertexts, qG = qG1 + qD1 + qG2 + qD2, qD = qD1 + qD2 and qH = qH1 + 2 * qD1 + qH2 + 2 * qD2, for an anonymity adversary whose two phases make qG1, qH1, qD1 and qG2, qH2, qD2 queries to the first oracle, the second oracle and decapsulation under either key, in the classical random oracle model; and IND-CPA <= the sum of two PRCT advantages",
     "status": "proved (Privacy/SaltedFOANO.lean, saltedFO_wano, cpa_le_prct): AnoROM.hopR makes each fixed-bit game the IND-CCA game with a uniform key against redANOR b, which decapsulates under the other key itself; rnd_hop moves that game to rndFO, saltedFO with a uniform challenge, by decaps_sim_kg for each game, sf_hop and badF_le from the IND-CCA proof, and prctRed, a VCVio program that simulates the oracle and decapsulation without the secret key (prct_real, prct_rnd); against rndFO the anonymity game does not depend on the bit (anoExp_rnd). No term for a collision of the two public keys enters. redANOR's query bounds come from the adversary's (red_boundG, red_boundH, red_boundD). The model is SaltedFO.lean's. Classical random oracle",
     "lean": ["SaltedFO.redANOR_rnd", "SaltedFO.anoExp_rnd", "SaltedFO.indExp_runR", "SaltedFO.sr_run",
              "SaltedFO.gameR_boundG", "SaltedFO.gameR_boundD", "SaltedFO.cpa_le_prct", "SaltedFO.prct_real",
              "SaltedFO.prct_rnd", "SaltedFO.rnd_hop", "SaltedFO.redANOR_pre_bound", "SaltedFO.redANOR_post_bound",
              "SaltedFO.red_boundG", "SaltedFO.red_boundH", "SaltedFO.red_boundD", "SaltedFO.saltedFO_wano"],
     "lean_defined": ["SaltedFO.rndFO", "SaltedFO.toRndI", "SaltedFO.toRndA", "SaltedFO.gameR",
                      "SaltedFO.PRCTAdversary", "SaltedFO.prctExp", "SaltedFO.prctAdvantage", "SaltedFO.cpaToPrct",
                      "SaltedFO.prctRed", "SaltedFO.isGA", "SaltedFO.isHA", "SaltedFO.isDA"]},
    {"term": "salted FrodoKEM's transform under the same hypotheses: key-revealing ANO-CCA <= 6 * (delta * (qG + 1 + qD) + gamma * qD) + 2 * (delta * (qG + qD) + gamma * qD) + 6 * (qG / |Msg| + qH / |Seed|) + the sum over b of 3 * IND-CPA(cpaRed (redANOR b)) + PRCT(prctRed (redANOR b)), in the classical random oracle model",
     "status": "proved (Privacy/SaltedFOANO.lean, saltedFO_ano_bound): saltedFO_ano's bound with its two IND-CCA terms bounded by saltedFO_indcca at redANOR's query bounds and its ciphertext-only term by saltedFO_wano. Classical random oracle",
     "lean": ["SaltedFO.saltedFO_ano_bound"]},
    {"term": "FrodoPKE over ZMod q (FrodoPKE.kg, enc, dec, spec/kem/KemSpec/Frodo.lean's PKE with A uniform and the error distribution chi the image of a uniform 16-bit string under a sampler smp): gamma-spread with gamma = chiMax smp ^ (mbar * n), the largest probability of chi to the power mbar * n",
     "status": "proved (Privacy/FrodoPKE.lean, enc_spread, from entries_le: S' A + E' fixes E' once S' is drawn). Computed, not proved in Lean: chiMax = 9288/65536 for FrodoKEM-640's table, so gamma <= (9288/65536)^5120, about 2^-14432; 11278/65536 and 18286/65536 for FrodoKEM-976 and -1344, gamma below 2^-19822 and 2^-19800. The model takes A uniform where FrodoKEM expands it from seedA, takes the sampler as a parameter and works over ZMod q, not bytes",
     "lean": ["FrodoPKE.entries_le", "FrodoPKE.enc_spread"],
     "lean_defined": ["FrodoPKE.kg", "FrodoPKE.enc", "FrodoPKE.dec", "FrodoPKE.lweReal", "FrodoPKE.lweRand",
                      "FrodoPKE.lweExp", "FrodoPKE.lweAdvantage", "FrodoPKE.chiMax"]},
    {"term": "FrodoPKE's pseudorandom ciphertexts and one-time IND-CPA from decision LWE, with LWE1 for n samples and nbar secrets of dimension n and LWE2 for n + nbar samples and mbar secrets, A uniform and secrets and errors from chi: PRCT(A) <= LWE1(keyRed A true) + LWE2(ctRed A) + LWE1(keyRed A false), and IND-CPA(A) <= LWE1(keyRed A_t true) + LWE2(ctRed A_t) + LWE2(ctRed A_f) + LWE1(keyRed A_f true), A_b the adversary that keeps message b",
     "status": "proved (Privacy/FrodoLWE.lean, prct_le_lwe, cpa_le_lwe): keyRed reads LWE1 samples transposed as the public key (key_real, key_rand); with the key uniform, ctRed reads LWE2 samples over [A | U] as the ciphertext, a uniform matrix plus a fixed one being uniform (ct_real, ct_rand). Both are VCVio programs that use only their samples, the public sampler and the adversary. PRCT's experiment with a uniform ciphertext keeps the real key, so its bound adds a key hop back; IND-CPA's has a key hop and a ciphertext hop per message, cpaAdvantage being twice |Pr[b' = b] - 1/2|. The model is FrodoPKE.lean's",
     "lean": ["FrodoPKE.unif_bind_bij", "FrodoPKE.unif_pair_bij", "FrodoPKE.transpose_bij", "FrodoPKE.joinCols_bij",
              "FrodoPKE.mul_joinCols", "FrodoPKE.map_joinCols", "FrodoPKE.joinCols_add", "FrodoPKE.prctExp_eq",
              "FrodoPKE.key_real", "FrodoPKE.key_rand", "FrodoPKE.ct_real", "FrodoPKE.ct_rand",
              "FrodoPKE.prct_le_lwe", "FrodoPKE.cpaExp_eq", "FrodoPKE.cpa_le_lwe"],
     "lean_defined": ["FrodoPKE.joinCols", "FrodoPKE.leftCols", "FrodoPKE.rightCols", "FrodoPKE.prctBody",
                      "FrodoPKE.unifExp", "FrodoPKE.keyRed", "FrodoPKE.ctRed"]},
    {"term": "salted FrodoKEM (saltedFO over FrodoPKE) with correctness error at most delta: IND-CCA and key-revealing ANO-CCA bounded as in saltedFO_indcca and saltedFO_ano_bound with gamma = chiMax ^ (mbar * n) and each IND-CPA and PRCT term replaced by the decision-LWE sums of cpa_le_lwe and prct_le_lwe (cpaLWE, prctLWE), in the classical random oracle model",
     "status": "proved (Privacy/FrodoLWE.lean, saltedFrodo_indcca, saltedFrodo_ano): saltedFO_indcca and saltedFO_ano_bound with enc_spread, cpa_le_lwe and prct_le_lwe. They rest on decision LWE and delta alone; delta is a hypothesis (expCorrErr <= delta). The model is SaltedFO.lean's and FrodoPKE.lean's. Classical random oracle",
     "lean": ["FrodoPKE.saltedFrodo_indcca", "FrodoPKE.saltedFrodo_ano"],
     "lean_defined": ["FrodoPKE.cpaLWE", "FrodoPKE.prctLWE"]},
    {"term": "FrodoPKE's correctness error delta, the hardness of decision LWE, and saltedFO's correctness",
     "status": "assumed, cited, not proved: delta is a hypothesis of saltedFrodo_indcca and saltedFrodo_ano; the FrodoKEM specification reports decryption failure probabilities 2^-138.7, 2^-199.6 and 2^-252.5 for FrodoKEM-640, -976 and -1344. Decision LWE's advantages are terms of the bounds. saltedFO's correctness is not stated"},
    {"term": "two core KEMs over the same types that agree on a set Good of key-generation coins (the same key pair, and under it the same encapsulation for all coins and the same decapsulation of every ciphertext), eps = Pr[coins not in Good]: the IND-CCA and ANO-CCA games are within eps and 2 eps in total variation, so the probabilities of winning differ by at most eps and 2 eps; VCVio's IND-CCA and ANO-CCA advantages, the Boolean bias 2 |Pr[win] - 1/2|, differ by at most 2 eps and 4 eps; the correctness errors by at most eps",
     "status": "proved (Privacy/Link.lean, identical until bad). The bounds on the advantages are twice those on the probabilities of winning because VCVio's advantage is a bias; they cannot be lowered to eps and 2 eps in general",
     "lean": ["Link.etv_bind_le", "Link.boolBias_le_of_etv", "Link.ind_etv", "Link.ind_transfer", "Link.ano_etv",
              "Link.ano_transfer", "Link.corr_transfer"],
     "lean_defined": ["Link.BytesN", "Link.ofFns", "Link.castInd", "Link.castAno", "Link.AgreeAt"]},
    {"term": "a program that refines a specification (KemSpec.RefinesOn of spec/kem) on a domain that the specification's key generation keeps (Closed), both as core KEMs over byte strings of fixed lengths with uniform coins: IND-CCA advantages within 2 epsDom, ANO-CCA advantages within 4 epsDom, correctness errors within epsDom, epsDom the probability that uniform key-generation coins fall outside the domain",
     "status": "proved (Privacy/Link.lean)",
     "lean": ["Link.prEvent_fst", "Link.agreeAt_of_refines", "Link.refines_ind", "Link.refines_ind_le", "Link.refines_ano",
              "Link.refines_ano_le", "Link.refines_corr"],
     "lean_defined": ["Link.Lengths", "Link.core", "Link.Closed", "Link.epsDom", "Link.coreInd", "Link.coreAno"]},
    {"term": "ML-KEM-512, -768 and -1024: the constant-time programs (KemImpl.Correct.progMLKEM) and FIPS 203's internal algorithms (KemSpec.MLKEM.det) as core KEMs: IND-CCA advantages within 2 mlkemEpsDom p, ANO-CCA advantages within 4 mlkemEpsDom p, correctness errors within mlkemEpsDom p",
     "status": "proved (Privacy/LinkMLKEM.lean) from KemImpl.Correct.mlkem_refines of spec/kem: the specification's output lengths on every input of the right lengths, for every parameter set (specLengths), and its domain kept by key generation (mlkemClosed, ek_rho, dk_rho). mlkemEpsDom p is a named term, below",
     "lean": ["Link.size_keyGenInternal", "Link.size_encapsInternal", "Link.size_decapsInternal", "Link.specLengths",
              "Link.progLengths", "Link.ek_rho", "Link.dk_rho", "Link.mlkemClosed", "Link.mlkem_ind", "Link.mlkem_ind_le",
              "Link.mlkem_ano", "Link.mlkem_ano_le", "Link.mlkem_corr"],
     "lean_defined": ["Link.specKEM", "Link.progKEM", "Link.sampleBound"]},
    {"term": "X-Wing: the constant-time programs (KemImpl.Correct.progXWing) and draft-06 over FIPS 203's ML-KEM-768 and RFC 7748's X25519 (KemSpec.XWing.det) as core KEMs: IND-CCA advantages within 2 xwingEpsDom, ANO-CCA advantages within 4 xwingEpsDom, correctness errors within xwingEpsDom",
     "status": "proved (Privacy/LinkXWing.lean) from KemImpl.Correct.xwing_refines of spec/kem: the specification's output lengths (xwingSpecLengths) and its domain kept by key generation (xwingClosed). xwingEpsDom is a named term, below",
     "lean": ["Link.xwingSpecLengths", "Link.xwingProgLengths", "Link.xwingClosed", "Link.xwing_ind", "Link.xwing_ind_le",
              "Link.xwing_ano", "Link.xwing_ano_le", "Link.xwing_corr"],
     "lean_defined": ["Link.xwingSpecKEM", "Link.xwingProgKEM"]},
    {"term": "X-Wing's specification (KemSpec.XWing.det) is hybridFn with first half ML-KEM-768's specification, second half X25519 on byte strings (key pair (X25519(x, 9), x)) and combiner SHA3-256 over X-Wing's input order and label, the seed's SHAKE256 expansion giving the halves' key-generation coins: key generation, encapsulation and decapsulation as equations on all inputs of the right lengths",
     "status": "proved (Privacy/LinkXWing.lean); every byte of X-Wing's outputs is one of the hybrid's. The privacy theorems of Privacy/XWing*.lean are about hybridRO with dhKEM, a random-oracle combiner and independent coins for the halves. SpecSuites.xwingSpecSuite (below) carries them to this byte-level hybrid, with SHA3-256 taken as the random oracle and both halves' key coins expanded from one seed by SHAKE256 (a named PRG term); X-Wing's programs as one suite are open",
     "lean": ["Link.xwingDet_keyGen", "Link.xwingDet_encaps", "Link.xwingDet_decaps", "Link.x25519Lengths",
              "Link.append_extract", "Link.xwing_keyGen_eq_hybrid", "Link.xwing_encaps_eq_hybrid",
              "Link.xwing_decaps_eq_hybrid"],
     "lean_defined": ["Link.x25519Det", "Link.x25519KEM", "Link.xwingCombiner", "Link.xwingHybrid", "Link.expandSeed"]},
    {"term": "X25519 on byte strings (x25519KEM): its ciphertext X25519(e, 9) does not depend on the receiver's key (KEM.CtIndep), so the hybrid's ANO-CCA theorem applies to it",
     "status": "proved (Privacy/SpecSuites.lean, x25519KEM_ctIndep through core_ctIndep). Its correctness (RFC 7748) is not proved; it enters only the correctness bound, as a hypothesis x25519KEM.corrErr <= delta2, which is 0 if x25519KEM.Correct (x25519KEM_corrErr_eq_zero)",
     "lean": ["SpecSuites.core_encaps_snd", "SpecSuites.core_ctIndep",
              "SpecSuites.x25519Det_encaps", "SpecSuites.x25519KEM_ctIndep",
              "SpecSuites.x25519KEM_corrErr_eq_zero"],
     "lean_defined": ["SpecSuites.fintypeBytesN"]},
    {"term": "a hybrid with key generation from a seed expanded by a generator G (both halves' key coins G's output), as an ERCSuiteErr in the random oracle model (hybSeedSuiteErr): correctness bound delta1 + delta2 + PRG(corrPRG), IND-CCA Adv <= (Adv1(redFirst) + 2 PRG(hybPRGInd)) + (mlHit + delta1), ANO-CCA Adv <= (Adv1(redFirst A1) + openAnoAdvantage(redOpenG) + Adv1(redFirst A0) + 2 (PRG(hybPRGAno0) + PRG(hybPRGAno1))) + ((mlHit A1 + delta1) + (mlHit A0 + delta1))",
     "status": "proved (Privacy/SpecSuites.lean, corrErr_hybridSeedFn_le, hybSeedSuiteErr from SeedPRG.hybSeeded_indcca and SeedPRG.hybSeeded_anocca). The halves' correctness errors are over uniform key coins; with the key coins from G the error moves by at most G's advantage against corrPRG, the distinguisher that checks one encapsulation at the coins it is given. Classical random oracle",
     "lean": ["SpecSuites.evalDist_true_eq", "SpecSuites.evalDist_false_eq",
              "SpecSuites.corrErr_eq_evalDist", "SpecSuites.ind_rearrange",
              "SpecSuites.ano_rearrange", "SpecSuites.seed_keygen",
              "SpecSuites.corrErr_hybridSeedFn_le", "SpecSuites.hybSeedSuiteErr_kem",
              "SpecSuites.hybSeedSuiteErr_corrBound", "SpecSuites.hybSeedSuiteErr_ind_bound"],
     "lean_defined": ["SpecSuites.hybridSeedFn", "SpecSuites.seedModel", "SpecSuites.corrPRG",
                      "SpecSuites.seedIndCited", "SpecSuites.seedAnoCited",
                      "SpecSuites.hybSeedSuiteErr"]},
    {"term": "X-Wing's specification as an ERCSuiteErr (xwingSpecSuite, suite 0x01): hybSeedSuiteErr with FIPS 203's ML-KEM-768 (specKEM mlkem768), X25519 on bytes, 32-byte keys, the combiner SHA3-256 as the random oracle and key generation from the 32-byte seed by SHAKE256 (xwingSeedG); its key generation, encapsulation and decapsulation are XWing.det's; correctness bound delta1 + delta2 + PRG(corrPRG), the generator term SHAKE256's own advantage",
     "status": "proved (Privacy/SpecSuites.lean, xwingSeeded_keyGen_spec, xwingSeeded_encaps_spec, xwingSeeded_decaps_spec, prgAdvantage_xwingSeedG). The plan's correctness bound delta1 + delta2 does not follow from the hypotheses: delta1 bounds ML-KEM-768's error over uniform d ‖ z, and X-Wing derives d ‖ z from the seed by SHAKE256; the bound proved adds SHAKE256's advantage against corrPRG, the same named term as in the IND-CCA and ANO-CCA fields. Classical random oracle",
     "lean": ["SpecSuites.xwingSeeded_keygen", "SpecSuites.xwingSeeded_keyGen_spec",
              "SpecSuites.xwingSeeded_encaps_spec", "SpecSuites.xwingSeeded_decaps_spec",
              "SpecSuites.prgAdvantage_xwingSeedG", "SpecSuites.xwingSpecSuite_kem",
              "SpecSuites.xwingSpecSuite_corrBound"],
     "lean_defined": ["SpecSuites.xwingSeedG", "SpecSuites.xwingSeededKEM",
                      "SpecSuites.xwingShakeDist", "SpecSuites.xwingSpecIndCited",
                      "SpecSuites.xwingSpecAnoCited", "SpecSuites.xwingSpecSuite"]},
    {"term": "ML-KEM-1024 as an ERCSuiteErr on FIPS 203's specification (mlkem1024SpecSuite: IND-CCA and ANO-CCA cited, correctness error at most delta) and on the constant-time programs (mlkem1024ProgSuite: IND-CCA Adv_prog <= Adv_spec(coreInd) + 2 mlkemEpsDom, ANO-CCA Adv_prog <= Adv_spec(coreAno) + 4 mlkemEpsDom, correctness bound delta + mlkemEpsDom); for ML-KEM-512, -768 and -1024, the programs' open anonymity is at most the specification's plus 4 mlkemEpsDom",
     "status": "proved (Privacy/SpecSuites.lean, from Link.mlkem_ind_le, Link.mlkem_ano_le and Link.mlkem_corr; open_transfer, refines_open, mlkem_open_le), the program suite's assumptions the specification suite's advantages",
     "lean": ["SpecSuites.mlkem_corrErr_le", "SpecSuites.openExp_eq", "SpecSuites.openRest_congr",
              "SpecSuites.open_etv", "SpecSuites.open_transfer", "SpecSuites.refines_open",
              "SpecSuites.mlkem_open_le", "SpecSuites.hp1024",
              "SpecSuites.mlkem1024ProgSuite_indAdvantage",
              "SpecSuites.mlkem1024ProgSuite_corrBound"],
     "lean_defined": ["SpecSuites.openRest", "SpecSuites.mlkem1024SpecSuite",
                      "SpecSuites.mlkemProgIndCited", "SpecSuites.mlkemProgAnoCited",
                      "SpecSuites.mlkem1024ProgSuite"]},
    {"term": "the hybrid on ML-KEM-768's programs and X25519 on bytes, the combiner a random oracle (hybRO (progKEM mlkem768) x25519KEM): IND-CCA Adv <= Adv_spec(coreInd (redFirst A)) + 2 mlkemEpsDom + mlHit + (delta1 + mlkemEpsDom), and ANO-CCA with each first-half term so bounded and the open anonymity openAnoAdvantage_spec(coreAno (redOpenG A)) + 4 mlkemEpsDom",
     "status": "proved (Privacy/SpecSuites.lean, xwingProg_indcca, xwingProg_anocca), with delta1 the specification's correctness bound. The halves' key coins are independent and uniform; the theorem does not cover the seed's expansion or SHA3-256 as a function, and is not linked to xwingProgKEM except through the specification. Classical random oracle",
     "lean": ["SpecSuites.hp768", "SpecSuites.xwingProg_indcca", "SpecSuites.xwingProg_anocca"],
     "lean_defined": ["SpecSuites.hybProg", "SpecSuites.roProg"]},
    {"term": "the correctness errors of FIPS 203's ML-KEM-768 and ML-KEM-1024 specifications (specKEM) are at most delta1 and delta, and X25519's on bytes at most delta2",
     "status": "assumed: hypotheses h1 and h2 of xwingSpecSuite and hdelta of mlkem1024SpecSuite and mlkem1024ProgSuite. FIPS 203 (Table 1) lists decryption failure rates of 2^-164.8 for ML-KEM-768 and 2^-174.8 for ML-KEM-1024; that they bound KEM.corrErr of specKEM is not proved. delta2 = 0 follows from x25519KEM.Correct (RFC 7748), which is not proved"},
    {"term": "SHAKE256 as a pseudorandom generator from a uniform 32-byte seed to the 96 bytes of X-Wing's key coins (prgAdvantage of expandSeed)",
     "status": "assumed: the named term SeedPRG.prgAdvantage, not proved"},
    {"term": "SAP receiver unlinkability for one payment, for n payments and with a scan oracle, for an ERCSuiteErr (a correctness-error bound in place of perfect correctness) in the standard model: the bounds of Unlinkability.lean, UnlinkabilityMulti.lean and UnlinkabilityScan.lean, whatever the correctness error; on the suite's own terms for any suite whose IND-CCA and ANO-CCA fields bound the KEM's advantages, and for every suite cited in the standard model",
     "status": "proved (Privacy/UnlinkabilityErr.lean, Privacy/UnlinkabilityScanErr.lean, namespace UnlinkErr). The ERCSuite proofs never use the correctness field, and are carried over with the suite's type changed; TweakHides, isDerive, isDeriveQ, isScanQ and the hybrid over the payments are reused. Classical random oracle",
     "lean": ["UnlinkErr.unlinkAdvantage_eq", "UnlinkErr.hop_ind", "UnlinkErr.hit_le",
              "UnlinkErr.hop_hit", "UnlinkErr.hop_tweak", "UnlinkErr.ano_eq", "UnlinkErr.hop_ano",
              "UnlinkErr.unlinkability", "UnlinkErr.unlinkabilityBound_of_le",
              "UnlinkErr.unlinkabilityBound_ofCited", "UnlinkErr.multiUnlinkAdvantage_one",
              "UnlinkErr.multi_le_sum_std", "UnlinkErr.multi_unlinkability",
              "UnlinkErr.multi_le_mul", "UnlinkErr.multi_unlinkability_of_bound",
              "UnlinkErr.multi_unlinkability_ofCited", "UnlinkErr.scanAdvantage_eq",
              "UnlinkErr.hop_indS", "UnlinkErr.hit_leS", "UnlinkErr.hop_hitS",
              "UnlinkErr.hop_tweakS", "UnlinkErr.ano_eqS", "UnlinkErr.hop_anoS",
              "UnlinkErr.scan_unlinkability", "UnlinkErr.scanUnlinkabilityBound_of_le",
              "UnlinkErr.scanUnlinkabilityBound_ofCited"],
     "lean_defined": ["UnlinkErr.UnlinkAdversary", "UnlinkErr.unlinkGame",
                      "UnlinkErr.unlinkAdvantage", "UnlinkErr.redInd", "UnlinkErr.redAno",
                      "UnlinkErr.UnlinkabilityBound", "UnlinkErr.stdOps",
                      "UnlinkErr.multiUnlinkGame", "UnlinkErr.multiUnlinkAdvantage",
                      "UnlinkErr.redHyb", "UnlinkErr.ScanAdversary", "UnlinkErr.scanGame",
                      "UnlinkErr.scanAdvantage", "UnlinkErr.redIndS", "UnlinkErr.redAnoS",
                      "UnlinkErr.ScanUnlinkabilityBound"]},
    {"term": "SAP receiver unlinkability for X-Wing's specification suite in the random oracle model, and for ML-KEM-1024's specification and program suites in the standard model, one payment, n payments and with a scan oracle, the IND-CCA and ANO-CCA terms bounded by the suites' fields; for ML-KEM-1024's programs, one payment: Adv <= (IND-CCA_spec(coreInd (redInd true)) + 2 mlkemEpsDom) + (IND-CCA_spec(coreInd (redInd false)) + 2 mlkemEpsDom) + 2(q1 + q2)/2^256 + (ANO-CCA_spec(coreAno (redAno)) + 4 mlkemEpsDom)",
     "status": "proved (Privacy/UnlinkabilitySpec.lean), from UnlinkROM.unlinkabilityR, UnlinkMulti.multi_unlinkabilityR and UnlinkScan.scan_unlinkabilityR for X-Wing's specification and from UnlinkErr for ML-KEM-1024. Assumes TweakHides and query bounds; the correctness errors do not enter. Classical random oracle, SHA3-256 taken as a random oracle",
     "lean": ["SpecSuites.card_bytesN", "SpecSuites.xwingSpecRO_keygen",
              "SpecSuites.xwingSpecSuite_unlinkability",
              "SpecSuites.xwingSpecSuite_multi_unlinkability",
              "SpecSuites.xwingSpecSuite_scan_unlinkability",
              "SpecSuites.mlkem1024SpecSuite_unlinkability",
              "SpecSuites.mlkem1024ProgSuite_unlinkability",
              "SpecSuites.mlkem1024ProgSuite_ind_terms", "SpecSuites.mlkem1024ProgSuite_ano_terms",
              "SpecSuites.mlkem1024ProgSuite_unlinkability_spec",
              "SpecSuites.mlkem1024SpecSuite_multi_unlinkability",
              "SpecSuites.mlkem1024ProgSuite_multi_unlinkability",
              "SpecSuites.mlkem1024SpecSuite_scan_unlinkability",
              "SpecSuites.mlkem1024ProgSuite_scan_unlinkability"],
     "lean_defined": ["SpecSuites.xwingSpecD", "SpecSuites.xwingSpecRO",
                      "SpecSuites.mlkem1024SpecSuite_decEqSS",
                      "SpecSuites.mlkem1024SpecSuite_fintypeSS",
                      "SpecSuites.mlkem1024ProgSuite_decEqSS",
                      "SpecSuites.mlkem1024ProgSuite_fintypeSS"]},
    {"term": "eps_dom: the probability that uniform key-generation coins (ML-KEM) or a uniform seed (X-Wing) give a matrix seed rho for which SampleNTT needs more than sampleBlocks + sampleFuel = 1029 SHAKE128 blocks for some entry of A-hat",
     "status": "assumed, cited: the named terms mlkemEpsDom p and xwingEpsDom, not proved; FIPS 203, Appendix B (Table 4) bounds the probability that one entry needs more than 5 blocks by 2^-261",
     "lean_defined": ["Link.mlkemEpsDom", "Link.xwingEpsDom"]},
]
EXPECTED_ERC_SWAP_FILE = "spec/vcvio/Privacy/Toy.lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_EVALS = [
    # PQSAP.lean
    "true", "true", "true", "some 42", "some 42",
    # Lists.lean: the sender's choice, the scanner, the pause rule
    "some (PQSAP.Suite.ab)", "some (PQSAP.Suite.a)", "none",
    "some (PQSAP.SpendId.account)", "some (PQSAP.SpendId.eoa)",
    "some (PQSAP.SpendId.account, 27, some 42)", "none",
    "none", "some 0", "some 1",
]
REQUIRED = ["scan_correct", "spend_correct", "hybrid_correct", "agile_scan_correct",
            "pool_receive_correct",
            # Lists.lean
            "pay_found", "pay_found_under_chosen", "pay_not_denied", "no_payment_if_all_denied",
            "no_payment_if_all_spends_denied", "pause", "pause_resumes", "payCommitted_matches",
            "payCommitted_none_of_mismatch", "pay_found_committed", "pause_committed", "pay_noninterference",
            "scan_noninterference", "scan_other_keys", "ercSpending_separated", "toy_pay_found",
            "toy_pay_found_under_chosen"]
# Swap.lean, once a fourth toy suite is swapped in.
EXPECTED_SWAP_EVALS = ["some (PQSAP.Suite.c)", "some (PQSAP.Suite.a)",
                       "some (PQSAP.SpendId.eoa, 17, some 42)"]
REQUIRED_SWAP = ["toyC_correct"]


def run(args, cwd=SPEC):
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def from_kem(line):
    """A warning line about a source file of spec/kem, not of spec/vcvio or spec/lean."""
    m = re.match(r"warning: ([^:]+\.lean):", line)
    return bool(m) and os.path.exists(os.path.join(KEM, m.group(1))) and not any(
        os.path.exists(os.path.join(d, m.group(1))) for d in (VCVIO, SPEC))


def parse_axioms(out, prefix="PQSAP"):
    axioms = {}
    for m in re.finditer(r"'" + prefix + r"\.([\w.']+)' depends on axioms: \[([^\]]*)\]", out):
        axioms[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(r"'" + prefix + r"\.([\w.']+)' does not depend on any axioms", out):
        axioms[m.group(1)] = []
    return axioms


def diff_numstat(commit):
    git = lambda *a: subprocess.run(["git", *a], capture_output=True, text=True).stdout.strip()
    full = git("rev-parse", commit)
    files = []
    for line in git("diff", "--numstat", f"{full}^", full).splitlines():
        added, deleted, name = line.split("\t")
        files.append({"file": name, "added": int(added), "deleted": int(deleted)})
    return full, git("log", "-1", "--format=%s", full), files


def main():
    _, version = run([LAKE, "env", "lean", "--version"])
    # Force a fresh elaboration so the #eval output is printed every time.
    run(["rm", "-rf", ".lake/build"])
    build_rc, build_out = run([LAKE, "build"])
    evals = re.findall(r"info: (?:PQSAP|Lists)\.lean:\d+:\d+: (.+)", build_out)
    errors = [l for l in build_out.splitlines() if l.startswith("error")]
    warnings = [l for l in build_out.splitlines() if l.startswith("warning")]
    ax_rc, ax_out = run([LAKE, "env", "lean", "Axioms.lean"])
    axioms = {}
    for m in re.finditer(r"'PQSAP\.(\w+)' depends on axioms: \[([^\]]*)\]", ax_out):
        axioms[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(r"'PQSAP\.(\w+)' does not depend on any axioms", ax_out):
        axioms[m.group(1)] = []
    checks = {
        "build_succeeds": build_rc == 0 and not errors,
        "no_warnings": not warnings,
        "evals_as_expected": evals == EXPECTED_EVALS,
        "required_theorems_printed": all(t in axioms for t in REQUIRED),
        "only_standard_axioms": ax_rc == 0 and all(set(a) <= STANDARD for a in axioms.values()),
        "every_declaration_standard_axioms": build_rc == 0 and not any("Checks/Axioms.lean" in l for l in errors),
    }
    inputs = ["spec/lean/PQSAP.lean", "spec/lean/Lists.lean", "spec/lean/Axioms.lean",
              "spec/lean/Checks/Axioms.lean", "spec/lean/lakefile.lean", "spec/lean/lean-toolchain"]
    commands = ["lake build", "lake env lean Axioms.lean"]
    swap = None
    if SWAP:
        git = lambda *a: subprocess.run(["git", *a], capture_output=True, text=True).stdout.strip()
        full = git("rev-parse", SWAP)
        numstat = git("diff", "--numstat", f"{full}^", full)
        files = []
        for line in numstat.splitlines():
            added, deleted, name = line.split("\t")
            files.append({"file": name, "added": int(added), "deleted": int(deleted)})
        sw_rc, sw_out = run([LAKE, "env", "lean", "Swap.lean"])
        # Run directly, Lean prints #eval results as plain lines and other messages as
        # "Swap.lean:line:col: severity: ...".
        sw_messages = [l for l in sw_out.splitlines() if re.match(r"Swap\.lean:\d+:\d+:", l)]
        sw_evals = [l for l in sw_out.splitlines() if l.strip() and l not in sw_messages]
        sw_errors = sw_messages
        swap = {
            "commit": full,
            "subject": git("log", "-1", "--format=%s", full),
            "diff_command": f"git diff --numstat {full[:7]}^ {full[:7]}",
            "files": files,
            "lines_added": sum(f["added"] for f in files),
            "lines_deleted": sum(f["deleted"] for f in files),
            "swap_lean_evals": sw_evals,
            "expected_swap_lean_evals": EXPECTED_SWAP_EVALS,
            "swap_lean_errors": sw_errors,
        }
        checks["swap_changes_only_PQSAP_lean"] = [f["file"] for f in files] == ["spec/lean/PQSAP.lean"]
        checks["swap_deletes_no_line"] = swap["lines_deleted"] == 0
        checks["swap_theorems_printed"] = all(t in axioms for t in REQUIRED_SWAP)
        checks["swap_lean_evals_as_expected"] = sw_rc == 0 and not sw_errors and sw_evals == EXPECTED_SWAP_EVALS
        inputs.append("spec/lean/Swap.lean")
        commands += [swap["diff_command"], "lake env lean Swap.lean"]
    privacy = None
    if PRIVACY:
        pb_rc, pb_out = run([LAKE, "build"], cwd=VCVIO)
        p_errors = [l for l in pb_out.splitlines() if l.startswith("error")]
        # Lake replays the warnings of spec/kem's modules that the privacy layer imports; that
        # package is checked by its own scripts, so they are recorded apart.
        all_p_warnings = [l for l in pb_out.splitlines() if l.startswith("warning")]
        kem_warnings = [l for l in all_p_warnings if from_kem(l)]
        p_warnings = [l for l in all_p_warnings if not from_kem(l)]
        pa_rc, pa_out = run([LAKE, "env", "lean", "Axioms.lean"], cwd=VCVIO)
        p_axioms = parse_axioms(pa_out)
        manifest = json.load(open(os.path.join(VCVIO, "lake-manifest.json")))
        pins = {p["name"]: p.get("rev") for p in manifest["packages"] if p.get("rev")}
        named = [n for t in TERMS for n in t.get("lean", []) + t.get("lean_defined", [])]
        privacy = {"package": "spec/vcvio", "pins": pins, "terms": TERMS, "axioms": p_axioms,
                   "errors": p_errors, "warnings": p_warnings, "kem_warnings": kem_warnings,
                   "commands": ["lake build (in spec/vcvio)", "lake env lean Axioms.lean (in spec/vcvio)"]}
        checks["privacy_build_succeeds"] = pb_rc == 0 and not p_errors
        checks["privacy_no_warnings"] = not p_warnings
        checks["privacy_named_terms_printed"] = all(n in p_axioms for n in named)
        checks["privacy_only_standard_axioms"] = pa_rc == 0 and all(set(a) <= STANDARD for a in p_axioms.values())
        checks["privacy_every_declaration_standard_axioms"] = (
            pb_rc == 0 and not any("PrivacyChecks/Axioms.lean" in l for l in p_errors))
        inputs += ["spec/vcvio/lakefile.lean", "spec/vcvio/lake-manifest.json", "spec/vcvio/Privacy.lean",
                   "spec/vcvio/Privacy/*.lean", "spec/vcvio/Axioms.lean", "spec/vcvio/PrivacyChecks/Axioms.lean",
                   "spec/kem/lakefile.lean", "spec/kem/{CT,KemSpec,KemImpl}/**/*.lean"]
    erc_swap = None
    if ERC_SWAP:
        full, subject, files = diff_numstat(ERC_SWAP)
        es_rc, es_out = run([LAKE, "env", "lean", "SwapERC.lean"], cwd=VCVIO)
        es_messages = [l for l in es_out.splitlines() if re.match(r"SwapERC\.lean:\d+:\d+:", l)]
        erc_swap = {"commit": full, "subject": subject, "diff_command": f"git diff --numstat {full[:7]}^ {full[:7]}",
                    "files": files, "lines_added": sum(f["added"] for f in files),
                    "lines_deleted": sum(f["deleted"] for f in files), "swap_erc_messages": es_messages}
        checks["erc_swap_changes_only_toy_family"] = [f["file"] for f in files] == [EXPECTED_ERC_SWAP_FILE]
        checks["erc_swap_deletes_no_line"] = erc_swap["lines_deleted"] == 0
        checks["erc_swap_check_runs"] = es_rc == 0 and not es_messages
        commands += [erc_swap["diff_command"], "lake env lean SwapERC.lean (in spec/vcvio)"]
    path = write_snapshot("lean-spec-check", {
        "inputs": inputs,
        "lean_version": version.strip(),
        "commands": commands,
        "evals": evals,
        "expected_evals": EXPECTED_EVALS,
        "axioms": axioms,
        "errors": errors,
        "warnings": warnings,
        "swap": swap,
        "privacy": privacy,
        "erc_swap": erc_swap,
        "checks": checks,
    })
    print(path)
    for k, v in checks.items():
        print(f"{k}: {v}")
    sys.exit(0 if all(checks.values()) else 1)


if __name__ == "__main__":
    main()
