# spec/vcvio: the ERC's suite type and privacy terms, in VCVio

A Lake package on [VCVio](https://github.com/Verified-zkEVM/VCV-io) at `0ac1b41` (Lean 4.36.0,
Mathlib through VCVio's pin) that imports the core model in `spec/lean` by path. It follows
Section 2.2 of `erc/erc-agile-kem-suites.md`, which since `c43bf11` requires every suite's KEM to
be IND-CCA and ANO-CCA with published proofs.

```bash
cd spec/vcvio && /root/.elan/bin/lake update && /root/.elan/bin/lake build
```

```bash
python3 spec/check_spec.py /root/.elan/bin/lake --privacy
```

`lake update` fetches VCVio and Mathlib's prebuilt cache. `check_spec.py --privacy` builds the
package (the build fails if any declaration under `Privacy/` rests on an axiom other than Lean's
standard three: `PrivacyChecks/Axioms.lean`), runs `Axioms.lean` and records the table of terms below in `bench/results/`. The latest
record is `bench/results/2026-12-10-lean-spec-check.json`, at `5b1117b`: every check passes, and
every declaration rests only on Lean's standard axioms. No assumption is an `axiom` or a `sorry`.

| file | contents |
|---|---|
| `Privacy/Suite.lean` | a core KEM as a VCVio `KEMScheme`; the security model `SecModel`; `ERCSuite`; the list-level model on `ERCSuite`s |
| `Privacy/XWing.lean` | X25519 as a Diffie-Hellman KEM, the random-oracle hybrid and the same hybrid with a function combiner, ML-KEM-1024 as an `ERCSuite` |
| `Privacy/HybridINDCCA.lean` | the hybrid in X-Wing's shape, and its IND-CCA from the first half's, proved |
| `Privacy/HybridINDCCASecond.lean` | its IND-CCA from the second half's and the first half's C2PRI, proved |
| `Privacy/XWingROM.lean` | X-Wing's X25519 side, with a random oracle: IND-CCA from strong Diffie-Hellman and the first half's C2PRI, and the guessing term at most `q / \|F\|`, proved |
| `Privacy/XWingMLKEM.lean` | X-Wing's ML-KEM side, with a random oracle: IND-CCA from the first half's IND-CCA alone, and the guessing term at most `q / \|SS\|`, proved |
| `Privacy/XWingSuite.lean` | X-Wing as an `ERCSuite` in the random oracle model, its IND-CCA field proved from either half and its ANO-CCA field from `XWingANO.lean` |
| `Privacy/HybridANOCCA.lean` | key-revealing ANO-CCA from IND-CCA and ciphertext-only anonymity, for any KEM and for the hybrid, proved |
| `Privacy/AnoROM.lean` | the same split for any KEM that queries a random oracle, proved |
| `Privacy/XWingANO.lean` | X-Wing's ANO-CCA in the random oracle model, from its IND-CCA and its first half's anonymity, proved |
| `Privacy/Unlinkability.lean` | SAP receiver unlinkability for one payment, proved for a suite's KEM in the standard model |
| `Privacy/Toy.lean` | a toy family of `ERCSuite`s, and a measured swap into it (`SwapERC.lean`) |

## The suite type

`ERCSuite` bundles a KEM with explicit coins, its correctness, and its IND-CCA and ANO-CCA, in
VCVio's games `KEMScheme.IND_CCA_Game` and the key-revealing `KEMScheme.ANO_CCA_Game`. Each
property is an assumption's adversaries and advantage, a named reduction from the suite's game, a
slack term and the proved bound. A suite cannot be built without naming them, though nothing
checks that they hold. A cited property is its own assumption, through the identity reduction
(`ERCSuite.ofCited`), so its advantage appears by name in every bound built on the suite.

The games run in the suite's model, `SecModel`: the scheme, the oracles it may query besides
coins, and the runtime. `ofCited` uses the standard model. X-Wing uses the random oracle model,
where the scheme queries a random oracle for its combiner. A model carries a function `real` that
answers its oracles as the suite does, and three equations that make key generation,
encapsulation and decapsulation under `real` the suite's KEM. So a model can replace the suite's
hash by a random oracle, but cannot swap in another KEM.

## Proved, assumed and open

| term | status |
|---|---|
| a suite's correctness gives VCVio's perfect correctness of its KEM | proved |
| on lists of `ERCSuite`s, every payment under any deny lists is found, under the spending scheme chosen, and its key and note open | proved |
| X25519 (a DH KEM over a module) is correct | proved |
| X25519's ciphertext does not depend on the receiver's key; the ciphertext-only ANO-CPA experiment is the same computation for both keys | proved, no hardness assumption |
| X-Wing is correct if ML-KEM-768 is | proved |
| ML-KEM's correctness | assumed (a hypothesis) |
| ML-KEM-768's and ML-KEM-1024's IND-CCA and ANO-CCA | assumed, cited: FIPS 203 and HHK17; Maram and Xagawa (ePrint 2022/1696) and the FIPS 203 conditions of CRYPTREC-EX-3502-2025 |
| X-Wing's IND-CCA, the suite record's field, in the random oracle model | proved (`xwingSuite`, from `XWingROM.xwing_indcca_of_x25519` and `XWingROM.xwing_indcca_of_mlkem`), from either half: ML-KEM-768's IND-CCA alone, or X25519's strong Diffie-Hellman with ML-KEM-768's C2PRI; the slack is the larger guessing term, at most `max (q₁ / \|F\|) ((q₁ + q₂) / \|SS\|)` (`xwingSuite_ind_bound`); the oracle is classical |
| X-Wing's ANO-CCA, the suite record's field, in the random oracle model | proved (`xwingSuite`, from `XWingROM.xwing_anocca`), from X-Wing's IND-CCA and ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys (`openAnoAdvantage`), nothing on X25519; the oracle is classical. Bao and Pan (ePrint 2026/396) prove it on paper |
| ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys (`openAnoAdvantage`) | assumed, neither proved nor cited. Plain anonymity of the halves does not give X-Wing's: a first half that rejects with one fixed secret makes X-Wing linkable (`XWingANO.lean`'s header) |
| a hybrid in X-Wing's shape is IND-CCA if its first half is correct and IND-CCA and the combiner is a one-point PRF keyed by the first half's secret, standard model | proved (`hybrid_indcca_of_first`), with three named reductions |
| the same hybrid is IND-CCA if its second half is correct and IND-CCA, its first half is correct and ciphertext second-preimage resistant (C2PRI), and the combiner keyed by the second half's secret is a one-point PRF, standard model | proved (`hybrid_indcca_of_second`), with four named reductions; false without C2PRI |
| X-Wing's X25519 side: `hybridRO` with a correct first half and X25519 is IND-CCA if X25519's strong Diffie-Hellman holds and the first half is C2PRI, the combiner a random oracle | proved (`XWingROM.xwing_indcca_of_x25519`), with two named reductions and a guessing term `preHit`; `preHit ≤ q / \|F\|` for `q` oracle and decapsulation queries before the challenge and a generator of order `\|F\|` is proved (`XWingROM.preHit_le`, `XWingROM.xwing_indcca_of_x25519_bound`); raw X25519 is not IND-CCA, so the row above does not cover it |
| X-Wing's ML-KEM side: `hybridRO` with a correct first half and X25519 is IND-CCA if the first half is, the combiner a classical random oracle, nothing assumed of X25519 | proved (`XWingROM.xwing_indcca_of_mlkem`), with one named reduction `redMLKEM` and a guessing term `mlHit`; `mlHit ≤ (q₁ + q₂) / \|SS\|` for `q₁` and `q₂` oracle and decapsulation queries before and after the challenge (`XWingROM.mlHit_le`, `XWingROM.xwing_indcca_of_mlkem_bound`) |
| for any KEM, key-revealing ANO-CCA is at most twice IND-CCA plus ciphertext-only anonymity | proved (`ano_of_ind_wano`), with the reduction `redANO` |
| the hybrid's key-revealing ANO-CCA from its first half's IND-CCA, the combiner's PRF assumption and the hybrid's ciphertext-only anonymity | proved (`hybrid_anocca_of_first`) |
| for any KEM that queries a random oracle, key-revealing ANO-CCA is at most twice IND-CCA plus ciphertext-only anonymity | proved (`AnoROM.ano_of_ind_wanoR`), with the reduction `AnoROM.redANOR` |
| the hybrid's ciphertext-only anonymity from its halves' (Bao and Pan's structure) | proved for X-Wing in the random oracle model, with the first half's anonymity strengthened to `openAnoAdvantage` (`XWingROM.wano_eq`); in the standard model, with a PRF combiner, stated, not proved |
| SAP receiver unlinkability for one payment, the derivations a random oracle: at most `IND-CCA(redInd true) + IND-CCA(redInd false) + 2 (q₁ + q₂) / \|SS\| + ANO-CCA(redAno)` for `q₁` and `q₂` derivation queries | proved (`unlinkability`) for a suite's KEM in the standard model, when the tweak hides the spending key (`TweakHides`), which follows from the tweaks acting transitively on the spending keys (`tweakHides_of_transitive`); on the suite's own terms for ML-KEM-1024's and the toy suites (`unlinkabilityBound_ofCited`). Not proved for X-Wing's suite |

What every proof here leaves out: the curve and its encodings (X25519 is a module over `F` with a
generator `g`), SHA3-256 itself (a function, or a random oracle), and ML-KEM's decryption failures
(perfect correctness stands in for them). The random oracle is classical. A quantum adversary may
query SHA3-256 in superposition, the quantum random oracle model, which is not modeled.

## The hybrid's IND-CCA from either half, standard model

`Privacy/HybridINDCCA.lean` defines `hybridKEM`, whose key is `F ss₁ (ss₂, c₂, pk₂)`: X-Wing's
shape, with `F` for its labeled SHA3-256 keyed by ML-KEM-768's secret.
`hybrid_indcca_of_first` proves, for every IND-CCA adversary `A`:

```
Adv(A) ≤ Adv₁(redFirst true A) + prfAdvantage F (redPRF A) + Adv₁(redFirst false A)
```

`Adv₁` is the first half's IND-CCA advantage and `prfAdvantage` the combiner's one-point
pseudorandomness, which standard PRF security implies. The proof is four equalities of output
distributions and two triangle inequalities. It uses the first half's perfect correctness and
nothing about the second half. `spec/TUTORIAL.md`, section 10, walks through it.

The combiner does not read the first half's ciphertext, so the other direction also needs the
first half's C2PRI. `Privacy/HybridINDCCASecond.lean` proves it (`hybrid_indcca_of_second`):

```
Adv(A) ≤ Adv₂(redSecond true A) + prfAdvantage (combSecond F) (redPRFSecond A)
         + c2priAdvantage K₁ (redC2PRI A) + Adv₂(redSecond false A)
```

`combSecond F` is the combiner keyed by the second half's secret. `c2priAdvantage` asks, given
both keys and an honest `c₁*`, for `c₁' ≠ c₁*` with the same shared secret. The C2PRI term comes
from an identical-until-bad step: a recording oracle (`flagImpl`) keeps the bad query, and VCVio's
`prEvent_simulateQ_run_and_not_bad_eq` and `measureETVDist_map_le_prEvent_of_agree` bound the
distance. The first half's IND-CCA is not assumed.

Neither theorem reaches X-Wing as built. `xwingSuite`'s combiner is a random oracle on X-Wing's
input, not a PRF keyed by one half's secret, and X-Wing's X25519 half is a raw Diffie-Hellman
KEM, which is not IND-CCA: decapsulating `2 • c*` returns `2 • ss*`. The second theorem covers a
second half that is IND-CCA on its own, such as a hashed Diffie-Hellman KEM.

## X-Wing in the random oracle model

`Privacy/XWingROM.lean` takes `hybridRO` with a first half `K₁` and the Diffie-Hellman KEM, the
key `H (ss₁, ss₂, c₂, pk₂)` with `H` VCVio's lazily sampled random oracle. The X25519 side
(`XWingROM.xwing_indcca_of_x25519`):

```
Adv(A) ≤ preHit A + strongDHAdvantage (redSDH A) + c2priAdvantage K₁ (redC2PRIrom A)
```

`strongDHAdvantage` is X25519's strong Diffie-Hellman problem: given `x • g`, `y • g` and an
oracle that says whether `B = x • A`, output `(x * y) • g`. `preHit A` is the chance that the
adversary asks for the challenge's input `(ss₁*, x • Y, Y, X)` before the challenge exists. The
only hypothesis is the first half's perfect correctness. The proof:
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

The ML-KEM side, in `Privacy/XWingMLKEM.lean`, assumes nothing of X25519, which a quantum adversary
breaks (`XWingROM.xwing_indcca_of_mlkem`):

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
answers it. The unlinkability game of `Unlinkability.lean` runs the suite's KEM with `H` as a
function, so the unlinkability bound for X-Wing needs that game run in the random oracle model.

## The hybrid's ANO-CCA, in part

`Privacy/HybridANOCCA.lean` splits VCVio's key-revealing ANO-CCA for any KEM (`ano_of_ind_wano`):

```
ANO-CCA(A) ≤ IND-CCA(redANO true A) + wanoAdvantage A + IND-CCA(redANO false A)
```

`wanoAdvantage` is the same game with a uniform key in place of the encapsulated one, so only the
ciphertext can depend on the hidden bit. `redANO b` plays the anonymity game around its IND-CCA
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

## What remains

The top of `XWing.lean`, `XWingANO.lean` and `Unlinkability.lean` lists it:
- the hybrid's ciphertext-only anonymity from its halves' in the standard model. The hop that
  switches the first half's ciphertext must answer decapsulation queries `(c₁*, c₂')` under the
  key that did not encapsulate `c₁*`; the first half's wrong-key decapsulations would need to be
  pseudorandom
- whether a published proof covers `openAnoAdvantage` for ML-KEM-768
- unlinkability for X-Wing's suite, with the game run beside X-Wing's own random oracle, and for
  several payments to one receiver

`HybridINDCCA.lean` and `HybridINDCCASecond.lean` show reductions as VCVio programs, the
decapsulation-oracle simulation and an identical-until-bad step in the standard model, and
`XWingROM.lean` shows the random oracle's bad event at the challenge's point.
