# spec/vcvio: the ERC's suite type and privacy terms, in VCVio

A Lake package on [VCVio](https://github.com/Verified-zkEVM/VCV-io) at `0ac1b41` (Lean 4.36.0,
Mathlib through VCVio's pin), importing the core model in `spec/lean` by path. It follows
`erc/erc-agile-kem-suites.md` at `c43bf11`, whose Section 2.2 requires every suite's KEM to be
IND-CCA and ANO-CCA with published proofs.

```bash
cd spec/vcvio && /root/.elan/bin/lake update && /root/.elan/bin/lake build
```

```bash
python3 spec/check_spec.py /root/.elan/bin/lake --privacy
```

`lake update` fetches VCVio and Mathlib's prebuilt cache; the build compiles the VCVio modules
these files import. `check_spec.py --privacy` builds the package, runs `Axioms.lean` and records
the table of terms below in `bench/results/`.

| file | contents |
|---|---|
| `Privacy/Suite.lean` | a core KEM as a VCVio `KEMScheme`; the security model `SecModel`; `ERCSuite`; the list-level model on `ERCSuite`s |
| `Privacy/XWing.lean` | X25519 as a Diffie-Hellman KEM, the random-oracle hybrid and the same hybrid with a function combiner, ML-KEM-1024 as an `ERCSuite` |
| `Privacy/HybridINDCCA.lean` | the hybrid in X-Wing's shape, and its IND-CCA from the first half's, proved |
| `Privacy/HybridINDCCASecond.lean` | its IND-CCA from the second half's and the first half's C2PRI, proved |
| `Privacy/XWingROM.lean` | X-Wing's X25519 side, with a random oracle: IND-CCA from strong Diffie-Hellman and the first half's C2PRI, and the guessing term at most `q / \|F\|`, proved |
| `Privacy/XWingMLKEM.lean` | X-Wing's ML-KEM side, with a random oracle: IND-CCA from the first half's IND-CCA alone, and the guessing term at most `q / \|SS\|`, proved |
| `Privacy/XWingSuite.lean` | X-Wing as an `ERCSuite` in the random oracle model, its IND-CCA field proved from either half |
| `Privacy/HybridANOCCA.lean` | key-revealing ANO-CCA from IND-CCA and ciphertext-only anonymity, for any KEM and for the hybrid, proved |
| `Privacy/Unlinkability.lean` | the receiver-unlinkability game and the bound it should meet |
| `Privacy/Toy.lean` | a toy family of `ERCSuite`s, and a measured swap into it (`SwapERC.lean`) |

## The suite type

`ERCSuite` bundles a KEM with explicit coins, its correctness, and its IND-CCA and ANO-CCA. The
games are VCVio's `KEMScheme.IND_CCA_Game` and key-revealing `KEMScheme.ANO_CCA_Game`. Each
property is given by:
- an assumption's adversaries and advantage;
- a named reduction from the suite's game;
- a slack term;
- the proved bound.

A suite cannot be built without naming them, though nothing checks that they hold. A property
that is cited rather than proved here is its own assumption, through the identity reduction
(`ERCSuite.ofCited`), so its advantage appears by name in every bound built on the suite. No
assumption is an `axiom` or a `sorry`.

The games run in the suite's model, `SecModel`: the scheme they run, the oracles it may query
besides coins, and the runtime. `ofCited` uses the standard model, where the scheme is the KEM
itself. X-Wing uses the random oracle model, where the scheme queries a random oracle for its
combiner. A model also carries a function `real` that answers its oracles as the suite does
(the hash function itself), and three equations: with `real`, the scheme's key generation,
encapsulation and decapsulation are the suite's KEM's. So a model can replace the suite's hash
by a random oracle, but cannot swap in another KEM.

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
| X-Wing's ANO-CCA | assumed, cited (Bao and Pan, ePrint 2026/396), in the random oracle model |
| a hybrid in X-Wing's shape is IND-CCA if its first half is correct and IND-CCA and the combiner is a one-point PRF keyed by the first half's secret, standard model | proved (`hybrid_indcca_of_first`), with three named reductions |
| the same hybrid is IND-CCA if its second half is correct and IND-CCA, its first half is correct and ciphertext second-preimage resistant (C2PRI), and the combiner keyed by the second half's secret is a one-point PRF, standard model | proved (`hybrid_indcca_of_second`), with four named reductions; false without C2PRI |
| X-Wing's X25519 side: `hybridRO` with a correct first half and X25519 is IND-CCA if X25519's strong Diffie-Hellman holds and the first half is C2PRI, the combiner a random oracle | proved (`XWingROM.xwing_indcca_of_x25519`), with two named reductions and a guessing term `preHit`; `preHit ≤ q / \|F\|` for `q` oracle and decapsulation queries before the challenge and a generator of order `\|F\|` is proved (`XWingROM.preHit_le`, `XWingROM.xwing_indcca_of_x25519_bound`); raw X25519 is not IND-CCA, so the row above does not cover it |
| X-Wing's ML-KEM side: `hybridRO` with a correct first half and X25519 is IND-CCA if the first half is, the combiner a classical random oracle, nothing assumed of X25519 | proved (`XWingROM.xwing_indcca_of_mlkem`), with one named reduction `redMLKEM` and a guessing term `mlHit`; `mlHit ≤ (q₁ + q₂) / \|SS\|` for `q₁` and `q₂` oracle and decapsulation queries before and after the challenge (`XWingROM.mlHit_le`, `XWingROM.xwing_indcca_of_mlkem_bound`) |
| for any KEM, key-revealing ANO-CCA is at most twice IND-CCA plus ciphertext-only anonymity | proved (`ano_of_ind_wano`), with the reduction `redANO` |
| the hybrid's key-revealing ANO-CCA from its first half's IND-CCA, the combiner's PRF assumption and the hybrid's ciphertext-only anonymity | proved (`hybrid_anocca_of_first`) |
| the hybrid's ciphertext-only anonymity from its halves' (Bao and Pan's structure) | stated, not proved |
| SAP receiver unlinkability from the chosen suite's IND-CCA and ANO-CCA, the derivations a random oracle | stated, not proved; the game and the bound are defined |

## The hybrid's IND-CCA from its first half

`Privacy/HybridINDCCA.lean` defines the hybrid `hybridKEM`. Its key is
`F ss₁ (ss₂, c₂, pk₂)`: X-Wing's shape, with `F` for its labelled SHA3-256 keyed by ML-KEM-768's
secret. For every IND-CCA adversary `A` against it, `hybrid_indcca_of_first` proves:

```
Adv(A) ≤ Adv₁(redFirst true A) + prfAdvantage F (redPRF A) + Adv₁(redFirst false A)
```

`redFirst true`, `redFirst false` and `redPRF` are VCVio programs in the file. `Adv₁` is the
first half's IND-CCA advantage. `prfAdvantage` is the combiner's one-point pseudorandomness:
standard PRF security implies it. The proof is four equalities of output distributions, one
per hop, and two triangle inequalities. It uses the first half's perfect correctness and
nothing about the second half.

Three limits:
- ML-KEM is not perfectly correct. Its decryption failure would add a term.
- The other direction does not hold for this shape without more. The combiner does not read
  the first half's ciphertext, so security from the second half also needs the first half's
  ciphertext second-preimage resistance. The next section proves that direction.
- `xwingSuite` is not built on `hybridKEM`. Its combiner is a random oracle on X-Wing's input,
  not a PRF keyed by ML-KEM-768's secret, so this theorem does not reach it. Its IND-CCA field
  comes from X25519 instead (below).

## The hybrid's IND-CCA from its second half

`Privacy/HybridINDCCASecond.lean` proves, for the same hybrid and every IND-CCA adversary `A`
(`hybrid_indcca_of_second`):

```
Adv(A) ≤ Adv₂(redSecond true A) + prfAdvantage (combSecond F) (redPRFSecond A)
         + c2priAdvantage K₁ (redC2PRI A) + Adv₂(redSecond false A)
```

`Adv₂` is the second half's IND-CCA advantage. `combSecond F` is the combiner keyed by the second
half's shared secret, and its one-point PRF assumption stands in for X-Wing's random oracle.
`c2priAdvantage` is the first half's ciphertext second-preimage resistance. Given both keys and an
honest ciphertext `c₁*`, the adversary must find `c₁' ≠ c₁*` with the same shared secret. The
first half's IND-CCA is not assumed. Both halves' correctness is.

The proof has three equalities of output distributions and one identical-until-bad step. The
step compares two experiments that differ only on a bad query `(c₁', c₂*)` whose first ciphertext
is such a second preimage. A recording oracle (`flagImpl`) carries the bad query in its state.
VCVio's `prEvent_simulateQ_run_and_not_bad_eq` and `measureETVDist_map_le_prEvent_of_agree`
then bound the distance by the probability of a recorded query. The C2PRI reduction knows
`sk₁`, runs the same game and outputs the recorded ciphertext.

One limit matters for X-Wing. Its X25519 half is a raw Diffie-Hellman KEM, which is not IND-CCA:
decapsulating `2 • c*` returns `2 • ss*`. So this theorem does not reach X-Wing's X25519. That
side of X-Wing's proof uses the random oracle and the strong Diffie-Hellman assumption, and the
next section proves it. The theorem does cover a second half that is IND-CCA on its own, such as
a hashed Diffie-Hellman KEM.

## X-Wing's X25519 side, in the random oracle model

`Privacy/XWingROM.lean` proves the X25519 side of X-Wing's IND-CCA. The scheme is `hybridRO` with
a first half `K₁` and the Diffie-Hellman KEM. Its key is `H (ss₁, ss₂, c₂, pk₂)`, and `H` is
VCVio's random oracle, a table sampled lazily as queries arrive. For every IND-CCA adversary `A`
(`XWingROM.xwing_indcca_of_x25519`):

```
Adv(A) ≤ preHit A + strongDHAdvantage (redSDH A) + c2priAdvantage K₁ (redC2PRIrom A)
```

- `strongDHAdvantage` is X25519's strong Diffie-Hellman problem: given `x • g`, `y • g` and an
  oracle that says whether `B = x • A`, output `(x * y) • g`.
- `c2priAdvantage` is the first half's C2PRI, as in the section above.
- `preHit A` is a guessing term: the probability that the adversary's first phase, before the
  challenge exists, asks the oracle at the challenge's input `(ss₁*, x • Y, Y, X)`, directly or
  through decapsulation. `Y` is drawn after that phase, so with `q` queries and a generator of
  order `|F|` the term is at most `q / |F|`. That bound is `preHit_le`, below.

The one hypothesis is the first half's perfect correctness. Its IND-CCA is not assumed.

The proof has four steps:
1. The two experiments of the IND-CCA game differ only in the oracle's answer at the challenge
   input. VCVio's programming lemma bounds their distance by the probability that a middle game,
   which does not program that answer, ends with the input in the table (`hop`).
2. That happens only if the first phase put it there (`preHit`), or a query after the challenge
   asked for it. A recording oracle (`flagR`) stores the adversary's group element, or the first
   ciphertext of a decapsulation query `(c₁, Y)` with `c₁ ≠ c₁*` and the same first-half secret
   (`mid_le_flag`).
3. A recorded group element is `(x * r) • g`, the answer to strong Diffie-Hellman (`flag_ro_le`).
   `redSDH` plays the game without `x`. An oracle query with public key `X`, whose group element
   the decision oracle puts on the line `Z = x • c₂`, is answered from a table keyed by
   `(ss₁, c₂)`, and so is a decapsulation query `(c₁, c₂)`, at `(D₁ c₁, c₂)`. `pre_proj` and
   `post_proj` prove that these answers are the real oracle's, on the merged table.
4. A recorded ciphertext is a second preimage of `c₁*` (`flag_dec_le`). `redC2PRIrom` holds `sk₁`,
   draws `x` itself and outputs it.

`preHit_le` bounds the guessing term. If the first phase makes at most `q` queries to the random
oracle and to decapsulation, whatever the public key, and `r ↦ r • g` is injective, then
`preHit A ≤ q / |F|`. The query bound is VCVio's `IsQueryBoundP` with the predicate `counted`,
which leaves out the adversary's coin flips. Each counted query adds at most one entry to the
table (`pre_step`), so the table ends inside a list of at most `q` points (`pre_keys`). The
challenge input's third component is `r • g`, with `r` drawn after that, and only `q` values of
`r` can land in the list (`hit_le`). `xwing_indcca_of_x25519_bound` puts this into the main
theorem:

```
Adv(A) ≤ q / |F| + strongDHAdvantage (redSDH A) + c2priAdvantage K₁ (redC2PRIrom A)
```

One limit: the curve, its encodings and SHA3-256 are not modelled. X25519 is a module over `F`
with a generator `g`, SHA3-256 is the random oracle, and perfect correctness stands in for
ML-KEM's decryption-failure bound.

## X-Wing's ML-KEM side, in the random oracle model

The theorem above rests on X25519, which a quantum adversary breaks. `hybrid_indcca_of_first`
rests on the first half alone, but its combiner is a PRF keyed by the first half's secret, not
X-Wing's random oracle on `(ss₁, ss₂, c₂, pk₂)`. `Privacy/XWingMLKEM.lean` proves the first-half
direction for `xwingRO` itself (`XWingROM.xwing_indcca_of_mlkem`):

```
Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redMLKEM A) + mlHit A
```

The first term is VCVio's IND-CCA advantage of `K₁` in the standard model. Nothing is assumed of
X25519, and the one hypothesis is again `K₁`'s perfect correctness.

The proof has three steps:
1. `hop`, from the section above: the advantage is at most the probability that the middle game
   ends with the challenge's combiner input `(ss₁*, r • X, r • g, X)` in the oracle's table.
2. `redMLKEM` plays the middle game around its own challenge `(c₁*, k)`. It draws the X25519 key
   and `r` itself, samples the oracle lazily, answers a decapsulation query `(c₁, c₂)` with its
   own decapsulation oracle at `c₁`, or with `k` when `c₁ = c₁*`, and outputs whether
   `(k, r • X, r • g, X)` is in the table. With `k` the real secret, its game is the middle game
   (`ml_real`, from `K₁`'s correctness). So the probability of step 1 is at most `K₁`'s
   advantage plus the same probability with `k` uniform, `mlHit A`.
3. With `k = u` uniform, `u` enters the game only in combiner inputs `(u, p)`. VCVio's
   `HiddenSeed` module treats `(u, p)` as the derivation of `p` under a hidden seed `u`
   (`seedEnc`), and its lemma `prEvent_realImpl_le_add_mul` bounds the event by the same event
   in an ideal game, where derivations come from a separate table, plus `q / |SS|` for `q`
   public queries (`hsGame_bound`: `q₁ + q₂` oracle and decapsulation queries). In the ideal game
   the event has probability zero (`hs_ideal`): a decapsulation query that reuses `c₁*` differs
   from the challenge in `c₂`, so the derivation table never holds the challenge's point.

`mlHit_le` and `xwing_indcca_of_mlkem_bound` state the result with `(q₁ + q₂) / |SS|` in place of
`mlHit A`. The limits are those of the X25519 side, and one more: the oracle is classical. A
quantum adversary may query SHA3-256 in superposition, the quantum random oracle model, which is
not modelled. The theorem removes X25519 from the assumption, not the classical oracle.

## X-Wing's suite record

`Privacy/XWingSuite.lean` builds `xwingSuite`, suite `0x01`, on these two theorems. Its KEM is
`hybridFn M (dhKEM F g) Key H` from `XWing.lean`: the key is `H (ss₁, ss₂, c₂, pk₂)`, with `H` a
function standing for SHA3-256, and the secret key keeps X25519's public key, as X-Wing's does.
Its correctness follows from ML-KEM-768's and X25519's (`hybridFn_correct`).

Its model, `xwingModel`, is the random oracle model: the games run `xwingRO` under
`ProbCompRuntime.rom`. `fn_keygen`, `fn_encaps` and `fn_decaps` prove that `xwingRO`, with its
oracle answered by `H`, is `hybridFn` with `H`, step by step. Its IND-CCA field is:

```
Adv(A) ≤ min (strongDHAdvantage (redSDH A) + c2priAdvantage M (redC2PRIrom A))
             (Adv^{IND-CCA}_M (redMLKEM A))
         + max (preHit A) (mlHit A)
```

The assumption is a triple of problems, X25519's strong Diffie-Hellman, ML-KEM-768's C2PRI and
ML-KEM-768's IND-CCA, with one reduction for each, and its advantage is the smaller of the two
routes'. So the bound is small if either half holds. The slack is the larger guessing term
(`min_add_le_add_max` turns the two theorems into this form), and `xwingSuite_ind_bound` replaces
it by `max (q₁ / |F|) ((q₁ + q₂) / |SS|)` under the hypotheses of `preHit_le` and `mlHit_le`. Its
ANO-CCA field is cited, as its own assumption in the same model.

Three limits:
- The oracle is classical: neither route covers a quantum adversary's queries to SHA3-256 in
  superposition.
- The unlinkability game of `Unlinkability.lean` runs the suite's KEM with its combiner as the
  function `H`. A proof of the unlinkability bound for this suite must first run that game in
  the random oracle model too.
- As above, the curve, SHA3-256 and ML-KEM's decryption failures are not modelled.

## The hybrid's ANO-CCA, in part

`Privacy/HybridANOCCA.lean` splits VCVio's key-revealing ANO-CCA, for any KEM
(`ano_of_ind_wano`):

```
ANO-CCA(A) ≤ IND-CCA(redANO true A) + wanoAdvantage A + IND-CCA(redANO false A)
```

`wanoAdvantage` is the same game with a uniform key in place of the encapsulated one, so only the
ciphertext can depend on the hidden bit. `redANO b` plays the anonymity game around its IND-CCA
challenge: the challenge key is key `b`, and it generates the other key pair. For the hybrid,
`hybrid_anocca_of_first` bounds both IND-CCA terms by `hybrid_indcca_of_first`.

The hybrid's ciphertext-only anonymity, from its halves', is still open. The hop that switches
the first half's ciphertext needs a reduction that answers decapsulation queries `(c₁*, c₂')`
under the key that did not encapsulate `c₁*`. Bao and Pan answer them with the combiner as a
random oracle. In the standard model the first half would need wrong-key decapsulations to be
pseudorandom.

## What remains

What remains for the open theorems is written at the top of `XWing.lean` and
`Unlinkability.lean`:
- the reductions as VCVio programs;
- the decapsulation-oracle simulation on queries that reuse half of the challenge;
- the game hops, with the random oracle's bad event.

`HybridINDCCA.lean` and `HybridINDCCASecond.lean` show the first two items, and an
identical-until-bad step, for the standard-model case. What the random-oracle versions add is
the random oracle's own bad event: a query at the challenge's point.
