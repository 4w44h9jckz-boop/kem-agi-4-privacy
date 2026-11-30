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
| `Privacy/Suite.lean` | a core KEM as a VCVio `KEMScheme`; `ERCSuite`; the list-level model on `ERCSuite`s |
| `Privacy/XWing.lean` | X25519 as a Diffie-Hellman KEM, the random-oracle hybrid, X-Wing and ML-KEM-1024 as `ERCSuite`s |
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

A suite without them cannot be constructed. A property that is cited rather than proved here is
its own assumption, through the identity reduction (`ERCSuite.ofCited`), so its advantage
appears by name in every bound built on the suite. No assumption is an `axiom` or a `sorry`.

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
| X-Wing's IND-CCA and ANO-CCA | assumed, cited (ePrint 2024/039; Bao and Pan, ePrint 2026/396) |
| a hybrid is IND-CCA if either half is, the combiner a random oracle | stated, not proved; the hybrid is defined (`hybridRO`) |
| a hybrid is ANO-CCA if both halves are | stated, not proved |
| SAP receiver unlinkability from the chosen suite's IND-CCA and ANO-CCA, the derivations a random oracle | stated, not proved; the game and the bound are defined |

What remains for the three open theorems is written at the top of `XWing.lean` and
`Unlinkability.lean`:
- the reductions as VCVio programs;
- the decapsulation-oracle simulation on queries that reuse half of the challenge;
- the game hops, with the random oracle's bad event.

Once the two hybrid theorems are proved, X-Wing's terms follow from ML-KEM-768's and X25519's
instead of being cited.
