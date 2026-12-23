# KemSpec.MLKEM equal to note 000014's FIPS 203

## TLDR;

In this README we describe a Lean proof that `KemSpec.MLKEM`, our reading of FIPS 203 (ML-KEM),
computes what note 000014 of [anthropics/crypto-notes](https://github.com/anthropics/crypto-notes)
computes (PLAN 14.10). The note ("Cryptographic standards in Lean, clause by clause", MIT or CC0)
transcribes FIPS 202 and FIPS 203 into Lean that depends on nothing but Lean, with a table of where
each clause's Lean departs from the words of the standard. It is a second reading of FIPS 203
written apart from ours. PLAN 14.6 (`spec/xcheck`) tests `KemSpec.MLKEM` against a third reading on
many inputs. This package proves that ours and the note's agree.

We TL;DR:
- fetch the note's `lean/` package at a9d52cd as a shallow, sparse checkout that is not committed,
  check every file against `crypto-notes.lock.json`, and build its FIPS 202 and FIPS 203 modules
  with Lean v4.36.0, the toolchain of `spec/kem`. The note pins v4.34.1. Its modules build on
  v4.36.0 without a change, so there is no patch
- prove, for ML-KEM-512, -768 and -1024 and every input of the right lengths, that the note's
  `ML_KEM.KeyGen_internal`, `Encaps_internal` and `Decaps_internal` return `some` of what our
  `keyGenInternal`, `encapsInternal` and `decapsInternal` return when every entry of the matrix
  `Â` finishes within `nb` blocks of SHAKE128 output, for any `nb` (`agrees_512`, `agrees_768`,
  `agrees_1024`). The note returns `none` if and only if no `nb` exists (`refuses_512`,
  `refuses_768`, `refuses_1024`)
- prove it layer by layer, from Keccak-f up to K-PKE, with each layer's functions of
  `KemSpec` equal to the note's
- list where the note's readings differ from ours, from its clause table
  (`Standards/Fips203/clauses.tsv`) and its definitions
- check that no declaration of the package needs an axiom beyond `propext`, `Classical.choice`
  and `Quot.sound` (`Checks/Axioms.lean`, part of `lake build`)

## Running it

```
cd spec/fips203x
python3 -I fetch.py      # the note's files into .deps/, checked against crypto-notes.lock.json
lake build               # the note's modules, the three of spec/kem it needs, Fips203x, Checks
```

From the repository root, `python3 spec/fips203x/record.py` runs both, then `#print axioms` on
the theorems `Checks/Axioms.lean` names, and writes `bench/results/<date>-fips203x.json`. The
record at 12df313 (`bench/results/2026-12-23-fips203x.json`) passes its four checks: the note's
41 files match the lock; `lake build` passes in 129 jobs with `Checks/Axioms.lean`, so none of
the 588 declarations under `Fips203x` rests on an axiom beyond `propext`, `Classical.choice` and
`Quot.sound`; no warning comes from `Fips203x/` or `Checks/`, and one comes from the modules of
`spec/kem` and the note that it builds; and `#print axioms` shows those three for each of the 15
theorems `Checks/Axioms.lean` names.

`lake build` fails if a proof fails, if a declaration under `Fips203x/` depends on another axiom
(the `sorryAx` of `sorry`, for instance), if a theorem named below is missing, or if the kernel's
type checking is turned off. It also builds the modules of `spec/kem` it imports
(`KemSpec.MLKEM`, `KemSpec.Refine` and the correctness lemmas of `KemImpl.Correct` it reuses) if
they are not built yet.

## What is proved

`Fips203x/MLKEM.lean` states the result for any parameter set `P` of the note (the class
`ParameterSet`, whose values lie in the ranges FIPS 203 gives) and our `Params` with the same five
numbers, `params P name`. `params_512`, `params_768` and `params_1024` say, by `rfl`, that the
note's `ML_KEM_512`, `ML_KEM_768` and `ML_KEM_1024` give our `mlkem512`, `mlkem768` and
`mlkem1024`.

`Agrees P name nb` has three fields, in the terms of `KemSpec.Refine`, where `det p` runs our
Algorithms 16 to 18 and `domain p nb` holds when every entry of `Â` finishes within `nb` blocks:

- key generation. For 64 bytes `c` with `(domain p nb).keyGen c`,
  `ML_KEM.KeyGen_internal d z = some (ek, dk)` with `d` and `z` the two halves of `c`, and `ek` and
  `dk` our `(det p).keyGen c`
- encapsulation. For `ek` of `384k + 32` bytes and `m` of 32 bytes with
  `(domain p nb).encaps ek m`, `ML_KEM.Encaps_internal ek m = some (K, c)` with our
  `(det p).encaps ek m`
- decapsulation. For `dk` of `768k + 96` bytes and `c` of `32(d_u k + d_v)` bytes with
  `(domain p nb).decaps dk c`, `ML_KEM.Decaps_internal dk c = some K` with our
  `(det p).decaps dk c`. The domain is about the matrix that re-encryption expands from the copy
  of `ek` inside `dk`

`Refuses P name` says that, on inputs of the same lengths, each of the note's three algorithms
returns `none` if and only if the input lies in no `domain p nb`. Our bytes go to the note's
vectors of 8-bit vectors through `bv`, which keeps the order of the bytes, and `bv` is injective
(`bv_inj`), so these are equalities of byte strings.

The theorems hold for every `nb`. `spec/kem`'s refinement theorem `KemImpl.Correct.mlkem_refines`
proves the programs equal to `det p` on `domain p (sampleBlocks + sampleFuel)`, so on that domain
the programs compute the note's algorithms as well; the two theorems are not composed in Lean
here.

### The bound

FIPS 203 does not bound the loop of SampleNTT (Algorithm 7), and Appendix B allows an
implementation to stop it after a limit. `KemSpec`'s `sampleNTT` is an unbounded `while`, and
`KemSpec.Refine` carries the bound instead: `SampleWithin nb B` holds when the loop accepts its
256 coefficients within the first `nb` blocks of 168 bytes. The note's `SampleNTT` is a
`partial_fixpoint` that returns `none` when its loop never ends. Here:

- the note's `SampleNTT` returns our result when `SampleWithin nb B` holds for some `nb`
  (`SampleNTT_eq`), and `none` when it holds for none (`SampleNTT_eq_none`). The same holds for
  the matrix (`expand_eq`, `expand_eq_none`), and from there for K-PKE and ML-KEM
- the note's Algorithm 7 with the limit of Appendix B (`bounded`, which counts iterations of
  three bytes) agrees with `SampleWithin nb` when the limit is `56 nb` iterations
  (`bounded_eq_some`, `bounded_eq_none`)

### The layers

Each layer is stated on our types, read as the note's through `bl` and `bv` (bytes), `pq` and `pm`
(polynomials, entry `i` taken modulo `q` or `2^d`) and `pv`, `pvm` and `pmat` (vectors and
matrices of polynomials).

| file | what equals the note's |
|---|---|
| `Basic.lean` | the conversions between `ByteArray` and the note's byte lists and vectors |
| `Keccak.lean` | Keccak-f[1600] on 25 lanes of 64 bits is the note's `KECCAK_p 1600 24` on 1600 bits; the absorbed bytes with the domain bits and pad10*1 are the note's padded string |
| `Sponge.lean` | our sponge is the note's `SPONGE` |
| `Hash.lean` | SHA3-256, SHA3-512, SHAKE128 and SHAKE256, and `H`, `J`, `G` and `PRF`, on every input |
| `Sample.lean` | SampleNTT and the matrix `Â` within the bound, and `none` outside every bound |
| `Poly.lean` | the sum, the difference, `MultiplyNTTs` and the inner product `dot`; the table of powers of `ζ` (by `decide +kernel` over the 128 indices) |
| `Ntt.lean` | the NTT on every array of 256 entries, and the inverse NTT on arrays whose entries are below `q` |
| `Codec.lean` | ByteEncode, ByteDecode, Compress, Decompress and SamplePolyCBD, and their versions on vectors |
| `Kpke.lean` | K-PKE.KeyGen and K-PKE.Encrypt within the bound and `none` outside it, and K-PKE.Decrypt on every input of the right lengths |
| `MLKEM.lean` | Algorithms 16 to 18, `Agrees` and `Refuses` |

The proofs reuse lemmas of `spec/kem`'s refinement proof about our functions (`KemImpl.Correct`:
`GenMatrix`, `PolyProof`, `Codec`, `Sponge`, `KpkeSpec`) and lemmas of the note about its own
(`Standards.Fips203.Lemmas`, `Standards.Fips202.Lemmas`). Lean checks both here as part of the
build. The tables of Keccak's rotation offsets and round constants, the table of powers of `ζ` and
a few constant bytes are checked by `decide`; the other proofs are structural.

## Where the two readings differ

From the note's clause table and the definitions on both sides. None of these changes an output
on an input of the right lengths within the bound; the theorems above show that.

- types. The note puts lengths in types: bytes are `BitVec 8`, a byte string of length `n` is
  `Vector Byte n`, an integer modulo `m` is `Fin m` and a polynomial is `Vector (Z q) 256`. We use
  `ByteArray` and `Array Nat`, and our functions accept any length. The theorems take the lengths
  as hypotheses
- representatives. Our `Array Nat` can hold values at or above the modulus, which the note's
  `Fin m` cannot. Our ByteEncode agrees with the note's on arrays whose entries are below the
  modulus, our inverse NTT on arrays whose entries are below `q`, and our subtraction when the
  subtrahend's entries are below `q`. Inside the algorithms every such input meets the condition,
  which the proofs show (`Canon`, `compress_lt`, `byteDecode_lt`)
- SampleNTT. The note's loop is a `partial_fixpoint` and returns `none` when it never ends, and
  `none` passes up through `expand`, K-PKE and ML-KEM (its `IfEnds`). Our loop is a `while` with
  no bound, and `KemSpec.Refine` puts the bound in the domain of the refinement. Where no bound
  exists, the note returns `none`; our `sampleNTT` is Lean's `Loop`, whose unfolding equation does
  not fix a value there, and no theorem here or in `spec/kem` speaks about such inputs. The
  clause table quotes Appendix B's lower limit for an implementation's bound and Table 4's
  probability of exceeding it (the note's claims, not re-run here)
- Compress and Decompress. The note computes them with rationals and rounds with `floor`
  (Equations 4.7 and 4.8); we compute them with a quotient of naturals. They agree on values
  below `q` and below `2^d` (`compress_eq`, `decompress_eq`)
- the counter `N` of Algorithms 13 and 14. The note keeps it in a byte, as `PRF` takes one; we count
  in `Nat` and convert with `toUInt8`
- the functions of FIPS 202. The note takes them as a parameter (`Fips202.Functions`), so that an
  analysis can put others in their place. The theorems here are about its default instance,
  `Functions.text`, the text of FIPS 202. Bytes become bits least significant bit first on both
  sides (FIPS 202, B.1, which the note's table names since FIPS 203 does not say)
- the incremental XOF. The note defines SHAKE128's absorb and squeeze by Equation 4.6, with types
  that rule out absorbing after squeezing. Ours is a state with a position, and SampleNTT never
  absorbs after squeezing
- the NTT. The note keeps the index `i` of Algorithms 9 and 10 modulo 128 and computes
  `ζ^BitRev7(i) mod q` in place; we compute the powers with `zetaPow`. They agree on all 128
  indices
- the inner product and the products with `Â`. The note sums over `k` with `k` in the type; ours
  sums over the length of the array
- the outer algorithms of section 7. The note's `ML_KEM.KeyGen` takes its random bytes as
  `Option`s (`RBG`, with `none` for NULL), its `ML_KEM.Encaps` and `ML_KEM.Decaps` take the input
  checks of 7.2 and 7.3 as preconditions, and the check of `c` is its type. Our `keyGen`, `encaps`
  and `decaps` check the lengths and run `checkEncapsKey` and `checkDecapsInput` inside, and
  return `none` when a check fails. The note defines the key pair check of 7.1 (`KeyPairCheck`);
  we have no such function. These are not compared here

## What is assumed

- Lean's kernel and the axioms `propext`, `Classical.choice` and `Quot.sound`
- that the note's definitions say what FIPS 203 says. The proof shows that two readings agree,
  so a misreading shared by both would not show
- the note's functions of FIPS 202 are those of its text (`Functions.text`), which its lemmas
  about FIPS 202 describe
- the domain. Every theorem about key generation and encapsulation, and the one about
  decapsulation, needs the bound on `Â` that `KemSpec.Refine.domain` states; outside every bound
  the note returns `none` and nothing is proved about ours

## Fetching and building

`fetch.py` checks out, at a9d52cd52f439085d5bcb306a8c318cd258878e9, only what the note's FIPS 202
and FIPS 203 modules need: the package files of `notes/000014-standards/lean`, the modules
`Standards.Basic`, `Standards.Pseudocode`, `Standards.Fips202` and `Standards.Fips203` with their
folders, the note's README, and the repository's README and licenses. The note's second package,
`theorems/`, needs Mathlib and is not fetched. The lock holds the commit and the sha256 of every
file. The note pins Lean v4.34.1, and its modules build on v4.36.0 as they are. `fetch.py`
applies a patch only if `PATCH` names a file, and none does.

## Files

- `fetch.py`, `crypto-notes.lock.json`: the pinned commit, the fetched paths and the sha256 of
  each file
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: the package, with `spec/kem` and the
  note's `lean/` package as path requirements
- `Fips203x.lean` and `Fips203x/`: the proof, one file per layer as in the table above
- `Checks/Axioms.lean`: the axiom scan
- `record.py`: the record

## Attribution

The specification compared here is note 000014 of anthropics/crypto-notes, under the MIT
License or CC0 (`.deps/crypto-notes/LICENSE-MIT` and `LICENSE-CC0` after `fetch.py`). It is fetched
at a pinned commit and not copied into this repository; nothing in `spec/fips203x` is taken from
it.

## What it does not cover

- the outer algorithms of section 7 and the input checks, whose interfaces differ as listed above
- inputs on which SampleNTT never ends, where the note returns `none` and our `sampleNTT` has no
  value fixed by its definition
- a composed theorem from `spec/kem`'s programs to the note. `KemImpl.Correct.mlkem_refines` and
  `agrees_512`, `agrees_768` and `agrees_1024` meet at `det p` on the same domain, but no Lean
  statement joins them
