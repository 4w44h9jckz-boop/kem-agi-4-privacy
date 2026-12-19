# A second reading of FIPS 203

## TLDR;

In this note we test `KemSpec.MLKEM`, our Lean reading of FIPS 203 (ML-KEM), against Axiom's,
a second Lean reading written apart from ours, in
[AxiomMath/lean-openssl](https://github.com/AxiomMath/lean-openssl) (`spec/key-exchange/mlkem`,
Apache-2.0). One Lean program runs both on the same inputs, for ML-KEM-512, -768 and -1024, and
compares their outputs byte for byte (PLAN 14.6). `KemSpec.MLKEM` is the one link of PLAN
14.3's theorem that no proof covers, so a second reading by other authors is a useful test of it.

We TL;DR:
- fetch Axiom's ML-KEM, SHA-3 and base libraries at a539d74 as a shallow, sparse checkout that
  is not committed, check every file against `lean-openssl.lock.json`, and build them with Lean
  v4.36.0, the toolchain of `spec/kem`. No patch is needed
- compare key generation, encapsulation, decapsulation and the input checks of FIPS 203 §7.2
  and §7.3, on the liboqs 0.16.0 and NIST ACVP vectors that `spec/kem` checks, on edge cases,
  and on 2,000 inputs per parameter set drawn from a fixed seed
- the two agree on all 168,669 comparisons (56,223 per parameter set), and both give every
  known answer: the vectors' outputs, the encapsulated key on a valid ciphertext, `J(z ‖ c)`
  on a changed one, and a rejection where FIPS 203 asks for one
- theirs takes 1.4 to 1.6 times our time per call for key generation, encapsulation and
  decapsulation
- their `MlKem.lean` has no encapsulation, but their theorem file `MlKemTheorems.lean` has
  `Encaps` and the encapsulation key check of §7.2. We compare ours with those, and with
  Algorithm 17 written again in a few lines of ours over their K-PKE

## The two specifications

Ours, `spec/kem/KemSpec/MLKEM.lean` (371 lines), follows the standard's pseudocode with
`ByteArray`s, `Array Nat` for polynomials and loops in `Id.run do`. Its SampleNTT squeezes
SHAKE128 three bytes at a time through an incremental XOF, and SHA-3 is a Keccak-f[1600] on
64-bit lanes (`KemSpec/Keccak.lean`). The functions are `keyGen`, `encaps` and `decaps`, with
the checks `checkEncapsKey` (§7.2) and `checkDecapsInput` (§7.3) inside `encaps` and `decaps`.

Theirs, `spec/key-exchange/mlkem/MlKem.lean` and `MlKemAuxiliary.lean` (366 lines together), is
written on Lean core with no Mathlib. Lengths are in the types (`Vector UInt8 n`), coefficients
are `Fin 3329`, the NTT is a fold of butterfly layers, and SHA-3 follows FIPS 202 on bit strings
(`List Bool`). Their SampleNTT takes the first 256 accepted values from `3N` bytes of SHAKE128
output, doubling `N` until there are enough, and returns `Option`, since FIPS 203 does not bound
the loop. Their public functions are `KeyGen_internal`, `KPKE.Encrypt` and `Decaps`, which runs
`checkDecapsulationInput` (§7.3) first. Their `MlKemTheorems.lean` adds `ML_KEM_512`,
`ML_KEM_1024`, `checkEncapsulationKey` (§7.2) and `Encaps` (Algorithm 20, with its random `m` as
an argument), for their theorem that decapsulation undoes encapsulation.

The program imports `MlKemTheorems` for those definitions, so their theorem modules are built
too. It also writes Algorithm 17 a second time, in `XCheck.lean` under "Ours: FIPS 203
Algorithm 17 over their K-PKE.Encrypt, G and H": `(K, r) ← G(m ‖ H(ek))`, then
`c ← KPKE.Encrypt(ek, m, r)`. These lines are ours; they call only Axiom's functions.

## What is compared

For each parameter set, after checking that both give the same five numbers of Table 2:

| row | ours | theirs | inputs |
|---|---|---|---|
| keygen | `keyGen` | `KeyGen_internal` | `(d, z)` |
| encaps | `encaps` | `Encaps` | `(ek, m)`, `ek` valid |
| encaps, key rejected | `encaps` | `Encaps` | `ek` with a value of `t̂` at least `q`, or of the wrong length |
| encaps_internal | `encapsInternal` | Algorithm 17 over `KPKE.Encrypt`, `G`, `H` | as for encaps |
| decaps, valid ciphertext | `decaps` | `Decaps` | `(dk, c)` from encapsulation |
| decaps, implicit rejection | `decaps` | `Decaps` | `c` with one byte changed; `c` of all 0 or all `0xff` bytes; `dk` whose `ek` has a value at least `q`, with `H(ek)` updated to match |
| decaps, input rejected | `decaps` | `Decaps` | `c` or `dk` one byte short or long, empty, swapped; a changed byte of `H(ek)` or of `ek` inside `dk` |
| ek check (7.2) | `checkEncapsKey` | `checkEncapsulationKey` | every `ek` above |
| dk and c check (7.3) | `checkDecapsInput` | `checkDecapsulationInput` | every `(dk, c)` above |

The inputs:
- liboqs 0.16.0: the three vectors per parameter set that `spec/kem/vectors/gen_kem.sh` writes
  (key pair from `d ‖ z`, encapsulation with `m`, decapsulation of `c` and of a changed `c`)
- NIST ACVP-Server, the `internalProjection` files that `check-mlkem --acvp` reads: 25 key
  generations, 25 encapsulations, 10 decapsulations, 10 encapsulation key checks and 10
  decapsulation key checks per parameter set. A key-check vector is also run through `Encaps`
  (with a fixed `m`) or `Decaps` (with `c` all zero)
- edge cases: keys whose `t̂` is all 0 or all 3328, keys with one value 3329 or 4095, empty
  inputs, and a `dk` whose `ŝ` bytes are all `0xff`, so that every value decodes to
  `4095 mod q`
- 2,000 inputs per parameter set (`--count`) from a fixed seed. Input `i` is
  `SHAKE256(seed ‖ "|" ‖ name ‖ "|" ‖ i, 128 bytes)`, with the seed
  `kem-agi-4-privacy spec/xcheck PLAN 14.6`, the name `ML-KEM-768` for example and `i` in
  decimal, all in UTF-8. Bytes 0–31 are `d`, 32–63 `z`, 64–95 `m`, and 96–127 choose the
  changes (`XCheck.derive` and `seeded` in `Main.lean`). Python gives the same bytes:
  `hashlib.shake_256(f"{seed}|{name}|{i}".encode()).digest(128)`

Each input also has a known answer where one exists: the vector's output, the encapsulated `K`
for a valid ciphertext, `J(z ‖ c)` for a changed one, and a rejection for the inputs that must
be rejected. The program counts, for each row, how many inputs each specification answers
correctly.

## Running it

```
cd spec/xcheck
python3 -I fetch.py      # Axiom's files into .deps/, checked against lean-openssl.lock.json
lake build               # their ML-KEM with its theorem modules, spec/kem's KemSpec.MLKEM, xcheck
.lake/build/bin/xcheck --vectors VECTORS [--count 2000] [--json FILE]
```

`VECTORS` is the vector root of `spec/kem/record.py`: `out/ML-KEM-*.json` from
`spec/kem/vectors/gen_kem.sh` (liboqs 0.16.0) and `acvp/` with the ACVP-Server files
`keyGen.internalProjection.json` and `encapDecap.internalProjection.json`. The default is
`../kem/vectors/data`. The program prints one line per row and parameter set, with the counts,
the first differing input in hex if there is one, and the mean time per call of each
specification; it exits with status 1 on any difference or wrong known answer. With
`--json FILE` it writes a record: the commit, whether `spec/xcheck` or `spec/kem` had
uncommitted changes, the command, Axiom's repository and commit, the sha256 of the lock file,
whether the checkout matches it, the toolchain, the seed, the SHA3-256 of each vector file, and
the counts and times of each row. With the default count the run takes about 24 minutes on one
core here. `lake build` also builds the three modules of `spec/kem` it needs if they are not
built yet.

## Fetching and building

`fetch.py` checks out, at a539d749c64cc7b23d894fa443c4c766e073c321, only what their ML-KEM
needs: the package `axm_spec` (`spec/lakefile.toml` and its manifest), the sources of
`spec/key-exchange/mlkem`, `spec/hash/sha3` and `spec/base`, and the package files of the four
packages `spec/lakefile.toml` requires, since Lake reads their configurations. One of these,
`theory/primefield`, is fetched whole, because their base library is precompiled as one shared
library and two of its modules (`ZMod`, `ZModTheorems`) import `PrimeField` and
`PrimeFieldCurves`. The
lock lists the 41 files and their sha256.

Their code pins Lean v4.35.0 and sets `warningAsError`. It builds on v4.36.0 without a change,
so there is no patch; `fetch.py` applies one only if `PATCH` names a file. While Lean writes
their `MlKemAuxiliaryTheorems` module, it prints four `PANIC` messages from an internal
assertion (`defnInfo.hasValue` in `isOptionFixpoint`, Lean's code for `partial_fixpoint`, which
their SampleNTT uses), then goes on, and the build succeeds. Lake replays these messages on
later builds. They come from Lean's own checks while it saves the module, and nothing here
uses that module beyond importing it.

## What we found

The two specifications agree on every input. A run at d0f8494 made 168,669 comparisons,
56,223 per parameter set, and found no difference (the record for `bench/results` is to be
made from the merged tree). The counts are the same for ML-KEM-512, -768 and -1024:

| row | inputs | agree | rejected by both | known answers, ours / theirs |
|---|---|---|---|---|
| keygen | 2,029 | 2,029 | 0 | 28 / 28 of 28 |
| encaps | 2,036 | 2,036 | 0 | 28 / 28 of 28 |
| encaps, key rejected | 6,009 | 6,009 | 6,009 | 6,009 / 6,009 of 6,009 |
| encaps_internal (Alg. 17 over their K-PKE) | 2,036 | 2,036 | 0 | 28 / 28 of 28 |
| decaps, valid ciphertext | 2,009 | 2,009 | 0 | 2,009 / 2,009 of 2,009 |
| decaps, implicit rejection | 4,017 | 4,017 | 0 | 4,009 / 4,009 of 4,009 |
| decaps, input rejected | 12,008 | 12,008 | 12,008 | 12,008 / 12,008 of 12,008 |
| ek check (7.2) | 8,045 | 8,045 | 6,009 | 8,045 / 8,045 of 8,045 |
| dk and c check (7.3) | 18,034 | 18,034 | 12,008 | 18,034 / 18,034 of 18,034 |

Both reproduce every liboqs and ACVP output, including the implicit-rejection keys and the
verdicts of the ACVP key checks. Both reject an encapsulation key with a value of `t̂` at
least `q`, ours in `checkEncapsKey` and theirs in `checkEncapsulationKey`, so `encaps` and
`Encaps` both return `none`. Neither checks the modulus of the `ek` inside `dk`, and §7.3 does
not ask for it. Such a `dk`, with `H(ek)` made to match, passes the checks of §7.3 in both,
and both return `J(z ‖ c)`, since re-encryption under the changed key does not give `c`.

Speed, the mean time per call in milliseconds, ours / theirs (ratio), on one core of an Intel
Xeon at 2.3 GHz:

| function | ML-KEM-512 | ML-KEM-768 | ML-KEM-1024 |
|---|---|---|---|
| keygen | 6.25 / 8.68 (1.39) | 10.51 / 15.63 (1.49) | 16.86 / 24.80 (1.47) |
| encaps | 7.57 / 11.28 (1.49) | 12.69 / 19.12 (1.51) | 19.63 / 29.26 (1.49) |
| encaps_internal | 7.22 / 10.13 (1.40) | 12.17 / 17.42 (1.43) | 18.89 / 26.96 (1.43) |
| decaps, valid ciphertext | 9.06 / 14.04 (1.55) | 14.73 / 22.76 (1.54) | 22.29 / 33.94 (1.52) |
| decaps, implicit rejection | 9.92 / 14.26 (1.44) | 16.04 / 23.08 (1.44) | 24.03 / 34.34 (1.43) |

For the checks alone the means differ in both directions. The check of §7.3, which hashes
`ek` with SHA3-256 once the lengths are right, takes 0.49 to 0.97 ms in ours and 0.16 to 0.31
ms in theirs; the check of §7.2, which decodes and encodes `t̂`, takes 0.18 to 0.35 ms in ours
and 0.58 to 1.15 ms in theirs. Over the whole run
ours took 585 s and theirs 812 s.

## Files

- `fetch.py`, `lean-openssl.lock.json`: the pinned commit, the fetched paths and the sha256 of
  each file
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: the package, with `spec/kem` and
  Axiom's `axm_spec` as path requirements
- `XCheck.lean`: both specifications behind one byte interface, our few lines of Algorithm 17
  over their K-PKE, and the seeded inputs
- `Main.lean`: the inputs, the comparison, the output and the record

## Attribution

The specification compared here is Axiom's, from AxiomMath/lean-openssl, under the Apache
License 2.0 (`.deps/lean-openssl/LICENSE` after `fetch.py`). It is fetched at a pinned commit
and not copied into this repository; nothing in `spec/xcheck` is taken from it.

## What it does not cover

- a proof. The run shows that the two agree on these inputs only. A Lean proof
  that they are equal would leave one specification to read against the standard and a second
  one, written by others, proved equal to it
- a shared misreading. Two readings that agree can both be wrong in the same way; the liboqs
  and ACVP vectors are the outside reference, and they are few
- SampleNTT's longer paths. An entry of `Â` needs about 470 bytes of SHAKE128 output on
  average; 384 bytes are enough with probability 2^-76.6, and 768 bytes are too few with
  probability 2^-189.9. So their SampleNTT reaches `N = 256` on every entry and does not go
  past it, and our loop stays within five blocks of 168 bytes
- `keyGen` and `encaps` on `d`, `z` or `m` of the wrong length. Their functions take these as
  32-byte vectors, so there is nothing to compare
- the key pair check of §7.1 (seed consistency and pair-wise consistency), which neither
  specification has as a function. The seeded runs do its steps in effect, since each one
  decapsulates its own encapsulation
- speed beyond these numbers. Neither specification is written to be fast
