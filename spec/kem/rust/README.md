# kem-ct: ML-KEM and X-Wing printed from the Lean programs

ML-KEM-512, ML-KEM-768 and ML-KEM-1024 (FIPS 203) and X-Wing (draft-connolly-cfrg-xwing-kem-06),
as Rust that `lake exe emit-rust` (`CT/EmitRust.lean`) prints from the constant-time programs in
`spec/kem/KemImpl`. The wallet's suites `0x01` and `0x03` run it (`wallet/src/suites/`).

Lean proves that the programs' traces depend only on their public inputs and on the values they
publish on purpose, and that the programs return what the Lean specifications return on every
input where each matrix entry samples within 1,029 SHAKE128 blocks ("What is proved, and of
what"). The Rust itself is tested: `python3 spec/kem/rust/record.py <vector root>` runs the
tests ("Tests") and writes a record; the latest is `bench/results/2026-12-15-kem-ct-rust.json`,
at `c722a44`. Since then `0b1a27d` added ML-KEM-512 and the prepared keys ("Prepared keys") to
the generated files, after the functions that were there, whose text did not change. That record
has not been run again. On the new files, `cargo test --release` with the vectors, the test of the
build without barriers and memcheck with its two controls passed when run by hand ("Prepared
keys"); the WebAssembly tests, memcheck on the build without barriers and the timings were not run.

Nobody outside this repository has reviewed it. Do not use it with real keys before someone has.

- `src/gen/` is generated: one Rust function per program, statement for statement. Every value is
  a `u64` with wrapping arithmetic, every operation on a secret value and every load from a
  secret array goes through a value barrier ("Where the barriers go"), and every index is
  bounds-checked. `spec/kem/check.py` fails if these files are not what the printer prints from
  the current programs (`python3 check.py --write` regenerates them).
- `src/ct.rs` and `src/lib.rs` are written by hand: the value barrier, the index conversion,
  division as Lean defines it, the overwriting of buffers, and the API (byte conversion, length
  checks, FIPS 203's key checks).

## What is proved, and of what

Lean proves these of the programs, in the constant-time language of `CT/`, not of the Rust:
- each program's trace (its branches, the indices it reads and writes, its loop bounds, the
  operands of division) depends only on its public inputs and on the values it publishes on
  purpose (`ct_sound`, `CT/Check.lean`; the theorems are listed in `Checks/Statements.lean`)
- ML-KEM's matrix sampler publishes, per entry, whether five SHAKE128 blocks gave fewer than 256
  coefficients, and more only if they did. That happens with probability 2^-261.24 per entry,
  below 2^-257 for some entry of a key (`KemImpl/MLKEM/Sample.lean`, `analysis/bounds.py`)
- encapsulation's trace is the same for any two receivers' public keys, unless that bit is set
  for one of them, and so is the trace of FIPS 203's key check that `encaps_derand` runs first
  (`KemImpl/RecipientKey.lean`), so a sender's timing does not say whom it pays
- the programs compute ML-KEM and X-Wing: they return what the Lean specifications return, on
  every input where each entry of the matrix samples within 1,029 SHAKE128 blocks (`mlkem_refines`,
  `xwing_refines`, `KemImpl/Correct/Main.lean`; `README.md`, "Functional correctness")

Not proved:
- that the Rust computes ML-KEM and X-Wing. That follows from the Lean result only if the
  printer keeps the programs' meaning; this crate's tests run the Rust against the Lean
  interpreter and the vectors
- that the key checks (`ekCheckProg`, `dkCheckProg`) compute FIPS 203's checks: `check-mlkem`
  runs them on the vectors
- that the printer is correct and that rustc keeps the trace. The barrier stops the compiler from
  using what it can infer about a secret value, such as that a mask is 0 or all ones. On x86-64 and
  AArch64 it is an empty `asm` statement; elsewhere, WebAssembly included, it is
  `core::hint::black_box`, which Rust documents as best effort, and a WebAssembly engine compiles
  the code again
- anything about variable-time instructions, speculation, power or caches (`spec/kem/README.md`,
  "What the model does not cover")

Of the Rust itself, Anneal proves that `ct_div`, `ct_mod` and `ix` compute what the IR means by a
division, a remainder and an index, in its model of the MIR that rustc emits (`anneal/`). Anneal is
experimental, and it refuses the generated functions as they are printed (`anneal/README.md`).

A bounds check branches on an index, and the theorems show every index public, so a panic can
only come from public data. Key and shared-secret outputs are plain arrays the caller owns;
internal buffers are overwritten with volatile writes before each function returns.

## API

`mlkem512`, `mlkem768` and `mlkem1024`: `keygen_derand(d, z)`, `check_encapsulation_key`,
`check_decapsulation_key`, `encaps_derand(ek, m)` (checks `ek` first), `decaps(dk, c)` (checks the
lengths and `dk`'s hash first; a ciphertext that does not re-encrypt gives the implicit-rejection
key), `prepare(dk)` and `decaps_prepared(&key, c)` ("Prepared keys"). `xwing`:
`public_key(seed)`, `check_encapsulation_key` (FIPS 203's modulus check on the ML-KEM part, which
draft-06 section 4 requires), `encaps_derand(pk, eseed)` (checks `pk` first), `decaps(seed, ct)`,
`prepare(seed)` and `decaps_prepared(&key, ct)`. X-Wing's checks stop there, as draft-06's do: a
low-order X25519 key or ciphertext is not refused, and the wallet's suite refuses both around the
crate.

The randomness is an argument; the caller draws it from a cryptographic generator.

## Prepared keys

A receiver that decapsulates many ciphertexts with one key, such as a wallet scanning for its
payments, can do part of the work once per key. `prepare` returns a `PreparedKey`, and
`decaps_prepared(&key, ct)` returns what `decaps` returns for that key and ciphertext.

- ML-KEM (`mlkem512`, `mlkem768`, `mlkem1024`): `prepare(dk)` runs `check_decapsulation_key`,
  then samples the matrix `Â` in NTT form from the `ρ` of the encapsulation key that `dk` holds.
  The prepared key holds `dk`, that encapsulation key and `Â`. `decaps_prepared` runs
  decapsulation's steps with `Â` read from the key.
- X-Wing: `prepare(seed)` expands the seed as `decaps` does and samples ML-KEM-768's `Â`. The
  prepared key holds the ML-KEM-768 encapsulation and decapsulation keys, the X25519 secret and
  public keys, and `Â`. `decaps_prepared` skips the expansion and the sampling.

A `PreparedKey` has no encoding and is not `Clone`, and its buffers are overwritten when it is
dropped. `decaps_prepared` takes the key by shared reference, so one key can serve several
threads. The printed function takes every array mutably, though it writes only the shared
secret, so each call copies the key's buffers and overwrites the copies before it returns.

FIPS 203's hash check on the decapsulation key runs once per key, in `prepare`;
`decaps_prepared` does not repeat it. Section 7.3 allows this: "checking of the decapsulation key
need not be performed by the decapsulating party, nor with every execution of ML-KEM.Decaps.
Instead, assurance that this check has been performed can be acquired through other means". The
same section keeps the ciphertext check on every call ("Ciphertext checking shall be performed with
every execution of ML-KEM.Decaps"), so `decaps_prepared` refuses a ciphertext of the wrong length
as `decaps` does. An ML-KEM `PreparedKey` exists only if its key passed the check.

The Lean programs are `KemImpl.MLKEM.prepareProg` and `decapsPreparedProg`
(`KemImpl/MLKEMPrepared.lean`) and `KemImpl.XWing.prepareProg` and `decapsPreparedProg`
(`KemImpl/XWingPrepared.lean`). Lean proves of them:
- `mlkem512_prepare_ct`, `mlkem768_prepare_ct`, `mlkem1024_prepare_ct`,
  `mlkem512_decaps_prepared_ct`, `mlkem768_decaps_prepared_ct`, `mlkem1024_decaps_prepared_ct`,
  `xwing_prepare_ct` and `xwing_decaps_prepared_ct`: each is constant time. For ML-KEM, `ek`,
  the ciphertext and `Â` are public, as `ek` and the ciphertext are for `decaps`. For X-Wing only
  the ciphertext is public; `prepare` publishes, per entry of `Â`, whether five SHAKE128 blocks
  were too few, as key generation does, so its theorem has the `Related` form of
  `xwing_keygen_ct`.
- `KemImpl.Correct.mlkem_prepared_refines` (ML-KEM-512, -768, -1024) and
  `KemImpl.Correct.xwing_prepared_refines` (`KemImpl/Correct/Prepared.lean`): the KEM whose
  decapsulation runs the prepare program and then the prepared decapsulation on its outputs
  (`progMLKEMPrepared p`, `progXWingPrepared`) refines `MLKEM.det p` and `XWing.det` on the
  domains of `mlkem_refines` and `xwing_refines`, with no other condition. Each is
  `RefinesOn.trans` of `mlkem_prepared_refines_prog` or `xwing_prepared_refines_prog` (it
  refines `progMLKEM p` or `progXWing`) and `mlkem_refines` or `xwing_refines`. They rest on
  Lean's three standard axioms.

The theorems are about one call. The crate runs `prepare` once and gives each call a copy of
the same buffers, which is the computation of the theorem on every call. The printer and the
Rust are tested, as for the other functions. The interpreter cases include `prepare` and
`decaps_prepared` for each KEM, every decapsulation of the vector tests and of the
rounds against libcrux also runs on a prepared key (random and changed ciphertexts and wrong
lengths included; for X-Wing against the crate's `decaps`, which the round compares with
libcrux-kem), and memcheck runs `prepare` on an undefined key and `decaps_prepared` with every
byte of the prepared key undefined, `ek` and `Â` included.

Instructions per call, in millions (`bench/results/2026-12-22-kem-ct-profile.json`, commit
`0b1a27d`, callgrind as in "Where the time goes"):

| | `decaps` | `prepare` | `decaps_prepared` | `decaps_prepared` / `decaps` | without barriers | libcrux `decaps` |
|---|---:|---:|---:|---:|---:|---:|
| ML-KEM-512 | 1.70 | 1.10 | 0.61 | 0.36 | 0.32 | 0.16 |
| ML-KEM-768 | 3.07 | 2.40 | 0.84 | 0.27 | 0.24 | 0.22 |
| ML-KEM-1024 | 5.30 | 4.19 | 1.10 | 0.21 | 0.19 | 0.33 |
| X-Wing | 10.77 | 7.53 | 3.40 | 0.32 | 0.32 | 1.50 |

The "without barriers" column is the same ratio for the build without barriers. For one
ciphertext, `prepare` and `decaps_prepared` together take 0.998 to 1.054 times the instructions
of `decaps`, so a prepared key saves from the second ciphertext on. What is left of ML-KEM-768's
decapsulation is mostly the NTTs (0.30 million) and G, H and J (0.20 million). X-Wing's is mostly
its X25519 call (2.52 million). The copies of the key show in the C library (copies and
allocation), which runs 125,534 instructions of ML-KEM-768's `decaps_prepared` against 107,465 of
`decaps`. `decaps_prepared` still takes 3.8 times the instructions of libcrux's `decaps` for
ML-KEM-768, and 2.3 times for X-Wing.

## Tests

`record.py` runs them all and writes `bench/results/<date>-kem-ct-rust.json`:

```bash
python3 spec/kem/rust/record.py <vector root>
```

- `cargo test --release`: the printed functions against the Lean interpreter's outputs on 42
  cases (`tests/data/interpreter.txt`), the sampler's rare branch, and with `KEM_VECTORS` set,
  liboqs 0.16.0's vectors, NIST's ACVP keyGen and encapDecap sets (key checks included) and
  draft-06's X-Wing vectors (`tests/vectors.rs`), each decapsulation also on a prepared key.
  `tests/differential.rs` runs `KEM_DIFF_N` random rounds per KEM against libcrux-ml-kem 0.0.12
  and libcrux-kem 0.0.11, tampered ciphertexts and bad keys included
- `examples/memcheck.rs` under valgrind's memcheck, with the secret inputs, the receiver's
  public key and the prepared keys marked undefined: memcheck must report nothing, and must
  report each of two controls, a secret index and a secret branch
- the same tests built for wasm32-wasip1 and run in Node's WASI (`scripts/wasi-run.mjs`)
- `examples/speed.rs`, against libcrux
- with `--features plain`, the same programs without value barriers: the same bytes, memcheck's
  reports, and the speed (next section)

It takes 5.9 to 8.8 times libcrux's time (`bench/results/2026-12-15-kem-ct-rust.json`). The
wallet's tests compare it with SymCrypt's ML-KEM-1024 and with Jazzline's and libcrux-kem's
X-Wing, and `wallet/src/bin/kemdiff.rs` with Go, BoringSSL and noble-post-quantum
(`bench/results/2026-12-16-wallet-cargo-test.json` and `2026-12-16-kem-differential.json`, at
`c3eeb13`).

## Where the barriers go

The barrier is there for secret values: it stops rustc from using what it can infer about one,
such as that a mask is 0 or all ones, to put in a branch or a secret address. A value that is
the same for every input cannot leak, and a barrier on it only stops rustc from folding loop
counters into addresses and from dropping bounds checks.

`emit-rust` decides which values those are, function by function (`CT.EmitRust.strict`). Every
parameter array is secret, the receiver's public key and the ciphertext included.
`CT.Infer.infer` starts from every other variable and array public and drops whatever receives
data from a parameter. The function is printed only if `check` passes with that policy, and then,
by `ct_sound`, what stays public holds the same values in every run, up to the bit SampleNTT's
rare branch publishes. Thus:
- an operation whose operands are all public has no barrier (it is printed in parentheses)
- an operation on a secret value goes through `vb`, and so does a load from a secret array
- a variable read has no barrier: a variable holds the output of a barrier, a constant or a
  public value, so reading it tells the compiler nothing more

This policy is stricter than the theorems' own for encapsulation and decapsulation, which take
the receiver's key and the ciphertext as public. Memcheck marks them undefined too, and reports
nothing. Note that two steps here are not proved. The `check` that accepts the policy runs as
compiled Lean when the files are printed, not in the kernel. And nothing proves that the
printer puts a barrier on every secret operation: a printer bug that dropped one would show only
if rustc then branched on that value or used it as an address, on the path memcheck ran.

Until `2f5b88c` every read and every computed value had a barrier. That cost 2.02 to 2.12 times
the time of the build without barriers for ML-KEM and 1.23 to 1.42 for X-Wing
(`bench/results/2026-12-11-kem-ct-rust-5.json`); now it is 0.98 to 1.07 for all nine operations
(the table below).

## Without the barriers

`--features plain` adds `kem_ct::plain`: the same API on the same generated programs, with the
value barrier `vb()` the identity. `build.rs` writes the copy from `src/gen/` and changes only
the import of the barrier and the three inner attributes, which it blanks (`src/plain_gen.rs`
puts them on the module), so a line in a report is a line of `src/gen/`. It is there to compare
with. Do not use it with keys.

`record.py` checks it three ways (`bench/results/2026-12-15-kem-ct-rust.json`, rustc 1.97.0,
x86-64):

- Output. `tests/plain.rs` runs 1,000 random rounds per KEM and gets the same bytes from both
  builds: key generation, encapsulation, decapsulation of the ciphertext and of a changed one,
  an encapsulation key with a coefficient out of range and a decapsulation key with a wrong hash.
- Memcheck. The default build gives no report. Without the barriers there are 28 contexts,
  all at one statement: the compaction step of SampleNTT (`KemImpl/MLKEM/Sample.lean`), where
  slot `s` takes the candidate at `s + 2^r` if it moves and otherwise keeps its own. The
  statement is a select written with masks. rustc compiles each half of it into a `je` around a
  move: 20 jumps, at the 10 places where inlining leaves a copy of the statement, in key
  generation, encapsulation and decapsulation of all three KEMs. Whether a candidate was
  accepted and how far it moves depend on ρ. So in encapsulation the jumps follow the receiver's
  key, and timing the sender's machine would tell someone whom the sender pays. That is what
  `KemImpl/RecipientKey.lean` rules out for the programs. Memcheck saw no other branch on a
  secret: none in the noise sampler, the NTT, decapsulation's comparison and select, or X25519.
  That holds for this compiler, target and profile only. Another rustc or other flags can branch
  elsewhere, and that is why the default build keeps the barrier on every operation on a secret
  value, not only at this statement.
- Speed. Medians in µs on the inputs of `examples/speed.rs`:

  | | default | no barriers | libcrux | default / no barriers | no barriers / libcrux |
  |---|---:|---:|---:|---:|---:|
  | ML-KEM-768 keygen | 127.5 | 120.2 | 20.6 | 1.06 | 5.8 |
  | ML-KEM-768 encaps | 123.3 | 119.4 | 17.8 | 1.03 | 6.7 |
  | ML-KEM-768 decaps | 136.0 | 136.9 | 19.0 | 0.99 | 7.2 |
  | ML-KEM-1024 keygen | 203.7 | 194.9 | 26.1 | 1.05 | 7.5 |
  | ML-KEM-1024 encaps | 211.7 | 197.1 | 24.0 | 1.07 | 8.2 |
  | ML-KEM-1024 decaps | 226.2 | 222.7 | 25.9 | 1.02 | 8.6 |
  | X-Wing keygen | 286.6 | 273.6 | 48.8 | 1.05 | 5.6 |
  | X-Wing encaps | 464.5 | 476.4 | 79.1 | 0.98 | 6.0 |
  | X-Wing decaps | 605.6 | 584.7 | 97.6 | 1.04 | 6.0 |

  The barriers cost at most 7 percent of the time; the ratios below 1 are within the timing's
  noise. Without them the crate is 5.6 to 8.6 times slower than libcrux, so the gap to libcrux
  is not the barriers. libcrux itself ran faster here than in the previous record on the same
  CPU model (17.8 against 23.9 µs for ML-KEM-768's encapsulation), so compare ratios within one
  record, not times across records.

## On WebAssembly

`python3 spec/kem/rust/wasm_record.py` builds `tests/differential.rs` for wasm32-wasip1 and runs it
in Node's WASI and natively with the same seed. In `bench/results/2026-12-17-kem-ct-wasm.json` (at
`b468a32`, on an idle 4-core Intel Xeon at 2.30 GHz, rustc 1.97.0, Node v22.23.5), 10,000 random
rounds per suite against libcrux-ml-kem and libcrux-kem pass on both targets, and the two print
the same lines. The script then times `examples/speed.rs` on both, one run each; the table gives
medians in microseconds and the ratio of WebAssembly's time to native time:

| operation | native, us | WebAssembly, us | ratio | ratio without barriers | ratio for libcrux |
|---|---:|---:|---:|---:|---:|
| ML-KEM-768 key generation | 134.8 | 427.2 | 3.17 | 1.38 | 2.24 |
| ML-KEM-768 encapsulation | 128.0 | 448.0 | 3.5 | 1.59 | 2.89 |
| ML-KEM-768 decapsulation | 144.7 | 487.4 | 3.37 | 1.33 | 3.53 |
| ML-KEM-1024 key generation | 213.9 | 795.0 | 3.72 | 1.37 | 2.57 |
| ML-KEM-1024 encapsulation | 223.4 | 756.0 | 3.38 | 1.41 | 3.3 |
| ML-KEM-1024 decapsulation | 241.1 | 845.3 | 3.51 | 1.35 | 3.83 |
| X-Wing key generation | 302.9 | 2,782.6 | 9.19 | 4.33 | 5.62 |
| X-Wing encapsulation | 489.9 | 8,722.2 | 17.8 | 1.57 | 4.74 |
| X-Wing decapsulation | 635.1 | 9,694.0 | 15.26 | 4.05 | 4.34 |

Note that the barriers cost much more on WebAssembly than natively. Without them the crate takes
1.33 to 1.59 times its native time for ML-KEM, and with them 3.17 to 3.72; X-Wing's encapsulation
takes 1.57 times without them and 17.8 times with them. There the barrier is
`core::hint::black_box`, which Rust documents as best effort, and the engine compiles the code
again, so we claim nothing about constant time on WebAssembly. Not shown: engines other than
Node's, a browser build (wasm32-unknown-unknown), and more than one run.

## Where the time goes

`scripts/profile.py` runs `examples/profile.rs` under valgrind's callgrind and counts the
instructions of each operation, on the inputs of `examples/speed.rs`, for the default build,
the build without barriers and libcrux. For kem-ct it also splits the count by section of the
Lean program, from the generated line each instruction was inlined into
(`bench/results/2026-12-15-kem-ct-profile.json`, commit `c722a44`):

```bash
python3 spec/kem/rust/scripts/profile.py
```

Instruction counts do not depend on the machine's load, but they are not times. Millions of
instructions per call:

| | default | no barriers | libcrux | default / no barriers | no barriers / libcrux |
|---|---:|---:|---:|---:|---:|
| ML-KEM-768 keygen | 2.81 | 2.51 | 0.21 | 1.12 | 12.1 |
| ML-KEM-768 encaps | 2.87 | 2.59 | 0.21 | 1.11 | 12.3 |
| ML-KEM-768 decaps | 3.07 | 2.82 | 0.22 | 1.09 | 12.6 |
| ML-KEM-1024 keygen | 4.76 | 4.20 | 0.29 | 1.13 | 14.6 |
| ML-KEM-1024 encaps | 4.88 | 4.35 | 0.31 | 1.12 | 14.2 |
| ML-KEM-1024 decaps | 5.31 | 4.67 | 0.33 | 1.14 | 14.1 |
| X-Wing keygen | 5.28 | 4.89 | 0.74 | 1.08 | 6.6 |
| X-Wing encaps | 7.93 | 7.55 | 1.27 | 1.05 | 5.9 |
| X-Wing decaps | 10.77 | 10.25 | 1.50 | 1.05 | 6.8 |

The barriers cost 1.09 to 1.14 times the instructions for ML-KEM and 1.05 to 1.08 for X-Wing.
Before `2f5b88c` they cost 2.16 to 2.23 and 1.58 to 1.73, with 5.74 million instructions for
ML-KEM-768's encapsulation and 11.87 million for X-Wing's
(`bench/results/2026-12-11-kem-ct-profile.json`). Against libcrux, ML-KEM's instruction ratio
is 1.6 to 2.1 times its time ratio: libcrux ran its AVX2 code (`generate_keypair_avx2` is
among the functions callgrind saw), which works on vectors of 16 coefficients and computes four
Keccak states at once. For X-Wing the two ratios are close (5.9 to 6.8, against 5.6 to 6.0).
X-Wing's decapsulation key is the 32-byte seed, so its decapsulation includes a key generation,
in both crates (libcrux-kem 0.0.11 calls `expand_decap_key` in `decapsulate`).

By section, in millions of instructions per encapsulation:

| | ML-KEM-768 default | no barriers | X-Wing default | no barriers |
|---|---:|---:|---:|---:|
| X25519 (two calls) | | | 5.05 | 4.93 |
| `Â`: SHAKE128 | 0.65 | 0.38 | 0.70 | 0.38 |
| `Â`: compaction of the accepted candidates | 1.36 | 1.31 | 1.32 | 1.35 |
| `Â`: candidates from the SHAKE128 output | 0.10 | 0.10 | 0.10 | 0.10 |
| NTT and inverse NTT | 0.20 | 0.17 | 0.20 | 0.17 |
| G, H and J (SHA3-512, SHA3-256, SHAKE256) | 0.20 | 0.13 | 0.20 | 0.13 |
| generated code with no line number | 0.10 | 0.27 | 0.10 | 0.24 |
| the rest: products, noise, encoding, the key check, the C library | 0.26 | 0.22 | 0.28 | 0.24 |
| total | 2.87 | 2.59 | 7.93 | 7.55 |

Four things account for most of it.

- SampleNTT's compaction. Without barriers it is half of ML-KEM's instructions (48 to 55
  percent across the six operations). It is there so that the work and the memory accesses of
  sampling `Â` do not depend on `ρ`, which is part of the receiver's key
  (`KemImpl/MLKEM/Sample.lean`, `KemImpl/RecipientKey.lean`). Each entry of `Â` squeezes 5
  SHAKE128 blocks (560 candidates) and runs 10 rounds over all 560 slots: 50,400 slot updates
  for the 9 entries of ML-KEM-768, about 26 instructions each without barriers. libcrux-ml-kem
  0.0.12 follows FIPS 203's loop instead (`src/sampling.rs`): it squeezes 3 blocks, then one
  more at a time while an entry has fewer than 256 coefficients, and writes each batch of
  accepted values at the count so far. Its work and its memory accesses depend on `ρ`, which is
  harmless when the encapsulation key is public.
- The barriers that are left. SHAKE128 takes 1.7 to 1.8 times the instructions it takes
  without barriers, against 1.0 to 1.1 for the compaction and X25519. Before `2f5b88c`, when
  every value had a barrier, SHAKE128 took 5.9 to 6.2 times and the array accesses with their
  bounds checks in ML-KEM-768's encapsulation 0.98 million instructions; now they take 0.26
  million, against 0.28 without barriers. The machine code has not been examined to see what
  the remaining barriers in SHAKE128 block.
- X25519. A field element is 16 limbs of 16 bits (TweetNaCl's representation,
  `KemImpl/X25519/Field.lean`), so a multiplication is 256 word products. One X25519 call is
  2.4 to 2.6 million instructions without barriers. libcrux-kem's whole X-Wing encapsulation,
  two X25519 calls and ML-KEM-768 included, is 1.27 million.
- Scalar code on heap arrays. Every array is a `Vec<u64>`, every access is bounds-checked
  and every loop steps a `u64` range. Without barriers the loop counters (`core::iter::range`)
  are 10 to 13 percent of ML-KEM's instructions and the array accesses 10 to 14 percent.

A faster Lean program is proved correct against `RefinesOn` (`KemSpec/Refine.lean`): a proof
that it refines the current one (`progMLKEM p`, `progXWing`) on the same domain gives, with
`mlkem_refines` or `xwing_refines` and `RefinesOn.trans`, that it refines the specification. Its
constant-time and recipient-key theorems are separate. Ways to make it faster, roughly from the
cheapest change to the most expensive:

1. Barriers only on values that can be secret. Done in `2f5b88c` and `c722a44` ("Where
   the barriers go"), each through `scripts/optimize.py`: ML-KEM-768's encapsulation went from
   5.74 to 2.87 million instructions and X-Wing's from 11.87 to 7.93 million (the two profile
   records).
2. Fixed-size arrays and constant loop bounds in the printed Rust, so that rustc can drop
   the bounds checks it can prove unnecessary. Only the printer changes. The Lean programs and
   their theorems stay as they are, and rustc keeps every check it cannot remove.
3. Keccak on 25 scalar variables instead of an array, as X25519 keeps its limbs. This
   targets SHAKE128 and G, H and J. Most families share `KemImpl/Keccak.lean`, so this means
   a new program, new constant-time theorems for every program that uses it, new proofs that
   it computes Keccak-f and the sponge (`KemImpl/Correct/`), and `check-keccak`'s vectors again.
4. A cheaper compaction. It is what the recipient-key property costs, so a replacement
   must keep the work and the memory accesses independent of `ρ`. Fewer squeezed blocks would
   shorten every round but make the rare branch, which publishes one bit, more likely. Packing
   two slots into a word would halve the loads and stores but complicate the moves. Any such
   change is a change to SampleNTT, its correctness checks and proof (`genMatrixOK`), and its
   constant-time and recipient-key theorems.
5. X25519 with fewer limbs. Ten limbs in radix 2^25.5 (ref10's representation) fit 64-bit
   words and need 100 products per multiplication. A 64 × 64 → 128-bit product in the
   language would allow 5 limbs of 51 bits and 25 products. Either needs new field arithmetic
   and its proofs (`KemImpl/X25519/MulProof.lean`, `SqProof.lean`, and `run_x25519` in
   `KemImpl/Correct/`). The wide product would also need a new operation, with its semantics,
   its leakage, both printers and its case in `ct_sound`.
6. Vector instructions. The language has 64-bit scalar words only, so this needs vector
   types in the language, the checker, the printers and the soundness proof. It is most of the
   gap to libcrux that the first five would leave.

## Trying a change

`scripts/optimize.py` takes an uncommitted change to the printer, runs every check above on it,
and counts its instructions against HEAD's:

```bash
python3 spec/kem/rust/scripts/optimize.py <lake> <vector root>
```

Before running anything it sets aside a change to any file other than `CT/EmitRust.lean` and
`KemCheck/EmitRust.lean`. Frozen are the programs and their policies, the statements check, the
specifications, the vectors, the tests and their data, the barrier, the API, `Cargo.toml`,
`check.py`, the driver itself and the counted program `examples/score.rs`. Then it runs
`lake build`, `emit-rust`, `check.py --no-records` (never `--write`), `cargo test --release`
with the vectors and 1,000 rounds per KEM against libcrux, and memcheck with both controls, and
counts the nine operations under callgrind, the base from a copy of HEAD's crate. It keeps the
change if every step passes and the geometric mean of the nine counts falls by 0.5 percent or
more with none rising by more than 2 percent. Otherwise it stashes it (`git stash list`). Each
run adds a line to `target/optimize/log.jsonl`. It does not commit and does not re-run the
records: both are the operator's steps.

The Lean programs stay frozen for now. A change there could also make a parameter array public
in a policy, or add a `declassify`, and the pinned statements show neither, so the driver needs a
check for both first.
