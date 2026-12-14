# kem-ct: ML-KEM and X-Wing printed from the Lean programs

ML-KEM-768 and ML-KEM-1024 (FIPS 203) and X-Wing (draft-connolly-cfrg-xwing-kem-06), as Rust
that `lake exe emit-rust` (`CT/EmitRust.lean`) prints from the constant-time programs in
`spec/kem/KemImpl`. The wallet's suites `0x01` and `0x03` run it (`wallet/src/suites/`).

Nobody outside this repository has reviewed it. Do not use it with real keys before someone has.

- `src/gen/` is generated: one Rust function per program, statement for statement. Every value is
  a `u64` with wrapping arithmetic, every read and every computed value goes through a value
  barrier, and every index is bounds-checked. `spec/kem/check.py` fails if these files are not
  what the printer prints from the current programs (`python3 check.py --write` regenerates them).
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

Not proved:
- that the programs compute ML-KEM and X-Wing. `check-mlkem` and `check-xwing` run them against
  the Lean specifications on the vectors, and this crate's tests run the Rust against them
- that the printer is correct and that rustc keeps the trace. The barrier stops the compiler from
  using what it can infer about a value, such as that a mask is 0 or all ones. On x86-64 and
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

`mlkem768` and `mlkem1024`: `keygen_derand(d, z)`, `check_encapsulation_key`,
`check_decapsulation_key`, `encaps_derand(ek, m)` (checks `ek` first), `decaps(dk, c)` (checks the
lengths and `dk`'s hash first; a ciphertext that does not re-encrypt gives the implicit-rejection
key). `xwing`: `public_key(seed)`, `check_encapsulation_key` (FIPS 203's modulus check on the
ML-KEM part, which draft-06 section 4 requires), `encaps_derand(pk, eseed)` (checks `pk` first),
`decaps(seed, ct)`. X-Wing's checks stop there, as draft-06's do: a low-order X25519 key or
ciphertext is not refused, and the wallet's suite refuses both around the crate.

The randomness is an argument; the caller draws it from a cryptographic generator.

## Tests

`record.py` runs them all and writes `bench/results/<date>-kem-ct-rust.json`:

```bash
python3 spec/kem/rust/record.py <vector root>
```

- `cargo test --release`: the printed functions against the Lean interpreter's outputs on 22
  cases (`tests/data/interpreter.txt`), the sampler's rare branch, and with `KEM_VECTORS` set,
  liboqs 0.16.0's vectors, NIST's ACVP keyGen and encapDecap sets (key checks included) and
  draft-06's X-Wing vectors (`tests/vectors.rs`). `tests/differential.rs` runs `KEM_DIFF_N`
  random rounds per KEM against libcrux-ml-kem 0.0.12 and libcrux-kem 0.0.11, tampered
  ciphertexts and bad keys included
- `examples/memcheck.rs` under valgrind's memcheck, with the secret inputs and the receiver's
  public key marked undefined: memcheck must report nothing, and must report each of two
  controls, a secret index and a secret branch
- the same tests built for wasm32-wasip1 and run in Node's WASI (`scripts/wasi-run.mjs`)
- `examples/speed.rs`, against libcrux
- with `--features plain`, the same programs without value barriers: the same bytes, memcheck's
  reports, and the speed (next section)

It is 10 to 18 times slower than libcrux (`bench/results/2026-12-11-kem-ct-rust-5.json`). The wallet's tests
compare it with SymCrypt's ML-KEM-1024 and with Jazzline's and libcrux-kem's X-Wing, and
`wallet/src/bin/kemdiff.rs` with Go, BoringSSL and noble-post-quantum.

## Without the barriers

`--features plain` adds `kem_ct::plain`: the same API on the same generated programs, with the
value barrier `vb()` the identity. `build.rs` writes the copy from `src/gen/` and changes only
the import of the barrier and the three inner attributes, which it blanks (`src/plain_gen.rs`
puts them on the module), so a line in a report is a line of `src/gen/`. It is there to compare
with. Do not use it with keys.

`record.py` checks it three ways (`bench/results/2026-12-11-kem-ct-rust-5.json`, rustc 1.97.0,
x86-64):

- **Output.** `tests/plain.rs` runs 1,000 random rounds per KEM and gets the same bytes from both
  builds: key generation, encapsulation, decapsulation of the ciphertext and of a changed one,
  an encapsulation key with a coefficient out of range and a decapsulation key with a wrong hash.
- **Memcheck.** The default build gives no report. Without the barriers there are 28 contexts,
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
  elsewhere, and that is why the default build puts the barrier on every value.
- **Speed.** Medians in µs on the inputs of `examples/speed.rs`:

  | | default | no barriers | libcrux | default / no barriers | no barriers / libcrux |
  |---|---:|---:|---:|---:|---:|
  | ML-KEM-768 keygen | 306.3 | 150.4 | 25.7 | 2.04 | 5.9 |
  | ML-KEM-768 encaps | 329.6 | 155.2 | 23.9 | 2.12 | 6.5 |
  | ML-KEM-768 decaps | 349.1 | 169.6 | 24.7 | 2.06 | 6.9 |
  | ML-KEM-1024 keygen | 522.1 | 250.8 | 34.2 | 2.08 | 7.3 |
  | ML-KEM-1024 encaps | 560.0 | 267.6 | 31.3 | 2.09 | 8.5 |
  | ML-KEM-1024 decaps | 581.3 | 287.3 | 34.0 | 2.02 | 8.5 |
  | X-Wing keygen | 668.2 | 469.3 | 64.6 | 1.42 | 7.3 |
  | X-Wing encaps | 1002.8 | 812.4 | 99.6 | 1.23 | 8.2 |
  | X-Wing decaps | 1344.0 | 1073.4 | 134.0 | 1.25 | 8.0 |

  The barriers double ML-KEM's time and add between a fifth and two fifths to X-Wing's. Without them the
  crate is still 6 to 9 times slower than libcrux, so most of the gap to libcrux is not the
  barriers.

## Where the time goes

`scripts/profile.py` runs `examples/profile.rs` under valgrind's callgrind and counts the
instructions of each operation, on the inputs of `examples/speed.rs`, for the default build,
the build without barriers and libcrux. For kem-ct it also splits the count by section of the
Lean program, from the generated line each instruction was inlined into
(`bench/results/2026-12-11-kem-ct-profile.json`, commit `66d5185`):

```bash
python3 spec/kem/rust/scripts/profile.py
```

Instruction counts do not depend on the machine's load, but they are not times. Millions of
instructions per call:

| | default | no barriers | libcrux | default / no barriers | no barriers / libcrux |
|---|---:|---:|---:|---:|---:|
| ML-KEM-768 keygen | 5.42 | 2.51 | 0.21 | 2.16 | 12.1 |
| ML-KEM-768 encaps | 5.74 | 2.59 | 0.21 | 2.22 | 12.3 |
| ML-KEM-768 decaps | 6.24 | 2.82 | 0.22 | 2.21 | 12.6 |
| ML-KEM-1024 keygen | 9.27 | 4.20 | 0.29 | 2.21 | 14.6 |
| ML-KEM-1024 encaps | 9.71 | 4.35 | 0.31 | 2.23 | 14.2 |
| ML-KEM-1024 decaps | 10.37 | 4.67 | 0.33 | 2.22 | 14.1 |
| X-Wing keygen | 8.45 | 4.89 | 0.74 | 1.73 | 6.6 |
| X-Wing encaps | 11.87 | 7.51 | 1.27 | 1.58 | 5.9 |
| X-Wing decaps | 17.50 | 10.25 | 1.50 | 1.71 | 6.8 |

For ML-KEM the barriers cost about as much in instructions as in time (2.16 to 2.23, against
2.02 to 2.12 in the table above); for X-Wing they cost more in instructions (1.58 to 1.73)
than in time (1.23 to 1.42). Against libcrux, ML-KEM's instruction ratio is 1.7 to 2.1 times
its time ratio: libcrux ran its AVX2 code (`generate_keypair_avx2` is among the functions
callgrind saw), which works on vectors of 16 coefficients and computes four Keccak states at
once. For X-Wing the instruction ratio is below the time ratio (5.9 to 6.8, against 7.3 to
8.2). X-Wing's decapsulation key is the 32-byte seed, so its decapsulation includes a key
generation, in both crates (libcrux-kem 0.0.11 calls `expand_decap_key` in `decapsulate`).

By section, in millions of instructions per encapsulation:

| | ML-KEM-768 default | no barriers | X-Wing default | no barriers |
|---|---:|---:|---:|---:|
| X25519 (two calls) | | | 6.01 | 4.93 |
| `Â`: SHAKE128 | 2.33 | 0.38 | 2.33 | 0.39 |
| `Â`: compaction of the accepted candidates | 1.87 | 1.31 | 1.92 | 1.31 |
| `Â`: candidates from the SHAKE128 output | 0.21 | 0.10 | 0.21 | 0.10 |
| NTT and inverse NTT | 0.36 | 0.17 | 0.37 | 0.17 |
| G, H and J (SHA3-512, SHA3-256, SHAKE256) | 0.26 | 0.13 | 0.25 | 0.13 |
| generated code with no line number | 0.24 | 0.27 | 0.27 | 0.24 |
| the rest: products, noise, encoding, the key check, the C library | 0.47 | 0.22 | 0.50 | 0.24 |
| total | 5.74 | 2.59 | 11.87 | 7.51 |

Four things account for most of it.

- **SampleNTT's compaction.** Without barriers it is half of ML-KEM's instructions (48 to 55
  percent across the six operations). It is there so that the work and the memory accesses of
  sampling `Â` do not depend on `ρ`, which is part of the receiver's key
  (`KemImpl/MLKEM/Sample.lean`, `KemImpl/RecipientKey.lean`). Each entry of `Â` squeezes 5
  SHAKE128 blocks (560 candidates) and runs 10 rounds over all 560 slots: 50,400 slot updates
  for the 9 entries of ML-KEM-768, about 26 instructions each without barriers. libcrux-ml-kem
  0.0.12 follows FIPS 203's loop instead (`src/sampling.rs`): it squeezes 3 blocks, then one
  more at a time while an entry has fewer than 256 coefficients, and writes each batch of
  accepted values at the count so far. Its work and its memory accesses depend on `ρ`, which is
  harmless when the encapsulation key is public.
- **Barriers on public values.** The default build puts a barrier on every value, including the
  loop counters and the indices computed from them. SHAKE128 takes 5.9 to 6.2 times the
  instructions it takes without barriers, against 1.4 to 1.5 for the compaction and 1.2 to 1.3
  for X25519. Keccak's loops and its indices into the state (`x + 5y`, `(x + 4) mod 5`) are
  all public. In ML-KEM-768's encapsulation, the array accesses and their bounds checks go from
  0.28 to 0.98 million instructions. The machine code has not been examined to see which
  optimizations the barriers block.
- **X25519.** A field element is 16 limbs of 16 bits (TweetNaCl's representation,
  `KemImpl/X25519/Field.lean`), so a multiplication is 256 word products. One X25519 call is
  2.4 to 2.6 million instructions without barriers. libcrux-kem's whole X-Wing encapsulation,
  two X25519 calls and ML-KEM-768 included, is 1.27 million.
- **Scalar code on heap arrays.** Every array is a `Vec<u64>`, every access is bounds-checked
  and every loop steps a `u64` range. Without barriers the loop counters (`core::iter::range`)
  are 10 to 13 percent of ML-KEM's instructions and the array accesses 10 to 14 percent.

Ways to make it faster, roughly from the cheapest change to the most expensive:

1. **Barriers only on values that can be secret.** `check` rejects every flow from a secret
   into a variable the policy lists as public, except through `declassify`, whose values the
   program publishes anyway (`CT/Check.lean`). So an expression over public variables is
   public wherever it occurs. The printer could leave those expressions without a barrier,
   taking the policy of the program's strictest theorem (for encapsulation, the one with the
   receiver's key secret). This is aimed at SHAKE128's sixfold growth, whose loop
   counters and indices are all public; how much it recovers has not been measured. Only the
   printer changes. The risk is a printer bug that drops the barrier from a secret value;
   memcheck would catch it only if the compiler then branched on that value or used it as an
   address.
2. **Fixed-size arrays and constant loop bounds** in the printed Rust, so that rustc can drop
   the bounds checks it can prove unnecessary. Only the printer changes. The Lean programs and
   their theorems stay as they are, and rustc keeps every check it cannot remove.
3. **Keccak on 25 scalar variables** instead of an array, as X25519 keeps its limbs. This
   targets SHAKE128 and G, H and J. Most families share `KemImpl/Keccak.lean`, so this means
   a new program, new constant-time theorems for every program that uses it, and
   `check-keccak`'s vectors again.
4. **A cheaper compaction.** It is what the recipient-key property costs, so a replacement
   must keep the work and the memory accesses independent of `ρ`. Fewer squeezed blocks would
   shorten every round but make the rare branch, which publishes one bit, more likely. Packing
   two slots into a word would halve the loads and stores but complicate the moves. Any such
   change is a change to SampleNTT, its correctness checks and its constant-time and
   recipient-key theorems.
5. **X25519 with fewer limbs.** Ten limbs in radix 2^25.5 (ref10's representation) fit 64-bit
   words and need 100 products per multiplication. A 64 × 64 → 128-bit product in the
   language would allow 5 limbs of 51 bits and 25 products. Either needs new field arithmetic
   and its proofs (`KemImpl/X25519/MulProof.lean`, `SqProof.lean`). The wide product would also
   need a new operation, with its semantics, its leakage, both printers and its case in
   `ct_sound`.
6. **Vector instructions.** The language has 64-bit scalar words only, so this needs vector
   types in the language, the checker, the printers and the soundness proof. It is most of the
   gap to libcrux that the first five would leave.
