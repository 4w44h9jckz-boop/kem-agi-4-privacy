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

It is 10 to 18 times slower than libcrux (`bench/results/2026-12-11-kem-ct-rust-4.json`). The wallet's tests
compare it with SymCrypt's ML-KEM-1024 and with Jazzline's and libcrux-kem's X-Wing, and
`wallet/src/bin/kemdiff.rs` with Go, BoringSSL and noble-post-quantum.

## Without the barriers

`--features plain` adds `kem_ct::plain`: the same API on the same generated programs, with the
value barrier `vb()` the identity. `build.rs` writes the copy from `src/gen/` and changes only
the import of the barrier and the three inner attributes, which it blanks (`src/plain_gen.rs`
puts them on the module), so a line in a report is a line of `src/gen/`. It is there to compare
with. Do not use it with keys.

`record.py` checks it three ways (`bench/results/2026-12-11-kem-ct-rust-4.json`, rustc 1.97.0,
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
  | ML-KEM-768 keygen | 307.7 | 146.8 | 25.5 | 2.10 | 5.8 |
  | ML-KEM-768 encaps | 324.9 | 158.7 | 23.4 | 2.05 | 6.8 |
  | ML-KEM-768 decaps | 358.7 | 171.8 | 24.8 | 2.09 | 6.9 |
  | ML-KEM-1024 keygen | 521.9 | 251.4 | 34.0 | 2.08 | 7.4 |
  | ML-KEM-1024 encaps | 565.7 | 273.8 | 32.4 | 2.07 | 8.5 |
  | ML-KEM-1024 decaps | 583.6 | 288.2 | 35.1 | 2.02 | 8.2 |
  | X-Wing keygen | 670.9 | 465.0 | 63.9 | 1.44 | 7.3 |
  | X-Wing encaps | 1005.6 | 823.2 | 99.3 | 1.22 | 8.3 |
  | X-Wing decaps | 1329.2 | 980.1 | 128.3 | 1.36 | 7.6 |

  The barriers double ML-KEM's time and add between a fifth and a half to X-Wing's. Without them the
  crate is still 6 to 9 times slower than libcrux, so most of the gap to libcrux is not the
  barriers.
