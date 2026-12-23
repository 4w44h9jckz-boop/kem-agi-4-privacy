# kem-ct: ML-KEM and X-Wing printed from the Lean programs

ML-KEM-512, ML-KEM-768 and ML-KEM-1024 (FIPS 203) and X-Wing (draft-connolly-cfrg-xwing-kem-06),
as Rust that `lake exe emit-rust` (`CT/EmitRust.lean`) prints from the constant-time programs in
`spec/kem/KemImpl`. The wallet's suites `0x01` and `0x03` run it (`wallet/src/suites/`).

Lean proves that the programs' traces depend only on their public inputs and on the values they
publish on purpose, and that the programs return what the Lean specifications return on every
input where each matrix entry samples within 1,029 SHAKE128 blocks ("What is proved, and of
what"). The Rust itself is tested: `python3 spec/kem/rust/record.py <vector root>` runs the
tests ("Tests") and writes a record; the latest is `bench/results/2026-12-23-kem-ct-rust.json`,
at `12df313`, and it covers ML-KEM-512 and the prepared keys ("Prepared keys").

Nobody outside this repository has reviewed it. Do not use it with real keys before someone has.

- `src/gen/` is generated: one Rust function per program, statement for statement. Every value is
  a `u64` with wrapping arithmetic, every operation on a secret value and every load from a
  secret array goes through a value barrier ("Where the barriers go"), and every index is
  bounds-checked. `spec/kem/check.py` fails if these files are not what the printer prints from
  the current programs (`python3 check.py --write` regenerates them).
- `src/ct.rs` and `src/lib.rs` are written by hand: the value barrier, the index conversion,
  division as Lean defines it, the overwriting of buffers, the guard that sets the processor
  modes ("Processor modes"), and the API (byte conversion, length checks, FIPS 203's key checks).

## What is proved, and of what

Lean proves these of the programs, in the constant-time language of `CT/`, not of the Rust:
- each program's trace (its branches, the indices it reads and writes, its loop bounds, the
  operands of division) depends only on its public inputs and on the values it publishes on
  purpose (`ct_sound`, `CT/Check.lean`; the theorems are listed in `Checks/Statements.lean`)
- ML-KEM's matrix sampler publishes, per entry, whether five SHAKE128 blocks gave fewer than 256
  coefficients, and more only if they did. That happens with probability 2^-261.24 per entry,
  below 2^-257 for some entry of a key (`KemImpl/MLKEM/Sample.lean`, `analysis/bounds.py`)
- encapsulation's trace is the same for any two receivers' public keys, unless that bit is set
  for one of them, and so are the traces of FIPS 203's key check that `encaps_derand` runs first
  and of `prepare_ek`, and the trace of `encaps_prepared_derand` is the same for any two prepared
  keys (`KemImpl/RecipientKey.lean`), so a sender's timing does not say whom it pays
- the programs compute ML-KEM and X-Wing: they return what the Lean specifications return, on
  every input where each entry of the matrix samples within 1,029 SHAKE128 blocks (`mlkem_refines`,
  `xwing_refines`, `KemImpl/Correct/Main.lean`; `README.md`, "Functional correctness")
- the key checks (`ekCheckProg`, `dkCheckProg`) compute FIPS 203's checks of Sections 7.2 and 7.3
  on every key of the right length (`mlkem_ekCheck`, `mlkem_dkCheck`, `mlkem_inputChecks`,
  `KemImpl/Correct/MLKEMChecks.lean`)

Not proved:
- that the Rust computes ML-KEM and X-Wing. That follows from the Lean result only if the
  printer keeps the programs' meaning; this crate's tests run the Rust against the Lean
  interpreter and the vectors
- that the printer is correct and that rustc keeps the trace. The barrier stops the compiler from
  using what it can infer about a secret value, such as that a mask is 0 or all ones. On x86-64 and
  AArch64 it is an empty `asm` statement; elsewhere, WebAssembly included, it is
  `core::hint::black_box`, which Rust documents as best effort, and a WebAssembly engine compiles
  the code again
- anything about variable-time instructions, speculation, power or caches (`spec/kem/README.md`,
  "What the model does not cover"). "Processor modes" says which modes the crate sets for the
  timing of instructions, and what they leave out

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
`prepare(seed)` and `decaps_prepared(&key, ct)`, and for a caller that decapsulates the
ML-KEM-768 part with other code, `PreparedKey::with_mlkem768_dk` and `combine_prepared(&key, ct,
ss_m)` ("Prepared keys"). X-Wing's checks stop there, as draft-06's do: a low-order X25519 key or
ciphertext is not refused, and the wallet's suite refuses both around the crate. Each of the four
modules also has `prepare_ek` and `encaps_prepared_derand(&key, m)` for a sender that pays one
recipient more than once ("Prepared keys").

The randomness is an argument; the caller draws it from a cryptographic generator.

## Processor modes

The theorems are about branches and addresses. That a program's time does not depend on its
secrets also needs each instruction to take the same time whatever its operands, and Intel and
Arm promise that only for listed instructions, under modes that are off by default. Every function
of the API (each function of `mlkem512`, `mlkem768`, `mlkem1024` and `xwing`, in the default build
and in `kem_ct::plain`) takes a guard, `ct::Modes` in `src/ct.rs`, as its first step and drops it
as its last, on every path out, so the call runs under the crate's modes and returns with the
caller's.

- x86-64. MXCSR holds 0x1fbf during the call. Intel's guidance on MXCSR Configuration Dependent
  Timing says that on the processors it lists, from Skylake on among Intel's Core processors, some
  vector instructions "may have subtle data-dependent timing due to MXCSR configuration", by at
  most one cycle. Most of them are integer multiplications (`pmuludq`, `pmulld`, `pmaddwd`,
  `vpmullq` and others). The guidance loads 0x1fbf with `ldmxcsr`, fenced with `lfence`, and
  restores the saved value after a second `lfence`. The guard does the same: `stmxcsr` saves the
  caller's value, and if it is not 0x1fbf, `ldmxcsr` and `lfence` set it, and `lfence` and
  `ldmxcsr` put the caller's value back at the end. 0x1fbf is the default value 0x1f80 with the six
  exception flags set, so rounding, exception masks and the handling of denormals stay as rustc
  assumes them. The guard runs on every x86-64 processor and does not read CPUID's MCDT_NO bit.
  rustc 1.97 emits no vector multiplication in this crate's code for the default x86-64 target,
  for x86-64-v3 or for x86-64-v4 (checked with objdump on the release builds, not in a record), so
  the guard is there for what another compiler or other flags may emit. Note 000003 of
  anthropics/crypto-notes leaves the six flags set after its calls, since a write to MXCSR is slow
  on Intel's cores (its measurement, not re-run here); this crate restores the whole value, flags
  included, and writes the register only when the caller's value differs from 0x1fbf.
- AArch64. PSTATE.DIT is set during the call where the processor has FEAT_DIT. Arm's list of
  instructions whose time does not depend on their data holds under DIT, and Arm makes no
  statement without it. If the caller had DIT clear, the guard sets it, waits at `dsb nsh; isb`
  (the barrier note 000004 uses), and clears it at the end; if the caller had it set, the guard
  changes nothing. The guard learns of FEAT_DIT from the standard library
  (`is_aarch64_feature_detected!("dit")`), which reads the kernel's HWCAP_DIT on Linux and Android
  and a sysctl on Apple's systems, and on Windows reports no DIT. Where the feature is not
  reported the guard does nothing, since the register does not exist there and reading it traps,
  and the call runs without the mode. Note 000004 reports that Neoverse N1 lacks DIT.
- On other targets, WebAssembly among them, the guard does nothing.

Arm's page on the DIT register could not be fetched for this work (developer.arm.com sends to a
page that renders in JavaScript, and its machine-readable files answer 403). So the register's
encoding (op0 3, op1 3, CRn 4, CRm 2, op2 5, with DIT in bit 24) is taken from note 000015, which
proves its decoding of `mrs` and `msr` of DIT against Sail's model of the Arm architecture. LLVM's
assembler gives the same encoding for `mrs x0, dit`, and qemu-aarch64 runs it as DIT. The barrier
after the write is taken from notes 000003 and 000004 and was not checked against Arm's text.

What is tested:
- `tests/modes.rs` calls every function of the API, on the path that accepts and on each path
  that refuses an input, with the caller's mode set beforehand to each of several values, and
  checks the mode after the call. On x86-64 the values are the default, 0x1fbf, two values with
  an exception flag set, rounding toward zero, and flush-to-zero with denormals-are-zero. On
  AArch64 they are DIT clear and DIT set.
- `src/tests.rs` checks that the guard holds the crate's mode while it lives, that a guard
  inside it changes nothing, that dropping it restores each caller value, and that each call to
  the API takes one guard.
- Both ran natively on x86-64, and on AArch64 under qemu-aarch64 8.2.2 in user mode, built for
  aarch64-unknown-linux-musl: with `-cpu max` and `-cpu neoverse-v1`, where the library reports
  FEAT_DIT, and with `-cpu neoverse-n1`, `cortex-a72` and `cortex-a53`, where it does not and the
  calls run without trapping (`bench/results/2026-12-23-kem-ct-rust.json`). Removing the restore
  at the end of the guard makes `tests/modes.rs` fail on both. qemu says nothing about timing, and
  no AArch64 hardware ran the tests.
- Memcheck gives no report on the default build with the guard, and reports both controls.

What the modes do not cover:
- DOITM. Intel's guidance on data operand independent timing says that from Ice Lake on (and
  Gracemont among its Atom cores) its list of instructions with data-independent timing holds
  only when DOITM, bit 0 of the model-specific register IA32_UARCH_MISC_CTL, is set. Writing a
  model-specific register (`wrmsr`) takes privilege level 0, so DOITM is the operating system's to
  set. The crate neither sets nor reads it.
- Data-dependent prefetchers. Note 000003 found, with a probe run under macOS (its
  `bench/dmp`, not re-run here), that on Apple M2 the data memory-dependent prefetcher described
  by GoFetch acts on the message that ML-KEM-768 decapsulation decrypts, with DIT set, and that DIT
  stops it on M4; the note also says DIT stops it on M3 and not on M1. The sender chooses the
  message, and when a ciphertext is changed, whether those bytes come out intact depends on the
  private key, which is what GoFetch's attack on Kyber uses. This crate holds the message one byte
  per word, but G (SHA3-512) absorbs it into the Keccak state as 64-bit lanes, eight bytes of
  the message to a lane, which rustc keeps in registers or spills to the stack, so we take the
  finding to apply here too. It has not been tested on this crate, and no Apple hardware was used
  for this work.
- Speculation, such as a load that passes an earlier store, which notes 000003 and 000004 leave
  to the application (SSBD on Linux).
- Power and frequency. The modes do not hide power consumption, which frequency scaling can turn
  into time (Hertzbleed).
- Other threads and cores. The modes belong to the calling thread, for the length of the call.
  Code outside the call, such as the caller's handling of keys and shared secrets, and any other
  thread or process that holds the same secrets, runs under its own modes.

## The caller's rules

Notes 000003 and 000004 of anthropics/crypto-notes (at `a9d52cd`) state rules for the callers
of their code. These are the ones that apply here, as this crate's code checks its inputs.
`tests/caller.rs` tests each claim marked tested.

Stored decapsulation keys must be authenticated, and the check must pass before a key is used.
The premise is someone who can change the stored bytes of a key and learns, for each change,
whether the receiver gets the same shared secret as before from a ciphertext they made (for a
wallet, whether it still finds a payment they sent), or for ML-KEM whether `prepare` accepts the
key. Note 000004 recovers a FrodoKEM secret matrix in this setting by two methods. For this crate:
- Whether an ML-KEM key loads says nothing about its secret. FIPS 203's hash check reads `ek` and
  `H(ek)` and nothing else. Lean proves of `dkCheckProg` that its result is 1 if
  `H(dk[384k : 768k + 32]) = dk[768k + 32 : 768k + 64]` and 0 otherwise (`mlkem_dkCheck`,
  `KemImpl/Correct/MLKEMChecks.lean`), and the tests flip each bit of a key of each parameter set:
  every change to `ŝ` or `z` is accepted by `check_decapsulation_key`, and every change to `ek` or
  `H(ek)` is refused. Note 000004's first method reads a FrodoKEM entry off a range check, and
  there is no such check here: ByteDecode_12 takes each coefficient of `ŝ` modulo `q`.
- Note 000004's second method, overwriting part of the key and seeing whether a valid ciphertext
  still gives the same shared secret, carries over. A change to `ŝ` that is not a multiple of `q`
  moves every coefficient of the decrypted value, so the message decrypts wrong, the re-encryption
  check fails, and decapsulation returns the implicit-rejection key (argued from FIPS 203,
  Algorithms 15 and 18). Someone who can write chosen bits clears one bit at a time and reads it
  off one decapsulation. Tested: this recovers the whole `ŝ` of a key of each parameter set, and
  the whole seed of an X-Wing key, whose every bit enters the keys that decapsulation derives.
- Flipping bits, as an unauthenticated stream cipher allows, still leaks from an expanded ML-KEM
  key. A mask `m` on the 12 bits of a coefficient `v` of `ŝ` leaves the decoded key the same when
  `v ^ m = v + q`, which is possible only for `v` below `4096 - q`, and changes it otherwise, so
  whether the shared secret stays the same depends on `ŝ`. For the programs the first case
  follows from `mlkem_refines`, as the specification's ByteDecode_12 decodes `v` and `v + q` to the
  same coefficient; the second is the argument of the item above. Tested: with the mask `q` on
  each coefficient of a key of each parameter set, the shared secret stays the same where
  `v ^ q = v + q` and changes everywhere else. What these answers give towards `ŝ` has not been
  worked out here. On X-Wing's seed no single-bit flip keeps the shared secret (tested), as a
  changed seed gives other keys.

So FIPS 203's hash check protects `ek` and `H(ek)` and nothing more. A stored key, or the seed it
comes from, needs integrity protection under a key the attacker cannot change, such as an AEAD,
checked before the key is used. A key that can be derived again from its seed has a second check:
X-Wing's decapsulation key is the seed, and `public_key(seed)` differs from the receiver's public
key after any change of one bit of the seed (tested), so comparing it with an authentic copy of
the public key, such as the receiver's registry entry, detects a changed seed. ML-KEM's `ek`
changes with any one-bit change of `d` and with no change of `z` (tested), and `z` enters only the
implicit-rejection key. An expanded ML-KEM key has no such check. A `PreparedKey` has no encoding,
so it is not stored.

A public key is checked for its length and FIPS 203's modulus check, and for nothing else.
- ML-KEM: `check_encapsulation_key` checks that each coefficient of `t̂` is below `q`, and
  `encaps_derand` runs it. A key whose `t̂` is zero passes, and the second part of a ciphertext to
  it carries the message in the clear, so anyone who reads the ciphertext gets the message and,
  by encapsulating it again, the shared secret (tested for each parameter set).
- X-Wing: `check_encapsulation_key` checks the length and the ML-KEM-768 part; draft-06 sets no
  check on the X25519 part. A key with `t̂` zero and the X25519 key 0, a point of low order, passes,
  and anyone computes the shared secret from the ciphertext and the public key (tested). With only
  one part degenerate, the other part's secret still enters the combiner (argued, not tested).
  The wallet's suite refuses low-order X25519 keys around the crate ("API").

The checks do not find a degenerate key. Since anyone can read what is sent to one, a sender
should take public keys only from a source it authenticates, so that no one else can put such a
key in the receiver's place. The shared secret names no party, so keys derived from it should also
bind the identities, the public key and the transcript, as note 000004 says. The wallet's
`kem::Bound` hashes it with the suite id, the receiver's public key (by digest) and the
ciphertext (`wallet/README.md`).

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
threads. Each call reads the key's buffers in place. The printer prints a parameter array that
the program never writes as `&[u64]`, so the printed `decaps_prepared` takes the key's arrays as
shared slices and rustc checks that it does not write them.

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

Lean also proves that no store of the prepared decapsulation writes an array of the prepared key
(`mlkem512_decaps_prepared_keeps`, `mlkem768_decaps_prepared_keeps`,
`mlkem1024_decaps_prepared_keeps` and `xwing_decaps_prepared_keeps`,
`KemImpl/Correct/PreparedScan.lean`, by evaluating the write set `Stmt.wa`). From it, Lean proves
that decapsulating a list of ciphertexts in turn with one prepared key returns, for each, the
specification's shared secret on the domain above (`mlkem_scan_prepared_refines`,
`xwing_scan_prepared_refines`). In those theorems each call starts from the key's arrays as the
call before left them, with every other array empty and every variable 0, as the crate's calls
start with fresh temporaries. The printer and the Rust are tested, as for the other functions. The interpreter cases include `prepare` and
`decaps_prepared` for each KEM, every decapsulation of the vector tests and of the
rounds against libcrux also runs on a prepared key (random and changed ciphertexts and wrong
lengths included; for X-Wing against the crate's `decaps`, which the round compares with
libcrux-kem), and memcheck runs `prepare` on an undefined key and `decaps_prepared` with every
byte of the prepared key undefined, `ek` and `Â` included.

An X-Wing receiver may decapsulate the ML-KEM-768 part with other code, as the wallet's fastpq
backend does (`wallet/README.md`). `PreparedKey::with_mlkem768_dk(f)` gives `f` the key's
ML-KEM-768 decapsulation key, in FIPS 203's encoding, in a buffer that is overwritten when `f`
returns; a copy that `f` makes is the caller's to overwrite. `combine_prepared(&key, ct, ss_m)`
takes the ML-KEM-768 shared secret `ss_m` of the ciphertext's first 1,088 bytes, runs X25519 on
the last 32 with the key's X25519 secret, and returns draft-06's combiner of the two. Its Lean
program is `KemImpl.XWing.combineProg` (`KemImpl/XWingCombine.lean`), and `xwing_combine_ct`
proves it constant time with the ciphertext public and `ss_m` and the key's X25519 keys secret.
That `combine_prepared` with the right `ss_m` returns what `decaps_prepared` returns is not
proved; the interpreter cases include it on a ciphertext and a changed one, `tests/vectors.rs`
checks it on draft-06's vectors with the crate's ML-KEM-768, and `tests/differential.rs` on
every round with libcrux-ml-kem's, where it also checks that `with_mlkem768_dk` gives the key
libcrux-kem expands from the seed. memcheck runs it with the key and `ss_m` undefined.

Instructions per call, in millions (`bench/results/2026-12-23-kem-ct-profile.json`, commit
`e49eff1`, callgrind as in "Where the time goes"):

| | `decaps` | `prepare` | `decaps_prepared` | `decaps_prepared` / `decaps` | without barriers | libcrux `decaps` |
|---|---:|---:|---:|---:|---:|---:|
| ML-KEM-512 | 1.38 | 0.84 | 0.54 | 0.39 | 0.36 | 0.16 |
| ML-KEM-768 | 2.56 | 1.83 | 0.72 | 0.28 | 0.26 | 0.22 |
| ML-KEM-1024 | 4.13 | 3.18 | 0.94 | 0.23 | 0.21 | 0.33 |
| X-Wing | 5.89 | 4.53 | 1.37 | 0.23 | 0.22 | 1.50 |

The "without barriers" column is the same ratio for the build without barriers. For one
ciphertext, `prepare` and `decaps_prepared` together take 0.997 to 1.003 times the instructions
of `decaps`, so a prepared key saves from the second ciphertext on. What is left of ML-KEM-768's
decapsulation is mostly the NTTs (0.30 million) and G, H and J (0.17 million). X-Wing's adds its
X25519 call (0.62 million) to these. At `8ac068f` (`2026-12-22-kem-ct-profile-3.json`) each call
still copied the key's buffers (PLAN 16.11 removed the copy), and the copies showed in the C
library (copies and allocation), which ran 107,186 instructions of ML-KEM-768's `decaps_prepared`
against 83,136 of `decaps`; at `e49eff1` it runs 58,298 against 82,949. `decaps_prepared` still
takes 3.2 times the instructions of libcrux's `decaps` for ML-KEM-768. For X-Wing it takes 0.9
times, as it skips the key generation that libcrux-kem's `decaps` includes ("Where the time
goes"). A scan can also use several cores ("A scan on several cores").

### The sender's prepared key

A sender who pays one recipient more than once, such as repeat payments to one meta-address, can
sample that recipient's `Â` once. `prepare_ek` returns a `PreparedEk`, and
`encaps_prepared_derand(&key, m)` returns what `encaps_derand` returns for that key and
randomness.

- ML-KEM: `prepare_ek(ek)` runs `check_encapsulation_key`, then samples `Â` in NTT form from the
  `ρ` in `ek` with the receiver's preparation (the Lean program is the same). The prepared key
  holds `ek` and `Â`. `encaps_prepared_derand` runs encapsulation's steps with `Â` read from the
  key; it still hashes `ek` on every call.
- X-Wing: `prepare_ek(pk)` runs `check_encapsulation_key` and samples ML-KEM-768's `Â` from the
  `ρ` in `pk`. The prepared key holds `pk` and `Â`. `encaps_prepared_derand(&key, eseed)` runs
  X25519 as `encaps_derand` does.

A `PreparedEk` has no encoding and is not `Clone`, and its buffers are overwritten when it is
dropped, since they say whom the sender pays. `encaps_prepared_derand` takes it by shared
reference and reads its buffers in place; the printed function takes them as shared slices.

FIPS 203's modulus check on the encapsulation key runs once per key, in `prepare_ek`;
`encaps_prepared_derand` does not repeat it. Section 7.2 allows this: "ML-KEM.Encaps shall not be
run with an encapsulation key that has not been checked as above. However, checking of the
encapsulation key need not be performed by the encapsulating party, nor with every execution of
ML-KEM.Encaps." A `PreparedEk` exists only if its key passed the check.

The Lean programs are `KemImpl.MLKEM.prepareEkProg` and `encapsPreparedProg`
(`KemImpl/MLKEMEncapsPrepared.lean`) and `KemImpl.XWing.prepareEkProg` and `encapsPreparedProg`
(`KemImpl/XWingEncapsPrepared.lean`). `encapsProg_split`, in each file, states that encapsulation
is the statements of the two in turn, with the decoding of the key first. Lean proves of them:
- `mlkem512_prepare_ek_ct`, `mlkem768_prepare_ek_ct`, `mlkem1024_prepare_ek_ct`,
  `xwing_prepare_ek_ct`, `mlkem512_encaps_prepared_ct`, `mlkem768_encaps_prepared_ct`,
  `mlkem1024_encaps_prepared_ct` and `xwing_encaps_prepared_ct`: each is constant time, with the
  recipient's key public as for `encaps_derand` and, for the prepared encapsulation, `Â` public.
- the recipient-key theorems of `KemImpl/RecipientKey.lean`, with every array secret:
  `mlkem512_prepare_ek_trace` and the others for `prepare_ek` give the same trace for any two
  inputs, up to the first bit per entry of `Â` that encapsulation also publishes, and
  `mlkem512_encaps_prepared_trace` and the others give the same trace for any two inputs, the
  prepared key and the randomness included. So `prepare_ek` publishes those bits once per key,
  and `encaps_prepared_derand` publishes nothing.
- `KemImpl.Correct.mlkem_encaps_prepared_refines` (ML-KEM-512, -768, -1024) and
  `KemImpl.Correct.xwing_encaps_prepared_refines` (`KemImpl/Correct/EncapsPrepared.lean`): the
  KEM whose encapsulation runs the two programs in turn (`progMLKEMEncPrepared p`,
  `progXWingEncPrepared`) refines `MLKEM.det p` and `XWing.det` on the domains of `mlkem_refines`
  and `xwing_refines`, with no other condition. They rest on Lean's three standard axioms.
- no store of the prepared encapsulation writes an array of the prepared key
  (`mlkem512_encaps_prepared_keeps`, `mlkem768_encaps_prepared_keeps`,
  `mlkem1024_encaps_prepared_keeps`, `xwing_encaps_prepared_keeps`), and so encapsulating several
  times in turn with one prepared key returns, each time, the specification's ciphertext and
  shared secret (`mlkem_encaps_many_prepared_refines`, `xwing_encaps_many_prepared_refines`),
  with the same reading of a call as for decapsulation above.

The interpreter cases include `encaps_prepared` for each KEM and X-Wing's `prepare_ek` (ML-KEM's
is the `prepare` case), and `emit-rust` checks that the interpreter's `encaps_prepared` gives
`encaps`'s outputs on its inputs. Every encapsulation of the vector tests also runs on a prepared
key, and `prepare_ek` must refuse the ACVP keys that the key check refuses. Each random round
against libcrux prepares the key, encapsulates the round's randomness and a second one with it,
and compares both with `encaps_derand` and libcrux. memcheck runs `prepare_ek` on an undefined key
and `encaps_prepared_derand` with every byte of the prepared key and the randomness undefined.

In `bench/results/2026-12-23-kem-ct-profile.json` (commit `e49eff1`), the sections of
encapsulation that sample `Â` take 0.74, 1.69 and 2.99 million of the 1.20, 2.30 and 3.81 million
instructions per call of ML-KEM-512's, -768's and -1024's `encaps_derand`, and 1.68 million of
X-Wing's 3.55 million. `encaps_prepared_derand` skips those sections and the key check, and takes
0.34, 0.23 and 0.18 times the instructions of `encaps_derand` for ML-KEM-512, -768 and -1024 and
0.50 times for X-Wing (`encaps_prepared_over_encaps` in the record). For one encapsulation,
`prepare_ek` and `encaps_prepared_derand` together take 0.997 to 1.004 times the instructions of
`encaps_derand`.

## Tests

`record.py` runs them all and writes `bench/results/<date>-kem-ct-rust.json`:

```bash
python3 spec/kem/rust/record.py <vector root> [--qemu=<qemu-aarch64>]
```

- `cargo test --release`: the printed functions against the Lean interpreter's outputs on 49
  cases (`tests/data/interpreter.txt`), the sampler's rare branch, the guard of the processor
  modes (`src/tests.rs`, `tests/modes.rs`, "Processor modes"), the caller's rules on stored and
  degenerate keys (`tests/caller.rs`, "The caller's rules"), and with `KEM_VECTORS` set,
  liboqs 0.16.0's vectors, NIST's ACVP keyGen and encapDecap sets (key checks included) and
  draft-06's X-Wing vectors (`tests/vectors.rs`), each decapsulation and each encapsulation also
  on a prepared key.
  `tests/differential.rs` runs `KEM_DIFF_N` random rounds per KEM against libcrux-ml-kem 0.0.12
  and libcrux-kem 0.0.11, tampered ciphertexts and bad keys included
- `examples/memcheck.rs` under valgrind's memcheck, with the secret inputs, the receiver's
  public key and the prepared keys (the receiver's and the sender's) marked undefined: memcheck
  must report nothing, and must report each of two controls, a secret index and a secret branch.
  `spec/kem/analysis/ct-tools/ct.sh` adds what memcheck does not see, outside `record.py`
  ("Taint tracking and timing with crypto-notes' tools")
- the same tests built for wasm32-wasip1 and run in Node's WASI (`scripts/wasi-run.mjs`)
- the guard's tests built for aarch64-unknown-linux-musl and run under qemu-aarch64 with CPU
  models that report FEAT_DIT and models that do not (`scripts/a64_modes.py`), when a
  qemu-aarch64 is given or on the PATH
- `examples/speed.rs`, against libcrux
- with `--features plain`, the same programs without value barriers: the same bytes, memcheck's
  reports, and the speed (next section)

It takes 5.1 to 7.5 times libcrux's time for ML-KEM and 2.3 to 2.9 times for X-Wing
(`bench/results/2026-12-23-kem-ct-rust.json`). The wallet's tests compare it with SymCrypt's
ML-KEM-1024 and with Jazzline's and libcrux-kem's X-Wing, and `wallet/src/bin/kemdiff.rs` with
Go, BoringSSL and noble-post-quantum (`bench/results/2026-12-23-wallet-cargo-test.json`, at
`4e71682`, and `2026-12-23-kem-differential.json`, at `e49eff1`).

## Taint tracking and timing with crypto-notes' tools

`spec/kem/analysis/ct-tools/ct.sh` runs three of the leak tests of anthropics/crypto-notes
(`tools/ct`, which the notes 000003 and 000004 there run on their own code) on this crate
(PLAN 16.16). The files named below are in `spec/kem/analysis/ct-tools/`, which none of the
records that `spec/kem/check.py` tracks depends on. `fetch.py` fetches the tools at commit
`a9d52cd` (MIT or CC0) and checks each file against `tools.lock.json`; they are not committed.
The adapter, `adapter/`, is a crate of its own that calls this crate's public API and compiles it
with this crate's release profile, once without features and once with `--features plain`. It
has six operations for each KEM. `encaps` takes the receiver's encapsulation key and the
randomness as secrets; the key is built from its inputs, the coefficients of t̂ and ρ, and for
X-Wing also the X25519 key. `decaps` takes every byte of the decapsulation key as secret and the
ciphertext as public. ML-KEM's key comes from `keygen_derand`, with ŝ replaced by an input in the
case whose ciphertext is refused, and the ciphertext is valid, changed or random; X-Wing's key is
its seed. `prepare` runs `prepare` and one `decaps_prepared` on such a key and is timed as a
whole, and `decaps_prepared` runs the same calls and is timed from the end of `prepare`.
`prepare_ek` and `encaps_prepared` do the same for the sender: `encaps`'s inputs, then
`prepare_ek` and one `encaps_prepared_derand`. A prepared key is secret because the key it is
made from is.

What each tool does, as its page at that commit describes it (`tools/ct/README.md`,
`tools/ct/steptaint/README.md`, `tools/ct/cmov/README.md`; not re-run here):
- steptaint executes one call instruction by instruction on the processor and records, for
  every byte of registers and memory, whether it may depend on a secret. It reports a secret that
  reaches a branch, an address, the condition of a `cmov` from memory, the mask of a masked load
  or an instruction on its list of variable-time instructions. It also reports a vector
  multiplication on a secret while MXCSR holds a value other than the one in Intel's guidance on
  MXCSR-dependent timing, which a process does by default and this crate's guard does not during
  a call ("Processor modes"). It runs each operation on two random
  secrets and on zeros, which it compares, and once on each case of the inputs. With
  `--one-path`, which `ct.sh` sets, the compared runs must execute the same instructions with the
  same addresses and the same conditions of `cmov` from memory.
- cmov lists every conditional move whose source is in memory, in the machine code of the whole
  build. It runs nothing, so it covers every path, and it does not know which conditions are
  secret. A processor may skip the load of such a move when its condition is false.
- `run.py` is the timing test, after dudect. It times calls on classes of special secrets and on
  random ones, in processes pinned to separate cores, each with its own link of the code. It
  compares each class with the random groups, inserts known delays to measure the smallest shift
  it would have seen, and samples a flagged operation again in new processes. The classes are in
  `classes.py`: special coefficients of t̂ and ŝ, special byte strings, and `fixed`, one
  value drawn once against random ones (dudect's comparison); one group holds every input fixed.

Memcheck runs each operation on one set of inputs and reports a branch or an address computed
from undefined bytes on that path. It marks the result of a conditional move undefined and
reports only a later use of it, so it passes a `cmov` from memory on a secret condition, such as
the `cmovne` that the build without barriers uses for implicit rejection ("Without the
barriers"). steptaint reports that condition, and its comparison of runs on different secrets
checks that the path and every address stay the same. cmov finds such moves on paths that no
test runs. The timing test alone measures time; a pass holds for the classes tried, the core,
the build and warm caches (`tools/ct/README.md`). Memcheck marks every byte of a prepared key
undefined and so also covers prepared keys that `prepare` would not make, while steptaint
follows the key from the decapsulation key through `prepare`.

`accept.py` writes the reports that steptaint may give, from the source: the branches
on the values the code publishes on purpose. These are the results of FIPS 203's key checks in
`src/lib.rs`, and SampleNTT's bit of whether five SHAKE128 blocks gave 256 coefficients for an
entry, with the rare path after it (each `declassified` call in `src/gen/`, and the branch on
the next line). Accepting a branch declares its outcome public. `cmov-accept.txt` accepts
the standard library's functions for backtraces, file times and clocks, which the operations do
not call. On the build without barriers the reports are listed for comparison, as memcheck's are.

```bash
spec/kem/analysis/ct-tools/ct.sh check      # build both adapters, then cmov and steptaint on both
spec/kem/analysis/ct-tools/ct.sh selftest   # the planted leaks of steptaint and cmov
python3 spec/kem/analysis/ct-tools/record.py   # both, recorded in bench/results/<date>-kem-ct-taint.json
# the timing test, on an idle machine
spec/kem/analysis/ct-tools/ct.sh time DIR --calls N --classes REGEX
```

`ct.sh check` needs x86-64 Linux, binutils, and network access the first time, for steptaint's
decoder crate (iced-x86); steptaint's self-test needs AVX-512. `ct.sh time` passes its options
to `run.py`: `--calls` is the number of calls wanted per class, history and process, `--classes`
a regular expression on the classes (`fixed` for a fixed key against random keys), and `--only`
one on the operations. It needs numpy and scipy. `record.py` runs the self-tests and `ct.sh
check` and records each operation's verdict, what steptaint reported by kind and cmov's counts,
for both builds; it fails if the default build has a report beyond the accepted ones. In
`bench/results/2026-12-23-kem-ct-taint.json` (at `12df313`) the self-tests pass, steptaint ran the
24 operations of the default build with no report beyond the accepted branches, and cmov found no
conditional move from memory in the default build's 472,019 instructions beyond the 8 in the
functions that `cmov-accept.txt` accepts. On the build without barriers steptaint reports all 24
operations, and cmov finds 256 conditional moves from memory in its 803,080 instructions, in the
`decaps` and `decaps_prepared` of the four KEMs, and the same 8 accepted ones. The timing test has
no record and no record script.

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
(`bench/results/2026-12-11-kem-ct-rust-5.json`); now it is 1.00 to 1.15 for all nine operations
(the table below).

## Without the barriers

`--features plain` adds `kem_ct::plain`: the same API on the same generated programs, with the
value barrier `vb()` the identity. `build.rs` writes the copy from `src/gen/` and changes only
the import of the barrier and the three inner attributes, which it blanks (`src/plain_gen.rs`
puts them on the module), so a line in a report is a line of `src/gen/`. It is there to compare
with. Do not use it with keys.

`record.py` checks it three ways (`bench/results/2026-12-23-kem-ct-rust.json`, rustc 1.97.0,
x86-64):

- Output. `tests/plain.rs` runs 1,000 random rounds per KEM and gets the same bytes from both
  builds: key generation, encapsulation, decapsulation of the ciphertext and of a changed one,
  an encapsulation key with a coefficient out of range and a decapsulation key with a wrong hash.
- Memcheck. The default build gives no report. Without the barriers there are 54 contexts at
  19 statements, all conditional jumps at the compaction step of SampleNTT
  (`KemImpl/MLKEM/Sample.lean`), where slot `s` takes the candidate at `s + 2^r` if it moves and
  otherwise keeps its own. The statement is a select written with masks, and rustc compiles each
  half of it into a `je` around a move, at the 19 places where inlining leaves a copy of the
  statement: key generation, encapsulation, decapsulation and `prepare`, for the three ML-KEM sets
  and for X-Wing, and X-Wing's `prepare_ek`. ML-KEM's `prepare_ek` runs the printed `prepare`, and
  its jumps are at `prepare`'s statement. Whether a candidate was accepted and how far it moves
  depend on ρ. So in encapsulation the jumps follow the receiver's key, and timing the sender's
  machine would tell someone whom the sender pays. That is what `KemImpl/RecipientKey.lean` rules
  out for the programs. `encaps_prepared_derand` does not sample, and memcheck reports nothing in
  it.

  The record at `8ac068f` (`bench/results/2026-12-22-kem-ct-rust-2.json`) had 264 contexts at 26
  statements: 38 of these jumps, at 18 statements, and 226 loads from an address that depends on a
  secret, at the last step of `decaps` and `decaps_prepared` for all four KEMs (8 statements).
  That step keeps the shared secret or puts the implicit-rejection key in its place, with a select
  written with masks (`a_ss[i] = x ^ (m & (y ^ x))`, `src/gen/mlkem768.rs:12556`). rustc picked
  one of the two arrays with a `cmove` on the comparison's result and then loaded from the array
  it picked. Which array that is depends on whether the ciphertext re-encrypts, and implicit
  rejection is there to keep that from whoever sent the ciphertext. The record at `c722a44`
  (`bench/results/2026-12-15-kem-ct-rust.json`) had the compaction's jumps only (28 contexts).
  PLAN 16.12 found why the loads came. At `c722a44` rustc vectorized the select into selects on
  128-bit values. `9795456` put the temporaries on the stack, rustc then splits the rejection
  key's array into 32 stack slots, and each word's select has two loaded words as operands, which
  instruction selection turns into a `cmove` on the two addresses and one load. The printer now
  reads both operands of such a store with `vread`, a volatile read (`src/ct.rs`), so rustc must
  load both words, and each word compiles to a load, a `cmovne` from the other word's slot and a
  store; the record at `12df313` has no such load. `vread` hides nothing about the value it reads,
  so this build still has no barrier, and the default build's machine code does not change.
  Memcheck does not report a conditional move, only a later branch or address that uses its
  result, so that the `cmov` is on values is read from the machine code. Memcheck saw no other
  branch or address on a secret: none in the noise sampler, the NTT, decapsulation's comparison,
  or X25519. That holds for this compiler, target and profile only. Another rustc or other flags
  can branch elsewhere, and that is why the default build keeps the barrier on every operation on
  a secret value, not only at these statements.
- Speed. Medians in µs on the inputs of `examples/speed.rs`:

  | | default | no barriers | libcrux | default / no barriers | no barriers / libcrux |
  |---|---:|---:|---:|---:|---:|
  | ML-KEM-768 keygen | 140.6 | 127.7 | 27.7 | 1.10 | 4.6 |
  | ML-KEM-768 encaps | 148.4 | 136.6 | 24.8 | 1.09 | 5.5 |
  | ML-KEM-768 decaps | 172.1 | 153.6 | 26.5 | 1.12 | 5.8 |
  | ML-KEM-1024 keygen | 244.5 | 226.6 | 37.4 | 1.08 | 6.1 |
  | ML-KEM-1024 encaps | 249.6 | 249.2 | 33.8 | 1.00 | 7.4 |
  | ML-KEM-1024 decaps | 273.1 | 257.0 | 36.4 | 1.06 | 7.1 |
  | X-Wing keygen | 194.6 | 169.0 | 69.4 | 1.15 | 2.4 |
  | X-Wing encaps | 246.4 | 221.9 | 108.0 | 1.11 | 2.1 |
  | X-Wing decaps | 404.6 | 386.7 | 137.6 | 1.05 | 2.8 |

  The barriers cost at most 15 percent of the time. Without them the crate is 4.6 to 7.4 times
  slower than libcrux for ML-KEM and 2.1 to 2.8 times for X-Wing, so the gap to libcrux is not the
  barriers. This record ran on a 2.10 GHz Xeon and the one at `c722a44` on a 2.30 GHz one, so
  compare ratios within one record, not times across records.

## On WebAssembly

`python3 spec/kem/rust/wasm_record.py` builds `tests/differential.rs` for wasm32-wasip1 and runs it
in Node's WASI and natively with the same seed. In `bench/results/2026-12-23-kem-ct-wasm.json` (at
`12df313`, on an idle 4-core Intel Xeon at 2.10 GHz, rustc 1.97.0, Node v22.23.5), 10,000 random
rounds per suite against libcrux-ml-kem and libcrux-kem, each decapsulation and each
encapsulation also on a prepared key and X-Wing's `combine_prepared` on each round, pass on both
targets, and the two print the same lines. The script then times `examples/speed.rs` on both, one
run each; the table gives medians in microseconds and the ratio of WebAssembly's time to native
time:

| operation | native, us | WebAssembly, us | ratio | ratio without barriers | ratio for libcrux |
|---|---:|---:|---:|---:|---:|
| ML-KEM-768 key generation | 142.6 | 344.1 | 2.41 | 1.09 | 2.05 |
| ML-KEM-768 encapsulation | 147.2 | 363.4 | 2.47 | 1.14 | 2.69 |
| ML-KEM-768 decapsulation | 167.3 | 401.4 | 2.4 | 1.11 | 3.59 |
| ML-KEM-1024 key generation | 235.9 | 571.9 | 2.42 | 1.09 | 2.18 |
| ML-KEM-1024 encapsulation | 248.2 | 606.8 | 2.44 | 1.01 | 2.81 |
| ML-KEM-1024 decapsulation | 271.4 | 660.0 | 2.43 | 1.12 | 3.44 |
| X-Wing key generation | 192.0 | 673.2 | 3.51 | 2.13 | 4.63 |
| X-Wing encapsulation | 245.6 | 1,013.5 | 4.13 | 2.69 | 5.54 |
| X-Wing decapsulation | 401.2 | 1,374.0 | 3.42 | 1.97 | 4.84 |

Note that the barriers cost much more on WebAssembly than natively. Without them the crate takes
1.01 to 1.14 times its native time for ML-KEM, and with them 2.40 to 2.47; X-Wing's encapsulation
takes 2.69 times without them and 4.13 times with them. There the barrier is
`core::hint::black_box`, which Rust documents as best effort, and the engine compiles the code
again, so we claim nothing about constant time on WebAssembly. X-Wing's WebAssembly times move a
lot from one record to the next: its key generation took 2,782.6 us in
`bench/results/2026-12-17-kem-ct-wasm.json` and 6,600.2 us in
`bench/results/2026-12-22-kem-ct-wasm.json` (at `60572e1`), and libcrux's ratio for it went from
5.62 to 13.25 (4.63 here), so its rows give the order of magnitude and little more. A second run
at `24934bc`, back to back with `spec/wasm`'s V8 records
(`bench/results/2026-12-22-kem-ct-wasm-2.json`), passed the same checks; its ML-KEM times were
within 3% of the crate's times at `60572e1`, and X-Wing's key generation, encapsulation and
decapsulation took 3,328.9, 10,758.5 and 7,103.3 us. Not shown: engines other than Node's and a
browser build (wasm32-unknown-unknown).

## Where the time goes

`scripts/profile.py` runs `examples/profile.rs` under valgrind's callgrind and counts the
instructions of each operation, on the inputs of `examples/speed.rs`, for the default build,
the build without barriers and libcrux. For kem-ct it also splits the count by section of the
Lean program, from the generated line each instruction was inlined into
(`bench/results/2026-12-23-kem-ct-profile.json`, commit `e49eff1`):

```bash
python3 spec/kem/rust/scripts/profile.py
```

Instruction counts do not depend on the machine's load, but they are not times. Millions of
instructions per call:

| | default | no barriers | libcrux | default / no barriers | no barriers / libcrux |
|---|---:|---:|---:|---:|---:|
| ML-KEM-768 keygen | 2.20 | 1.92 | 0.21 | 1.14 | 9.3 |
| ML-KEM-768 encaps | 2.30 | 2.05 | 0.21 | 1.12 | 9.7 |
| ML-KEM-768 decaps | 2.56 | 2.24 | 0.22 | 1.14 | 10.0 |
| ML-KEM-1024 keygen | 3.69 | 3.28 | 0.29 | 1.13 | 11.4 |
| ML-KEM-1024 encaps | 3.81 | 3.42 | 0.31 | 1.11 | 11.1 |
| ML-KEM-1024 decaps | 4.13 | 3.66 | 0.33 | 1.13 | 11.1 |
| X-Wing keygen | 2.83 | 2.49 | 0.74 | 1.14 | 3.4 |
| X-Wing encaps | 3.55 | 3.17 | 1.27 | 1.12 | 2.5 |
| X-Wing decaps | 5.89 | 5.30 | 1.50 | 1.11 | 3.5 |

The barriers cost 1.11 to 1.14 times the instructions for ML-KEM and 1.11 to 1.14 for X-Wing.
Before `2f5b88c` they cost 2.16 to 2.23 and 1.58 to 1.73, with 5.74 million instructions for
ML-KEM-768's encapsulation and 11.87 million for X-Wing's
(`bench/results/2026-12-11-kem-ct-profile.json`). Against libcrux, ML-KEM's instruction ratio
is 1.5 to 2.0 times its time ratio in `2026-12-23-kem-ct-rust.json`: libcrux ran its AVX2 code
(`generate_keypair_avx2` is among the functions callgrind saw), which works on vectors of 16
coefficients and computes four Keccak states at once. For X-Wing the two ratios are closer
(2.5 to 3.5, against 2.1 to 2.8).
X-Wing's decapsulation key is the 32-byte seed, so its decapsulation includes a key generation,
in both crates (libcrux-kem 0.0.11 calls `expand_decap_key` in `decapsulate`).

By section, in millions of instructions per encapsulation:

| | ML-KEM-768 default | no barriers | X-Wing default | no barriers |
|---|---:|---:|---:|---:|
| X25519 (two calls) | | | 1.24 | 1.13 |
| `Â`: SHAKE128 | 0.47 | 0.35 | 0.46 | 0.33 |
| `Â`: compaction of the accepted candidates | 1.12 | 1.01 | 1.12 | 1.01 |
| `Â`: candidates from the SHAKE128 output | 0.09 | 0.09 | 0.09 | 0.09 |
| NTT and inverse NTT | 0.19 | 0.17 | 0.19 | 0.17 |
| G, H and J (SHA3-512, SHA3-256, SHAKE256) | 0.17 | 0.11 | 0.17 | 0.12 |
| generated code with no line number | 0.02 | 0.11 | 0.01 | 0.11 |
| the rest: products, noise, encoding, the key check, the C library | 0.24 | 0.20 | 0.25 | 0.21 |
| total | 2.30 | 2.05 | 3.55 | 3.17 |

Four things account for most of it.

- SampleNTT's compaction. Without barriers it is about half of ML-KEM's instructions (45 to 55 percent
  across the six operations). It is there so that the work and the memory accesses of
  sampling `Â` do not depend on `ρ`, which is part of the receiver's key
  (`KemImpl/MLKEM/Sample.lean`, `KemImpl/RecipientKey.lean`). Each entry of `Â` squeezes 5
  SHAKE128 blocks (560 candidates) and runs 10 rounds over all 560 slots: 50,400 slot updates
  for the 9 entries of ML-KEM-768, about 20 instructions each without barriers. libcrux-ml-kem
  0.0.12 follows FIPS 203's loop instead (`src/sampling.rs`): it squeezes 3 blocks, then one
  more at a time while an entry has fewer than 256 coefficients, and writes each batch of
  accepted values at the count so far. Its work and its memory accesses depend on `ρ`, which is
  harmless when the encapsulation key is public.
- The barriers that are left. SHAKE128 takes 1.33 to 1.40 times the instructions it takes
  without barriers, against 1.11 for the compaction and 1.10 to 1.15 for X25519. Before
  `2f5b88c`, when every value had a barrier, SHAKE128 took 5.9 to 6.2 times. The machine code has
  not been examined to see what the remaining barriers in SHAKE128 block.
- X25519. At `8ac068f` (`2026-12-22-kem-ct-profile-3.json`) a field element was 16 limbs of 16
  bits (TweetNaCl's representation), so a multiplication was 256 word products, and one X25519
  call was 2.35 to 2.47 million instructions without barriers. libcrux-kem's whole X-Wing
  encapsulation, two X25519 calls and ML-KEM-768 included, is 1.27 million. Since PLAN 16.3 a
  field element is 5 limbs of 51 bits (`KemImpl/X25519/Field.lean`), so a multiplication is 25
  products, each from `mul` and `mulhi`, and one call is 0.54 to 0.56 million instructions
  without barriers.
- Scalar code. Every value is a `u64`, every access is bounds-checked unless rustc can prove the
  index in range, and every loop steps a `u64` range. Since `f1eb48f` the temporary arrays are
  fixed-size arrays on the stack (item 2 below), so their accesses are counted with the
  generated code (`core::slice` is down to 5,094 instructions of ML-KEM-768's encapsulation
  without barriers). The loop counters (`core::iter::range`) are 8 to 9 percent of ML-KEM's
  instructions without barriers.

A faster Lean program is proved correct against `RefinesOn` (`KemSpec/Refine.lean`): a proof
that it refines the current one (`progMLKEM p`, `progXWing`) on the same domain gives, with
`mlkem_refines` or `xwing_refines` and `RefinesOn.trans`, that it refines the specification. Its
constant-time and recipient-key theorems are separate. Ways to make it faster, roughly from the
cheapest change to the most expensive:

1. Barriers only on values that can be secret. Done in `2f5b88c` and `c722a44` ("Where
   the barriers go"), each through `scripts/optimize.py`: ML-KEM-768's encapsulation went from
   5.74 to 2.87 million instructions and X-Wing's from 11.87 to 7.93 million
   (`bench/results/2026-12-11-kem-ct-profile.json`, `2026-12-15-kem-ct-profile.json`).
2. Fixed-size arrays in the printed Rust, so that rustc can drop the bounds checks it can prove
   unnecessary. Done in `f1eb48f` (PLAN 16.2): the printer puts each temporary array on the
   stack as a `[u64; n]` instead of a `Vec<u64>`, and nothing else changed. ML-KEM-768's
   encapsulation went from 2.87 to 2.48 million instructions and X-Wing's from 7.93 to
   7.53 million (`2026-12-22-kem-ct-profile.json` at `0b1a27d`, `2026-12-22-kem-ct-profile-3.json`
   at `8ac068f`).
   `scripts/printer_ab.py` timed the two printers' files in turn, 11 runs each: the new files take
   0.82 to 0.94 of the time for ML-KEM and 0.94 to 0.96 for X-Wing, while libcrux, the same
   code in both binaries, gives 0.99 to 1.01 (`bench/results/2026-12-22-kem-ct-printer-ab.json`).
   The temporaries now take stack space, which a caller's thread must have; the frame sizes are
   not in a record.
3. Keccak on 25 scalar variables instead of an array, as X25519 keeps its limbs. Done in
   PLAN 16.6 for ML-KEM and X-Wing (`KemImpl/MLKEM/Hash.lean`), the programs printed here. G, H,
   J and PRF keep the state in the lane variables from the first input block to the last output
   block, and XOR input bytes into the lanes and read output bytes from them directly.
   SampleNTT's XOF keeps the state in an array between blocks, since the candidate loop, the
   compaction and the rare branch run between two blocks: each block loads the 25 lanes,
   permutes them and stores them back. The round constants are read from a table that each
   hash call, and each matrix `Â`, writes once. The permutation is the same 24 rounds on lane
   variables (`KemImpl.Keccak.round`) for both, so four states in four arrays can still be
   permuted together (`notes/vector-instructions.md`, stage 1). Each hash call prints its own
   copy of the round, so `src/gen/` is longer than before. The proofs that the programs
   compute Keccak-f and the sponge are `KemImpl/Correct/SpongeLanes.lean`, `Sponge.lean` and
   `Xof.lean`, and `check-keccak` runs the new programs on its vectors. The other families
   still use `KemImpl/Keccak.lean`, with the state in an array. In
   `bench/results/2026-12-23-kem-ct-profile.json` (at `e49eff1`) ML-KEM-768's encapsulation spends
   0.47 million instructions in SHAKE128 and 0.17 million in G, H and J, against 0.63 and 0.20
   million at `8ac068f` (`2026-12-22-kem-ct-profile-3.json`).
4. A cheaper compaction. It is what the recipient-key property costs, so a replacement
   must keep the work and the memory accesses independent of `ρ`. Fewer squeezed blocks would
   shorten every round but make the rare branch, which publishes one bit, more likely. Packing
   two slots into a word would halve the loads and stores but complicate the moves. Any such
   change is a change to SampleNTT, its correctness checks and proof (`genMatrixOK`), and its
   constant-time and recipient-key theorems.
5. X25519 with fewer limbs. Done in `20e01f6` (PLAN 16.3): 5 limbs of 51 bits, with the high
   half of each 64 × 64-bit product from `mulhi` (`CT/Lang.lean`, which BIKE's programs also
   use), so a multiplication is 25 products and the language needed no new operation. The field
   arithmetic and its proofs are new (`KemImpl/X25519/Field.lean`, `MulProof.lean`,
   `SqProof.lean`, `Proofs.lean`, and the `X25519*.lean` files of `KemImpl/Correct/`). Ten limbs
   in radix 2^25.5 (ref10's representation) would need 100 products, but fit vector multiplies
   (`notes/vector-instructions.md`). In `2026-12-23-kem-ct-profile.json` X-Wing's two X25519 calls
   take 1.24 million instructions of its encapsulation, against 5.03 million at `8ac068f`.
6. Vector instructions. The language has 64-bit scalar words only, so this needs vector
   types in the language, the checker, the printers and the soundness proof. It is most of the
   gap to libcrux that the first five would leave.
7. Prepared keys, for a receiver that decapsulates many ciphertexts with one key. Done in
   `0b1a27d` (PLAN 16.1, "Prepared keys").

## The same programs as C

`spec/kem` also prints the programs as C (`emit-c`), in a form with a barrier on every value and a
plain form. `python3 spec/kem/ctc/time.py <lake>` builds both with gcc and clang at -O2 and -O3,
and the printed Rust functions with and without barriers (`examples/printed_time.rs`, feature
`printed`), on the same inputs, and times each call alone with every array restored before it. In
`bench/results/2026-12-23-kem-ct-c-vs-rust.json` (at `e49eff1`, ML-KEM-768 and X-Wing, 1,001
calls in 3 passes per build), every build returned the expected arrays on every call, and:

- The C with a barrier on every value takes 1.13 to 1.28 times the Rust's time. The Rust has
  barriers only where "Where the barriers go" puts them, so this compares two placements.
- Without barriers, clang -O3 takes 0.93 to 1.02 of the Rust's time. Both go through LLVM and the
  C has no bounds checks, so the bounds checks that are left in the Rust account for at most the
  difference, which is largest for ML-KEM-768's decapsulation (0.93).
- clang -O2 and gcc -O2 take 0.93 to 1.07 of it, and gcc -O3 0.72 to 0.93. Which of gcc's
  transformations gives the difference has not been examined.

So printing C would not close the gap to libcrux; the gap is in the programs ("Where the time
goes").

## A scan on several cores

A receiver decapsulates each announcement on its own, so a scan splits across threads with no
change to the programs. `examples/scan.rs` decapsulates a batch of ciphertexts made for one
receiver on 1 to T threads (`std::thread::scope`), each thread taking the next ciphertext from a
shared counter, with `decaps` and with `decaps_prepared` on a key prepared before the scans, and
checks every result:

```bash
python3 spec/kem/rust/scripts/scan_record.py --record bench/results/<date>-kem-ct-scan.json
```

Decapsulations per second, a batch of 512, the median of 11 scans
(`bench/results/2026-12-23-kem-ct-scan.json`, at `12df313`, on a machine that reports 4 cores):

| | 1 thread | 2 | 3 | 4 | 4 threads / 1 |
|---|---:|---:|---:|---:|---:|
| ML-KEM-768, `decaps` | 5,817 | 11,198 | 13,118 | 22,967 | 3.95 |
| ML-KEM-768, prepared | 19,134 | 36,706 | 41,110 | 43,310 | 2.26 |
| ML-KEM-1024, `decaps` | 3,658 | 7,001 | 10,735 | 11,195 | 3.06 |
| ML-KEM-1024, prepared | 14,724 | 28,845 | 44,018 | 58,421 | 3.97 |
| X-Wing, `decaps` | 2,445 | 4,629 | 4,899 | 7,406 | 3.03 |
| X-Wing, prepared | 9,780 | 19,005 | 28,965 | 19,161 | 1.96 |

With a prepared key and 4 threads a scan does 7.8 times as many X-Wing decapsulations per second
as `decaps` on one thread. On 4 threads X-Wing's prepared scan was slower than on 3, and
ML-KEM-768's gained little over 3; the record gives load averages of 1.4 to 1.7 before and after
the timing. An earlier version split the batch into contiguous chunks
(`bench/results/2026-12-22-kem-ct-scan.json`, at `69b6cd1`): on 3 threads it reached only 1.63 to
1.71 times one thread, below the 1.89 to 1.92 of 2 threads, since the slowest chunk sets the time.
Not shown: how this machine's vCPUs map to physical cores, a thread pool kept across scans, and
machines with more cores.

With `--fastpq` the script also runs `wallet/examples/scan_backends.rs` after the crate's example,
on the same inputs with the same harness: the wallet's prepared decapsulation on `kem-ct` and on
note 000003's library (`wallet/README.md`, "Scanning on note 000003's library"), which needs
`wallet/scripts/fetch-fastpq.sh` first. `bench/results/2026-12-23-kem-ct-scan.json` ran it, with
the library at `a9d52cd` and its `avx512` target: on one thread the library decapsulates 269,407
ML-KEM-768 and 215,806 ML-KEM-1024 ciphertexts per second, against 19,327 and 14,579 for
`kem-ct`'s prepared decapsulation in the same binary, and X-Wing, as suite 0x01 decapsulates it on
each backend, 18,635 times per second against 9,785.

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

To time a change to the printer, run `scripts/printer_ab.py BASE` on an idle machine. It builds
`examples/speed.rs` from the working tree's `src/gen/` and from BASE's, as two copies of the crate
under different package names so that cargo keeps the builds apart, stops if the two binaries
are the same, runs them in turn (11 times by default), and gives each operation's ratio of the
working tree's median to BASE's. libcrux runs unchanged in both binaries, so its ratio shows how
much the machine moved between runs.

The Lean programs stay frozen for now. A change there could also make a parameter array public
in a policy, or add a `declassify`, and the pinned statements show neither, so the driver needs a
check for both first.
