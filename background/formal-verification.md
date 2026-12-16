# Formal verification of KEM code: a primer

`wallet/README.md` reports re-runs of the proofs behind three KEM libraries, and `spec/` holds this
repository's own Lean proofs. This note explains the terms and tools they use, for a reader who
has not worked with proof assistants. `spec/TUTORIAL.md` teaches Lean itself.

## What is being proved

Three different claims are made about cryptographic code, and a library may have any subset:

- functional correctness: the code computes what the specification says, for every input.
  For ML-KEM the specification is a formal transcription of FIPS 203, written by the library's
  authors. The proof is only as good as that transcription, so it has to be reviewed and run on
  the standard's test vectors.
- memory safety and panic freedom: no out-of-bounds access, no undefined behavior, no crash.
  For a wallet this matters because announcements are attacker-controlled input: a crash on a
  crafted one stops a scan.
- constant time: the running time and memory access pattern do not depend on secrets. This is
  a property of the compiled binary on a given processor, so a proof about source code says
  little about it, and WebAssembly in a browser gives no guarantee at all.

Separately, a security proof (IND-CCA, anonymity) is about the algorithm, not the code. The
Lean proofs in `spec/vcvio/` are of this kind. A theorem that ties such a proof to the code
wallets run is a further step, which this repository does not have yet: `spec/kem` proves that
its programs compute ML-KEM and X-Wing, but nothing links them to VCVio's model of ML-KEM
(`spec/vcvio/README.md`).

## Words that decide whether a proof means anything

- re-checkable: anyone can run the proof checker on the published proof, with a pinned public
  version of the tools, and see it pass. A proof that only its authors' machine accepts is only a
  claim. This repository's scripts re-run each library's proofs from an empty cache
  and record the result in `bench/results/`.
- `sorry` (Lean) and `admit` (F*, EasyCrypt, Coq): a hole the checker accepts without proof.
  A theorem whose dependencies contain one is not proved. In F*, a build can also *admit every
  SMT query*, which skips the actual checking while still type-checking the files.
- axiom: a statement assumed true. Every proof rests on some (Lean's standard three, for
  example); what matters is that the list is published and each extra one is reviewed. Opaque
  functions that a translation tool cannot see into (allocation, a constant-time comparison)
  usually appear as axioms.
- trusted computing base: what must be correct for the proof to mean something: the checker,
  the translation from source code to the proof language, the compiler, and the specification.

## The toolchains in this repository

| Library | Code | Proof route | What this repository re-ran |
|---|---|---|---|
| SymCrypt's Rust ML-KEM | Rust | translated to Lean by Charon and Aeneas; each public function proved in Lean against SymCrypt's Lean transcription of FIPS 203 and FIPS 202 | the Lean proofs from empty, and the wallet's three calls proved the same way (`2026-12-03-symcrypt-*.json`) |
| libcrux-ml-kem | Rust | extracted to F* by hax; proofs in F* discharged by the Z3 SMT solver | the full F* check, and the two modules its build admits, checked (`2026-12-03-libcrux-mlkem-fstar*.json`) |
| Jazzline's X-Wing | Jasmin, compiled to x86-64 assembly | EasyCrypt proofs that the extracted Jasmin code computes the artifact's X-Wing specification; X25519 arithmetic proved with CryptoLine; Jasmin's compiler proved correct in Coq | the build, the CryptoLine models and the EasyCrypt proofs under two EasyCrypt versions (`2026-12-03-jazzline-xwing-*.json`) |
| `kem-ct` (`spec/kem/rust`), which the wallet runs | Rust printed from this repository's Lean programs | a constant-time checker proved sound in Lean and run by Lean's kernel on each program; theorems that encapsulation's timing does not depend on the receiver's key, except through a bit the matrix sampler publishes, set with probability 2^-261.24 per matrix entry; and Lean proofs that the programs compute ML-KEM and X-Wing, on inputs where each matrix entry samples within 1,029 SHAKE128 blocks, and that ML-KEM's input-check programs compute FIPS 203's checks. The printer and rustc are not verified, so the Rust is tested | everything (`2026-12-15-kem-ct-*.json`) |
| mlkem-native | C and assembly | per its README, C memory safety by the CBMC model checker, and assembly correctness and constant time in HOL Light | not re-run |

What each tool is:

- Lean 4 is a proof assistant and programming language; Mathlib is its mathematics library, and
  VCVio a library for cryptographic games and reductions, which `spec/vcvio/` uses.
- Charon extracts Rust's compiler internals, and Aeneas turns them into a pure Lean model of the
  program, which is then proved correct.
- F\* is a proof-oriented language that hands most proof obligations to the Z3 SMT solver; hax
  extracts Rust into F\*. SMT proofs can need large machines and can time out.
- Jasmin is a language for writing assembly-level cryptographic code with a verified compiler;
  EasyCrypt is a proof assistant for cryptographic code and games; CryptoLine checks
  arithmetic in low-level code with algebraic and SMT solvers.
- CBMC is a bounded model checker for C, and HOL Light a small proof assistant used for
  machine-code proofs.

`wallet/README.md` reports what each re-run found, and `bench/results/` holds each record with its
commit and command. SymCrypt's proofs re-check from empty with no `sorry` in the public
theorems; libcrux's build checks with every SMT query admitted, and 31 of 142 modules fail when
checked in full; no public EasyCrypt runs Jazzline's three X-Wing correctness theorems, and the
theories they load leave 59 Keccak lemmas unproved. None of the three is both released for
wallets and proved constant time on every target a wallet ships. `kem-ct` has a different gap:
Lean proves its programs constant time in their own language and, for ML-KEM and X-Wing, that
they compute the KEM on inputs where each matrix entry samples within 1,029 SHAKE128 blocks; the
Rust printed from them, which the wallet runs, is only tested.

## Sources

- `wallet/README.md`, the parts of its Results on SymCrypt, libcrux and Jazzline, and the records
  it lists
- [SymCrypt README-VERIFIEDCRYPTO.md](https://github.com/microsoft/SymCrypt/blob/c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be/README-VERIFIEDCRYPTO.md) at `c2e575a`
- [libcrux ML-KEM verification status](https://github.com/cryspen/libcrux/blob/24330863b3d1d4179e4bcea8cef6bf6fa313057e/libcrux-ml-kem/proofs/verification_status.md) at `2433086`
- Jazzline artifact, ACM CCS 2025, [Zenodo 10.5281/zenodo.16604164](https://doi.org/10.5281/zenodo.16604164)
- [mlkem-native](https://github.com/pq-code-package/mlkem-native), README
- [Lean](https://lean-lang.org), [VCVio](https://github.com/Verified-zkEVM/VCV-io),
  [Aeneas](https://github.com/AeneasVerif/aeneas), [hax](https://github.com/cryspen/hax),
  [F\*](https://fstar-lang.org), [Jasmin](https://github.com/jasmin-lang/jasmin),
  [EasyCrypt](https://github.com/EasyCrypt/easycrypt), [CryptoLine](https://github.com/fmlab-iis/cryptoline)
