# Delivery descriptors and KEM agility for privacy protocols

## TLDR;

In this repository we write down what a sender in a privacy protocol needs to deliver a secret
to a receiver as one document, the delivery descriptor, and KEM agility as an extension of it. It
is the companion repository of our post on KEM agility for privacy protocols (`POST.md`), i.e.
swapping the KEM that carries a secret from a sender to a receiver, quickly and without a new
circuit or contract, and keeping its ciphertexts out of centralized and permanent storage as a
hedge for when a KEM breaks.

We TL;DR:
- draft two standards: one for delivery descriptors, i.e. JSON documents for a KEM, a protocol's
  delivery profile and a receiver's keys, and one for agile KEM suites, which requires the first
  and defines its agility part; neither draft is filed
- specify ten KEM families in Lean with constant-time programs, and prove that the ML-KEM and
  X-Wing programs compute their specifications on every input where each matrix entry samples
  within 1,029 SHAKE128 blocks, and the FrodoKEM programs with SHAKE theirs on every input of the
  right lengths
- machine-check that every payment is found and spendable under any deny list, X-Wing's IND-CCA
  from either half and its ANO-CCA from stated assumptions on ML-KEM-768 in the classical random
  oracle model, and the unlinkability of stealth payments from the suite's IND-CCA and ANO-CCA,
  for one payment also against an adversary who learns which announcements a receiver's scan
  accepts
- carry these bounds to the specification's X-Wing and ML-KEM-1024, with ML-KEM's correctness
  error as a hypothesis, and to the ML-KEM-1024 programs up to a term cited from FIPS 203; and
  machine-check salted FrodoKEM's IND-CCA and anonymity from decision LWE and its correctness error
- check a protocol against the fourteen steps below with a kit that reads its descriptors, tests
  its code through an adapter and checks its declaration
- dry-run a KEM swap: one receiver from prepare to retire, a swap inside Railgun with its circuit
  and contracts unchanged, and 100 receivers leaving a broken suite

## The descriptor and its parts

A sender in a privacy protocol delivers a secret to a receiver in a ciphertext under the
receiver's key, through a key encapsulation mechanism (KEM). To do so it needs the KEM, the
receiver's key, how the shared secret becomes the note key and the one-time address, the layout of
what it sends, and the channel that carries it. Each protocol states these today in its own
specification and code. We state them in one document, the delivery descriptor, with KEM agility
as an extension of it, and organize the rest of our work by the parts of a descriptor:

| part | what it states | where it is written | what checks it |
|---|---|---|---|
| KEM descriptor (`kem/v1`) | one KEM: its sizes, seeded inputs and input checks, and for a hybrid its components and combiner; claims about it sit outside its id | `checklist/descriptors/kems/`, eleven KEMs | Lean specifications and constant-time programs proved to compute them (`spec/kem/`), privacy terms on VCVio (`spec/vcvio/`), and tests on NIST's ACVP and X-Wing's vectors and against other implementations (`spec/kem/rust/`, `wallet/`); its sizes proved equal to `spec/kem`'s lengths for five KEMs (`spec/descriptor/`) |
| delivery profile (`delivery-profile/v1`) | what every sender of a protocol needs: the notification channel and its fields, the envelope, the derivations, the note encryption, the one-time address, the match rule, the address forms and their commitment, and its delivery choice: one KEM, a pairwise channel, or an extension such as the agility part | `checklist/descriptors/profiles/`: the suites draft's ERC-5564 profile, Railgun with hybrid suites, Railgun today, ERC-8441 at ML-KEM-768 and at ML-KEM-1024 and with its ciphertext in a blob, and two pairwise channels, wallet scenario 8's and the public scheme 5 drafts' | the checklist kit, which decodes each protocol's addresses from its profile alone and tests its code through an adapter (`checklist/`); the Lean specification of the draft's rules, with the address forms' and the envelope's round trips and the sender's choice (`spec/descriptor/`) |
| agility part | suite ids and how they are bound into the secret, unknown suites, the receiver's order, deny lists, canaries and the pause rule; the suites draft defines it as an extension of the descriptor (Section 12), and its Section 10 is a profile for ERC-5564 | `erc/erc-agile-kem-suites.md`, `erc/assets/agile-kem-suites/` | conformance vectors (`erc/assets/vectors/`), the wallet's behavior tests, the sender and the scanner in Lean under any deny list (`spec/lean/`), and the unlinkability of payments in VCVio (`spec/vcvio/`) |
| receiver's part (`receiver/v1`) | one receiver's keys, bound by the commitment in its address | built by the kit for every test receiver | the kit, against the receiver's address, and the Lean specification of the draft's rules (`spec/descriptor/`) |
| experiments | profiles run end to end on a local chain | `wallet/` and `chain/` under the suites draft's profile, `railgun/` under both Railgun profiles, and the kohaku-rs drill under a profile of its own with its experimental suite `0xf3` (`checklist/experiments/profiles/`) | records in `bench/results/` |

The three formats are defined in `erc/erc-delivery-descriptor.md`, with JSON schemas and vectors in
`erc/assets/delivery-descriptor/`. The agility part is defined in `erc/erc-agile-kem-suites.md`,
Section 12, with its schema and vectors in `erc/assets/agile-kem-suites/`. The authors chose two
ERCs: the delivery descriptor as the base, and the agile KEM suites as an extension that requires
it. Neither draft is filed.

## What this repository adds

The Ethereum standards surveyed in `STATE-OF-KEM-AGILITY.md` tie each KEM to a scheme of its own.
ERC-5564 specifies one scheme per `schemeId`, ERC-6538 keeps one entry per registrant and scheme,
with no order across schemes, and ERC-8441 adds one post-quantum scheme, so a later KEM needs
another ERC and a new entry from every receiver. In this repository we add:

- a draft standard for delivery descriptors (`erc/erc-delivery-descriptor.md`): JSON documents for
  a KEM, a protocol's delivery profile and a receiver's keys, each identified by the keccak256
  hash of its canonical encoding, so that a wallet, an address or a registry entry can name it and
  two parties can compare theirs. A profile makes one delivery choice: one KEM, a pairwise channel,
  or an extension. A protocol with one KEM adds the agility part to move to several. It comes with
  JSON schemas, vectors that a second implementation in JavaScript recomputes, and the descriptors
  of eight profiles
- a draft standard for KEM agility in a privacy protocol (`erc/erc-agile-kem-suites.md`), an
  extension of the descriptor draft that defines its agility part: suite ids, the receiver's
  ordered list of suites in one registry entry, the sender's deny list and pause rule, canaries
  that signal a break from the chain alone, and an envelope that binds the suite id into the key
  derivation. It comes with conformance vectors (`erc/assets/vectors/`), a reference
  implementation (`wallet/`) and nine behavior tests
- dry runs of a swap that anyone can re-run: one receiver from prepare to retire, on a chain with
  EIP-8141 frame transactions; a KEM swap inside Railgun, with the post-quantum ciphertext in its
  memo and its circuit and contracts unchanged; and 100 receivers leaving a broken suite, in a
  fork of Kohaku's `kohaku-rs`, where the 90 prepared receivers send no transaction
- machine-checked proofs about the suites and the protocol around them: every payment is found
  and spendable under any deny list (`spec/lean/`); X-Wing's IND-CCA from either half and its
  ANO-CCA from stated assumptions on ML-KEM-768, in the classical random oracle model; the
  unlinkability of stealth payments from the suite's IND-CCA and ANO-CCA, for one payment, for
  `n` to one receiver at `n` times the bound, and for one payment against an adversary who also
  learns which announcements either receiver's scan accepts; these bounds for the specification's
  X-Wing and ML-KEM-1024 with ML-KEM's correctness error as a hypothesis, and for the ML-KEM-1024
  programs up to a term cited from FIPS 203; salted FrodoKEM's IND-CCA and anonymity from decision
  LWE and its correctness error; and the unlinkability of `n` payments on a pairwise channel whose
  key is already established, and of an opening payment with the channel whose key it derives
  (`spec/vcvio/`)
- a Lean specification of ML-KEM and X-Wing that a faster implementation can later be proved
  against (`RefinesOn` in `spec/kem/KemSpec/Refine.lean`), and `kem-ct`, Rust printed from Lean
  programs. Lean proves those programs constant time in its leakage model, with encapsulation's
  timing independent of the receiver's public key except with probability 2^-261.24 per matrix
  entry, and proves that they compute the specification on every input where each matrix entry
  samples within 1,029 SHAKE128 blocks, which an entry exceeds with probability 2^-275,393.57.
  libcrux (F*), SymCrypt (Lean) and Jazzline (EasyCrypt) verify ML-KEM or X-Wing code too; here
  the specification, both proofs and the code come from one Lean development. The printer from
  Lean to Rust has no proof, so its output is tested against the programs and six other
  implementations
- a checklist kit (`checklist/`) that reads a protocol's profile and KEM descriptors, decodes
  its receivers' addresses from the profile alone, and tests its code through an adapter for the
  fourteen steps below
- re-runs of those projects' published proofs, and a census of the ciphertexts that ERC-5564,
  Umbra and Railgun have already stored on Ethereum, each with its record in `bench/results/`

Nobody outside this repository has reviewed this work yet. The KEMs, X-Wing's combiner and stealth
addresses themselves come from the works cited in the report.

The main files and directories:
- `STATE-OF-KEM-AGILITY.md`: a report on where KEM agility for privacy protocols stands in
  December 2026: deployments, standards, proofs, implementations, the dry runs here and what is
  open
- `POST.md`: the post's draft, copied from the authors' working copy; its link goes here once it
  is published
- `APPENDIX.md`: the draft of an appendix post on the KEM swap dry runs
- `erc/erc-delivery-descriptor.md`: the delivery descriptor draft, not filed, i.e. one document with
  what a sender needs to deliver a ciphertext to a receiver; the base of the two drafts
- `erc/erc-agile-kem-suites.md`: the KEM agility draft, not filed; an extension of the descriptor
  draft, whose Section 12 defines the agility part and whose Section 10 is a profile for ERC-5564
- `spec/TUTORIAL.md`: the Lean specification and its proofs, for a reader new to Lean
- `spec/kem/`: KEM specifications and constant-time programs in Lean, with a proof that the
  ML-KEM, X-Wing and FrodoKEM-with-SHAKE programs compute their specifications, and the Rust the
  wallet runs, printed from the ML-KEM and X-Wing programs; `spec/kem/REVIEW.md` is the place to
  start
- `spec/a64/`: an ARM64 back end for `spec/kem`'s programs (PLAN 13): the ARM64 model, pinned
  and built, an emitter whose output is checked against the model's decoder and `llvm-mc`, and
  a proof, for every program, that the emitted code ends as the IR's `run` does and that its
  trace on the model is fixed by the IR's trace, so `spec/kem`'s constant-time theorems hold
  for the machine code; also one function compiled by clang at `-O2`, proved on the same model
- `spec/x86/`: an x86-64 back end for the same programs (PLAN 13.5), on the `x86lean` model,
  pinned and patched for our toolchain: an emitter checked against `llvm-mc`, `llvm-objdump`
  and the decoder of note 000015 of anthropics/crypto-notes, small programs run under the model
  and every program run natively against the interpreter, and a proof, for every program, that
  the emitted code ends as the IR's `run` does on `x86lean` (PLAN 13.7) and that its events on
  the note's processor model are fixed by the IR's trace (PLAN 13.8)
- `spec/wasm/`: a WebAssembly back end for the same programs (PLAN 14): a Lean semantics of
  the Wasm subset they use, run on the specification's own tests, an emitter, and a proof, for
  every program, that the module computes what the IR computes, with a trace fixed by the IR's,
  and that its bytes decode back to it, also for a second emitter that keeps the variables in Wasm
  locals and runs faster; joined with `spec/kem`'s proofs, the modules of ML-KEM-512,
  -768 and -1024, X-Wing and FrodoKEM-640 return on every input of the right sizes, with their
  specifications' outputs (for ML-KEM and X-Wing, unless sampling a matrix entry runs past 1,029
  SHAKE128 blocks), and the other families' modules carry their programs' constant-time
  theorems; the semantics is also run against V8 on
  generated modules. No vendor library and no C or Rust compiler sits between the Lean
  specification and the bytes; Lean's own compiler builds the emitter
- `spec/xcheck/`: `KemSpec.MLKEM` run against a second Lean reading of FIPS 203, Axiom's
  (AxiomMath/lean-openssl, Apache-2.0, fetched at a pinned commit), on the vectors and on
  seeded inputs
- `spec/fips203x/`: `KemSpec.MLKEM` proved equal to another Lean reading of FIPS 203, note
  000014 of anthropics/crypto-notes (MIT or CC0, fetched at a pinned commit), within the sampling
  bound
- `checklist/`: a kit that runs the checks a program can make for the steps below against a
  protocol's own code through a small adapter, checks descriptors of the protocol's KEMs and
  suites, and checks the protocol's declaration of how it meets each step; start at its README
- `audit/`: for an auditor, from the cited papers to the wallet's bytes: each claim with its
  proof, code and records, where one layer meets the next without a proof, what the results rest
  on, and where to look first
- `background/`: notes on stealth addresses, KEMs, the earlier post-quantum proposals, what
  others have deployed and the tools used here, so the rest can be read without other sources
  open; start at its README

Each directory's README walks through its part. The plan lives on the `PLAN` branch, which is
never merged.

## Steps for a privacy protocol

These are steps that a team running a privacy protocol can take now. Section 14.1 of
`STATE-OF-KEM-AGILITY.md` gives the reasons and the sources; each step here also names the part of
this repository that shows it, if any. Steps 1 to 3 need no new cryptography. `checklist/` runs the
checks a program can make for these steps against a protocol's own code, and checks a declaration
for all fourteen (`bench/results/2026-12-23-checklist.json`).

Audit what is fixed:

1. list every place the protocol fixes its KEM: a ciphertext field of fixed size in a contract,
   encryption proved inside a circuit, an address format with a length limit, a registry entry
   tied to one scheme. On day 0 these take weeks to months to change, and the rest of a swap does
   not. `railgun/README.md` shows two in Railgun: its shield has no room for a KEM ciphertext, and
   its engine limits an address to 127 characters
2. count the ciphertexts already stored on chain and how many are added a day. No later change
   protects them. The census for ERC-5564, Umbra and Railgun is in `bench/data/`
3. give a test attacker a decrypted note without the spending key, and check that nothing it signs
   or proves is accepted. If that holds, a KEM break costs privacy and leaves funds alone. Railgun
   scenario 5 in `railgun/` is such a test

Change the format once:

4. put a 1-byte suite id in front of every ciphertext, bind it into the key derivation, and have
   wallets skip an unknown suite without an error. This is the draft's envelope (`erc/`); the
   wallet skips the candidate suite `0x02` as unknown
5. carry the post-quantum ciphertext in a variable-length field that the contract binds by its
   hash. In Railgun's memo this added 1,120 calldata bytes and 30,271 gas per output for a hybrid
   with ML-KEM-768, with the circuit and contracts unchanged (`railgun/`)
6. let a receiver's key or address carry an ordered list of suites. One ERC-6538 entry holds the
   list in the draft (`erc/`, `wallet/`). A Railgun address carrying the list's keys is 17,420
   characters, and 177 with a 31-byte commitment to them, which still needs a new address version
7. authorize registry updates from an account that can rotate its key, and have senders cache the
   entries they trusted before a break of ECDSA. In dry run 1 one frame transaction rotates the
   account key and replaces the entry, and a forged update signed by the old key is refused.
   Behavior test E does the same with hash-based one-time keys, WOTS+ over keccak256: one frame
   transaction deploys the account, rotates it from the stealth secp256k1 key and writes its
   entry, and updates signed by the old ECDSA key or by a spent one-time key are refused
   (`bench/results/2026-12-23-erc-behaviour-tests.json`)

Ship:

8. make a hybrid the default: X-Wing, or the protocol's current ECDH combined with ML-KEM-768 where
   its curve is fixed, as the Railgun run does. When one half breaks, the other keeps the content
   secret
9. ship the backup suite's implementation now and ask receivers to list it. In the dry run of 100
   receivers, the 90 prepared ones switched with no transaction, and the 10 others each needed one
   and stood out (`background/kohaku-drill.md`)
10. keep to two suites. The suite id is visible, so each extra suite splits receivers into smaller
    anonymity sets
11. use only KEMs with a published proof of IND-CCA and anonymity, and implementations with seeded
    key generation and fixed encapsulation randomness. Test them on NIST's ACVP vectors and the
    X-Wing draft's vectors, against a second implementation, and for timing that depends on the
    receiver's key. `spec/kem/rust/` and `wallet/` run these tests on `kem-ct`, and `spec/kem/`
    proves its programs constant time in Lean's leakage model, with the caveat above for the
    receiver's key

Rehearse day 0:

12. watch a canary for each listed suite, decide how often wallets read it, and let a claim
    trigger only steps each wallet can undo locally. The draft's canaries (`erc/`) signal a break
    from the chain alone
13. write the day-0 runbook and run it once on a test chain with the team playing the attacker.
    The three dry runs here are templates
14. before moving ciphertexts out of permanent storage, decide where they go and how a wallet
    restored from its seed finds its payments (Section 12 of the report)

## Status

### The drafts and the kit

| Part | Where | Status |
|---|---|---|
| the post | `POST.md` | draft |
| the delivery descriptor draft: KEM descriptors, delivery profiles with one KEM, a pairwise channel or an extension, receivers' parts, and their JSON schemas | `erc/erc-delivery-descriptor.md`, `erc/assets/delivery-descriptor/` | not filed; the kit's 11 KEM descriptors and 8 profiles meet it, each receiver's part matches its address, with the agility part's vectors all 34 valid cases are accepted and all 89 invalid ones rejected under their rule, and two JSON Schema validators agree (`bench/results/2026-12-22-delivery-descriptor.json`, `372a2ab`) |
| the Lean specification of the delivery descriptor draft and its agility part, on core Lean and `spec/lean` and `spec/kem` by path | `spec/descriptor/` | each rule of the two drafts as a decidable check; proved: the list, form and envelope round trips, that at most one address form fits when no form's leading value is a prefix of another's (the wallet's and Railgun's forms meet this), that a sender uses a receiver's part only if it states the decoded keys and commitment, that the sender's choice is `chooseSuite` of `spec/lean`, and that the sizes of the ML-KEM-768, ML-KEM-1024, X-Wing, X25519 and salted FrodoKEM-640 descriptors equal `spec/kem`'s lengths; run: Lean and `checklist/kitlib.py` agree on all 562 cases, among them the verdicts on 287 descriptors and receivers' parts, and Lean's JCS and keccak256 recompute the ids and canonical texts of the 19 files; the first run's two cases where `kitlib.py` read Section 1 differently from the draft are fixed (`bench/results/2026-12-22-descriptor-lean.json`, `372a2ab`) |
| the KEM agility draft, an extension of the delivery descriptor draft: a core for any privacy protocol (Sections 1 to 9), an ERC-5564 profile (Section 10) and the agility part (Section 12) | `erc/erc-agile-kem-suites.md` | not filed |
| the checklist kit for the fourteen steps | `checklist/` | the wallet passes all 74 of its checks and the Railgun drill all 43 of its adapter's; the control, the wallet with four faults, fails the 9 checks they target and passes the other 65; every member of the agility part maps to checks, profile rules or a declared step, and each of ten mutants that breaks one member (eight apply to Railgun) fails only checks mapped to that member; all 11 KEM descriptors and 8 profiles pass; both declarations pass `check.py`, with step 12 open in both and step 11 in the drill's, and the claims of ten KEM descriptors and two profiles name 66 Lean declarations that the records show on the standard axioms (`bench/results/2026-12-23-checklist.json`, `4e71682`) |
| the experiments, each under the delivery profile it names | `checklist/experiments/` | every experiment here that sends a ciphertext names its profile and lists the bytes it sent; all 561 items in 8 records, from the wallet, the end-to-end run, the Railgun drill and the kohaku-rs drill, read as their experiments expect, and every profile id matches (`bench/results/2026-12-22-experiments-under-profiles.json`, `372a2ab`, with the records at `4a307a8`); wallet scenario 8 and the public scheme 5 drafts' memos have channel profiles that no experiment names yet, and a Railgun shield to another user has no profile |

### KEMs and their proofs

| Part | Where | Status |
|---|---|---|
| KEM specifications and constant-time programs, on core Lean | `spec/kem/` | ten families (ML-KEM, X25519 and X-Wing, NTRU, sntrup761, Kopis and Xiphos, CSIDH, FrodoKEM, HQC, Classic McEliece, BIKE), each with an executable specification checked on vectors and a constant-time program with a theorem per parameter set, from a checker proved sound; the ML-KEM-512, -768 and -1024 and X-Wing programs proved to compute their specifications on every input where each matrix entry samples within 1,029 SHAKE128 blocks, the FrodoKEM-640, -976 and -1344 programs with SHAKE, salted and ephemeral, proved to compute theirs on every input of the right lengths with no domain restriction, and ML-KEM's input-check programs proved to compute FIPS 203's checks on every input; 1,853 theorems, none with `sorry`, all on the three standard axioms except 15 lemmas proved with `bv_decide` and 13 theorems built on them, which also rest on the axiom `bv_decide` adds for its compiled checker; the constant-time and correctness theorems are not among them (`bench/results/2026-12-23-kem-ct-families.json`, `e49eff1`). Not proved: the correctness of the other families and of FrodoKEM's AES parameter sets, and the C and Rust printers |
| `kem-ct`, the Rust printed from the ML-KEM-512, ML-KEM-768, ML-KEM-1024 and X-Wing programs | `spec/kem/rust/` | runs the wallet's suites `0x01` and `0x03`; prepared keys, which cut a scan's decapsulation to 0.23 to 0.39 of the instructions (`bench/results/2026-12-23-kem-ct-profile.json`, `e49eff1`); tested against the Lean interpreter, the vectors, 1,000 random rounds per KEM against libcrux and memcheck with secrets undefined (`bench/results/2026-12-23-kem-ct-rust.json`, `12df313`). Not reviewed outside this repository |
| an ARM64 back end for the constant-time programs (PLAN 13) | `spec/a64/` | the trusted packages of `arm64-semantics` (google-deepmind/code-verification, Apache-2.0) at a pinned commit, 133 files checked against a lock, built on Lean v4.36.0 core in 103 s on this machine (`bench/results/2026-12-18-a64-model.json`, `11d04bf`); an emitter from the IR to ARM64 that emits the 32 programs `spec/kem` prints as C and ML-KEM-1024's three, 731,446 instructions, each decoded back by the model's decoder to the instruction chosen and assembled by `llvm-mc` to the same bytes, all in Arm's `FEAT_DIT` list but 4 `udiv`s for the public divisions of BIKE's key generation and the `brk` of the store checks; seven tests and the two negative controls run under the model and end as the interpreter does; the emitter proved to compute what the IR computes, with a machine trace fixed by the IR's, for every program it accepts, and one function compiled by clang 18.1.3 at `-O2`, ML-KEM's 32-word conditional copy, proved correct and constant-time on the model, the 324 theorems on the three standard axioms (`bench/results/2026-12-23-a64-emit.json`, `e49eff1`); the ML-KEM-768, ML-KEM-1024 and X-Wing programs run under `qemu-aarch64` on liboqs's, NIST ACVP's and X-Wing draft-06's vectors, every vector passing, at 1.8 to 5.0 times the Rust crate's time under the same qemu (`bench/results/2026-12-23-a64-qemu.json`, `e49eff1`). Not run: the KEM programs under the model or on ARM64 hardware |
| an x86-64 back end for the constant-time programs (PLAN 13.5, 13.7, 13.8) | `spec/x86/` | `x86lean` (bitminetech/x86lean, Apache-2.0) at a pinned commit, its files checked against a lock and one proof step patched for Lean v4.36.0; an emitter from the IR to x86-64 whose bytes `llvm-mc` and `llvm-objdump` agree with, every data instruction in Intel's DOIT list, and the rest branches on public values, `push` and `ret`, the `div`s of the programs' public divisions and the `ud2` of the store checks; the 35 Keccak and family programs at 699,197 instructions (`bench/results/2026-12-23-x64-emit.json`, `e49eff1`); the small programs run under the model and every program run natively, each ending as the interpreter does, every ML-KEM-768, ML-KEM-1024 and X-Wing vector passing natively, at 2.9 to 3.6 times the Rust crate's time on the same machine (`bench/results/2026-12-23-x64-native.json`, `e49eff1`). The emitter is proved correct for values against the model (`emit_correct`, `X64/Proof/`, PLAN 13.7). The code loads its slots and the saved registers with an index register, for the reload rule of note 000015 of anthropics/crypto-notes (MIT or CC0), whose processor model is fetched at a pinned commit and builds unchanged with Lean v4.36.0; on that model two runs from blocks whose IR traces are equal give the same events under the note's standard observer, for every program the emitter accepts (`emit_trace`, `X64/Leak/`, PLAN 13.8). The records above ran on that code, and the note's decoder reads each emitted instruction as the one the theorem is about, except `ud2` and `sar` by `cl`, which it has no row for. Not proved: the callee-saved registers, the runner's starting state, and that the two models agree |
| a WebAssembly back end for the constant-time programs (PLAN 14) | `spec/wasm/` | a semantics of the Wasm subset in Lean core v4.36.0, with a decoder for the binary format, run on the specification's `test/core` at a pinned commit: of the 3,622 commands in the 32 files it uses, 2,789 pass, none fails and 833 are outside the subset; an emitter from the IR to Wasm, proved for every program it accepts to compute what the IR computes, with a trace fixed by the IR's, so `spec/kem`'s constant-time theorems hold for the module, and to give bytes that decode back to the module, and a second emitter that keeps the variables in Wasm locals, with the same theorems (PLAN 14.8); joined with `spec/kem`'s refinement proofs, the key generation, encapsulation and decapsulation modules of ML-KEM-512, -768 and -1024 (71,913, 93,028 and 103,691 bytes for ML-KEM-1024), X-Wing and FrodoKEM-640 return on every input of the right sizes, by an interval analysis checked in the kernel (PLAN 14.7), and give their specifications' outputs, for ML-KEM and X-Wing on inputs whose matrix entries sample within 1,029 SHAKE128 blocks (PLAN 14.5); the other families' modules carry their programs' constant-time theorems; the 57 programs emitted by each emitter, the receiver's prepared-key pairs of ML-KEM and X-Wing (PLAN 16.5) among them, and checked with `wasm-tools`, 837 theorems on the three standard axioms, a review list of 4,100 lines for ML-KEM (`bench/results/2026-12-23-wasm.json`, `12df313`); in Node 22's V8, for both emitters' modules, every ML-KEM and X-Wing vector passes, decapsulation also through the prepared-key pair, and the 54 programs with an interpreter run end as the interpreter does, and on 2026-12-23 the second emitter's ML-KEM-1024 modules take 0.95 to 0.99 times the first's time, 2.25 to 2.84 times that of `kem-ct` compiled to Wasm by rustc, and 15.1 to 17.4 times libcrux's (`bench/results/2026-12-23-wasm-v8.json`, `2026-12-23-wasm-locals-v8.json`, `e49eff1`; `2026-12-23-kem-ct-wasm.json`, `12df313`); the semantics run against V8 on 7,000 modules from `wasm-tools smith`, no difference on 28,612 calls (`bench/results/2026-12-19-wasm-diff.json`, `034a2ce`). Not proved: the return of ten of the other families' modules, the other families' outputs, and anything about the engine's compiler |
| a second reading of FIPS 203 (PLAN 14.6) | `spec/xcheck/` | `KemSpec.MLKEM` against Axiom's FIPS 203 in Lean (AxiomMath/lean-openssl, Apache-2.0, 41 files at a pinned commit, not copied here), run in one Lean program: key generation, encapsulation, decapsulation and the input checks of §7.2 and §7.3 for ML-KEM-512, -768 and -1024 on the liboqs and ACVP vectors, edge cases and 2,000 seeded inputs per parameter set; 168,669 comparisons, no difference, every known answer given by both (`bench/results/2026-12-19-fips203-xcheck.json`, `4a0f3d8`). Not proved: that the two are equal |
| another reading of FIPS 203, proved equal (PLAN 14.10) | `spec/fips203x/` | note 000014 of anthropics/crypto-notes ("Cryptographic standards in Lean, clause by clause", MIT or CC0, fetched at a pinned commit and checked against a lock, not copied here) proved, layer by layer from Keccak-f to Algorithms 16 to 18, to return `some` of `KemSpec.MLKEM`'s key generation, encapsulation and decapsulation for ML-KEM-512, -768 and -1024 on every input of the right lengths whose matrix entries sample within some bound, and `none` exactly when no bound exists; the build fails if a declaration rests on an axiom beyond Lean's three standard ones; the note's 41 files match the lock, the build passes with no warning in the package's own files, and none of the 588 declarations under `Fips203x`, the 15 theorems `Checks/Axioms.lean` names among them, rests on an axiom beyond those three (`bench/results/2026-12-23-fips203x.json`, `12df313`). Not proved: the outer algorithms of section 7 and the input checks, and a Lean statement joining this with the programs' refinement, which meet at the same specification and domain |
| the suites' privacy terms, on VCVio | `spec/vcvio/` | X-Wing's IND-CCA proved from either half and its ANO-CCA from its IND-CCA and a strong form of ML-KEM-768's anonymity, or from ML-KEM-768's anonymity with a plaintext-checking oracle and the collision resistance of ML-KEM's shared-secret derivation, in the classical random oracle model; the route from ML-KEM-768's IND-CCA and the ANO-CCA bound also proved for a first half that fails to decapsulate with probability `delta`, added once to the IND-CCA bound and twice to the ANO-CCA bound, the latter for a second half whose ciphertext does not depend on the receiver's key, as X25519's does not; SAP unlinkability of one payment, of `n` payments to one receiver at `n` times that bound, and of one payment against an adversary who may also ask whether either receiver's scan accepts an announcement whose ciphertext is not the challenge's, its scan queries added to the guessing term, proved for suites in the standard model and for X-Wing's in the random oracle model; the specification's KEMs as suites with a correctness-error bound, and these unlinkability theorems for them: X-Wing's draft-06 over FIPS 203's ML-KEM-768 and X25519 on bytes, proved equal to the hybrid on every input of the right lengths, with SHA3-256 a random oracle and SHAKE256's seed expansion a named pseudorandom-generator term, and ML-KEM-1024's specification and constant-time programs; the ML-KEM and X-Wing programs' IND-CCA and ANO-CCA advantages within `2 eps_dom` and `4 eps_dom` of their specifications', `eps_dom` the probability that some matrix entry needs more than 1,029 SHAKE128 blocks, a named term whose value is cited from FIPS 203 Appendix B; ML-KEM's correctness errors assumed, FIPS 203's rates cited and not proved to bound them, and X25519's correctness on bytes assumed; ML-KEM-768's open anonymity bounded by its IND-CCA, ANO-CCA and rejection pseudorandomness, the last assumed, and both proved on paper by Bao and Pan (ePrint 2026/396); ML-KEM's terms cited; salted FrodoKEM's IND-CCA and its ciphertext-only and key-revealing anonymity from its encryption's IND-CPA, pseudorandom ciphertexts, correctness error and spread, and for FrodoKEM's encryption over matrices mod `q`, with the matrix `A` uniform, the first two from decision LWE and the spread proved, so its IND-CCA and key-revealing anonymity rest on decision LWE and the correctness error, both assumed, classical random oracle model; unlinkability of `n` payments on a pairwise channel whose key is established and uniform, at most two PRF advantages for the whole channel plus `(2 n Q + n (n - 1))/|SS|` for `Q` derivation queries, with no KEM term, and with the channel key derived from an opening payment under a suite's KEM in the standard model, the opening's IND-CCA, ANO-CCA and guessing terms added once, the opening's and the channel's derivations taken as two random oracles; 62 named terms, 51 proved, 9 assumed and 2 defined, and none of the 1,128 declarations on an axiom beyond Lean's three standard ones (`bench/results/2026-12-23-lean-spec-check.json`, `e49eff1`). Not proved: X-Wing's programs as one suite with the seed's expansion, scans over `n` payments, the opening-derived channel key with the combiner as a random oracle, FrodoKEM's expansion of `A` from `seedA` and the transform's correctness, and the quantum random oracle model |
| KEM benchmarks: liboqs 0.16.0, X25519, secp256k1 ECDH | `bench/data/` | measured 2026-11-26 |

### Profiles and the agility part

| Part | Where | Status |
|---|---|---|
| its reference implementation, vectors and behavior tests | `wallet/`, `erc/assets/vectors/` | suites `0x01` X-Wing and `0x03` ML-KEM-1024, both on `kem-ct`, with the candidate `0x02` skipped as unknown (built only behind the `candidate` feature); spending schemes `0x01` and `0x02`; meta-address versions 1 to 3; all nine behavior tests pass, E with a secp256k1 and with a WOTS+ validator (`bench/results/2026-12-23-erc-behaviour-tests.json`, `4e71682`), and 61 crate tests, the scan on prepared viewing keys among them (`2026-12-23-wallet-cargo-test.json`, `4e71682`); vectors generated at `1f12ffc`; X-Wing pinned at draft-06, whose test vectors draft-11 shares |
| the SAP specification, generic in the KEM, with the ERC's lists | `spec/lean/` | Lean 4.36.0, standard axioms only: every payment found and spendable under any deny list, the pause rule, non-interference, both spending schemes, the commitment check; a fourth suite added with 19 lines in one file |
| the cost of hiding the suite id: no id, the ciphertext padded to 1,568 bytes, trial decapsulation | `bench/hidden-suite/` | an entry grows from 1,414 bytes on average to 1,637, and a wallet listing both suites scans another's entry in 773 us, against 412 us for today's entry through the same scanner, which decapsulates on the encoded keys; the wallet's own scan of today's entry, on prepared viewing keys, takes 149 us; none of 20,000 payments missed or misread; the padded bytes still show the suite to two simple tests (`bench/results/2026-12-23-hidden-suite.json`, `4e71682`) |

### Experiments

| Part | Where | Status |
|---|---|---|
| a local chain with EIP-8141 frame transactions | `chain/` | the execution specs at `21f50fe`, behind JSON-RPC |
| KEM swaps in a wallet, scenarios 1 to 8 | `wallet/`, `chain/` | all pass (`bench/results/2026-12-23-wallet-scenarios.json`, `4e71682`) |
| the end-to-end run, prepare to retire | `wallet/src/bin/e2e.rs`, `railgun/e2e-leg.mjs` | all pass, SAP and Railgun on one chain (`bench/results/2026-12-23-e2e.json`, `4e71682`) |
| a KEM swap in Railgun, scenarios 1 to 7 | `railgun/` | all pass, on Railgun's contracts at `36bcf5e`, fetched and never copied |
| a dry run: 100 receivers leave a broken suite | [`kohaku-rs`, `experiment/kem-swap-drill`](https://github.com/4w44h9jckz-boop/kohaku-rs/tree/experiment/kem-swap-drill/crates/kem-swap-drill) | all 17 checks pass: no transaction from the 90 prepared receivers, one each from the 10 others, and the attacker reads the 100 payments made before the deny and none after (`bench/results/2026-12-03-kem-swap-drill.json`, copied from the fork, run at its `4ad502e`; `background/kohaku-drill.md`). A sweep over the ship delay of the backup suite and the canary read interval passes every check in 15 settings and reproduces that run at the defaults; with a read every 100 blocks, 53 of the 153 payments after the last claim go under the broken suite (`bench/results/2026-12-16-kem-swap-drill-sweep.json`, at the fork's `bf04163`). Under its delivery profile, at the fork's `937ed24`, the drill passes those 17 checks and an 18th, that it reproduces the `4ad502e` run outside gas, time and code hashes (`bench/results/2026-12-21-kem-swap-drill.json`). Upstream is MIT; no pull request opened |

### Data

| Part | Where | Status |
|---|---|---|
| ciphertexts already on mainnet: ERC-5564, Umbra, Railgun | `bench/data/` | collected 2026-11-26 |
| per-KEM costs, best and worst | `bench/analysis/` | derived |

## Reproduce

Every script writes a dated JSON file to `bench/results/` with the commit, the command and its
inputs, and never overwrites an earlier one.

- KEM benchmark: build liboqs at tag 0.16.0 (commit `5a1a854`) with its `tests/speed_kem`, then
  `python3 bench/data/bench_kems.py <liboqs-build-dir> 5a1a854 [seconds]`. It also needs OpenSSL
  and a C compiler for `ecdh_speed.c`
- census: `python3 bench/data/fetch_erc5564_announcements.py`, and
  `python3 bench/data/fetch_privacy_ciphertext_census.py umbra` (or `railgun`, `railgun-state`),
  through Blockscout's public API
- costs: `python3 bench/analysis/kem_privacy_costs.py`, then
  `python3 bench/analysis/kem_best_worst_excluding.py bench/results/<kem-privacy-costs>.json Classic-McEliece`
- specification: `cd spec/lean && lake build` with Lean 4.36.0, and `lake env lean Axioms.lean`
  for each theorem's axioms. `python3 spec/check_spec.py [path-to-lake] --swap 75ec0de --privacy --erc-swap 346722b`
  runs both layers, checks the output and the axioms, and records the result
- KEM programs: `cd spec/kem && lake build` with Lean 4.36.0 (core only, no Mathlib), then
  `python3 check.py lake` for the generated files and records. `python3 record.py ...` runs every
  vector check and both C printings and records the result; `python3 rust/record.py <vector root>`
  does the same for `kem-ct` (`spec/kem/REVIEW.md`, "How to check it again")
- local chain: `chain/setup.sh` installs the execution specs (branch `devnets/frames/1`, commit
  `21f50fe`) into a venv, and `chain/test_devnode.py` checks the node
- wallet, in `wallet/` with Rust and the chain's venv: `cargo test --release`;
  `cargo run --release --bin measure` (suites); `cargo run --release --bin scenarios` (the eight
  scenarios); `cargo run --release --bin erc_behaviours` (the draft's behavior tests);
  `cargo run --release --bin e2e` (prepare to retire); `cargo run --release --bin kemdiff -- run 1000`
  (the KEMs against other implementations); `python3 wallet/scripts/differential.py [path-to-lake]`
  (the crate against Lean's trace). `wallet/README.md` lists what each one needs
- hidden suite id: `cd bench/hidden-suite && cargo run --release -- 20000 25 64`, with what the
  wallet's build needs
- checklist kit and descriptors: `python3 checklist/kit.py --acvp <dir> --record <path>` and
  `python3 erc/assets/delivery-descriptor/vectors.py --record <path>` (after `npm ci` in its
  `crosscheck/`); `checklist/README.md` lists what each needs
- records: `python3 audit/check.py` checks that every path, Lean declaration and record the audit
  names exists, that each record passed, and which records ran on files that changed since

## Notes on the data

- the inputs of 2026-11-26 were collected before this repository existed, by the same scripts, so
  their `commit` names the workspace they ran in. The liboqs build path is replaced by
  `<liboqs-build-dir>`
- the timings come from one shared cloud machine (x86-64, 2.10 GHz Xeon), so read them as a scale.
  liboqs ships only HQC's reference implementation, so HQC's times are upper bounds. secp256k1
  ECDH is timed through OpenSSL, and libsecp256k1 is not timed
- the census uses one indexer, Blockscout, without a check against a node. Railgun's count is an
  upper bound read from its commitment tree
- Classic McEliece is measured but left out of the comparison: it has no unconditional anonymity
  proof, so it cannot be a suite for ciphertexts that hide their receiver

## Third-party code

- liboqs (MIT) is fetched by commit (`wallet/scripts/fetch-liboqs.sh`) and built locally
- the execution specs (CC0) are installed by commit into a venv. The ERC-5564 announcer and
  ERC-6538 registry in `wallet/contracts/` are the ERCs' CC0 reference implementations, with only
  their pragma widened
- `erc/eip-5564.md`, `erc/eip-6538.md` and `erc/eip-8441.md` are copies of the ERCs (CC0) from
  ethereum/ERCs at `b336f7b`
- Railgun's contracts carry `UNLICENSED` and are not included: the demonstrations fetch them at
  commit `36bcf5e` for a local deployment. Railgun's engine is MIT
- VCVio and Mathlib (Apache-2.0) are pinned by commit in `spec/vcvio/lake-manifest.json` (VCVio
  `0ac1b41`) and fetched into the ignored `.lake/`

## License

Apache-2.0, see `LICENSE`.
