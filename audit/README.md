# Audit package: from the proofs to the bytes

This folder is for an auditor of the suites draft (`erc/erc-agile-kem-suites.md`) and its
reference implementation. It does not repeat the material in the other folders. In it we say what
the draft and the code claim, where each claim is proved or tested, where one layer meets the next
without a proof, what the results rest on, and where to look first.

Note that nothing is proved or tested in this folder itself: the proofs and tests are in `spec/`
and `wallet/`, and their results are records in `bench/results/`. `background/glossary.md` defines
terms used across the repository.

IMPORTANT: nobody outside this repository has reviewed any of it, and no key that protects real
funds should go through this code before a review.

| File | What it holds |
|---|---|
| `claims.md` | each claim the draft and the code make, with the Lean theorem, the code and the record behind it, and what is missing |
| `seams.md` | the places where one layer meets the next without a proof: paper to Lean, Lean model to bytes, Lean programs to Rust, Rust to machine code, crate to wallet |
| `trust-base.md` | what every result rests on: Lean's kernel and axioms, the pinned libraries, the cited papers, the assumptions stated in Lean, the leakage model, the tools |
| `evidence.md` | every record the claims cite, with its commit, and the commands that re-run them |
| `focus.md` | a checklist ordered by risk, and the open items |
| `check.py` | checks this folder against the repository: paths, theorem names, records and their freshness |

```bash
python3 audit/check.py
```

The script reads files and runs `git`, and builds nothing. The commands that rebuild the proofs
and re-run the tests are in `evidence.md`.

## Scope

In scope:
- the core of the draft (Sections 1 to 9) and the ERC-5564 profile (Section 10), with suites
  `0x01` (X-Wing) and `0x03` (ML-KEM-1024)
- the Lean model of the protocol (`spec/lean`) and of the suites' security (`spec/vcvio`)
- the constant-time KEM programs and their proofs (`spec/kem`), and the Rust printed from them
  (`spec/kem/rust`, crate `kem-ct`)
- the wallet's suites and the code around them (`wallet/src/suites/xwing.rs`,
  `wallet/src/suites/mlkem1024.rs`, `wallet/src/kem.rs`, `wallet/src/sap.rs`,
  `wallet/src/wallet.rs`) and the conformance vectors (`erc/assets/vectors/`)

Out of scope: the post (`POST.md`), `background/`, the benchmarks and census under `bench/data`
and `bench/analysis`, `railgun/`, `chain/` (a test chain), the swap drill, the candidate `0x02`
(built only behind a feature), and the eight other KEM families in `spec/kem`, which no suite uses.

## The layers

```text
 papers: FIPS 203, X-Wing draft-06, HHK17, Maram-Xagawa, CRYPTREC, Bao-Pan
    |  read by a person; cited terms become named assumptions        (seams.md S1)
    v
 spec/vcvio   suites as ERCSuite: IND-CCA, ANO-CCA, unlinkability       proved in Lean, ROM
    |  abstract KEMs; Link*.lean and SpecSuites.lean put spec/kem's ML-KEM
    |  and X-Wing in them, the programs within eps_dom (cited)         (S2)
    v
 spec/lean    the protocol over any KEM: lists, deny lists, scanning   proved in Lean
    |
 standards -> spec/kem/KemSpec   executable specifications            by hand (S3), vectors
    |          spec/kem/KemImpl  constant-time programs               correct and CT proved (S4)
    v
 CT/EmitRust.lean (not verified) -> spec/kem/rust (kem-ct)            tests (S5)
    |  rustc, value barriers                                          memcheck, one input (S6)
    v
 wallet/src/suites -> wallet SAP code -> erc/assets/vectors           tests (S7, S8, S9)
```

## Reading order

For the cryptography (the suites meet Section 2.2):
1. the draft, Sections 2.2 and 3, and Security Considerations, "Anonymity of each suite"
2. `claims.md`, C4 to C8
3. `spec/vcvio/README.md`, the table "Proved, assumed and open"
4. `seams.md`, S1 and S2, and `trust-base.md`, "Assumptions"

For the implementation (the bytes, timing and memory):
1. `claims.md`, C9 to C13
2. `spec/kem/REVIEW.md`, which lists the seven things in the constant-time layer that need a person
3. `spec/kem/rust/README.md`
4. `seams.md`, S4 to S7, and `focus.md`

For the protocol (lists, deny lists, scanning, spending):
1. the draft, Sections 4 to 10
2. `claims.md`, C1 to C3 and C14
3. `spec/lean/PQSAP.lean` and `spec/lean/Lists.lean`
4. `seams.md`, S8 and S9

## Words used for status

| Word | Meaning |
|---|---|
| proved | a Lean theorem, checked by the kernel, resting only on `propext`, `Classical.choice` and `Quot.sound` (and, in `spec/kem`, the listed `bv_decide` lemmas) |
| assumed | a named term in a Lean statement that nothing proves or cites |
| cited | a named term in a Lean statement that a published paper bounds; the paper was read, the proof was not checked here |
| tested | a test or a measurement in a record under `bench/results/` |
| on paper | an argument written in the draft or a README, not checked by a machine |
| open | none of the above |
