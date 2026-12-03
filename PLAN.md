# Plan

This branch holds the plan for this repository. It is never merged into `main` and never opened
as a pull request. The work lands on `claude/ethereum-crops-architecture-d2zzrs`.

Sections 3 to 6 are done. Their claims and what would show them wrong are copied unchanged from
the plan as fixed before the work (`9bf2a1f` on this branch, which also has their full scenario
lists). Sections 8 and 9 are new.

## 1. What the repository shows

A privacy protocol that pays a stranger needs a KEM ciphertext, so its privacy lasts at most as
long as that KEM. The repository shows, with code anyone can run:
- what each KEM costs a privacy protocol, and how many classical ciphertexts already sit in
  Ethereum's history (`bench/`)
- a formal specification of a stealth address protocol (SAP) and a note-encrypting pool, written
  once over a KEM interface, with correctness proved once from the KEM's (`spec/lean/`), and the
  suites' privacy terms as reductions (`spec/vcvio/`)
- that a KEM swap is agile end to end, in a wallet and in Railgun, with nothing changed but the KEM
- an ERC draft for agile KEM suites, with its reference implementation, vectors and tests (`erc/`)

The repository holds KEM agility only. `POST.md` is a copy of the authors' working copy of the
post, and `APPENDIX.md` the draft of its appendix on the dry runs. Both are drafts until the
authors publish them.

## 2. Who does what

| Part | Where | Who |
|---|---|---|
| benchmarks, census, costs | `bench/` | the research side, done |
| specification and privacy layer | `spec/lean/`, `spec/vcvio/` | the build session |
| wallet, local chain, end-to-end run | `wallet/`, `chain/` | the build session |
| the swap in Railgun | `railgun/` | the build session |
| the suites draft, its vectors | `erc/` | the build session |
| the post | `POST.md` | the authors write it; the build session copies it here |
| the appendix | `APPENDIX.md` | the build session drafts it; the authors decide what it links |
| the dry run in the `kohaku-rs` fork | branch `experiment/kem-swap-drill` | the build session |

Posting, filing the ERC, licensing, merging and pull requests upstream are the authors' acts.

## 3. The specification must work first: done

Done when `lake build` succeeds with Lean 4.36.0, the five correctness theorems rest only on
Lean's standard axioms, and the `#eval` lines print `true`, `true`, `true`, `some 42`, `some 42`.

Would show it wrong: a theorem that cannot be proved without an extra axiom, or without a
hypothesis beyond the KEM's (and the AEAD's) correctness.

Result: met at `bfd5809` (`bench/results/2026-11-30-lean-spec-check.json`). The model since grew
the ERC's lists, deny lists, the pause rule, non-interference, both spending schemes and the
version 3 commitment. The latest record, `2026-12-03-lean-spec-check-5.json` at `dee6c33`, passes
all 16 checks on standard axioms only. Privacy, "not covered" in the plan, became section 8's
VCVio layer.

## 4. Swaps in a wallet (`wallet/`): done

Claim: swapping the KEM needs only the new suite's KEM and its correctness test, with the SAP
code and its checked proof unchanged, and falling back on day 0 needs no transaction from the
receiver.

Would show it wrong: a differential trace differs; scenario 2 needs a receiver transaction;
scenario 3 changes code outside the new suite and the suite list; scenario 4 is accepted; scenario
6's forged registry write is accepted.

Result: none of these happened. All eight scenarios pass
(`bench/results/2026-11-30-wallet-scenarios-5.json`, `ced7eea`).
- the suites are the draft's: `0x01` X-Wing and `0x03` ML-KEM-1024. ML-KEM-768 with FrodoKEM-640,
  the plan's second suite, became the draft's candidate at `c43bf11` and is built only behind the
  `candidate` feature
- each suite returned the encapsulated secret on all 10^4 random cases
  (`2026-11-30-wallet-suites-6.json`)
- the differential trace matches Lean's on 364 lines (`2026-11-30-differential-trace.json`)
- envelopes with a 52-byte note: 1,190 bytes (X-Wing), 1,638 (ML-KEM-1024)
- scenario 3 added ML-KEM-1024 with 74 lines in its own file and 1 in the suite list
- scenario 6 in one frame transaction: 10,181,656 gas, against 10,240,208 for three separate ones;
  state gas for the 2,825-byte registry entry dominates both

## 5. The end-to-end run: done

The run's checks are the scenarios' checks, in order, on one chain and one wallet state.

Result: prepare, pay, detect, decide, switch, migrate and retire pass all 19 checks in 52 seconds
(`bench/results/2026-12-01-e2e.json`, `4decb07`). The second suite is ML-KEM-1024, as in section 4.
Registering both suites took 10,178,678 gas and the migration 935,239. The Railgun legs run on the
same chain.

## 6. The swap in Railgun (`railgun/`): done

Claim: Railgun can swap its note KEM to a hybrid post-quantum suite, and swap the post-quantum
half again, with no circuit change and no contract change; only shields to another user need one.

Would show it wrong: scenario 2 or 3 needs a contract or circuit change (a length limit on
`memo`, a check elsewhere in the wallet contract, an event that drops it); scenario 4's altered
envelope verifies; scenario 5 yields a valid proof.

Result: none of these happened. All 30 checks pass on the local chain and on Hardhat at Osaka
(`bench/results/2026-12-01-railgun-scenarios-devnode-2.json` and `-hardhat-2.json`, `9a8836a`).
The fallback was not needed: Railgun's circuit ran.
- per output, the envelope in `memo` adds 1,120 bytes of calldata and 30,271 gas with ML-KEM-768,
  and 9,760 bytes and 269,482 gas with FrodoKEM-640
- proving time is within noise with or without the envelope
- a shield to another user needs a contract change, as expected
- the address with the suite list's keys is 17,420 characters, against the 127 Railgun's engine
  accepts. The draft's 31-byte version 3 commitment keeps it at 177, which today's engine refuses,
  so the address format needs a new version
- the pool trace matches Lean's on 124 lines (`2026-11-30-railgun-differential-trace.json`)

## 7. Rules

- every number is a dated JSON file in `bench/results/` with the commit, the command and the
  inputs, written from a clean worktree
- a mined transaction that a result relies on becomes a fixture, since test networks reset
- keys come from the environment and are never committed or printed
- third-party code keeps its license: fetched by commit where it may not be copied. Railgun's
  contracts are fetched at `36bcf5e` and never copied in
- what would show a claim wrong is fixed in this plan before the work, and not edited after a
  result
- this repository holds KEM agility only, and no file here names a private repository

## 8. Built beyond the plan

| Part | Where | Record |
|---|---|---|
| the suites draft: a core for any privacy protocol, a profile for ERC-5564 | `erc/erc-agile-kem-suites.md` | split at `362d162` |
| conformance vectors | `erc/assets/vectors/` | generated at `1f12ffc` |
| the draft's behavior tests A to F | `wallet/src/bin/erc_behaviours.rs` | `2026-11-30-erc-behaviour-tests-4.json` (`ced7eea`), `-5.json` (`1f12ffc`) |
| the privacy layer: `ERCSuite`, X-Wing's IND-CCA from either half and its ANO-CCA (classical random oracle), key-revealing ANO-CCA from IND-CCA and anonymity from the ciphertext alone, SAP unlinkability for suites in the standard model | `spec/vcvio/` | `2026-12-03-lean-spec-check-6.json` (`6421a1a`) |
| a walk through the proofs for readers new to Lean | `spec/TUTORIAL.md` | |
| the dry run: 100 receivers leave a broken suite | `kohaku-rs` fork, `experiment/kem-swap-drill` | `bench/results/2026-12-03-kem-swap-drill.json` there (`4ad502e`), 17 of 17 checks |
| the appendix on the dry runs | `APPENDIX.md` | its numbers map to records in `notes/erc-and-post.md` |

## 9. Next

### The hybrid's anonymity from its halves

Claim: a hybrid that sends its ciphertexts side by side, in X-Wing's shape, is anonymous from the
ciphertext alone if both halves are, with the combiner a random oracle (Bao and Pan's structure).
With `hybrid_anocca_of_first`, X-Wing's ANO-CCA is then proved rather than cited.

Done when: the theorem is proved in `spec/vcvio/` on Lean's standard axioms only, `xwingSuite`'s
ANO-CCA field is built from it, and `check_spec.py --privacy` records it.

Would show it wrong: the proof needs a hypothesis Bao and Pan do not state, beyond the halves'
anonymity, IND-CCA and the random oracle.

Result, 2026-12-03 (`de9b80a`, recorded in `2026-12-03-lean-spec-check-6.json` at `6421a1a`): done
for X-Wing with the combiner a classical random oracle, with a stronger hypothesis than the claim
names. `XWingROM.xwing_anocca` bounds X-Wing's ANO-CCA by its IND-CCA, twice, and ML-KEM-768's
anonymity with the challenge ciphertext also decapsulated under both keys (`openAnoAdvantage`);
`xwingSuite`'s ANO-CCA field is built from it. The route is `AnoROM.ano_of_ind_wanoR`, not
`hybrid_anocca_of_first`, which is for a PRF combiner in the standard model. Plain anonymity of the
halves does not suffice: a first half that answers every invalid ciphertext with one fixed secret
is anonymous, yet makes X-Wing linkable through one decapsulation query (argued in `XWingANO.lean`'s
header, not machine-checked). So the claim as written here is wrong. Whether it trips the
falsifier is not settled: only Bao and Pan's abstract has been read, so whether their paper states
a hypothesis like `openAnoAdvantage` is not known. ML-KEM's implicit rejection answers with a
pseudorandom secret, so ML-KEM-768 plausibly meets it, but no proof of that is checked. Open: the
standard-model version, and a source for `openAnoAdvantage`.

### SAP receiver unlinkability

Claim: a payment does not reveal its receiver, with the advantage at most twice the chosen
suite's IND-CCA term plus `q/|SS|`, plus its ANO-CCA term, the derivations a random oracle
(`spec/vcvio/Privacy/Unlinkability.lean`).

Done when: the two reductions are VCVio programs and the four game hops are proved, on standard
axioms only, and recorded.

Would show it wrong: the bound needs an assumption beyond the chosen suite's IND-CCA and ANO-CCA,
the random oracle, and the hypothesis that the tweak acts transitively on the spending key.

Result, 2026-12-03 (`6421a1a`, recorded in `2026-12-03-lean-spec-check-6.json`): done for a suite's
KEM in the standard model. `unlinkability` proves

  unlinkAdvantage A <= IND-CCA(redInd true A) + IND-CCA(redInd false A)
                       + 2 (q1 + q2) / |SS| + ANO-CCA(redAno A)

for `q1` and `q2` derivation queries in the adversary's two phases. The IND-CCA hop is made once
per receiver, so there are three reductions, not two, all VCVio programs with no decapsulation
query. The hypotheses are the suite's IND-CCA and ANO-CCA, the random oracle, the query bounds and
`TweakHides`, which `tweakHides_of_transitive` derives from the tweaks acting transitively on the
spending keys, so the falsifier does not fire. `unlinkabilityBound_ofCited` gives the bound on the
suite's own terms for every suite built with `ERCSuite.ofCited`, i.e. ML-KEM-1024's and the toys'.
Not done: X-Wing's suite, the default, whose terms are proved with the combiner as the random
oracle while this game runs the combiner as a function; several payments to one receiver.

### Smaller items

- re-record the behavior tests from a clean worktree: `2026-11-30-erc-behaviour-tests-5.json`,
  the source of the draft's version 3 cost figures, was written from a dirty one at `1f12ffc`
- regenerate the vectors so their headers cite the draft's current section numbers, at the next
  regeneration or before filing
- the non-interference reduction, now on paper, machine-checked

Not covered: the quantum random oracle model. The proofs' oracle is classical, and no text may
call them a post-quantum proof.

### The authors' decisions

- the X-Wing version to pin when the ERC is filed (the crate uses draft-06, whose test vectors
  equal draft-11's)
- publishing the post and the appendix, and whether the appendix links code
- moving the work onto `main`, and any pull request to `kohaku-rs` upstream
