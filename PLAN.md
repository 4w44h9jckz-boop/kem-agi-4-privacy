# Plan

This branch holds the plan for this repository. It is never merged into `main` and never opened
as a pull request. The work lands on `claude/ethereum-crops-architecture-d2zzrs`.

Sections 3 to 6 are done. Their claims and what would show them wrong are copied unchanged from
the plan as fixed before the work (`9bf2a1f` on this branch, which also has their full scenario
lists). Sections 8 and 9 record the work after that plan; later results are in
`STATE-OF-KEM-AGILITY.md` and the directories' READMEs. Section 10 is the plan for what comes next.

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

## 9. After the first plan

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

- re-record the behavior tests from a clean worktree: done, `2026-12-16-erc-behaviour-tests.json`
  at `c3eeb13`, which the draft now cites
- regenerate the vectors so their headers cite the draft's current section numbers, at the next
  regeneration or before filing
- the non-interference reduction, now on paper, machine-checked

Not covered: the quantum random oracle model. The proofs' oracle is classical, and no text may
call them a post-quantum proof.

## 10. Next: enforce the checklist, then the open problems

The report's Section 14.1 lists fourteen steps for a privacy protocol, and its Section 13 the
open problems. The items below run in this order, one at a time, and each starts after the authors
have seen the previous result. What would show each claim wrong is fixed here before the work, as
section 7 asks.

### 10.1 The checklist kit

Claim: of the fourteen steps, 3 to 7, 11 and 12 can be tested against a protocol's own code
through a small adapter; 2, 9 and 10 can be measured from the chain; 8, 10 and 11 can also be
checked against a descriptor of the protocol's KEMs and suites; and 1, 13 and 14 can be declared
with evidence that a script checks for completeness. This repository's wallet and Railgun code
pass the kit.

Parts, in a new `checklist/`:
- descriptors, in the format of 10.8: one per KEM (`descriptors/kems/*.json`), and a delivery
  profile per protocol (`descriptors/profiles/*.json`) with its agility sub-part, which names its
  suites by KEM descriptor id with a role (default, backup, retired) and the implementation each
  runs, with its evidence. The kit checks them (references resolve, a hybrid's level follows its
  components, at most two active suites, the default is a hybrid, every active suite's KEM has
  both claims with a source), asks each adapter for its test receivers' descriptors and checks
  them against their addresses, and drives its tests from them: the KEM inputs of step 11, the
  relabels of step 4, and the adapter's answers compared with the declared sizes and ids
- `steps.toml`: each step's number, its kind (tested, measured or declared) and, for a tested
  step, the checks that must pass, each with its procedure and its pass condition
- vectors for the checks that need no adapter: the envelope's suite binding and an unknown suite
  (step 4), the suite list's encoding (step 6) and the KEM (step 11), taken from
  `erc/assets/vectors/` and the ACVP and X-Wing sets the wallet already uses
- the adapter: generate keys, register, pay, scan, spend, submit a transaction and decapsulate.
  The wallet's is in Rust and Railgun's in JavaScript. The KEM requests take each KEM's own
  inputs, so any implementation that answers them can be compared with the reference, the
  noble-post-quantum copy that `kemdiff` also uses
- `monitor.py` (steps 2, 9 and 10): from an announcer and a registry, the ciphertexts stored and
  added a day, the share of registry entries that list a backup suite, and the receivers per
  suite. It runs on the local chain after the scenarios, and on mainnet's ERC-5564 announcer and
  ERC-6538 registry
- a declaration per protocol, which gives each step's evidence (a path, a record, or "not
  applicable" with a reason), and `check.py`, which refuses a missing step, a path that does not
  exist, or a record that did not pass
- a broken adapter as a control. It leaves the suite id out of the key derivation, derives the
  spending key from the viewing key (ERC-5564's one-key form, so the viewing side can spend),
  ignores the pause rule and denies a suite on one canary, and each flaw must fail the check it
  targets

Done when: the wallet's and Railgun's declarations pass `check.py`; the kit runs both adapters
and the control; a record `bench/results/<date>-checklist.json` holds every check's result; and
the README and the report's Section 14.1 point to the kit.

Would show it wrong: a step listed as tested needs more of the protocol than the adapter exposes
(it then moves to declared, and the result says so); the control passes a check it should fail;
the wallet or Railgun fails a step the report says they meet.

Not in scope: scoring deployed protocols. A team runs the kit on its own code.

Result, 2026-12-16 (`7fa20d7`, recorded in `2026-12-16-checklist.json`): done, with two changes
to the claim. Step 8 is tested too, and step 4 is also checked against the profile. The wallet
passes all 69 of its checks; the Railgun drill passes all 38 of its adapter's, but its adapter has
no registry or canary operations, so steps 7, 9 and 12 moved to its declaration (7 not
applicable, 9 met without a count, 12 open), and its profile fails step 11's descriptor rules
(both hybrids' claims are open, FrodoKEM-640 has no seeded inputs), so step 11 is declared open.
The wallet declares step 12 open: how often a wallet reads the canary is not set. The control
fails the 9 checks its four faults target and passes the other 60. The first run found that
`pq.js` threw a TypeError on a key failing FIPS 203's modulus check; fixed at `cfb3fc0`. The
mainnet count runs apart from the kit (`monitor.py --mainnet --record`), since Blockscout's API
without a key allowed 10 requests before a wait of about 23 minutes. Its record,
`2026-12-16-mainnet-monitor.json` (`e9d8fea`), counts 328 announcements and 16 current registry
entries by scheme id, none under `0x50514147`. `checklist/README.md` documents the kit.

### 10.2 FIPS 203's input checks in Lean

Claim: `ekCheckProg` and `dkCheckProg` (`spec/kem/KemImpl/MLKEM.lean`) return true if and only
if FIPS 203's checks pass, on every input: the modulus check on the encapsulation key (Section
7.2) and the hash check on the decapsulation key (Section 7.3), for ML-KEM-512, -768 and -1024.

Done when: the theorems are proved in `spec/kem/KemImpl/Correct/` on Lean's three standard
axioms, pinned in `Checks/Statements.lean` and recorded by `record.py`; audit claim C12 and the
docs move the input checks from tested to proved.

Would show it wrong: a program's result differs from FIPS 203's check on some input (the
counterexample then goes into the vectors); the proof needs an axiom beyond the three.

Result, 2026-12-16 (`88ae0fc`, recorded in `2026-12-16-kem-ct-families.json`): done, in
`spec/kem/KemImpl/Correct/MLKEMChecks.lean`, pinned in `Checks/Statements.lean`. One change to the
claim: a program's lengths are fixed when it is built, so it reads a key of the right length and
the type checks on the lengths are the caller's. `mlkem_ekCheck` and `mlkem_dkCheck` say that on
a key of the right length the program sets `Mok` to 1 if FIPS 203's modulus check (Section 7.2)
or hash check (Section 7.3) passes and to 0 if not; `mlkem_inputChecks` says that the length
checks followed by the program (`progCheckEk`, `progCheckDk`, written by hand in Lean as
`spec/kem/rust/src/lib.rs` writes them in Rust) return what `checkEncapsKey` and
`checkDecapsInput` return, on every input, for ML-KEM-512, -768 and -1024. The specification is
unchanged. Neither way to show it wrong happened: no counterexample, and the three theorems rest on
Lean's three standard axioms. The record lists 1,555 theorems, none with `sorry`; the same 28
`bv_decide` lemmas and theorems as before are the only ones on a further axiom. Audit claim C12,
the README, the report (Sections 7, 13 and 15), the wallet README and the background note cite it at
`4bdc549`; the Rust printed from the programs is still tested only, and the suites draft's
obligations row waits for the authors.

### 10.3 The cost of hiding the suite id

A measurement, not a claim. The suites' ciphertexts differ in length (1,120 bytes for X-Wing,
1,568 for ML-KEM-1024), so hiding the suite needs padding to the longest as well as dropping the
id.

Done when: the wallet scans envelopes with no suite id, padded to the longest listed ciphertext,
by trying each listed suite; a record gives the bytes per entry and the scan time per entry with
one and with two suites, and checks that every payment is still found and none is misread; the
report's Section 13 item cites it.

Would show the approach wrong: a payment is missed or misread, or decapsulating under the wrong
suite passes the view tag and the AEAD more often than chance.

Result, 2026-12-16 (`0afc608`, recorded in `2026-12-16-hidden-suite.json`; merged and cited at
the branch head after `b76b4a7`): done, in a new crate `bench/hidden-suite/` that uses the wallet
by path, with `wallet/src` unchanged. Two changes to the claim: the padding is to the longest
ciphertext in the suite table, 1,568 bytes, since padding to the longest in the receiver's own
list would show the list, and the KDF binds the whole padded field. An entry grows from 1,414
bytes on average (1,190 and 1,638) to 1,637. With one thread on the shared machine, a wallet
scans an entry that is not its own in 825 us instead of 437 listing X-Wing, 355 instead of 208
listing ML-KEM-1024, and 1,147 instead of 584 listing both (medians over 25 rounds). Neither way
to show the approach wrong happened: all 20,000 payments were found by their receiver under their
suite, and the wrong suite passed the view tag at the rate of chance (40 of 9,984 and 204 of
50,016 trials) and opened no note. Beyond the plan, the padded bytes still show the suite: an
X25519 u-coordinate's top bit is 0 and ML-KEM's compressed values are not uniform, and two simple
tests labeled 10,025 of 10,052 ML-KEM-1024 fields correctly and 179 of 9,948 X-Wing fields
wrongly. Hiding the suite would also need ciphertexts that look alike as bytes; no such encoding
was tried. The report (Sections 6, 13 and 15) and README cite the record; the suites draft's and
the post's caveat wait for the authors.

### 10.4 Registry updates that survive a break of ECDSA

Claim: a frame account whose validator is a hash-based one-time signature (WOTS+ over
keccak256, each signature committing to the next public key) deploys, rotates its key and
replaces its registry entry in one frame transaction on the local chain, and an update signed by
the broken ECDSA key or by a spent one-time key is refused.

Done when: behavior test E runs with this validator as well as the secp256k1 one; a record gives
its gas; `wallet/README.md` and the README's step 7 drop the caveat that the new key is another
secp256k1 key. The draft is not edited without the authors.

Would show it wrong: verification does not fit EIP-8141's VERIFY frame (its gas, or its rules on
state access), or the rotation needs a second transaction.

The choice of WOTS+ over keccak256 is because it verifies with the EVM's own hash; SLH-DSA or
XMSS would carry more keys per account, but SHAKE is not an EVM opcode. The authors may pick
another scheme before the work starts.

Result, 2026-12-16 (`96aa4ea`, recorded in `2026-12-16-erc-behaviour-tests-2.json`; merged at
`99bad15` and cited at `e2df343`): done. `wallet/contracts/WotsValidator.yul` verifies WOTS+
with n = 32, w = 16 and len = 67 over FIPS 205's tweakable hash with keccak256; the devnode puts
it in genesis and `FrameAccount.yul` reaches it by DELEGATECALL, with its secp256k1 paths
unchanged. The account's slot 0 holds a commitment to the current public key, and a VERIFY frame
approves only if the next frame calls `wotsAdvance(next)`, so each approved transaction moves
the commitment. Behavior test E ran with both validators and all 41 checks passed. One frame
transaction of 10,183,356 gas deployed the account, verified the stealth secp256k1 key, rotated
to WOTS+ and wrote the entry; an update signed by the stealth ECDSA key and one signed by a spent
one-time key were refused. A WOTS+ VERIFY frame used 68,405 and 69,909 gas against a 99,900
limit, and the frame that moves the commitment 10,945. Neither way to show the claim wrong
happened, with one bound: the all-zero digest would need 108,805 gas, so a digest exceeds the
limit with probability 6.615e-29, and the wallet then lowers the limit by one and re-signs. Not
handled: a WOTS+ transaction that is dropped or replaced before inclusion leaves its signature
public while the commitment has not moved, so signing again with the same key reuses a one-time
key; the wallet has to rebroadcast the same signed transaction instead of signing a
replacement. The trace rules
are `chain/devnode.py`'s reading of EIP-8141 at execution-specs `21f50fe`; no client mempool
has run it. `wallet/README.md`, the README's step 7, the report, the audit package and the
background notes cite the record. The suites draft is unchanged; a note in
`notes/erc-and-post.md` leaves citing the validator to the authors.

### 10.5 Several payments to one receiver

Claim: for `n` payments to one of two receivers, the unlinkability advantage is at most `n`
times the one-payment bound of `unlinkability` (`spec/vcvio/Privacy/Unlinkability.lean`), by a
hybrid over the payments, with the derivation queries counted over all of them; for suites in the
standard model, and for X-Wing's in the random oracle model.

Done when: proved in `spec/vcvio/Privacy/` on standard axioms only and recorded by
`check_spec.py --privacy`.

Would show it wrong: the hybrid needs an assumption beyond the one-payment theorem's, or a loss
worse than linear in `n`.

Not covered: an adversary who watches scans.

Result, 2026-12-16 (`58bd67e`, recorded in `2026-12-16-lean-spec-check.json`): done, in
`spec/vcvio/Privacy/UnlinkabilityMulti.lean`, 53 new declarations on the three standard axioms.
The adversary sees each payment in turn and may query the derivation oracle in every phase.
Hybrid `k` pays receiver 1 for the first `k` payments; for `i < n` the reduction computes the
other `n - 1` payments from the public keys, and its one-payment game is hybrid `i + 1` or
hybrid `i` as programs (`oneFixed_red`). `multi_unlinkability` bounds the advantage by the sum of
`n` one-payment bounds, and `multi_le_mul` by `n * delta(Q + n - 1)`, where `Q` is the
adversary's derivation queries over all phases and `n - 1` are the reduction's own. The same
holds in the random oracle model (`multi_unlinkabilityR`) and for X-Wing's suite
(`xwingSuite_multi_unlinkability`). Neither way to show it wrong happened: no assumption beyond
the one-payment theorem's, and the factor is `n`. The guessing term `2n(Q + n - 1)/|SS|` has an
`n^2` part from the reduction's derivations, which the claim's "derivation queries counted over
all of them" allows. README, the report, the tutorial and the audit cite it at `d979cf6`; the
suites draft's text waits for the authors.

### 10.6 Salted FrodoKEM's IND-CCA and anonymity

Claim: in the classical random oracle model, `saltedFO` (`spec/vcvio/Privacy/SaltedFO.lean`) is
IND-CCA and anonymous from the ciphertext alone if the public-key encryption under it is IND-CPA,
`delta`-correct and `gamma`-spread and its ciphertexts are pseudorandom. With `saltedFO_ano`
this gives its key-revealing anonymity too.

Done when: both terms are proved in `spec/vcvio/` on standard axioms only and recorded; the
candidate suite's terms are built from them; the report's Sections 7 and 13 change.

Would show it wrong: the proof needs a hypothesis beyond these four.

Size: the largest item. It may take several sessions and land in stages, IND-CCA first.

Result so far, 2026-12-16 (`963c4d1`; merged with 10.5 at `6d13f15` and recorded there in
`2026-12-16-lean-spec-check-3.json`, every check passing): not done. The first step toward
IND-CCA is proved, in `Privacy/SaltedFOSim.lean` and `Privacy/SaltedFODecaps.lean` with tools in
`Privacy/FOTools.lean`. `SaltedFO.decaps_sim` says that at a key pair where decryption of an
encryption with uniform coins fails with probability at most `delta` and encryption hits any fixed
ciphertext with probability at most `gamma`, decapsulation answered from the random oracle's table
without the encryption's secret key is within `delta * (qG + qD) + gamma * qD` in total variation,
for a program with `qG` oracle queries at `(pk, u, salt)` points and `qD` decapsulation queries;
`SaltedFO.decaps_sim_kg` averages it over key generation, with `delta` the expected correctness
error. It uses only two of the four hypotheses so far, and none beyond them. Still to do: link
VCVio's IND-CCA game for `saltedFO` to the simulated program; the challenge hops, with terms
`qG/|Msg|` and `qH/|Seed|`; the reduction to the encryption's IND-CPA; ciphertext-only anonymity
from the simulation for both keys and ciphertext pseudorandomness; then `saltedFO_ano` and the
suite's terms. README, the report (Section 7), the tutorial and the audit cite the record at
`41ebae5`; suite `0x02` stays held.

Stage 2, 2026-12-16 (`bed0452`, recorded in `2026-12-16-lean-spec-check-4.json`, every check
passing; merged at `90357d4` with the spec files unchanged, cited at `a45d416`): IND-CCA is
proved, in `Privacy/SaltedFOCCA.lean`. `SaltedFO.saltedFO_indcca` bounds the IND-CCA advantage
of an adversary whose two phases make `qG1`, `qH1`, `qD1` and `qG2`, `qH2`, `qD2` queries by
`2 * (delta * (qG1 + 1 + qG2 + qD1 + qD2) + gamma * (qD1 + qD2)) + 2 * (IND-CPA(cpaRed B) +
(qG1 + qG2) / |Msg| + (qH1 + qD1 + qH2 + qD2) / |Seed|)`, with IND-CPA the encryption's one-time
IND-CPA with uniform coins, defined locally in VCVio's shape since VCVio's own module is not
built in the pinned packages, and `cpaRed` a program that answers the oracle and decapsulation
from the table without the secret key. It uses three of the four hypotheses and none beyond
them. Not done: ciphertext-only anonymity. Running the one-key simulation under both keys fails
at the second step, since a program cannot read the oracle's table, and a program that logs its
own queries misses the other handler's entries when the two public keys are equal; the routes
left are a two-key `decaps_sim` or a public-key collision term, then the anonymity game's
challenge hops and ciphertext pseudorandomness. Bounding `saltedFO_ano`'s IND-CCA terms with the
new theorem needs query bounds for `redANOR`'s phases, not written, and no salted FrodoKEM suite
exists in `spec/vcvio`, so no suite terms are built and suite `0x02` stays held. README, the
report (Section 7), the tutorial, the notes and the audit cite the record.

Result, 2026-12-16 (`8e42584`, recorded in `2026-12-16-lean-spec-check-5.json`, every check
passing; merged at `19b7a54` with the spec files unchanged, cited at `225c3a3`): the claim holds,
with no hypothesis beyond the four, so the way to show it wrong did not happen. In
`Privacy/SaltedFOANO.lean`, `SaltedFO.saltedFO_wano` proves ciphertext-only anonymity and
`SaltedFO.saltedFO_ano_bound` the key-revealing ANO-CCA with all three of `saltedFO_ano`'s terms
bounded, in the classical random oracle model. The route was neither of the two stage 2 named:
`AnoROM.hopR` turns each fixed-bit anonymity game into an IND-CCA game against `redANOR b A`,
which decapsulates under the other key itself, so every hop is about one key pair; the challenge
then becomes uniform through the decapsulation simulation, the fresh-challenge hop and a
reduction `prctRed` to the encryption's pseudorandom ciphertexts, and with a uniform challenge
the game does not depend on the bit (`anoExp_rnd`, by `rfl`). Pseudorandom ciphertexts also give
IND-CPA (`cpa_le_prct`). `red_boundG`, `red_boundH` and `red_boundD` derive the reduction's query
bounds from the adversary's, each decapsulation under the other key adding one query to each
oracle. One part of done-when is not met: no candidate suite's terms are built, since an
`ERCSuite` needs a perfectly correct core KEM and `saltedFO` is only `delta`-correct. Open: the
four properties for FrodoKEM's LWE encryption, the QROM, the transform's correctness, and the
model's simplifications (one oracle for both SHAKE calls, coins given directly, the public key
for its hash). The report's Sections 6, 7 and 13 changed; suite `0x02` stays held in the report,
and whether this meets the suites draft's Section 2.2 is left to its authors
(`notes/erc-and-post.md`).

### 10.7 How fast a backup suite reaches wallets

A measurement, not a claim: in the 100-receiver drill, how many payments are still made under a
broken suite when wallets take a given time to ship the backup suite and read canaries at a given
interval.

Done when: the drill takes both as parameters; a record gives the share of payments under the
broken suite for a few settings; the report's Section 13 item cites it. With no delay and a read
every block, the result must equal today's drill. The fork is attached only when this item
starts.

Result, 2026-12-16 (the fork's `bf04163`, recorded in `2026-12-16-kem-swap-drill-sweep.json` and
committed there at `8ef8ce7`, pushed to `experiment/kem-swap-drill`; copied and cited here at
`13ffd48`): done. The drill takes `--ship-delay` and `--read-interval`, plus `--until-shipped
refuse|pay`, which the plan did not name: under the wallet's own rule a read denies the broken
suite and a wallet with no other suite refuses, so a late backup delays the switch without adding
payments under the broken suite, and `pay` models a wallet that keeps paying until its backup
ships. A run with a fixed seed over delays 0, 10 and 100 and intervals 1, 10 and 100 (15
settings, `pay` at delay 0 being the same run) passed every check on a clean tree. With no delay
and a read every block, an 18th check found no difference from the `4ad502e` record outside gas,
wall-clock time and code hashes. Under `refuse`, 0, 3 and 53 payments after the last claim went
under the broken suite for a read every 1, 10 and 100 blocks, at any delay; a backup 100 blocks
late left 90 attempts to prepared receivers refused and the last receiver paid 210 blocks after
the claim instead of 110. Under `pay`, a backup 100 blocks late gave 100 such payments with a read
every block. The prepared receivers sent no transaction in any setting, and the attacker read
every payment under the broken suite and none under X-Wing. The counts hold at one payment per
block with four senders and one delay for every wallet. The README, the report (Sections 10.3,
13 and 15) and `background/kohaku-drill.md` cite the record.

### 10.8 A delivery descriptor ERC, with KEM agility as its sub-part

Claim: everything a sender needs to deliver a ciphertext to a receiver fits in one descriptor,
built from modules that do not depend on each other's choices. That is the channel description
`desc` of the privacy kit (`background/pq-privacy-kit.md`, "Where the KEM sits"), whose hash the
address carries. KEM agility (suite ids, the receiver's order, the binding of the id, deny lists,
canaries, the pause rule) is one sub-part, so a protocol with one KEM uses the descriptor without
it.

Parts:
- KEM descriptors: one JSON document per KEM, with its name and specification (with version), its
  kind (a primitive, or a hybrid with its components by id and its combiner), its NIST level (for
  a hybrid, the lowest of its post-quantum components'), its sizes, the lengths and forms of its
  seeded inputs, and its input checks. Its id is the keccak256 of that part's canonical encoding
  (RFC 8785). Security claims (property, model, status, source) annotate it outside the id
- the delivery descriptor, in two layers. A profile, shared by a protocol's receivers: the
  notification channel (a log on the ledger, a field of the protocol's own event, or a channel
  off the ledger), the envelope's layout, the note encryption, the one-time address derivation,
  and how the address commits to the receiver's part. The receiver's part: the profile's id, the
  receiver's keys per suite (each naming a KEM descriptor), its spending keys, and the commitment
- the agility sub-part, in the profile: the suite id's width and binding, reserved and
  experimental ranges, what a receiver does with an unknown suite, the limit on active suites,
  roles (default, backup, retired), and the deny, canary and pause rules; in the receiver's part,
  the ordered list. The suites draft's meta-address (versions 1 and 2) and its version 3
  commitment are encodings of the receiver's part under the ERC-5564 profile
- the checklist kit (10.1) carries the first descriptors that follow it: the KEM descriptors, the
  wallet's and Railgun's profiles, and each test receiver's part, which the kit checks against
  the address the adapter gives
- vectors: the canonical encoding and id of each KEM descriptor and profile

Done when: the draft is written with its JSON schema; the kit's descriptors validate against it;
each adapter's receivers give a descriptor whose keys, order and commitment match their address;
the ids are recorded with the vectors.

Would show it wrong: something a sender of the wallet or of Railgun needs that the descriptor
cannot state without naming the protocol in a module; two encodings of one KEM or profile with
different ids.

Order: after 10.1. The suites draft is edited only after the owner approves this item's text, and
filing either draft is the owner's act.

Result, 2026-12-16 (`7da2bb4`, recorded in `2026-12-16-delivery-descriptor.json` and
`2026-12-16-checklist-2.json`; docs at `d6d045e`): done, with three changes to the parts. The
receiver's part has no id of its own: a receiver is named by its address, and the part only has
to match it. The rules are in two sets: the draft's validity rules, for any descriptor, and the
kit's step rules (4, 8, 10 and 11), for an adapter's profile only. A third profile,
`railgun-v1.json`, names one KEM by id and has no agility part, so the draft is shown without it.
The draft is `erc/erc-delivery-descriptor.md`, with three JSON schemas (draft 2020-12) and
`vectors.py` under `erc/assets/delivery-descriptor/`. Neither way to show the claim wrong
happened. No field of the format names a protocol; Railgun's binding, memo and address forms are
values in its profile. A reformatted copy of the X-Wing descriptor and of the wallet's profile
each gives the original id, and an independent JavaScript check (canonicalize 2.1.0,
@noble/hashes 1.8.0, ajv 8.17.1) gives the same canonical bytes and ids as `kitlib.py` and
jsonschema 4.26.0. All 8 KEM descriptors and 3 profiles meet the draft; the 5 receivers' parts
under the ERC-5564 profile match their meta-addresses; 20 of 20 invalid descriptors are rejected,
8 of them by the schemas, and the two validators agree on which. The profiles' ids: wallet
`0xc3f9d371...69c3`, Railgun `0x23847207...b7ee`, Railgun v1 `0x41da2f55...fa7b`. In the kit, the
wallet's profile passes all 12 step rules and Railgun's 7, failing the same five under step 11;
the wallet passes 69 of 69, the control 60 of 69 (only its targets fail), and the drill 38 of 38.
The suites draft is unchanged and waits for the owner's approval of this item's text.

Result, 2026-12-21 (follow-up, `aaca684` to `0e48f99`; recorded in
`2026-12-21-delivery-descriptor.json`, `2026-12-21-descriptor-lean.json`,
`2026-12-21-experiments-under-profiles.json` and `2026-12-21-checklist.json`): the owner approved
this item's text and chose two ERCs. `erc/erc-delivery-descriptor.md` is the base, and
`erc/erc-agile-kem-suites.md` requires it and defines the agility part as an extension (its Section
12). A profile makes one delivery choice: `kem`, `channel`, or a member that an extension defines.
The gaps of `notes/descriptor-gaps.md` are closed in the drafts: a notification in parts with
pointers between fields (ERC-BBBB's blob form), the `channel` choice (ERC-WWWW's memos and the
wallet's scenario 8), options at `address.option` or `channel.consent_option` (ERC-KKKK), retention
in Security Considerations, and profiles for ERC-8441 at both parameter sets, its blob form, the
scheme 5 channel and scenario 8. The contradictions and open readings that the Lean specification
and the kit found are settled in the text: prefix-free address forms, the commitment in the
receiver's part if and only if the address has one, keccak256 commitments, unlisted and reserved
suites, `retired`, the lists' id widths, `max_active_suites`, `experimental_ids`,
`mandatory_suites`, and claims on a profile. The rules that fix what the bytes mean are MUSTs with
vectors; the operational steps (canary reads, rollout, pausing) are guidance in Security
Considerations, and the kit is cited for information only. The kit's 11 KEM descriptors and 8
profiles meet both drafts, and the 34 valid and 89 invalid cases of the two vectors files read as
they should under `kitlib.py`, jsonschema and the JavaScript cross-check. The Lean specification
(`spec/descriptor/`) agrees with `kitlib.py` on all 562 cases. Its first run found two places where
`kitlib.py` read Section 1 more loosely than the draft, a member name outside ASCII and a lone
surrogate; both are fixed in `kitlib.py`, the draft's text and the vectors. The experiments that
send a ciphertext were re-run at `4a307a8` under the profiles' current ids, and all 561 items read
as expected; test D's crafted 2-byte sealed notes now read as invalid, as the test expects. The
kit's results are those of 2026-12-17: the wallet 74 of 74, the control 65 with its 9 targets
failing, the drill 43 of 43, and 18 of 20 mutant runs caught with 2 not applicable. The profiles'
ids: wallet `0xa7b7e4e4...ef50`, Railgun `0xd227cf57...b1cb`, Railgun v1 `0x4455f051...613d`, the
drill `0xfbf2312e...507f`. Not re-run: the mainnet monitor, since Blockscout answered with a bot
check (HTTP 403), so its 2026-12-17 record stays stale for `kitlib.py`. The drill's 2026-12-21
record is committed in the fork's local clone at `09ef1ee`, which is not pushed. Open: scenario 8's
code does not name its profile yet; ERC-8441's two parameter sets share `schemeId` 3 and are told
apart by length; the retention rule is text only.

## 11. The open problems that can be worked on here

The report's Section 13 lists the open problems. The items below need no one outside the
repository; the others need a released implementation, a proof model VCVio lacks (the quantum
random oracle model), a change to Ethereum or to Railgun, or the authors. The owner asked for all
of them at once (2026-12-17), so 11.1 to 11.5 run at the same time where they touch different
files; 11.1's stages run in order.

Combined record, after 11.1 to 11.4 and 11.6 merged: `bench/results/2026-12-17-lean-spec-check-2.json`
at 654aeb8, every check passed, 61 privacy terms (50 proved, 9 assumed, 2 defined), none of the
1,070 declarations on an axiom beyond Lean's three standard ones. The root README, the report,
`audit/` (its `check.py` all present and current), `spec/vcvio/README.md`, `spec/TUTORIAL.md`,
the wallet README and the background notes cite it and state these results.

### 11.1 The specification's KEMs in the privacy proofs

The privacy theorems (`spec/vcvio`) are about abstract KEMs, and the correctness theorems
(`spec/kem`) about the specification's byte functions. No theorem says they are the same KEMs.
Every X-Wing theorem also asks for its first half to be perfectly correct (`hM : M.Correct`), and
so does the suite type. ML-KEM has rare decryption failures, so with the specification's ML-KEM
put in, that hypothesis is almost surely false and the theorems say nothing about it.

Claim: the privacy bounds hold for the specification's ML-KEM and X-Wing and for the programs
proved to refine them, with each remaining gap a named term or a named hypothesis of the
statement.
- (a) transfer. `spec/vcvio` imports `spec/kem` by path, with `spec/kem` unchanged. For two KEMs
  that agree on every key generated from coins in a set `Good`, and on every encapsulation and
  decapsulation under those keys, the IND-CCA advantages differ by at most `Pr[coins outside
  Good]` for every adversary, the ANO-CCA advantages by twice that, and the correctness errors by
  that. So the programs (`progMLKEM p`, `progXWing`) inherit every bound proved for the
  specification (`MLKEM.det p`, `XWing.det`) plus `eps_dom`, the probability that key
  generation's matrix seed leaves the domain of `mlkem_refines`. Its value is cited from FIPS 203
  Appendix B and is not proved here.
- (b) correctness error. The route from ML-KEM-768's IND-CCA to X-Wing's IND-CCA, and the ANO-CCA
  theorem built on it, hold for any second KEM (X25519 on bytes as RFC 7748 writes it included)
  and for a first KEM whose correctness experiment fails with probability `delta`, with `delta`
  added to the bounds; the present theorems are the case `delta = 0`. A suite type with a
  correctness error carries them. The route through X25519's strong Diffie-Hellman stays over a
  prime-order group.
- (c) X-Wing's specification. `XWing.det` is that hybrid with first half `MLKEM.det mlkem768`,
  second half X25519 on bytes and combiner SHA3-256 over X-Wing's label and input order, after
  key generation expands the seed with SHAKE256. Its IND-CCA and ANO-CCA, with SHA3-256 a random
  oracle, then rest on ML-KEM-768's IND-CCA and open anonymity (cited, as now), `delta` (cited),
  SHAKE256's expansion as a pseudorandom generator (an advantage term), the guessing terms, and
  for the programs `eps_dom`. X25519 enters only the correctness field, as the hypothesis that
  the two Diffie-Hellman computations agree on honest keys (RFC 7748; this repository does not prove it).
  ML-KEM-1024's suite is built on `MLKEM.det mlkem1024` the same way.

Would show it wrong: a privacy bound that still needs a hypothesis false for ML-KEM; a byte of
`XWing.det` that the hybrid does not produce; a transfer that needs a term not named above; a
`sorry` or an axiom beyond Lean's three.

Order: (a) and (b) at once, then (c).

Result for (a), and the factorization from (c): proved, with the advantage bounds twice those
claimed; merged at d46d4af. `spec/vcvio` now requires `spec/kem` by path, with `spec/kem`
unchanged. `Privacy/Link.lean` proves that two core KEMs that agree on a set `Good` of
key-generation coins have IND-CCA and ANO-CCA games within `eps` and `2 eps` in total variation,
`eps` the probability of coins outside `Good`, so the probabilities of winning differ by at most
those amounts (`ind_etv`, `ano_etv`). VCVio's advantage is the bias `2 |Pr[win] - 1/2|`, so the
advantages differ by `2 eps` and `4 eps` (`ind_transfer`, `ano_transfer`), and the factor 2 cannot
be removed in general; the correctness errors differ by `eps` (`corr_transfer`). From
`RefinesOn` and a domain that key generation keeps, `refines_ind`, `refines_ano` and
`refines_corr` give the same for a program against its specification. `LinkMLKEM.lean`
instantiates them for ML-KEM-512, -768 and -1024 (`mlkem_ind`, `mlkem_ano`, `mlkem_corr`, within
`2`, `4` and `1` times `mlkemEpsDom p`) and `LinkXWing.lean` for X-Wing (`xwingEpsDom`); the
output lengths and the domain's closure are proved, so no adapter is needed. `eps_dom` is a
named term, cited from FIPS 203 Appendix B (each entry needs more than 5 blocks with probability
at most 2^-261, and the programs allow 1029). `LinkXWing.lean` also proves that `XWing.det` is
`hybridFn` with first half ML-KEM-768's specification, second half X25519 on bytes (key pair
`(X25519(x, 9), x)`) and combiner SHA3-256 over X-Wing's input order and label, the seed's
SHAKE256 expansion giving both halves' coins (`xwing_keyGen_eq_hybrid`, `xwing_encaps_eq_hybrid`,
`xwing_decaps_eq_hybrid`, with `append_extract` for every input of the right length). Left for
(c): the step from this byte-level hybrid to `hybridRO`, on which the X-Wing theorems are proved,
and the bounds for the specification's core KEMs themselves.

Result for (b): proved, with one hypothesis added to the ANO-CCA route; merged at 98ec200.
`KEM.corrErr` is the probability, over uniform key-generation and encapsulation coins, that
decapsulation misses the encapsulated secret. `XWingErr.hyb_indcca_of_first` bounds the hybrid's
IND-CCA, for any second KEM, by the first half's IND-CCA plus `mlHit` plus `corrErr`, once and
with no factor for the number of queries, since every decapsulation query that reuses `c1*` reads
the one value `decaps(c1*)`. `XWingErr.hyb_anocca_of_first` bounds ANO-CCA the same way with
`2 * corrErr` and the open-anonymity term, but only for a second KEM whose ciphertext does not
depend on the public key (`KEM.CtIndep`): without it the statement is false, since a second
ciphertext that contains its public key makes the hybrid linkable whatever the first half is.
X25519 on bytes has that property (`dhKEM_ctIndep` proves it for the module model). The present
theorems are the instances at `delta = 0` (`xwing_indcca_of_mlkem'`, `xwing_anocca'`).
`ERCSuiteErr` carries a bound `corrErr <= corrBound`; `xwingSuiteErr` is X-Wing's suite on it with
bound `delta1 + delta2`, and `mlkem1024SuiteErr` ML-KEM-1024's. `SeedPRG.lean` adds the hops from
seeded to uniform key-generation coins: `2 * prgAdvantage` for IND-CCA and twice two such terms
for ANO-CCA. Still under perfect correctness: the X25519 route, `OpenAno.lean`'s bound on the
open-anonymity term, and the unlinkability theorems on `xwingSuite`, which (c) moves to
`xwingSuiteErr`.

Result for (c): proved, with one term added to X-Wing's correctness bound; merged at 1662852.
`Privacy/SpecSuites.lean` proves that X25519 on bytes has a ciphertext independent of the key
(`x25519KEM_ctIndep`) and builds the suites as `ERCSuiteErr`s. `xwingSpecSuite` is ML-KEM-768's
specification with X25519 on bytes, SHA3-256 as the random oracle and key generation from the
32-byte seed by SHAKE256; with the oracle answered by SHA3-256 its algorithms are `XWing.det`'s
(`xwingSeeded_keyGen_spec`, `xwingSeeded_encaps_spec`, `xwingSeeded_decaps_spec`). Its
correctness bound is `delta1 + delta2` plus SHAKE256's advantage against a correctness check
(`prgAdvantage_xwingSeedG`): `delta1` bounds ML-KEM-768's error over uniform `d || z`, and a
generator whose outputs all fail to decapsulate would leave it small. Its IND-CCA and ANO-CCA
fields rest on ML-KEM-768's IND-CCA and open anonymity (cited), the PRG term, the guessing term
and `delta1`. `mlkem1024SpecSuite` and `mlkem1024ProgSuite` are ML-KEM-1024's specification and
programs, the programs' fields the specification's advantages plus `2 eps_dom` and `4 eps_dom`
and their correctness bound `delta + eps_dom`; `xwingProg_indcca` and `xwingProg_anocca` bound the
hybrid on ML-KEM-768's programs the same way. The unlinkability theorems never used the suite's
correctness field, so `UnlinkabilityErr.lean` and `UnlinkabilityScanErr.lean` carry the
one-payment, n-payment and scan-oracle theorems to `ERCSuiteErr`, and `UnlinkabilitySpec.lean`
applies them to these suites. Not done: X-Wing's programs as one suite with the seed's expansion
(`xwingProg_*` take independent coins for the halves), and the values of `delta`, `eps_dom` and
the PRG term, which stay cited or named.

### 11.2 Unlinkability against an adversary who watches scans

Claim: the one-payment unlinkability bound (`unlinkability`, and `UnlinkROM.xwing_unlinkability`
for X-Wing) still holds when the adversary may also ask, for either receiver and any announcement
whose ciphertext differs from the challenge's, whether that receiver's scan accepts it. The
reductions answer through the KEM games' decapsulation oracles, and the guessing term counts the
scan queries: `2(q1 + q2 + qs)/|SS|`. This models a scanning server, or anyone who sees which
announcements a wallet acts on. The challenge ciphertext is refused, as in a CCA game; a receiver
that acts on the payment itself shows that it is the receiver.

Would show it wrong: a scan query the reductions cannot answer without the challenge secret key
other than the refused ones; a term beyond the IND-CCA, ANO-CCA and guessing terms.

Result: proved, merged at ac4fe8e. `UnlinkScan.scan_unlinkability` in
`spec/vcvio/Privacy/UnlinkabilityScan.lean` gives `IND-CCA(redIndS true) + IND-CCA(redIndS false)
+ 2(q1 + q2 + qs1 + qs2)/|SS| + ANO-CCA(redAnoS)`, with `qs1` and `qs2` the scan queries in the
two phases; every scan is allowed before the challenge, and scans of the challenge ciphertext are
refused after it. `redIndS b` answers receiver `b`'s scans with its decapsulation oracle and the
other receiver's with a key pair it generated; `redAnoS` answers all scans with its decapsulation
oracle. `UnlinkabilityScanROM.lean` proves the same in the random oracle model
(`scan_unlinkabilityR`) and for X-Wing's suite (`xwing_scan_unlinkability`,
`xwingSuite_scan_unlinkability`, the latter still under `hM : M.Correct`, which 11.1b removes).
All rest on propext, Classical.choice and Quot.sound. Not done: scans over `n` payments.

### 11.3 Salted FrodoKEM's encryption from LWE

Claim: for FrodoPKE over matrices mod `q`, with its coins the uniform 16-bit strings the sampler
maps to the error distribution `chi` and the matrix `A` uniform (FrodoKEM's own security argument
treats its generation from `seedA` as ideal), IND-CPA and pseudorandom ciphertexts (PRCT) are
each at most the sum of two decision-LWE advantages: the public key with `nbar` secrets, and the
ciphertext with `mbar` secrets over the matrix `[A | B]`. The `gamma`-spread is at most `chi`'s
largest probability to the power `mbar * n`. With 10.6's `saltedFO_indcca` and
`saltedFO_ano_bound`, salted FrodoKEM's IND-CCA and ANO-CCA in the classical random oracle model
then rest on decision LWE and `delta` alone; `delta` is cited from the FrodoKEM specification.

Would show it wrong: a hop that needs more than decision LWE (LWE with a non-uniform matrix, or a
leftover-hash argument); a `gamma` bound that fails for FrodoKEM-640's parameters.

Result: proved, with more terms than claimed; merged at 239403c. `Privacy/FrodoPKE.lean` models
FrodoPKE over `ZMod q` with `A` uniform, the sampler and `Encode`/`Decode` as parameters, and
states decision LWE (`lweAdvantage`) with secrets and errors from `chi`; `Privacy/FrodoLWE.lean`
proves the hops. PRCT takes three LWE terms, not two: its experiment with a uniform ciphertext
keeps the real key, so after the ciphertext hop a second key hop returns to it (`prct_le_lwe`).
IND-CPA takes four: a key hop and a ciphertext hop for each message, because `cpaAdvantage` is the
distance between the two messages' experiments, twice `|Pr[b' = b] - 1/2|` (`cpa_le_lwe`). Both
LWE instances have a uniform matrix: `n` samples and `nbar` secrets for the key, and `n + nbar`
samples and `mbar` secrets over `[A | U]` for the ciphertext once the key is uniform, so no
leftover-hash step. The spread holds as claimed (`enc_spread`); the largest probability of `chi`
is that of 0, 9288/65536, 11278/65536 and 18286/65536 for FrodoKEM-640, -976 and -1344 (counted
over the 65536 inputs of `Sample`, not proved in Lean), so `gamma` is below `2^-14432`,
`2^-19822` and `2^-19800`. `saltedFrodo_indcca` and `saltedFrodo_ano` then bound salted
FrodoKEM's IND-CCA and key-revealing ANO-CCA by decision-LWE advantages, `delta` (a hypothesis,
cited as `2^-138.7`, `2^-199.6` and `2^-252.5`) and the query terms, in the classical random
oracle model. Not done: `delta`, the expansion of `A` from `seedA`, the transform's correctness,
and the quantum random oracle model.

### 11.4 FrodoKEM's programs proved correct

Claim: the constant-time programs for FrodoKEM (`KemImpl/Frodo.lean`) refine `KemSpec.Frodo`
(salted FrodoKEM) on every input of the right lengths, for the parameter sets the programs
cover, with no domain condition, since FrodoKEM's sampling has no rejection loop. The proofs
reuse the sponge and loop proofs. FrodoKEM becomes a second family whose code is proved correct.

Would show it wrong: an input on which program and specification differ; a domain restriction
the proof cannot do without.

Result: proved for the six SHAKE parameter sets; merged at ac6d61c.
`KemImpl.Correct.frodo_refines` (`spec/kem/KemImpl/Correct/FrodoKem.lean`) states that
`progFrodo p` refines `Frodo.det p` (`KemSpec/FrodoRefine.lean`) on `Domain.all` for
FrodoKEM-640, -976 and -1344 with SHAKE, salted and ephemeral, on Lean's three standard axioms;
`Checks/Statements.lean` pins it. No input where program and specification differ, and no domain
restriction. The AES sets are not covered: the AES-128 program has no correctness proof, and the
key-generation and `S' A + E'` loop lemmas assume SHAKE's rows of `A`. Record
`bench/results/2026-12-17-kem-ct-families.json` at 6e82634: every check passed, 1,798 theorems,
none with `sorryAx`, 28 on `bv_decide`'s axioms as before.

### 11.5 The generated crate on WebAssembly

Claim: `spec/kem/rust` (kem-ct), the Rust printed from the proved programs, builds for
`wasm32-wasip1` unchanged and gives the same outputs as on x86-64 on all its test vectors and on
10,000 random inputs per suite, run under Node's WASI. Timings are recorded. Constant time on
WebAssembly is not claimed: the engine's compiler is outside the model.

Found when starting: most of this was already done. `spec/kem/rust/record.py` builds the crate's
tests for `wasm32-wasip1` and runs them in Node, and its record `2026-12-15-kem-ct-rust.json`
(`c722a44`) passes the vectors, the Lean interpreter's outputs and 1,000 random rounds per suite
against libcrux there. What remains is the 10,000 rounds compared with the native run, and the
timings; `spec/kem/rust/wasm_record.py` does both, run once the machine is idle.

Would show it wrong: a vector or random case that differs; a change needed to the generated code.

Result: holds, record `bench/results/2026-12-17-kem-ct-wasm.json` at b468a32 on an idle machine.
The differential test, built for wasm32-wasip1 with no change to the generated code, passes
10,000 random rounds per suite against libcrux in Node's WASI and natively with the same seed, and
the two print the same lines. Timings, one run each: WebAssembly takes 3.17 to 3.72 times native
time for ML-KEM and 9.19 to 17.8 for X-Wing; without the barriers, 1.33 to 1.59 for ML-KEM and
1.57 to 4.33 for X-Wing; libcrux 2.24 to 3.83 and 4.34 to 5.62. Thus the barrier
(`core::hint::black_box` there) is most of the cost on WebAssembly. README:
`spec/kem/rust/README.md`, "On WebAssembly".

### 11.6 Unlinkability of payments on a pairwise channel

A pairwise channel replaces the KEM in every payment after the first. Alice and Bob hold a 32-byte
channel key `k`; the secret of payment `i` on a stream with label `L` is
`s_i = SHA256(L || k || u128be(i))`, and the payment's tweak and view tag are derived from `s_i`
as they are from a KEM's shared secret. The counter is never published, and a sender never reuses
one. This is the pairwise channel of the public pq-stealth-scheme5-public drafts, and the
"Pairwise seeds" of `background/pq-privacy-kit.md`. How the key is established is out of scope:
the theorem takes it as a hypothesis.

Claim: in a game where the adversary sees both receivers' meta-addresses, then `n` payments on a
channel to the receiver a hidden bit picks, at distinct (label, counter) pairs of its choice, and
guesses the bit, with `k` uniform and independent of everything else it sees, its advantage is at
most `PRF(red0) + PRF(red1) + 2 n q / |S|` when the tweak hides the spending key (`TweakHides`),
for `q` derivation queries and `S` the space of stream secrets. The PRF term appears once for
the whole channel, not once per payment, and there is no KEM term. With SHA-256 taken as a random
oracle, the PRF terms are at most `q_H / |K|` for `q_H` queries to it and `K` the key space.
If time allows, the same bound with the key derived from an opening payment by the suite's KEM,
the opening's one-payment unlinkability terms added.

Would show it wrong: a term that grows with `n` other than the guessing term; a hop that needs
more than the PRF, the derivation oracle and `TweakHides`; a game in which the adversary
cannot see the payments the theorem is meant to cover, such as one that hides the view tags.

Result: proved with one more term than claimed; merged at 1181115.
`UnlinkChannel.chan_unlinkability` in `spec/vcvio/Privacy/UnlinkabilityChannel.lean` bounds the
advantage by `PRF(redPRF true) + PRF(redPRF false) + (2 n Q + n (n - 1)) / |SS|`, for `Q` the
adversary's derivation queries; the extra `n (n - 1) / |SS|` is two of the channel's own secrets
colliding, which the one-at-a-time hidden-seed steps charge. With `q = Q + n`, counting the game's
own derivations as `UnlinkabilityMulti` does, the claimed `2 n q / |SS|` holds
(`chan_unlinkability_le`). The PRF terms appear once for the channel, and there is no KEM term.
`chan_real_or_random` shows the `n` payments are within the PRF term of `n` payments with fresh
independent secrets to the same spending key, which covers the drafts' claims that an observer
cannot tell which channel a payment is on or link it to the opening, for a key independent of
the opening's other outputs. `romPrf_le` bounds the PRF term by `qH / |K|` with SHA-256 as a
random oracle against a distinguisher that also queries it. Not done: the channel game with the
adversary given the hash, the key derived from an opening payment, and the range-checked tweak
on `[1, N - 1]`, which would add at most `n / (N - 1)`.

### 11.7 The channel key from an opening payment

11.6 takes the channel key as uniform and independent. In the drafts it is a second output of the
opening payment's hybrid combiner, `k = hybrid_combine("pq-stealth/pairwise/v1", ...)` over the
same six inputs as the opening's payment secret, so its secrecy rests on the opening's KEM. The
owner asked (2026-12-22) for the proof with the key derived from the opening.

The model. The opening is a payment under an `ERCSuite` `s` in the standard model, as in
`Unlinkability.lean`. One random oracle on the KEM's shared secret gives the opening's tweak,
its view tag and the channel key (`s.kem.SS →ₒ ((Tweak × Tag) × K)`); it stands for the
combiner's outputs under their labels. The channel's derivations are a second random oracle on
the stream secrets, and the stream secret of input `x` is `F k x` for a PRF `F`, as in 11.6. The
adversary queries both oracles in every phase. The drafts derive the opening's tweak and the
memos' tweaks with the same hash and label; the model keeps the two oracles apart, and the
documentation says so.

The game. The adversary sees both receivers' meta-addresses, then the opening (ciphertext, view
tag, stealth key) to the receiver a hidden bit picks, then `n` payments on the channel that
opening keys, at distinct inputs of its choice, and guesses the bit.

Claim: with `TweakHides`, the advantage is at most

  sum over b of [ IND-CCA(red_b) + q_O / |SS_kem| + PRF(redPRF_b) + (n Q + n (n - 1) / 2) / |SS| ]
  + ANO-CCA(red_ano)

for `q_O` queries to the opening's oracle, `Q` queries to the channel's derivations, `SS_kem`
the KEM's shared secrets and `SS` the stream secrets. The reductions make no decapsulation
query. For each receiver the route is: the encapsulated secret replaced by a uniform one
(IND-CCA); the opening's tweak, view tag and channel key made fresh (VCVio's hidden-seed lemma,
`hs_leR`); the result is 11.6's channel game for an adversary that runs the opening itself
(`chan_real_or_fresh`); `TweakHides` moves every stealth key to receiver 0's spending key; and
only the ciphertext depends on the bit (ANO-CCA). The KEM terms appear once, whatever `n` is.

Would show it wrong: a term that grows with `n` other than the guessing term; a KEM term per
payment; a reduction that needs a decapsulation query or the channel key; a game in which the
adversary does not see the opening's view tag and stealth key, or cannot query the opening's
oracle after the channel starts.

Not in scope: the KEM with the combiner as a random oracle (`UnlinkabilityROM.lean`'s form), the
two derivations as one oracle, the range-checked tweak, and an adversary given the hash `F`.

Result: proved as claimed; merged at aabf96e. `UnlinkChannelOpen.open_chan_unlinkability` in
`spec/vcvio/Privacy/UnlinkabilityChannelOpen.lean` bounds the advantage by
`IND-CCA(redIndO true) + IND-CCA(redIndO false) + 2 q_O / |SS_kem| + PRF(redPRF (chanOf A true true))
+ PRF(redPRF (chanOf A false false)) + (2 n Q + n (n - 1)) / |SS| + ANO-CCA(redAnoO)`, under
`TweakHides`, for `q_O` queries to the opening's oracle and `Q` channel derivation queries over the
adversary's four phases. The KEM terms appear once, and `redIndO` and `redAnoO` make no
decapsulation query; `redAnoO` needs neither `F` nor the channel key. For each receiver,
`open_real_or_fresh` puts the opening and the `n` payments within
`IND-CCA + q_O / |SS_kem| + PRF + (n Q + n (n - 1) / 2) / |SS|` of the same with fresh tweaks and
view tags. The proof reuses 11.6's `chan_real_or_fresh` for an adversary `chanOf A b b` that runs the
opening itself, with the opening's oracle on a cache in its state. Record
`bench/results/2026-12-22-lean-spec-check.json` at aabf96e: every check passed, 62 terms (51
proved, 9 assumed, 2 defined), none of the 1,128 declarations on an axiom beyond Lean's three
standard ones. Not done: the items above under "Not in scope". The claim on
`schemeid5-channel.json` names `open_chan_unlinkability` and `open_real_or_fresh` since
372a2ab (the owner approved it on 2026-12-22), with the descriptor's vectors regenerated and its
records re-run at that commit.

### Not worked on here

- the quantum random oracle model, which VCVio does not have
- a verified printer from Lean to Rust, which needs a semantics of the Rust it prints; Anneal
  covered 3 of kem-ct's 79 bodies
- X25519 as a prime-order group, which needs Curve25519's group law and the ladder formalized
- ML-KEM's anonymity from module LWE: FIPS 203's transform differs from salted FrodoKEM's, and
  11.3 shows the LWE route first
- released implementations, Ethereum and Railgun changes, X-Wing's RFC and outside review

### The authors' decisions

- decided 2026-12-21: the rules that fix what the bytes mean are MUST requirements with vectors,
  and the operational steps of 10.1 are guidance in Security Considerations, with the kit cited
  for information only
- decided 2026-12-21: two ERCs, the delivery descriptor draft as the base and the suites draft as
  an extension that defines its agility part (10.8)
- whether to ask for a passing kit record before an audit or a grant
- outside review of the draft, the code and the proofs, and following X-Wing's RFC

- the X-Wing version to pin when the ERC is filed (the crate uses draft-06, whose test vectors
  equal draft-11's)
- publishing the post and the appendix, and whether the appendix links code
- moving the work onto `main`, and any pull request to `kohaku-rs` upstream

## 12. The descriptor at the center

The owner asked (2026-12-17) to position the repository around the delivery descriptor, with KEM
agility as its optional part; to have the experiments reflect the descriptor; to keep Lean
specifications for the correctness and privacy of every KEM a descriptor names; to have a Lean
specification of the descriptor itself; and to have the checklist kit check agility.

The layers, from the bottom:
- a KEM descriptor (`kem/v1`) names one KEM. Its Lean specification and programs are in
  `spec/kem` (correctness), its privacy terms in `spec/vcvio`, and its `claims` point at those
  theorems by name
- a delivery profile (`delivery-profile/v1`) states what a sender needs: notification channel,
  envelope, derivations, note encryption, one-time address, match rule and address forms, and
  either one KEM or the agility part. The suites draft's core is one choice of the agility part,
  and its Section 10 one profile
- a receiver's part (`receiver/v1`) states one receiver's keys, bound by the commitment in its
  address
- each experiment runs under a profile id, and its record says which
- the kit checks a protocol's code against its profile, with an agility module for profiles that
  carry the agility part

12.1 and 12.2 run at once (different files: `spec/descriptor/` and `checklist/`); 12.5 is the
repository's README and runs alongside; 12.3 waits for 12.2 and an idle machine; 12.4 is draft
text for the owner. Disk is about 2 GB free, so agents build nothing large in their worktrees.

### 12.1 A Lean specification of the descriptor

Claim: a Lean package `spec/descriptor` (Lean core, and `spec/lean` by path, no Mathlib) states
the three formats of the delivery descriptor draft and every numbered rule of its Sections 2 to 5
as a decidable check, and proves:
- (a) the suite list `count(1) || (id(1) || u16be(len) || key)*` and every address form decode
  what they encode, and reject trailing bytes; with forms that start with distinct fixed values,
  at most one form fits a byte string, so "the first form that fits" never depends on the order
- (b) an envelope splits into the profile's fields and joins back to the same bytes; under the
  agility part the first field is the suite id and `kem_ct` has the chosen suite's `ct` length
- (c) Section 6 as a function: under the agility part the sender picks the first suite in the
  receiver's order that it implements, does not deny and whose key passes the checks; it picks
  none exactly when none qualifies, and never a denied suite; on the same inputs it equals
  `chooseSuite` of `spec/lean/Lists.lean`, so the theorems there (every payment found and
  spendable under any deny list) hold for a profile's sender
- (d) a receiver's part is used only if its keys equal the decoding of the receiver's bytes and
  its commitment equals the published one
- (e) the Lean checks, run on `erc/assets/delivery-descriptor/vectors.json` and
  `checklist/descriptors/`, give the same verdict as `checklist/kitlib.py` on every descriptor,
  valid and invalid, and the same receiver's parts

Then, in the main tree once 11.4 has merged (it needs `spec/kem`'s build):
- (f) the id: RFC 8785 for the draft's JSON subset and keccak256 from `KemSpec.Keccak` with
  Keccak's padding, recomputing every id in the vectors, a third implementation after Python and
  JavaScript
- (g) the sizes in `checklist/descriptors/kems/` for ML-KEM-768 and -1024, X-Wing, X25519 and
  FrodoKEM-640 equal the byte lengths of `spec/kem`'s specifications, as theorems

Would show it wrong: a rule of the draft with no Lean check; a vector on which Lean and
`kitlib.py` disagree; a round trip that needs a hypothesis the draft does not state; a sender
choice that differs from `chooseSuite`.

Result for (a) to (e): done, merged at 5fae0a9. `spec/descriptor` (Lean core and `spec/lean` by
path) states each numbered rule of the draft as a decidable check, with a README table from rule
to Lean name, and fails its build on any axiom outside the standard three. Proved: the list and
form round trips and trailing-byte rejection (`decodeForm_encode`, `_trailing`, `_sound`); under
`Separated` (no form's leading value a prefix of another's) at most one form fits and the order of
forms does not matter (`at_most_one_fits`, `decodeAddress_perm`), while distinct values are not
enough (`distinct_values_not_enough`); Railgun's forms are separated and the wallet profile's are
not, with 31 bytes that read as meta-v2 or meta-v3 depending on the order (`wallet_overlap_first`,
`wallet_overlap_reordered`); the envelope reads back as the suite it was written for and skips an
unlisted id (`readEnvelope_join`, `readEnvelope_unknown`); a sender uses a receiver's part only if
it names the profile and states the decoded keys and commitment (`usePart_sound`); and the
sender's pick equals `chooseSuite`, with `pay_not_denied` and `no_payment_if_all_denied` carried
over (`pick_eq_chooseSuite`, `profile_pay_not_denied`). Run: on 74 inputs (31 descriptors, 43
receiver's parts) Lean and `kitlib.py` give the same verdict, record
`2026-12-17-descriptor-lean.json` at 6a18466. Three disagreements are recorded outside the pass,
for the owner: the draft allows a keccak256 commitment hash that `kitlib.py` rejects; the draft
marks a part's commitment optional and `kitlib.py` requires it; a size written `32.0` passes the
JSON Schema and fails Section 1. Readings the draft leaves open (16, in the README) include rule
3.2's "distinct fixed values" read as prefix-free, rule 5.1 making an unlisted suite invalid while
Section 6 skips it, and Section 6 ignoring `role`. Members with no numbered rule (`order`, `deny`, `canary`, `pause`,
`max_active_suites`, roles) are read but not checked.

Result for (f) and (g): done, merged at 5f9585e. `Descriptor/Keccak.lean` takes keccak256 from
spec/kem's absorb with Keccak's padding (`keccak256_length`), and `Descriptor/Jcs.lean` writes RFC
8785 for the draft's JSON subset (`jcs_obj_sorted`, `idOf_length`). The run recomputes the ids of
the 11 documents in `checklist/descriptors/`, which equal the vectors' and `kitlib.py`'s; the 11
canonical texts equal Lean's output byte for byte; 4 extra texts covering every escape and
non-BMP characters match `kitlib.py`; keccak256 matches on the empty string, `abc` and a 136-byte
input. `Descriptor/Sizes.lean` proves the sizes of the ML-KEM-768, ML-KEM-1024, X-Wing, X25519 and
salted FrodoKEM-640 descriptors equal spec/kem's lengths (`mlkem768_sizes`, `xwing_sizes`,
`frodo640Salted_sizes`, and the others), and the run checks those values against the files.
Record `2026-12-17-descriptor-lean-2.json` at c50dc09, every check passed.

### 12.2 The kit's agility module, and claims that point at Lean

Claim: for a profile with the agility part, the kit derives its agility checks from the profile
alone and runs them through the protocol's adapter. Each member of the draft's Section 4 maps to
checks or to a declared step: `suite_id_bytes` and `binding` (relabeled envelope refused, suite id
bound in the secret), `unknown_suite` (an id that is neither listed, reserved nor taken, chosen
from the profile, skipped without an error), `order` (first qualifying suite chosen, receiver order
followed), `deny`, `canary`, `pause`, `max_active_suites` (read from the profile, not fixed at
two), `mandatory_suites` (each implemented in both directions) and each suite's `role`. A profile
with one KEM gets the agility checks marked not applicable and a report of what the agility part
would add (the envelope's suite id, the address's list). The existing checks of steps 4 to 12 are
reused where they already test a member.

Each mutation of an adapter that breaks one member (ignores the order, accepts an unknown suite,
drops the binding, pays a denied suite, ignores a claimed canary, ignores the pause, lists more
suites than the profile allows) fails that member's check and no unrelated one.

KEM descriptors' `claims` with status `proved-here` name the Lean declaration and module; the kit
checks each name against the latest axiom records (`spec/kem` and `spec/vcvio`) and fails a claim
whose declaration is missing or uses an axiom outside the standard three. The claims take in
PLAN 11's results. Claims are outside the id, so no id changes.

Would show it wrong: an agility member with no check and no declared step; a mutation that passes;
a claim naming a declaration that does not exist.

Result: done, merged at 0bb5a4d. `checklist/agility.py` reads the agility members from the
draft's schema, and `steps.toml` maps each to checks, profile rules or a declared step; the kit
fails `every_agility_member_mapped` otherwise. Five checks are new (the suite id's width, a
reserved id, an unknown id listed in an address, the implemented suites against
`max_active_suites`, mandatory suites in both directions), the unknown id and the id's width come
from the profile, and a one-KEM profile gets only step 11 plus a report of what the agility part
would change. Ten mutants (`checklist/mutants.py`, proxies around the adapters) each break one
member; all ten are caught on the wallet and the eight that apply on Railgun, each failing only
checks mapped to its member. The KEM descriptors' claims name Lean declarations
(`path#declaration`), and `checklist/leanclaims.py` finds all 61 in the records
`2026-12-17-lean-spec-check-2.json` and `2026-12-17-kem-ct-families.json` on the standard axioms.
Record `2026-12-17-checklist.json` at 53b0d63: wallet 74 of 74, Railgun 43 of 43, control 65 of
74 failing its 9 targets, every expectation met. Two follow-ups: the delivery descriptor vectors
embed the KEM descriptors' claims, so `erc/assets/delivery-descriptor/vectors.json` is no longer
what `vectors.py` writes (ids unchanged; regenerating it waits for the owner, as for any edit under
`erc/`), and the records `2026-12-16-delivery-descriptor.json`, `2026-12-16-mainnet-monitor-2.json`
and `2026-12-17-descriptor-lean.json` ran before the descriptors and `kitlib.py` changed. The draft
points it found are in `notes/descriptor-gaps.md`, section 6.

### 12.3 Experiments under profile ids

Claim: every experiment that sends a ciphertext records the id of the profile it runs under and
checks the bytes it produced against that profile (envelope field lengths, address decoding,
commitment): the wallet's scenarios and behavior tests and the chain dry run (`wallet.json`), the
Railgun drill (`railgun.json`, `railgun-v1.json`), and the kohaku-rs drill, which gets a profile
of its own for the experimental suite `0xf3` and its placeholder scheme ids. Where two
experiments differ, the difference is in their profiles. Wallet scenario 8 and the public scheme 5
drafts' memos have no KEM per payment, and the draft cannot describe them until it has a channel
part (12.4); they are listed as gaps. Records are re-run on an idle machine.

Would show it wrong: an experiment whose bytes do not decode under the profile it names.

Result: holds. Code at b69026e: the devnode appends every mined log to the file that
`PQSAP_DEVNODE_LOGS` names, so scenarios 6 and 7, which start and drop their own node, are read
back too, and the end-to-end run records its Railgun legs. The wallet's scenarios, behavior tests,
`cargo test` and end-to-end run, the Railgun scenarios and baseline on both chains, and the kit
were re-run at b69026e on an idle machine; the kohaku-rs drill at the fork's f681525 (record
committed there at 937ed24, copied here). Record
`bench/results/2026-12-17-experiments-under-profiles.json` at 402936e: 561 items in 8 records,
every verdict equal to its expectation and every id matching, with three gaps (scenario 8, the
scheme 5 drafts' memos, and the Railgun drill's shield to another user, whose ShieldCiphertext
has no room for a KEM ciphertext). Docs at 6c63690. What the notes found is in
`notes/descriptor-gaps.md`, item 6: the wallet refuses meta-addresses `wallet.json` allows;
`railgun.json` puts the whole envelope in one event field, so a `0xf2` envelope relabeled `0xf1`
reads as valid, where `wallet.json`'s split between two fields pins the length; and Railgun's
suite list decoder is stricter than the kit's. The re-runs also showed that two docs' "same gas"
for the `-2` records was off by up to 0.07%: gas moves with the run's random keys. The checker
reads lengths, decodings and commitments and does not decapsulate.

### 12.4 What the descriptor cannot describe yet

Draft text for the owner, in `notes/`, not in `erc/` (ERC edits wait for approval):
- notification in parts: a pointer and the view tag in a ledger log and the ciphertext in a
  data-availability layer, as the public scheme 5 drafts' blob form does
- a channel part: the key source (a profile id), the PRF, the counter rule, the scan window, and
  the key source requirements of the public `schemeId` 5 draft's Section 2
- options kept in a second registry slot
- a channel's retention is its opening's

Result: draft text in `notes/descriptor-gaps.md` at df934af and 7b34ee2, for the owner. It also
notes that ERC-8441 can be described today as a profile with one hybrid KEM.

### 12.5 The README around the descriptor

The repository's README leads with the descriptor and the layers above, maps each directory to
its layer, and says which layers have Lean specifications. `POST.md` is not changed. The report
and `audit/` follow once 12.1 to 12.3 land.

Result: README at d99146a. It opens with what a sender needs, has a table of the descriptor's
parts with where each is written and what checks it, and groups the status table the same way.
No claim or figure changed.

## 13. Machine code from the IR

The owner asked (2026-12-18) whether the repository can verify binaries and generate assembly
directly, as the bitminetech/lantern beacon node does. Lantern proves, function by function, that
the machine-code bytes of its build run under a Lean model of each ISA to the reference result,
and that the addresses read and written, the calls and the step count depend only on public data.
It proves what the assembler produced, one function at a time.

Here the programs are written in our own IR (`spec/kem/CT/Lang.lean`), so the plan is to emit
machine code from the IR in Lean and prove the emitter once, for every program. A program that
passes `check` then keeps its constant-time theorem in machine code, and the programs proved equal
to their specification (ML-KEM, X-Wing, FrodoKEM) keep that too. This closes the first item of
`spec/kem/README.md`, "What the model does not cover": today the C and Rust printers are not
verified and `ctc/run.sh` tests one binary on one input.

ARM64 first:
- the model: `arm64-semantics` in google-deepmind/code-verification (Apache-2.0). Its trusted
  packages `asm-core` and `arm64` need Lean core only, on Lean v4.36.0, the toolchain of
  `spec/kem`. Its step semantics emits leakage events (`pc`, `branch`, `memRead`, `memWrite`,
  `divOp`, `nonDit` for instructions outside `FEAT_DIT`, `varTime`), close to the IR's trace
- the IR's operations map to one or two instructions: `add`, `sub`, `mul`, `umulh`, `and`,
  `orr`, `eor`, `lslv`, `lsrv`, `asrv` (shift amounts mod 64, as in the IR), `udiv` (division by
  zero gives zero, as in Lean) and `udiv` with `msub` for `mod`
- this machine is x86-64. `llvm-mc` (clang 18) assembles ARM64, and qemu-user runs it

What it does not cover: that the CPU matches the model, the microarchitecture (speculation,
caches) and power. Speed is measured, not promised: a simple emitter will be slower than the
Rust crate at first.

Status, 2026-12-18: 13.1 to 13.4 and 13.6 done; for 13.5 the emitter, its checks and its native
runs are done and its proof is not started. The open items are the x86-64 proof, a leakage
trace for x86lean to state it on, naming the families' machine-code theorems one by one, and
times on ARM64 hardware.

### 13.1 The ARM64 model, pinned and built

Fetch `asm-core` and `arm64` at a pinned commit with a script that checks every file against a
sha256 lock (no copy of the model is committed), build them with the toolchain of `spec/kem`,
and record the commit, the license, build time and disk.

Would show it wrong: the pinned packages do not build with v4.36.0, or need more than Lean core.

Result: holds. `spec/a64` at 11d04bf: `fetch.py` takes `asm-core` and `arm64` at d0650dd as a
shallow, sparse checkout (4 MB, 133 files, each checked against `model.lock.json`). Record
`bench/results/2026-12-18-a64-model.json` (b142e1f): a clean export of 11d04bf builds in 102.8 s
(421 jobs, 148 MB of build output) on 4 cores, and `A64.Smoke.decodes`, the kernel's check that
the model's decoder accepts the 18 words `llvm-mc` gives for the instructions the emitter will
use, rests on the three standard axioms. The model also classifies each instruction against
Arm's `FEAT_DIT` list (`Arm64/Trusted/Linux/Effects.lean`) and has a constant-time vocabulary for
subroutines (`Specs/Dsl/Ct.lean`), which 13.3 can state its theorem in.

### 13.2 An emitter from the IR to ARM64

`CT/EmitA64.lean`: IR programs to machine-code bytes and a listing. Arrays and variables live in a
frame addressed from the argument registers; each operation is one or two instructions; `for` is
a counted loop; `if` and `while` branch on a public condition. Only instructions the model
classifies as data-independent with `FEAT_DIT` are used on secret data. A test assembles the
listing with `llvm-mc` and compares bytes.

Would show it wrong: a listing that `llvm-mc` assembles to other bytes.

Result: holds. `spec/a64` at b080806. The emitter is `A64/Emit.lean`, in `spec/a64` and not in
`spec/kem/CT`, so that `spec/kem` does not depend on the model. Variables and arrays live in a
context block that `x0` points to, not in the argument registers: one slot per variable, three
per loop depth, and each array at a fixed offset with the capacity the C printer uses. Record
`bench/results/2026-12-18-a64-emit.json` (dbc4d65): the 32 programs `spec/kem` prints as C come
to 802,241 instructions; every word decodes back to the instruction chosen under the model's
decoder, and `llvm-mc` (LLVM 18.1.3) assembles every listing to the same bytes. Every
instruction is in the model's `FEAT_DIT` list except 60 `udiv`s, one for each `/` and `%` in the
ML-KEM and X-Wing programs and BIKE's key generation, which `check` makes public, and the
`brk #1` a store past its capacity runs. Seven tests and the two negative controls run under the
model, one `Arm64.Step` at a time (`step_sound`), and end with the interpreter's state; an
expression that needs 16 registers is refused, and a store past a capacity stops at `brk #1`.
The KEM programs were not run under the model: its memory is a chain of closures, so a run's
time grows with the square of its stores. The frame lemmas 13.3 needs can fix that; 13.4 runs
them under qemu.

### 13.3 The emitter proved

Claim: for every IR program and every state, running the emitted bytes under the model ends in the
state `exec` gives (arrays and variables read back from the frame), and the model's trace is a
function of the IR trace and the program text. So two runs whose IR traces are equal have equal
machine traces, and every `ConstantTime` theorem carries over. The families' theorems then carry
over to machine code: constant time for all eleven, equality with the specification for ML-KEM,
X-Wing and FrodoKEM.

Would show it wrong: a program that passes `check` whose emitted code, under the model or qemu,
gives another result than `exec`, or a branch, address or `divOp` that depends on a secret.

Result: holds for the emitter. `spec/a64/A64/Proof/` at 11e1c32, about 4,100 lines. For every
program `compile` accepts and every IR state, with the code fetching back as `compile`'s
instructions, the context block mapped read-write apart from the code, nothing wrapping the
address space, `PSTATE.DIT` set and `x0` at the block: `emit_correct` (some run stops, and
every run that stops returns with the block holding `run s σ` and memory outside it unchanged,
or ends at `brk #1` when a store goes past its capacity), `emit_trace` (equal IR traces give
equal machine traces) and `emit_ct` (a `ConstantTime .std` theorem gives `ctTraceEquiv` traces
on the model), and their forms for `emit-a64`'s layout. The proof is a simulation of two runs
at once by induction on the program, over one lemma per instruction form, with `decode_enc`
(the model's decoder gives back each word the encoder writes) and `Run.unique` (each step is
the only one the model allows). Record `bench/results/2026-12-18-a64-emit-2.json` (ac24590): a
cold build of `A64` in 41 s and the axioms of all 324 theorems in `A64/`, each `propext`,
`Classical.choice` and `Quot.sound` at most. The families' theorems carry over by applying
`emit_ct_layout` and `emit_correct_layout` to each; only ML-KEM-768's decapsulation is stated
by name (`mlkem768_decaps_machine_ct`). Not covered: programs `compile` refuses, whether the
model matches a CPU, and setting `PSTATE.DIT`, which the caller does.

### 13.4 The emitted code run

The emitted functions linked into a test harness, run under qemu-aarch64 on the existing vectors
and timed against the Rust crate, on an idle machine; record in `bench/results`.

Would show it wrong: a vector that fails.

Result: holds. `spec/a64/qemu.py` at ac24590 links each ML-KEM and X-Wing program with `stub.s`
(no libc) and runs it under qemu-aarch64 8.2.2. Record `bench/results/2026-12-18-a64-qemu.json`
(625533f): every vector passes, 28, 28 and 16 for ML-KEM-768's and ML-KEM-1024's key generation,
encapsulation and decapsulation (liboqs 0.16.0 and NIST ACVP) and 3 for each of X-Wing's
(draft-06). Per call under qemu, median of 5 runs of 100 calls: ML-KEM-768 2,797, 2,768 and
3,081 µs, ML-KEM-1024 4,438, 4,634 and 5,708 µs, X-Wing 5,150, 7,585 and 10,619 µs, which is
3.0 to 4.4 times `spec/kem/rust`'s crate built for aarch64 under the same qemu. These compare
the two under one emulator only; there is no ARM64 hardware here. ML-KEM-1024's three programs
were added to `emit-a64` for this step, since the vectors cover it and the Rust crate has it.

### 13.5 x86-64

The same for x86-64 with bitminetech/x86lean, if its license allows. `div` traps on zero, so the
emitter guards it; `check` already requires public operands for division.

Result: the emitter and its runs hold; the proof is not started. x86lean is Apache-2.0, Lean core
only, so `spec/x86/fetch.py` pins it at 34cb6ab, checks every file against `model.lock.json` and
applies `v4.36.patch`, one proof step in `X86/Theorems.lean` that `omega` no longer closes on
v4.36.0. The emitter (`X64/Emit.lean`) follows `spec/a64`'s: System V, the block in `rdi`, 11
expression registers, `div` behind a test of the public divisor, `cmov` for loads past a
capacity and `ud2` for stores past it. Record `bench/results/2026-12-18-x64-emit.json` (a6ef79b, at
e01307a): the 35 Keccak and family programs come to 806,273 instructions; every
listing assembles with `llvm-mc` to the encoder's bytes and `llvm-objdump` reads each back as
the listing's instructions; every instruction is a data instruction in Intel's DOIT list,
control flow on public values, a `div` for each `/` and `%` or a `ud2` for each store; the small
programs run under the model's `runP` and end as the interpreter does. Record
`bench/results/2026-12-18-x64-native.json` (14d674a, at 625533f): every ML-KEM-768,
ML-KEM-1024 and X-Wing vector passes natively, all 43 programs `emit-x64` ran under the
interpreter end natively with its state, and per call the code takes 628 to 2,356 µs, 2.8 to
4.3 times `spec/kem/rust`'s crate on the same machine. Not done: the 13.3 proof for x86-64. The
model has no leakage trace, so constant time cannot yet be stated on it; it rests on the IR's
theorem and the DOIT list, which `isDoitData` writes by hand from Intel's document, and on the
caller setting `DOITM` where the core has it.

### 13.6 One compiled function verified the lantern way, for comparison

One small function as clang -O2 compiles the printed C (a conditional move or a compare), proved
against the same model, to compare the effort with 13.3.

Result: done. `spec/a64/A64/Clang/` at 11e1c32. The function is `cmov32`, ML-KEM decapsulation's
32-word conditional copy (`cmovArr`), printed by `spec/kem`'s C printer with the value barrier
and compiled by clang 18.1.3 at `-O2 -ffreestanding --target=aarch64-linux-gnu` to 15 words.
`clang.py` checks the words; `decode_words` proves the model decodes them. `cmov32_run`: the
code returns with `r[j] = r[j] ^^^ ((0 - c) &&& (x[j] ^^^ r[j]))`, memory outside `r`, the
permissions, `x13` to `x30` and `sp` unchanged; `cmov32_unique` and `cmov32_ct`: every run
that stops has one trace, fixed by the addresses; `cmov32_ir`: for `c` in {0, 1}, `r` ends as
the IR's `run` leaves it. The same record checks the words and prints the axioms. Effort: about
930 lines for 15 instructions, against about 4,100 for every program the emitter accepts. The
proof walks the code's 3 + 32 x 11 + 2 steps one at a time, and it holds for these words only:
another clang version or flag gives other words and needs a new proof, where the emitter's
proof covers every program and every later change to a program.

### 13.7 The x86-64 emitter proved

The open part of 13.5. For every program the x86-64 emitter accepts, a Lean theorem that the
emitted instructions, run under `x86lean`'s model from a state that holds the program's arrays at
the addresses the stub gives them, stop and leave the arrays as the IR's `run` leaves them, with
memory outside the arrays unchanged. The structure follows 13.3's: a simulation per statement,
then loops, then whole programs. The model has no leakage trace, so the theorem is about values
only; constant time on x86-64 stays a claim about the IR, carried to the bytes by nothing here.
The model is trusted as `spec/x86/README.md` says, including its encoded lengths, which come from
XED and not from a decoder in Lean.

Would show it wrong: a program the emitter accepts on which the model's run and the IR's differ,
or a proof that needs the emitter to change in a way the native runs would notice.

Result (2026-12-23): `emit_correct` in `spec/x86/X64/Proof/`, merged at 849cf82, on Lean's three
standard axioms, with no change to the emitter. Memory outside the context block and the 48 bytes
below `rsp` is unchanged; that the callee-saved registers come back, and that `place` and `start`
give the state the theorem assumes, are checked by the model runs and not proved.

### 13.8 Leakage on x86-64

13.7 is about values only, since `x86lean` has no trace. Note 000015 of anthropics/crypto-notes at `a9d52cd` (MIT or CC0) is a Lean model of
x86-64 and AArch64 whose steps yield events: the instruction's address, the address, size and
direction of its access, and the words that named rules say time may depend on. That note proves
its decoders' patterns against sail-x86 and sail-arm and tests the model on processors (its
claims, not re-run here). Move `spec/x86`'s proof onto that model, or bridge to it with one lemma
per instruction the emitter uses, and prove `emit_trace` as 13.3 does for ARM64: two runs from
states that agree on the public names give the same events. The model needs Lean 4.34.1 against
our 4.36.0, so the first step is building it with our toolchain, as 13.1 did for the ARM64 model.
One rule matters at once: under the model's standard observer a plain `mov` of 32 or 64 bits from
a register plus a constant shows the word it loads (the rule for reloads, which that note bases
on measurements on Ice Lake), and the emitter keeps every variable in the block and loads it that
way. So the theorem is either stated for an observer without that rule, which the README then
says, or the emitter loads secret words another way.

Would show it wrong: an emitted instruction whose events depend on a secret under the observer
the theorem names, or a model that needs its proofs changed to build with Lean 4.36.0.

Result (2026-12-23, merged at ff0d192): the proof moved onto the note's model, which
`spec/x86/fetch_isa.py` fetches at `a9d52cd` against a lock and which builds unchanged with Lean
4.36.0. The emitter took the second way out of the reload rule: slots and the saved registers are
loaded with an index register and no base, and the epilogue no longer pops, so no emitted
instruction is a plain load and only `div` shows its operands, which the IR trace records.
`emit_trace` (`X64/Leak/`) says that for every program the emitter accepts, two runs from blocks
whose IR traces are equal give the same events under the note's standard observer, and either both
return with the IR's final state in the block or both stop at `ud2`; no other register or memory
has to agree. `emit_ct` gives the same from `spec/kem`'s constant-time theorems. `emit_correct` on
`x86lean` keeps its proof after the emitter change. On the merged tree X64 and `emit-x64` build, the
full emit passes (45 of 45), `check.py` passes, now with the note's decoder reading every
instruction's bytes except `ud2` and `sar` by `cl`, and the three theorems rest on Lean's three
standard axioms. Neither falsifier was hit. Not proved: that `x86lean` and the note's model agree,
the callee-saved registers, and the runner's starting state; the theorem says nothing under the
note's `shiftCount` and `highHalves` rules, which would show the shifts by `cl` and the factors of
`mul`. Records at e49eff1: `2026-12-23-x64-emit.json` passes its 7 checks, note 000015's decoder
among them, and `2026-12-23-x64-native.json` runs every emitted program natively with the
interpreter's results and the nine KEM programs on their vectors.

## 14. Verified WebAssembly for the KEMs, ML-KEM-1024 first

The owner asked (2026-12-19) for formally verified WebAssembly for the KEMs, with ML-KEM-1024 as
the first pilot: a binary that comes from the Lean specification through code and proofs written
by AI agents and checked by Lean's kernel, with no vendor library or compiler in between.

Today the WebAssembly in this repository is rustc's build of the generated Rust crate (11.5): the
printer and the compiler are not verified. Section 13 shows the way: emit from the IR in Lean and
prove the emitter once. For ML-KEM-1024 the chain would be, each link a Lean theorem:
- FIPS 203's ML-KEM-1024 in Lean (`KemSpec.MLKEM`, checked on vectors), read by hand against the
  standard
- the IR programs compute it (`mlkem_keyGen`, `mlkem_encaps`, `mlkem_decaps`, on inputs where
  each matrix entry samples within 1,029 SHAKE128 blocks) and are constant time (`check`)
- new: the emitted module computes what the IR computes, and its trace (branch outcomes, memory
  addresses, `div` and `rem` operands) is fixed by the IR's trace
- new: the module's bytes decode to the module the emitter built

So one statement about the bytes of `mlkem1024.wasm`: run under the Wasm semantics, they give
FIPS 203's outputs, and what they leak depends only on public inputs. What a reader trusts:
Lean's kernel, `KemSpec.MLKEM` against FIPS 203, the Wasm semantics against the Wasm
specification, and the engine that runs the module (V8, wasmtime) with the few lines of host code
that copy bytes in and out. libcrux, liboqs, rustc, LLVM and wasm-bindgen are not in that list;
liboqs's and NIST ACVP's vectors are tests only.

There is no Wasm semantics in Lean to pin. WasmCert is in Isabelle and Coq; the Wasm
specification's SpecTec has no Lean backend in the spec repository at 281d7a7; a NeurIPS 2026
workshop paper (Fornés, Estevez-Moya, Johnston and Nobre, "Verifying Compiler-Emitted WebAssembly
in Lean") describes one, and we found no code. Axiom's OpenSSL work (technical report,
2026-12-16, not re-run here) proves a Wasm binary of OpenSSL 4.1.0's TLS 1.3 client, built by
clang 23.1.1, equal to a Lean reference of about 14k lines, over a Wasm semantics of its own; its
public repository (AxiomMath/lean-openssl at a539d74, Apache-2.0) holds the reference and the
framework, and no file in it mentions Wasm. So we write one for the subset the emitter needs, and
test it against the specification's own test suite (`test/core`, Apache-2.0), fetched at a
pinned commit and not copied.

Axiom proves one binary that clang built, and its report leaves timing out. Here the emitter is
proved once, so every program it accepts gets its bytes, its outputs and its trace without a new
proof, and the trace carries constant time from the IR to the bytes. Their FIPS 203 reading
(`spec/key-exchange/mlkem`, 366 lines without theorems, on Lean core v4.35.0 with no Mathlib) is a
second specification that `KemSpec.MLKEM` can be tested against on vectors.

ML-KEM-1024's programs use no `mulhi`, so `i64` instructions cover them: `mul`, and 8 public
divisions per program, which Wasm's `div_u` and `rem_u` do once the emitter guards the zero
divisor, as in 13.5.

### 14.1 A Wasm semantics in Lean for the subset

`spec/wasm/Wasm/`, Lean core on v4.36.0, no dependency on `spec/kem`: the syntax
(`Wasm/Syntax.lean`, after Section 2 of the specification), a validator for the subset, the
binary format's decoder (LEB128, sections), and an executable semantics with fuel that returns
the final state, a trap or the result values, and a trace of branch outcomes, memory addresses
and `div`/`rem` operands. A runner takes the specification's `.wast` tests, converted to JSON by
a pinned `wasm-tools`, and checks every `assert_return`, `assert_trap`, `assert_invalid` and
`assert_malformed` whose module stays in the subset, listing each skipped directive and why.

Would show it wrong: an assertion in the subset that the semantics gets wrong, or a module in the
subset that the decoder and `wasm-tools validate` disagree on.

### 14.2 An emitter from the IR to Wasm

`spec/wasm/WasmEmit/`: the IR to a module. The context block lives in linear memory with
`spec/a64`'s layout; expressions are evaluated on Wasm's operand stack, so there is no register
allocation; `for` is a `block` around a `loop`; `if` and `while` branch on public conditions;
`div` and `rem` skip on a zero divisor; a load past an array's capacity gives 0 through `select`,
and a store past it ends at `unreachable`. An encoder writes the bytes, and a printer the text
format. Checks: `wasm-tools validate` and `wasm-tools print` against our text; the emitted
modules run in Node's V8 on the vectors, and the small tests under 14.1's semantics end as
`CT.run` does.

Would show it wrong: a vector that fails in V8, or bytes `wasm-tools` rejects.

### 14.3 The emitter proved

As 13.3, against 14.1's semantics: `emit_correct`, `emit_trace` and `emit_ct` for every program
the emitter accepts, and `decode (encode m) = m` for the subset. Then the pilot's theorem: for
ML-KEM-1024's key generation, encapsulation and decapsulation, the bytes run under the semantics
give `KemSpec.MLKEM`'s outputs, joining `mlkem_keyGen`, `mlkem_encaps` and `mlkem_decaps`, and
two runs that agree on the public inputs have equal traces.

Would show it wrong: as 13.3.

### 14.4 The pilot

One `mlkem1024.wasm` with the three functions, and a host harness of a few lines. A record with
the module's sha256 and size, every liboqs 0.16.0 and NIST ACVP vector passing in V8 (and in
wasmtime if it installs), the time per call next to 11.5's rustc build and libcrux under the same
Node, and the build's dependencies (Lean core and `spec/kem`, from the Lake manifest). A review
list: what a person must read to trust the result (`KemSpec.MLKEM`, the Wasm semantics, the
theorem statements, the host harness), with line counts, and what agents wrote and the kernel
checked, with the lines and the agent time.

Would show it wrong: a vector that fails, or a dependency outside Lean core and `spec/kem` in
the build.

Result (2026-12-19): three modules, one per function, since the proof is per module: 46,797,
60,025 and 69,776 bytes, 176,598 in all, with their sha256 in `bench/results/2026-12-19-wasm.json`
(a43af1a). That record builds spec/wasm cold in 36 s, prints the axioms of its 393 public
theorems (the three standard ones only), emits the 46 programs and passes wasm-tools' checks and
the specification's tests (2,789 pass, 0 fail, 833 outside the subset). Every vector passes in
V8; ML-KEM-1024 takes 922.2, 1,022.0 and 1,077.5 µs per call, 1.3 to 1.4 times 11.5's rustc build
and 10.6 to 14.5 times libcrux's Wasm, both re-run on the same machine that day
(`2026-12-19-wasm-v8.json`, `2026-12-19-kem-ct-wasm.json`, 240f4fe). The build depends on Lean
core and `spec/kem` only. The review list: 3,247 lines to read (`KemSpec.MLKEM` and Keccak, the
semantics' syntax, numerics, execution and decoder, the definitions in the statements, the
ML-KEM-1024 theorems, `run.mjs`); the kernel checks 4,870 lines of proof, the emitter, and
`spec/kem`'s programs and proofs. Two hypotheses were removed after the agents: the pilot now
says that whenever the bytes return, the outputs are FIPS 203's, with no hypothesis on
capacities, and `GenMatrixOK` is discharged from `genMatrixOK`.

### 14.5 The other KEMs

ML-KEM-512 and -768, X-Wing and FrodoKEM, whose programs are proved equal to their
specifications, then the other families with constant time only. X-Wing's X25519 needs no
`mulhi` either; a program that does would need it from 32-bit halves.

Result (2026-12-19, b09a14c; `bench/results/2026-12-19-wasm-2.json` at fe10418): done for the five
KEMs whose programs are proved equal to their specifications, and constant time for the others.
`WasmProof/Kem.lean` states the join once (`wasm_run`, `wasm_run_total`, `wasm_ct_related`).
ML-KEM-512 and ML-KEM-768 have the pilot's theorems (`MLKEM.lean`, now stated for any parameter
set). X-Wing has them with `KemSpec.XWing.det` for the outputs and `MatrixWithin` for the
ML-KEM-768 matrix inside; its encapsulation is constant time with no condition, its key
generation and decapsulation unless the traces differ at a `declassify`. FrodoKEM-640-SHAKE has
them with no condition but the sizes. The interval analysis passes in the kernel on 25 programs
(`WasmProof/Fits/`), X-Wing's in pieces (`BoundSplit.lean`), since one piece needed more memory
than the machine has. For the other families, each module carries its program's constant-time
theorem, and returns on every input where the analysis passes: X25519, HQC-1's and BIKE-L1's
three, NTRU-HPS-2048-509's and sntrup761's decapsulation, and Classic McEliece's encapsulation.
It does not pass on the sorting networks of NTRU's and sntrup761's key generation and
encapsulation, on Kopis (a guard in its TurboSHAKE that it does not narrow), on Classic
McEliece's key generation and decapsulation, or in the kernel on CSIDH-512 (it passes in Lean's
interpreter, and the kernel's check went past 11 GB). ML-KEM-512 joined `emit-wasm` and `v8.py`.
The record: 588 public theorems on the three standard axioms, a cold build of `Wasm`,
`WasmEmit` and `WasmProof` in 184 s (377 jobs); the review list for the ML-KEM results now
includes `KemSpec/Refine.lean`, which the earlier list left out. In V8
(`2026-12-19-wasm-v8-2.json`), every ML-KEM-512, -768, -1024 and X-Wing vector passes and the 46
programs with an interpreter run end as the interpreter does; its times are 3 to 23% above
14.4's on byte-identical ML-KEM-1024 modules, and X-Wing's up to twice, so times on this machine
compare only within one session. Left: X25519's output theorem (`x25519Prog_correct`) is not
joined to its module, and ten of the other families' modules are not proved to return.

### 14.6 A second reading of FIPS 203

`KemSpec.MLKEM` was read by hand against FIPS 203 and checked on vectors; in 14.3's theorem it is
the one link that no proof covers. Axiom's lean-openssl has a FIPS 203 of its own in Lean
(`spec/key-exchange/mlkem`, Apache-2.0), written apart from ours, on Lean core with no Mathlib
under it. `spec/xcheck/` fetches it at a539d74 (not copied; with a patch if it needs one to build
on v4.36.0, as `spec/x86` has for its model) and runs both specifications in one Lean program on
the same inputs, for ML-KEM-512, -768 and -1024:
- key generation from `(d, z)` against their `KeyGen_internal`
- decapsulation with FIPS 203's input checks against their `Decaps`, on valid ciphertexts, on
  ciphertexts that take the implicit-rejection path, and on keys of the wrong length or with a
  bad hash
- encapsulation from `(ek, m)` against their `Encaps` (Algorithm 20, in `MlKemTheorems.lean`),
  and against Algorithm 17 written in a few lines of ours over their `Encrypt`, `G` and `H`
- the inputs: the liboqs 0.16.0 and NIST ACVP vectors, and a few thousand drawn from a fixed seed

A record gives the counts per function and parameter set. A Lean proof that the two are equal
can follow; it would leave a reader one specification to read against the standard and a second
one, written by others, proved equal to it.

Would show it wrong: an input on which the two differ. FIPS 203 then says which one is wrong; if
it is ours, every theorem above `KemSpec.MLKEM` is about the wrong function.

Result (2026-12-19): `spec/xcheck/`, no patch needed on v4.36.0. A run at d0f8494 made 168,669
comparisons, 56,223 per parameter set, over the liboqs and ACVP vectors, edge cases and 2,000
seeded inputs per parameter set, and found no difference; both specifications give every known
answer, including every rejection FIPS 203 asks for. Neither checks the modulus of the `ek`
inside `dk`, which §7.3 does not ask for. The record
`bench/results/2026-12-19-fips203-xcheck.json`, made at 4a0f3d8 on an idle machine, gives the
same counts, no difference, and the times per call (ours 6.25 to 22.86 ms, theirs 8.57 to 34.56
ms, over keygen, encaps and decaps of the three parameter sets).

What section 14 does not cover: the engine's compiler. V8 and wasmtime compile the module to
machine code, and a Wasm program whose trace is fixed can become machine code whose timing is
not; CT-Wasm (Watt et al., POPL 2019) and Constant-Time Wasmtime (Gu and Shacham, arXiv
2311.14246) work on this, not re-run here. Also not covered: whether the semantics matches the
specification beyond its tests, the host code beyond its tests, and speed.

### 14.7 No trap on any input

The pilot returns when the IR's run leaves each array within its capacity (`Within`), and traps
otherwise; it never returns other outputs. `Within` is proved for no input yet. Prove it for
ML-KEM-1024's three programs for every input of the right sizes, from the programs' structure
(the loops' bounds and the indices are public and fixed by the parameter set), and state the
pilot with no `Within`. If a general argument (a static bound on each array's size, checked
once per program) costs little more, do that instead, so that 14.5 gets it too.

Would show it wrong: an input of the right sizes on which a store goes past its capacity.

Result (2026-12-19, ac39528): done for ML-KEM-1024, with the general argument.
`WasmProof/Bound.lean` is an interval analysis, `storesFit`, that `decide +kernel` runs on a
program and its capacities, with `fits_of_storesFit`: when it passes, every store of every run
fits. It passes on ML-KEM-1024's three programs with `emit-wasm`'s capacities (about 20 s and
2.5 GB each in the kernel), so `keyGen_wasm_total`, `encaps_wasm_total` and `decaps_wasm_total`
say the modules return on every input of the right sizes; `MatrixWithin` remains only for the
outputs being FIPS 203's. `check.py` compares the capacity lists in the proofs with the
layouts `emit-wasm` writes (dd7a8d2). By `#eval`, the analysis also passes on most other
programs; it fails on the sorting networks of NTRU and sntrup761 key generation and
encapsulation, and on Kopis and two Classic McEliece programs. X-Wing's checks need more memory
than one declaration allows and will be split (14.5). No input was found past the capacities.

### 14.8 A faster emitter

The emitter keeps every variable in linear memory, so each use is a load and each assignment a
store. Keep the variables in Wasm locals instead, with the arrays still in the block, and prove
this second emitter as the first (outputs, trace, constant time, bytes), as new files beside
the first, which stays. Then the ML-KEM-1024 theorems for its modules, and a timed record that
runs the first emitter's modules and the second's in one session (times on this machine move by
up to twice over a day, see 14.5).

Would show it wrong: a vector that fails, or no speed gain over 14.4.

Result (2026-12-21, 25a2bf0; `bench/results/2026-12-21-wasm.json` at d9fac84): done.
`WasmEmit/EmitL.lean` (`compileL`, `emit-wasm --locals`) keeps slot `k` of the block in local
`5 + k`, loads the variables' slots in a prologue and stores them back in an epilogue; the
arrays, their checks and the division guard are the first emitter's. `WasmProof/L/` proves it as
the first (`emitL_correct`, `emitL_trace`, `emitL_ct`, `decode_encodeL`) and states the theorems
of ML-KEM-512, -768 and -1024, X-Wing and FrodoKEM-640 for its modules, with the same
hypotheses. The record: 751 public theorems on the three standard axioms, a cold build in 170 s
(403 jobs), every check passing on both emitters' modules; the second emitter's modules of these
five KEMs are 16 to 35% smaller. In V8 every vector passes for both (`2026-12-21-wasm-v8.json`,
`2026-12-21-wasm-locals-v8.json`, 94036ba). Timed one after the other on an idle machine, with
`2026-12-21-kem-ct-wasm.json` right after: the second emitter's modules take 0.71 to 0.73 times
the first's time for ML-KEM-1024 (664.5, 740.5 and 818.0 µs per call), 0.75 to 0.86 for
ML-KEM-512 and -768, and 0.49 to 0.54 for X-Wing; for ML-KEM-1024 that is 0.90 to 1.02 times the
time of rustc's build of the crate and 7.6 to 10.2 times libcrux's.

Next, each keeping the theorems: drop a store's branch to `unreachable` where `Fits/` proves
every store of that program in range; pad each array so that the load's clamp is not needed;
an analysis like `storesFit` for load indices, to drop the load's two `select`s; and arrays of
narrower elements where the programs' values fit. None of these is measured in a record yet.

### 14.9 The semantics against V8

The semantics is tested on the specification's tests only. Generate modules in the subset with
`wasm-tools smith` from fixed seeds, run each export under the semantics and in V8 on the same
arguments, and compare results, traps and memory. Each difference is a bug in the semantics, in
V8, or in the generator's configuration; say which.

Would show it wrong: a difference that is the semantics'.

Result (2026-12-19, `bench/results/2026-12-19-wasm-diff.json` at 034a2ce): 7,000 modules from
`wasm-tools smith` 1.262.0, all in the subset after removing the globals smith adds for dropped
values (no flag turns them off), each export called three times on one instance. 28,612 calls
compared on the result or the trap's cause and the memory's hash: 20,074 values and 8,538 traps
on both sides, no difference. Calls that reach a resource limit are counted and not compared.
Gaps: no integer overflow trap was reached, and only 965 compared calls leave a memory that is
not all zeros.

Order: 14.1 and 14.2 in parallel, 14.3 after both, 14.4 on an idle machine, then 14.5;
14.6 once 14.1 and 14.2 are merged (the owner asked for it on 2026-12-19). Then (the owner,
2026-12-19, "go ahead and all the way"): 14.7 and 14.9 in parallel, 14.5 after 14.7, 14.8 last,
with its timing on an idle machine.

### 14.10 FIPS 203 as note 000014 transcribes it

14.6 runs `KemSpec.MLKEM` against Axiom's FIPS 203 and finds no difference, which is a test.
Note 000014 of anthropics/crypto-notes at `a9d52cd` (MIT or CC0) transcribes FIPS 203, among other standards, clause by clause in Lean, with a
table of where each clause's Lean departs from the words, and proves its specifications equal to
those of other projects on stated inputs (its claims, not re-run here). Prove in Lean that
`KemSpec.MLKEM`'s `KeyGen_internal`, `Encaps_internal` and `Decaps_internal` equal note 000014's on
every input of the right lengths, for the three parameter sets, up to SampleNTT's bound, which
`KemSpec` fixes and FIPS 203 does not. The left side of every theorem above `KemSpec.MLKEM` is
then proved equal to a second reading written apart from ours. The package needs Lean 4.34.1
against our 4.36.0, and it comes as a second requirement beside `spec/kem`.

Would show it wrong: an input within the bound on which the two differ.

Result (2026-12-23, merged at 0e2f41b): `spec/fips203x` fetches the note's FIPS 202 and FIPS 203
modules at `a9d52cd`, checks them against a lock, and builds them on v4.36.0 with no patch. For
ML-KEM-512, -768 and -1024 and every input of the right lengths, the note's
`ML_KEM.KeyGen_internal`, `Encaps_internal` and `Decaps_internal` return `some` of
`KemSpec.MLKEM`'s results when every entry of `Â` samples within `nb` blocks, for any `nb`
(`agrees_512`, `agrees_768`, `agrees_1024`), and `none` exactly when no `nb` exists
(`refuses_512`, `refuses_768`, `refuses_1024`). Appendix B's limit, counted in iterations as the
note counts it, agrees with our bound at `56 nb` iterations (`bounded_eq_some`,
`bounded_eq_none`). The proof goes layer by layer from Keccak-f through the hashes, SampleNTT,
the NTT, the codecs and K-PKE, and the build fails if a declaration rests on an axiom beyond
Lean's three standard ones. The README lists where the two readings differ in form (types,
representatives, the counter, Compress with rationals, the FIPS 202 functions as a parameter).
Record (`2026-12-23-fips203x.json`, 12df313): the note's 41 files match the lock, `lake build`
passes (129 jobs) with no warning in `Fips203x/` or `Checks/`, `Fips203x` has 588 declarations,
and the 15 theorems `Checks/Axioms.lean` names rest on Lean's three standard axioms at most.
Open: the outer algorithms of section 7 and the input checks, whose interfaces differ; inputs on
which SampleNTT never ends; and a Lean statement joining `mlkem_refines` with `agrees_*`, which
meet at `det p` on the same domain.

## 15. A wallet SDK and a default profile

The owner asked (2026-12-22) how every wallet would take up the descriptor and KEM agility, and
whether the work should ship as a kit, as code in each wallet, or as an app the user controls.
The descriptor draft's Section 7 settles part of it. A sender implements a profile by its id and
never generates code from a profile at run time, so whatever a user installs can choose among
profiles and suites that its code already has, and cannot add one. Senders decide when a
migration lands, since a receiver's new suite is used only once the paying wallets have it.
Receivers and senders under a rare profile stand out, so each wallet picking its own profile
splits the anonymity set.

The answer we gave: one default profile, one library that wallets embed for sending, receiving
and channels, and the user's control kept to policy (which suites the user lists and denies,
consent to a channel, which canary posters and claim sources the user trusts). The receiver's
side (the KEM keys, scanning, channel state) can run in the wallet or in a separate app the user
runs, on the same library. Every wallet that sends needs the sender's side in its own code,
since a payment is built where it is signed.

What exists today:
- `wallet/`, research code that does the sender's and the receiver's steps of the suites draft
  (meta-address, commitment, suite choice, scan, canary and pause rules), mixed with test-only
  modules (`toy`, `oqs`, `demo`, `frame`, `wots`, `chain`) and bins; channel payments live only
  in the bins `scenarios` and `erc_behaviours`
- `kem-ct` (`spec/kem/rust`), the Rust printed from `spec/kem`'s constant-time programs, which
  suites 0x01 and 0x03 run
- `spec/wasm`'s modules for ML-KEM-512, -768 and -1024, X-Wing and FrodoKEM-640, with the
  emitter's proof
- `checklist/kitlib.py`, the profile's id, the vectors and the checks, and the kit with its
  adapters (`wallet`, `noble.mjs`, `railgun.js`)
- the Kohaku drill (`background/kohaku-drill.md`), on the fork's experimental branch, where
  senders moved to X-Wing for 90 prepared receivers with no transaction from them

What does not: a stable interface, channel state kept by a library, a TypeScript or Wasm
binding, a guide for writing an adapter, and a decision on the default.

### 15.1 The default profile

A decision note (`notes/default-profile.md`) for the owner. The candidate is the agility part of
`checklist/descriptors/profiles/wallet.json` as it stands: X-Wing (0x01) as the default suite,
ML-KEM-1024 (0x03) as the backup, at most two active suites, the binding of the suite id, the
view key and the ciphertext into `ss`, the deny list, the canary rule with N posters and the
pause rule. The note puts each open choice with its cost in anonymity set and bytes:
- the X-Wing version to pin when the ERC is filed (already in section 11's list)
- ERC-8441's ML-KEM-768 profile (schemeId 3): the default beside the suites profile, or one
  profile only, and what a receiver listed under both reveals
- a receiver with an ERC-5564 schemeId 1 meta-address and no list: whether the default falls
  back to the classical scheme, and how a wallet marks that payment to its user
- spending scheme 0x01 or 0x02 as the default
- the blob form (`erc-8441-blob.json`) and the channel (`schemeid5-channel.json`) as optional
  parts of the default, or left out

Would show it wrong: a property the default needs that the candidate lacks, found by a kit check
or a scenario.

### 15.2 The SDK interface

A Rust crate (`sdk/`) built by moving code out of `wallet/`, which then depends on it, with
`wallet/`'s tests and bins passing unchanged. Bytes in and bytes out: no chain access, no key
storage, no network.
- receiver: keys from a seed, the list entry, the meta-address and its commitment, scanning an
  announcement with the view tag first, the spend information (the tweak), and a channel's
  counters and window, with state the caller stores and hands back
- sender: resolving a receiver (decode, commitment check, pause rule), choosing the suite,
  building the announcement's bytes, and channel payments, with the counter returned for the
  caller to store before it sends
- a `Policy` the user sets: suites listed and denied, channel consent, trusted canary posters and
  claim sources
- KEM back ends chosen at build time: `kem-ct` by default, libcrux and SymCrypt's `symcrust` as
  second implementations for tests

Would show it wrong: a kit check the interface cannot express, a Section 7 step the interface
lets a caller skip, or any output that differs from `wallet/`'s on the vectors or under the kit.

### 15.3 Wasm and TypeScript bindings

A TypeScript package over the SDK, with the KEMs taken from `spec/wasm`'s proved modules and the
rest of the SDK built to Wasm. Tests in Node and in a headless browser on the descriptor's
vectors and the KEM vectors, and the package size and the time per scan measured on an idle
machine, with the record in `bench/results`.

Would show it wrong: a vector the package fails, or a KEM call that reaches code other than the
proved modules.

### 15.4 The kit as the default test

An adapter over the SDK, in Rust and in TypeScript, and a guide (`checklist/ADAPTERS.md`) for a
wallet team writing its own: the commands an adapter answers, the bytes in and out, and how to
read a failure. The guide is checked by writing one adapter from it alone.

Would show it wrong: a team needs to read `kit.py` or `kitlib.py` to write an adapter.

### 15.5 A companion scanner

A small app on the SDK that holds the KEM keys, scans the local chain of `chain/`, keeps channel
state, and hands the wallet what it needs to spend (the stealth address and the tweak). The
wallet keeps the spending key and the sender's side. The experiments check (12.3) reads what it
produces under the same profiles.

Would show it wrong: the app needs the spending key, or its bytes or profile ids differ from the
wallet's.

### 15.6 The Kohaku drill on the SDK

The drill of `background/kohaku-drill.md` again, on the fork's experimental branch, with the SDK
in place of the drill's own code, and its switch for the 90 prepared receivers re-run.

Would show it wrong: the drill needs code the SDK does not have.

### Owner's acts

Choosing the default profile, an audit of the SDK, publishing the crate and the package (crates.io
and npm), pushing to the `kohaku-rs` fork, any pull request upstream, and contacting wallet teams
and the Kohaku maintainers.

Order: 15.1 and 15.2 in parallel; 15.3, 15.4 and 15.5 once 15.2 is merged; 15.6 last.

## 16. Speed of the KEM code

The owner asked (2026-12-22) what we can do about the speed of our KEM code. From the records:
`kem-ct` takes 5.6 to 8.6 times libcrux's time natively, the barriers at most 7 percent of it
(`2026-12-15-kem-ct-rust.json`); in the wallet's scan, `kem-ct` decapsulates X-Wing in 716 us
against libcrux-kem's 118.7 us and Jazzline's 92.1 us, and ML-KEM-1024 in 278 us against
SymCrypt's 66.1 us and libcrux's 32.2 us (`wallet/README.md`); the proved Wasm modules for
ML-KEM-1024 take 7.6 to 10.2 times libcrux's Wasm (`spec/wasm/README.md`); the x86-64 emitter's
code takes 2.8 to 4.3 times `kem-ct`'s Rust (`2026-12-18-x64-native.json`).

Sending is one encapsulation per payment. Scanning is one decapsulation per announcement and per
listed suite, since the view tag comes from `ss`, so the receiver pays for the speed. Where the
instructions go (`2026-12-15-kem-ct-profile.json`): in ML-KEM-768's encapsulation, sampling `Â`
from `ρ` is 0.65 + 1.36 + 0.10 of 2.87 million (SHAKE128, the compaction, the candidates); in
X-Wing's, the two X25519 calls are 5.05 of 7.93 million; X-Wing's decapsulation key is the
32-byte seed, so every decapsulation runs key generation again (5.28 million of 10.77). Both the
sampling and the key generation depend on the receiver's key alone, so a receiver can do them once
per key. The ways to a faster `kem-ct` that `spec/kem/rust/README.md` lists ("Where the time
goes") are 16.2, 16.3, 16.6 and 16.7.

### 16.1 Prepared receiver keys

In `spec/kem`, for ML-KEM-512, -768 and -1024: a program that prepares a decapsulation key (the
parts of `dk` and `Â` in NTT form, sampled as decapsulation samples it now), and a decapsulation
that reads `Â` from the prepared key and skips SampleNTT. For X-Wing: a program that prepares the
seed (the expanded ML-KEM-768 key, prepared as above, `sk_X` and `pk_X`) and a decapsulation that
skips the expansion. The prepared key is an in-memory form that a receiver derives when it loads
its key, with no wire format.

Claims, each a Lean theorem on the standard axioms:
- preparing then decapsulating returns what the current decapsulation program returns, on the
  current domain, so with `mlkem_refines` and `xwing_refines` it returns what FIPS 203's and
  X-Wing draft-06's decapsulation return
- the new programs have constant-time theorems under policies that keep the decapsulation key,
  the prepared key and X-Wing's expanded key secret where the current policies do

FIPS 203's hash check (Section 7.3) stays on every decapsulation unless the standard's text lets
it run once per key; the note says which. In `spec/kem/rust`: the printed functions, an API
(`prepare`, `decaps_prepared`), tests that the prepared decapsulation equals `decaps` on NIST's
ACVP vectors, X-Wing's vectors and 1,000 random rounds per KEM, memcheck with the prepared key
marked undefined, and callgrind counts and times on an idle machine, in `bench/results`.

Would show it wrong: a vector or round on which the prepared decapsulation differs from
`decaps`, a proof that needs a domain condition the current one lacks, or an instruction count
that does not fall.

Result (2026-12-22, 9618b79 to 8baa3e0, merged at f1eb48f): done for ML-KEM-512, -768 and -1024
and X-Wing.
- Lean: `prepareProg` and `decapsPreparedProg` (`KemImpl/MLKEMPrepared.lean`,
  `KemImpl/XWingPrepared.lean`), eight constant-time theorems (`mlkem{512,768,1024}_prepare_ct`,
  `mlkem{512,768,1024}_decaps_prepared_ct`, `xwing_prepare_ct`, `xwing_decaps_prepared_ct`), and
  `mlkem_prepared_refines` and `xwing_prepared_refines` (`KemImpl/Correct/Prepared.lean`), which
  refine `MLKEM.det` and `XWing.det` on the domain `mlkem_refines` and `xwing_refines` use, through
  `RefinesOn.trans`, with no new condition. All on `propext`, `Classical.choice` and `Quot.sound`.
  ML-KEM's prepared decapsulation has `ek`, the ciphertext and `Â` public, as the current policy
  has everything computed from `ρ`; X-Wing's has only the ciphertext public.
- The hash check of FIPS 203 Section 7.3 runs once, in `prepare`, since the section says
  "checking of the decapsulation key need not be performed by the decapsulating party, nor with
  every execution of ML-KEM.Decaps"; the ciphertext check stays on every call.
- Rust: `prepare`, `decaps_prepared` and a `PreparedKey` with no encoding, wiped on drop, and an
  ML-KEM-512 module. `bench/results/2026-12-22-kem-ct-rust.json` (at f1eb48f) passed with the
  prepared decapsulation on NIST's ACVP vectors, X-Wing's vectors, 1,000 rounds per KEM against
  `decaps` and libcrux, and memcheck with the prepared keys undefined.
- Instructions (`2026-12-22-kem-ct-profile-2.json`, f1eb48f): the prepared decapsulation is 0.39
  (ML-KEM-512), 0.29 (-768), 0.24 (-1024) and 0.33 (X-Wing) of `decaps`, and `prepare` plus one
  prepared decapsulation is 1.005 to 1.019 of one `decaps`. In X-Wing's prepared decapsulation,
  X25519 is 2.52 of 3.35 million.
- On one thread, a scan of 512 ciphertexts on a prepared key decapsulates 3,677 X-Wing, 19,211
  ML-KEM-768 and 15,339 ML-KEM-1024 ciphertexts per second, against 1,378, 6,300 and 3,898 with
  `decaps` (`2026-12-22-kem-ct-scan-2.json`).

No vector or round differed. Not done: a Lean theorem that the prepared decapsulation leaves the
prepared arrays unwritten; the Rust copies them on every call instead.

### 16.2 The printer, through the driver

Fixed-size arrays and constant loop bounds in the printed Rust, so that rustc can drop the bounds
checks it proves unneeded (array accesses and loop counters are 20 to 27 percent of ML-KEM's
instructions without barriers). Only `CT/EmitRust.lean` and `KemCheck/EmitRust.lean` change, each
change through `scripts/optimize.py`, which keeps it only if every check passes and the counts
fall.

Would show it wrong: a change the driver keeps that a later record shows slower in time.

Result (2026-12-22, 9795456, merged at f1eb48f): the printer declares each temporary array as a
fixed-size stack array (`[u64; N]`) in place of a `Vec<u64>`. The parameters stay slices. From
`2026-12-22-kem-ct-profile.json` (0b1a27d) to `-profile-2.json` (f1eb48f), whose earlier functions
differ only by this change, the instructions fall to 0.84 to 0.90 for ML-KEM's nine operations
and 0.93 to 0.95 for X-Wing's, and to 0.79 to 0.94 without barriers. In time,
`spec/kem/rust/scripts/printer_ab.py` builds both and runs them alternately, 11 times each
(`2026-12-22-kem-ct-printer-ab.json`): ML-KEM takes 0.82 to 0.94 of the time and X-Wing 0.94 to
0.96, while libcrux, the same code in both binaries, takes 0.99 to 1.01. The driver set aside
`usize` loop counters, which left the counts unchanged. An earlier version of that script built
one binary twice, since cargo gave the two copies one build; its record was dropped.

Records after the merge (2026-12-22, at 8ac068f unless named): `2026-12-22-kem-ct-families.json`
(every check, 1,824 theorems, none on `sorryAx`, 28 on `bv_decide`'s axioms and the rest on Lean's
three), `2026-12-22-kem-loop-bounds.json` (the same results as `2026-12-11-kem-loop-bounds-2.json`),
`2026-12-22-kem-ct-rust-2.json` (every check; 5.2 to 7.4 times libcrux's time, barriers 0.97 to
1.07), `2026-12-22-kem-ct-profile-3.json` (profile-2's counts within a few instructions) and
`2026-12-22-kem-ct-wasm.json` at 60572e1 (10,000 rounds per suite, prepared keys included, in
Node's WASI and natively). `wasm_record.py` expected three PASS lines and now checks the eight;
its first run at 8ac068f passed every round, failed that check and was not kept. The first runs of
the crate record, the profile and the Wasm record after the merge compiled the build without
barriers from a stale build-script output (the gen files were older than the last build script
run), so their no-barrier rows were the old code; they were dropped and run again after touching
the gen files. Only the Anneal record is out of date: its toolchain is gone, and setting it up
again needs more disk than is free.

Memcheck on the build without barriers (`2026-12-22-kem-ct-rust.json` and `-rust-2.json`) reports
264 contexts: 38 conditional jumps in SampleNTT's compaction, as before, and 226 loads at
decapsulation's final select, where rustc picks the shared secret or the rejection key with a
`cmove` on a pointer and loads from it, so the address depends on whether the ciphertext
re-encrypts. The record at c722a44 had the 28 jumps only; which later change made rustc compile
the select this way has not been looked into. The default build reports nothing, which is what
the barriers are for.

### 16.3 X25519 with fewer limbs

Five limbs of 51 bits (25 products per multiplication, against 256 now), with the high word of
each product from `mulhi`, which the language already has (BIKE and CSIDH use it) and which the C
and Rust printers and the ARM64, x86-64 and Wasm emitters already handle (Wasm from 32-bit halves,
`mulhiCode`). So it needs new field arithmetic and its proofs (`KemImpl/X25519/MulProof.lean`,
`SqProof.lean`, `run_x25519`) and no new operation. `spec/kem/rust/README.md` said such a product
would need a new operation; that sentence was wrong and is corrected at 24934bc. Like `mul`,
`mulhi` is on `check-mulvar`'s list for cores whose multiplier exits early.

Would show it wrong: X-Wing's counts not falling by most of X25519's share.

Result (2026-12-23, merged at 20e01f6, docs at d3aa112): five limbs of 51 bits, with the field
arithmetic and its proofs new (`KemImpl/X25519/Field.lean`, `MulProof.lean`, `SqProof.lean`,
`Proofs.lean`, and the `X25519*.lean` files of `KemImpl/Correct/`) and `xwing_refines` unchanged
in statement. Before the merge: `spec/kem`, `spec/a64`, `spec/x86` and `spec/wasm` build, with
X-Wing's Wasm no-trap pieces recomputed for the shorter programs (1,684 and 1,999 statements; the
variable lists and capacities are unchanged); `spec/wasm/check.py` passes on the 49 emitted
modules; the crate's tests pass on the vectors with 300 random rounds, and the plain build's;
memcheck's `all` reports nothing and its controls are reported. The instruction counts wait for
the profile record, which is re-run with the others.

### 16.4 The wallet and the SDK on prepared keys

The wallet's receiver keeps prepared keys for every suite it scans, and the SDK of 15.2 offers
the scan on them. The wallet's suite records re-run on an idle machine.

### 16.5 Prepared keys in Wasm

The new programs emitted by both Wasm emitters, with the emitter's theorems (14.3, 14.8), their
return on every input (14.7) and their vectors in V8.

Result (2026-12-23, merged at 5d246ee): `emit-wasm` writes `NAME_prepare` and
`NAME_decaps_prepared` for ML-KEM-512, -768, -1024 and X-Wing, with both emitters.
`WasmProof/Prepared.lean` and `WasmProof/L/Prepared.lean` prove that each module's bytes decode
to it and that it returns on every input with memory outside its block unchanged
(`prepare_wasm_total`, `decapsPrepared_wasm_total`); that the two calls in turn, with the host
copying the prepared arrays from the first block to the second, give FIPS 203's or draft-06's
shared secret when the matrix samples within the bound (`decapsPair_wasm_total`, with
`prepared_caps` for the arrays' equal capacities in the two layouts); and that both are constant
time for the prepared policies (`prepare_wasm_ct`, `decapsPrepared_wasm_ct`). The eight programs'
stores fit (`Fits/`, X-Wing's in pieces). Every theorem rests on Lean's three standard axioms.
`v8.py` runs the pair on every decapsulation vector and compares the shared secret, and
`check.py` expects the new names. Assumed: the host copies the arrays and keeps them with their
key; with arrays from another key the module returns and its output is not proved. Open: the
record (`record.py` and `v8.py` with both emitters), and the sender's pair of 16.13 as Wasm.

### 16.6 Keccak on 25 scalar variables, and 16.7 vector instructions

Both as `spec/kem/rust/README.md` describes them. 16.7 starts with a design note: vector types in
the language, the checker, the printers, the emitters and the soundness proof.

16.7's note is `spec/kem/notes/vector-instructions.md` (merged at c07738b). It proposes batching:
n copies of one checked program in lockstep, one per lane, with a new theorem `batch_sound` and no
change to the language, `ct_sound` or the leakage model; stage 1 is Keccak-f on four states for
Rust and C, stage 2 four entries of `Â` at once. Added from note 000003 of anthropics/crypto-notes at `a9d52cd` (MIT or CC0): the long serial
hashes (H(ek), and in decapsulation J(z || c)) take one state of the sampler's multi-state calls,
whose other states carry the matrix's streams, so that a call is rarely run with states unused.
For ML-KEM-768's encapsulation that note fits the 27 permutations of the matrix into the three
spare states of the nine four-state calls H(ek) needs, and measures 22 to 37 percent of the
encapsulation's time from this alone on x86-64 (its numbers, not re-run here). The schedule is
fixed in advance, so it is a program like any other here, and its trace does not depend on data.

16.6's result (2026-12-23, merged at e49eff1): ML-KEM's and X-Wing's programs keep the Keccak
state in 25 lane variables (`KemImpl/MLKEM/Hash.lean`), as the X25519 programs keep their limbs;
the sponge keeps the state in them from the first input block to the last output block, and
SampleNTT's XOF keeps it in an array between blocks, since the sampler's loop runs between two
blocks. `KemImpl/Correct/SpongeLanes.lean` proves that the lane permutation computes
`KemSpec.Keccak.keccakF`, the sponge, XOF and matrix proofs are rewritten on it, and
`mlkem_refines`, `xwing_refines` and the other pinned statements are unchanged. The other
families keep the array sponge. In `spec/wasm` the capacities of the twenty ML-KEM and X-Wing
Fits files, 16.5's prepared ones among them, are computed again. On the merged tree `spec/kem`,
`check-keccak`, the Rust tests, the build without barriers, memcheck, `ct.sh check` (nothing on
the default build beyond the accepted reports; on the build without barriers the reports are at
the same statements as before), `spec/wasm` with `emit-wasm` and its checks, `spec/x86` with the
full emit and its checks, and the `spec/a64` and `spec/fips203x` builds pass.

Records (2026-12-23, on an idle machine). Callgrind (`2026-12-23-kem-ct-profile.json` at e49eff1,
against `2026-12-22-kem-ct-profile-3.json` at 8ac068f, which predates 16.3 to 16.6): in ML-KEM-768's
key generation the SHAKE128 section of `Â` fell from 628,307 to 467,377 instructions per call and
the SHA3 and SHAKE256 section from 185,060 to 160,377, and ML-KEM-768 and ML-KEM-1024 take 7 to 8
percent fewer instructions per call (2,381,111 to 2,196,628 for ML-KEM-768's key generation).
X-Wing's counts fell by 42 to 53 percent, most of it 16.3's X25519 (2,522,430 to 620,949
instructions in key generation). In time (`2026-12-23-kem-ct-rust.json` at 12df313, against
`2026-12-22-kem-ct-rust-2.json`), libcrux itself ran 8 to 14 percent slower than on 2026-12-22 on a
machine that reports the same processor, so the ratio to libcrux is the comparison: for ML-KEM-768
and ML-KEM-1024 it moved by -3 to +4 percent (now 5.08 to 7.50 times libcrux), which one run per
record does not tell apart from noise, and for X-Wing it fell from 5.6 to 5.9 times to 2.3 to 2.9
times. Open: whether 16.6's fewer instructions show in time, which needs repeated runs.
In WebAssembly the emitted code went the other way (`2026-12-23-wasm-v8.json` and
`2026-12-23-wasm-locals-v8.json` at e49eff1, against `2026-12-22-wasm-v8-2.json` and
`2026-12-22-wasm-locals-v8-2.json` at 24934bc): ML-KEM-1024's three modules from the first emitter
grew from 46,797, 60,025 and 69,776 bytes to 71,913, 93,028 and 103,691, and in V8 the second
emitter's key generation, encapsulation and decapsulation went from 735.4, 842.6 and 940.9 us to
1,288.4, 1,665.3 and 1,874.3 us (the first emitter's from 1,120.9, 1,168.6 and 1,253.5 to 1,338.1,
1,750.1 and 1,899.0), while the crate's own WebAssembly build went from 768.6, 806.7 and 844.1 us to
571.9, 606.8 and 660.0 (`2026-12-23-kem-ct-wasm.json` at 12df313, against
`2026-12-22-kem-ct-wasm-2.json`). The second emitter thus went from 0.96 to 1.11 times the crate's
time to 2.25 to 2.84 times. One run each. Open: what in the lane variables slows the emitted modules
in V8, and whether the second emitter can keep the 25 lanes in Wasm locals through the permutation's
rounds.

### 16.8 C against Rust, timed

`spec/kem` prints the same programs as C (`emit-c`, ML-KEM-768 and X-Wing among them), in a plain
form and a form with a barrier on every value. Time the barrier form built by clang and by gcc at
-O2 beside `kem-ct` on the same inputs, on an idle machine, with the record in `bench/results`.
Both printers store each array cell as a 64-bit word, so this compares the compilers and Rust's
bounds checks, and nothing else.

Would show it wrong: we expect C within the gap that 16.2 closes; a C build much faster than the
Rust after 16.2 would show the gap elsewhere.

Result (2026-12-22, `spec/kem/ctc/time.py`, `bench/results/2026-12-22-kem-ct-c-vs-rust.json` at
69b6cd1): every C build and the Rust returned the expected arrays on every call. The C form with a
barrier on every value takes 1.13 to 1.70 times the Rust's time, whose barriers sit only where
2f5b88c and c722a44 placed them, so that pair compares two barrier placements. Without barriers,
on ML-KEM-768's and X-Wing's six operations:
- clang -O3 takes 0.98 to 1.01 of the Rust's time. Both go through LLVM, and the C has no bounds
  checks, so after 16.2 Rust's bounds checks cost nothing this run can see.
- clang -O2 and gcc -O2 take 1.01 to 1.32.
- gcc -O3 takes 0.75 to 0.89. That is gcc's optimizer against LLVM's on the same program; which
  of its transformations accounts for it has not been examined.

So C as such is not faster here, and the gap to libcrux is in the programs (SampleNTT's
compaction, 16 limbs in X25519, scalar Keccak), which 16.3, 16.6 and 16.7 address.

### 16.9 Scanning on several cores

A scan decapsulates each announcement on its own, so it splits across threads with no change to
the programs. In the SDK (15.2) and the wallet: the scan over a batch of announcements on a fixed
number of threads (`std::thread::scope`), and its throughput by thread count, on an idle machine.

Would show it wrong: throughput that does not grow with the threads up to the cores.

Result (2026-12-22, in `kem-ct`; the SDK and the wallet wait for 15.2 and 16.4):
`examples/scan.rs` and `scripts/scan_record.py`, a batch of 512 ciphertexts, the median of 11
scans, on a machine that reports 4 cores (how its vCPUs map to physical cores is not known here).
- Contiguous chunks (`2026-12-22-kem-ct-scan.json`, 69b6cd1): 1.89 to 1.92 times one thread on 2
  threads, 1.63 to 1.71 on 3 and 2.16 to 2.25 on 4. The fall at 3 threads hit the falsifier: the
  slowest chunk sets the time.
- A shared counter, each thread taking the next ciphertext (`2026-12-22-kem-ct-scan-2.json`,
  3e68e9e): throughput grows with every thread in all six rows. On 4 threads, `decaps` gives 2.20
  to 3.11 times one thread and the prepared decapsulation 3.22 to 3.97.

With prepared keys and 4 threads, a scan decapsulates 14,584 X-Wing ciphertexts per second against
1,378 with `decaps` on one thread, 10.6 times as many; for ML-KEM-768 61,832 against 6,300, and for
ML-KEM-1024 49,430 against 3,898.

### 16.10 X-Wing's two halves in parallel

Within one X-Wing operation, the ML-KEM-768 part and the X25519 part read and write disjoint
arrays until the combiner. Print them as separate programs, prove in Lean that running them one
after the other, in either order, then the combiner, gives what the current program gives, and
run the two on two threads in the crate. Each part keeps its constant-time theorem; the threads
rest on Rust's guarantee that they share no mutable data, which no theorem here covers. The
same holds for the `k^2` entries of `Â` in the prepare program. This is for latency (one payment,
one decapsulation); for a scan, 16.9 uses the cores better.

Would show it wrong: a latency gain smaller than the cost of starting the threads.

### 16.11 Prepared arrays that decapsulation only reads

16.1 left one thing unproved: that the prepared decapsulation leaves the prepared key's arrays
as they were. So the Rust copies them on every call. In `spec/kem`: a function that computes the
arrays a statement may write, a theorem that running a statement leaves every other array
unchanged, and, from it, that `decapsPreparedProg` for ML-KEM-512, -768, -1024 and X-Wing never
writes the prepared arrays. Then the printer takes such parameters as `&[u64]`, and
`decaps_prepared` stops copying.

Would show it wrong: a prepared program that writes one of those arrays, or a printed function
that rustc rejects with the shared borrow.

### 16.12 The select in the build without barriers

Memcheck on the build without barriers reports 226 loads at decapsulation's final select, where
rustc picks the shared secret or the rejection key with a `cmove` on a pointer and loads from it,
so the address depends on whether the ciphertext re-encrypts (16.2's records). At `c722a44` there
were none. Find the change between `c722a44` and `f1eb48f` after which rustc compiles the select
this way, and print the select in the build without barriers so that it compiles to selects on
values, as the default build does. The build without barriers is a point of comparison and has
no barriers by design, so the claim is about this one select, not about that build being
constant time.

Would show it wrong: no printed form of the select that keeps the same program and compiles to
selects on values.

### 16.13 Prepared keys for the sender

A sender who pays one recipient more than once can sample that recipient's `Â` once. New
programs: `prepareEkProg p`, which samples `Â` with `ρ` secret as encapsulation does now, and
`encapsPreparedProg p`, which runs encapsulation's steps with `Â` read from the prepared key.
Both keep the recipient-key property of `KemImpl/RecipientKey.lean`: the trace is the same for any
two recipients' keys, apart from the bit per entry that encapsulation publishes today, which
`prepareEkProg` publishes once. Correctness as 16.1: the KEM whose encapsulation runs the two in
turn refines `MLKEM.det p`. For X-Wing only the ML-KEM-768 part is prepared. By arithmetic on
`bench/results/2026-12-22-kem-ct-profile-3.json`, `Â` is 1.84 of ML-KEM-768 encapsulation's 2.48
million instructions. Note 000003 of anthropics/crypto-notes at `a9d52cd` (MIT or CC0) reports encapsulation on a precomputed key 2.5 to 3.4
times faster than from the encoded key (its numbers, not re-run here); its precomputation is
allowed to show `ek` in its trace, which this item must not. The use is repeat payments to one
meta-address; a stealth payment to a new recipient gains nothing.

Would show it wrong: a trace of either program that differs between two recipients' keys beyond
the published bits, or a prepared encapsulation that saves less than `Â`'s share.

Result (2026-12-23, merged at 9806c08): `prepareEkProg` and `encapsPreparedProg` for ML-KEM-512,
-768, -1024 and X-Wing's ML-KEM-768 part. Lean proves each constant time (`*_prepare_ek_ct`,
`*_encaps_prepared_ct`); with every array secret, `prepare_ek`'s trace is the same for any two
recipients' keys up to the bit per entry that encapsulation publishes, and the prepared
encapsulation's trace is the same for any two inputs (`*_prepare_ek_trace`,
`*_encaps_prepared_trace`, `KemImpl/RecipientKey.lean`); the KEM whose encapsulation runs the two
in turn refines `MLKEM.det p` and `XWing.det` (`mlkem_encaps_prepared_refines`,
`xwing_encaps_prepared_refines`), and so does encapsulating several times with one prepared key,
since no store writes the prepared arrays (`*_encaps_prepared_keeps`). In Rust, `prepare_ek`
checks the key once and `encaps_prepared_derand` encapsulates from the prepared key, both under
16.14's guard. The tests compare them with `encaps_derand` and libcrux on the vectors and random
rounds, `prepare_ek` refuses the ACVP keys that the key check refuses, and memcheck reports
nothing with the prepared key and the randomness undefined. Record (`2026-12-23-kem-ct-profile.json`,
e49eff1): encapsulation from the prepared key takes 0.336, 0.233 and 0.184 of `encaps`'s
instructions per call for ML-KEM-512, -768 and -1024 and 0.505 for X-Wing with barriers (0.298,
0.208, 0.164 and 0.492 without).

### 16.14 Processor modes, and the caller's rules

Constant time on real processors needs modes the crate does not set today. On AArch64 the crate
sets DIT around each call where the processor has it, and restores the caller's value; on x86-64
it sets MXCSR to the value in Intel's guidance on MXCSR-dependent timing around each call, for the
vector multiplications rustc may emit, and restores it. Both are hand-written in `src/ct.rs`, as
`vb` is. DOITM is the operating system's to set, and the README says so. The docs gain the
caller's rules that notes 000003 and 000004 of anthropics/crypto-notes at `a9d52cd` (MIT or CC0) state for their code and that apply here:
stored keys must be authenticated (note 000004 recovers a FrodoKEM secret matrix from whether
altered stored keys load; whether the same holds for an ML-KEM decapsulation key, whose hash
check covers `ek` and not the secret vector, is checked here before the docs say it), a public
key's checks and what a degenerate key allows, and that on Apple M2 the data memory-dependent
prefetcher acts on the decrypted ML-KEM message even under DIT (note 000003's finding, not re-run
here). The wallet's and the kit's guidance on viewing keys follows.

Would show it wrong: a call that returns with DIT or MXCSR changed from the caller's value.

Result (2026-12-23, merged at e170e08): every API call takes a guard (`ct::Modes`) that sets MXCSR
to 0x1fbf on x86-64 and PSTATE.DIT on AArch64 where the standard library reports FEAT_DIT, and
restores the caller's value. `tests/modes.rs` sets several caller values before each entry point
and checks them after, natively and under qemu-aarch64 with CPU models with and without DIT; no
call returned with a mode changed, and removing the restore makes the test fail. The stored-key
question: whether an ML-KEM key loads says nothing about its secret (`mlkem_dkCheck` proves the
check reads `ek` and `H(ek)` only, and a test flips every bit), but overwriting chosen bits and
watching whether a ciphertext keeps its shared secret recovers the whole key, as note 000004's
second method does for FrodoKEM, and flipping bits of an expanded key also leaks (tested,
`tests/caller.rs`). So the docs require stored keys and seeds to be authenticated before use,
and the wallet's and the checklist's READMEs say so. DOITM is the operating system's to set; the
M2 prefetcher finding is note 000003's, not re-run here. Open: what the bit-flip answers give
towards the key, and the record, which `record.py` now extends with the qemu step.

### 16.15 A faster library for scanning only

Note 000003's library (anthropics/crypto-notes at `a9d52cd` (MIT or CC0), `notes/000003-fast-mlkem-mldsa/code`), pinned and fetched, as a wallet
backend that only decapsulates while scanning: suite 0x03 (ML-KEM-1024) and the ML-KEM-768 part
of 0x01, with X25519 from `kem-ct`. Its listed leakage for decapsulation on a precomputed key is
the ciphertext alone, less than our prepared decapsulation's policy (`ek`, the ciphertext and
`Â` public); its encapsulation may depend on the recipient's key, so the wallet never sends with
it. Its proofs are its own and are not re-run here unless a record says so. The wallet's
differential test runs it against `kem-ct` on the vectors and random rounds, and the scan record
gives both backends on the same machine.

Would show it wrong: an output that differs from `kem-ct`'s, or a scan no faster than `kem-ct`'s
prepared scan on the same machine.

Result (2026-12-23, merged at a00580b): a receiver can ask for the library as its scanning
backend (`Receiver::with_backend(Backend::FastPq)`); `kem-ct` stays the default and does all the
sending. `wallet/scripts/fetch-fastpq.sh` fetches the library's directory at `a9d52cd` outside
the repository, and `build.rs` checks the checkout and builds it. For suite 0x01 the library runs
the ML-KEM-768 part, and a new `kem-ct` program runs the X25519 part and the combiner
(`KemImpl.XWing.combineProg`, constant time with the ciphertext public by `xwing_combine_ct`);
that it agrees with `decaps_prepared` is tested, not proved. The backend's type has no
encapsulation, so `sap::send` cannot take it (a doc test that must fail to compile). On the
merged tree the wallet's tests pass with the library: 300 random rounds per KEM against `kem-ct`,
and liboqs's, ACVP's and draft-06's vectors on its prepared keys. The library's SOUNDNESS.md says
its claims about machine code do not hold where the linker drops unused sections, which rustc
does by default, so for the wallet's programs its proofs cover the assembly and C text only.
Record (`2026-12-23-kem-ct-scan.json`, 12df313, a batch of 512, the median of 11 scans, on an idle
machine): on one thread the library decapsulates 269,407 ML-KEM-768 and 215,806 ML-KEM-1024
ciphertexts per second against `kem-ct`'s 19,327 and 14,579 on prepared keys, and a wallet scan of
suite 0x03 runs at 88,682 ciphertexts per second against 13,398; for suite 0x01, whose X25519 half
stays in `kem-ct`, 16,904 against 9,319. Neither half of the falsifier was hit. Open: `kemdiff`
with the backend, and any run on AArch64.

### 16.16 Timing and taint tests with the receiver's key secret

Notes 000003 and 000004 of anthropics/crypto-notes at `a9d52cd` (MIT or CC0) come with tools for statistical timing tests, for tracking secret
bytes through compiled code one step at a time, and for finding conditional moves from memory.
Their own runs treat the public key as public. Run them on `kem-ct`'s encapsulation with the
receiver's public key marked secret, and on decapsulation and the prepared forms as memcheck
does, on both builds. Memcheck reports branches and addresses on the path it runs; a tracer that
compares runs under different secrets, and timing tests on an idle machine, add what memcheck
misses, such as a conditional move on an address (16.12) and time.

Would show it wrong: a branch, an address or a timing difference that follows the receiver's key
in encapsulation, or the secret key in decapsulation.

Result (2026-12-23, merged at 7183d52): `spec/kem/analysis/ct-tools/` fetches the tools at
`a9d52cd` and checks them against a lock, and an adapter crate gives six operations per KEM
(encapsulation with the receiver's key secret, decapsulation with the key secret, and the
receiver's and the sender's prepared forms), for the default build and the build without
barriers. On the merged tree `ct.sh check` passes: on the default build steptaint reports nothing
beyond the accepted branches (the key checks' results and SampleNTT's published bit), and cmov
finds no conditional move from memory in the crate's code. On the build without barriers both
show the compaction's branches and the implicit-rejection select's loads that memcheck and 16.12
found. Before 16.14's guard steptaint also reported that build's vector multiplications on
secrets under the process's MXCSR; with the guard it reports none. Nothing here is proved, and
the runs cover the paths the inputs took. Record (`2026-12-23-kem-ct-taint.json`, 12df313):
`ct.sh selftest` and `ct.sh check` pass; steptaint runs the 24 operations of the default build with
no report beyond the accepted branches, and cmov finds no conditional move from memory in it beyond
8 accepted ones outside the crate's code (the standard library's time and file metadata, and the
debug-information reader). On the build without barriers cmov finds 256, in the 8 decapsulation
functions. Open: the timing test on an idle machine (it needs scipy, not installed here).

Order (the owner, 2026-12-22, "start the prepared keys", then "try to optimize may be also
parallelize"): 16.1 now, and 16.2 beside it through the driver, its generated files printed again
when it is merged after 16.1; 16.8 on an idle machine once 16.1 is merged; 16.3, 16.4, 16.5, 16.9
and 16.10 after 16.1; 16.6 and 16.7 last.

Then (the owner, 2026-12-23, "go ahead with 16.3 X25519 with fewer limbs, do also until 16.7 and
solve open technical items as well"): 16.3, 16.11, 16.12, 13.7, the wallet's part of 16.4 and
16.7's design note at once; 16.5 and 16.6 once 16.3 and 16.11 are merged, since both change the
programs they emit; the SDK's part of 16.4 waits for 15.2; the records on an idle machine last.
16.10 is not in this round.

Then (the owner, 2026-12-23, "go ahead", after notes 000003 and 000004 of anthropics/crypto-notes):
13.8, 14.10, 16.13, 16.14, 16.15 and 16.16 added, with the shared calls in 16.7's note. 13.8, 14.10,
16.14 and 16.16 do not change the programs and can start at once; 16.13 with 16.5 and 16.6 once
16.3 is merged; 16.15 after 16.14's rules are in the docs.

Status (2026-12-23): merged and pushed: the wallet's part of 16.4 (8190d99),
16.7's design note (c07738b), 16.11 (38c0603), 13.7 (849cf82), 16.12 (6670a5f), 16.3 (20e01f6),
16.14 (e170e08), 16.13 (9806c08), 16.5 (5d246ee), 16.16 (7183d52), 14.10 (0e2f41b) and 16.15
(a00580b), 13.8 (ff0d192) and 16.6 (e49eff1). The records were re-run on an idle machine at e49eff1
and 12df313 and committed at 7433694; their first runs at e49eff1 found four record scripts out of
date (fixed in dfc0ec0, c8fd621, 050ad48 and 12df313), and the cold Lean build of `spec/wasm` fit in
this machine's memory with one Lean thread only. The docs were brought up to the records in four
groups (audit, reports, platforms and the crate; merged at 2b87679, 4e71682, 2407cc8 and
1f091c9), with `audit/trust-base.md` on the new lean-spec-check record (86901cb).
Then the eight records that ran on files PLAN 16 changed were re-run on an idle machine at 4e71682
and merged at 2cfb3e6: the wallet's 61 tests, the vector regeneration (the six files differ only in
their commit field, and were restored), the Lean and Rust traces (equal), the ERC behavior tests,
the scenarios, the end-to-end run, the kit (every expectation met) and the hidden-suite measurement
(20,000 payments found by their receiver under their suite, none missed or found by another).
`spec/kem/check.py` and `audit/check.py` report every record current. In `bench/hidden-suite` the
today form is timed through the wallet's scan, which runs on prepared keys since 16.4, while the
hidden form and its control decapsulate from the encoded key; hidden over the control is 1.71 to
1.88 (`2026-12-23-hidden-suite.json`), as before (1.71 to 1.97 at 24934bc). Open: the hidden form
on prepared keys. Under qemu the crate's ML-KEM-1024 encapsulation took 1,720.4 us against 707.4
for its key generation (`2026-12-23-a64-qemu.json`), which sets the low end of the emitted code's
ratio (1.84); one run, so it may be noise. Their docs merged at 92a31f4 and 3b782dd: every doc
that gave the hidden form's cost against today's form now compares it with the control on the same
code, and says the wallet's own scan is faster still on its prepared keys. Left as they were: the
mainnet monitor (2026-12-17, not re-run at the owner's request), and the ERC drafts' and
`checklist/descriptors/`' record citations, which change only with the owner's approval.

Status (2026-12-22): 16.1, 16.2 and 16.8 done, and 16.9 in `kem-ct`, merged at 24934bc with the
records and docs. Next by expected gain: 16.3,
since X25519 is 2.52 of 3.35 million instructions in X-Wing's prepared decapsulation; then 16.4,
16.5 and 16.10; 16.6 and 16.7 last.

Re-runs (2026-12-22, 642ed6e): the records that ran on files 16.1 and 16.2 changed were re-run at
24934bc on an idle machine: ARM64 emit and qemu, x86-64 emit and native, the Wasm build and V8 (two
passes), `kem-ct-wasm`, the wallet's differential test, suites, cargo test and vectors, and the
hidden-suite measurement. All pass, and the emitted code is unchanged. The emitted code's ratio to
the crate went up (qemu 3.1 to 6.4, native 2.7 to 4.9) because the crate got faster. X-Wing's Wasm
times moved by up to 2 times between runs (6,600.2 and 3,328.9 us for the crate's keygen), so no
X-Wing ratio is given. The Anneal record was re-run at 1f2091e (cac1a20,
`2026-12-23-kem-ct-anneal.json`), with the toolchain in RAM since the disk is nearly full: the
helpers' proof checks as before, and with the buffers in fixed-size arrays capture now refuses
`ek_check` at the `into_iter` of a `for` loop over a range, where before it refused the `Vec`. Not
re-run: the mainnet monitor. Blockscout still answers 403 with a bot challenge (2026-12-23), and
publicnode refuses log queries over old blocks without a personal token.
