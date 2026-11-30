# Plan

This branch holds the plan for this repository. It is never merged into `main` and never opened as
a pull request to the parent repository. The work itself lands on its own branches.

## 1. What the repository shows

A privacy protocol that pays a stranger needs a KEM ciphertext, so its privacy lasts at most as
long as that KEM. The repository shows, with code that anyone can run:
- what each KEM costs a privacy protocol (benchmarks and derived costs, done);
- how many classical ciphertexts already sit in Ethereum's permanent history (census, done);
- a formal specification of a stealth address protocol (SAP) and a note-encrypting pool, written
  once over a KEM interface, whose correctness is proved once from the KEM's own correctness;
- that swapping the KEM is agile end to end: from registering suites to a break, a switch, a
  migration and a retirement, in a wallet and in Railgun, with nothing changed but the KEM.

The post's text joins the repository on the day it is published.

## 2. Who builds what

| Part | Directory | Builder |
|---|---|---|
| Benchmarks, census, costs | `bench/` | the research side, done |
| Specification, checked | `spec/lean/` | the build session |
| Swaps in a wallet, and the end-to-end run | `wallet/` | the build session |
| The swap in Railgun | `railgun/` | the build session |
| Integration into the kohaku-rs fork | kohaku-rs | later, after `wallet/` |

The build session works in this repository alone, on branch `claude/ethereum-crops-architecture-d2zzrs`.
Its Lean toolchain install is allowed by `.claude/settings.json`.

## 3. The specification must work first

The demonstrations claim to follow the specification, so it has to check before they do.

- **Done when:** `cd spec/lean && lake build` succeeds with Lean 4.36.0, every theorem elaborates,
  `#print axioms` on `scan_correct`, `spend_correct`, `hybrid_correct`, `agile_scan_correct` and
  `pool_receive_correct` lists only Lean's standard axioms, and the `#eval` lines print `true`,
  `true`, `true`, `some 42`, `some 42`.
- **Fixes:** a statement that does not elaborate may be repaired, never weakened. Each fix is
  recorded in the commit message.
- **Would show it wrong:** a theorem that cannot be proved without an extra axiom, or without a
  hypothesis beyond the KEM's (and the AEAD's) correctness.
- **Not covered:** privacy. Correctness is checked here; recipient unlinkability, reduced to the
  KEM's ANO-CCA and IND-CCA, is a later step in a framework for game-based proofs such as VCVio.
- **Blocked on:** the Lean toolchain being allowed in the environment that builds it.

## 4. Swaps in a wallet (`wallet/`)

A Rust crate that mirrors the specification: a `Kem` trait with its types and three functions, the
SAP written once over it, a suite registry, and an envelope
`suite_id || kem_ciphertext || view_tag || sealed_note`. The key derivation hashes the shared secret
with the suite id, the receiver's public key and the ciphertext, and the view tag is derived apart
from the stealth tweak.

Suites: X-Wing (X25519 and ML-KEM-768), and ML-KEM-768 with FrodoKEM-640. ML-KEM comes from a
formally verified implementation (libcrux-ml-kem or mlkem-native), FrodoKEM from liboqs. Each
suite's KEM is tested for the one hypothesis the specification takes, that decapsulation returns
the encapsulated secret, on $10^4$ random cases.

A differential trace ties the crate to the specification: the specification's toy suites, ported
to Rust, give the same announcements and scan results as its `#eval` lines on a fixed list of inputs.

Scenarios, on a local chain or a test network with ERC-5564's announcer and ERC-6538's registry:
1. a payment under X-Wing, scanned and spent;
2. the wallet puts X-Wing on its deny list; the sender falls back to the receiver's second suite,
   and the receiver finds the payment with no new registry entry, while earlier X-Wing payments
   are still found;
3. a new suite (ML-KEM-1024 or HQC-1) swapped in: a new `Kem` implementation, its correctness test
   and one line in the suite list, nothing else;
4. an envelope relabelled with another suite's id, which must be refused;
5. a canary: a challenge ciphertext whose plaintext's hash is on chain; revealing the plaintext (in
   the test, by the party holding the secret) puts the suite on every watching wallet's deny list;
6. a stealth address that is a frame account (EIP-8141) rotates its signing key and writes its new
   ERC-6538 entries in one frame transaction, and a registry write on its behalf with an ECDSA
   signature it did not make is refused through the EIP-1271 path;
7. optional: the account's validation refuses a scheme whose canary was claimed; if the mempool
   refuses the read, the refusal and its reason are the result;
8. no public-key encryption at all: two wallets with a seed shared once, payments to addresses
   derived from it by a PRF, found by a gap-limit scan, the seed ratcheted after each.

**Claim:** swapping the KEM needs only the new suite's KEM and its correctness test, with the SAP
code and its checked proof unchanged, and falling back on day 0 needs no transaction from the
receiver.

**Would show it wrong:** a differential trace differs; scenario 2 needs a receiver transaction;
scenario 3 changes code outside the new suite and the suite list; scenario 4 is accepted; scenario
6's forged registry write is accepted.

**Measure:** scan time per entry per suite; envelope bytes; lines changed in scenario 3; gas for
scenario 6's single frame transaction against the same steps sent separately.

## 5. The end-to-end run

One scripted run, from a clean chain, that takes a receiver through every step of the swap process
and records each step's transactions, timings and wallet state:

| Step | What happens | What is checked |
|---|---|---|
| prepare | the receiver registers X-Wing and ML-KEM-768 + FrodoKEM-640 in its preferred order; both suites are already in the wallet | no code is added later in the run |
| pay | senders pay under X-Wing, in the SAP and in Railgun | scan and spend succeed |
| detect | X-Wing's canary is claimed | every watching wallet sees it without other input |
| decide | wallets put X-Wing on their deny lists | no global switch, no admin key |
| switch | new payments use the second suite | no receiver transaction, no contract change |
| migrate | the receiver's frame account rotates its key and replaces its registry entries in one transaction | one transaction, and a forged registry write refused |
| retire | X-Wing is removed from the receiver's list; old X-Wing payments are still found, as public | nothing lost, nothing new under X-Wing |

The run's checks are the scenarios' checks, in order, on one chain and one wallet state.

## 6. The swap in Railgun (`railgun/`)

Railgun seals a note's opening under an Ed25519 key agreement (SHA-256, AES-256-GCM). Its transfer
ciphertext has four fixed words, two fixed blinded viewing keys and two variable fields,
`annotationData` and `memo`. The proof's public inputs are the Merkle root, a hash of the whole
bound parameters (ciphertexts included), the nullifiers and the commitments, and the `Transact`
event emits the ciphertexts with their `memo`. So a KEM ciphertext in `memo` is bound by the proof
and reaches receivers with no circuit change. Shield ciphertexts have fixed fields only.

Railgun's contracts at commit `36bcf5e` are fetched and deployed locally, never copied into this
repository (they carry `UNLICENSED`). Railgun's engine is MIT and may be used as a dependency.

1. a transfer as today, proved and mined, and found by the receiver;
2. a hybrid transfer: the ECDH half in the blinded viewing keys as today, an ML-KEM-768 ciphertext
   and a suite id in `memo`, and the note's AES key from a combiner over both secrets, with the same
   circuit and contracts; a receiver with the new address version finds it, and a wallet that knows
   only today's scheme skips it without error;
3. the post-quantum half switched to FrodoKEM-640, again with no contract or circuit change;
4. a relayer that alters the `memo` envelope, which must make the proof fail;
5. with a decrypted opening and without the spending key, no valid proof: a KEM break costs privacy
   only;
6. a shield to another user, whose fixed ciphertext has no room for a post-quantum one; expected to
   need a contract change, while a shield to oneself needs no KEM;
7. the receiver's address: a new version carrying the post-quantum key, or a hash of a suite list.

The pool-shaped part of the specification (`pool_receive_correct`) is the receiver these follow,
with a differential trace as in section 4.

**Claim:** Railgun can swap its note KEM to a hybrid post-quantum suite, and swap the post-quantum
half again, with no circuit change and no contract change; only shields to another user need one.

**Would show it wrong:** scenario 2 or 3 needs a contract or circuit change (a length limit on
`memo`, a check elsewhere in the wallet contract, an event that drops it); scenario 4's altered
envelope verifies; scenario 5 yields a valid proof.

**Measure:** added calldata and gas per output; proving time with and without the envelope; scan
time per note per suite.

**Fallback:** if Railgun's circuit artifacts cannot be run, scenarios 1 to 4 compute the bound
parameters' hash over both ciphertexts and check that the proof's public inputs keep their shape.
That is a weaker result and is reported as one.

## 7. Rules

- Every number is a dated JSON file in `bench/results/` with the commit, the command and the inputs.
- A mined transaction worth keeping becomes a fixture, since test networks reset.
- Keys come from the environment and are never committed or printed.
- Third-party code keeps its license: fetched by commit where it may not be copied.
- What would show a claim wrong is fixed in this plan before the work, and not edited after a result.
