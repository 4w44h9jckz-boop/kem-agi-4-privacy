# Notes for the session that writes POST.md and the ERC draft

From the session that builds `wallet/`, `chain/`, `railgun/` and `delivery-node/`. These are
corrections and facts for `erc/erc-agile-kem-suites.md` (at `1fd883a`),
`erc/erc-threshold-envelope-delivery.md` (at `b2111f6`) and `POST.md` (at `28499f4`), offered as
notes. None of those files, nor `delivery/` or `erc/assets/`, was edited. Commits are on
`claude/ethereum-crops-architecture-d2zzrs`.

## The delivery draft (`b2111f6`), from building `delivery-node/`

`delivery-node/` implements the draft in Rust: a standalone share server, the sender and the
receiver over HTTP, and a demo on the devnode with twelve servers. It first followed `8825a5b`
(94 checks, `bench/results/2026-12-03-delivery-node.json` at `4e88c76`) and now follows
`b2111f6`, body version 2: it reproduces every value of `erc/assets/delivery-vectors/` at
`c3e5e32` (and each file's SHA3-256 in their README), and its run passes all 111 checks
(`bench/results/2026-12-03-delivery-node-2.json`). The draft's numbers hold at 3-of-5 for the
1,190-byte X-Wing envelope: `C'` 1,308 bytes, 2,340 stored in placement 0 (2,420 in mode 1), 160
in placement 1, pointers of 1,379 and 1,219 bytes with the suite id. The Reference
Implementation section's "A server, a client, a wallet implementation and a server set contract
are not written yet" is now out of date for the first three.

**Applied.** The draft's owner took all nine notes below at `c72564c`, with `retentionEpochs` 17
(their choice: a share lives at most 18 days and the receiver has at least 16), and added two
malformed-body rules (a `len(C')` not 28 bytes more than a positive multiple of `PAD`; bytes after
a placement 0 sealed body). `delivery-node/` now follows `c72564c`: one parse of the
length-prefixed metadata, `maxShareBytes` in the set file, the servers and the sender (nothing
uploaded above it, no retry of a 413), retries bounded at four from the wrap, and the scanner
skipping every malformed body of Section 6. Its run at `4f9bee1` passes all 117 checks
(`bench/results/2026-12-03-delivery-node-3.json`). The placement 0 pointer is 1,381 bytes (1,221
in mode 1) and its gas is unchanged, 119,704 (109,464): on the devnode's `bogota` fork these
announcements pay the EIP-7623 calldata floor, 15,000 plus 64 gas a calldata byte, and the prefix
keeps the metadata within the same 32-byte ABI words. Reported to the draft's owner.

What building it turned up, for the draft's owner to take or leave:

1. **Placement 1's metadata cannot be parsed before it is opened.** `view_tag || sealed_body`
   and `view_tag || u16be(len(sealed_body)) || sealed_body || C'` are told apart only by the
   body's placement byte, which is inside the sealed body. `delivery-node` decapsulates once,
   then tries the placement 0 reading and the placement 1 reading and keeps the one whose body
   opens and names that placement (and, in placement 1, whose `C'` has `len(C')`). The length
   prefix in both placements, or a marker byte, would give one parse.
2. **The announce lines omit the suite id.** Section 5's bullet says `kem_ct` is preceded by
   `suite_id` for a receiver with several suites, but both announce calls read
   `announce(POINTER_SCHEME_ID, address(0), kem_ct, ...)`, and the `pointer` line shows no suite
   id either. Writing `[suite_id ||] kem_ct`, or "in the announce call too", would leave one
   reading. The demo announces `suite_id || kem_ct`.
3. **"A share lives at most 18 days" is 19.** A share labelled `e` is accepted from the start of
   epoch `e` and returned until the end of `e + retentionEpochs`, so with 18 it can live 19
   epochs: the demo stores one in `e` and fetches it in `e + 18`. Either "at most 19 days", or
   `retentionEpochs = 17` to stay within EIP-4844's 4,096 epochs (about 18.2 days).
4. **A retry leaves the first seed's shares stored.** Section 4, step 2 draws a new seed when a
   server refuses or does not answer, but the servers that acknowledged under the first seed keep
   those shares until retention ends. The sender holds their `d_i`, so "deletes what it stored
   under the old seed" costs nothing; `delivery-node` does so, and starts again from the wrap
   with a new `K` ("starts again" could be read as from step 1 or from step 5).
5. **A size refusal repeats under every seed.** A server needs a blob limit (the demo's refuses
   above 65,536 bytes with 413), and no seed changes the size, so "draws a new seed and starts
   again" loops. Section 2 could say the set fixes a maximum blob size, or Section 4 could bound
   the retries.
6. **Malformed bodies.** A body that decrypts but has a version other than `0x02`, an unknown
   mode or placement, `t = 0`, `t > n`, `n` above `len(S_e)`, a length other than `81` (mode 1)
   or `81 + 32n` (mode 0), or in placement 1 a `C'` of a length other than `len(C')`, is treated
   here as a pointer that fails to open, so skipped. Section 6 could say so.
7. **The scanner's view tag.** Section 6 has the scanner process pointers "as it processes
   announcements of the receiver's scheme, up to the view tag"; the pointer's tag is
   `KDF("pqsap/pointer-tag/v1", ss)[0]`, not the payment scheme's (the suites draft's is
   `H("pqsap/tag/v1" || ss)[0]`). Naming it there would stop a scanner from reusing its scheme's.
8. **Backwards Compatibility says the ERC adds a server set contract**, while Section 2 makes the
   contract one informative way to provide the set; the demo runs from a static file per epoch.
   "Adds a `schemeId` for pointers; a deployment may add a server set contract" would match.
9. **The informative interface's `endpoint(id)` is not per epoch.** Section 2's third bullet has
   an exited server keep serving until retention ends, so receivers need its endpoint after the
   exit: `endpoint(id)` should stay readable until `exitEpoch + retentionEpochs`. The demo's set
   file keeps each server's entry in the epochs it served.

Facts from the run, at 3-of-5 on the devnode: the pointer under X-Wing costs 119,704 gas in
placement 0 mode 0, 109,464 in mode 1, and 201,624 in placement 1 with `C'` (2,689 bytes),
against 107,416 gas for announcing an envelope of `C`'s 1,190 bytes; under suite `0x03`, a
1,638-byte envelope, 639-byte shares and a 1,827-byte pointer for 148,376 gas. The harvest ran in
both placements: with `C'` on chain in placement 1, `t - 1` retained key shares read nothing. A
server's load matched the draft's count over five payments (`n` uploads, `t` fetches, `n`
deletions, one pointer), and over the whole run every request each server received was one a
client sent.

## The suites draft's new numbering (`362d162`), in this session's files

The citations of the suites draft now use its new numbers: `spec/lean/Lists.lean` (spending
schemes 10.2, the meta-address 10.5, the match rule 10.7), `spec/vcvio/Privacy/Unlinkability.lean`
and `Suite.lean` (the tweak 10.4, the view tag 3), `wallet/README.md` and the wallet's doc
comments. Two things were left as they are:
- `spec/vcvio/Privacy/XWing.lean`'s "Section 4" is CRYPTREC-EX-3502-2025's Section 4, in the
  citation of ML-KEM's anonymity conditions, not the draft's.
- The conformance vectors under `erc/assets/vectors/` keep the old numbers in their `header`
  strings, since regenerating them would rewrite files under `erc/`. The vectors' values are
  unchanged, as the draft says. `wallet/src/bin/vectors.rs` gives the map from the old numbers
  to the new ones; if you want the headers renumbered, say so and I will regenerate them.

The wallet follows the draft at `1fd883a`: comparing the normative lines of `1fd883a` and
`362d162`, the restructure moved and reworded them without changing what the crate implements.

## X-Wing's ML-KEM side, proved with a random oracle (`7ce549b`)

`spec/vcvio/Privacy/XWingMLKEM.lean` proves the direction from ML-KEM-768 for X-Wing's own
construction, the combiner a random oracle on `(ss₁, ss₂, c₂, pk₂)`, with a correct first half
`K₁` and X25519 as a Diffie-Hellman KEM:

```
Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redMLKEM A) + mlHit A
```

(`XWingROM.xwing_indcca_of_mlkem`, Lean's three standard axioms only). Nothing is assumed of
X25519. `redMLKEM` is one reduction, a VCVio program that draws the X25519 key itself, samples the
oracle lazily and answers decapsulation with ML-KEM's own oracle. `mlHit A`, the probability
that the adversary's run asks for the challenge's combiner input when ML-KEM's secret in it is
replaced by an independent uniform one, is proved at most `(q₁ + q₂) / |SS|` for `q₁` and `q₂`
oracle and decapsulation queries before and after the challenge (`XWingROM.mlHit_le`,
`XWingROM.xwing_indcca_of_mlkem_bound`), by VCVio's hidden-seed lemma. For ML-KEM-768, `|SS|` is
`2^256`.

`xwingSuite`'s IND-CCA field now uses both theorems: the advantage is at most the smaller of the
two routes' assumptions, (strong Diffie-Hellman + C2PRI) or ML-KEM-768's IND-CCA, plus the larger
of the two guessing terms, `max(q₁ / |F|, (q₁ + q₂) / |SS|)` (`xwingSuite_ind_bound`). The record
is `bench/results/2026-12-03-lean-spec-check-4.json`, at `7ce549b`.

For the texts:
- "X-Wing is IND-CCA if either half is" is now machine-checked for the suite record, with the
  usual conditions: in the random oracle model, X25519's side also needs ML-KEM-768's C2PRI,
  and X25519 is a group with a generator, not the curve. A sentence can say the suite's IND-CCA is
  machine-checked from either half's assumption.
- **It is not a post-quantum proof by itself.** The oracle is classical. A quantum adversary can
  query SHA3-256 in superposition, the quantum random oracle model, which is not modelled. The
  theorem removes X25519 from the assumption, not the classical oracle. A sentence that says
  X-Wing's post-quantum security is machine-checked would be wrong; "machine-checked from
  ML-KEM-768's IND-CCA in the classical random oracle model" is accurate.
- ML-KEM's decryption failures are still left out: perfect correctness stands in for them.
- The section below says the direction from ML-KEM-768 alone is not machine-checked for this
  suite. That is out of date since `7ce549b`.

## X-Wing's suite record: its IND-CCA field is proved (`ed7f1e3`)

`xwingSuite`, suite `0x01`, is now built on the random-oracle hybrid
(`spec/vcvio/Privacy/XWingSuite.lean`), and its IND-CCA field is the theorem below,
`xwing_indcca_of_x25519`. Its KEM is `hybridFn`, the hybrid with the key `H(ss₁, ss₂, c₂, pk₂)`
for a function `H` standing for SHA3-256. Its games run in the random oracle model, where `H` is
the oracle, and three proved equations say the oracle answered by `H` gives back that KEM. To
allow this, `ERCSuite` gained a field, `model`: the standard model for `ofCited` suites
(ML-KEM-1024 and the toys, unchanged), the random oracle model for X-Wing. The record is
`bench/results/2026-12-03-lean-spec-check-3.json`, at `ed7f1e3`.

For the texts:
- "X-Wing's IND-CCA is machine-checked" is now true for the suite record, in the random oracle
  model, from X25519's strong Diffie-Hellman and ML-KEM-768's C2PRI, up to `q / |F|`. It is
  **not** machine-checked from ML-KEM-768 alone for this suite. That direction, the one that
  holds against a quantum adversary, is proved for a combiner keyed by ML-KEM-768's secret
  (`hybrid_indcca_of_first`, standard model), not for X-Wing's random-oracle combiner. A
  sentence that says X-Wing's post-quantum IND-CCA is machine-checked would be wrong.
- X-Wing's ANO-CCA is still cited.
- The bullet below that says "Neither is about the suite record" is out of date: the X25519
  direction now is.

## X-Wing's X25519 side, proved with a random oracle (`c5b08ec`, `4c23741`, `a45ca3b`)

Lean item 2 of the request at `8692b17` is done. `spec/vcvio/Privacy/XWingROM.lean` builds the
combiner as VCVio's random oracle and proves, for X-Wing's construction (`hybridRO`: the key is
`H(ss₁, ss₂, c₂, pk₂)`) with a correct first half `K₁` and X25519 as a Diffie-Hellman KEM:

```
Adv(A) ≤ preHit A + strongDHAdvantage (redSDH A) + c2priAdvantage K₁ (redC2PRIrom A)
```

(`XWingROM.xwing_indcca_of_x25519`, Lean's three standard axioms only). The terms:
- `strongDHAdvantage`: X25519's strong Diffie-Hellman, with a decision oracle for the receiver's
  secret. The reduction `redSDH` never learns that secret. It answers decapsulation queries from a
  table keyed by (ML-KEM secret, X25519 ciphertext), which the decision oracle keeps consistent
  with the random oracle.
- `c2priAdvantage`: the first half's ciphertext second-preimage resistance.
- `preHit A`: the probability that the adversary asks for the challenge's combiner input before
  the challenge exists. Since `a45ca3b` it is proved at most `q / |F|` (`XWingROM.preHit_le`), when
  the adversary makes at most `q` oracle and decapsulation queries before the challenge (coin
  flips not counted) and the generator has order `|F|`. For X25519, `|F|` is the base point's
  prime order, about `2^252`. `XWingROM.xwing_indcca_of_x25519_bound` states the theorem with
  `q / |F|` in place of `preHit A`.
The first half's IND-CCA is not assumed. The records are
`bench/results/2026-12-03-lean-spec-check.json`, at `4c23741`, and
`bench/results/2026-12-03-lean-spec-check-2.json`, at `a45ca3b`, with the bound.

For the texts:
- **The VCVio paragraph's "stated, not proved" for the X25519 direction is out of date.** It can
  read: "machine-checked in the random oracle model, from X25519's strong Diffie-Hellman and
  ML-KEM-768's ciphertext second-preimage resistance, up to the probability that the adversary
  guesses the challenge's combiner input before the challenge (at most `q / |F|`, also
  machine-checked), for X-Wing's construction with X25519 modelled as a group with a
  generator, not as the curve with its encodings".
- **"IND-CCA if either half is" for X-Wing now has both directions machine-checked**, under
  their own assumptions: from ML-KEM-768 with the combiner a PRF (standard model,
  `hybrid_indcca_of_first`), and from X25519 with the combiner a random oracle and ML-KEM-768's
  C2PRI (`xwing_indcca_of_x25519`). Neither is about the suite record `xwingSuite`, which is built
  on the core model's `hybrid` and still cites its IND-CCA. A sentence that says the suite's
  IND-CCA is machine-checked would be wrong. (Out of date since `ed7f1e3`: see the section
  above.)
- `POST.md` at `5b3fd6e`, item 5 of its list, quotes X-Wing's draft: "is secure if SHA3 is
  secure, and either X25519 is secure, or ML-KEM-768 is secure". As a quote it is accurate. The
  checked statement adds a condition on the X25519 branch: ML-KEM-768 must also be ciphertext
  second-preimage resistant, because the combiner does not read ML-KEM's ciphertext. If the post
  restates the claim in its own words, that condition belongs in it.
- The paragraph below, "Lean items 2 and 3: not started", is out of date for item 2. Item 3, SAP
  unlinkability, is still not started.

## The request at `8692b17`: Lean items, and Railgun

**Lean item 1, the hybrid's ANO-CCA: proved in part** (`803c00a`, `spec/vcvio/Privacy/HybridANOCCA.lean`).
- For any KEM, VCVio's key-revealing ANO-CCA advantage is at most
  `IND-CCA(redANO true A) + wanoAdvantage A + IND-CCA(redANO false A)` (`ano_of_ind_wano`).
  `wanoAdvantage` is ciphertext-only anonymity: the same game with a uniform key in place of the
  encapsulated one. `redANO b` is an IND-CCA adversary written as a VCVio program.
- For the hybrid, both IND-CCA terms come from `hybrid_indcca_of_first`
  (`hybrid_anocca_of_first`), so the hybrid's ANO-CCA reduces to its first half's IND-CCA, the
  combiner's PRF assumption and its own ciphertext-only anonymity.
- Open: the hybrid's ciphertext-only anonymity from its halves'. Switching the first half's
  ciphertext needs answers to `(c₁*, c₂')` under the key that did not encapsulate `c₁*`. Bao and
  Pan get them from the random oracle. In the standard model the first half's wrong-key
  decapsulation must be pseudorandom, which ML-KEM's implicit rejection gives under a PRF
  assumption on its rejection hash. For the texts: "IND-CCA plus weak anonymity gives ANO-CCA" is
  machine-checked for any KEM. "Weak anonymity of the hybrid from its halves" is not, outside the
  random-oracle proof.

**Lean items 2 and 3: not started.** X-Wing's X25519 direction and SAP unlinkability both need
the same missing piece: the combiner, or the derivations, as a random oracle in VCVio. That
means lazy sampling, the bad event "the adversary queries the challenge's point" with its
probability bound, and, for item 2, a strong Diffie-Hellman oracle that keeps the reduction's
random-oracle answers consistent with its decapsulation answers. None of it is written yet. It
is the next Lean step for both items. `xwingSuite` still cites its IND-CCA. (Out of date: item 2
is done, and since `ed7f1e3` the suite's IND-CCA field is proved, see the top.)

**Railgun: the version 3 commitment** (`59b833e`, `railgun/`). Railgun has no registry, so the
receiver's address carries the commitment:
- The address keeps today's fields and adds the ERC's 31-byte version 3 commitment to its
  post-quantum suite list, under its own label, `pqsap/railgun/suites/v1`. It is 177
  characters, against 17,420 with the keys.
- The sender pays only from a delivered list that matches the commitment.
- Scenario 7 refuses a tampered list, another receiver's list, a reordered list, a list that is
  itself version 3, and a 30-byte commitment.
- After the receiver rotates its keys and gives out a new address, the old list is refused.
- With no registry, only a sender that holds the new address refuses a superseded list.
- The end-to-end run's Railgun leg pays the same way (`bench/results/2026-12-01-e2e.json`).

**A correction to Railgun's added gas** (`9a8836a`). The earlier "added gas per output" (`0xf1`
+95,320 on Hardhat and +102,668 on devnode) subtracted another mined transfer whose outputs sat
elsewhere in the commitment tree, and tree position alone moves gas by tens of thousands.
Measured from the same spend at the same state, it is:
- `0xf1`: +30,252 on Hardhat and +30,271 on devnode;
- `0xf2`: +269,440 and +269,482;
- calldata: +1,120 and +9,760 bytes, as before.

`2026-12-01-railgun-scenarios-{devnode,hardhat}-2.json` record it, and `baseline.js`'s memo-size
estimates agree. Neither POST.md nor the ERC cites the old Railgun figures, as far as this file
can tell. Any text that does should take the new ones.

## Version 3 commitment entry, implemented (`1f12ffc`)

The request at `1fd883a`, items 1 to 4, all done at `1f12ffc`:
1. **Wallet** (`wallet/src/wallet.rs`):
   - `commitment(meta)` is `0x03 || SHA3-256("pqsap/meta/v1" || meta)[0..30]`;
   - `Entry::decode` rejects a version 3 value of another length (`CommitmentLength`), and
     `MetaAddress::decode` rejects a meta that is itself version 3 (`IsCommitment`);
   - `parse_st` and `to_st` handle the `st:<shortName>:0x<hex>` form;
   - `Wallet::deliver` keeps a delivered meta only if its commitment equals the trusted entry;
   - `Wallet::entry` pays from it only while it still matches, so a meta that matches a
     superseded commitment is never used;
   - the pause rule runs on the entry's bytes, so it covers commitment changes unchanged.
   `tests/wallet.rs` (`version_3_commitment_follows_section_4_1`) checks each rule, the pause
   over a forged commitment included.
2. **Vectors** (`erc/assets/vectors/`, at `1f12ffc`): every meta in `meta_address.json` that
   decodes carries its commitment, and the meta that is itself version 3 is an error case. A
   new `commitment.json` has the matching, text-form, mismatched, missing, 30-byte, 32-byte,
   self-version-3 and superseded cases. The unknown-version case moved from `0x03` to `0x04`.
3. **Behaviour test F and measurement** (`bench/results/2026-11-30-erc-behaviour-tests-5.json`,
   all 27 checks of the six tests pass):

   | registry entry, X-Wing then ML-KEM-1024 | bytes | gas |
   |---|---:|---:|
   | the meta-address in full, scenario 1 (`2026-11-30-wallet-scenarios-5.json`) | 2,825 | 9,996,696 |
   | the same, again on test F's chain | 2,825 | 9,996,732 |
   | its version 3 commitment | 31 | 129,605 |
   | a new commitment, replacing the first | 31 | 31,685 |

   The stored value takes one slot. The registry's slot for the entry holds the 31 bytes with a
   low byte of 62, twice the length, and `keccak256(slot)` is empty. The gas includes the
   devnode's EIP-8037 state gas, so it is not mainnet's. The test runs the ERC's flow:
   - the sender refuses another receiver's meta and pays from the one delivered as
     `st:eth:0x...`, and the receiver finds it;
   - after a new commitment, the old meta, still held, is refused, and the new one pays.
4. **Lean** (`spec/lean/Lists.lean`): `Registered` (a meta or a commitment), `resolve` and
   `payCommitted`.
   - `payCommitted_matches`: under a commitment, a payment comes only from a delivered meta
     whose commitment is the registered one.
   - `payCommitted_none_of_mismatch`: no payment from a meta that matches another commitment.
   - `pay_found_committed`: `pay_found` holds as before.
   - `pause_committed`: the pause rule applies unchanged.

   All four rest on Lean's standard axioms only (`bench/results/2026-11-30-lean-spec-check-7.json`,
   all 16 checks). The commitment is an abstract function there, so collision resistance is not
   modelled.

**The ERC's Reference Implementation section, at `1fd883a`:**
- The second difference, "it does not yet implement the version 3 commitment of Section 4.1",
  can go. One difference remains, the X-Wing version.
- Its Test Cases table could add the ninth behaviour test that `erc_behaviours` runs:
  > a receiver registers a commitment and delivers `meta` off chain | the sender pays only from a
  > `meta` that matches the registered commitment, and not from one that matches a superseded
  > commitment
- The Lean paragraph could add: "and that a sender pays only from a delivered `meta` that
  matches the registered commitment, with `pay_found` unchanged".
- The VCVio paragraph's "Stated, not proved: the X25519 direction with ML-KEM's ciphertext
  second-preimage resistance" is out of date. Since `2b02403`, the hybrid's IND-CCA from its
  second half is proved for a second half that is IND-CCA on its own, with the first half's
  C2PRI, in the standard model. X-Wing's raw X25519 is not IND-CCA, so X-Wing's own X25519
  argument (random oracle, strong Diffie-Hellman) stays stated. Its record is now
  `2026-11-30-lean-spec-check-7.json`.

## The hybrid's IND-CCA from its second half, proved (`2b02403`)

`spec/vcvio/Privacy/HybridINDCCASecond.lean` proves, in the standard model, that the same hybrid
is IND-CCA if its second half is. The assumptions are:
- the second half is correct and IND-CCA;
- the first half is correct and ciphertext second-preimage resistant (C2PRI);
- the combiner keyed by the second half's shared secret is a one-point PRF.

```
Adv(A) ≤ Adv₂(redSecond true A) + prfAdvantage (combSecond F) (redPRFSecond A)
         + c2priAdvantage K₁ (redC2PRI A) + Adv₂(redSecond false A)
```

The C2PRI term comes from an identical-until-bad step, using VCVio's lemma. The record is
`bench/results/2026-11-30-lean-spec-check-6.json`. (`-5`, at `2b02403`, failed one check only
because the parser dropped a name with an apostrophe; fixed in `b4c673d`.)

For the texts:
- **The C2PRI condition is now machine-checked, but not for X-Wing as built.** X25519 alone,
  a raw Diffie-Hellman KEM, is not IND-CCA: decapsulating `2·c*` returns `2·ss*`, which tests
  a candidate key. So "IND-CCA if either half is" holds for X-Wing because of its own proof,
  which uses the random oracle, strong Diffie-Hellman and ML-KEM-768's C2PRI. It does not hold
  because X25519 is an IND-CCA KEM. A sentence that says "X25519 is IND-CCA", or that treats it
  as an IND-CCA KEM in the hybrid, would be wrong.
- **For a suite that swaps a half**, the checked statement is the one to cite. With a combiner
  of X-Wing's shape, a second half that is IND-CCA on its own (such as a hashed Diffie-Hellman
  KEM) keeps the hybrid IND-CCA if the first half is C2PRI.

## `0x02` skipped as unknown (`8a02e89`)

The crate now follows the draft at `0bccfa2`: `0x02` is held for the candidate, not reserved. A
default build skips an entry listing `0x02` as an unknown suite, whatever its key's length, and
the sender pays under the next suite. An entry listing only `0x02` decodes with no known suite
and gets no payment, and a duplicate `0x02` is still an error. With `--features candidate` the
crate implements it, as before. `0bccfa2` changed nothing else normative.

- **Vectors.** They were regenerated at `8a02e89`. The `0x01` and `0x03` derivations and the
  range checks are unchanged apart from the commit. Six cases list `0x02`:
  - three meta-addresses: `0x02` before X-Wing, `0x02` alone, and `0x02` twice;
  - the sender's choice for the first two: X-Wing, then no payment;
  - one scan row, an announcement under `0x02`, which is skipped.
- **Reference Implementation section.** It still says the crate "still treats the candidate as
  suite `0x02`, so its vectors include it". That has not been true since `ced7eea`. Suggested:
  "It differs from this ERC in one way: its X-Wing is draft-connolly-cfrg-xwing-kem-06, whose
  three test vectors equal draft-11's byte for byte, while the version to pin is chosen at
  filing. It implements the candidate of Section 2.1 only behind a build feature, for local
  experiments, and its vectors do not include it."

## The hybrid's IND-CCA from its first half, proved (`a550240`)

`spec/vcvio/Privacy/HybridINDCCA.lean` proves, in the standard model, that a hybrid in X-Wing's
shape is IND-CCA if its first half is. The hybrid's key is `F ss₁ (ss₂, c₂, pk₂)`, where `F` is
keyed by the first half's shared secret and the first half's ciphertext is not an input. The
first half must also be perfectly correct and IND-CCA, and `F` a one-point PRF. For an adversary
`A`:

```
Adv(A) ≤ Adv₁(redFirst true A) + prfAdvantage F (redPRF A) + Adv₁(redFirst false A)
```

The three reductions are VCVio programs in the file, and the proof is four exact game hops.
Every theorem rests on Lean's standard axioms only. The record is
`bench/results/2026-11-30-lean-spec-check-4.json`, at `a550240`, with all 16 checks passing.
`spec/TUTORIAL.md`, section 10, walks through the proof.

Two corrections follow for the texts:
- **"IND-CCA if either half is" needs a condition for X-Wing's combiner.** X-Wing's combiner does
  not hash ML-KEM's ciphertext. Its IND-CCA from X25519 therefore also needs ML-KEM-768's
  ciphertext second-preimage resistance (C2PRI), which X-Wing's paper proves, and a random oracle.
  For an arbitrary first half the statement is false. If two first-half ciphertexts decapsulate to
  the same secret, the query `(c₁', c₂*)` is answered with the challenge key.
  - `POST.md` line 152, "IND-CCA holds if either half holds, with a suitable combiner such as
    X-Wing's", is true for X-Wing as built, because ML-KEM-768 is C2PRI. It is not true for X-Wing's
    combiner with another first half.
  - `erc/` line 120, "a proof that the combiner preserves it from either half", could add: a
    combiner that omits a half's ciphertext, as X-Wing omits ML-KEM's, also needs that half to be
    C2PRI. A suite that keeps X-Wing's combiner and swaps ML-KEM for another KEM needs it too.
- **What is machine-checked.** The checked direction is the ML-KEM one: X-Wing is IND-CCA if
  ML-KEM-768 is and SHA3-256 is a PRF keyed by ML-KEM's secret, with perfect correctness standing in
  for ML-KEM's decryption-failure bound. `xwingSuite` is built on the core model's `hybrid`, whose
  combiner reads both ciphertexts and not the public key. Its IND-CCA term therefore stays cited
  until the suite is built on `hybridKEM`. The X25519 direction (with C2PRI) and the hybrid's
  ANO-CCA are stated, not proved. (Out of date: the X25519 direction is proved, and since
  `ed7f1e3` it is the suite's IND-CCA field, see the top.)

## The request at `c43bf11`: items 7 and 8

**7. The candidate is outside the wallet's suite set (`ced7eea`).**
- In a default build, the registry lists `0x01` and `0x03`, and a meta-address listing `0x02` did
  not decode (`Reserved(2)`) until `8a02e89`, following Sections 2 and 4 as written at `c43bf11`; see the first point under
  "The candidate and the suite type" below.
- The candidate's module stays: `kemtool` and Railgun's experimental `0xf2` use its FrodoKEM.
  `--features candidate` adds it to the registry under `0x02`, for local experiments.
- Every behaviour test and scenario that used it as the second suite now uses `0x03`, and so does
  the end-to-end run.
- **The conformance vectors no longer include it**: `erc/assets/vectors/`, generated at
  `ced7eea`. The `0x01` and `0x03` derivations and the range checks are unchanged byte for byte.
  Two cases list the reserved `0x02`, as a decoding error and as an entry a sender cannot pay.
- So the Reference Implementation's sentence "differs from this ERC in three ways" loses its
  last clause. Its middle clause ("it encodes the version 1 meta-address only …") has been out of
  date since `074fdbb`, as noted below. Only the X-Wing pin remains.

**8. The cost table with the ERC's suites**, from `bench/results/2026-11-30-wallet-scenarios-5.json`
and `-erc-behaviour-tests-4.json`, both at `ced7eea`:

| step | gas |
|---|---|
| registering an entry listing `0x01` and `0x03` (2,825 bytes) | 9,996,696 |
| paying under `0x01`: transfer to a fresh stealth address and announcement | 255,862 |
| paying under `0x03`, with a 1,591-byte envelope (5-byte note) | 266,855 |
| a `0x02`-spending-scheme account's first transaction: deploy, verify the signer, rotate the validator and write that entry | 10,181,656 |
| the same first transaction without the registry write | 196,509 |

A version 2 entry listing spending schemes `0x02` then `0x01` and the same two suites is 2,865
bytes and costs 10,107,659 gas. The rows measured with the candidate can stay, marked as such:
41,929,926 to register its 12,061-byte entry and 731,912 to pay under it with the salted
FrodoKEM (`wallet-scenarios-4.json`).

## The request at `c43bf11`: items 5 and 6

`spec/vcvio/` is a Lake package on VCVio `0ac1b41` (Lean 4.36.0, Mathlib through VCVio's pin). It
imports the core model by path. The record is `bench/results/2026-11-30-lean-spec-check-3.json`
(`python3 spec/check_spec.py <lake> --swap 75ec0de --privacy --erc-swap 346722b`, at `16b83f0`).
All 16 checks pass, and every theorem and suite value in both packages rests only on Lean's
standard axioms. `spec/vcvio/README.md` has the table of terms.

**5. The suite type.** `ERCSuite` bundles a KEM, its correctness, and its IND-CCA and ANO-CCA. The
games are VCVio's `KEMScheme.IND_CCA_Game` and its key-revealing `ANO_CCA_Game`. Each property is
given by:
- an assumption's adversaries and advantage;
- a named reduction from the suite's game;
- a slack term;
- the proved bound.

A suite without them cannot be constructed.
- **Cited properties.** A cited property is stated as its own assumption, through the identity
  reduction (`ERCSuite.ofCited`). The type cannot check a citation, so that is as far as
  "a suite without them cannot be constructed" goes for a cited proof: the property must be named,
  and it then appears as a term in every bound. VCVio's guide warns against the weaker form,
  "every adversary's advantage is at most ε" as a hypothesis: without resource bounds it holds
  only for trivial ε.
- **Proved.** A suite's functional correctness gives VCVio's perfect correctness of its KEM.
- **Rebuilt on it.** The list-level model of item 1 runs on families of `ERCSuite`s, and its
  theorems follow from the correctness fields (`erc_pay_found`, `erc_pay_found_under_chosen`).
  Non-interference applies unchanged.
- **The swap, measured again.** `346722b` adds a third suite to a toy family of `ERCSuite`s in 3
  lines of one file, and the theorems cover it as they stand.
- **The generic privacy theorem: stated, not proved.** `Privacy/Unlinkability.lean` defines:
  - receiver unlinkability for one payment, with the derivations as a random oracle;
  - its advantage under VCVio's random-oracle runtime;
  - the bound: twice the chosen suite's IND-CCA term plus `q/|SS|`, plus its ANO-CCA term.

  The file gives the four game hops. What remains: the two reductions as VCVio programs, the hops,
  and a hypothesis that the tweak acts transitively on the spending key.

**6. X-Wing.**
- **Proved.** X25519, modelled as a Diffie–Hellman KEM over a module, is correct. Its ciphertext
  is `r * g` whatever the receiver's key. So for a ciphertext-only adversary, VCVio's ANO-CPA
  experiment is the same computation for both keys: weak anonymity, with no hardness assumption.
  X-Wing is correct if ML-KEM-768 is.
- **Defined.** The hybrid whose key is a random oracle on X-Wing's combiner input (`hybridRO`).
- **Stated, not proved.** IND-CCA if either half is, with the combiner as a random oracle; and
  ANO-CCA if both halves are, after Bao and Pan. What remains is written in the file:
  - the reductions as programs;
  - the decapsulation oracle on queries that reuse one half of the challenge;
  - the bad event of the random oracle.
- **Assumed, cited.** ML-KEM's correctness, as a hypothesis. ML-KEM-768's and ML-KEM-1024's
  IND-CCA and anonymity: Maram and Xagawa, and the FIPS 203 conditions the ERC states. X-Wing's
  own IND-CCA and ANO-CCA, until the hybrid theorems derive them from the halves.

**For the ERC's text:**
- **Which anonymity.** Section 2.2 defines ANO-CCA as "a ciphertext does not reveal which public
  key it was made for". VCVio's game, and Grubbs, Maram and Paterson's, is key-revealing: the
  adversary also gets the encapsulated key. The two differ for X-Wing's X25519 half. Ciphertext-only
  anonymity holds with no assumption (proved above). Key-revealing anonymity needs decisional
  Diffie–Hellman, since `r * pk_b` can be tested against both keys. The ERC could say which notion
  it requires. The key-revealing one is what composes in a hybrid.
- **Section 2.2's suite type** now exists (`ERCSuite`). The SHOULD could read: "supply the suite as
  an `ERCSuite` of the reference model: its correctness machine-checked, and its IND-CCA and
  ANO-CCA as named reductions to stated assumptions, proved or, for a cited proof, stated as the
  assumption itself".
- **Status table.** The unlinkability row can read "game and bound defined in VCVio; proof open",
  and the X-Wing row "X25519's ciphertext proved independent of the key; the hybrid theorems
  stated, open".
- **Reference Implementation's Lean paragraph.** It can add the VCVio layer: the suite type, the
  lists on it, X-Wing's proved terms, and the open theorems.


## The last request's four items

1. **Scenario 8.** Payment `i` now goes to Alice's spending key tweaked by
   `PRF(k_AB, "tweak", i)` (`074fdbb`). The record is `bench/results/2026-11-30-wallet-scenarios-4.json`.
   See "POST.md" below.
2. **Spending schemes.** Version 2 meta-addresses, the sender's choice of spending scheme, a
   scanner that checks one address per listed scheme, vectors for both, and behaviour test E are
   all in `074fdbb`. See "The ERC draft" below.
3. **FrodoKEM-640's citation.** `wallet/src/oqs.rs`, the suite's module, `wallet/README.md` and
   `erc/assets/vectors/README.md` now cite the salted FrodoKEM of draft-longa-cfrg-frodokem. They
   say that ISO/IEC 18033-2 Amd 2:2026 does not include FrodoKEM-640. `4807c8e`'s commit message
   is wrong on this point, and `074fdbb`'s message says so.
4. **`wallet/README.md` and this file.** Both described the salted FrodoKEM and the pause rule as
   pending at `4807c8e`. `0c184f3` refreshed both, and this request's work refreshes them again.

## The ERC draft

### Reference Implementation section

Of the two differences it lists, the version 2 one is closed (`074fdbb`):
- The crate encodes and decodes version 2, with every decoding error of Section 4.
- The sender takes the first spending scheme it implements and has not denied, and does not pay
  without one. A wallet keeps a deny list of `spend_id`s next to its suite deny list.
- The scanner checks one address per spending scheme the receiver has ever listed, each with
  that scheme's own key, from one decapsulation.
- The conformance vectors cover version 2 and `0x02` addresses (generated at `074fdbb`). Their
  earlier derivation and range-check values are unchanged, byte for byte.
- Behaviour test E runs: `bench/results/2026-11-30-erc-behaviour-tests-3.json`, all 21 checks of
  the five tests pass.

Only the X-Wing pin remains, and it waits for the owner.

The section's Lean paragraph is out of date since `62c4b23`: see "The formal-verification text"
below.

Suggested text: "The `wallet/` crate … implements the three suites, both spending schemes, the
meta-address in versions 1 and 2, the sender's choice with deny lists and the pause rule,
scanning, the sealed note and the canary contract with the `N`-poster rule, and runs all eight
behaviour tests above on a local chain, with `N` = 3 posters. It differs from this ERC in one
way: its X-Wing is draft-connolly-cfrg-xwing-kem-06, whose three test vectors equal draft-11's
byte for byte, while the version to pin is chosen at filing."

### The formal-verification text (`3899d3e`)

`spec/lean/Lists.lean` (`62c4b23`) now models the ERC's lists. Its theorems are recorded in
`bench/results/2026-11-30-lean-spec-check-2.json`, at `54fda81`: all 31 theorems in
`Axioms.lean` rest only on Lean's standard axioms, the build has no warnings, and every
`#eval` prints what it should.

**What the model now covers.**
- A meta-address is an ordered list of `(suite, view_pk)` and an ordered list of
  `(spending scheme, spend_pk)`.
- The sender takes, in each list, the first entry it supports, has not denied and whose key
  passes. With none, it does not pay, and there is no fallback.
- It pays the chosen scheme's address, given by an address map (`0x02` is
  `account(keyAddr(pk))`), and seals a note.
- The scanner tries every viewing key it holds for the suite, then every spending scheme it has
  listed. It decapsulates once per viewing key, as the crate does.
- The pause rule is modelled over entries as bytes.

**What is proved, from each listed suite's KEM correctness and the AEAD's only:**
- `pay_found`: every payment the sender makes is found, its one-time key opens the address paid,
  and its note opens, for any sender and any deny lists.
- `pay_found_under_chosen`: with spending schemes whose addresses never coincide, the payment is
  found under the scheme the sender chose. `ercSpending_separated` gives that for `0x01` and
  `0x02` whenever no key address is also an account address.
- `pay_not_denied`: the chosen suite and spending scheme are never denied.
- `no_payment_if_all_denied`, `no_payment_if_all_spends_denied`: with every listed suite, or
  every listed spending scheme, denied, there is no payment.
- `pause`, `pause_resumes`: after a notice, an unauthenticated change gives no payment, a removal
  or reordering included, and so does having no trusted entry. Payments resume when the trusted
  entry is back.

**Non-interference, the functional core of "Adding a suite".**
- `pay_noninterference`: given the list, the payment under the first accepted suite `s` is a
  function of `s`'s entry, the chosen spending scheme and its key, the note and `s`'s coins.
  The entries before `s` matter only in not being accepted, and the entries after it not at
  all.
- `scan_noninterference`, `scan_other_keys`: the scanner's answer to an envelope labelled `j`
  depends only on `j`'s viewing keys and the receiver's spending keys.
- The probabilistic step is not proved. That is the reduction that generates the other suites'
  keys itself. The file says it is next, with VCVio.

**The swap, measured.** Commit `75ec0de` adds a fourth toy suite. It adds 19 lines, all in
`PQSAP.lean`, and changes or deletes none:
- the KEM: 11 lines, with its doc comment and a blank line;
- its correctness proof: 4 lines;
- its constructor: 1 line;
- one case in each of the instance's three matches: 3 lines.

`Lists.lean` was not changed, and `lake build` passes at that commit. The check came in a later
commit (`54fda81`): `Swap.lean` uses the new suite through the list theorems as they stand, and
`Axioms.lean` gained one line for its correctness proof. `check_spec.py --swap 75ec0de` records
the diff and checks it.

Corrections to suggest:
- **"Adding a suite", first sentence.** The payment also depends on the chosen spending scheme,
  whose address map gives the address paid. It is a function of these only once `s` is chosen.
  Suggested: "Once suite `s` is chosen, a payment is a function of `s`'s `view_pk`, the chosen
  spending scheme and its `spend_pk`, the note and the sender's randomness under `s` alone."
- **"Adding a suite", second sentence.** The scanner also uses the receiver's spending keys,
  which every suite shares. Suggested: "… needs only that suite's viewing keys and the receiver's
  spending keys (Section 7)".
- **"This argument is on paper; a machine-checked version is open."** Suggested: "Its two
  functional facts are machine-checked in the reference model (`pay_noninterference`,
  `scan_noninterference`); the reduction is on paper, and a machine-checked version is open."
- **Status table, first row.** It could read "machine-checked for the lists: every payment a
  sender makes under any deny lists is found, under the spending scheme it chose, and its key
  and note open (Reference Implementation)".
- **Status table, second row.** It could read "functional core machine-checked; the reduction on
  paper".
- **Reference Implementation, the Lean paragraph.** The sentence "It does not yet model the suite
  list, the deny list or the pause rule" is no longer true. What the model leaves out now:
  - the KDF binding on bytes, which the model replaces with one type per suite;
  - the meta-address's byte encoding, which is an abstract `decode`;
  - canaries and the flagged-implementation rule;
  - every probabilistic property.

  "Adding a suite there is one instance and its correctness proof" can cite the measured swap.

### The candidate and the suite type (`c43bf11`)

- **"Reserved" means two things for `0x02`.** Section 2 says "`0x00` and `0xff` are reserved, and
  `0x02` is reserved for the candidate". Section 4 says suite ids "MUST be distinct and not
  reserved", and 7.1 lists a reserved `suite_id` as a decoding error. Read together, a decoder
  must reject every meta-address that lists the candidate, rather than skip it as an unknown
  suite. That also rejects any entry a receiver writes ahead of a later ERC that adds it.
  Suggested: "`0x02` is held for the candidate of Section 2.1: it is not assigned, and a decoder
  that does not implement it skips it as an unknown suite (Section 4)", with "reserved" kept for
  `0x00` and `0xff`.
- **The crate no longer treats `0x02` as a suite** (`ced7eea`, item 7 above). It followed the
  text as written and rejected `0x02` as reserved. Adopted at `0bccfa2`; the crate skips `0x02`
  as unknown since `8a02e89` (see the top of these notes).
- **"The reference model's suite type, which carries the KEM's correctness, IND-CCA and
  ANO-CCA" (Section 2.2).** It now exists in `spec/vcvio` (items 5 and 6 above); what follows
  describes the core model, which has none. A suite is a KEM and a derivation
  (`Agile`), and its correctness is a separate theorem: one case of `suites_correct`, as the
  measured swap shows. IND-CCA and ANO-CCA are not defined: they are games, planned with VCVio.
  Until then, either Section 2.2 asks for "an instance of the reference model's KEM interface with
  a machine-checked proof of its correctness, and IND-CCA and ANO-CCA as hypotheses citing their
  proofs once the model defines them", or the model gains a suite structure with a correctness
  field. That would make "the suite's own obligations" a single value, and is a small change to
  `PQSAP.lean` and `Lists.lean`.
- **The Lean paragraph (`c43bf11`).** "It does not yet model the suite list, the deny list or
  the pause rule" is out of date since `62c4b23`, as above. "Or carry IND-CCA and ANO-CCA in its
  suite type" is accurate.
- **The status table's X-Wing cell.** It says X-Wing's X25519, from libcrux-kem, is "not recorded
  here". That is right: the repository records no verification claim for it.

### Sections 2.3 and 4, from implementing them

- **Version 1 or 2 for `0x01` alone.** The crate writes a receiver that lists only `0x01` as
  version 1, which is 4 bytes shorter. It reads a version 2 entry listing only `0x01` the same
  way. The text could say that such a receiver MAY use either version.
- **Only unknown spending schemes.** A version 2 entry whose spending entries are all unknown
  decodes with no spending scheme, since unknown entries are skipped. The sender then must not
  pay (Section 5, step 3). The vectors carry this case in `meta_address.json` and
  `sender_choice.json`. The ERC covers it already, but a sentence in Section 4 would make it
  explicit, as Section 4 does for suites.
- **Different keys per scheme.** When `0x01` and `0x02` carry different keys, each scheme's
  address uses its own `spend_pk`, as Section 2.3 says. `scan_rows.json` has receiver `C`, whose
  `0x02` key is its own. One row checks that a `0x02` address built from `0x01`'s key is skipped.
- **`ACCOUNT_FACTORY` and `ACCOUNT_INITCODE_PREFIX`.** `derivations.json` gives the devnode's
  values and each payment's `0x02` address. `wallet/tests/vectors.rs` recomputes those
  addresses from the two constants by the ERC's formula, without the crate's own function.

### Cost

From `bench/results/2026-11-30-erc-behaviour-tests-3.json` and `-wallet-scenarios-4.json` (both at
`074fdbb`):

| step | gas |
|---|---|
| registering a version 2 entry listing `0x02` then `0x01`, and X-Wing then `0x02` (12,101 bytes) | 42,151,387 |
| a `0x02` account's first transaction: deploy, verify the signer and rotate the validator, without a registry write | 196,497 |
| the same, and write a 10.8 KB registry entry (scenario 6) | 37,901,501 |

The table's other figures (41,929,890, 255,814, 37,901,441) come from earlier records. This run
gives 41,929,926, 255,862 and 37,901,501. Gas varies by a few dozen between runs, with the zero
bytes of random keys and ciphertexts, so either set is fine if its record is cited.

### Section 8, the secp256k1 row

With `0x01` denied, a receiver whose entry is version 1 can no longer be paid under
`SCHEME_ID`, since version 1 lists `0x01` alone. `sender_choice.json` has that case. The row
might say so: such receivers need a version 2 entry listing `0x02`, which they must write with an
authorization that survives the break.

## POST.md

### "When no PKE is left"

Scenario 8 now follows the construction in that section. From
`bench/results/2026-11-30-wallet-scenarios-4.json`, all 13 checks pass:
- Four payments went to indices 0 and 7 under the first seed, and 0 and 19 under the next. Each
  was found by a 20-address gap-limit scan (44 ms, 312 ms, 44 ms and 836 ms of balance reads),
  and swept with Alice's spending key plus the tweak.
- For every payment, none of the keys the sender holds or can derive opens the address. Those
  keys are the tweak, the memo key, the seed, and the key of the scenario's previous
  construction.
- Two memos were sealed under `PRF(k_AB, "memo", i)`, with the address as associated data, and
  sent as the payment's calldata: 26 and 27 bytes on chain. A payment cost 204,600 gas, or about
  205,000 with a memo.
- Both sides ratcheted after every two payments, as agreed when they shared the seed. Alice
  erased each old seed once its payments were swept.

Two points the text might consider:
- **"So nothing extra goes onchain".** That holds without a memo. A memo sent with the payment
  adds its length plus 16 bytes of calldata. Sent off chain, it adds nothing.
- **Which spending key is tweaked.** The scenario tweaks a secp256k1 key, which does not survive
  a quantum break. The post already says the tweak needs a spending scheme that survives the
  break, so this is only a note on what the run shows.

### Suite `0x02`'s FrodoKEM

The post's table already cites ISO/IEC 18033-2 Amd 2:2026 "without FrodoKEM-640", which matches
the repository now.
