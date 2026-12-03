<!-- Draft of a separate appendix post on the KEM swap drills, not yet published. The main post does not mention it; the owner links it. -->

# Appendix: KEM Swap Drills

## TLDR;

This appendix runs the KEM swap of the main post on local chains, with a stealth address wallet and with Railgun, and says what each run shows and what it does not.

We TL;DR:
- take one receiver through every step, from prepare to retire, with a stealth address payment and a Railgun transfer on one chain
- carry a post-quantum KEM ciphertext in Railgun's memo, with its circuit and contracts unchanged, and measure what it costs per output
- move 100 receivers off a broken suite, and count the transactions, the blocks and what the attacker reads

## Setup

Every run uses a local chain that runs the Ethereum execution specification and mines one block per transaction, and a Rust wallet that implements the envelope `suite_id || kem_ciphertext || view_tag || sealed_note` and the receiver's ordered list of suites from the main post, with X-Wing and ML-KEM-1024 as suites. On the chain are the ERC-5564 announcer, an ERC-6538 registry and a canary contract, none of which has an owner or an admin function, and, for Railgun, its own contracts and circuit, deployed from its repository without a change. Experimental suites take ids that no public network uses.

## Drill 1: one receiver, from prepare to retire

The main post says a swap goes through six steps, and that a prepared receiver's payments switch locally, with nothing onchain. Here one receiver lists X-Wing then ML-KEM-1024 in its registry entry, and its Railgun wallet lists a hybrid of Railgun's own ECDH with ML-KEM-768, then one with FrodoKEM-640. Every wallet holds both suites before anything happens. A sender pays the receiver under X-Wing, and in Railgun under the first hybrid, and both payments are found and spent. Then X-Wing's canary is claimed, by the run itself playing the attacker.

| Step | What happened |
|---|---|
| detect | every watching wallet saw the claim from the chain alone |
| decide | each wallet put X-Wing on its own deny list; deciding sent no transaction, and no contract has an admin key to send one |
| switch | the next payment used ML-KEM-1024 and was found, with no transaction from the receiver and no contract change; in Railgun, with the first hybrid denied too, the post-quantum half moved to FrodoKEM-640 with the same circuit and contracts |
| migrate | one frame transaction ([EIP-8141](https://eips.ethereum.org/EIPS/eip-8141)) verified with the receiver's old account key, rotated it and replaced the registry entry; a forged `registerKeysOnBehalf` signed by the rotated-out key was refused |
| retire | no X-Wing announcement after the canary, since the new entry lists only ML-KEM-1024; the old X-Wing payment is still found, marked public, and no payment was lost |

It does not show a real break, since the run claims its own canary, or how long any step takes in practice, and it has one receiver.

## Drill 2: Railgun, with the ciphertext in the memo

The main post says a note or announcement should commit only to the hash of the envelope, so that the KEM stays outside the circuit and the contract, and that a KEM break should let an attacker read but not spend. Railgun's transaction already has a variable memo that its contract hashes into the proof's public input. Here a transfer keeps Railgun's own ECDH ciphertext in the note and carries the post-quantum KEM ciphertext, with its suite id, in the memo.

| Per output, against the same spend today | ML-KEM-768 hybrid | FrodoKEM-640 hybrid |
|---|---:|---:|
| envelope in the memo, bytes | 1,089 | 9,753 |
| added calldata, bytes | 1,120 | 9,760 |
| added gas | 30,271 | 269,482 |
| scanning a note addressed to you, ms (today 0.53) | 0.98 | 2.05 |

- the transfer was proved with Railgun's circuit and mined by its contract, both unchanged. The receiver, with a new address version, found it, a wallet that knows only today's scheme skipped it without an error, and a post-quantum-aware bystander did not find it
- a relayer that flipped one byte of the KEM ciphertext, relabeled the suite id or stripped the envelope made the proof fail, and the unaltered transaction still went through
- an attacker holding a decrypted opening, i.e. the value, the randomness, the token and the note's public key, but not the spending key, could not produce a proof the contract accepts: the circuit needs the spending key's EdDSA signature and the nullifying key, and the opening contains neither

Two findings the main post does not state:
- a shield to another user has no room for a post-quantum ciphertext. The shield's ciphertext is fixed at `(bytes32[3] encryptedBundle, bytes32 shieldKey)`, and the Shield event does not carry trailing calldata, so carrying one needs a contract change. A shield to oneself needs no KEM
- the receiver's address cannot carry the keys. With the suite list's keys in it, the address is 17,420 characters, against the 127 that Railgun's engine accepts. A 31-byte commitment to the list, with the list delivered off chain and checked against it, keeps the address at 177 characters, which today's engine refuses rather than misreads, so the address format needs a new version

It does not show mainnet gas, and it does not address Railgun's other quantum exposure, its Groth16 proofs over BN254 and its BabyJubJub keys, which no KEM swap touches.

## Drill 3: 100 receivers leave a broken suite

The main post says that a receiver who registered a backup needs no transaction on day 0, that the decision stays local with canaries as the trigger, and that a swap saves only future payments. Here 100 receivers register: 90 list an experimental suite, a Diffie-Hellman KEM over secp256k1, then X-Wing, and 10 list only the experimental suite. Three posters each post a canary for it, and four senders pay all 100 receivers under it. The break is modeled as a decapsulation oracle for the experimental suite alone, which answers no X-Wing query, and the attacker claims all three canaries.

| Measure | Result |
|---|---|
| blocks from the last canary claim to every sender's deny | 0 |
| blocks from it to the first X-Wing payment | 1 |
| senders denying after the first, second and third claim | 0, 0, 4 |
| receiver transactions in the switch, 90 prepared | 0 |
| receiver transactions in the switch, 10 unprepared | 1 each, payable only after it |
| the same move from a fixed scheme | 100 transactions, none payable before its own |
| payments under the broken suite after the deny | 0 |
| payments the attacker reads | the 100 made before the deny, each linked to its receiver; none of the 100 under X-Wing |
| lines to add the experimental suite: wallet, contracts, circuits | 126, 0, 0 |
| lines to add a suite to the Lean specification | 19 |

The contracts' code hashes after the switch were those at deployment, and the senders' suite table was the one they started with: only their deny lists changed.

It does not show:
- real time: "0 blocks" holds by construction, since a deny is each wallet's own decision, and the chain mines one block per transaction, so in practice the time is how often wallets read the canary contract
- a break of a deployed KEM, or of one half of a hybrid, since the oracle stands in for the break
- the privacy cost of the switch: the 10 unprepared receivers, and anyone left on a rarely used suite, stand out, and nothing here measures by how much

## What is left for a real deployment

- how often wallets read the canary contract, and how the code for a backup suite reaches wallets before day 0, since every run here shipped both suites in advance
- Railgun's shield path and address format, which need changes that the main post's "no new circuit or contract upgrade" does not cover
- the cost of being on a minority suite while others switch
