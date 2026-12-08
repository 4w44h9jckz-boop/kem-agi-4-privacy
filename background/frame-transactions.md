# Frame transactions (EIP-8141), and why this repository uses them

`chain/` runs a local chain with EIP-8141 frame transactions, and `wallet/` uses them for the
smart account of spending scheme `0x02` and for the dry runs' registration and migration steps.
`chain/FRAMES.md` documents the format exactly as the execution specification implements it.
This note gives the background it assumes: what a frame transaction is, where the proposal
stands, and what public experiments on a live testnet found that matters here.

## What a frame transaction is

A transaction today is one ECDSA signature over one call, paid by the signer. A frame transaction
(type `0x06`) lifts all three limits. It has a sender, a nonce, fees, a list of signature entries
and a list of **frames**. Each frame has a mode, a target, gas limits and data:

- `VERIFY` frames run read-only and decide whether to call the `APPROVE` opcode. Approval has a
  scope: `EXECUTION` ("frames may act as me", only from the sender's own frame), `PAYMENT` ("I pay
  the fee", which makes the frame's target the payer), or both.
- `SENDER` frames run as the sender once it has approved execution, and may carry value.
  Consecutive frames can be flagged to succeed or revert together.
- `DEFAULT` frames run from the protocol's entry point, for example a sponsor's bookkeeping.

The protocol itself checks `SECP256K1` and `P256` signature entries before any code runs, and
leaves `ARBITRARY` entries to the account's code, which reads the transaction through new
introspection opcodes (`TXPARAM`, `FRAMEPARAM`, `SIGPARAM` and others). An account with no code
gets *default code*: it approves when the transaction carries the account key's secp256k1
signature over the canonical signature hash, which covers the whole transaction, fees included.

For this repository that means:

- a receiver's **smart account** (spending scheme `0x02`) can check any signature in its `VERIFY`
  frame, including a post-quantum one, and rotate its validator;
- one transaction can **register several suites** in the ERC-6538 registry, or **rotate a key and
  replace the registry entry** together (dry run 1 in `APPENDIX.md`);
- a stealth address that holds only tokens can have its gas **paid by a sponsor** in the same
  transaction, instead of first receiving ETH from some account (the funding problem of
  `stealth-addresses.md`). The sponsor is visible as the payer, so this moves the link rather
  than removing it, unless the sponsor serves many users.

## The proposals around it

As read on 2026-10-08 from Hegota's meta EIP (EIP-8081), in the exp-frames post cited below:

| EIP | What it does | Status for Hegota |
|---|---|---|
| EIP-8141 | frame transactions | Scheduled |
| EIP-7805 (FOCIL) | inclusion lists, so builders cannot censor | Scheduled |
| EIP-8250 | keyed nonces: several pending transactions per sender | Considered |
| EIP-8272 | recent roots: a Merkle root any address can post, usable for about 27 hours | Considered |
| EIP-8151 and EIP-8298 | together, let an EOA retire its ECDSA key (`spending.md`) | Considered |
| EIP-8355 | ML-DSA signature precompiles | Declined |

This repository's chain runs the specification's `devnets/frames/1` branch at `21f50fe`, which
carries EIP-8141 with EIP-8250, EIP-7906 and EIP-8272 (`chain/README.md`). Hegota is the network
upgrade after Glamsterdam; EIP-8141 is a draft, and its text has moved since that commit
(`chain/FRAMES.md`, "Differences from the EIP text").

## What experiments on a live testnet found

The public repositories [exp-frames](https://github.com/4w44h9jckz-boop/exp-frames) and
[exp-e2e-frames](https://github.com/4w44h9jckz-boop/exp-e2e-frames) ran frame transactions on the
ethrex Hegota testnet (chain id 8141) and across four clients. Their posts are the source for the
findings below; the numbers are theirs, not re-run here.

- **the core works.** Four clients computed the same blocks, and a separate implementation
  reproduced the hashes, signatures and gas of 2,000 of their transactions. A token transfer cost
  2.41 times less gas than through ERC-4337.
- **what a user relies on is less settled**: which transactions the public mempool carries, who
  may sponsor them, whether inclusion lists protect them, and whether a post-quantum account can
  use them efficiently. The mempool admits a transaction only if its validation fits 100,000 gas,
  reads only the sender's storage and uses no environment opcodes, with one pending transaction
  per sender unless EIP-8250 ships.
- **post-quantum accounts are possible but costly.** A hash-based (WOTS) account cost 73,481 gas per
  transfer against 27,382 for ECDSA, and lattice signature verification in the EVM is above the
  mempool's 100,000 gas. An existing EOA can leave ECDSA only if EIP-8151 and EIP-8298 ship
  together (`spending.md`).
- **privacy withdrawals need no relayer.** A privacy pool can be the sender of its own withdrawal
  and pay the gas from the withdrawn funds. Over 30 days of mainnet, notes in Tornado Cash's and
  Privacy Pools' ETH pools paid relayers 224.5 ETH for 3.35 ETH of gas; with a pool paying for
  itself and a last frame that refunds unused gas, the same withdrawals would have cost 4.65 ETH.
  Frames remove the payment to a relayer, not the network path: a withdrawal still reaches a node
  from some IP address.

## Sources

- [EIP-8141: Frame Transaction](https://eips.ethereum.org/EIPS/eip-8141)
- `chain/FRAMES.md`, the format and semantics at the execution specification's `21f50fe`
- [Is EIP-8141 Done? Frame Transactions after 30 Experiments and Four Clients](https://github.com/4w44h9jckz-boop/exp-frames/blob/main/posts/frame-transactions-in-practice.md),
  [Frame Transaction Open Problems](https://github.com/4w44h9jckz-boop/exp-frames/blob/main/posts/frame-transactions-open-problems.md)
  and [What Wallets Ship Today](https://github.com/4w44h9jckz-boop/exp-frames/blob/main/posts/wallets-and-frames.md),
  `exp-frames` at `4da238c`
- [exp-e2e-frames](https://github.com/4w44h9jckz-boop/exp-e2e-frames), at `cb88193`
