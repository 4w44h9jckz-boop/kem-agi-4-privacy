# chain: a local dev chain with EIP-8141 frame transactions

`devnode.py` is a JSON-RPC 2.0 dev chain that runs the Ethereum execution specification (EELS) at
the `bogota` fork, in process. It mines one block per transaction. The fork implements EIP-8141
frame transactions (type `0x06`) with EIP-8250 keyed nonces, EIP-7906 `POST_TX` frames and EIP-8272
recent roots. No client accepts frame transactions over RPC today.

`test_devnode.py` tests the node ([Run the test](#run-the-test)); nothing here is proved. The
wallet's scenarios and end-to-end run (`wallet/`) and the Railgun scenarios (`railgun/`) start it
themselves. [Install](#install) and [Start the node](#start-the-node) show how to run it by hand.

| File | What |
|---|---|
| `devnode.py` | the node, compatible with Hardhat and ethers v6 |
| `FRAMES.md` | the frame transaction format and semantics at the pinned commit, with `file:line` citations and the differences from the EIP text |
| `frametool.py` | decodes a raw frame transaction with EELS's decoder, gives its signature hash, checks its signatures |
| `test_devnode.py` | smoke test, reference frame transaction encoder, heavy transaction benchmark |
| `setup.sh` | installs EELS at the pinned commit into a venv outside the repository |

EELS (CC0) is installed by commit and never copied here:
`https://github.com/ethereum/execution-specs`, branch `devnets/frames/1`, commit
`21f50fe041fa33442998c977469505ce35aad77c`.

## Install

It needs [uv](https://docs.astral.sh/uv/), Python 3.11 or later (3.12 here), and access to PyPI and github.com.

```sh
chain/setup.sh            # CPython 3.12 venv at /root/deps/venv
chain/setup.sh --pypy     # optional: PyPy 3.11 venv at /root/deps/venv-pypy, ~10x faster EVM
```

`setup.sh` runs the following, and skips it when the venv already has EELS at the commit:

```sh
uv venv --python 3.12 /root/deps/venv
VIRTUAL_ENV=/root/deps/venv uv pip install \
  "ethereum-execution @ git+https://github.com/ethereum/execution-specs@21f50fe041fa33442998c977469505ce35aad77c"
```

For PyPy it first runs `uv python install pypy3.11`. `DEVNODE_VENV` and `DEVNODE_PYTHON` set the
location and the interpreter.

## Start the node

```sh
/root/deps/venv/bin/python chain/devnode.py --port 8545 --fund 0xYourAddress=1000000000000000000000000
```

| Option | Default | |
|---|---|---|
| `--host`, `--port` | `127.0.0.1`, `8545` | |
| `--chain-id` | `31337` | |
| `--fund ADDRESS=WEI` | none | prefund, repeatable; also `DEVNODE_FUND="0xA=1000,0xB=0x10"` |
| `--alloc ADDRESS=HEXCODE` | none | runtime code at an address in genesis, with nonce 1, balance 0 and empty storage, repeatable (e.g. a factory at a fixed address); also `DEVNODE_ALLOC="0xA=0x6000...,0xB=0x..."`; `--fund` on the same address adds balance |
| `--gas-limit` | `150000000` | block gas limit, see [gas](#gas-under-bogota) |
| `--genesis-timestamp` | now | |
| `--priority-fee` | 1 gwei | the answer to `eth_maxPriorityFeePerGas` |
| `--unlimited-contract-size` | off | lifts `MAX_CODE_SIZE` and `MAX_INIT_CODE_SIZE` |

The node takes addresses, never keys, and keeps state in memory only. It logs one line per block
to stderr (number, tx hash, type, gas used, status, block execution and state gas, wall time) and
one per refused transaction.

Each accepted `eth_sendRawTransaction` runs at once in its own block. Timestamps advance 12 s per
block, plus any `evm_increaseTime`. An invalid transaction is not mined. Its error message is
`<EELS exception class>: <message>`, and `error.data` carries `{exception, message, txHash}`, plus
`framesExecuted` for a frame transaction (index, mode, status, and for a failed VERIFY frame
whether the default code ran) and its `validationTrace` (see [the mempool](#the-mempool-rules)).
When a frame of the validation prefix failed, the message ends with where the innermost revert or
halt happened, e.g.

```
InvalidFrameError: signer does not match in secp256k1 scheme
FrameTransactionExecutionError: VERIFY frame failed (last frame run: index 0 mode VERIFY status FAILURE)
FrameTransactionExecutionError: VERIFY frame failed (last frame run: index 0 mode VERIFY status FAILURE) (first revert or halt: code 0x81413f0cf12e9b6a49b1d0439e081c577d57ffff pc 25 depth 0 Revert)
NonceMismatchError: nonce too high
InsufficientBalanceError: insufficient sender balance
```

### Hardhat and ethers

```js
// hardhat.config.js
networks: {
  devnode: { url: "http://127.0.0.1:8545", chainId: 31337, accounts: [process.env.DEVNODE_PK], timeout: 600000 },
}
```

We checked by hand, outside this repository, with Hardhat 2.22.17,
`@nomicfoundation/hardhat-ethers` 3.0.8, ethers 6.13.4 and solc 0.8.28: deploys, calls, events,
`queryFilter`, `getFeeData`, `getBlock(.., true)` and transaction types 0, 1 and 2. A revert reaches ethers as `CALL_EXCEPTION`
with the reason, and Hardhat as a `ProviderError` with code 3 and the revert bytes in `data`, as
with geth. Raise Hardhat's `timeout`, since under CPython a heavy transaction takes seconds and
`eth_estimateGas` runs it several times.

## Run the test

```sh
/root/deps/venv/bin/python chain/test_devnode.py            # 71 checks, ~2 s
/root/deps/venv/bin/python chain/test_devnode.py --bench    # + heavy transactions, ~15 s
/root/deps/venv/bin/python chain/test_devnode.py --check-predeploys /path/to/execution-specs   # predeploy bytes vs EELS sources
```

The test starts the node on a free port with keys generated in memory, never printed or written.
It checks:
- genesis allocations from `--alloc` and `DEVNODE_ALLOC`, and the predeploys
- a type 2 transfer, a contract that stores a word and emits a log, and the EIP-7997 CREATE2 factory
- `eth_call` (read, a write that does not persist, an earlier block) and `eth_getLogs` (address, address list, topic, OR-list, null, block range, `blockHash`)
- a frame transaction from a codeless EOA through the default code: a VERIFY frame with `APPROVE_PAYMENT|APPROVE_EXECUTION` and a SECP256K1 signature over the signature hash, then a SENDER frame calling the contract, with its frame receipt, payer, log, fee and validation trace; `frametool decode` and `sighash` on it
- a keyed-nonce (EIP-8250) frame transaction led by an expiry verifier frame, whose `TIMESTAMP` the validation trace allows
- refusals of a wrong signature, a default code refusal, an expired expiry frame, a nonce too high and an unaffordable value
- `evm_snapshot`, `evm_revert`, `evm_mine`, `evm_increaseTime`, historical reads and `eth_feeHistory`

It exits non-zero on any failure and prints the node's log. The last run, on 2026-12-16 with
CPython 3.12, ended `71 passed, 0 failed in 1.6 s`, and `--check-predeploys` passed against EELS
at the pinned commit.

The test builds and signs frame transactions with EELS's own dataclasses and RLP (`build_frame_tx`,
`verify_frame`, `sender_frame`, `expiry_frame`), so it is also the reference encoder for `FRAMES.md`.

## frametool

```sh
/root/deps/venv/bin/python chain/frametool.py decode 0x06f8...   # or "-" to read stdin
/root/deps/venv/bin/python chain/frametool.py sighash 0x06f8...
```

`decode` prints JSON: whether the encoding is canonical, the tx hash, the signature hash, the
nonce-keys hash and every field. For each signature entry it gives the message signed, the address
the raw bytes recover to, whether EELS validates it and the signer it resolves to. It also gives
the stateless validity (`validate_frame_transaction`) with the intrinsic gas, calldata floor,
`standard_gas_limit` and `max_gas`. It exits with 1 if the input does not decode.

## JSON-RPC methods

`web3_clientVersion`, `web3_sha3`, `net_version`, `net_listening`, `net_peerCount`, `eth_chainId`,
`eth_syncing`, `eth_mining`, `eth_coinbase`, `eth_accounts` (always `[]`), `eth_blockNumber`,
`eth_getBlockByNumber` (with `pending`), `eth_getBlockByHash`, `eth_getBlockTransactionCountByNumber`/`ByHash`,
`eth_getUncleCountByBlockNumber`, `eth_getBalance`, `eth_getTransactionCount`, `eth_getCode`,
`eth_getStorageAt` (these four at any past block), `eth_call` (any past block, never mutates),
`eth_estimateGas`, `eth_gasPrice`, `eth_maxPriorityFeePerGas`, `eth_blobBaseFee`, `eth_feeHistory`,
`eth_sendRawTransaction` (types 0, 1, 2, 3, 4, 6), `eth_getTransactionByHash`,
`eth_getTransactionByBlockNumberAndIndex`/`ByBlockHashAndIndex`, `eth_getTransactionReceipt`,
`eth_getBlockReceipts`, `eth_getLogs`, `evm_mine` (optional timestamp), `evm_snapshot`,
`evm_revert`, `evm_increaseTime`, `evm_setNextBlockTimestamp`, and
`devnode_getKeyedNonce(address, nonceKey[, block])` (the EIP-8250 sequence; key 0 is the account
nonce). Batches and notifications work.

- `eth_call` and `eth_estimateGas` run the bogota transaction flow without the signature and nonce
  checks. An unpriced call runs with base fee 0, as in geth. A revert is error code 3,
  `execution reverted[: reason]`, with the revert bytes in `data`
- `eth_estimateGas` searches the gas limit by real execution: first at the cap, then geth's guess
  of used gas times 64/63, then bisection to 1.5%. It searches the single gas limit, so EIP-8037
  state gas is included. It does not take frame transactions, which carry their own per-frame
  execution and state limits
- a frame transaction's receipt adds `payer` and
  `frameReceipts[] = {index, status, statusName, gasUsed: [execution, state], logs}`. Its `status`
  is 1 if no frame failed (skipped frames aside), and `logs` holds the frames' logs in order with a
  block-wide `logIndex`, which `eth_getLogs` finds. `eth_getTransactionByHash` returns the frame
  transaction's fields (`nonceKeys`, `nonce`, `sender`, `frames`, `signatures`, fee caps), its
  `sigHash`, `gas` = `max_gas` and `gasPrice` = the effective price
- a frame transaction's receipt also carries `validationTrace`, described next

### The mempool rules

EELS at the pinned commit implements none of EIP-8141's mempool rules, and the node rejects
nothing on their account. It records instead what each frame of the validation prefix does, the
frames run before a payer is set, and flags what the EIP's Validation Trace Rules forbid there.
The receipt's `validationTrace` is `{frames, violations, rules}`; each frame has `index`, `mode`,
`status`, `executionGasUsed`, `stateGasUsed`, an opcode count, the storage slots it read, its
violations, `deployInstalledCode` for a first deploy frame, and `failedAt` (the reverts and halts,
innermost first) when it failed. `violations` counts rule breaches plus failed prefix frames plus a
deploy frame that installed no code. Flagged:
- a banned opcode: GASPRICE, BLOCKHASH, COINBASE, TIMESTAMP (allowed in the canonical expiry
  verifier), NUMBER, PREVRANDAO, GASLIMIT, BASEFEE, BLOBBASEFEE, SLOTNUM, GAS (allowed right before
  a `CALL*`), CREATE and CREATE2 (allowed in the first deploy frame), SELFDESTRUCT, BALANCE,
  SELFBALANCE, SSTORE (allowed to `tx.sender` in the first deploy frame); INVALID halts the frame,
  which counts as a failure, and SETDELEGATE does not exist at this commit
- an SLOAD outside `tx.sender`'s storage, at any call depth
- a `CALL*` or `EXTCODE*` to an address that is neither a contract nor a precompile, or that holds
  an EIP-7702 delegation

The static limits (the prefix's execution limits plus signature gas within `MAX_VERIFY_GAS`, state
limits within `MAX_VERIFY_STATE_GAS`, a recognized prefix) are checked by the wallet before it
sends (`mempool_static_check` in `wallet/src/frame.rs`).

## Genesis

| Contract | Address | Why |
|---|---|---|
| EIP-4788 beacon roots | `0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02` | called by `apply_body` every block |
| EIP-2935 history storage | `0x0000F90827F1C53a10cb7A02335B175320002935` | called every block |
| EIP-7002 withdrawal requests | `0x00000961Ef480Eb55e80D19ad83579A64c007002` | checked system call every block, and the block is invalid without code |
| EIP-7251 consolidation requests | `0x0000BBdDc7CE488642fb579F8B00f3a590007251` | same |
| EIP-8282 builder deposit requests | `0x0000BFF46984E3725691FA540A8C7589300D8282` | same |
| EIP-8282 builder exit requests | `0x000064D678505AD48F8CCB093BC65613800E8282` | same |
| EIP-8250 nonce manager | `0x8250968c12e01a19d6f667b9b2f3b3a4d0e51cb7` | keyed nonce storage for frame transactions |
| EIP-8141 expiry verifier | `0x81413f0cF12e9b6a49B1D0439E081c577D57FfFf` | expiry verifier frames |
| EIP-8272 recent root | `0x8272d9679689ea2f307140cdf9002d27dc00ffff` | recent-root VERIFY frames |
| EIP-7997 CREATE2 factory | `0x4e59b44847b379578588920ca78fbf26c0b4956c` | deterministic deployment (Amsterdam), used by EIP-8141's account deployment example |

Each has nonce 1, balance 0 and empty storage, as EELS's testing framework allocates them.
`devnode.py` embeds their runtime code and cites, for each, the EELS source it came from, under
`packages/testing/src/execution_testing/forks/forks/eips/` at the pinned commit. The expiry
verifier's code also equals the bytecode printed in EIP-8141. `--check-predeploys` checks them byte
for byte. The EIP-6110 deposit contract is not installed, since block processing only scans logs
for it.

The genesis base fee is 1 gwei and falls 12.5% per near-empty block. The coinbase is zero,
`prevRandao` is the keccak of the block number, and there are no withdrawals. Each header is a
complete bogota header and passes EELS's `validate_header` against its parent.

## Gas under bogota

EIP-8037 state gas makes state creation expensive:

| State created | Gas |
|---|---:|
| a new account, including a plain transfer to a fresh address (about 205,000 in all, against 21,000) | 183,600 |
| a new storage slot | 97,920 |
| a byte of deployed code (about 37.6M for a 24 KiB contract) | 1,530 |

The transaction flow reserves the whole gas limit in both the execution and the state dimension,
so a transaction's gas limit must fit the block gas limit. The EIP-7825 cap (2^24 = 16,777,216)
bounds execution gas only. The default block limit of 150M fits a contract at bogota's code size
limit, `MAX_CODE_SIZE` = 65,536 bytes (init code 131,072). That limit is above the 24,576 bytes
that Hardhat's `allowUnlimitedContractSize` usually works around, so `--unlimited-contract-size`
is needed only beyond 64 KiB, and then `--gas-limit` must grow by 1,530 gas per byte. A
70,000-byte runtime is refused (`OutOfGasError`) without the flag and deploys with it for 107.6M
gas.

## Timings

From `test_devnode.py --bench` on one shared 4-vCPU cloud machine (Intel Xeon 2.10 GHz),
2026-11-30: wall time of `eth_sendRawTransaction`, execution and block building, two runs each.

| Transaction | Gas used | CPython 3.12 | PyPy 3.11 |
|---|---|---|---|
| Poseidon-like loop: 41,000 rounds of $x \leftarrow x^5 + c \bmod p$ (3 MULMOD, 1 ADDMOD) | 4,812,173 | 5.3 to 6.9 s (0.7 to 0.9 Mgas/s) | 0.6 to 0.8 s (6 to 8 Mgas/s) |
| ecAdd (0x06), 1000 times | 326,799 | 0.19 s | 0.38 to 0.41 s |
| ecMul (0x07), 100 times | 632,980 | 0.58 to 0.62 s | 0.35 s |
| ecPairing (0x08), 2 pairs, 10 times (20 pairings) | 1,152,831 | 5.8 s (about 0.29 s per pairing) | 2.8 to 3.0 s |
| simple transfer or call | about 0.1M to 0.2M | about 10 ms | |

A Groth16 verification takes about 1 to 1.5 s on CPython. PyPy (`setup.sh --pypy`) is 8 to 11
times faster on interpreter-bound EVM code and twice as fast on pairings, and the test passes under
it. EELS's optimized mode (`ethereum_optimized`) does not apply to bogota, which keeps its state in
`state_tracker` and `ethereum.state_mpt`. The node runs blocks on an overlay of the live state and
keeps an undo log for `evm_revert` and historical reads, so it never copies state.

## Known gaps

- no mempool: EELS at this commit implements none of the EIP-8141 mempool rules, so a transaction
  the public mempool would reject is mined if consensus rules accept it. The node traces the
  validation prefix against the trace rules (above) but rejects nothing; it does not model
  paymaster rules, replacement or revalidation, and it does not flag state writes other than
  SSTORE, CREATE and CREATE2 (a value transfer from a deploy frame, for one)
- one transaction per block and no pending pool, so `pending` equals `latest` for state queries
- no `eth_sendTransaction` (no keys), filters or subscriptions, `debug_*` or `trace_*`,
  `eth_getProof`, or state overrides
- `eth_estimateGas` does not take frame transactions
- blob transactions are accepted in their plain typed form, since EELS checks versioned hashes and
  not sidecars; the network wrapper with blobs does not decode
- the JSON shape of frame transactions and frame receipts is the node's own, as no standard exists yet
- in memory only: a restart loses the chain; all blocks are kept
- it runs at the speed of a Python specification

## Third-party code

EELS (CC0-1.0) is installed by commit into a venv outside the repository and not copied. The
predeploy bytecode in `devnode.py` comes from EELS's testing package (CC0-1.0) at the same commit,
with its source cited per contract.
