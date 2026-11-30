# chain: a local dev chain with EIP-8141 frame transactions

`devnode.py` is a JSON-RPC 2.0 dev chain (automine, one block per transaction) that runs the
Ethereum execution specification (EELS) `bogota` fork in-process. That fork implements
EIP-8141 frame transactions (type `0x06`) together with EIP-8250 keyed nonces, EIP-7906 `POST_TX`
frames and EIP-8272 recent roots; no client accepts frame transactions over RPC today.

| File | What |
|---|---|
| `devnode.py` | the node (Hardhat / ethers v6 compatible) |
| `FRAMES.md` | the frame transaction format and semantics as implemented at the pinned commit, with `file:line` citations and the differences from the EIP text |
| `frametool.py` | decode a raw frame transaction with EELS's decoder; signature hash; signature checks |
| `test_devnode.py` | end-to-end smoke test, reference frame-transaction encoder, heavy-transaction benchmark |
| `setup.sh` | idempotent install of EELS at the pinned commit into a venv outside the repository |

EELS is used by commit and never copied here:
`https://github.com/ethereum/execution-specs`, branch `devnets/frames/1`, commit
`21f50fe041fa33442998c977469505ce35aad77c` (CC0).

## Install

Needs [uv](https://docs.astral.sh/uv/), Python >= 3.11 (3.12 used here), and network access to
PyPI and github.com.

```sh
chain/setup.sh            # CPython 3.12 venv at /root/deps/venv
chain/setup.sh --pypy     # optional: PyPy 3.11 venv at /root/deps/venv-pypy, ~10x faster EVM
```

`setup.sh` runs exactly this (skipped when the venv already has EELS at the commit):

```sh
uv venv --python 3.12 /root/deps/venv
VIRTUAL_ENV=/root/deps/venv uv pip install \
  "ethereum-execution @ git+https://github.com/ethereum/execution-specs@21f50fe041fa33442998c977469505ce35aad77c"
```

For PyPy it first runs `uv python install pypy3.11`. `DEVNODE_VENV` and `DEVNODE_PYTHON` override
the location and interpreter.

## Start the node

```sh
/root/deps/venv/bin/python chain/devnode.py --port 8545 --fund 0xYourAddress=1000000000000000000000000
```

| Option | Default | |
|---|---|---|
| `--host`, `--port` | `127.0.0.1`, `8545` | |
| `--chain-id` | `31337` | |
| `--fund ADDRESS=WEI` | — | prefund (repeatable); also env `DEVNODE_FUND="0xA=1000,0xB=0x10"` |
| `--alloc ADDRESS=HEXCODE` | — | put runtime code at an address in genesis, nonce 1, balance 0, empty storage (repeatable), e.g. a contract factory at a fixed address; also env `DEVNODE_ALLOC="0xA=0x6000...,0xB=0x..."`. `--fund` on the same address adds balance |
| `--gas-limit` | `150000000` | block gas limit (see [gas](#gas-under-bogota)) |
| `--genesis-timestamp` | now | |
| `--priority-fee` | 1 gwei | answer of `eth_maxPriorityFeePerGas` |
| `--unlimited-contract-size` | off | lifts `MAX_CODE_SIZE` / `MAX_INIT_CODE_SIZE` |

The node takes addresses, never keys. It logs one line per block to stderr (number, tx hash,
type, gas used, status, block execution and state gas, wall time) and one per refused transaction.
State is in memory only.

Automine: each accepted `eth_sendRawTransaction` is executed at once in a block of its own;
block timestamps advance 12 s per block plus any `evm_increaseTime`. An invalid transaction is not
mined: the error message is `<EELS exception class>: <message>` and `error.data` carries
`{exception, message, txHash}`, plus `framesExecuted` (index, mode, status, and for a failed
VERIFY frame whether the protocol default code ran) for frame transactions, e.g.

```
InvalidFrameError: signer does not match in secp256k1 scheme
FrameTransactionExecutionError: VERIFY frame failed (last frame run: index 0 mode VERIFY status FAILURE)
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

Checked by hand (not part of this repository) with Hardhat 2.22.17, `@nomicfoundation/hardhat-ethers`
3.0.8, ethers 6.13.4 and solc 0.8.28 (key generated at runtime): `getContractFactory().deploy()`
with a constructor argument, `waitForDeployment`, view calls, transactions with events,
`queryFilter`, a contract deploying a contract, `getFeeData`, `getBlock(.., true)`, and type 0, 1
and 2 transactions. A revert reaches plain ethers as `CALL_EXCEPTION` with the decoded reason; through
Hardhat's provider it arrives, as with geth, as a `ProviderError` with code 3, message
`execution reverted: <reason>` and the revert bytes in `data`. Raise Hardhat's `timeout`: under
CPython a heavy transaction takes seconds and `eth_estimateGas` runs it several times.

## Run the test

```sh
/root/deps/venv/bin/python chain/test_devnode.py            # 69 checks, ~2 s
/root/deps/venv/bin/python chain/test_devnode.py --bench    # + heavy transactions, ~15 s
/root/deps/venv/bin/python chain/test_devnode.py --check-predeploys /path/to/execution-specs   # predeploy bytes vs EELS sources
```

The test starts devnode on a free port, generates its keys in memory (never printed or written),
and checks: genesis allocations from `--alloc` and `DEVNODE_ALLOC` (eth_call into them); the
predeploys; a type-2 ETH transfer; deploying a contract that stores a word and emits a log; the
EIP-7997 CREATE2 factory; `eth_call` (read, non-mutating write, at an earlier block); `eth_getLogs`
(address and address list, topic, OR-list, null, block range, `blockHash`); a frame transaction from
a codeless EOA through the default code (VERIFY frame with `APPROVE_PAYMENT|APPROVE_EXECUTION` and
a SECP256K1 signature over the signature hash, then a SENDER frame calling the contract) with its
per-frame receipt, payer, log and fee; `frametool decode`/`sighash` on it; a keyed-nonce (EIP-8250)
frame transaction led by an expiry verifier frame; refusals of a wrong signature, a default-code
refusal (explicit `msg`), an expired expiry frame, a too-high nonce and an unaffordable value;
`evm_snapshot`/`evm_revert`, `evm_mine`, `evm_increaseTime`, historical reads and `eth_feeHistory`.
It exits non-zero on any failure and then prints the node's log.

Last run (CPython 3.12):

```
5. frame transaction from a codeless EOA (default code)
  ok   frame tx mined, derived status 1
  ok   payer is the sender
  ok   both frames succeeded
  ok   the SENDER frame's log is in the frame receipt and the tx logs
  ...
7. invalid frame transactions are refused, not mined
  ok   wrong signature refused: InvalidFrameError: signer does not match in secp256k1 scheme
  ...
69 passed, 0 failed in 2.0 s
```

Frame transactions in the test are built and signed with EELS's own dataclasses and RLP
(`build_frame_tx`, `verify_frame`, `sender_frame`, `expiry_frame`), so the test is also the reference
encoder for `FRAMES.md`.

## frametool

```sh
/root/deps/venv/bin/python chain/frametool.py decode 0x06f8...   # or "-" to read stdin
/root/deps/venv/bin/python chain/frametool.py sighash 0x06f8...
```

`decode` prints JSON: whether the encoding is canonical, the tx hash, the signature hash, the
nonce-keys hash, every field, and per signature entry the message it signs, the address the raw
bytes recover to, whether EELS validates it and the signer it resolves to; plus the stateless
validity (`validate_frame_transaction`) with the intrinsic gas, calldata floor, `standard_gas_limit`
and `max_gas`. Exit status 1 if the input does not decode.

## JSON-RPC methods

`web3_clientVersion`, `web3_sha3`, `net_version`, `net_listening`, `net_peerCount`, `eth_chainId`,
`eth_syncing`, `eth_mining`, `eth_coinbase`, `eth_accounts` (always `[]`), `eth_blockNumber`,
`eth_getBlockByNumber` (incl. `pending`), `eth_getBlockByHash`, `eth_getBlockTransactionCountByNumber`/`ByHash`,
`eth_getUncleCountByBlockNumber`, `eth_getBalance`, `eth_getTransactionCount`, `eth_getCode`,
`eth_getStorageAt` (all four at any past block), `eth_call` (any past block; never mutates),
`eth_estimateGas`, `eth_gasPrice`, `eth_maxPriorityFeePerGas`, `eth_blobBaseFee`, `eth_feeHistory`,
`eth_sendRawTransaction` (types 0, 1, 2, 3, 4, 6), `eth_getTransactionByHash`,
`eth_getTransactionByBlockNumberAndIndex`/`ByBlockHashAndIndex`, `eth_getTransactionReceipt`,
`eth_getBlockReceipts`, `eth_getLogs`, `evm_mine` (optional timestamp), `evm_snapshot`,
`evm_revert`, `evm_increaseTime`, `evm_setNextBlockTimestamp`, and
`devnode_getKeyedNonce(address, nonceKey[, block])` (EIP-8250 sequence; key 0 = account nonce).
Batches and notifications are supported.

- `eth_call` / `eth_estimateGas` run the bogota transaction flow without the signature and nonce
  checks; an unpriced call runs with base fee 0 (as geth). A revert is error code 3,
  `execution reverted[: reason]`, revert bytes in `data`. `eth_estimateGas` searches the gas limit
  by real execution (first at the cap, then geth's optimistic `used × 64/63` guess, then bisection
  to 1.5 %); the search runs over the single gas limit, so EIP-8037 state gas (reservoir) is
  included. It is not offered for frame transactions: they carry explicit per-frame execution and
  state limits.
- Receipts carry the standard fields. A frame transaction's receipt adds `payer` and
  `frameReceipts[] = {index, status, statusName, gasUsed: [execution, state], logs}`; its `status`
  is derived (1 iff no frame failed, skipped frames excepted), `logs` is the frames' logs in order
  with block-wide `logIndex`, and `eth_getLogs` finds them. `eth_getTransactionByHash` returns the
  frame transaction's fields (`nonceKeys`, `nonce`, `sender`, `frames`, `signatures`, fee caps), its
  `sigHash`, `gas` = `max_gas` and `gasPrice` = the effective price.

## Genesis

| Contract | Address | Why |
|---|---|---|
| EIP-4788 beacon roots | `0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02` | called by `apply_body` every block |
| EIP-2935 history storage | `0x0000F90827F1C53a10cb7A02335B175320002935` | called every block |
| EIP-7002 withdrawal requests | `0x00000961Ef480Eb55e80D19ad83579A64c007002` | checked system call every block (block invalid without code) |
| EIP-7251 consolidation requests | `0x0000BBdDc7CE488642fb579F8B00f3a590007251` | same |
| EIP-8282 builder deposit requests | `0x0000BFF46984E3725691FA540A8C7589300D8282` | same |
| EIP-8282 builder exit requests | `0x000064D678505AD48F8CCB093BC65613800E8282` | same |
| EIP-8250 nonce manager | `0x8250968c12e01a19d6f667b9b2f3b3a4d0e51cb7` | keyed nonce storage for frame transactions |
| EIP-8141 expiry verifier | `0x81413f0cF12e9b6a49B1D0439E081c577D57FfFf` | expiry verifier frames |
| EIP-8272 recent root | `0x8272d9679689ea2f307140cdf9002d27dc00ffff` | recent-root VERIFY frames |
| EIP-7997 CREATE2 factory | `0x4e59b44847b379578588920ca78fbf26c0b4956c` | deterministic deployment (Amsterdam; used by EIP-8141's account-deployment example) |

All with nonce 1, balance 0 and empty storage, as EELS's testing framework allocates them. The
runtime code is embedded in `devnode.py` with, for each, the EELS source it came from (all under
`packages/testing/src/execution_testing/forks/forks/eips/` at the pinned commit; the expiry verifier
code also equals the bytecode printed in EIP-8141). `--check-predeploys` re-checks them byte for byte.
The EIP-6110 deposit contract is not installed: block processing only scans logs for it.

Genesis base fee is 1 gwei (it then falls 12.5 % per near-empty block), coinbase is the zero
address, `prevRandao` = keccak of the block number, parent beacon root zero, no withdrawals. Block
headers are complete bogota headers (state root, receipts root, requests hash, block access list
hash, slot number) and each one passes EELS's `validate_header` against its parent.

## Gas under bogota

EIP-8037 state gas makes state creation expensive: 183 600 gas per new account (including a plain
ETH transfer to a fresh address: ~205 000 gas instead of 21 000), 97 920 per new storage slot, and
1530 gas per byte of deployed code (a 24 KiB contract: ~37.6 M gas). The regular transaction flow
reserves the whole gas limit in both the execution and the state dimension, so a transaction's gas
limit must fit the block gas limit; the EIP-7825 cap (2^24 = 16 777 216) bounds only execution gas.
The default block gas limit of 150 M fits the deployment of a contract at bogota's code size limit,
`MAX_CODE_SIZE` = 65 536 bytes (init code 131 072), with room to spare; bogota's limit already
exceeds the 24 576-byte limit that Hardhat's `allowUnlimitedContractSize` usually works around, so
`--unlimited-contract-size` is needed only beyond 64 KiB, and then `--gas-limit` must grow with
the code (1530 gas per byte). Checked: a 70 000-byte runtime is refused (`OutOfGasError`) without the
flag and deploys with it for 107.6 M gas.

## Timings

Measured with `test_devnode.py --bench` on one shared 4-vCPU cloud machine (Intel Xeon 2.10 GHz),
2026-11-30; wall time of `eth_sendRawTransaction` (execution plus block building), two runs each.

| Transaction | Gas used | CPython 3.12 | PyPy 3.11 |
|---|---|---|---|
| Poseidon-like loop: 41 000 rounds of x ← x⁵ + c mod p (3 MULMOD, 1 ADDMOD) | 4 812 173 | 5.3–6.9 s (0.7–0.9 Mgas/s) | 0.6–0.8 s (6–8 Mgas/s) |
| ecAdd (0x06) × 1000 | 326 799 | 0.19 s | 0.38–0.41 s |
| ecMul (0x07) × 100 | 632 980 | 0.58–0.62 s | 0.35 s |
| ecPairing (0x08), 2 pairs, × 10 (20 pairings) | 1 152 831 | 5.8 s (~0.29 s per pairing) | 2.8–3.0 s |
| simple transfer or call | ~0.1–0.2 M | ~10 ms | |

A 5 M-gas transaction is well under the 60 s mark on CPython, so no optimization was required; a
Groth16 verification (one 4-pair pairing check plus a few ecMul/ecAdd) costs about 1–1.5 s on
CPython. The cheap win is PyPy (`setup.sh --pypy`): ~8–11× on interpreter-bound EVM code, ~2× on
pairings; the whole test passes under it. EELS's own "optimized mode" (`ethereum_optimized`, the
`[optimized]` extra) does not apply: it swaps in a Rust-backed state database for forks that have a
`state` module and a fast ethash, and bogota keeps its state in `state_tracker` plus
`ethereum.state_mpt`. devnode itself avoids state copies: blocks execute on an overlay of the live
state, only the block diff is applied, storage roots are cached per account, and an undo log
(not a copy) serves `evm_revert` and historical reads.

## Known gaps

- **No mempool.** EELS at this commit has no mempool code at all (nothing in `src/` implements the
  EIP-8141 mempool rules: validation-prefix recognition, banned opcodes, paymaster rules,
  replacement, revalidation). devnode executes each transaction at once; a transaction that the
  public mempool would reject is mined if it is valid by consensus rules.
- One transaction per block; no pending pool, so `pending` equals `latest` for state queries.
- No `eth_sendTransaction` (no keys), no filters or subscriptions (`eth_newFilter`,
  `eth_subscribe`), no `debug_*`/`trace_*`, no `eth_getProof`, no state overrides.
- `eth_estimateGas` does not take frame transactions.
- Blob transactions are accepted in their plain typed form (EELS checks versioned hashes, not
  sidecars); the network wrapper with blobs does not decode.
- The JSON shape of frame transactions and frame receipts is devnode's own (no standard exists yet).
- In memory only; restarting loses the chain. All blocks are kept.
- Execution speed is that of a Python specification (see timings).

## Third-party code

EELS (CC0-1.0) is installed by commit into a venv outside the repository and not copied. The
predeploy runtime bytecode in `devnode.py` is taken from EELS's testing package (CC0-1.0) at the same
commit, with its source cited per contract.
