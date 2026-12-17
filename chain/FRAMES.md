# EIP-8141 frame transactions, as implemented in EELS at commit `21f50fe`

We describe here the frame transaction format and semantics of the Ethereum execution
specifications (EELS), `https://github.com/ethereum/execution-specs`, branch
`devnets/frames/1`, commit `21f50fe041fa33442998c977469505ce35aad77c` (9 Oct 2026), fork
`bogota`. The branch also carries EIP-8250 (keyed nonces), EIP-7906 (`POST_TX` assertion frames)
and EIP-8272 (recent roots), which change the payload and the opcode set.

Where the branch and the EIP-8141 text (`master`, newer than the branch) differ, we follow the
branch and list the difference in [Differences from the EIP text](#differences-from-the-eip-text).
Citations are `file:line` under `src/ethereum/forks/bogota/` at that commit. `chain/frametool.py`
decodes with EELS's own decoder, and `chain/test_devnode.py` builds and signs with EELS's own types
(`build_frame_tx`, `verify_frame`, `sender_frame`), so both are executable references.

## 1. Envelope and payload

A frame transaction is an EIP-2718 typed transaction of type `0x06`:

```
raw   = 0x06 || rlp(payload)                         transactions/__init__.py:575-576 (encode), :602-603 (decode)
txHash = keccak256(raw)
```

The payload is the RLP list of the dataclass fields in declaration order (`FrameTransaction`,
transactions/frame_transaction.py:439-504):

```
payload    = [chain_id, nonce_keys, nonce_seq, sender, frames, signatures, fees, blob_versioned_hashes]
frames     = [frame, ...]                  frame     = [mode, flags, to, gas_limits, value, data]
gas_limits = [execution, state]
signatures = [signature, ...]              signature = [scheme, signer, msg, signature_bytes]
fees       = [max_priority_fee_per_gas, max_fee_per_gas, max_fee_per_blob_gas]
```

| Field | Type in EELS | RLP encoding | Constraint (where checked) |
|---|---|---|---|
| `chain_id` | `U64` (:447) | integer | equals the chain's id (fork.py:1061-1066, `WrongChainIdError`) |
| `nonce_keys` | `Tuple[U256, ...]` (:452) | list of integers | 1 to 16 keys, strictly increasing; key `0` only alone as `[0]` (:864-883) |
| `nonce_seq` | `U64` (:467) | integer | `< 2**64-1` (:711) |
| `sender` | `Address` (:472) | 20-byte string | 20 bytes (decode) |
| `frames` | `Tuple[Frame, ...]` (:477) | list | 1 to 64 frames (:738-740, `MAX_FRAMES_PER_TX` :50) |
| `signatures` | `Tuple[FrameSignature, ...]` (:482) | list | may be empty; every entry validated (:742-746) |
| `fees` | `TransactionFees` (:495, :408-433) | list of 3 integers | see [fees](#6-fees) |
| `blob_versioned_hashes` | `Tuple[VersionedHash, ...]` (:500) | list of 32-byte strings | at most `BLOB_COUNT_LIMIT` (6), each starting with `0x01` (:725-736) |

Frame (`Frame`, :288-329):

| Field | Type | RLP | Notes |
|---|---|---|---|
| `mode` | `FrameMode` (:137-181) | integer | `0` DEFAULT, `1` VERIFY, `2` SENDER, `3` POST_TX; any other value fails to decode |
| `flags` | `FrameFlag` (:185-217) | integer | bit 0 `APPROVE_PAYMENT` (1), bit 1 `APPROVE_EXECUTION` (2), bit 2 `ATOMIC_BATCH` (4); any other bit fails to decode |
| `to` | `Bytes0 \| Address` (:307) | empty or 20-byte string | empty means the sender, in every mode (`resolve_frame_target` :507-514) |
| `gas_limits` | `GasLimits` (:261-281) | `[execution, state]`, two `U64` integers | |
| `value` | `U256` (:317) | integer | non-zero only on SENDER frames (:762-763) |
| `data` | `Bytes` (:325) | string | calldata of the frame's top-level call |

Signature entry (`FrameSignature`, :365-402):

| Field | Type | RLP | Notes |
|---|---|---|---|
| `scheme` | `FrameSignatureScheme` (:333-359) | integer | `0` ARBITRARY, `1` SECP256K1, `2` P256; other values fail to decode |
| `signer` | `Bytes` (:381) | string | empty (the sender) or 20 bytes for SECP256K1 and P256; empty for ARBITRARY |
| `msg` | `Bytes0 \| Bytes32` (:391) | empty or 32-byte string | empty: the canonical signature hash; 32 bytes: an explicit digest, not all zero |
| `signature` | `Bytes` (:397) | string | SECP256K1: 65 bytes `v \|\| r \|\| s`, `v` first, 0 or 1; P256: 128 bytes `r \|\| s \|\| qx \|\| qy`; ARBITRARY: any bytes |

The decoder (`ethereum_rlp.decode_to`, probed at this commit) requires minimal big-endian integers
(zero is `0x80`; a leading zero byte is a "non-canonical integer") and lists with the field count.
A 19-byte `to`, a 31-byte `msg`, an empty `sender`, trailing bytes, an unknown `mode` or `scheme`,
and a reserved flag bit are decoding errors. An empty `nonce_keys` list decodes but fails static
validation.

### Test vector

No key is involved. The fields: `chain_id=31337`, `nonce_keys=[0]`, `nonce_seq=0`,
`sender=0x00...00a1`; frame 0 is VERIFY, flags `3`, `to` empty, limits `[5000, 0]`, value 0, data
empty; frame 1 is SENDER, flags 0, `to=0x2222...22`, limits `[100000, 200000]`, value 0, data the
32-byte word `0x...5678`; one signature entry, SECP256K1, with signer, msg and signature empty; fees
`[1 gwei, 2 gwei, 0]`; no blobs.

```
chain_id   827a69
nonce_keys c180
nonce_seq  80
sender     9400000000000000000000000000000000000000a1
frame 0    ca010380c4821388808080
frame 1    f8420280942222222222222222222222222222222222222222c8830186a083030d4080
           a00000000000000000000000000000000000000000000000000000000000005678
sig 0      c401808080
fees       cb843b9aca00847735940080
blobs      c0
raw        06f87f827a69c180809400000000000000000000000000000000000000a1f84fca010380c4821388808080
           f8420280942222222222222222222222222222222222222222c8830186a083030d4080a000000000000000
           00000000000000000000000000000000000000000000005678c5c401808080cb843b9aca00847735940080c0
sigHash    0xa769885222a31bcf1e7a410f032392c18e8c58c5fa0b39a47ebc4bbc2f1171ba
```

The signature hash does not change when the entry later carries signature bytes. With the 65-byte
signature `0x01 || 0x33 * 64` in it, the intrinsic gas is 16990 and the calldata floor 22150 (see
[gas](#7-gas)).

## 2. Signature hash

`compute_frame_signature_hash` (transactions/frame_transaction.py:517-533):

```
for each signature entry with len(msg) == 0:  entry.signature := b""   (empty byte string)
sigHash = keccak256(0x06 || rlp(payload with those replacements))
```

Entries with a 32-byte `msg` keep their signature bytes in the hash. Every other field, and every
entry's `scheme`, `signer` and `msg`, is committed. Thus a signer needs no signature length in
advance, unlike in the EIP text (below).

## 3. Signature validation

Static, before any frame runs: `validate_signature` (:536-642), called for every entry by
`validate_frame_transaction` (:742-746). Any failure makes the transaction invalid.

1. message: an empty `msg` means `sigHash`; 32 bytes are the digest, which must not be all zero
   (`InvalidFrameError`) (:568-577)
2. signer: `len(signer)` is 0 or 20 (`InvalidFrameError`); empty resolves to `sender` (:579-585)
3. per scheme:
   - SECP256K1 (:588-611): 65 bytes, else `InvalidSignatureError`; `v = sig[0]` in {0,1},
     `r = sig[1:33]`, `s = sig[33:65]`, `0 < r < n`, `0 < s <= n/2` (low s), else
     `InvalidSignatureError`; `keccak256(ecrecover(msg, v, r, s))[12:]` must equal the resolved
     signer, else `InvalidFrameError("signer does not match in secp256k1 scheme")`
   - P256 (:613-633): 128 bytes `r || s || qx || qy`; `0 < r < n_r1`, `0 < s <= n_r1/2`; the
     resolved signer must be `keccak256(qx || qy)[12:]` (`InvalidFrameError`); then P-256
     verification must pass (`InvalidSignatureError`)
   - ARBITRARY (:635-640): `signer` must be empty (`InvalidFrameError`); the bytes are not checked
     and there is no resolved signer (`None`)

The resolved signers serve the default code and `SIGPARAM` (vm/__init__.py:208-212). Verification
gas: SECP256K1 2800, P256 6700, ARBITRARY 100 (vm/gas.py:193, 204, 212).

## 4. Nonces (EIP-8250)

keyed_nonces.py, with constants in transactions/frame_transaction.py:97-133.

- `nonce_keys == [0]` (`LEGACY_NONCE_KEYS`, :129) selects the sender's account nonce
- any other key set selects sequences in the nonce manager contract
  `0x8250968c12e01a19d6f667b9b2f3b3a4d0e51cb7` (:97-99), at slot
  `keccak256(pad32(sender) || key_be32)` (`nonce_slot`, keyed_nonces.py:39-47). An absent slot is 0
- at inclusion (`check_nonce_set`, keyed_nonces.py:67-77) every selected key must hold `nonce_seq`,
  else `NonceMismatchError("nonce too low"|"nonce too high")`
- the nonce set is consumed when payment is approved (`APPROVE` with the payment bit;
  vm/__init__.py:443-458, `consume_nonce_set` keyed_nonces.py:92-113), and the inclusion check
  above leaves it unchanged. The legacy set increments the account nonce, and a keyed set writes
  `nonce_seq + 1` into each selected slot
- its state gas is charged to the approving frame's state pool just before. Legacy set:
  `NEW_ACCOUNT` (120 * 1530 = 183,600) if the sender account is not alive, else 0. Keyed set:
  `KEYED_NONCE_FIRST_USE` (64 * 1530 = 97,920) per selected key whose slot is still 0
  (vm/__init__.py:444-457; vm/gas.py:43-66). Too little state gas halts the call frame (out of
  gas). A legacy nonce at `2**64-1` halts with `NonceOverflow`
- the nonce fields are priced as calldata: `nonce_calldata = rlp(nonce_keys) || rlp(nonce_seq)`
  (:897-902) counts in the intrinsic data cost and the floor
- `TXPARAM 0x01` is `nonce_seq`, `0x0D` the account nonce before any frame ran, `0x0E` the number
  of keys, `0x0F` `keccak256(be32(count) || be32(key0) || ...)` (`nonce_keys_hash` :886-894), and
  `0x10` the first key

## 5. Frames, modes, approval, default code

### Execution loop (`process_frames`, vm/frame_interpreter.py:654-845)

For each frame, in order:

1. a frame of a failed atomic batch is skipped: receipt status 2, zero gas (:717-731)
2. a SENDER frame before execution is approved makes the transaction invalid
   (`FrameTransactionExecutionError("SENDER frame before execution approval")`, :733-739)
3. transient storage is cleared (:742). `ORIGIN`, and the top-level `CALLER`, is the sender in a
   SENDER frame and `ENTRY_POINT = 0x...00aa` (vm/__init__.py:61-63) in DEFAULT, VERIFY and POST_TX
   frames (:746-749)
4. the frame gets fresh pools: an execution gas meter of `gas_limits.execution` and a state pool of
   `gas_limits.state` (:752, :504-509). Unused gas never carries to another frame
5. `execute_frame` (:462-651) charges the resolved target's access from the frame's execution gas,
   warm 100 or cold 3000 (:517-537; the sender, coinbase and precompiles start warm, :512-515,
   :692-697). Then:
   - a VERIFY frame whose resolved target has no code and is not a precompile runs the default
     code (below, :539-577)
   - otherwise, a SENDER frame with `value > 0` fails if the sender's balance is below `value`
     (:579-593); value to a dead account charges `NEW_ACCOUNT` state gas (:352-355); EIP-7702
     delegations are followed (:357-359); the frame runs as a top-level call with
     `caller = ORIGIN` and `CALLVALUE = value`, in a static context in VERIFY and POST_TX modes
     (:379); empty target code in DEFAULT or SENDER mode succeeds
6. a VERIFY frame that fails, by revert or exceptional halt, including a default code refusal,
   makes the transaction invalid (`FrameTransactionExecutionError("VERIFY frame failed")`,
   :757-761)
7. a failed POST_TX frame reverts the execution body (everything after the validation prefix) and
   skips the remaining frames. The transaction stays valid and the payer pays (:766-786)
8. a failed frame inside an atomic batch unrolls the batch to its start: state, approval context
   and receipts are restored; executed batch frames keep their status and execution gas and lose
   their logs and state gas; the rest of the batch is skipped (:788-796, `unroll_atomic_batch`
   :240-283)
9. if no frame set a payer, the transaction is invalid (`"no frame approved gas payment"`,
   :813-814)

Warm accesses of a successful frame carry to later frames, and a failed frame's are discarded
(:564-565, :634-645).

### Approval (`attempt_approval`, vm/__init__.py:371-466)

`sender_approved` (bool) and `payer` (address or none) are transaction-scoped and journaled with
state, so they roll back when the call frame that set them reverts.

- `scope` must be non-empty and within the frame's allowed scope `flags & 3` (:413-416)
- execution bit: refused if execution is already approved or the frame's resolved target is not the
  sender (:421-427). Statically, a frame with the `APPROVE_EXECUTION` flag must target the sender
  or be empty (transactions/frame_transaction.py:775-779)
- payment bit: refused if a payer is set, if execution is not approved, now or earlier, or if the
  resolved target's balance is below `max_cost` (:429-439)
- effects (:441-464): set `sender_approved`; for payment, charge the nonce state gas, consume the
  nonce set, debit `max_cost` from the resolved target and make it the `payer`

### Default code (`execute_default_verify_code`, vm/frame_interpreter.py:403-459)

It runs only for VERIFY frames whose resolved target has empty code (not a precompile, not an
EIP-7702 delegation), and uses no execution gas beyond the frame's access charge:

1. `allowed = flags & 3`; zero fails the frame
2. the signature index is 0 if `allowed` contains `APPROVE_EXECUTION`, else 1 (payment-only
   frames, e.g. an EOA sponsor)
3. it fails unless an entry exists at that index, with scheme SECP256K1, an empty `msg`, and a
   resolved signer equal to the frame's resolved target
4. `attempt_approval(allowed)` approves the whole allowed scope; a refusal fails the frame

Since a failing VERIFY frame invalidates the transaction, each of these refusals refuses the
transaction, and devnode reports it with `framesExecuted[i].defaultCode = true`.

The minimal transaction for a codeless EOA is: frame 0 VERIFY, flags 3, `to` empty, execution
limit at least 100 (warm sender access), state limit 0 (183,600 if the sender account does not
exist yet, 97,920 per new key for keyed nonces); signature entry 0 SECP256K1, signer empty, msg
empty, `v || r || s` over `sigHash`; then SENDER frames.

### Static validity (`validate_frame_transaction`, transactions/frame_transaction.py:683-861)

In this order:
- `nonce_seq < 2**64-1` (:711), and the nonce keys well formed (:713)
- fee caps `<= 2**256-1` and `max_priority_fee_per_gas <= max_fee_per_gas` (:715-723)
- `max_fee_per_blob_gas == 0` without blobs, blob count and versions (:725-736)
- 1 to 64 frames (:738-740), every signature valid (:742-746)
- per frame: total frame gas `< 2**64` (:756-760); value only on SENDER frames (:762-763); POST_TX
  frames form a trailing suffix (:768-773); `APPROVE_EXECUTION` frames target the sender
  (:775-779); `ATOMIC_BATCH` not on VERIFY or POST_TX frames or the last frame, and the next frame
  neither VERIFY nor POST_TX (:781-802); no approval scope on any frame of a batch, the flagged
  frame and the one after it (:811-817)
- at most one expiry verifier frame (VERIFY to `0x81413f0cF12e9b6a49B1D0439E081c577D57FfFf`), with
  flags 0, value 0, state limit 0 and 8 bytes of data, a big-endian timestamp at least the
  block timestamp (:819-832)
- the EIP-7825 cap (below)

## 6. Fees

`TransactionFees` (:408-433) is per gas, as in EIP-1559:

- `effective_gas_price = base_fee + min(max_priority_fee_per_gas, max_fee_per_gas - base_fee)`;
  `max_fee_per_gas < base_fee` gives `InsufficientMaxFeePerGasError` (transactions/__init__.py:843-877).
  `GASPRICE` returns this price
- with blobs, `max_fee_per_blob_gas` must cover the blob gas price (vm/gas.py
  `check_max_fee_per_blob_gas`, called at frame_processing.py:159-163); without blobs it is 0
- `max_cost = max_gas * max_fee_per_gas + blob_gas * blob_gas_price` must fit 256 bits
  (frame_processing.py:167-171). `APPROVE(payment)` escrows it from the payer
- settlement (frame_processing.py:206-244): `charged = gas_used * effective_gas_price + blob_fee`;
  the payer gets back `max_cost - charged`; the coinbase receives
  `gas_used * (effective_gas_price - base_fee)`; the rest is burned

## 7. Gas

Intrinsic cost (`calculate_frame_transaction_intrinsic_cost`, :922-994), all execution gas:

```
tokens(b)        = zero_bytes(b) + 4 * nonzero_bytes(b)        (transactions/__init__.py:831)
charged bytes    = nonce_calldata || every frame.data || every sig.signer || sig.msg || sig.signature
base             = 12000                                         TX_FRAME_INTRINSIC (vm/gas.py:172)
                 + 475 * len(frames)                             TX_PER_FRAME       (vm/gas.py:184)
                 + sum of signature verification gas (2800 / 6700 / 100)
                 + 6000 * frames with value > 0 and an explicit target != sender   (TX_VALUE_COST)
intrinsic        = base + 4 * sum of tokens(charged bytes)
calldata_floor   = base + 16 * 4 * len(charged bytes)            (64 gas per byte)
standard_gas_limit = intrinsic + sum of (execution + state limits)   (settlement anchor)
max_gas          = max(standard_gas_limit, calldata_floor + sum of state limits)   (inclusion anchor)
```

- EIP-7825 cap: `max(intrinsic + sum of execution limits, calldata_floor) <= 2**24` (16,777,216),
  else `TransactionGasLimitExceededError` (:846-853). State limits are not capped
- inclusion reserves `max(intrinsic + sum of execution limits, floor)` execution gas and the sum of
  state limits as state gas against the block limit, each dimension on its own
  (frame_processing.py:131-151, vm/gas.py:1248)
- each frame draws execution gas from its own meter and state gas (EIP-8037: new account 183,600,
  new storage slot 97,920, code deposit 1530 per byte) from its own pool, and neither funds the
  other. Refilling a slot that an earlier frame paid for lowers that frame's receipt
- settlement (`settle_frame_transaction_gas`, vm/gas.py:1464-; frame_processing.py:292-307):

```
unused             = sum over frames of (limit_exec - used_exec) + (limit_state - used_state)   (skipped frames: whole budget)
before_refund      = standard_gas_limit - unused
refund             = min(refund_counter, before_refund // 5)
tx_state_gas       = sum of receipt.gas_used.state
gas_used (payer)   = max(before_refund - refund - tx_state_gas, calldata_floor) + tx_state_gas
block execution    = max(before_refund - tx_state_gas, calldata_floor);  block state = tx_state_gas
```

## 8. Receipt

`FrameTransactionReceipt` (blocks.py:452-473), encoded as `0x06 || rlp(...)` (blocks.py:479-505):

```
receipt       = [cumulative_gas_used, payer, [frame_receipt, ...]]
frame_receipt = [status, [execution_gas_used, state_gas_used], [log, ...]]     (blocks.py:397-442)
log           = [address, [topic, ...], data]
status        : 0 FAILURE, 1 SUCCESS, 2 SKIPPED (transactions/frame_transaction.py:229-253)
```

The receipt has no transaction-level status and no bloom. The transaction's logs are the frames'
logs in frame order, and they feed the block bloom. devnode's `eth_getTransactionReceipt` adds the
usual fields, `payer`, `frameReceipts[] = {index, status, statusName, gasUsed: [execution, state],
logs}`, a derived `status` (1 if no frame has status FAILURE), the frames' `logs` with a
block-wide `logIndex`, and `validationTrace`, its own record of the validation prefix (see
[Mempool](#mempool)).

## 9. Opcodes

All halt exceptionally (`InvalidParameter`) outside a frame transaction. Stack inputs are listed
top first. Opcode numbers: vm/instructions/__init__.py:214-223; implementations in
vm/instructions/frame.py and vm/instructions/assertion.py; gas in vm/gas.py:292-304.

| Op | Name | Inputs (top first) | Output | Gas | Valid in |
|---|---|---|---|---|---|
| `0xAA` | `APPROVE` | `offset, length, scope` | none (exits the call frame like `RETURN`) | memory expansion only | DEFAULT, VERIFY, SENDER (halts in POST_TX) |
| `0xB0` | `TXPARAM` | `param` | value | 2 | every frame mode |
| `0xB1` | `FRAMEDATALOAD` | `offset, frameIndex` | 32-byte word of `frames[frameIndex].data`, zero padded | 3 | every frame mode |
| `0xB2` | `FRAMEDATACOPY` | `memOffset, dataOffset, length, frameIndex` | none | 3 + 3/word + memory | every frame mode |
| `0xB3` | `FRAMEPARAM` | `frameIndex, param` | value | 2 | every frame mode |
| `0xB4` | `SIGPARAM` | `signatureIndex, param` | value | 2 | every frame mode |
| `0xB5` | `SIGDATACOPY` | `memOffset, dataOffset, length, signatureIndex` | none (ARBITRARY entries only) | 3 + 3/word + memory | every frame mode |
| `0xB6` | `TXTRACE` | `param, index` | value | 100 | POST_TX frames only (EIP-7906) |
| `0xB7` | `TXDIFF` | `param, key, index` | value | warm or cold access for slot, balance and code-hash lookups, else 100 | POST_TX frames only |
| `0xB8` | `EVENTDATACOPY` | `eventIndex, memOffset, dataOffset, size` | none (halts past the event's data) | 3 + 3/word + memory | POST_TX frames only |

Out-of-range frame or signature indices and undefined `param` values halt exceptionally. "Every
frame mode" holds at any call depth within the frame, since the checks key on the transaction.

### `APPROVE` (vm/instructions/frame.py:98-149)

1. pop `offset`, `length`, `scope`; charge memory expansion
2. halt if not a frame transaction, and halt (`WriteInStaticContext`) in a POST_TX frame
3. revert the current call frame if `ADDRESS` (the executing account, so also code reached by
   `DELEGATECALL` from the target) is not the frame's resolved target, if `scope` has bits above
   `0b11`, or if `attempt_approval(scope)` refuses (see [approval](#approval-attempt_approval-vm__init__py371-466))
4. otherwise set the return data to `memory[offset:offset+length]` and stop the call frame
   successfully

Scope `1` is payment, `2` execution, `3` both. `APPROVE` writes state even in a VERIFY frame's
static context, since it never checks the static flag, so a `STATICCALL` from the target into
itself can still approve. A revert that fails a VERIFY frame invalidates the transaction; a revert
that the target's code catches does not.

### `TXPARAM` (frame.py:35-52, :152-209)

| param | value |
|---|---|
| `0x00` | `6` (transaction type) |
| `0x01` | `nonce_seq` |
| `0x02` | `sender` |
| `0x03` | `max_priority_fee_per_gas` |
| `0x04` | `max_fee_per_gas` |
| `0x05` | `max_fee_per_blob_gas` |
| `0x06` | `max_cost` |
| `0x07` | number of blobs |
| `0x08` | canonical signature hash |
| `0x09` | number of frames |
| `0x0A` | current frame index |
| `0x0B` | number of signature entries |
| `0x0C` | state gas left in the current frame's pool |
| `0x0D` | sender's account nonce before any frame ran (EIP-8250; not in the enum, :195-196) |
| `0x0E` | number of nonce keys (:197-198) |
| `0x0F` | `nonce_keys_hash` (:199-200) |
| `0x10` | first nonce key (:201-202) |

### `FRAMEPARAM` (frame.py:56-72, :282-356)

| param | value of `frames[frameIndex]` |
|---|---|
| `0x00` | resolved target (the sender if `to` is empty) |
| `0x01` | execution gas limit |
| `0x02` | mode |
| `0x03` | flags |
| `0x04` | data length |
| `0x05` | status 0, 1 or 2; halts unless `frameIndex < current frame index` |
| `0x06` | allowed approval scope (`flags & 3`) |
| `0x07` | 1 if the `ATOMIC_BATCH` flag is set, else 0 |
| `0x08` | value |
| `0x09` | state gas limit |
| `0x0A` | execution gas used; halts unless `frameIndex < current` |
| `0x0B` | state gas used, live, so later refills lower it; halts unless `frameIndex < current` |

### `SIGPARAM` (frame.py:76-84, :359-409)

| param | value of `signatures[signatureIndex]` |
|---|---|
| `0x00` | resolved signer (the sender if `signer` is empty); halts for ARBITRARY |
| `0x01` | scheme |
| `0x02` | `msg` as an integer; `0` when `msg` is empty (canonical hash) |
| `0x03` | signature byte length; halts unless ARBITRARY |

`SIGDATACOPY` (frame.py:412-457) copies an ARBITRARY entry's raw bytes, zero padded, and halts for
SECP256K1 and P256 entries, so the EVM never sees protocol-validated signature bytes.

`TXTRACE` parameters (`0x00` to `0x15`) and `TXDIFF` parameters (`0x00` to `0x0C`) are the EIP-7906
transaction-diff views, listed at vm/instructions/assertion.py:45-92.

## 10. Invalid transaction or failed frame

Invalid, never included, and refused by devnode with the EELS exception:
- decoding errors: bad RLP, unknown mode or scheme, reserved flag bits, wrong lengths
- any static check of section 5 or `validate_signature` (`InvalidFrameError`,
  `InvalidSignatureError`, `FrameCountError`, `NonceOverflowError`, `FeeOverflowError`,
  `PriorityFeeGreaterThanMaxFeeError`, `InvalidMaxFeePerBlobGasError`, `BlobCountExceededError`,
  `InvalidBlobVersionedHashError`, `TransactionGasLimitExceededError`)
- a wrong chain id (`WrongChainIdError`)
- at inclusion (frame_processing.py:59-203): block capacity (`GasUsedExceedsLimitError`,
  `BlobGasLimitExceededError`), `max_fee_per_gas < base_fee`, a blob fee cap too low, a nonce set
  mismatch (`NonceMismatchError`), `max_cost` overflow (`MaxCostOverflowError`)
- during execution (`FrameTransactionExecutionError`): a VERIFY frame reverts or halts, including
  every default code refusal and an uncaught `APPROVE` refusal; a SENDER frame comes before
  execution approval; no frame approved payment

There is no up-front balance check. A payer that cannot cover `max_cost` makes `APPROVE` refuse,
which in a VERIFY frame invalidates the transaction.

Valid, with a failed frame, included and paid for by the payer:
- a DEFAULT or SENDER frame reverts, runs out of either gas, cannot fund its `value`, or its access
  charge exceeds its budget: its state changes and any approval it made are discarded, and its
  atomic batch unrolled
- a POST_TX frame fails: the execution body is reverted

The frame's receipt shows status 0, and devnode's derived `status` is 0.

## Differences from the EIP text

Compared with the EIP-8141 text on the EIPs repository's `master` branch
([EIP-8141](https://eips.ethereum.org/EIPS/eip-8141)), as read when this file was written:

1. payload: the EIP has `[chain_id, nonce, sender, frames, signatures, fees, blob_versioned_hashes]`
   with `fees = [max_fee, max_priority_fee_per_gas]`, the branch `[chain_id, nonce_keys, nonce_seq, sender,
   frames, signatures, fees, blob_versioned_hashes]` with
   `fees = [max_priority_fee_per_gas, max_fee_per_gas, max_fee_per_blob_gas]`, i.e. EIP-8250 nonce
   keys, per-gas fee caps and a blob fee cap. The EIP's frame field `target` is `to` in EELS, at the
   same position and with the same encoding
2. signature hash: in the EIP, elided signature bytes are replaced by their length (an RLP
   integer), so signers must fix signature lengths in advance; in the branch, by the empty byte
   string (:517-533). The two hashes differ for every transaction with an empty-`msg` entry
3. intrinsic cost of elided signatures: in the EIP, an empty-`msg` entry's signature bytes are
   priced as if all non-zero (`floor_tokens_in`); in the branch, by content like other data, a zero
   byte being 1 token. The branch also prices the nonce fields (`rlp(nonce_keys) || rlp(nonce_seq)`)
   in the intrinsic cost and the floor; the EIP has no such term
4. fee model: the EIP has one `max_fee` wei budget;
   `required_max_fee = max_gas * base_fee + blob_gas * blob_base_fee`;
   `max_cost = required + min(prio * max_gas, max_fee - required)`;
   `GASPRICE = base_fee + max_priority_fee // max_gas`; refund from `base_fee_paid` and
   `priority_fee_paid`. The branch has EIP-1559 per-gas caps, `max_cost = max_gas * max_fee_per_gas +
   blob fee`, the effective price as for type 2 transactions, `GASPRICE` the effective price, and
   a separate `max_fee_per_blob_gas`, 0 without blobs
5. nonce: in the EIP, `tx.nonce == state[sender].nonce` is checked first, and `APPROVE(payment)`
   increments the account nonce. The branch has a nonce key set and `nonce_seq` (section 4), with
   keyed sequences in the nonce manager; a key's first use costs 97,920 state gas at approval
6. TXPARAM: the EIP defines `0x00` to `0x04` and `0x07` to `0x0C`, with `0x04 = max_fee`. The
   branch has `0x04 = max_fee_per_gas`, and it adds `0x05 max_fee_per_blob_gas`, `0x06 max_cost` and
   `0x0D` to `0x10` (nonce views)
7. modes and opcodes: the EIP has modes 0 to 2 and opcodes `0xAA` and `0xB0` to `0xB5`. The branch
   adds mode `POST_TX = 3` and the EIP-7906 opcodes `TXTRACE 0xB6`, `TXDIFF 0xB7` and
   `EVENTDATACOPY 0xB8`, with the trailing-suffix rule, no `ATOMIC_BATCH` on or before a POST_TX
   frame, and `APPROVE` halting in POST_TX frames
8. constraint form: in the EIP, `frame.flags < 8` and mode in {0,1,2} are validity assertions; the
   branch has strict enums at decode time, so such a transaction is still never included. The
   branch adds `max_fee_per_blob_gas == 0` without blobs
9. unchanged: frame and flag semantics, approval rules, default code, expiry verifier, intrinsic
   constants (12000, 475, 2800, 6700, 100), receipt layout, `FRAMEPARAM`, `SIGPARAM`,
   `SIGDATACOPY`, `FRAMEDATALOAD` and `FRAMEDATACOPY`, gas pools, settlement formulas

## Mempool

EELS at this commit implements none of the EIP-8141 mempool rules (see `README.md`, Known gaps).
The validation prefix exists only as the rollback point for failing POST_TX frames
(`ValidationPrefixCheckpoint`, vm/frame_interpreter.py:158-191, :798-811). devnode traces the
frames run before a payer is set against the EIP's Validation Trace Rules and puts the result in
the receipt's `validationTrace` and in a refusal's `error.data`; it rejects nothing on that
account (`README.md`, The mempool rules).
