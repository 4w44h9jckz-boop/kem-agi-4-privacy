#!/usr/bin/env python3
"""
devnode: a local Ethereum JSON-RPC dev chain that runs the Ethereum
execution specification (EELS) `bogota` fork in-process, so it accepts
EIP-8141 frame transactions (type 0x06).

EELS is not copied here: it is installed by commit into a virtual
environment outside the repository (see `setup.sh`), and this file drives
the fork's own block-body application (`apply_body`), the way the EELS
`t8n` tool does.

Automine: every accepted `eth_sendRawTransaction` is executed at once in a
new block of its own. An invalid transaction is not mined; the JSON-RPC
error names the EELS exception class and message.

Run with the venv's interpreter, e.g.

    /root/deps/venv/bin/python chain/devnode.py --port 8545 \
        --fund 0xYourAddress=1000000000000000000000 \
        --alloc 0xFixedAddress=0x<runtime code>

Private keys never reach this process: funding takes addresses only.
`--alloc` (and env DEVNODE_ALLOC) puts runtime code at an address in
genesis with nonce 1, balance 0 and empty storage.

When env PQSAP_DEVNODE_LOGS names a file, every mined log is appended to
it as one JSON line, in the eth_getLogs format. Experiments that start the
node themselves and drop it before they return read their logs back from
there.
"""

from __future__ import annotations

import argparse
import inspect
import json
import os
import sys
import threading
import time
import traceback
from dataclasses import dataclass, field
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any, Callable, Dict, List, Optional, Tuple

from ethereum_rlp import rlp
from ethereum_types.bytes import Bytes, Bytes0, Bytes8, Bytes20, Bytes32
from ethereum_types.numeric import U64, U256, Uint

from ethereum.crypto.hash import Hash32, keccak256
from ethereum.exceptions import EthereumException
from ethereum.trace import OpException, OpStart, set_evm_trace
from ethereum.merkle_patricia_trie import EMPTY_TRIE_ROOT, Trie, root, trie_get, trie_set
from ethereum.state import EMPTY_CODE_HASH, Account, BlockDiff
from ethereum.state_mpt import State, apply_changes_to_state, set_account, store_code

import ethereum.forks.bogota.fork as F
import ethereum.forks.bogota.vm as V
import ethereum.forks.bogota.vm.frame_interpreter as FI
import ethereum.forks.bogota.vm.interpreter as VI
from ethereum.forks.bogota.vm.instructions import Ops
from ethereum.forks.bogota.vm.precompiled_contracts.mapping import PRE_COMPILED_CONTRACTS
from ethereum.forks.bogota.vm.eoa_delegation import is_valid_delegation
from ethereum.forks.bogota.block_access_lists import (
    BlockAccessListBuilder,
    hash_block_access_list,
)
from ethereum.forks.bogota.blocks import (
    Block,
    FrameTransactionReceipt,
    Header,
    Log,
    decode_receipt,
)
from ethereum.forks.bogota.bloom import logs_bloom
from ethereum.forks.bogota.exceptions import FrameTransactionExecutionError
from ethereum.forks.bogota.keyed_nonces import nonce_slot
from ethereum.forks.bogota.requests import compute_requests_hash
from ethereum.forks.bogota.state_tracker import (
    BlockState,
    TransactionState,
    extract_block_diff,
    get_account,
    get_code,
    increment_nonce,
    set_account_balance,
)
from ethereum.forks.bogota.transactions import (
    Access,
    AccessListTransaction,
    BlobTransaction,
    FeeMarketTransaction,
    LegacyTransaction,
    SetCodeTransaction,
    calculate_effective_gas_price,
    decode_transaction,
    encode_transaction,
    get_transaction_hash,
    recover_sender,
    validate_transaction,
)
from ethereum.forks.bogota.transactions import frame_transaction as FT
from ethereum.forks.bogota.utils.address import compute_contract_address
from ethereum.forks.bogota.vm.exceptions import Revert
from ethereum.forks.bogota.vm.gas import (
    MAX_BLOB_GAS_PER_BLOCK,
    GasCosts,
    allocate_evm_gas,
    calculate_blob_gas_price,
    calculate_excess_blob_gas,
    settle_transaction_gas,
)

EELS_REPO = "https://github.com/ethereum/execution-specs"
EELS_COMMIT = "21f50fe041fa33442998c977469505ce35aad77c"
CLIENT_VERSION = f"devnode/0.1/eels-bogota-{EELS_COMMIT[:7]}/python{sys.version_info[0]}.{sys.version_info[1]}"

# ---------------------------------------------------------------------------
# Predeploys
#
# Runtime code of every contract the bogota fork calls while processing a
# block or a frame transaction. All are installed with nonce 1 and no
# storage, as the EELS testing framework installs them
# (`pre_allocation_blockchain`). Sources, all in the EELS repository at
# commit 21f50fe041fa33442998c977469505ce35aad77c:
#   T = packages/testing/src/execution_testing/forks/forks/eips
# ---------------------------------------------------------------------------
PREDEPLOYS: List[Tuple[str, str, str]] = [
    (
        # EIP-4788 beacon roots; called (unchecked) at the start of every
        # block by fork.apply_body. Source: T/cancun/eip_4788.py
        "EIP-4788 beacon roots",
        "0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02",
        "3373fffffffffffffffffffffffffffffffffffffffe14604d57602036146024575f5ffd"
        "5b5f35801560495762001fff810690815414603c575f5ffd5b62001fff01545f5260205f"
        "f35b5f5ffd5b62001fff42064281555f359062001fff015500",
    ),
    (
        # EIP-2935 history storage; called (unchecked) at the start of every
        # block by fork.apply_body. Source: T/prague/contracts/history_contract.bin
        "EIP-2935 history storage",
        "0x0000F90827F1C53a10cb7A02335B175320002935",
        "3373fffffffffffffffffffffffffffffffffffffffe14604657602036036042575f3560"
        "0143038111604257611fff81430311604257611fff9006545f5260205ff35b5f5ffd5b5f"
        "35611fff60014303065500",
    ),
    (
        # EIP-7002 withdrawal requests; called (checked: the block is invalid
        # without code) at the end of every block by
        # fork.process_general_purpose_requests.
        # Source: T/prague/contracts/withdrawal_request.bin
        "EIP-7002 withdrawal requests",
        "0x00000961Ef480Eb55e80D19ad83579A64c007002",
        "3373fffffffffffffffffffffffffffffffffffffffe1460cb5760115f54807fffffffff"
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffff146101f457600182"
        "026001905f5b5f82111560685781019083028483029004916001019190604d565b909390"
        "049250505036603814608857366101f457346101f4575f5260205ff35b34106101f45760"
        "0154600101600155600354806003026004013381556001015f3581556001016020359055"
        "3360601b5f5260385f601437604c5fa0600101600355005b600354600254808203806010"
        "1160df575060105b5f5b8181146101835782810160030260040181604c02815460601b81"
        "52601401816001015481526020019060020154807fffffffffffffffffffffffffffffff"
        "ff00000000000000000000000000000000168252906010019060401c908160381c816007"
        "01538160301c81600601538160281c81600501538160201c81600401538160181c816003"
        "01538160101c81600201538160081c81600101535360010160e1565b9101809214610195"
        "57906002556101a0565b90505f6002555f6003555b5f54807fffffffffffffffffffffff"
        "ffffffffffffffffffffffffffffffffffffffffff14156101cd57505f5b600154600282"
        "8201116101e25750505f6101e8565b01600290035b5f555f600155604c025ff35b5f5ffd",
    ),
    (
        # EIP-7251 consolidation requests; checked system call, as above.
        # Source: T/prague/contracts/consolidation_request.bin
        "EIP-7251 consolidation requests",
        "0x0000BBdDc7CE488642fb579F8B00f3a590007251",
        "3373fffffffffffffffffffffffffffffffffffffffe1460d35760115f54807fffffffff"
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffff1461019a57600182"
        "026001905f5b5f82111560685781019083028483029004916001019190604d565b909390"
        "0492505050366060146088573661019a573461019a575f5260205ff35b341061019a5760"
        "0154600101600155600354806004026004013381556001015f3581556001016020358155"
        "60010160403590553360601b5f5260605f60143760745fa0600101600355005b60035460"
        "02548082038060021160e7575060025b5f5b818114610129578281016004026004018160"
        "7402815460601b8152601401816001015481526020018160020154815260200190600301"
        "54905260010160e9565b910180921461013b5790600255610146565b90505f6002555f60"
        "03555b5f54807fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
        "ffffff141561017357505f5b6001546001828201116101885750505f61018e565b016001"
        "90035b5f555f6001556074025ff35b5f5ffd",
    ),
    (
        # EIP-8282 builder deposit requests; checked system call (bogota
        # fork.py BUILDER_DEPOSIT_CONTRACT_ADDRESS).
        # Source: T/amsterdam/contracts/builder_deposit_request.bin
        "EIP-8282 builder deposit requests",
        "0x0000BFF46984E3725691FA540A8C7589300D8282",
        "3373fffffffffffffffffffffffffffffffffffffffe1461011c575f54807fffffffffff"
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffff146102705760015460"
        "088111605257506058565b60089003015b601190600182026001905f5b5f821115607f57"
        "810190830284830290049160010191906064565b90939004925050503660b814609f5736"
        "6102705734610270575f5260205ff35b8034106102705760383567ffffffffffffffff16"
        "80633b9aca001161027057633b9aca000290340310610270576001546001016001556003"
        "54806006026004015f358155600101602035815560010160403581556001016060358155"
        "600101608035815560010160a035905560b85f5f3760b85fa0600101600355005b600354"
        "60025480820380604011610131575060405b5f5b8181146101d757828101600602600401"
        "8160b8028154815260200181600101548152602001816002015480825260401c67ffffff"
        "ffffffffff16816010018160381c81600701538160301c81600601538160281c81600501"
        "538160201c81600401538160181c81600301538160101c81600201538160081c81600101"
        "535360200181600301548152602001816004015481526020019060050154905260010161"
        "0133565b91018092146101e957906002556101f4565b90505f6002555f6003555b366102"
        "42575f54600154817fffffffffffffffffffffffffffffffffffffffffffffffffffffff"
        "ffffffffff1461023057600882820111610238575b50505f610264565b01600890036102"
        "64565b7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
        "5b5f555f60015560b8025ff35b5f5ffd",
    ),
    (
        # EIP-8282 builder exit requests; checked system call (bogota fork.py
        # BUILDER_EXIT_CONTRACT_ADDRESS).
        # Source: T/amsterdam/contracts/builder_exit_request.bin
        "EIP-8282 builder exit requests",
        "0x000064D678505AD48F8CCB093BC65613800E8282",
        "3373fffffffffffffffffffffffffffffffffffffffe1460e1575f54807fffffffffffff"
        "ffffffffffffffffffffffffffffffffffffffffffffffffffff146101c6576001546002"
        "8111605157506057565b60029003015b601190600182026001905f5b5f821115607e5781"
        "0190830284830290049160010191906063565b909390049250505036603014609e573661"
        "01c657346101c6575f5260205ff35b34106101c657600154600101600155600354806003"
        "026004013381556001015f35815560010160203590553360601b5f5260305f6014376044"
        "5fa0600101600355005b6003546002548082038060101160f5575060105b5f5b81811461"
        "012d5782810160030260040181604402815460601b815260140181600101548152602001"
        "9060020154905260010160f7565b910180921461013f579060025561014a565b90505f60"
        "02555f6003555b36610198575f54600154817fffffffffffffffffffffffffffffffffff"
        "ffffffffffffffffffffffffffffff146101865760028282011161018e575b50505f6101"
        "ba565b01600290036101ba565b7fffffffffffffffffffffffffffffffffffffffffffff"
        "ffffffffffffffffffff5b5f555f6001556044025ff35b5f5ffd",
    ),
    (
        # EIP-8250 nonce manager: holds keyed nonce sequences in its storage;
        # reverts on every ordinary call (only the protocol writes it). Must
        # be in the state for keyed frame transactions (bogota
        # transactions/frame_transaction.py NONCE_MANAGER docstring).
        # Source: T/bogota/eip_8250.py NONCE_MANAGER_BYTECODE
        "EIP-8250 nonce manager",
        "0x8250968c12e01a19d6f667b9b2f3b3a4d0e51cb7",
        "60006000fd",
    ),
    (
        # EIP-8141 expiry verifier: reverts unless calldata is an 8-byte
        # big-endian timestamp >= block.timestamp.
        # Source: T/bogota/eip_8141.py EXPIRY_VERIFIER_BYTECODE, identical to
        # the runtime bytecode in EIP-8141 "Expiry Verifier Frame".
        "EIP-8141 expiry verifier",
        "0x81413f0cF12e9b6a49B1D0439E081c577D57FfFf",
        "60083614600a575f5ffd5b5f3560c01c4211601657005b5f5ffd",
    ),
    (
        # EIP-8272 recent root contract (VERIFY-frame target for recent
        # application roots). Source: T/bogota/eip_8272.py RECENT_ROOT_BYTECODE
        "EIP-8272 recent root",
        "0x8272d9679689ea2f307140cdf9002d27dc00ffff",
        "346100ba57366040146100c05736604836066100ba5780156100ba5761048081116100ba"
        "574b60005b602081013560c01c828110156100ba5780830361200011156100ba577f8f42"
        "481679c8e6fefa040974b3c905e0ce3f2e464ba93acdb074a41181617efc600052604882"
        "60203760686000207fbdc897da2177d260ff5f4be5d4b2aad43f89c3347a305b584fa5a2"
        "546d053daa60005290611fff1660c01b60405260486000205414156100ba576048018281"
        "1061002857005b60006000fd5b33600052602060006020376034600c20807f8f42481679"
        "c8e6fefa040974b3c905e0ce3f2e464ba93acdb074a41181617efc6040524b6068526060"
        "52602060206088376068604020817fbdc897da2177d260ff5f4be5d4b2aad43f89c3347a"
        "305b584fa5a2546d053daa60a852611fff4b1660d05260c852604860a8205500",
    ),
    (
        # EIP-7997 deterministic CREATE2 factory (Amsterdam, inherited by
        # bogota): not called by block processing, but allocated in genesis
        # by the EELS testing framework (pre_allocation) and used by
        # EIP-8141's "simple account deployment" example. Calldata:
        # salt (32 bytes) || initcode; returns the 20-byte address.
        # Source: T/amsterdam/eip_7997.py DETERMINISTIC_FACTORY_CONTRACT_BYTECODE
        "EIP-7997 deterministic factory",
        "0x4e59b44847b379578588920ca78fbf26c0b4956c",
        "7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0"
        "3601600081602082378035828234f58015156039578182fd"
        "5b8082525050506014600cf3",
    ),
]
# Not installed: the EIP-6110 deposit contract (T/prague/eip_6110.py). Block
# processing only scans receipts for its logs and never calls it.

# Addresses the fork itself uses; every one must be in the table above.
_FORK_ADDRESSES = {
    F.BEACON_ROOTS_ADDRESS,
    F.HISTORY_STORAGE_ADDRESS,
    F.WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS,
    F.CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS,
    F.BUILDER_DEPOSIT_CONTRACT_ADDRESS,
    F.BUILDER_EXIT_CONTRACT_ADDRESS,
    FT.NONCE_MANAGER,
    FT.EXPIRY_VERIFIER,
    FT.RECENT_ROOT_ADDRESS,
}

DEFAULT_GAS_LIMIT = 150_000_000
GENESIS_BASE_FEE = 1_000_000_000
DEFAULT_PRIORITY_FEE = 1_000_000_000
BLOCK_TIME = 12
ZERO_ADDRESS = Bytes20(b"\0" * 20)
ZERO_HASH = Hash32(b"\0" * 32)


# ---------------------------------------------------------------------------
# Hex helpers (Ethereum JSON-RPC encoding)
# ---------------------------------------------------------------------------
class RpcError(Exception):
    """A JSON-RPC error with code, message and optional data."""

    def __init__(self, code: int, message: str, data: Any = None) -> None:
        super().__init__(message)
        self.code = code
        self.message = message
        self.data = data


def qty(n: Any) -> str:
    """Encode an integer as a JSON-RPC quantity."""
    return hex(int(n))


def hexdata(b: Any) -> str:
    """Encode bytes as JSON-RPC data."""
    return "0x" + bytes(b).hex()


def parse_qty(v: Any, name: str = "quantity") -> int:
    """Parse a quantity given as a hex string (or a plain integer)."""
    if isinstance(v, bool):
        raise RpcError(-32602, f"invalid {name}: {v!r}")
    if isinstance(v, int):
        return v
    if isinstance(v, str):
        try:
            if v.startswith(("0x", "0X")):
                return int(v, 16) if len(v) > 2 else 0
            return int(v, 10)
        except ValueError:
            pass
    raise RpcError(-32602, f"invalid {name}: {v!r}")


def parse_data(v: Any, name: str = "data") -> bytes:
    """Parse hex data."""
    if not isinstance(v, str) or not v.startswith(("0x", "0X")):
        raise RpcError(-32602, f"invalid {name}: expected 0x-prefixed hex")
    s = v[2:]
    if len(s) % 2:
        s = "0" + s
    try:
        return bytes.fromhex(s)
    except ValueError:
        raise RpcError(-32602, f"invalid {name}: not hex") from None


def parse_address(v: Any, name: str = "address") -> Bytes20:
    """Parse a 20-byte address."""
    b = parse_data(v, name)
    if len(b) != 20:
        raise RpcError(-32602, f"invalid {name}: expected 20 bytes")
    return Bytes20(b)


def parse_hash(v: Any, name: str = "hash") -> Bytes32:
    """Parse a 32-byte hash."""
    b = parse_data(v, name)
    if len(b) != 32:
        raise RpcError(-32602, f"invalid {name}: expected 32 bytes")
    return Bytes32(b)


def exception_text(e: BaseException) -> str:
    """Render an EELS exception as `ClassName: message` (on one line)."""
    msg = " ".join(str(e).split())
    return f"{type(e).__name__}: {msg}" if msg else type(e).__name__


# ---------------------------------------------------------------------------
# Frame tracing: records which frame the frame loop ran, so a refusal can
# name the frame. The wrapper only observes; EELS semantics are unchanged.
# ---------------------------------------------------------------------------
_frame_trace: List[Dict[str, Any]] = []
_original_execute_frame = FI.execute_frame


def _recording_execute_frame(block_env, tx_env, frame, journal):  # type: ignore[no-untyped-def]
    index = int(tx_env.frame_context.current_frame_index)
    if tx_env.frame_context.payer is None:
        # A frame of the validation prefix: trace it against the mempool rules.
        tracer = _PrefixTracer(index, frame, tx_env)
        previous = set_evm_trace(tracer)
        try:
            outcome = _original_execute_frame(block_env, tx_env, frame, journal)
        finally:
            set_evm_trace(previous)
        _validation_trace.append(tracer.summary(outcome))
    else:
        outcome = _original_execute_frame(block_env, tx_env, frame, journal)
    entry: Dict[str, Any] = {
        "index": index,
        "mode": frame.mode.name,
        "status": outcome.receipt.status.name,
    }
    if frame.mode == FT.FrameMode.VERIFY and outcome.receipt.status == FT.FrameStatus.FAILURE:
        target = FT.resolve_frame_target(tx_env.frame_context.tx, frame)
        code_hash = get_account(tx_env.state, target).code_hash
        entry["defaultCode"] = code_hash == EMPTY_CODE_HASH
    _frame_trace.append(entry)
    return outcome


FI.execute_frame = _recording_execute_frame


# ---------------------------------------------------------------------------
# Validation trace: EELS implements no mempool, so devnode records what each
# frame of the validation prefix (the frames run before a payer is set) does,
# and flags what EIP-8141's Validation Trace Rules forbid there (the EIP text,
# Mempool). It rejects nothing; the receipt carries the record.
# ---------------------------------------------------------------------------
_validation_trace: List[Dict[str, Any]] = []

EXPIRY_VERIFIER = bytes.fromhex("81413f0cf12e9b6a49b1d0439e081c577d57ffff")
_BANNED = {
    Ops.GASPRICE, Ops.BLOCKHASH, Ops.COINBASE, Ops.TIMESTAMP, Ops.NUMBER, Ops.PREVRANDAO,
    Ops.GASLIMIT, Ops.BASEFEE, Ops.BLOBBASEFEE, Ops.SLOTNUM, Ops.GAS, Ops.CREATE, Ops.CREATE2,
    Ops.SELFDESTRUCT, Ops.BALANCE, Ops.SELFBALANCE, Ops.SSTORE,
}
_CALLS = {Ops.CALL, Ops.CALLCODE, Ops.DELEGATECALL, Ops.STATICCALL}
_EXTCODE = {Ops.EXTCODESIZE, Ops.EXTCODECOPY, Ops.EXTCODEHASH}


class _PrefixTracer:
    """Records one validation-prefix frame's opcodes and rule breaches."""

    def __init__(self, index: int, frame: Any, tx_env: Any) -> None:
        self.index = index
        self.mode = frame.mode.name
        self.sender = tx_env.frame_context.tx.sender
        # The first frame, in DEFAULT mode, is the deploy frame the rules except.
        self.deploy = index == 0 and frame.mode == FT.FrameMode.DEFAULT
        self.tx_env = tx_env
        self.ops: Dict[str, int] = {}
        self.violations: List[Dict[str, Any]] = []
        self.sloads: List[Dict[str, Any]] = []
        self.reverts: List[Dict[str, Any]] = []

    def _flag(self, rule: str, evm: Any, op: str, **detail: Any) -> None:
        if len(self.violations) < 50:
            self.violations.append({"rule": rule, "op": op, "codeAddress": hexdata(evm.code_address or b""),
                                    "pc": int(evm.pc), "depth": int(evm.depth), **detail})

    def _contract_ok(self, address: Any) -> Tuple[bool, str]:
        if address in PRE_COMPILED_CONTRACTS:
            return True, ""
        account = get_account(self.tx_env.state, address)
        if account.code_hash == EMPTY_CODE_HASH:
            return False, "not an existing contract or precompile"
        if is_valid_delegation(get_code(self.tx_env.state, account.code_hash)):
            return False, "an EIP-7702 delegation"
        return True, ""

    def __call__(self, evm: Any, event: Any) -> None:
        if isinstance(event, OpException):
            if len(self.reverts) < 8:
                self.reverts.append({"codeAddress": hexdata(evm.code_address or b""), "pc": int(evm.pc),
                                     "depth": int(evm.depth), "error": type(event.error).__name__})
            return
        if not isinstance(event, OpStart):
            return
        op = event.op
        self.ops[op.name] = self.ops.get(op.name, 0) + 1
        if op == Ops.SLOAD:
            key = hexdata(int(evm.stack[-1]).to_bytes(32, "big"))
            if len(self.sloads) < 50:
                self.sloads.append({"address": hexdata(evm.current_target), "slot": key})
            if evm.current_target != self.sender:
                self._flag("reads storage outside tx.sender", evm, op.name, address=hexdata(evm.current_target), slot=key)
        elif op in _CALLS or op in _EXTCODE:
            target = Bytes20(int(evm.stack[-2 if op in _CALLS else -1]).to_bytes(32, "big")[12:])
            ok, why = self._contract_ok(target)
            if not ok:
                self._flag(f"CALL* or EXTCODE* to {why}", evm, op.name, target=hexdata(target))
        if op in _BANNED:
            if op == Ops.GAS:
                pc = int(evm.pc) + 1
                if pc < len(evm.code) and evm.code[pc] in {o.value for o in _CALLS}:
                    return
            elif op == Ops.TIMESTAMP and evm.code_address == EXPIRY_VERIFIER:
                return
            elif op in (Ops.CREATE, Ops.CREATE2) and self.deploy:
                return
            elif op == Ops.SSTORE and self.deploy and evm.current_target == self.sender:
                return
            self._flag("banned opcode", evm, op.name)

    def summary(self, outcome: Any) -> Dict[str, Any]:
        receipt = outcome.receipt
        out: Dict[str, Any] = {
            "index": self.index,
            "mode": self.mode,
            "status": receipt.status.name,
            "executionGasUsed": int(receipt.gas_used.execution),
            "stateGasUsed": int(receipt.gas_used.state),
            "opcodes": dict(sorted(self.ops.items())),
            "sloads": self.sloads,
            "violations": self.violations,
        }
        if self.deploy:
            code_hash = get_account(self.tx_env.state, self.sender).code_hash
            out["deployInstalledCode"] = code_hash != EMPTY_CODE_HASH
        if receipt.status != FT.FrameStatus.SUCCESS and self.reverts:
            # Where the frame's calls ended in a revert or halt, innermost first.
            out["failedAt"] = self.reverts
        return out


def validation_trace_json(frames: List[Dict[str, Any]]) -> Dict[str, Any]:
    """The validation prefix's record: its frames and whether any rule was broken."""
    return {
        "frames": frames,
        "violations": sum(len(f["violations"]) for f in frames)
        + sum(1 for f in frames if f["status"] != "SUCCESS")
        + sum(1 for f in frames if f.get("deployInstalledCode") is False),
        "rules": "EIP-8141 Mempool, Validation Trace Rules: banned opcodes (GAS only right before a CALL*), "
        "SLOAD only of tx.sender, CALL* and EXTCODE* only to existing contracts or precompiles and not to "
        "EIP-7702 delegations, SSTORE, CREATE and CREATE2 only in a first deploy frame, which must install code "
        "at tx.sender; a prefix frame that fails counts as a violation",
    }


def unlimited_contract_size() -> None:
    """Lift the code size limits (MAX_CODE_SIZE and MAX_INIT_CODE_SIZE)."""
    big = 2**64
    VI.MAX_CODE_SIZE = big
    VI.MAX_INIT_CODE_SIZE = big


# ---------------------------------------------------------------------------
# JSON views of EELS objects (shared with frametool.py)
# ---------------------------------------------------------------------------
def address_or_null(to: Any) -> Optional[str]:
    """Render a `to` field: null for an empty (creation) target."""
    if isinstance(to, Bytes0) or len(to) == 0:
        return None
    return hexdata(to)


def access_list_json(access_list: Any) -> List[Dict[str, Any]]:
    """Render an EIP-2930 access list."""
    return [
        {"address": hexdata(a.account), "storageKeys": [hexdata(k) for k in a.slots]}
        for a in access_list
    ]


def frame_flag_names(flags: Any) -> List[str]:
    """Names of the set frame flag bits."""
    return [f.name for f in FT.FrameFlag if f in flags and f.name]


def frame_tx_json(tx: FT.FrameTransaction) -> Dict[str, Any]:
    """Render every field of a frame transaction, in payload order."""
    return {
        "type": "0x6",
        "chainId": qty(tx.chain_id),
        "nonceKeys": [qty(k) for k in tx.nonce_keys],
        "nonce": qty(tx.nonce_seq),
        "sender": hexdata(tx.sender),
        "frames": [
            {
                "mode": qty(fr.mode),
                "modeName": fr.mode.name,
                "flags": qty(fr.flags),
                "flagNames": frame_flag_names(fr.flags),
                "target": address_or_null(fr.to),
                "resolvedTarget": hexdata(FT.resolve_frame_target(tx, fr)),
                "gasLimits": [qty(fr.gas_limits.execution), qty(fr.gas_limits.state)],
                "value": qty(fr.value),
                "data": hexdata(fr.data),
            }
            for fr in tx.frames
        ],
        "signatures": [
            {
                "scheme": qty(sig.scheme),
                "schemeName": sig.scheme.name,
                "signer": hexdata(sig.signer),
                "msg": hexdata(sig.message),
                "signature": hexdata(sig.signature),
            }
            for sig in tx.signatures
        ],
        "fees": {
            "maxPriorityFeePerGas": qty(tx.fees.max_priority_fee_per_gas),
            "maxFeePerGas": qty(tx.fees.max_fee_per_gas),
            "maxFeePerBlobGas": qty(tx.fees.max_fee_per_blob_gas),
        },
        "maxPriorityFeePerGas": qty(tx.fees.max_priority_fee_per_gas),
        "maxFeePerGas": qty(tx.fees.max_fee_per_gas),
        "maxFeePerBlobGas": qty(tx.fees.max_fee_per_blob_gas),
        "blobVersionedHashes": [hexdata(h) for h in tx.blob_versioned_hashes],
    }


def tx_fields_json(tx: Any) -> Dict[str, Any]:
    """Render the signed fields of any bogota transaction."""
    if isinstance(tx, FT.FrameTransaction):
        out = frame_tx_json(tx)
        out["from"] = hexdata(tx.sender)
        out["to"] = None
        out["value"] = "0x0"
        out["input"] = "0x"
        return out
    out: Dict[str, Any] = {
        "nonce": qty(tx.nonce),
        "gas": qty(tx.gas),
        "to": address_or_null(tx.to),
        "value": qty(tx.value),
        "input": hexdata(tx.data),
        "r": qty(tx.r),
        "s": qty(tx.s),
    }
    if isinstance(tx, LegacyTransaction):
        out["type"] = "0x0"
        out["gasPrice"] = qty(tx.gas_price)
        out["v"] = qty(tx.v)
        if tx.v not in (27, 28):
            out["chainId"] = qty((int(tx.v) - 35) >> 1)
        return out
    out["chainId"] = qty(tx.chain_id)
    out["accessList"] = access_list_json(tx.access_list)
    out["yParity"] = qty(tx.y_parity)
    out["v"] = qty(tx.y_parity)
    if isinstance(tx, AccessListTransaction):
        out["type"] = "0x1"
        out["gasPrice"] = qty(tx.gas_price)
        return out
    out["maxPriorityFeePerGas"] = qty(tx.max_priority_fee_per_gas)
    out["maxFeePerGas"] = qty(tx.max_fee_per_gas)
    if isinstance(tx, FeeMarketTransaction):
        out["type"] = "0x2"
    elif isinstance(tx, BlobTransaction):
        out["type"] = "0x3"
        out["maxFeePerBlobGas"] = qty(tx.max_fee_per_blob_gas)
        out["blobVersionedHashes"] = [hexdata(h) for h in tx.blob_versioned_hashes]
    elif isinstance(tx, SetCodeTransaction):
        out["type"] = "0x4"
        out["authorizationList"] = [
            {
                "chainId": qty(a.chain_id),
                "address": hexdata(a.address),
                "nonce": qty(a.nonce),
                "yParity": qty(a.y_parity),
                "r": qty(a.r),
                "s": qty(a.s),
            }
            for a in tx.authorizations
        ]
    return out


def tx_type(tx: Any) -> int:
    """The EIP-2718 type number of a transaction."""
    if isinstance(tx, LegacyTransaction):
        return 0
    if isinstance(tx, AccessListTransaction):
        return 1
    if isinstance(tx, FeeMarketTransaction):
        return 2
    if isinstance(tx, BlobTransaction):
        return 3
    if isinstance(tx, SetCodeTransaction):
        return 4
    if isinstance(tx, FT.FrameTransaction):
        return 6
    raise TypeError(type(tx))


# ---------------------------------------------------------------------------
# Chain records
# ---------------------------------------------------------------------------
@dataclass
class TxRecord:
    """A mined transaction and everything its receipt needs."""

    tx: Any
    raw: bytes
    hash: bytes
    sender: Bytes20
    index: int
    effective_gas_price: int
    gas_used: int
    cumulative_gas_used: int
    receipt: Any  # Receipt | FrameTransactionReceipt
    contract_address: Optional[Bytes20]
    logs: List[Tuple[Log, int]]  # (log, logIndex within block)
    validation_trace: Optional[Dict[str, Any]] = None


@dataclass
class BlockRecord:
    """A block header plus the indexes the RPC needs."""

    header: Header
    hash: bytes
    txs: List[TxRecord]
    size: int
    undo: Optional["Undo"] = None


@dataclass
class Undo:
    """Pre-block values of everything a block changed (for revert and history)."""

    accounts: Dict[Bytes20, Optional[Account]] = field(default_factory=dict)
    storage: Dict[Bytes20, Dict[Bytes32, U256]] = field(default_factory=dict)
    cleared: Dict[Bytes20, Dict[Bytes32, U256]] = field(default_factory=dict)


class StateAt:
    """
    Read-only view of the state after block `number`, implementing EELS's
    `PreState` protocol, built from the live state and the undo records of
    the later blocks.
    """

    def __init__(self, chain: "DevChain", number: int) -> None:
        self.chain = chain
        self.later = [b.undo for b in chain.blocks[number + 1 :] if b.undo is not None]

    def get_account_optional(self, address: Bytes20) -> Optional[Account]:
        for undo in self.later:
            if address in undo.accounts:
                return undo.accounts[address]
        return self.chain.state.get_account_optional(address)

    def get_storage(self, address: Bytes20, key: Bytes32) -> U256:
        for undo in self.later:
            if address in undo.cleared:
                return undo.cleared[address].get(key, U256(0))
            slots = undo.storage.get(address)
            if slots is not None and key in slots:
                return slots[key]
        return self.chain.state.get_storage(address, key)

    def get_code(self, code_hash: Hash32) -> Bytes:
        return self.chain.state.get_code(code_hash)

    def compute_state_root(self, block_diff: BlockDiff) -> Bytes32:
        raise NotImplementedError("historical views are read-only")


@dataclass
class SimResult:
    """Outcome of a simulated call."""

    error: Optional[EthereumException]
    output: bytes
    gas_used_before_refund: int
    gas_used: int


# ---------------------------------------------------------------------------
# The chain
# ---------------------------------------------------------------------------
def log_json(block: BlockRecord, t: TxRecord, lg: Log, index: int) -> Dict[str, Any]:
    """One log in the eth_getLogs format."""
    return {
        "address": hexdata(lg.address),
        "topics": [hexdata(x) for x in lg.topics],
        "data": hexdata(lg.data),
        "blockNumber": qty(block.header.number),
        "blockHash": hexdata(block.hash),
        "blockTimestamp": qty(block.header.timestamp),
        "transactionHash": hexdata(t.hash),
        "transactionIndex": qty(t.index),
        "logIndex": qty(index),
        "removed": False,
    }


def tap_logs(block: BlockRecord) -> None:
    """Append the block's logs to the file env PQSAP_DEVNODE_LOGS names, if any."""
    path = os.environ.get("PQSAP_DEVNODE_LOGS")
    if not path:
        return
    lines = [json.dumps(log_json(block, t, lg, i)) + "\n" for t in block.txs for lg, i in t.logs]
    if lines:
        with open(path, "a") as f:
            f.writelines(lines)


class DevChain:
    """An automining chain on the EELS bogota fork."""

    def __init__(
        self,
        chain_id: int,
        funds: Dict[Bytes20, int],
        gas_limit: int = DEFAULT_GAS_LIMIT,
        allocs: Optional[Dict[Bytes20, bytes]] = None,
        genesis_timestamp: Optional[int] = None,
        coinbase: Bytes20 = ZERO_ADDRESS,
        priority_fee: int = DEFAULT_PRIORITY_FEE,
        log: Callable[[str], None] = lambda s: None,
    ) -> None:
        self.chain_id = chain_id
        self.gas_limit = gas_limit
        self.coinbase = coinbase
        self.priority_fee = priority_fee
        self.log = log
        self.state = State()
        self.storage_root_cache: Dict[Bytes20, Bytes32] = {}
        self.blocks: List[BlockRecord] = []
        self.by_hash: Dict[bytes, int] = {}
        self.tx_index: Dict[bytes, Tuple[int, int]] = {}
        self.time_offset = 0  # pending evm_increaseTime seconds
        self.next_timestamp: Optional[int] = None
        self.snapshots: Dict[int, Tuple[int, int, Optional[int]]] = {}
        self.next_snapshot_id = 1

        predeploy_addresses = set()
        for _name, addr_hex, code_hex in PREDEPLOYS:
            addr = Bytes20(bytes.fromhex(addr_hex[2:]))
            predeploy_addresses.add(addr)
            code_hash = store_code(self.state, Bytes(bytes.fromhex(code_hex)))
            set_account(self.state, addr, Account(nonce=Uint(1), balance=U256(0), code_hash=code_hash))
        assert _FORK_ADDRESSES <= predeploy_addresses, "predeploy table out of sync with the fork"

        # --alloc: runtime code at a fixed address (nonce 1, balance 0,
        # empty storage), e.g. a contract factory. Funding may add balance.
        for addr, code in (allocs or {}).items():
            if addr in predeploy_addresses:
                raise ValueError(f"--alloc {hexdata(addr)}: address is a predeploy")
            code_hash = store_code(self.state, Bytes(code))
            set_account(self.state, addr, Account(nonce=Uint(1), balance=U256(0), code_hash=code_hash))

        for addr, wei in funds.items():
            prev = self.state.get_account_optional(addr)
            nonce = prev.nonce if prev else Uint(0)
            code_hash = prev.code_hash if prev else EMPTY_CODE_HASH
            balance = (int(prev.balance) if prev else 0) + wei
            set_account(self.state, addr, Account(nonce=nonce, balance=U256(balance), code_hash=code_hash))

        ts = int(time.time()) if genesis_timestamp is None else genesis_timestamp
        header = Header(
            parent_hash=ZERO_HASH,
            ommers_hash=F.EMPTY_OMMER_HASH,
            coinbase=coinbase,
            state_root=self._state_root(set(self.state._storage_tries)),
            transactions_root=EMPTY_TRIE_ROOT,
            receipt_root=EMPTY_TRIE_ROOT,
            bloom=logs_bloom(()),
            difficulty=Uint(0),
            number=Uint(0),
            gas_limit=Uint(gas_limit),
            gas_used=Uint(0),
            timestamp=U256(ts),
            extra_data=Bytes(b""),
            prev_randao=Bytes32(b"\0" * 32),
            nonce=Bytes8(b"\0" * 8),
            base_fee_per_gas=Uint(GENESIS_BASE_FEE),
            withdrawals_root=EMPTY_TRIE_ROOT,
            blob_gas_used=U64(0),
            excess_blob_gas=U64(0),
            parent_beacon_block_root=ZERO_HASH,
            requests_hash=compute_requests_hash([]),
            block_access_list_hash=hash_block_access_list([]),
            slot_number=U64(0),
        )
        self._append_block(header, [], ())

    # -- state roots --------------------------------------------------------
    def _state_root(self, dirty: set) -> Bytes32:
        for addr in dirty:
            self.storage_root_cache.pop(addr, None)

        def storage_root(addr: Bytes20) -> Bytes32:
            cached = self.storage_root_cache.get(addr)
            if cached is None:
                trie = self.state._storage_tries.get(addr)
                cached = root(trie) if trie is not None else EMPTY_TRIE_ROOT
                self.storage_root_cache[addr] = cached
            return cached

        return root(self.state._main_trie, get_storage_root=storage_root)

    # -- block bookkeeping ---------------------------------------------------
    @property
    def head(self) -> BlockRecord:
        return self.blocks[-1]

    def _append_block(self, header: Header, txs: List[TxRecord], raw_txs: Tuple[Any, ...], undo: Optional[Undo] = None) -> BlockRecord:
        block_hash = keccak256(rlp.encode(header))
        size = len(rlp.encode(Block(header=header, transactions=raw_txs, ommers=(), withdrawals=())))
        record = BlockRecord(header=header, hash=bytes(block_hash), txs=txs, size=size, undo=undo)
        self.blocks.append(record)
        self.by_hash[record.hash] = int(header.number)
        for t in txs:
            self.tx_index[t.hash] = (int(header.number), t.index)
        return record

    def recent_hashes(self) -> List[Hash32]:
        """Up to 256 most recent block hashes, oldest first, ending with the head."""
        return [Hash32(b.hash) for b in self.blocks[-256:]]

    def next_base_fee(self) -> int:
        h = self.head.header
        return int(F.calculate_base_fee_per_gas(Uint(self.gas_limit), h.gas_limit, h.gas_used, h.base_fee_per_gas))

    def pending_timestamp(self) -> int:
        if self.next_timestamp is not None:
            return self.next_timestamp
        return int(self.head.header.timestamp) + BLOCK_TIME + self.time_offset

    def block_env(self, pre_state: Any, number: int, timestamp: int, base_fee: int, parent: Header) -> V.BlockEnvironment:
        return V.BlockEnvironment(
            chain_id=U64(self.chain_id),
            state=BlockState(pre_state=pre_state),
            block_gas_limit=Uint(self.gas_limit),
            block_hashes=[Hash32(b.hash) for b in self.blocks[max(0, number - 256) : number]],
            coinbase=self.coinbase,
            number=Uint(number),
            base_fee_per_gas=Uint(base_fee),
            time=U256(timestamp),
            prev_randao=Bytes32(keccak256(Uint(number).to_be_bytes32())),
            excess_blob_gas=calculate_excess_blob_gas(parent),
            parent_beacon_block_root=ZERO_HASH,
            block_access_list_builder=BlockAccessListBuilder(),
            slot_number=U64(number),
        )

    # -- mining --------------------------------------------------------------
    def mine(self, raw_txs: List[bytes], timestamp: Optional[int] = None) -> BlockRecord:
        """
        Execute `raw_txs` in a new block on top of the head and commit it.

        Raises the EELS exception (and leaves the chain unchanged) when a
        transaction is invalid.
        """
        started = time.monotonic()
        parent = self.head.header
        number = int(parent.number) + 1
        if timestamp is None:
            timestamp = self.pending_timestamp()
        if timestamp <= int(parent.timestamp):
            raise RpcError(-32602, f"timestamp {timestamp} is not after the parent's {int(parent.timestamp)}")
        base_fee = self.next_base_fee()

        decoded = [decode_transaction(Bytes(raw)) for raw in raw_txs]
        env = self.block_env(self.state, number, timestamp, base_fee, parent)
        _frame_trace.clear()
        _validation_trace.clear()
        output = F.apply_body(env, tuple(Bytes(r) for r in raw_txs), ())

        # The body is valid, so every signature recovers; read the senders'
        # nonces from the pre-block state (not yet changed).
        senders_nonces = []
        for tx in decoded:
            if isinstance(tx, FT.FrameTransaction):
                senders_nonces.append((tx.sender, None))
            else:
                sender = recover_sender(tx)
                acct = self.state.get_account_optional(sender)
                senders_nonces.append((sender, acct.nonce if acct else Uint(0)))

        diff = extract_block_diff(env.state)
        undo = self._record_undo(diff)
        apply_changes_to_state(self.state, diff)
        state_root = self._state_root(set(diff.storage_changes) | set(diff.storage_clears))

        header = Header(
            parent_hash=Hash32(self.head.hash),
            ommers_hash=F.EMPTY_OMMER_HASH,
            coinbase=self.coinbase,
            state_root=state_root,
            transactions_root=root(output.transactions_trie),
            receipt_root=root(output.receipts_trie),
            bloom=logs_bloom(output.block_logs),
            difficulty=Uint(0),
            number=Uint(number),
            gas_limit=Uint(self.gas_limit),
            gas_used=Uint(max(output.block_gas_used, output.block_state_gas_used)),
            timestamp=U256(timestamp),
            extra_data=Bytes(b""),
            prev_randao=env.prev_randao,
            nonce=Bytes8(b"\0" * 8),
            base_fee_per_gas=Uint(base_fee),
            withdrawals_root=root(output.withdrawals_trie),
            blob_gas_used=output.blob_gas_used,
            excess_blob_gas=env.excess_blob_gas,
            parent_beacon_block_root=env.parent_beacon_block_root,
            requests_hash=compute_requests_hash(output.requests),
            block_access_list_hash=hash_block_access_list(output.block_access_list),
            slot_number=U64(number),
        )
        try:
            F.validate_header(parent, header)
        except Exception:
            self._apply_undo(undo, set(diff.storage_changes) | set(diff.storage_clears))
            raise

        records: List[TxRecord] = []
        log_index = 0
        previous_cumulative = 0
        for i, tx in enumerate(decoded):
            encoded_receipt = trie_get(output.receipts_trie, rlp.encode(Uint(i)))
            receipt = decode_receipt(encoded_receipt)
            if isinstance(receipt, FrameTransactionReceipt):
                tx_logs = [lg for fr in receipt.frame_receipts for lg in fr.logs]
            else:
                tx_logs = list(receipt.logs)
            cumulative = int(receipt.cumulative_gas_used)
            sender, nonce = senders_nonces[i]
            contract = None
            if not isinstance(tx, FT.FrameTransaction) and isinstance(tx.to, Bytes0):
                contract = compute_contract_address(sender, nonce)
            raw = raw_txs[i]
            records.append(
                TxRecord(
                    tx=tx,
                    raw=raw,
                    hash=bytes(get_transaction_hash(encode_transaction(tx))),
                    sender=sender,
                    index=i,
                    effective_gas_price=int(calculate_effective_gas_price(tx, Uint(base_fee))),
                    gas_used=cumulative - previous_cumulative,
                    cumulative_gas_used=cumulative,
                    receipt=receipt,
                    contract_address=contract,
                    logs=[(lg, log_index + k) for k, lg in enumerate(tx_logs)],
                    validation_trace=validation_trace_json(list(_validation_trace))
                    if isinstance(tx, FT.FrameTransaction) else None,
                )
            )
            log_index += len(tx_logs)
            previous_cumulative = cumulative

        block = self._append_block(header, records, tuple(encode_transaction(t) for t in decoded), undo)
        tap_logs(block)
        self.time_offset = 0
        self.next_timestamp = None
        elapsed = time.monotonic() - started
        if records:
            for t in records:
                self.log(
                    f"block {number} tx {hexdata(t.hash)} type {tx_type(t.tx)} "
                    f"gas {t.gas_used} status {receipt_status(t)} "
                    f"(block exec {int(output.block_gas_used)} state {int(output.block_state_gas_used)}) "
                    f"{elapsed:.2f}s"
                )
        else:
            self.log(f"block {number} empty {elapsed:.2f}s")
        return block

    def _record_undo(self, diff: BlockDiff) -> Undo:
        undo = Undo()
        for addr in diff.account_changes:
            undo.accounts[addr] = self.state.get_account_optional(addr)
        for addr in diff.storage_clears:
            trie = self.state._storage_tries.get(addr)
            undo.cleared[addr] = dict(trie._data) if trie is not None else {}
        for addr, slots in diff.storage_changes.items():
            undo.storage[addr] = {k: self.state.get_storage(addr, k) for k in slots}
        return undo

    def _apply_undo(self, undo: Undo, dirty: set) -> None:
        for addr, account in undo.accounts.items():
            set_account(self.state, addr, account)
        for addr, data in undo.cleared.items():
            if data:
                trie: Trie = Trie(secured=True, default=U256(0))
                for k, v in data.items():
                    trie_set(trie, k, v)
                self.state._storage_tries[addr] = trie
            else:
                self.state._storage_tries.pop(addr, None)
        for addr, slots in undo.storage.items():
            if addr in undo.cleared:
                continue
            trie = self.state._storage_tries.get(addr)
            if trie is None:
                trie = Trie(secured=True, default=U256(0))
                self.state._storage_tries[addr] = trie
            for k, v in slots.items():
                trie_set(trie, k, v)
            if not trie._data:
                del self.state._storage_tries[addr]
        for addr in dirty | set(undo.storage) | set(undo.cleared):
            self.storage_root_cache.pop(addr, None)

    def revert_to(self, number: int) -> None:
        """Drop every block after `number`, restoring the state."""
        while int(self.head.header.number) > number:
            block = self.blocks.pop()
            assert block.undo is not None
            self._apply_undo(block.undo, set())
            self.by_hash.pop(block.hash, None)
            for t in block.txs:
                self.tx_index.pop(t.hash, None)

    # -- state access --------------------------------------------------------
    def state_at(self, number: int) -> Any:
        if number >= int(self.head.header.number):
            return self.state
        return StateAt(self, number)

    # -- simulation (eth_call / eth_estimateGas) ------------------------------
    def simulate(self, call: Dict[str, Any], gas: int, number: Optional[int]) -> SimResult:
        """
        Run a call against the state after block `number` (None: head) in
        the context of the block after it, without committing anything.
        Mirrors fork.process_transaction minus the signature, nonce and
        (for unpriced calls) balance checks.
        """
        base_number = int(self.head.header.number) if number is None else number
        parent = self.blocks[base_number].header
        pre_state = self.state_at(base_number)

        sender = parse_address(call["from"], "from") if call.get("from") else ZERO_ADDRESS
        to_field = call.get("to")
        to: Any = parse_address(to_field, "to") if to_field else Bytes0(b"")
        value = parse_qty(call.get("value", "0x0"), "value")
        data_field = call.get("input", call.get("data"))
        data = parse_data(data_field, "input") if data_field else b""
        access_list = tuple(
            Access(
                account=parse_address(a["address"]),
                slots=tuple(parse_hash(k, "storageKey") for k in a.get("storageKeys", [])),
            )
            for a in call.get("accessList", []) or []
        )

        priced = any(call.get(k) not in (None, "0x0", 0) for k in ("gasPrice", "maxFeePerGas", "maxPriorityFeePerGas"))
        next_base_fee = int(F.calculate_base_fee_per_gas(Uint(self.gas_limit), parent.gas_limit, parent.gas_used, parent.base_fee_per_gas))
        # As geth does for unpriced calls, run them with a zero base fee.
        base_fee = next_base_fee if priced else 0
        if "gasPrice" in call and call["gasPrice"] is not None:
            max_fee = max_prio = parse_qty(call["gasPrice"], "gasPrice")
        else:
            max_fee = parse_qty(call.get("maxFeePerGas") or "0x0", "maxFeePerGas")
            max_prio = parse_qty(call.get("maxPriorityFeePerGas") or "0x0", "maxPriorityFeePerGas")
            if priced and max_fee == 0:
                max_fee = base_fee + max_prio
        timestamp = int(parent.timestamp) + BLOCK_TIME + (self.time_offset if number is None else 0)
        if number is None and self.next_timestamp is not None:
            timestamp = self.next_timestamp
        env = self.block_env(pre_state, base_number + 1, timestamp, base_fee, parent)
        tx_state = TransactionState(parent=env.state)
        sender_account = get_account(tx_state, sender)

        tx = FeeMarketTransaction(
            chain_id=U64(self.chain_id),
            nonce=U256(sender_account.nonce),
            max_priority_fee_per_gas=Uint(max_prio),
            max_fee_per_gas=Uint(max_fee),
            gas=Uint(gas),
            to=to,
            value=U256(value),
            data=Bytes(data),
            access_list=access_list,
            y_parity=U256(0),
            r=U256(0),
            s=U256(0),
        )
        intrinsic = validate_transaction(tx, sender)
        effective_gas_price = int(calculate_effective_gas_price(tx, Uint(base_fee))) if priced else 0
        fee = gas * effective_gas_price
        if int(sender_account.balance) < fee + value:
            raise RpcError(
                -32000,
                f"insufficient funds for gas * price + value: balance {int(sender_account.balance)}, "
                f"tx cost {fee + value}",
            )
        allocation = allocate_evm_gas(Uint(gas), intrinsic)
        if isinstance(to, Bytes0):
            is_create = True
            recipient = compute_contract_address(sender, sender_account.nonce)
        else:
            is_create = False
            recipient = to
        paid = {sender}
        if is_create or value > 0:
            paid.add(recipient)
        tx_env = V.TransactionEnvironment(
            origin=sender,
            gas_limit=Uint(gas),
            effective_gas_price=Uint(effective_gas_price),
            execution_gas_grant=allocation.execution_gas,
            state_gas_reservoir=allocation.state_gas_reservoir,
            calldata_floor=intrinsic.calldata_floor,
            access_list_addresses={a.account for a in access_list},
            access_list_storage_keys={(a.account, k) for a in access_list for k in a.slots},
            accounts_with_paid_writes=paid,
            state=tx_state,
            blob_versioned_hashes=(),
            authorizations=(),
            index_in_block=Uint(0),
            tx_hash=None,
            top_level_context=V.TopLevelContext(recipient=recipient, is_create=is_create, data=Bytes(data), value=U256(value)),
            frame_context=None,
        )
        increment_nonce(tx_state, sender)
        if fee:
            set_account_balance(tx_state, sender, U256(int(sender_account.balance) - fee))
        out = VI.process_top_level(env, tx_env)
        settlement = settle_transaction_gas(
            Uint(gas), intrinsic.calldata_floor, out.gas_left, out.state_gas_left, out.refund_counter, out.state_gas_used
        )
        before_refund = gas - int(out.gas_left) - int(out.state_gas_left)
        return SimResult(error=out.error, output=bytes(out.return_data), gas_used_before_refund=before_refund, gas_used=int(settlement.gas_used))

    def call_gas_cap(self, call: Dict[str, Any]) -> int:
        cap = min(self.gas_limit, int(GasCosts.TX_MAX_TOTAL_GAS_LIMIT))
        if call.get("gas") is not None:
            cap = min(cap, parse_qty(call["gas"], "gas"))
        return cap


def receipt_status(t: TxRecord) -> int:
    """Transaction-level status; derived for frame transactions."""
    r = t.receipt
    if isinstance(r, FrameTransactionReceipt):
        ok = all(fr.status != FT.FrameStatus.FAILURE for fr in r.frame_receipts)
        return 1 if ok else 0
    return 1 if r.succeeded else 0


def revert_error(output: bytes) -> RpcError:
    """A geth-style `execution reverted` error carrying the revert data."""
    message = "execution reverted"
    if len(output) >= 68 and output[:4] == bytes.fromhex("08c379a0"):
        try:
            length = int.from_bytes(output[36:68], "big")
            reason = output[68 : 68 + length].decode("utf-8")
            message += f": {reason}"
        except (UnicodeDecodeError, ValueError):
            pass
    return RpcError(3, message, hexdata(output))


# ---------------------------------------------------------------------------
# JSON-RPC
# ---------------------------------------------------------------------------
class Rpc:
    """JSON-RPC method implementations over a DevChain."""

    def __init__(self, chain: DevChain) -> None:
        self.chain = chain
        self.lock = threading.RLock()
        # rpc_eth__chainId implements eth_chainId, and so on.
        self.methods: Dict[str, Callable[..., Any]] = {
            name[4:].replace("__", "_", 1): getattr(self, name) for name in dir(self) if name.startswith("rpc_")
        }

    # -- dispatch -------------------------------------------------------------
    def handle(self, request: Any) -> Optional[Dict[str, Any]]:
        if not isinstance(request, dict) or request.get("jsonrpc") != "2.0" or "method" not in request:
            return {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "invalid request"}}
        req_id = request.get("id")
        method = request["method"]
        params = request.get("params", [])
        if params is None:
            params = []
        if not isinstance(params, list):
            params = [params]
        fn = self.methods.get(method)
        try:
            if fn is None:
                raise RpcError(-32601, f"the method {method} does not exist/is not available")
            try:
                inspect.signature(fn).bind(*params)
            except TypeError as e:
                raise RpcError(-32602, f"invalid params: {e}") from None
            with self.lock:
                result = fn(*params)
            response: Dict[str, Any] = {"jsonrpc": "2.0", "id": req_id, "result": result}
        except RpcError as e:
            err: Dict[str, Any] = {"code": e.code, "message": e.message}
            if e.data is not None:
                err["data"] = e.data
            response = {"jsonrpc": "2.0", "id": req_id, "error": err}
        except Exception as e:  # pragma: no cover - surfaced to the client
            traceback.print_exc(file=sys.stderr)
            response = {"jsonrpc": "2.0", "id": req_id, "error": {"code": -32603, "message": f"internal error: {exception_text(e)}"}}
        if "id" not in request:
            return None
        return response

    # -- block tags -------------------------------------------------------------
    def resolve_number(self, tag: Any, allow_pending: bool = True) -> Optional[int]:
        """Resolve a block tag to a number; None means the pending block."""
        head = int(self.chain.head.header.number)
        if tag is None:
            return head
        if isinstance(tag, dict):
            if "blockHash" in tag:
                h = bytes(parse_hash(tag["blockHash"], "blockHash"))
                if h not in self.chain.by_hash:
                    raise RpcError(-32000, "header not found")
                return self.chain.by_hash[h]
            if "blockNumber" in tag:
                return self.resolve_number(tag["blockNumber"], allow_pending)
            raise RpcError(-32602, "invalid block specifier")
        if tag in ("latest", "safe", "finalized"):
            return head
        if tag == "earliest":
            return 0
        if tag == "pending":
            return None if allow_pending else head
        n = parse_qty(tag, "block number")
        if n > head:
            raise RpcError(-32000, f"block {n} not found (head is {head})")
        return n

    def state_number(self, tag: Any) -> int:
        n = self.resolve_number(tag)
        return int(self.chain.head.header.number) if n is None else n

    # -- web3 / net / eth basics ---------------------------------------------
    def rpc_web3__clientVersion(self) -> str:
        return CLIENT_VERSION

    def rpc_web3__sha3(self, data: str) -> str:
        return hexdata(keccak256(parse_data(data)))

    def rpc_net__version(self) -> str:
        return str(self.chain.chain_id)

    def rpc_net__listening(self) -> bool:
        return True

    def rpc_net__peerCount(self) -> str:
        return "0x0"

    def rpc_eth__chainId(self) -> str:
        return qty(self.chain.chain_id)

    def rpc_eth__syncing(self) -> bool:
        return False

    def rpc_eth__mining(self) -> bool:
        return False

    def rpc_eth__coinbase(self) -> str:
        return hexdata(self.chain.coinbase)

    def rpc_eth__accounts(self) -> List[str]:
        return []

    def rpc_eth__blockNumber(self) -> str:
        return qty(self.chain.head.header.number)

    def rpc_eth__gasPrice(self) -> str:
        return qty(self.chain.next_base_fee() + self.chain.priority_fee)

    def rpc_eth__maxPriorityFeePerGas(self) -> str:
        return qty(self.chain.priority_fee)

    def rpc_eth__blobBaseFee(self) -> str:
        h = self.chain.head.header
        return qty(calculate_blob_gas_price(calculate_excess_blob_gas(h)))

    # -- state reads ------------------------------------------------------------
    def rpc_eth__getBalance(self, address: str, tag: Any = "latest") -> str:
        acct = self.chain.state_at(self.state_number(tag)).get_account_optional(parse_address(address))
        return qty(acct.balance if acct else 0)

    def rpc_eth__getTransactionCount(self, address: str, tag: Any = "latest") -> str:
        acct = self.chain.state_at(self.state_number(tag)).get_account_optional(parse_address(address))
        return qty(acct.nonce if acct else 0)

    def rpc_eth__getCode(self, address: str, tag: Any = "latest") -> str:
        view = self.chain.state_at(self.state_number(tag))
        acct = view.get_account_optional(parse_address(address))
        return hexdata(view.get_code(acct.code_hash) if acct else b"")

    def rpc_eth__getStorageAt(self, address: str, slot: str, tag: Any = "latest") -> str:
        key = Bytes32(parse_qty(slot, "slot").to_bytes(32, "big"))
        value = self.chain.state_at(self.state_number(tag)).get_storage(parse_address(address), key)
        return hexdata(int(value).to_bytes(32, "big"))

    def rpc_devnode__getKeyedNonce(self, address: str, nonce_key: str, tag: Any = "latest") -> str:
        """EIP-8250 sequence of `address` under `nonce_key` (key 0: the account nonce)."""
        sender = parse_address(address)
        key = U256(parse_qty(nonce_key, "nonce key"))
        view = self.chain.state_at(self.state_number(tag))
        if key == 0:
            acct = view.get_account_optional(sender)
            return qty(acct.nonce if acct else 0)
        return qty(view.get_storage(FT.NONCE_MANAGER, nonce_slot(sender, key)))

    # -- calls ------------------------------------------------------------------
    def _sim(self, call: Dict[str, Any], gas: int, tag: Any) -> SimResult:
        number = self.resolve_number(tag)
        if number is not None and number >= int(self.chain.head.header.number):
            number = None
        try:
            return self.chain.simulate(call, gas, number)
        except EthereumException as e:
            raise RpcError(-32000, exception_text(e), {"exception": type(e).__name__, "message": str(e)}) from None

    def rpc_eth__call(self, call: Dict[str, Any], tag: Any = "latest", *overrides: Any) -> str:
        if not isinstance(call, dict):
            raise RpcError(-32602, "invalid call object")
        if any(o for o in overrides):
            raise RpcError(-32602, "state and block overrides are not supported")
        res = self._sim(call, self.chain.call_gas_cap(call), tag)
        if res.error is None:
            return hexdata(res.output)
        if isinstance(res.error, Revert):
            raise revert_error(res.output)
        raise RpcError(-32000, exception_text(res.error), {"exception": type(res.error).__name__, "message": str(res.error)})

    def rpc_eth__estimateGas(self, call: Dict[str, Any], tag: Any = "latest", *overrides: Any) -> str:
        if not isinstance(call, dict):
            raise RpcError(-32602, "invalid call object")
        if any(o for o in overrides):
            raise RpcError(-32602, "state and block overrides are not supported")
        if parse_qty(call.get("type", "0x0"), "type") == 6:
            raise RpcError(-32602, "frame transactions carry explicit per-frame gas limits; estimate each frame with eth_call")
        hi = self.chain.call_gas_cap(call)
        fee_cap = parse_qty(call.get("gasPrice") or call.get("maxFeePerGas") or "0x0", "fee cap")
        if fee_cap > 0 and call.get("from"):
            acct = self.chain.state_at(self.state_number(tag)).get_account_optional(parse_address(call["from"], "from"))
            balance = int(acct.balance) if acct else 0
            available = balance - parse_qty(call.get("value", "0x0"), "value")
            if available < 0:
                raise RpcError(-32000, "insufficient funds for transfer")
            hi = min(hi, available // fee_cap)
        res = self._sim(call, hi, tag)
        if res.error is not None:
            if isinstance(res.error, Revert):
                raise revert_error(res.output)
            raise RpcError(-32000, f"gas required exceeds allowance ({hi}): {exception_text(res.error)}")

        def ok(gas: int) -> bool:
            try:
                return self._sim(call, gas, tag).error is None
            except RpcError:
                return False

        lo = res.gas_used_before_refund - 1
        optimistic = (res.gas_used_before_refund + int(GasCosts.CALL_STIPEND)) * 64 // 63
        if optimistic < hi:
            if ok(optimistic):
                hi = optimistic
            else:
                lo = optimistic
        while lo + 1 < hi:
            if (hi - lo) * 1000 < hi * 15:  # within 1.5%
                break
            mid = (lo + hi) // 2
            if mid > lo * 2:
                mid = lo * 2
            if ok(mid):
                hi = mid
            else:
                lo = mid
        return qty(hi)

    # -- transactions -------------------------------------------------------------
    def rpc_eth__sendRawTransaction(self, raw_hex: str) -> str:
        raw = parse_data(raw_hex, "raw transaction")
        if not raw:
            raise RpcError(-32602, "empty transaction")
        try:
            tx = decode_transaction(Bytes(raw))
            tx_hash = bytes(get_transaction_hash(encode_transaction(tx)))
        except EthereumException as e:
            raise RpcError(-32000, exception_text(e), {"exception": type(e).__name__, "message": str(e)}) from None
        except Exception as e:
            raise RpcError(-32000, f"transaction decoding failed: {exception_text(e)}", {"exception": type(e).__name__, "message": " ".join(str(e).split())}) from None
        if tx_hash in self.chain.tx_index:
            raise RpcError(-32000, "already known", {"exception": "AlreadyKnown", "message": "transaction already mined"})
        try:
            self.chain.mine([raw])
        except EthereumException as e:
            data: Dict[str, Any] = {"exception": type(e).__name__, "message": str(e), "txHash": hexdata(tx_hash)}
            if isinstance(tx, FT.FrameTransaction) and _frame_trace:
                data["framesExecuted"] = list(_frame_trace)
            if isinstance(tx, FT.FrameTransaction) and _validation_trace:
                data["validationTrace"] = validation_trace_json(list(_validation_trace))
            text = exception_text(e)
            if isinstance(tx, FT.FrameTransaction) and isinstance(e, FrameTransactionExecutionError) and _frame_trace:
                last = _frame_trace[-1]
                text += f" (last frame run: index {last['index']} mode {last['mode']} status {last['status']})"
                failed = next((f for f in _validation_trace if f["index"] == last["index"] and "failedAt" in f), None)
                if failed is not None:
                    at = failed["failedAt"][0]
                    text += f" (first revert or halt: code {at['codeAddress']} pc {at['pc']} depth {at['depth']} {at['error']})"
            self.chain.log(f"rejected tx {hexdata(tx_hash)}: {text}")
            raise RpcError(-32000, text, data) from None
        return hexdata(tx_hash)

    def rpc_eth__sendTransaction(self, *_args: Any) -> None:
        raise RpcError(-32601, "eth_sendTransaction is not supported: devnode holds no keys; sign locally and use eth_sendRawTransaction")

    def _find_tx(self, tx_hash: str) -> Optional[Tuple[BlockRecord, TxRecord]]:
        loc = self.chain.tx_index.get(bytes(parse_hash(tx_hash, "transaction hash")))
        if loc is None:
            return None
        block = self.chain.blocks[loc[0]]
        return block, block.txs[loc[1]]

    def tx_json(self, block: BlockRecord, t: TxRecord) -> Dict[str, Any]:
        out = tx_fields_json(t.tx)
        out.update(
            {
                "hash": hexdata(t.hash),
                "from": hexdata(t.sender),
                "blockHash": hexdata(block.hash),
                "blockNumber": qty(block.header.number),
                "transactionIndex": qty(t.index),
                "gasPrice": qty(t.effective_gas_price),
            }
        )
        if isinstance(t.tx, FT.FrameTransaction):
            validation = FT.validate_frame_transaction(t.tx)
            out["gas"] = qty(validation.max_gas)
            out["sigHash"] = hexdata(validation.signature_hash)
        return out

    def log_json(self, block: BlockRecord, t: TxRecord, lg: Log, index: int) -> Dict[str, Any]:
        return log_json(block, t, lg, index)

    def receipt_json(self, block: BlockRecord, t: TxRecord) -> Dict[str, Any]:
        logs = [self.log_json(block, t, lg, i) for lg, i in t.logs]
        to = None if isinstance(t.tx, FT.FrameTransaction) else address_or_null(t.tx.to)
        out: Dict[str, Any] = {
            "type": qty(tx_type(t.tx)),
            "transactionHash": hexdata(t.hash),
            "transactionIndex": qty(t.index),
            "blockHash": hexdata(block.hash),
            "blockNumber": qty(block.header.number),
            "from": hexdata(t.sender),
            "to": to,
            "cumulativeGasUsed": qty(t.cumulative_gas_used),
            "gasUsed": qty(t.gas_used),
            "effectiveGasPrice": qty(t.effective_gas_price),
            "contractAddress": hexdata(t.contract_address) if t.contract_address is not None else None,
            "logs": logs,
            "logsBloom": hexdata(logs_bloom(tuple(lg for lg, _ in t.logs))),
            "status": qty(receipt_status(t)),
        }
        if isinstance(t.tx, (BlobTransaction, FT.FrameTransaction)) and t.tx.blob_versioned_hashes:
            out["blobGasUsed"] = qty(len(t.tx.blob_versioned_hashes) * int(GasCosts.PER_BLOB))
            out["blobGasPrice"] = qty(calculate_blob_gas_price(block.header.excess_blob_gas))
        if isinstance(t.receipt, FrameTransactionReceipt):
            out["payer"] = hexdata(t.receipt.payer)
            frame_receipts = []
            cursor = 0
            for k, fr in enumerate(t.receipt.frame_receipts):
                n = len(fr.logs)
                frame_receipts.append(
                    {
                        "index": qty(k),
                        "status": qty(fr.status),
                        "statusName": fr.status.name,
                        "gasUsed": [qty(fr.gas_used.execution), qty(fr.gas_used.state)],
                        "logs": logs[cursor : cursor + n],
                    }
                )
                cursor += n
            out["frameReceipts"] = frame_receipts
            if t.validation_trace is not None:
                out["validationTrace"] = t.validation_trace
        return out

    def rpc_eth__getTransactionByHash(self, tx_hash: str) -> Optional[Dict[str, Any]]:
        found = self._find_tx(tx_hash)
        return None if found is None else self.tx_json(*found)

    def rpc_eth__getTransactionReceipt(self, tx_hash: str) -> Optional[Dict[str, Any]]:
        found = self._find_tx(tx_hash)
        return None if found is None else self.receipt_json(*found)

    def rpc_eth__getTransactionByBlockNumberAndIndex(self, tag: Any, index: str) -> Optional[Dict[str, Any]]:
        n = self.resolve_number(tag)
        if n is None:
            return None
        block = self.chain.blocks[n]
        i = parse_qty(index, "index")
        return self.tx_json(block, block.txs[i]) if i < len(block.txs) else None

    def rpc_eth__getTransactionByBlockHashAndIndex(self, block_hash: str, index: str) -> Optional[Dict[str, Any]]:
        n = self.chain.by_hash.get(bytes(parse_hash(block_hash, "block hash")))
        if n is None:
            return None
        block = self.chain.blocks[n]
        i = parse_qty(index, "index")
        return self.tx_json(block, block.txs[i]) if i < len(block.txs) else None

    def rpc_eth__getBlockReceipts(self, tag: Any) -> Optional[List[Dict[str, Any]]]:
        n = self.resolve_number(tag)
        if n is None:
            return None
        block = self.chain.blocks[n]
        return [self.receipt_json(block, t) for t in block.txs]

    # -- blocks -------------------------------------------------------------------
    def block_json(self, block: BlockRecord, full: bool) -> Dict[str, Any]:
        h = block.header
        return {
            "number": qty(h.number),
            "hash": hexdata(block.hash),
            "parentHash": hexdata(h.parent_hash),
            "nonce": hexdata(h.nonce),
            "sha3Uncles": hexdata(h.ommers_hash),
            "logsBloom": hexdata(h.bloom),
            "transactionsRoot": hexdata(h.transactions_root),
            "stateRoot": hexdata(h.state_root),
            "receiptsRoot": hexdata(h.receipt_root),
            "miner": hexdata(h.coinbase),
            "difficulty": "0x0",
            "totalDifficulty": "0x0",
            "extraData": hexdata(h.extra_data),
            "size": qty(block.size),
            "gasLimit": qty(h.gas_limit),
            "gasUsed": qty(h.gas_used),
            "timestamp": qty(h.timestamp),
            "mixHash": hexdata(h.prev_randao),
            "prevRandao": hexdata(h.prev_randao),
            "baseFeePerGas": qty(h.base_fee_per_gas),
            "withdrawalsRoot": hexdata(h.withdrawals_root),
            "withdrawals": [],
            "blobGasUsed": qty(h.blob_gas_used),
            "excessBlobGas": qty(h.excess_blob_gas),
            "parentBeaconBlockRoot": hexdata(h.parent_beacon_block_root),
            "requestsHash": hexdata(h.requests_hash),
            "blockAccessListHash": hexdata(h.block_access_list_hash),
            "slotNumber": qty(h.slot_number),
            "uncles": [],
            "transactions": [self.tx_json(block, t) if full else hexdata(t.hash) for t in block.txs],
        }

    def pending_block_json(self) -> Dict[str, Any]:
        latest = self.block_json(self.chain.head, False)
        head = self.chain.head.header
        latest.update(
            {
                "number": qty(int(head.number) + 1),
                "hash": None,
                "nonce": None,
                "parentHash": hexdata(self.chain.head.hash),
                "timestamp": qty(self.chain.pending_timestamp()),
                "gasUsed": "0x0",
                "baseFeePerGas": qty(self.chain.next_base_fee()),
                "excessBlobGas": qty(calculate_excess_blob_gas(head)),
                "blobGasUsed": "0x0",
                "transactions": [],
                "logsBloom": hexdata(b"\0" * 256),
            }
        )
        return latest

    def rpc_eth__getBlockByNumber(self, tag: Any, full: bool = False) -> Optional[Dict[str, Any]]:
        try:
            n = self.resolve_number(tag)
        except RpcError:
            if isinstance(tag, str) and tag.startswith("0x"):
                return None
            raise
        if n is None:
            return self.pending_block_json()
        return self.block_json(self.chain.blocks[n], bool(full))

    def rpc_eth__getBlockByHash(self, block_hash: str, full: bool = False) -> Optional[Dict[str, Any]]:
        n = self.chain.by_hash.get(bytes(parse_hash(block_hash, "block hash")))
        return None if n is None else self.block_json(self.chain.blocks[n], bool(full))

    def rpc_eth__getBlockTransactionCountByNumber(self, tag: Any) -> Optional[str]:
        n = self.resolve_number(tag)
        return "0x0" if n is None else qty(len(self.chain.blocks[n].txs))

    def rpc_eth__getBlockTransactionCountByHash(self, block_hash: str) -> Optional[str]:
        n = self.chain.by_hash.get(bytes(parse_hash(block_hash, "block hash")))
        return None if n is None else qty(len(self.chain.blocks[n].txs))

    def rpc_eth__getUncleCountByBlockNumber(self, _tag: Any) -> str:
        return "0x0"

    # -- fees ---------------------------------------------------------------------
    def rpc_eth__feeHistory(self, block_count: Any, newest: Any = "latest", percentiles: Optional[List[float]] = None) -> Dict[str, Any]:
        count = parse_qty(block_count, "blockCount")
        newest_n = self.resolve_number(newest)
        if newest_n is None:
            newest_n = int(self.chain.head.header.number)
        count = max(0, min(count, 1024, newest_n + 1))
        oldest = newest_n - count + 1
        base_fees, ratios, rewards, blob_fees, blob_ratios = [], [], [], [], []
        for n in range(oldest, newest_n + 1):
            block = self.chain.blocks[n]
            h = block.header
            base_fees.append(qty(h.base_fee_per_gas))
            ratios.append(int(h.gas_used) / int(h.gas_limit))
            blob_fees.append(qty(calculate_blob_gas_price(h.excess_blob_gas)))
            blob_ratios.append(int(h.blob_gas_used) / int(MAX_BLOB_GAS_PER_BLOCK))
            if percentiles is not None:
                tips = sorted((t.effective_gas_price - int(h.base_fee_per_gas), t.gas_used) for t in block.txs)
                row = []
                total = sum(g for _, g in tips)
                for p in percentiles:
                    if not tips:
                        row.append("0x0")
                        continue
                    threshold = total * float(p) / 100.0
                    acc = 0
                    choice = tips[-1][0]
                    for tip, g in tips:
                        acc += g
                        if acc >= threshold:
                            choice = tip
                            break
                    row.append(qty(choice))
                rewards.append(row)
        nh = self.chain.blocks[newest_n].header
        base_fees.append(qty(F.calculate_base_fee_per_gas(Uint(self.chain.gas_limit), nh.gas_limit, nh.gas_used, nh.base_fee_per_gas)))
        blob_fees.append(qty(calculate_blob_gas_price(calculate_excess_blob_gas(nh))))
        out: Dict[str, Any] = {
            "oldestBlock": qty(oldest),
            "baseFeePerGas": base_fees,
            "gasUsedRatio": ratios,
            "baseFeePerBlobGas": blob_fees,
            "blobGasUsedRatio": blob_ratios,
        }
        if percentiles is not None:
            out["reward"] = rewards
        return out

    # -- logs ---------------------------------------------------------------------
    def rpc_eth__getLogs(self, flt: Dict[str, Any]) -> List[Dict[str, Any]]:
        if not isinstance(flt, dict):
            raise RpcError(-32602, "invalid filter")
        if flt.get("blockHash") is not None:
            if flt.get("fromBlock") is not None or flt.get("toBlock") is not None:
                raise RpcError(-32602, "blockHash is exclusive with fromBlock/toBlock")
            n = self.chain.by_hash.get(bytes(parse_hash(flt["blockHash"], "blockHash")))
            if n is None:
                raise RpcError(-32000, "unknown block")
            numbers = range(n, n + 1)
        else:
            head = int(self.chain.head.header.number)
            lo = self.resolve_number(flt.get("fromBlock", "latest"))
            hi = self.resolve_number(flt.get("toBlock", "latest"))
            lo = head if lo is None else lo
            hi = head if hi is None else hi
            numbers = range(lo, hi + 1)
        addr_filter = flt.get("address")
        addresses: Optional[set] = None
        if addr_filter is not None:
            items = addr_filter if isinstance(addr_filter, list) else [addr_filter]
            addresses = {bytes(parse_address(a)) for a in items}
        topic_filter = []
        for entry in flt.get("topics") or []:
            if entry is None:
                topic_filter.append(None)
            elif isinstance(entry, list):
                topic_filter.append({bytes(parse_hash(x, "topic")) for x in entry if x is not None} or None)
            else:
                topic_filter.append({bytes(parse_hash(entry, "topic"))})
        out = []
        for n in numbers:
            block = self.chain.blocks[n]
            for t in block.txs:
                for lg, index in t.logs:
                    if addresses is not None and bytes(lg.address) not in addresses:
                        continue
                    if len(topic_filter) > len(lg.topics):
                        continue
                    if any(want is not None and bytes(lg.topics[k]) not in want for k, want in enumerate(topic_filter)):
                        continue
                    out.append(self.log_json(block, t, lg, index))
        return out

    # -- dev controls ---------------------------------------------------------------
    def rpc_evm__mine(self, timestamp: Any = None) -> str:
        if isinstance(timestamp, dict):
            timestamp = timestamp.get("timestamp")
        ts = parse_qty(timestamp, "timestamp") if timestamp is not None else None
        self.chain.mine([], ts)
        return "0x0"

    def rpc_evm__snapshot(self) -> str:
        sid = self.chain.next_snapshot_id
        self.chain.next_snapshot_id += 1
        self.chain.snapshots[sid] = (int(self.chain.head.header.number), self.chain.time_offset, self.chain.next_timestamp)
        return qty(sid)

    def rpc_evm__revert(self, snapshot_id: Any) -> bool:
        sid = parse_qty(snapshot_id, "snapshot id")
        snap = self.chain.snapshots.get(sid)
        if snap is None:
            return False
        number, offset, next_ts = snap
        self.chain.revert_to(number)
        self.chain.time_offset = offset
        self.chain.next_timestamp = next_ts
        for k in [k for k in self.chain.snapshots if k >= sid]:
            del self.chain.snapshots[k]
        self.chain.log(f"reverted to block {number} (snapshot {sid})")
        return True

    def rpc_evm__increaseTime(self, seconds: Any) -> int:
        self.chain.time_offset += parse_qty(seconds, "seconds")
        return self.chain.time_offset

    def rpc_evm__setNextBlockTimestamp(self, timestamp: Any) -> str:
        ts = parse_qty(timestamp, "timestamp")
        if ts <= int(self.chain.head.header.timestamp):
            raise RpcError(-32602, "timestamp must be after the head's")
        self.chain.next_timestamp = ts
        return qty(ts)


# ---------------------------------------------------------------------------
# HTTP transport
# ---------------------------------------------------------------------------
def make_handler(rpc: Rpc) -> type:
    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *_args: Any) -> None:  # silence per-request logs
            pass

        def _send(self, status: int, body: bytes, ctype: str = "application/json") -> None:
            self.send_response(status)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Access-Control-Allow-Origin", "*")
            self.end_headers()
            self.wfile.write(body)

        def do_OPTIONS(self) -> None:  # CORS preflight
            self.send_response(204)
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Methods", "POST, GET, OPTIONS")
            self.send_header("Access-Control-Allow-Headers", "Content-Type")
            self.send_header("Content-Length", "0")
            self.end_headers()

        def do_GET(self) -> None:
            self._send(200, f"{CLIENT_VERSION}: POST JSON-RPC 2.0 here\n".encode(), "text/plain")

        def do_POST(self) -> None:
            length = int(self.headers.get("Content-Length", "0"))
            body = self.rfile.read(length)
            try:
                request = json.loads(body)
            except (ValueError, UnicodeDecodeError):
                out: Any = {"jsonrpc": "2.0", "id": None, "error": {"code": -32700, "message": "parse error"}}
            else:
                if isinstance(request, list):
                    if not request:
                        out = {"jsonrpc": "2.0", "id": None, "error": {"code": -32600, "message": "empty batch"}}
                    else:
                        out = [r for r in (rpc.handle(item) for item in request) if r is not None]
                else:
                    out = rpc.handle(request)
            if out is None or out == []:
                self._send(200, b"")
                return
            self._send(200, json.dumps(out).encode())

    return Handler


def parse_funds(items: List[str]) -> Dict[Bytes20, int]:
    """Parse `address=wei` entries (wei in decimal or 0x-hex)."""
    funds: Dict[Bytes20, int] = {}
    for item in items:
        item = item.strip()
        if not item:
            continue
        if "=" not in item:
            raise SystemExit(f"invalid fund entry {item!r}: expected address=wei")
        addr_s, wei_s = item.split("=", 1)
        addr = parse_address(addr_s.strip())
        wei = parse_qty(wei_s.strip(), "wei")
        funds[addr] = funds.get(addr, 0) + wei
    return funds


def parse_allocs(items: List[str]) -> Dict[Bytes20, bytes]:
    """Parse `address=0xRUNTIMECODE` entries."""
    allocs: Dict[Bytes20, bytes] = {}
    for item in items:
        item = item.strip()
        if not item:
            continue
        if "=" not in item:
            raise SystemExit(f"invalid alloc entry {item!r}: expected address=0xcode")
        addr_s, code_s = item.split("=", 1)
        addr = parse_address(addr_s.strip())
        if addr in allocs:
            raise SystemExit(f"invalid alloc entry {item!r}: address allocated twice")
        allocs[addr] = parse_data(code_s.strip(), "code")
    return allocs


def main(argv: Optional[List[str]] = None) -> None:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--host", default="127.0.0.1")
    p.add_argument("--port", type=int, default=8545)
    p.add_argument("--chain-id", type=int, default=31337)
    p.add_argument("--fund", action="append", default=[], metavar="ADDRESS=WEI", help="prefund an address (repeatable); also read from env DEVNODE_FUND (comma-separated)")
    p.add_argument("--alloc", action="append", default=[], metavar="ADDRESS=HEXCODE", help="put runtime code at an address in genesis (nonce 1, balance 0, empty storage; repeatable); also read from env DEVNODE_ALLOC (comma-separated)")
    p.add_argument("--gas-limit", type=int, default=DEFAULT_GAS_LIMIT, help=f"block gas limit (default {DEFAULT_GAS_LIMIT})")
    p.add_argument("--genesis-timestamp", type=int, default=None, help="genesis timestamp (default: now)")
    p.add_argument("--priority-fee", type=int, default=DEFAULT_PRIORITY_FEE, help="suggested priority fee in wei for eth_maxPriorityFeePerGas")
    p.add_argument("--unlimited-contract-size", action="store_true", help="lift MAX_CODE_SIZE (bogota: 65536) and MAX_INIT_CODE_SIZE (131072)")
    args = p.parse_args(argv)

    if args.unlimited_contract_size:
        unlimited_contract_size()
    fund_items = list(args.fund)
    env_fund = os.environ.get("DEVNODE_FUND", "")
    fund_items += [s for s in env_fund.split(",") if s.strip()]
    funds = parse_funds(fund_items)
    alloc_items = list(args.alloc)
    alloc_items += [s for s in os.environ.get("DEVNODE_ALLOC", "").split(",") if s.strip()]
    allocs = parse_allocs(alloc_items)

    def log(msg: str) -> None:
        print(msg, file=sys.stderr, flush=True)

    chain = DevChain(
        chain_id=args.chain_id,
        funds=funds,
        allocs=allocs,
        gas_limit=args.gas_limit,
        genesis_timestamp=args.genesis_timestamp,
        priority_fee=args.priority_fee,
        log=log,
    )
    rpc = Rpc(chain)
    server = ThreadingHTTPServer((args.host, args.port), make_handler(rpc))
    server.daemon_threads = True
    log(
        f"{CLIENT_VERSION} chain {args.chain_id} gas limit {args.gas_limit} "
        f"genesis {hexdata(chain.head.hash)} funded {len(funds)} account(s) allocated {len(allocs)} contract(s) "
        f"listening on http://{args.host}:{server.server_address[1]}"
    )
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
