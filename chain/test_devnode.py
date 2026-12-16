#!/usr/bin/env python3
"""
End-to-end smoke test for devnode.py, and the reference encoder for
EIP-8141 frame transactions as EELS (bogota, commit 21f50fe) defines them.

Starts devnode on a free port, funds addresses whose keys are generated
here at runtime (never written to disk or printed), and checks:

  1. a type-2 ETH transfer;
  2. deploying a small contract that stores a word and emits a log;
  3. eth_call (read path, and a write path that must not mutate state);
  4. eth_getLogs (address single/list, topics with null and OR-lists,
     block ranges, blockHash);
  5. a frame transaction from a codeless EOA through the default code: a
     VERIFY frame with APPROVE_EXECUTION|APPROVE_PAYMENT and a SECP256K1
     signature over the canonical signature hash, then a SENDER frame that
     calls the contract; mined, with per-frame receipts and a validation
     trace of the VERIFY prefix that breaks no mempool rule;
  6. the same with a keyed nonce (EIP-8250) and an expiry verifier frame;
  7. a frame transaction with a wrong signature, refused with the EELS
     reason, and one whose VERIFY frame fails (also refused);
  8. evm_snapshot / evm_revert, evm_increaseTime, historical reads,
     eth_estimateGas, eth_feeHistory;
  0. (first) genesis allocations from --alloc and DEVNODE_ALLOC.

Frame transactions are built and signed with EELS's own types and RLP.

    /root/deps/venv/bin/python chain/test_devnode.py           # the test
    /root/deps/venv/bin/python chain/test_devnode.py --bench   # + heavy-tx timings

Exits non-zero on failure.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import os
import secrets
import socket
import subprocess
import sys
import threading
import time
import urllib.request
from typing import Any, Dict, List, Optional, Tuple

import spec256k1
from ethereum_rlp import rlp
from ethereum_types.bytes import Bytes, Bytes0, Bytes20, Bytes32
from ethereum_types.numeric import U64, U256, Uint

from ethereum.crypto.elliptic_curve import SECP256K1N
from ethereum.crypto.hash import keccak256
from ethereum.forks.bogota.transactions import (
    FeeMarketTransaction,
    encode_transaction,
    signing_hash_1559,
)
from ethereum.forks.bogota.transactions.frame_transaction import (
    Frame,
    FrameFlag,
    FrameMode,
    FrameSignature,
    FrameSignatureScheme,
    FrameTransaction,
    GasLimits,
    TransactionFees,
    compute_frame_signature_hash,
)
from ethereum.forks.bogota.utils.address import compute_contract_address

HERE = os.path.dirname(os.path.abspath(__file__))
CHAIN_ID = 31337
GWEI = 10**9


# ---------------------------------------------------------------------------
# Keys (in memory only)
# ---------------------------------------------------------------------------
class Key:
    """A secp256k1 key generated at runtime. Never printed or stored."""

    def __init__(self) -> None:
        while True:
            secret = secrets.token_bytes(32)
            if 0 < int.from_bytes(secret, "big") < int(SECP256K1N):
                break
        self._sk = spec256k1.PrivateKey(secret)
        pub = self._sk.public_key.format(compressed=False)[1:]
        self.address = Bytes20(keccak256(pub)[12:])

    def sign(self, digest: bytes) -> Tuple[int, int, int]:
        """Return (y_parity, r, s), low-s, over a 32-byte digest."""
        sig = self._sk.sign_recoverable(bytes(digest))  # r || s || v
        r = int.from_bytes(sig[0:32], "big")
        s = int.from_bytes(sig[32:64], "big")
        v = sig[64]
        if s > int(SECP256K1N) // 2:  # normalize to low-s (libsecp256k1 already does)
            s = int(SECP256K1N) - s
            v ^= 1
        return v, r, s

    def __repr__(self) -> str:
        return f"Key({hx(self.address)})"


def hx(b: Any) -> str:
    return "0x" + bytes(b).hex()


# ---------------------------------------------------------------------------
# Transaction builders
# ---------------------------------------------------------------------------
def sign_1559(key: Key, *, nonce: int, to: Optional[bytes], value: int = 0, data: bytes = b"", gas: int, max_fee: int, max_prio: int) -> bytes:
    tx = FeeMarketTransaction(
        chain_id=U64(CHAIN_ID),
        nonce=U256(nonce),
        max_priority_fee_per_gas=Uint(max_prio),
        max_fee_per_gas=Uint(max_fee),
        gas=Uint(gas),
        to=Bytes20(to) if to else Bytes0(b""),
        value=U256(value),
        data=Bytes(data),
        access_list=(),
        y_parity=U256(0),
        r=U256(0),
        s=U256(0),
    )
    v, r, s = key.sign(signing_hash_1559(tx))
    tx = dataclasses.replace(tx, y_parity=U256(v), r=U256(r), s=U256(s))
    return bytes(encode_transaction(tx))


def secp256k1_frame_signature(key: Key, digest: bytes) -> bytes:
    """EELS SECP256K1 scheme bytes: v (1 byte, 0/1) || r (32) || s (32)."""
    v, r, s = key.sign(digest)
    return bytes([v]) + r.to_bytes(32, "big") + s.to_bytes(32, "big")


def build_frame_tx(
    *,
    sender: Bytes20,
    nonce_seq: int,
    frames: List[Frame],
    signer_key: Optional[Key],
    nonce_keys: Tuple[int, ...] = (0,),
    max_fee: int,
    max_prio: int,
    explicit_msg: Optional[bytes] = None,
) -> Tuple[bytes, FrameTransaction]:
    """
    Build a frame transaction with one SECP256K1 signature entry (signer
    empty, i.e. the sender) and sign it. With `explicit_msg`, the entry
    signs that 32-byte digest instead of the canonical signature hash.
    Returns (raw 0x06-prefixed bytes, the transaction).
    """
    entry = FrameSignature(
        scheme=FrameSignatureScheme.SECP256K1,
        signer=Bytes(b""),
        message=Bytes32(explicit_msg) if explicit_msg is not None else Bytes0(b""),
        signature=Bytes(b""),  # elided from the signature hash anyway
    )
    tx = FrameTransaction(
        chain_id=U64(CHAIN_ID),
        nonce_keys=tuple(U256(k) for k in nonce_keys),
        nonce_seq=U64(nonce_seq),
        sender=sender,
        frames=tuple(frames),
        signatures=(entry,),
        fees=TransactionFees(
            max_priority_fee_per_gas=Uint(max_prio),
            max_fee_per_gas=Uint(max_fee),
            max_fee_per_blob_gas=U256(0),
        ),
        blob_versioned_hashes=(),
    )
    if signer_key is not None:
        digest = explicit_msg if explicit_msg is not None else compute_frame_signature_hash(tx)
        entry = dataclasses.replace(entry, signature=Bytes(secp256k1_frame_signature(signer_key, digest)))
        tx = dataclasses.replace(tx, signatures=(entry,))
    raw = b"\x06" + rlp.encode(tx)
    return raw, tx


def verify_frame(execution: int, state: int = 0) -> Frame:
    """VERIFY frame on the sender (empty target) allowed to approve execution and payment."""
    return Frame(
        mode=FrameMode.VERIFY,
        flags=FrameFlag.APPROVE_PAYMENT | FrameFlag.APPROVE_EXECUTION,
        to=Bytes0(b""),
        gas_limits=GasLimits(execution=U64(execution), state=U64(state)),
        value=U256(0),
        data=Bytes(b""),
    )


EXPIRY_VERIFIER = bytes.fromhex("81413f0cf12e9b6a49b1d0439e081c577d57ffff")


def expiry_frame(expiry: int) -> Frame:
    """Expiry verifier frame: VERIFY, no flags, 8-byte big-endian timestamp, no state gas."""
    return Frame(
        mode=FrameMode.VERIFY,
        flags=FrameFlag(Uint(0)),
        to=Bytes20(EXPIRY_VERIFIER),
        gas_limits=GasLimits(execution=U64(5_000), state=U64(0)),
        value=U256(0),
        data=Bytes(expiry.to_bytes(8, "big")),
    )


def sender_frame(to: bytes, data: bytes, execution: int, state: int) -> Frame:
    return Frame(
        mode=FrameMode.SENDER,
        flags=FrameFlag(Uint(0)),
        to=Bytes20(to),
        gas_limits=GasLimits(execution=U64(execution), state=U64(state)),
        value=U256(0),
        data=Bytes(data),
    )


# ---------------------------------------------------------------------------
# A tiny EVM assembler
# ---------------------------------------------------------------------------
OPS = {
    "STOP": 0x00, "ADD": 0x01, "MUL": 0x02, "SUB": 0x03, "ADDMOD": 0x08, "MULMOD": 0x09,
    "ISZERO": 0x15, "CALLDATALOAD": 0x35, "CALLDATASIZE": 0x36, "CALLDATACOPY": 0x37,
    "CODECOPY": 0x39, "POP": 0x50, "MLOAD": 0x51, "MSTORE": 0x52, "SLOAD": 0x54, "SSTORE": 0x55,
    "JUMP": 0x56, "JUMPI": 0x57, "GAS": 0x5A, "JUMPDEST": 0x5B, "PUSH0": 0x5F,
    "DUP1": 0x80, "DUP2": 0x81, "DUP3": 0x82, "DUP4": 0x83, "SWAP1": 0x90, "SWAP2": 0x91,
    "LOG1": 0xA1, "RETURN": 0xF3, "STATICCALL": 0xFA, "REVERT": 0xFD,
}


def assemble(program: List[Any]) -> bytes:
    """Items: opcode names, ('push', int, nbytes), ('label', name), ('ref', name) (PUSH2)."""
    def size(item: Any) -> int:
        if isinstance(item, str):
            return 1
        if item[0] == "push":
            return 1 + item[2]
        if item[0] == "ref":
            return 3
        return 1 if item[0] == "label" else 0

    labels, pc = {}, 0
    for item in program:
        if isinstance(item, tuple) and item[0] == "label":
            labels[item[1]] = pc
        pc += size(item)
    out = bytearray()
    for item in program:
        if isinstance(item, str):
            out.append(OPS[item])
        elif item[0] == "push":
            out.append(0x5F + item[2])
            out += item[1].to_bytes(item[2], "big")
        elif item[0] == "ref":
            out.append(0x61)
            out += labels[item[1]].to_bytes(2, "big")
        elif item[0] == "label":
            out.append(OPS["JUMPDEST"])
    return bytes(out)


def creation_code(runtime: bytes) -> bytes:
    """Init code that returns `runtime` (initcode is 12 bytes)."""
    n = len(runtime)
    init = bytes([0x61]) + n.to_bytes(2, "big") + bytes([0x60, 12, 0x5F, 0x39]) + bytes([0x61]) + n.to_bytes(2, "big") + bytes([0x5F, 0xF3])
    assert len(init) == 12
    return init + runtime


STORED_TOPIC = bytes(keccak256(b"Stored(uint256)"))

# Empty calldata: return slot 0. Otherwise: slot0 = word0, emit Stored(word0), return word0.
STORE_LOG_RUNTIME = assemble([
    "CALLDATASIZE", ("ref", "write"), "JUMPI",
    "PUSH0", "SLOAD", "PUSH0", "MSTORE", ("push", 32, 1), "PUSH0", "RETURN",
    ("label", "write"),
    "PUSH0", "CALLDATALOAD", "DUP1", "PUSH0", "SSTORE", "PUSH0", "MSTORE",
    ("push", int.from_bytes(STORED_TOPIC, "big"), 32), ("push", 32, 1), "PUSH0", "LOG1",
    ("push", 32, 1), "PUSH0", "RETURN",
])

BN254_P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
# Returns the word 42 (allocated in genesis by --alloc / DEVNODE_ALLOC).
ANSWER_RUNTIME = assemble([("push", 42, 1), "PUSH0", "MSTORE", ("push", 32, 1), "PUSH0", "RETURN"])
ALLOC_ENV_ADDRESS = bytes.fromhex("00000000000000000000000000000000000a110c")
ALLOC_FLAG_ADDRESS = bytes.fromhex("000000000000000000000000000000000f4c7012")

POSEIDON_C = 0x0EE9A592BA9A9518D05986D656F40C2114C4993C11BB29938D21D47304CD8E6E

# Poseidon-like loop: word0 = iterations; x <- x^5 + C mod p (three MULMODs, one ADDMOD).
POSEIDON_LIKE_RUNTIME = assemble([
    "PUSH0", "CALLDATALOAD", ("push", 7, 1),          # [x, n]
    ("label", "loop"),
    ("push", BN254_P, 32), "DUP2", "DUP1", "MULMOD",   # [x2, x, n]
    ("push", BN254_P, 32), "DUP2", "DUP1", "MULMOD",   # [x4, x2, x, n]
    "SWAP1", "POP",                                    # [x4, x, n]
    ("push", BN254_P, 32), "DUP3", "DUP3", "MULMOD",   # [x5, x4, x, n]
    "SWAP2", "POP", "POP",                             # [x5, n]
    ("push", BN254_P, 32), ("push", POSEIDON_C, 32), "DUP3", "ADDMOD",  # [y, x5, n]
    "SWAP1", "POP",                                    # [y, n]
    "SWAP1", ("push", 1, 1), "SWAP1", "SUB", "SWAP1",  # [y, n-1]
    "DUP2", ("ref", "loop"), "JUMPI",
    "PUSH0", "MSTORE", ("push", 32, 1), "PUSH0", "RETURN",
])

# word0 = precompile address, word1 = count, rest = input; STATICCALLs it count times.
PRECOMPILE_LOOP_RUNTIME = assemble([
    ("push", 0x40, 1), "CALLDATASIZE", "SUB",                       # [inlen]
    "DUP1", ("push", 0x40, 1), "PUSH0", "CALLDATACOPY",              # mem[0:inlen] = input
    ("push", 0x20, 1), "CALLDATALOAD",                                # [count, inlen]
    ("label", "loop"),
    ("push", 0x40, 1), ("push", 0x2000, 2), "DUP4", "PUSH0",          # retSize retOff argsSize argsOff
    "PUSH0", "CALLDATALOAD", "GAS", "STATICCALL",                     # [ok, count, inlen]
    "ISZERO", ("ref", "fail"), "JUMPI",
    ("push", 1, 1), "SWAP1", "SUB",                                   # [count-1, inlen]
    "DUP1", ("ref", "loop"), "JUMPI",
    ("push", 0x40, 1), ("push", 0x2000, 2), "RETURN",
    ("label", "fail"), "PUSH0", "PUSH0", "REVERT",
])


# ---------------------------------------------------------------------------
# Node process and RPC
# ---------------------------------------------------------------------------
class Node:
    def __init__(self, funds: Dict[Bytes20, int], extra_args: Optional[List[str]] = None, env_allocs: Optional[Dict[bytes, bytes]] = None) -> None:
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            self.port = s.getsockname()[1]
        env = dict(os.environ)
        env["DEVNODE_FUND"] = ",".join(f"{hx(a)}={w}" for a, w in funds.items())
        if env_allocs:
            env["DEVNODE_ALLOC"] = ",".join(f"{hx(a)}={hx(code)}" for a, code in env_allocs.items())
        cmd = [sys.executable, os.path.join(HERE, "devnode.py"), "--port", str(self.port), "--chain-id", str(CHAIN_ID)]
        self.proc = subprocess.Popen(cmd + (extra_args or []), env=env, stderr=subprocess.PIPE, stdout=subprocess.DEVNULL, text=True)
        self.log: List[str] = []
        threading.Thread(target=self._pump, daemon=True).start()
        self.url = f"http://127.0.0.1:{self.port}"
        self._id = 0
        deadline = time.time() + 60
        while True:
            try:
                self.call("eth_chainId")
                break
            except OSError:
                if self.proc.poll() is not None or time.time() > deadline:
                    raise RuntimeError("devnode did not start:\n" + "\n".join(self.log)) from None
                time.sleep(0.2)

    def _pump(self) -> None:
        assert self.proc.stderr is not None
        for line in self.proc.stderr:
            self.log.append(line.rstrip())

    def request(self, method: str, *params: Any) -> Dict[str, Any]:
        self._id += 1
        body = json.dumps({"jsonrpc": "2.0", "id": self._id, "method": method, "params": list(params)}).encode()
        req = urllib.request.Request(self.url, body, {"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=600) as resp:
            return json.loads(resp.read())

    def call(self, method: str, *params: Any) -> Any:
        out = self.request(method, *params)
        if "error" in out:
            raise RpcFailure(method, out["error"])
        return out["result"]

    def stop(self) -> None:
        self.proc.terminate()
        try:
            self.proc.wait(timeout=10)
        except subprocess.TimeoutExpired:
            self.proc.kill()


class RpcFailure(Exception):
    def __init__(self, method: str, error: Dict[str, Any]) -> None:
        super().__init__(f"{method}: {error}")
        self.error = error


class Checks:
    def __init__(self) -> None:
        self.failed = 0
        self.passed = 0

    def check(self, cond: bool, what: str, detail: Any = "") -> None:
        if cond:
            self.passed += 1
            print(f"  ok   {what}")
        else:
            self.failed += 1
            print(f"  FAIL {what} {detail}")


def frametool(*args: str) -> Dict[str, Any]:
    out = subprocess.run([sys.executable, os.path.join(HERE, "frametool.py"), *args], capture_output=True, text=True, check=True)
    return json.loads(out.stdout) if args[0] == "decode" else {"sigHash": out.stdout.strip()}


def wait_receipt(node: Node, tx_hash: str) -> Dict[str, Any]:
    receipt = node.call("eth_getTransactionReceipt", tx_hash)
    if receipt is None:
        raise AssertionError(f"no receipt for {tx_hash}")
    return receipt


def fees(node: Node) -> Tuple[int, int]:
    prio = int(node.call("eth_maxPriorityFeePerGas"), 16)
    base = int(node.call("eth_getBlockByNumber", "pending", False)["baseFeePerGas"], 16)
    return base * 2 + prio, prio


# ---------------------------------------------------------------------------
# The test
# ---------------------------------------------------------------------------
def run_test(node: Node, keys: Dict[str, Key], c: Checks) -> Dict[str, Any]:
    alice, carol, dave = keys["alice"], keys["carol"], keys["dave"]
    bob = Bytes20(secrets.token_bytes(20))

    print("basics")
    c.check(node.call("eth_chainId") == hex(CHAIN_ID), "eth_chainId")
    c.check(node.call("net_version") == str(CHAIN_ID), "net_version")
    c.check(node.call("eth_accounts") == [], "eth_accounts is empty")
    c.check(node.call("web3_clientVersion").startswith("devnode/"), "web3_clientVersion")
    genesis = node.call("eth_getBlockByNumber", "0x0", False)
    c.check(genesis["number"] == "0x0" and genesis["baseFeePerGas"] == hex(GWEI), "genesis block")
    print("0. genesis allocations (--alloc, DEVNODE_ALLOC)")
    for how, addr, runtime in (("DEVNODE_ALLOC", ALLOC_ENV_ADDRESS, ANSWER_RUNTIME), ("--alloc", ALLOC_FLAG_ADDRESS, STORE_LOG_RUNTIME)):
        a = hx(addr)
        c.check(node.call("eth_getCode", a, "latest") == hx(runtime), f"{how}: code at {a}")
        c.check(node.call("eth_getTransactionCount", a, "latest") == "0x1" and node.call("eth_getBalance", a, "latest") == "0x0", f"{how}: nonce 1, balance 0")
    c.check(int(node.call("eth_call", {"to": hx(ALLOC_ENV_ADDRESS), "data": "0x"}, "latest"), 16) == 42, "eth_call to the DEVNODE_ALLOC contract returns 42")
    c.check(int(node.call("eth_call", {"to": hx(ALLOC_FLAG_ADDRESS), "data": "0x"}, "latest"), 16) == 0
            and int(node.call("eth_call", {"to": hx(ALLOC_FLAG_ADDRESS), "data": hx((7).to_bytes(32, "big"))}, "latest"), 16) == 7, "eth_call to the --alloc contract (empty storage)")
    for name, addr in (
        ("nonce manager", "0x8250968c12e01a19d6f667b9b2f3b3a4d0e51cb7"),
        ("expiry verifier", "0x81413f0cf12e9b6a49b1d0439e081c577d57ffff"),
        ("recent root", "0x8272d9679689ea2f307140cdf9002d27dc00ffff"),
        ("CREATE2 factory", "0x4e59b44847b379578588920ca78fbf26c0b4956c"),
    ):
        c.check(len(node.call("eth_getCode", addr, "latest")) > 2, f"{name} predeployed")

    print("1. type-2 ETH transfer")
    max_fee, prio = fees(node)
    est = int(node.call("eth_estimateGas", {"from": hx(alice.address), "to": hx(bob), "value": hex(10**18)}), 16)
    raw = sign_1559(alice, nonce=0, to=bob, value=10**18, gas=est, max_fee=max_fee, max_prio=prio)
    h = node.call("eth_sendRawTransaction", hx(raw))
    r = wait_receipt(node, h)
    c.check(r["status"] == "0x1", f"transfer mined, status 1 (estimate {est} gas, used {int(r['gasUsed'], 16)})", r)
    c.check(int(node.call("eth_getBalance", hx(bob), "latest"), 16) == 10**18, "recipient balance")
    tx = node.call("eth_getTransactionByHash", h)
    c.check(tx["type"] == "0x2" and tx["from"] == hx(alice.address) and tx["blockNumber"] == r["blockNumber"], "eth_getTransactionByHash")
    block = node.call("eth_getBlockByNumber", r["blockNumber"], True)
    c.check(block["transactions"][0]["hash"] == h and block["hash"] == r["blockHash"], "eth_getBlockByNumber (full)")
    c.check(node.call("eth_getBlockByHash", r["blockHash"], False)["transactions"] == [h], "eth_getBlockByHash")
    transfer_block = int(r["blockNumber"], 16)

    print("2. deploy a contract that emits a log")
    init = creation_code(STORE_LOG_RUNTIME)
    est = int(node.call("eth_estimateGas", {"from": hx(alice.address), "data": hx(init)}), 16)
    raw = sign_1559(alice, nonce=1, to=None, data=init, gas=est, max_fee=max_fee, max_prio=prio)
    h = node.call("eth_sendRawTransaction", hx(raw))
    r = wait_receipt(node, h)
    contract = hx(compute_contract_address(alice.address, Uint(1)))
    c.check(r["status"] == "0x1" and r["contractAddress"] == contract, f"deployed at {contract} (estimate {est}, used {int(r['gasUsed'], 16)})", r)
    c.check(node.call("eth_getCode", contract, "latest") == hx(STORE_LOG_RUNTIME), "eth_getCode returns the runtime")
    factory = "0x4e59b44847b379578588920ca78fbf26c0b4956c"
    salt = (1).to_bytes(32, "big")
    predicted = hx(keccak256(b"\xff" + bytes.fromhex(factory[2:]) + salt + keccak256(init))[12:])
    out = node.call("eth_call", {"from": hx(alice.address), "to": factory, "data": hx(salt + init)}, "latest")
    c.check(out == predicted, "EIP-7997 CREATE2 factory deploys at the predicted address (eth_call)")

    word = 0x1234
    calldata = word.to_bytes(32, "big")
    est = int(node.call("eth_estimateGas", {"from": hx(alice.address), "to": contract, "data": hx(calldata)}), 16)
    raw = sign_1559(alice, nonce=2, to=bytes.fromhex(contract[2:]), data=calldata, gas=est, max_fee=max_fee, max_prio=prio)
    h_store = node.call("eth_sendRawTransaction", hx(raw))
    r = wait_receipt(node, h_store)
    c.check(r["status"] == "0x1" and len(r["logs"]) == 1, f"store call mined with one log (estimate {est} incl. state gas, used {int(r['gasUsed'], 16)})", r)
    log = r["logs"][0]
    c.check(log["address"] == contract and log["topics"] == [hx(STORED_TOPIC)] and int(log["data"], 16) == word, "log fields")
    store_block = int(r["blockNumber"], 16)

    print("3. eth_call")
    c.check(int(node.call("eth_call", {"to": contract, "data": "0x"}, "latest"), 16) == word, "read path returns the stored word")
    out = node.call("eth_call", {"from": hx(alice.address), "to": contract, "data": hx((0xBEEF).to_bytes(32, "big"))}, "latest")
    c.check(int(out, 16) == 0xBEEF, "write path returns its word")
    c.check(int(node.call("eth_getStorageAt", contract, "0x0", "latest"), 16) == word, "eth_call did not mutate state")
    c.check(int(node.call("eth_call", {"to": contract, "data": "0x"}, hex(store_block - 1)), 16) == 0, "eth_call at an earlier block")

    print("4. eth_getLogs")
    topic = hx(STORED_TOPIC)
    c.check(len(node.call("eth_getLogs", {"address": contract, "fromBlock": "0x0", "toBlock": "latest"})) == 1, "address filter")
    c.check(len(node.call("eth_getLogs", {"address": [hx(bob), contract.upper().replace("0X", "0x")], "fromBlock": "0x0"})) == 1, "address list filter")
    c.check(len(node.call("eth_getLogs", {"topics": [topic], "fromBlock": "0x0"})) == 1, "topic filter")
    c.check(len(node.call("eth_getLogs", {"topics": [[hx(b"\x01" * 32), topic]], "fromBlock": "0x0"})) == 1, "topic OR-list")
    c.check(len(node.call("eth_getLogs", {"topics": [None], "address": contract, "fromBlock": "0x0"})) == 1, "null topic")
    c.check(len(node.call("eth_getLogs", {"topics": [None, topic], "fromBlock": "0x0"})) == 0, "second-topic mismatch")
    c.check(len(node.call("eth_getLogs", {"fromBlock": hex(transfer_block), "toBlock": hex(store_block - 1), "address": contract})) == 0, "block range excludes")
    c.check(len(node.call("eth_getLogs", {"blockHash": r["blockHash"]})) == 1, "blockHash filter")

    print("5. frame transaction from a codeless EOA (default code)")
    c.check(node.call("eth_getCode", hx(carol.address), "latest") == "0x", "carol has no code")
    carol_nonce = int(node.call("eth_getTransactionCount", hx(carol.address), "pending"), 16)
    word2 = 0x5678
    max_fee, prio = fees(node)
    frames = [verify_frame(execution=5_000), sender_frame(bytes.fromhex(contract[2:]), word2.to_bytes(32, "big"), execution=100_000, state=200_000)]
    raw, ftx = build_frame_tx(sender=carol.address, nonce_seq=carol_nonce, frames=frames, signer_key=carol, max_fee=max_fee, max_prio=prio)
    sighash = hx(compute_frame_signature_hash(ftx))
    balance_before = int(node.call("eth_getBalance", hx(carol.address), "latest"), 16)
    h = node.call("eth_sendRawTransaction", hx(raw))
    r = wait_receipt(node, h)
    fr = r.get("frameReceipts", [])
    c.check(r["type"] == "0x6" and r["status"] == "0x1", "frame tx mined, derived status 1", r)
    c.check(r.get("payer") == hx(carol.address), "payer is the sender")
    c.check(len(fr) == 2 and fr[0]["status"] == "0x1" and fr[1]["status"] == "0x1", "both frames succeeded", fr)
    c.check(len(fr) == 2 and len(fr[0]["logs"]) == 0 and len(fr[1]["logs"]) == 1 and len(r["logs"]) == 1, "the SENDER frame's log is in the frame receipt and the tx logs")
    c.check(int(node.call("eth_getStorageAt", contract, "0x0", "latest"), 16) == word2, "the SENDER frame wrote the contract")
    c.check(int(node.call("eth_getTransactionCount", hx(carol.address), "latest"), 16) == carol_nonce + 1, "legacy nonce key consumed the account nonce")
    paid = balance_before - int(node.call("eth_getBalance", hx(carol.address), "latest"), 16)
    c.check(paid == int(r["gasUsed"], 16) * int(r["effectiveGasPrice"], 16), f"payer charged gasUsed * effectiveGasPrice ({paid} wei)")
    frame_logs = node.call("eth_getLogs", {"address": contract, "topics": [topic], "fromBlock": r["blockNumber"], "toBlock": r["blockNumber"]})
    c.check(len(frame_logs) == 1 and frame_logs[0]["transactionHash"] == h and frame_logs[0]["logIndex"] == "0x0", "eth_getLogs finds the frame log")
    ftx_json = node.call("eth_getTransactionByHash", h)
    c.check(ftx_json["sigHash"] == sighash and ftx_json["sender"] == hx(carol.address), "eth_getTransactionByHash returns the frame tx and its sig hash")
    decoded = frametool("decode", hx(raw))
    c.check(decoded["sigHash"] == sighash and decoded["txHash"] == h and decoded["canonicalEncoding"], "frametool decode: same sig hash and tx hash")
    c.check(decoded["signatures"][0]["valid"] and decoded["signatures"][0]["resolvedSigner"] == hx(carol.address) and decoded["staticValidation"]["valid"],
            "frametool decode: signature valid, resolves to the sender")
    c.check(frametool("sighash", hx(raw))["sigHash"] == sighash, "frametool sighash")
    vt = r.get("validationTrace", {})
    c.check([f["mode"] for f in vt.get("frames", [])] == ["VERIFY"] and vt.get("violations") == 0,
            "the receipt's validation trace covers the VERIFY prefix and finds no rule broken", vt)
    frame_receipt = r

    print("6. frame transaction with a keyed nonce (EIP-8250)")
    nonce_key = 7
    seq = int(node.call("devnode_getKeyedNonce", hx(carol.address), hex(nonce_key)), 16)
    # First use of a key creates a nonce manager slot: 64 * 1530 state gas, charged to the approving (VERIFY) frame.
    # Also lead with an expiry verifier frame whose expiry is in the future.
    future = int(node.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16) + 3600
    frames = [expiry_frame(future), verify_frame(execution=5_000, state=97_920), sender_frame(bytes.fromhex(contract[2:]), (0x9ABC).to_bytes(32, "big"), execution=100_000, state=200_000)]
    raw, _ = build_frame_tx(sender=carol.address, nonce_seq=seq, frames=frames, signer_key=carol, nonce_keys=(nonce_key,), max_fee=max_fee, max_prio=prio)
    r = wait_receipt(node, node.call("eth_sendRawTransaction", hx(raw)))
    c.check(r["status"] == "0x1" and r["frameReceipts"][0]["status"] == "0x1" and r["frameReceipts"][1]["gasUsed"][1] == hex(97_920),
            "keyed frame tx with an expiry frame mined; the approving VERIFY frame paid the first-use state gas", r.get("frameReceipts"))
    vt = r.get("validationTrace", {})
    c.check(len(vt.get("frames", [])) == 2 and vt.get("violations") == 0 and vt["frames"][0]["opcodes"].get("TIMESTAMP") == 1,
            "the validation trace covers the expiry frame, whose TIMESTAMP the rules allow, and the VERIFY frame", vt)
    c.check(int(node.call("devnode_getKeyedNonce", hx(carol.address), hex(nonce_key)), 16) == seq + 1, "keyed sequence advanced")
    c.check(int(node.call("eth_getTransactionCount", hx(carol.address), "latest"), 16) == carol_nonce + 1, "account nonce untouched by a keyed tx")

    print("7. invalid frame transactions are refused, not mined")
    head_before = node.call("eth_blockNumber")
    carol_nonce = int(node.call("eth_getTransactionCount", hx(carol.address), "latest"), 16)
    frames = [verify_frame(execution=5_000), sender_frame(bytes.fromhex(contract[2:]), calldata, execution=100_000, state=200_000)]
    raw, _ = build_frame_tx(sender=carol.address, nonce_seq=carol_nonce, frames=frames, signer_key=dave, max_fee=max_fee, max_prio=prio)
    out = node.request("eth_sendRawTransaction", hx(raw))
    err = out.get("error", {})
    c.check("InvalidFrameError" in err.get("message", "") and "signer does not match" in err.get("message", ""), f"wrong signature refused: {err.get('message')}", out)
    c.check(node.call("eth_blockNumber") == head_before, "nothing mined")
    bad = frametool("decode", hx(raw))["signatures"][0]
    c.check(not bad["valid"] and bad["recoveredAddress"] == hx(dave.address) and "signer does not match" in bad["error"], "frametool: invalid, recovers the wrong signer")

    raw, _ = build_frame_tx(sender=carol.address, nonce_seq=carol_nonce, frames=frames, signer_key=carol, max_fee=max_fee, max_prio=prio, explicit_msg=bytes(keccak256(b"not the sig hash")))
    out = node.request("eth_sendRawTransaction", hx(raw))
    err = out.get("error", {})
    executed = (err.get("data") or {}).get("framesExecuted", [])
    c.check("FrameTransactionExecutionError" in err.get("message", "") and executed[:1] == [{"index": 0, "mode": "VERIFY", "status": "FAILURE", "defaultCode": True}],
            f"default code refuses an explicit-msg signature: {err.get('message')}", out)

    past = int(node.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16)
    raw, _ = build_frame_tx(sender=carol.address, nonce_seq=carol_nonce, frames=[expiry_frame(past)] + frames, signer_key=carol, max_fee=max_fee, max_prio=prio)
    err = node.request("eth_sendRawTransaction", hx(raw)).get("error", {})
    executed = (err.get("data") or {}).get("framesExecuted", [])
    c.check("FrameTransactionExecutionError" in err.get("message", "") and executed[:1] == [{"index": 0, "mode": "VERIFY", "status": "FAILURE", "defaultCode": False}],
            f"expired expiry verifier frame refused: {err.get('message')}", err)

    raw, _ = build_frame_tx(sender=carol.address, nonce_seq=carol_nonce + 5, frames=frames, signer_key=carol, max_fee=max_fee, max_prio=prio)
    err = node.request("eth_sendRawTransaction", hx(raw)).get("error", {})
    c.check("NonceMismatchError" in err.get("message", ""), f"nonce too high refused: {err.get('message')}")
    raw = sign_1559(alice, nonce=3, to=bob, value=10**40, gas=300_000, max_fee=max_fee, max_prio=prio)
    err = node.request("eth_sendRawTransaction", hx(raw)).get("error", {})
    c.check("InsufficientBalanceError" in err.get("message", ""), f"insufficient balance refused: {err.get('message')}")
    c.check(node.call("eth_blockNumber") == head_before, "still nothing mined")

    print("8. dev controls, history, fees")
    snap = node.call("evm_snapshot")
    head = int(node.call("eth_blockNumber"), 16)
    t0 = int(node.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16)
    node.call("evm_mine")
    t1 = int(node.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16)
    c.check(t1 - t0 == 12, "evm_mine advances 12 s")
    node.call("evm_increaseTime", 3600)
    raw = sign_1559(alice, nonce=3, to=bob, value=1, gas=100_000, max_fee=max_fee, max_prio=prio)
    node.call("eth_sendRawTransaction", hx(raw))
    t2 = int(node.call("eth_getBlockByNumber", "latest", False)["timestamp"], 16)
    c.check(t2 - t1 == 3612, "evm_increaseTime adds to the next block")
    c.check(node.call("evm_revert", snap) is True and int(node.call("eth_blockNumber"), 16) == head, "evm_revert drops the blocks")
    c.check(int(node.call("eth_getBalance", hx(bob), "latest"), 16) == 10**18 and int(node.call("eth_getTransactionCount", hx(alice.address), "latest"), 16) == 3, "evm_revert restores the state")
    c.check(int(node.call("eth_getBalance", hx(bob), hex(transfer_block - 1)), 16) == 0, "historical eth_getBalance")
    c.check(int(node.call("eth_getStorageAt", contract, "0x0", hex(store_block)), 16) == word, "historical eth_getStorageAt")
    fh = node.call("eth_feeHistory", "0x4", "latest", [10, 90])
    c.check(len(fh["baseFeePerGas"]) == 5 and len(fh["gasUsedRatio"]) == 4 and len(fh["reward"]) == 4, "eth_feeHistory shape")
    c.check(node.call("eth_getTransactionReceipt", "0x" + "00" * 32) is None, "unknown receipt is null")
    return frame_receipt


# ---------------------------------------------------------------------------
# Benchmark (--bench)
# ---------------------------------------------------------------------------
def run_bench(node: Node, alice: Key, nonce: int) -> List[Tuple[str, int, float]]:
    from py_ecc.optimized_bn128 import G1, G2, neg, normalize

    def fq(v: Any) -> bytes:
        return int(v).to_bytes(32, "big")

    def g1(p: Any) -> bytes:
        x, y = normalize(p)
        return fq(x) + fq(y)

    def g2(p: Any) -> bytes:
        x, y = normalize(p)
        return fq(x.coeffs[1]) + fq(x.coeffs[0]) + fq(y.coeffs[1]) + fq(y.coeffs[0])

    max_fee, prio = fees(node)
    results = []

    def deploy(runtime: bytes) -> str:
        nonlocal nonce
        init = creation_code(runtime)
        gas = int(node.call("eth_estimateGas", {"from": hx(alice.address), "data": hx(init)}), 16)
        raw = sign_1559(alice, nonce=nonce, to=None, data=init, gas=gas, max_fee=max_fee, max_prio=prio)
        nonce += 1
        r = wait_receipt(node, node.call("eth_sendRawTransaction", hx(raw)))
        assert r["status"] == "0x1", r
        return r["contractAddress"]

    def timed(label: str, to: str, data: bytes, gas: int) -> None:
        nonlocal nonce
        raw = sign_1559(alice, nonce=nonce, to=bytes.fromhex(to[2:]), data=data, gas=gas, max_fee=max_fee, max_prio=prio)
        nonce += 1
        t = time.monotonic()
        r = wait_receipt(node, node.call("eth_sendRawTransaction", hx(raw)))
        elapsed = time.monotonic() - t
        used = int(r["gasUsed"], 16)
        print(f"  {label}: status {r['status']} gas {used} in {elapsed:.2f} s ({used / elapsed / 1e6:.3f} Mgas/s)")
        results.append((label, used, elapsed))

    poseidon = deploy(POSEIDON_LIKE_RUNTIME)
    loops = deploy(PRECOMPILE_LOOP_RUNTIME)
    # ~122 gas per iteration -> ~5M gas
    timed("poseidon-like MULMOD/ADDMOD loop", poseidon, (41_000).to_bytes(32, "big"), 6_000_000)
    addr = lambda n: n.to_bytes(32, "big")  # noqa: E731
    timed("ecAdd (0x06) x 1000", loops, addr(6) + addr(1000) + g1(G1) + g1(G1), 2_000_000)
    timed("ecMul (0x07) x 100", loops, addr(7) + addr(100) + g1(G1) + fq(0x30644E72E131A029B85045B68181585D2833E84879B9709143E1F593F0000000), 2_000_000)
    pairing_input = g1(G1) + g2(G2) + g1(neg(G1)) + g2(G2)
    out = node.call("eth_call", {"to": loops, "data": hx(addr(8) + addr(1) + pairing_input)})
    assert int(out[2:66], 16) == 1, "pairing check should hold"
    timed("ecPairing (0x08), 2 pairs, x 10", loops, addr(8) + addr(10) + pairing_input, 2_000_000)
    return results


def check_predeploys(eels_checkout: str) -> bool:
    """Compare devnode's predeploy table byte for byte with the EELS sources it cites."""
    import re

    sys.path.insert(0, HERE)
    import devnode

    base = os.path.join(eels_checkout, "packages/testing/src/execution_testing/forks/forks/eips")

    def binfile(rel: str) -> str:
        with open(os.path.join(base, rel), "rb") as f:
            return f.read().hex()

    def pyconst(rel: str, name: str) -> str:
        text = open(os.path.join(base, rel)).read()
        m = re.search(name + r" = bytes.fromhex\((.*?)\)\n", text, re.S)
        assert m, (rel, name)
        return "".join(re.findall(r'"([0-9a-f]+)"', m.group(1)))

    text = open(os.path.join(base, "cancun/eip_4788.py")).read()
    seg = text[text.index('"code": "0x'):]
    seg = seg[: seg.index("},")]
    expected = {
        "EIP-4788 beacon roots": "".join(p[1] for p in re.findall(r'"(0x)?([0-9a-f]+)"', seg)),
        "EIP-2935 history storage": binfile("prague/contracts/history_contract.bin"),
        "EIP-7002 withdrawal requests": binfile("prague/contracts/withdrawal_request.bin"),
        "EIP-7251 consolidation requests": binfile("prague/contracts/consolidation_request.bin"),
        "EIP-8282 builder deposit requests": binfile("amsterdam/contracts/builder_deposit_request.bin"),
        "EIP-8282 builder exit requests": binfile("amsterdam/contracts/builder_exit_request.bin"),
        "EIP-8250 nonce manager": pyconst("bogota/eip_8250.py", "NONCE_MANAGER_BYTECODE"),
        "EIP-8141 expiry verifier": pyconst("bogota/eip_8141.py", "EXPIRY_VERIFIER_BYTECODE"),
        "EIP-8272 recent root": pyconst("bogota/eip_8272.py", "RECENT_ROOT_BYTECODE"),
        "EIP-7997 deterministic factory": pyconst("amsterdam/eip_7997.py", "DETERMINISTIC_FACTORY_CONTRACT_BYTECODE"),
    }
    ok = True
    for name, addr, code in devnode.PREDEPLOYS:
        match = expected.get(name) == code
        ok &= match
        print(f"  {'ok  ' if match else 'FAIL'} {name} {addr} ({len(code) // 2} bytes)")
    return ok


def main() -> int:
    ap = argparse.ArgumentParser(description="devnode end-to-end test")
    ap.add_argument("--bench", action="store_true", help="also time heavy transactions")
    ap.add_argument("--keep-log", action="store_true", help="print the node's log at the end")
    ap.add_argument("--check-predeploys", metavar="EELS_CHECKOUT", help="only compare the predeploy bytecode with an EELS checkout at the pinned commit")
    args = ap.parse_args()
    if args.check_predeploys:
        return 0 if check_predeploys(args.check_predeploys) else 1

    keys = {name: Key() for name in ("alice", "carol", "dave")}
    funds = {keys["alice"].address: 10**24, keys["carol"].address: 10**21}
    node = Node(
        funds,
        extra_args=["--alloc", f"{hx(ALLOC_FLAG_ADDRESS)}={hx(STORE_LOG_RUNTIME)}"],
        env_allocs={ALLOC_ENV_ADDRESS: ANSWER_RUNTIME},
    )
    c = Checks()
    started = time.monotonic()
    try:
        run_test(node, keys, c)
        if args.bench:
            print("bench")
            nonce = int(node.call("eth_getTransactionCount", hx(keys["alice"].address), "latest"), 16)
            run_bench(node, keys["alice"], nonce)
    except Exception as e:  # noqa: BLE001
        c.failed += 1
        print(f"  FAIL exception: {type(e).__name__}: {e}")
        import traceback

        traceback.print_exc()
    finally:
        node.stop()
    print(f"{c.passed} passed, {c.failed} failed in {time.monotonic() - started:.1f} s")
    if c.failed or args.keep_log:
        print("--- devnode log ---")
        print("\n".join(node.log))
    return 1 if c.failed else 0


if __name__ == "__main__":
    sys.exit(main())
