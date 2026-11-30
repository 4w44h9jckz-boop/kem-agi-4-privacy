#!/usr/bin/env python3
"""
frametool: inspect EIP-8141 frame transactions with EELS's own decoder
(bogota fork, execution-specs commit 21f50fe), to check an independent
encoder (e.g. a Rust one) against the specification without sharing keys.

    frametool.py decode <hex-raw-tx>    full JSON: fields, tx hash, signature
                                        hash, per-signature validity and
                                        resolved signer, static validity and
                                        derived gas anchors
    frametool.py sighash <hex-raw-tx>   the canonical signature hash only

<hex-raw-tx> is the EIP-2718 envelope, 0x06 || rlp(payload), with or
without the 0x prefix; "-" reads it from stdin. Exit status 1 when the
input does not decode as a frame transaction.
"""

from __future__ import annotations

import json
import os
import sys
from typing import Any, Dict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from ethereum_rlp import rlp  # noqa: E402
from ethereum_types.bytes import Bytes  # noqa: E402
from ethereum_types.numeric import U256  # noqa: E402

from ethereum.crypto.elliptic_curve import SECP256K1N, secp256k1_recover  # noqa: E402
from ethereum.crypto.hash import Hash32, keccak256  # noqa: E402
from ethereum.forks.bogota.transactions import decode_transaction  # noqa: E402
from ethereum.forks.bogota.transactions import frame_transaction as FT  # noqa: E402

from devnode import EELS_COMMIT, exception_text, frame_tx_json, hexdata  # noqa: E402


def read_raw(arg: str) -> bytes:
    if arg == "-":
        arg = sys.stdin.read()
    s = arg.strip()
    if s.startswith(("0x", "0X")):
        s = s[2:]
    return bytes.fromhex(s)


def decode(raw: bytes) -> FT.FrameTransaction:
    if not raw or raw[0] != 0x06:
        raise ValueError(f"not a frame transaction: type byte {raw[:1].hex() or 'missing'} (expected 06)")
    tx = decode_transaction(Bytes(raw))
    assert isinstance(tx, FT.FrameTransaction)
    return tx


def recovered_address(sig: FT.FrameSignature, digest: bytes) -> Any:
    """The address the raw signature bytes resolve to, independent of `signer`."""
    if sig.scheme == FT.FrameSignatureScheme.SECP256K1 and len(sig.signature) == 65:
        v = sig.signature[0]
        r = int.from_bytes(sig.signature[1:33], "big")
        s = int.from_bytes(sig.signature[33:65], "big")
        if v in (0, 1) and 0 < r < int(SECP256K1N) and 0 < s < int(SECP256K1N):
            try:
                pub = secp256k1_recover(U256(r), U256(s), U256(v), Hash32(digest))
                return hexdata(keccak256(pub)[12:])
            except Exception:  # noqa: BLE001
                return None
    if sig.scheme == FT.FrameSignatureScheme.P256 and len(sig.signature) == 128:
        return hexdata(keccak256(sig.signature[64:128])[12:])
    return None


def describe(raw: bytes) -> Dict[str, Any]:
    tx = decode(raw)
    canonical = b"\x06" + rlp.encode(tx) == raw
    sig_hash = FT.compute_frame_signature_hash(tx)
    signatures = []
    for i, sig in enumerate(tx.signatures):
        digest = sig_hash if len(sig.message) == 0 else bytes(sig.message)
        entry: Dict[str, Any] = {
            "index": i,
            "scheme": sig.scheme.name,
            "signedMessage": hexdata(digest) if len(sig.message) in (0, 32) else None,
            "signsCanonicalHash": len(sig.message) == 0,
            "recoveredAddress": recovered_address(sig, digest) if len(sig.message) in (0, 32) else None,
        }
        try:
            resolved = FT.validate_signature(sig, tx.sender, sig_hash)
            entry["valid"] = True
            entry["resolvedSigner"] = hexdata(resolved) if resolved is not None else None
        except Exception as e:  # noqa: BLE001
            entry["valid"] = False
            entry["error"] = exception_text(e)
        signatures.append(entry)

    static: Dict[str, Any]
    try:
        v = FT.validate_frame_transaction(tx)
        static = {
            "valid": True,
            "intrinsicExecutionGas": int(v.intrinsic.execution),
            "calldataFloorGas": int(v.intrinsic.calldata_floor),
            "standardGasLimit": int(v.standard_gas_limit),
            "maxGas": int(v.max_gas),
            "maxCostAtMaxFee": int(v.max_gas) * int(tx.fees.max_fee_per_gas),
        }
    except Exception as e:  # noqa: BLE001
        static = {"valid": False, "error": exception_text(e)}

    return {
        "eels": {"fork": "bogota", "commit": EELS_COMMIT},
        "canonicalEncoding": canonical,
        "txHash": hexdata(keccak256(raw)),
        "sigHash": hexdata(sig_hash),
        "nonceKeysHash": hexdata(FT.nonce_keys_hash(tx)),
        "transaction": frame_tx_json(tx),
        "signatures": signatures,
        "staticValidation": static,
        "note": "staticValidation covers the stateless checks of validate_frame_transaction; "
        "nonce, balance and VERIFY-frame execution are checked when a node includes the transaction",
    }


def main(argv: list[str]) -> int:
    if len(argv) != 3 or argv[1] not in ("decode", "sighash"):
        print(__doc__.strip(), file=sys.stderr)
        return 2
    try:
        raw = read_raw(argv[2])
        if argv[1] == "sighash":
            print(hexdata(FT.compute_frame_signature_hash(decode(raw))))
        else:
            print(json.dumps(describe(raw), indent=2))
    except Exception as e:  # noqa: BLE001
        print(json.dumps({"error": exception_text(e)}), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
