"""Write X25519 test vectors from Python's `cryptography` package (OpenSSL's X25519).

Usage: python3 gen_x25519.py OUT.json

Each vector is a (scalar, u-coordinate, output) triple of 32-byte hex strings. Besides random
u-coordinates, the set includes ones with the most significant bit set (RFC 7748 section 5:
decoders must mask it) and non-canonical ones, p + r for small r (decoders must accept them
and reduce them modulo p), some with the top bit set as well.
"""
import json, random, sys

from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
import cryptography

P = 2**255 - 19
rng = random.Random(7748)


def x25519(k: bytes, u: bytes) -> bytes:
    return X25519PrivateKey.from_private_bytes(k).exchange(X25519PublicKey.from_public_bytes(u))


def rand_u(top_bit: bool) -> bytes:
    u = bytearray(rng.randbytes(32))
    if top_bit:
        u[31] |= 0x80
    else:
        u[31] &= 0x7F
    return bytes(u)


def noncanonical(r: int, top_bit: bool) -> bytes:
    # p + r for 2 <= r <= 18 is non-canonical and avoids the small-order points 0 and 1.
    v = P + r + (2**255 if top_bit else 0)
    return v.to_bytes(32, "little")


cases = []
for _ in range(10):
    cases.append(("random", rand_u(False)))
for _ in range(4):
    cases.append(("top bit set", rand_u(True)))
for r in (2, 9, 18):
    cases.append((f"non-canonical p+{r}", noncanonical(r, False)))
for r in (3, 9, 17):
    cases.append((f"non-canonical p+{r}, top bit set", noncanonical(r, True)))

vecs = []
for note, u in cases:
    k = rng.randbytes(32)
    vecs.append({"note": note, "scalar": k.hex(), "u": u.hex(), "out": x25519(k, u).hex()})

json.dump({"source": f"python3 cryptography {cryptography.__version__} (OpenSSL X25519)",
           "vectors": vecs}, open(sys.argv[1], "w"), indent=1)
