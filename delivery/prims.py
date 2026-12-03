"""X25519 (RFC 7748) and ChaCha20-Poly1305 (RFC 8439) in pure Python, for the delivery simulation.

Written from the RFCs so that the simulation needs only the standard library. selftest() checks
both against the RFCs' own test vectors. Not constant time and not for any use but simulation.
"""
import hmac, struct

M32 = 0xFFFFFFFF

# ---------------------------------------------------------------- X25519, RFC 7748

P = 2 ** 255 - 19
A24 = 121665
BASE = (9).to_bytes(32, "little")


def _scalar(k):
    k = bytearray(k)
    k[0] &= 248
    k[31] &= 127
    k[31] |= 64
    return int.from_bytes(k, "little")


def x25519(k, u):
    k, x1 = _scalar(k), int.from_bytes(u, "little") & ((1 << 255) - 1)
    x2, z2, x3, z3, swap = 1, 0, x1, 1, 0
    for t in reversed(range(255)):
        kt = (k >> t) & 1
        swap ^= kt
        if swap:
            x2, x3, z2, z3 = x3, x2, z3, z2
        swap = kt
        a = (x2 + z2) % P
        aa = a * a % P
        b = (x2 - z2) % P
        bb = b * b % P
        e = (aa - bb) % P
        c = (x3 + z3) % P
        d = (x3 - z3) % P
        da, cb = d * a % P, c * b % P
        x3 = (da + cb) ** 2 % P
        z3 = x1 * (da - cb) ** 2 % P
        x2 = aa * bb % P
        z2 = e * (aa + A24 * e) % P
    if swap:
        x2, z2 = x3, z3
    return (x2 * pow(z2, P - 2, P) % P).to_bytes(32, "little")


# ---------------------------------------------------------------- ChaCha20-Poly1305, RFC 8439

def _rotl(v, c):
    return ((v << c) & M32) | (v >> (32 - c))


def _qr(s, a, b, c, d):
    s[a] = (s[a] + s[b]) & M32; s[d] = _rotl(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32; s[b] = _rotl(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b]) & M32; s[d] = _rotl(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32; s[b] = _rotl(s[b] ^ s[c], 7)


def chacha20_block(key, counter, nonce):
    state = [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574]
    state += list(struct.unpack("<8I", key)) + [counter] + list(struct.unpack("<3I", nonce))
    w = state[:]
    for _ in range(10):
        _qr(w, 0, 4, 8, 12); _qr(w, 1, 5, 9, 13); _qr(w, 2, 6, 10, 14); _qr(w, 3, 7, 11, 15)
        _qr(w, 0, 5, 10, 15); _qr(w, 1, 6, 11, 12); _qr(w, 2, 7, 8, 13); _qr(w, 3, 4, 9, 14)
    return struct.pack("<16I", *[(w[i] + state[i]) & M32 for i in range(16)])


def _chacha20_xor(key, counter, nonce, data):
    out = bytearray()
    for i in range(0, len(data), 64):
        ks = chacha20_block(key, counter + i // 64, nonce)
        out += bytes(x ^ y for x, y in zip(data[i:i + 64], ks))
    return bytes(out)


def _poly1305(key, msg):
    r = int.from_bytes(key[:16], "little") & 0x0FFFFFFC0FFFFFFC0FFFFFFC0FFFFFFF
    s = int.from_bytes(key[16:], "little")
    p, acc = (1 << 130) - 5, 0
    for i in range(0, len(msg), 16):
        acc = (acc + int.from_bytes(msg[i:i + 16] + b"\x01", "little")) * r % p
    return ((acc + s) & ((1 << 128) - 1)).to_bytes(16, "little")


def _mac(key, nonce, aad, ct):
    pad = lambda x: bytes(-len(x) % 16)
    return _poly1305(chacha20_block(key, 0, nonce)[:32],
                     aad + pad(aad) + ct + pad(ct) + struct.pack("<QQ", len(aad), len(ct)))


def aead_encrypt(key, nonce, plaintext, aad):
    ct = _chacha20_xor(key, 1, nonce, plaintext)
    return ct + _mac(key, nonce, aad, ct)


def aead_decrypt(key, nonce, data, aad):
    ct, tag = data[:-16], data[-16:]
    if len(data) < 16 or not hmac.compare_digest(_mac(key, nonce, aad, ct), tag):
        raise ValueError("authentication failed")
    return _chacha20_xor(key, 1, nonce, ct)


def selftest():
    """The RFCs' test vectors: RFC 7748 Section 5.2 (first vector) and RFC 8439 Section 2.8.2."""
    k = bytes.fromhex("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4")
    u = bytes.fromhex("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c")
    x_ok = x25519(k, u).hex() == "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"
    key = bytes(range(0x80, 0xA0))
    nonce = bytes.fromhex("070000004041424344454647")
    aad = bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
    pt = (b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip "
          b"for the future, sunscreen would be it.")
    out = aead_encrypt(key, nonce, pt, aad)
    a_ok = (out[:16].hex() == "d31a8d34648e60db7b86afbc53ef7ec2"
            and out[-16:].hex() == "1ae10b594f09e26a7e902ecbd0600691"
            and aead_decrypt(key, nonce, out, aad) == pt)
    return {"x25519_rfc7748": x_ok, "chacha20poly1305_rfc8439": a_ok}
