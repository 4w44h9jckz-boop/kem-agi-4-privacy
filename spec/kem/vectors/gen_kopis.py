#!/usr/bin/env python3
"""Extra Kopis and Xiphos vectors for check-kopis.

Usage: gen_kopis.py <CCTV kopis directory> <output directory>

The CCTV directory (github.com/C2SP/CCTV, kopis/) holds the Python Kopis
implementation `kopis.py` that produced the CCTV test vectors; it needs the
`xoflib` package for TurboSHAKE. This script imports it from that directory
and writes into the output directory:

- turboshake.json: TurboSHAKE128/256 outputs (xoflib) for several message
  lengths, domain bytes and output lengths.
- extra_kopis{512,768,1024}.jsonl: Kopis vectors in the CCTV format, from
  seeded secret keys and encapsulation randomness, with a mauled ciphertext
  (last byte xored with 0x01).
- xiphos{512,768,1024}.jsonl: Xiphos vectors computed from the pseudocode of
  the draft ZIP "Xiphos: Diversifiable Kopis" on top of kopis.py. There is no
  reference implementation of Xiphos; these vectors only cross-check two
  transcriptions of the same draft.

All randomness is TurboSHAKE128 of a fixed label, so the output is
reproducible. Copy the CCTV .jsonl files into the same output directory.
"""

import json
import os
import sys

sys.path.insert(0, os.path.abspath(sys.argv[1]))
from xoflib import turbo_shake128, turbo_shake256  # noqa: E402

import kopis  # noqa: E402

OUT = sys.argv[2]
os.makedirs(OUT, exist_ok=True)

_RNG = turbo_shake128(0x1F, b"kem-agility kopis extra vectors v1")


def rand(n):
    return _RNG.read(n)


def turboshake_vectors():
    out = []
    for mlen in (0, 1, 33, 135, 136, 137, 167, 168, 169, 300, 1000):
        m = rand(mlen)
        for d in (0x01, 0x06, 0x1F, 0x7F):
            out.append({
                "msg": m.hex(), "d": d,
                "ts128_200": turbo_shake128(d, m).read(200).hex(),
                "ts256_300": turbo_shake256(d, m).read(300).hex(),
            })
    with open(os.path.join(OUT, "turboshake.json"), "w") as f:
        json.dump({"vectors": out}, f, indent=1)


def kopis_vectors(level, count):
    kem = kopis.PARAMS[level]
    out = []
    for i in range(count):
        sk = rand(32)
        pk = kem.SkToPk(sk)
        r = rand(32)
        ss, ct = kem.KemEncap(r, pk)
        assert kem.KemDecap(sk, ct) == ss
        bad = bytearray(ct)
        bad[-1] ^= 0x01
        bad = bytes(bad)
        dss = kem.KemDecap(sk, bad)
        assert dss != ss
        out.append({"description": f"extra: seeded #{i}, last ciphertext byte xored with 0x01",
                    "number": i, "sk": sk.hex(), "pk": pk.hex(),
                    "encap_randomness": r.hex(), "encapper_ct": ct.hex(),
                    "decapper_ct": bad.hex(), "encapper_ss": ss.hex(),
                    "decapper_ss": dss.hex(), "malformed": False})
    with open(os.path.join(OUT, f"extra_kopis{level}.jsonl"), "w") as f:
        f.writelines(json.dumps(v) + "\n" for v in out)


# Xiphos, transcribed from the draft ZIP (zcash/zips pull request 1499).
DOMSEP_DIVERSIFY = 0x51
DOMSEP_CTHASH = 0x52
DOMSEP_SHAREDSECRET = 0x53
DOMSEP_FALLBACK = 0x54
TS256 = kopis.TurboSHAKE256


def x_expand(kem, sk):
    e = TS256(sk + bytes([kem.ell]), 96, kopis.DOMSEP_KGEXPAND)
    return kem.GenSecret(e[32:64]), e[64:96], e[0:32]


def x_derive(kem, s, mat_seed, d):
    rho = TS256(mat_seed + d, 32, DOMSEP_DIVERSIFY)
    a = kem.GenMat(rho)
    b = kem.CompressToR10(kopis.transpose(a) * s)
    pk = kem.serialize_vec(10, b) + rho
    return pk, TS256(pk, 32, kopis.DOMSEP_PKHASH)


def x_encap(kem, r, pk):
    pkh = TS256(pk, 32, kopis.DOMSEP_PKHASH)
    b = TS256(r + pkh, 64, kopis.DOMSEP_FO)
    ct = kem.PkeEncrypt(b[32:64], pk, r)
    cth = TS256(ct, 32, DOMSEP_CTHASH)
    return TS256(r + cth, 32, DOMSEP_SHAREDSECRET), ct


def x_pke_decrypt(kem, sk, ct):
    s, _, _ = x_expand(kem, sk)
    nb = 256 * kem.ell * 10 // 8
    bp = kem.deserialize_vec(10, ct[:nb])
    cm = kopis.deserialize_elem(kem.t, ct[nb:])
    v = kopis.transpose(bp) * s.as_vecn(10)
    return kopis.serialize_elem(1, kem.DecodeMsg(v - (cm.as_rn(10) << (10 - kem.t))))


def x_decap(kem, dsize, sk, ct, ok, d):
    """XiphosDecap with a closure whose result is (ok, d); returns
    (accept, k, dummy_mat_seed)."""
    s, z, mat_seed = x_expand(kem, sk)
    r = x_pke_decrypt(kem, sk, ct)
    cth = TS256(ct, 32, DOMSEP_CTHASH)
    k = TS256(r + cth, 32, DOMSEP_SHAREDSECRET)
    dummy = TS256(z + cth, 32, DOMSEP_FALLBACK)
    seed, dd = (mat_seed, d) if ok else (dummy, bytes(dsize))
    pk, pkh = x_derive(kem, s, seed, dd)
    b = TS256(r + pkh, 64, kopis.DOMSEP_FO)
    cprime = kem.PkeEncrypt(b[32:64], pk, r)
    return ok and cprime == ct, k, dummy


def xiphos_vectors(level, count, dsize=11):
    kem = kopis.PARAMS[level]
    out = []
    for i in range(count):
        sk = rand(32)
        d = rand(dsize)
        d2 = rand(dsize)
        s, _, mat_seed = x_expand(kem, sk)
        pk, _ = x_derive(kem, s, mat_seed, d)
        r = rand(32)
        k, ct = x_encap(kem, r, pk)
        # A Kopis sender produces the same ciphertext for this public key.
        assert kem.KemEncap(r, pk)[1] == ct
        acc, k2, dummy = x_decap(kem, dsize, sk, ct, True, d)
        assert acc and k2 == k
        acc_wrong_d, _, _ = x_decap(kem, dsize, sk, ct, True, d2)
        acc_err, _, _ = x_decap(kem, dsize, sk, ct, False, d)
        bad = bytearray(ct)
        bad[-1] ^= 0x01
        bad = bytes(bad)
        acc_bad, k_bad, dummy_bad = x_decap(kem, dsize, sk, bad, True, d)
        out.append({"number": i, "sk": sk.hex(), "d": d.hex(), "d_other": d2.hex(),
                    "pk_d": pk.hex(), "encap_randomness": r.hex(), "ct": ct.hex(),
                    "k": k.hex(), "dummy_mat_seed": dummy.hex(),
                    "accept_other_d": acc_wrong_d, "accept_err": acc_err,
                    "ct_bad": bad.hex(), "k_bad": k_bad.hex(),
                    "dummy_mat_seed_bad": dummy_bad.hex(), "accept_bad": acc_bad})
    with open(os.path.join(OUT, f"xiphos{level}.jsonl"), "w") as f:
        f.writelines(json.dumps(v) + "\n" for v in out)


turboshake_vectors()
for level in (512, 768, 1024):
    kopis_vectors(level, 8)
    xiphos_vectors(level, 3)
print("done")
