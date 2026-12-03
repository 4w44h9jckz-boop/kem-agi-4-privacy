#!/usr/bin/env python3
"""Test vectors for erc/erc-threshold-envelope-delivery.md.

Usage, from the repository root on a clean worktree: python3 -I -B delivery/vectors.py

Writes erc/assets/delivery-vectors/*.json and a README.md that lists each file's SHA3-256 with
the commit and command. Every input comes from a labelled SHAKE256 stream, so a rerun gives the
same bytes. The functions are delivery/sim.py's, so the vectors pin what the simulation runs;
only the split takes its coefficients as input here, and the pointer's encapsulation its
randomness, which the simulation draws at random. The pointer's KEM is the simulation's stand-in,
a Diffie-Hellman KEM over X25519; the body it seals is the draft's and does not depend on the KEM.

Standard library only.
"""
import hashlib, json, os, subprocess, sys

sys.path.insert(0, "delivery")
import sim
from prims import BASE, aead_encrypt, x25519

OUT = "erc/assets/delivery-vectors"
EPOCH = 482120


def drbg(label, n):
    return hashlib.shake_256(b"pqsap/vectors/v1/" + label.encode()).digest(n)


def split_with(secret, t, n, coeffs):
    """sim.shamir_split with given coefficients: share x is secret + sum_j coeffs[j] * x^(j+1)."""
    shares = []
    for x in range(1, n + 1):
        y = bytearray(secret)
        xp = 1
        for a in coeffs:
            xp = sim.gmul(xp, x)
            for k, b in enumerate(a):
                y[k] ^= sim.gmul(b, xp)
        shares.append(bytes(y))
    return shares


def u32list(xs):
    return b"".join(x.to_bytes(4, "big") for x in xs)


def padding():
    rows = []
    for k in (0, 1, 254, 255, 256, 1190):
        c = drbg(f"pad/{k}", k)
        p = sim.pad(c)
        assert sim.unpad(p) == c
        rows.append({"c": c.hex(), "padded_length": len(p), "padded_tail": p[-max(1, len(p) - k):].hex()})
    return {"pad": sim.PAD, "rule": "C || 0x80 || zero bytes, to the smallest multiple of PAD", "cases": rows}


def shuffle():
    rows = []
    for count in (1, 2, 7, 300, 1000):
        seed = drbg(f"shuffle/{count}", 32)
        perm = sim.shuffled_permutation(count, seed)
        first = [sim.shuffled_index(i, count, seed) for i in range(min(count, 16))]
        assert first == perm[:len(first)]
        rows.append({"count": count, "seed": seed.hex(), "first_indices": first,
                     "permutation_sha3_256_of_u32be": sim.H(u32list(perm)).hex()})
    return {"function": "compute_shuffled_index of consensus-specs phase0, SHA-256, 90 rounds, little-endian encodings",
            "cases": rows}


def select():
    active = list(range(0, 2000, 7))
    seed = drbg("select/seed", 32)
    rows = []
    for n in (5, 9, 32):
        rows.append({"n": n, "servers": sim.select(seed, EPOCH, n, active)})
    return {"epoch": EPOCH, "active_set": active, "seed": seed.hex(),
            "sel": sim.H(b"pqsap/select/v1", seed, sim.u64(EPOCH)).hex(), "cases": rows}


def split_cases():
    out = []
    for label, size, t, n in (("xwing-3-of-5", 1190, 3, 5), ("small-2-of-2", 16, 2, 2), ("one-1-of-3", 40, 1, 3)):
        c = sim.pad(drbg(f"split/{label}/C", size))
        coeffs = [drbg(f"split/{label}/coeff/{j}", len(c)) for j in range(1, t)]
        shares = split_with(c, t, n, coeffs)
        for subset in ([1, 2, 3][:t], list(range(n - t + 1, n + 1))):
            assert sim.shamir_join([(x, shares[x - 1]) for x in subset]) == c
        out.append({"label": label, "t": t, "n": n, "C": drbg(f"split/{label}/C", size).hex(), "padded": c.hex(),
                    "coefficients": [a.hex() for a in coeffs], "shares": [s.hex() for s in shares]})
    return {"field": "GF(2^8), polynomial 0x11d, byte by byte; share i at x = i", "cases": out}


def derive_and_blind(split):
    case = split["cases"][0]
    shares = [bytes.fromhex(s) for s in case["shares"]]
    seed = drbg("derive/seed", 32)
    per = []
    blobs = {sim.HASHED: [], sim.SEALED: []}
    for i in range(1, case["n"] + 1):
        h, k, d = sim.handle(seed, i), sim.blind_key(seed, i), sim.delete_secret(seed, i)
        b0 = sim.blind(sim.HASHED, k, h, shares[i - 1])
        b1 = sim.blind(sim.SEALED, k, h, shares[i - 1])
        assert sim.unblind(sim.HASHED, k, h, b0) == shares[i - 1] == sim.unblind(sim.SEALED, k, h, b1)
        blobs[sim.HASHED].append(b0)
        blobs[sim.SEALED].append(b1)
        per.append({"i": i, "handle": h.hex(), "blind_key": k.hex(), "delete_secret": d.hex(),
                    "delete_hash": sim.H(d).hex(), "blob_hashed": b0.hex(), "blob_hashed_sha3_256": sim.H(b0).hex(),
                    "blob_sealed": b1.hex()})
    derive = {"seed": seed.hex(), "salt": sim.salt(seed).hex(), "shares_from": "split.json, case xwing-3-of-5",
              "per_share": per}
    return derive, seed, blobs, case


def pointer(seed, blobs, case):
    c = bytes.fromhex(case["C"])
    view_sk = drbg("pointer/view_sk", 32)
    view_pk = x25519(view_sk, BASE)
    rows = []
    for mode in (sim.HASHED, sim.SEALED):
        body = (bytes([sim.VERSION, mode, case["t"], case["n"]]) + sim.u64(EPOCH) + seed + sim.H(c)
                + (b"".join(sim.H(b) for b in blobs[mode]) if mode == sim.HASHED else b""))
        e = drbg(f"pointer/e/{mode}", 32)
        ct, ss = sim.encaps(view_pk, e)
        tag = sim.H(b"pqsap/pointer-tag/v1", ss)[:1]
        sealed = aead_encrypt(sim.H(b"pqsap/pointer/v1", ss), sim.ZERO_NONCE, body, ct + tag)
        full = ct + tag + sealed

        class K:
            pass
        k = K()
        k.view_sk, k.view_pk = view_sk, view_pk
        opened = sim.open_pointer(k, full)
        assert opened and opened["seed"] == seed and opened["hc"] == sim.H(c)
        rows.append({"mode": mode, "body": body.hex(), "body_length": len(body),
                     "stand_in_kem": {"view_sk": view_sk.hex(), "view_pk": view_pk.hex(), "e": e.hex(),
                                      "kem_ct": ct.hex(), "ss": ss.hex(), "view_tag": tag.hex(),
                                      "pointer": full.hex()}})
    return {"layout": "0x01 || mode || t || n || u64be(epoch) || seed || H(C) || [H(b_1) .. H(b_n) in mode 0]",
            "epoch": EPOCH, "C_from": "split.json, case xwing-3-of-5", "cases": rows}


def commitment(seed, case):
    c = bytes.fromhex(case["C"])
    s = sim.salt(seed)
    return {"seed": seed.hex(), "salt": s.hex(), "C_from": "split.json, case xwing-3-of-5",
            "commitment": sim.H(b"pqsap/commit/v1", s, c).hex()}


def main():
    os.makedirs(OUT, exist_ok=True)
    split = split_cases()
    derive, seed, blobs, case = derive_and_blind(split)
    files = {"padding.json": padding(), "shuffle.json": shuffle(), "select.json": select(), "split.json": split,
             "derive-and-blind.json": derive, "pointer.json": pointer(seed, blobs, case),
             "commitment.json": commitment(seed, case)}
    digests = {}
    for name, data in files.items():
        raw = (json.dumps(data, indent=1) + "\n").encode()
        with open(os.path.join(OUT, name), "wb") as fh:
            fh.write(raw)
        digests[name] = hashlib.sha3_256(raw).hexdigest()
    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "status", "--porcelain", "delivery"], capture_output=True, text=True).stdout.strip()
    lines = ["# Test vectors for the threshold delivery draft", "",
             "Generated by `python3 -I -B delivery/vectors.py` from the repository root, at commit "
             f"`{commit[:7]}`{' (with uncommitted changes in delivery/: not a release)' if dirty else ''}.",
             "Every input comes from a labelled SHAKE256 stream (`pqsap/vectors/v1/<label>`), so a rerun gives the same bytes.",
             "The functions are `delivery/sim.py`'s. The pointer's KEM is the simulation's stand-in, a Diffie-Hellman KEM",
             "over X25519; the body it seals follows the draft and does not depend on the KEM.", "",
             "| file | what it pins | SHA3-256 |", "|---|---|---|"]
    what = {"padding.json": "Section 3, step 1: the padding", "shuffle.json": "Section 4: `compute_shuffled_index`",
            "select.json": "Section 4: `Select` over a fixed set", "split.json": "Section 3, step 2: Shamir over GF(2^8)",
            "derive-and-blind.json": "Section 3, steps 4 and 5: handles, blinding keys, deletion secrets, both modes",
            "pointer.json": "Section 5: the pointer body, both modes, and a stand-in pointer",
            "commitment.json": "Section 8: the salt and the commitment"}
    lines += [f"| `{n}` | {what[n]} | `{digests[n]}` |" for n in files]
    with open(os.path.join(OUT, "README.md"), "w") as fh:
        fh.write("\n".join(lines) + "\n")
    print(json.dumps(digests, indent=1))


if __name__ == "__main__":
    main()
