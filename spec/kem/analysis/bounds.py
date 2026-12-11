"""Probabilities behind the bounded loops of the implementations in KemImpl/, and how much an
ML-KEM encapsulation's running time could say about the recipient's public key with SampleNTT
written as Algorithm 7 prints it, which is how KemImpl/MLKEM/Sample.lean wrote it until
2026-12-11. It now squeezes a fixed 5 blocks per entry and takes a branch, after declassifying
that it does, only when they give fewer than 256 coefficients.

Usage (from spec/kem): python3 analysis/bounds.py > OUT.json

Every probability is computed exactly with Python integers and printed as log2, unless the
entry says "bound" (a Chernoff bound) or "heuristic" (the usual assumption that a matrix or a
point behaves as a uniformly random one). Hash and XOF output is taken to be uniform.
"""
import json, sys
from fractions import Fraction
from math import comb, log, log2

import numpy as np


def lg(x):
    """log2 of a positive Fraction or int, exact inputs, float output."""
    x = Fraction(x)
    return log2(x.numerator) - log2(x.denominator)


def binom_lt(N, k, p):
    """P(Bin(N, p) < k) for a rational p, exactly."""
    a, b = p.numerator, p.denominator
    c = b - a
    return Fraction(sum(comb(N, j) * a**j * c**(N - j) for j in range(min(k, N + 1))), b**N)


def entropy(ps):
    fs = [float(q) for q in ps]
    return -sum(x * log2(x) for x in fs if x > 0)  # terms below 2^-1074 add nothing


def h2(p):
    p = float(p)
    return -p * log2(p) - (1 - p) * log2(1 - p)


# ---------------------------------------------------------------- ML-KEM SampleNTT (FIPS 203)
# Algorithm 7 reads 3-byte groups; each gives two 12-bit candidates, kept if below q = 3329.
# T = groups read until 256 are kept: P(T > t) = P(Bin(2t, p) < 256). A SHAKE128 block is 168
# bytes = 56 groups, so B (blocks squeezed) satisfies P(B > b) = P(Bin(112 b, p) < 256).
P_ACC = Fraction(3329, 4096)


def mlkem():
    out = {"accept_probability": "3329/4096"}
    out["log2_P_iterations_over_280"] = lg(binom_lt(560, 256, P_ACC))  # FIPS 203 Table 4: 2^-261
    # the sampler since 2026-12-11: 5 blocks, then the rare branch with sampleFuel = 1024 more
    out["log2_P_rare_branch_per_entry"] = lg(binom_lt(112 * 5, 256, P_ACC))
    out["log2_P_over_5_plus_1024_blocks"] = lg(binom_lt(112 * (5 + 1024), 256, P_ACC))
    # Algorithm 7 as printed, the sampler before 2026-12-11 (from here on)
    # blocks per entry
    tail = {b: binom_lt(112 * b, 256, P_ACC) for b in range(2, 12)}
    pB = {b: tail[b - 1] - tail[b] for b in range(3, 12)}
    out["P_blocks_per_entry"] = {b: float(pB[b]) for b in range(3, 7)}
    # groups per entry
    tT = {t: binom_lt(2 * t, 256, P_ACC) for t in range(127, 420)}
    pT = [tT[t - 1] - tT[t] for t in range(128, 420)]
    HT = entropy(pT)
    ET = sum(float(q) * t for q, t in zip(pT, range(128, 420)))
    HB = entropy(pB.values())
    # the accept/reject decisions up to the 256th kept candidate: E[N] h(p) bits (Wald), N the
    # candidates read; a function of rho, so at most 256 bits in all
    pattern = 256 / float(P_ACC) * h2(P_ACC)
    per_k = {}
    for name, k in (("ML-KEM-512", 2), ("ML-KEM-768", 3), ("ML-KEM-1024", 4)):
        e = k * k
        # total blocks over the k^2 entries
        dist = {0: Fraction(1)}
        for _ in range(e):
            nd = {}
            for s, q in dist.items():
                for b, r in pB.items():
                    nd[s + b] = nd.get(s + b, 0) + q * r
            dist = nd
        # fixed number of blocks per entry so that all k^2 entries finish with probability
        # 1 - 2^-128 (a branch-free sampler would squeeze this many and compact the kept
        # candidates without secret-dependent branches or indices)
        fixed = next(b for b in range(3, 40) if lg(e * tail[b]) <= -128)
        per_k[name] = {
            "entries": e,
            "P_some_entry_needs_more_than_3_blocks": float(1 - pB[3] ** e),
            "P_total_blocks": {s: float(q) for s, q in sorted(dist.items()) if q > Fraction(1, 10**9)},
            "bits_total_blocks": entropy(dist.values()),
            "bits_blocks_per_entry": e * HB,
            "bits_groups_per_entry": e * HT,
            "bits_accept_pattern_cap_256": min(256.0, e * pattern),
            "blocks_per_entry_for_2^-128": fixed,
            "log2_P_fixed_blocks_insufficient": lg(e * tail[fixed]),
            "log2_P_rare_branch_some_entry_union_bound": lg(e * tail[5]),
        }
    out["expected_groups_per_entry"] = ET
    out["bits_accept_pattern_per_entry"] = pattern
    out["parameter_sets"] = per_k
    return out


# ---------------------------------------------------------------- sntrup761 KeyGen (NTRU Prime)
# g is drawn until it is invertible in R/3 = F3[x]/(x^761 - x - 1); the program allows 16
# draws. With g uniform in R/3 and x^761 - x - 1 squarefree with irreducible factors of degrees
# d_i, P(g not invertible) = 1 - prod (1 - 3^-d_i).
def f3_trim(a):
    a = np.asarray(a, dtype=np.int64) % 3
    nz = np.nonzero(a)[0]
    return a[: nz[-1] + 1] if len(nz) else a[:0]


def f3_mod(a, b):
    a = f3_trim(a).copy(); b = f3_trim(b)
    db = len(b) - 1
    inv = 1 if b[-1] == 1 else 2
    while len(a) - 1 >= db and len(a):
        c = (a[-1] * inv) % 3
        s = len(a) - 1 - db
        a[s:] = (a[s:] - c * b) % 3
        a = f3_trim(a)
    return a


def f3_gcd(a, b):
    a, b = f3_trim(a), f3_trim(b)
    while len(b):
        a, b = b, f3_mod(a, b)
    return a * (1 if a[-1] == 1 else 2) % 3


def f3_div(a, b):
    a = f3_trim(a).copy(); b = f3_trim(b)
    db = len(b) - 1
    inv = 1 if b[-1] == 1 else 2
    q = np.zeros(max(len(a) - db, 1), dtype=np.int64)
    while len(a) - 1 >= db and len(a):
        c = (a[-1] * inv) % 3
        s = len(a) - 1 - db
        q[s] = c
        a[s:] = (a[s:] - c * b) % 3
        a = f3_trim(a)
    assert len(a) == 0
    return f3_trim(q)


def sntrup761():
    p = 761
    f = np.zeros(p + 1, dtype=np.int64); f[0] = 2; f[1] = 2; f[p] = 1  # x^p - x - 1 mod 3
    df = f3_trim([(i * int(f[i])) % 3 for i in range(1, p + 1)])
    assert len(f3_gcd(f, df)) == 1, "not squarefree"

    def frob(h):  # h^3 mod f, using x^p = x + 1
        r = np.zeros(3 * (p - 1) + 1, dtype=np.int64)
        r[: 3 * len(h): 3] = h
        for e in range(len(r) - 1, p - 1, -1):
            c = r[e]
            if c:
                r[e - p + 1] += c; r[e - p] += c; r[e] = 0
        return f3_trim(r[:p])

    h = np.array([0, 1], dtype=np.int64)  # x
    rest = f.copy(); degrees = []
    d = 0
    while len(rest) - 1 >= 2 * (d + 1):
        d += 1
        h = frob(h)
        hx = h.copy() if len(h) >= 2 else np.pad(h, (0, 2 - len(h)))
        hx[1] = (hx[1] - 1) % 3
        g = f3_gcd(rest, hx)
        if len(g) > 1:
            degrees += [d] * ((len(g) - 1) // d)
            rest = f3_div(rest, g)
    if len(rest) > 1:
        degrees.append(len(rest) - 1)
    assert sum(degrees) == p
    inv = Fraction(1)
    for d in degrees:
        inv *= 1 - Fraction(1, 3**d)
    fail = 1 - inv
    return {"factor_degrees_of_x^761-x-1_mod_3": sorted(degrees),
            "P_g_not_invertible": float(fail),
            "draws": 16,
            "log2_P_all_16_draws_fail": lg(fail**16)}


# ---------------------------------------------------------------- Classic McEliece
MCE = {"Classic-McEliece-348864": (12, 3488, 64), "Classic-McEliece-460896": (13, 4608, 96)}


def mceliece():
    out = {}
    for name, (m, n, t) in MCE.items():
        q = 2**m
        tau = t if n == q else 2 * t
        # FixedWeight (Section 5.4): tau values of m bits, at least t below n, the first t distinct
        enough = 1 - binom_lt(tau, t, Fraction(n, q))
        distinct = Fraction(1)
        for i in range(t):
            distinct *= Fraction(n - i, n)
        s = enough * distinct
        # KeyGen (Section 5.3), heuristic: the mt x n matrix is systematic with the probability
        # of a uniform mt x mt binary matrix being invertible; the q field-ordering values are
        # distinct; the irreducibility step fails with probability below q^-(t/2) (ignored)
        sys_p = Fraction(1)
        for i in range(1, m * t + 1):
            sys_p *= 1 - Fraction(1, 2**i)
        ford = Fraction(1)
        for i in range(q):
            ford *= Fraction(2**32 - i, 2**32)
        kg = sys_p * ford
        out[name] = {"tau": tau,
                     "fixed_weight_attempt_success": float(s),
                     "encap_attempts": 256,
                     "log2_P_all_256_attempts_fail": lg((1 - s) ** 256),
                     "keygen_attempt_success_heuristic": float(kg),
                     "keygen_attempts": 1000,
                     "log2_P_all_1000_keygen_attempts_fail_heuristic": 1000 * log2(1 - float(kg))}
    return out


# ---------------------------------------------------------------- HQC SampleFixedWeightVect$
HQC = {"HQC-1": (17669, 66), "HQC-3": (35851, 100), "HQC-5": (57637, 131)}


def hqc():
    out = {}
    for name, (n, w) in HQC.items():
        thr = (2**24 // n) * n
        # keygen fills two supports of weight w from one stream: 2w distinct-in-their-support
        # candidates. Each candidate is usable with probability at least
        # (thr / 2^24) (1 - (w - 1) / n); bound P(Bin(N, q0) < 2w) by Chernoff.
        q0 = thr / 2**24 * (1 - (w - 1) / n)
        N = 10000 * 136
        a = 2 * w / N
        kl = a * log(a / q0) + (1 - a) * log((1 - a) / (1 - q0))
        out[name] = {"accept_probability": thr / 2**24, "batches": 10000, "candidates": N,
                     "log2_P_supports_not_full_bound": -N * kl / log(2)}
    return out


# ---------------------------------------------------------------- CSIDH (Isogeny.lean)
def small_odd_primes(k):
    ps, x = [], 3
    while len(ps) < k:
        if all(x % d for d in range(3, int(x**0.5) + 1, 2)):
            ps.append(x)
        x += 2
    return ps


CSIDH = {"CSIDH-512": (small_odd_primes(73) + [587], 5, 100, 2),
         "CSIDH-1024": (small_odd_primes(129) + [983], 2, 100, 8)}  # rounds were 60 before 2026-12-10


def csidh():
    out = {}
    for name, (ells, m, rounds, bufs) in CSIDH.items():
        # Each prime needs m rounds in which the point's ell-part is non-trivial (probability
        # 1 - 1/ell, heuristic: uniform points, independent across primes and rounds).
        ok = Fraction(1); worst = None
        for ell in ells:
            f = binom_lt(rounds, m, Fraction(ell - 1, ell))
            ok *= 1 - f
            worst = worst or (ell, lg(f))
        # private key sampling: 128 * bufs signed 4-bit values, each kept with probability
        # (2m + 1) / 16, n needed
        keep = binom_lt(128 * bufs, len(ells), Fraction(2 * m + 1, 16))
        def fail(r):
            ok = Fraction(1)
            for ell in ells:
                ok *= 1 - binom_lt(r, m, Fraction(ell - 1, ell))
            return 1 - ok
        need = next(r for r in range(1, 400) if lg(fail(r)) <= -128)
        out[name] = {"primes": len(ells), "m": m, "rounds": rounds, "rounds_for_2^-128": need,
                     "log2_P_rounds_exhausted_at_60": lg(fail(60)),
                     "log2_P_rounds_exhausted_heuristic": lg(1 - ok),
                     "smallest_prime_and_its_log2_P": worst,
                     "key_values_read": 128 * bufs,
                     "log2_P_key_sampling_short": lg(keep)}
    return out


if __name__ == "__main__":
    res = {"ML-KEM SampleNTT": mlkem(), "sntrup761 KeyGen": sntrup761(),
           "Classic McEliece": mceliece(), "HQC": hqc(), "CSIDH": csidh()}
    json.dump(res, sys.stdout, indent=1)
    print()
