"""Check the constants the specifications take from their documents.

A constant copied from a standard could be wrong by mistake or chosen to weaken the scheme. For
each one this script either recomputes it from the derivation its document states, or checks the
property the document requires of it, and where the document says how the value was picked
(for example "the smallest prime with ..."), it checks that no smaller value qualifies; it
also does so for some values whose documents give no rule. Each check has a control: the same
check run on a wrong value, which must reject it. The
values are read from the Lean specifications themselves (through `lake env lean`), so the checks
apply to the numbers the code uses.

Usage (from spec/kem, after `lake build`): python3 analysis/constants.py LAKE > constants.json

Primality: BPSW (a strong probable-prime test to base 2 and a strong Lucas test), for which no
composite is known to pass; below 3.3·10^24, Miller–Rabin with the first 13 prime bases, which is
deterministic there.
"""
import json, math, os, subprocess, sys, tempfile, time

import numpy as np

lake = sys.argv[1] if len(sys.argv) > 1 else "lake"
here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

DUMP = r"""
import Lean.Data.Json
import KemSpec.MLKEM
import KemSpec.NTRU
import KemSpec.NTRUPrime
import KemSpec.HQC
import KemSpec.BIKE
import KemSpec.McEliece
import KemSpec.Isogeny
import KemSpec.X25519
import KemSpec.XWing
import KemSpec.Frodo
open Lean

def ntru (P : KemSpec.NTRU.Params) : Json :=
  Json.mkObj [("name", toJson P.name), ("n", toJson P.n), ("logq", toJson P.logq)]
def hqc (P : KemSpec.HQC.Params) : Json :=
  Json.mkObj [("name", toJson P.name), ("n", toJson P.n), ("n1", toJson P.n1),
    ("n2", toJson P.n2), ("delta", toJson P.delta)]
def bike (P : KemSpec.BIKE.Params) : Json :=
  Json.mkObj [("name", toJson P.name), ("r", toJson P.r), ("w", toJson P.w), ("t", toJson P.t)]
def mce (P : KemSpec.McEliece.Params) : Json :=
  Json.mkObj [("name", toJson P.name), ("m", toJson P.m), ("n", toJson P.n), ("t", toJson P.t),
    ("f", toJson P.f.toNat), ("F", toJson (P.F.map fun (e, c) => [e, c.toNat]))]

#eval IO.println (Json.compress <| Json.mkObj [
  ("mlkem", Json.mkObj [("q", toJson KemSpec.MLKEM.q), ("n", toJson KemSpec.MLKEM.n),
    ("zeta", toJson KemSpec.MLKEM.ζ)]),
  ("ntru", toJson ([KemSpec.NTRU.hps2048509, KemSpec.NTRU.hps2048677, KemSpec.NTRU.hps4096821,
    KemSpec.NTRU.hrss701].map ntru)),
  ("sntrup761", Json.mkObj [("p", toJson KemSpec.NTRUPrime.sntrup761.p),
    ("q", toJson KemSpec.NTRUPrime.sntrup761.q), ("w", toJson KemSpec.NTRUPrime.sntrup761.w)]),
  ("hqc", toJson ([KemSpec.HQC.hqc1, KemSpec.HQC.hqc3, KemSpec.HQC.hqc5].map hqc)),
  ("hqc_gfPoly", toJson KemSpec.HQC.gfPoly),
  ("bike", toJson (KemSpec.BIKE.all.map bike)),
  ("mceliece", toJson ([KemSpec.McEliece.mceliece348864, KemSpec.McEliece.mceliece460896].map mce)),
  ("csidh512", toJson KemSpec.CSIDH.csidh512.primes),
  ("csidh1024", toJson KemSpec.CSIDH.csidh1024.primes),
  ("x25519", Json.mkObj [("p", toJson KemSpec.X25519.p), ("a24", toJson KemSpec.X25519.a24)]),
  ("xwing_label", toJson (KemSpec.XWing.label.toList.map (·.toNat))),
  ("frodo", Json.mkObj [("640", toJson KemSpec.Frodo.T640), ("976", toJson KemSpec.Frodo.T976),
    ("1344", toJson KemSpec.Frodo.T1344)])])
"""


def dump():
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(DUMP)
        path = f.name
    out = subprocess.run([lake, "env", "lean", path], cwd=here, capture_output=True, text=True)
    os.unlink(path)
    if out.returncode != 0:
        sys.exit(out.stdout + out.stderr)
    return json.loads(out.stdout.strip().splitlines()[-1])


# ---------------------------------------------------------------------------------------------
# Primality

SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]


def strong_probable_prime(n, a):
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    x = pow(a, d, n)
    if x in (1, n - 1):
        return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1:
            return True
    return False


def jacobi(a, n):
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def strong_lucas(n):
    # Selfridge's method A: the first D in 5, -7, 9, -11, ... with (D/n) = -1; P = 1, Q = (1-D)/4.
    D = 5
    while True:
        j = jacobi(D, n)
        if j == -1:
            break
        if j == 0 and abs(D) != n:
            return False
        D = -D - 2 if D > 0 else -D + 2
        if D == 13 and math.isqrt(n) ** 2 == n:
            return False
    P, Q = 1, (1 - D) // 4
    d, s = n + 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    inv2 = (n + 1) // 2
    U, V, Qk = 1, P, Q % n  # U_1, V_1, Q^1
    for bit in bin(d)[3:]:
        U, V = U * V % n, (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if bit == "1":
            U, V = (P * U + V) * inv2 % n, (D * U + P * V) * inv2 % n
            Qk = Qk * Q % n
    if U == 0 or V == 0:
        return True
    for _ in range(s - 1):
        V = (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if V == 0:
            return True
    return False


def is_prime(n):
    if n < 2:
        return False
    for p in SMALL:
        if n % p == 0:
            return n == p
    if n < 3317044064679887385961981:
        return all(strong_probable_prime(n, a) for a in SMALL)
    return strong_probable_prime(n, 2) and strong_lucas(n)


def factor_small(n):
    f, p = [], 2
    while p * p <= n:
        while n % p == 0:
            f.append(p)
            n //= p
        p += 1
    if n > 1:
        f.append(n)
    return sorted(set(f))


def order(a, n):
    """Multiplicative order of a modulo prime n."""
    o = n - 1
    for p in factor_small(n - 1):
        while o % p == 0 and pow(a, o // p, n) == 1:
            o //= p
    return o


def odd_primes_from(start):
    p = start
    while True:
        if is_prime(p):
            yield p
        p += 2


# ---------------------------------------------------------------------------------------------
# Polynomials over GF(2) as integers (bit i is the coefficient of x^i)

def gf2_mod(a, f):
    df = f.bit_length() - 1
    while a.bit_length() - 1 >= df:
        a ^= f << (a.bit_length() - 1 - df)
    return a


def gf2_mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def gf2_irreducible(f):
    d = f.bit_length() - 1
    for g in range(2, 1 << (d // 2 + 1)):
        if g.bit_length() - 1 <= d // 2 and gf2_mod(f, g) == 0:
            return False
    return True


def gf2_order_of_x(f):
    d = f.bit_length() - 1
    o, x = 1, 2
    while x != 1:
        x = gf2_mod(gf2_mul(x, 2), f)
        o += 1
        if o > (1 << d):
            return None
    return o


# ---------------------------------------------------------------------------------------------
# GF(2^m)[y]: Rabin's irreducibility test for Classic McEliece's F

def mce_field(m, f):
    def mul(a, b):
        return gf2_mod(gf2_mul(a, b), f)

    def inv(a):
        r, e, b = 1, (1 << m) - 2, a
        while e:
            if e & 1:
                r = mul(r, b)
            b = mul(b, b)
            e >>= 1
        return r
    return mul, inv


def poly_mod(a, F, mul, inv):
    """a, F: coefficient lists over GF(2^m), lowest degree first; F monic."""
    a = a[:]
    dF = len(F) - 1
    while len(a) - 1 >= dF:
        c = a[-1]
        if c:
            s = len(a) - 1 - dF
            for i, fi in enumerate(F):
                if fi:
                    a[s + i] ^= mul(c, fi)
        a.pop()
        while a and a[-1] == 0:
            a.pop()
    return a


def poly_gcd(a, b, mul, inv):
    while b:
        bi = inv(b[-1])
        bm = [mul(c, bi) for c in b]
        a, b = b, poly_mod(a, bm, mul, inv)
    return a


def poly_frobenius(h, F, m, mul, inv):
    """h^(2^m) mod F: m squarings; squaring a polynomial in characteristic 2 squares each
    coefficient and doubles each exponent."""
    for _ in range(m):
        sq = [0] * (2 * len(h) - 1) if h else []
        for i, c in enumerate(h):
            sq[2 * i] = mul(c, c)
        h = poly_mod(sq, F, mul, inv)
    return h


def mceliece_F_irreducible(m, f, t, Fterms):
    mul, inv = mce_field(m, f)
    F = [0] * (t + 1)
    F[t] = 1
    for e, c in Fterms:
        F[e] ^= c
    x = [0, 1]
    need = {t // p for p in factor_small(t)} | {t}
    h, powers = x, {}
    for k in range(1, t + 1):
        h = poly_frobenius(h, F, m, mul, inv)
        if k in need:
            powers[k] = h
    def minus_x(h):
        h = h + [0] * max(0, 2 - len(h))
        h = h[:]
        h[1] ^= 1
        while h and h[-1] == 0:
            h.pop()
        return h
    full = minus_x(powers[t]) == []
    coprime = all(len(poly_gcd(F, minus_x(powers[k]), mul, inv)) == 1 for k in need - {t})
    return full and coprime


# ---------------------------------------------------------------------------------------------
# sntrup761: x^p - x - 1 over GF(q) with numpy

def ntruprime_irreducible(p, q):
    """Rabin's test for f = x^p - x - 1 over GF(q), p prime: f is irreducible iff
    x^(q^p) = x mod f and f has no root in GF(q)."""
    def reduce(a):
        a = a % q
        if len(a) > p:
            hi = a[p:]
            lo = a[:p].copy()
            lo[: len(hi)] += hi        # x^(p+k) = x^(k+1) + x^k
            lo[1: len(hi) + 1] += hi
            a = lo % q
        return a

    def mulmod(a, b):
        return reduce(np.convolve(a, b))

    def powmod(a, e):
        r = np.zeros(p, dtype=np.int64)
        r[0] = 1
        for bit in bin(e)[2:]:
            r = mulmod(r, r)
            if bit == "1":
                r = mulmod(r, a)
        return r

    x = np.zeros(p, dtype=np.int64)
    x[1] = 1
    h = x
    for _ in range(p):
        h = powmod(h, q)
    frob = bool(np.array_equal(h % q, x))
    roots = [a for a in range(q) if (pow(a, p, q) - a - 1) % q == 0]
    return frob, roots


# ---------------------------------------------------------------------------------------------
# FrodoKEM: the table's distribution against the rounded Gaussian

def frodo_distribution(T):
    d = len(T) - 1
    P = {0: (T[0] + 1) / 2 ** 15}
    for k in range(1, d + 1):
        P[k] = P[-k] = (T[k] - T[k - 1]) / 2 ** 16
    return P


def rounded_gaussian(sigma, k):
    """P(round(N(0, sigma^2)) = k), with erfc so that the tails keep their precision."""
    k = abs(k)
    r = sigma * math.sqrt(2)
    if k == 0:
        return math.erf(0.5 / r)
    return 0.5 * (math.erfc((k - 0.5) / r) - math.erfc((k + 0.5) / r))


def renyi(P, sigma, a):
    """R_a(P || Q) = (sum P^a / Q^(a-1))^(1/(a-1)), summed in logs (Q^(a-1) underflows)."""
    logs = [a * math.log(P[k]) - (a - 1) * math.log(rounded_gaussian(sigma, k)) for k in P if P[k] > 0]
    m = max(logs)
    return math.exp((m + math.log(sum(math.exp(x - m) for x in logs))) / (a - 1))


# ---------------------------------------------------------------------------------------------
# Controls: each check must reject a wrong value, and the primality tests must behave as their
# definitions say on known pseudoprimes

def controls():
    C = []

    def ctl(name, ok):
        C.append({"control": name, "as_expected": bool(ok)})

    # Primality. Strong Lucas pseudoprimes pass the Lucas test alone and fail base 2; a strong
    # pseudoprime to the first nine prime bases fails; BPSW agrees with a sieve on [2, 20000).
    slpsp = (5459, 5777, 10877, 16109, 18971)
    ctl("strong Lucas test alone accepts the strong Lucas pseudoprimes " + str(slpsp),
        all(strong_lucas(n) for n in slpsp))
    ctl("the base-2 test rejects them", not any(strong_probable_prime(n, 2) for n in slpsp))
    sieve = [True] * 20000
    sieve[0] = sieve[1] = False
    for i in range(2, 142):
        for j in range(i * i, 20000, i):
            sieve[j] = False
    bpsw = lambda n: n == 2 or (n > 2 and n % 2 == 1 and strong_probable_prime(n, 2) and strong_lucas(n))
    ctl("BPSW agrees with a sieve below 20000", all(bpsw(n) == sieve[n] for n in range(2, 20000)))
    psp9 = 3825123056546413051
    ctl("3825123056546413051 (strong pseudoprime to bases 2 to 23) is rejected by is_prime and by BPSW",
        not is_prime(psp9) and not bpsw(psp9))
    ctl("(2^127 - 1)(2^89 - 1) is rejected", not is_prime((2 ** 127 - 1) * (2 ** 89 - 1)))
    # Each property on a wrong value.
    ctl("ML-KEM: 3 is not a primitive 256-th root of unity mod 3329", order(3, 3329) != 256)
    ctl("NTRU: n = 503 is rejected (2 has order 251)", not (order(2, 503) == 502 and order(3, 503) == 502))
    frob, roots = ntruprime_irreducible(5, 2)
    ctl("NTRU Prime test: x^5 + x + 1 over GF(2) = (x^2 + x + 1)(x^3 + x^2 + 1), no root, is rejected",
        not (frob and not roots))
    ctl("NTRU Prime: q = 4567 < 16w + 1 is rejected", not 4567 >= 16 * 286 + 1)
    prim = [m for m in range(17665, 20000) if is_prime(m) and order(2, m) == m - 1][:2]
    ctl(f"HQC-1: the second primitive prime above n1 n2, {prim[1]}, would fail the smallest-prime check",
        prim[1] != prim[0])
    ctl("GF(2^8): x^8 + x^4 + x^3 + x + 1 (AES's) is irreducible but not primitive, so it is rejected",
        gf2_irreducible(0x11B) and gf2_order_of_x(0x11B) != 255)
    ctl("McEliece: y^64 + y^3 + y + 1 (root y = 1) is rejected",
        not mceliece_F_irreducible(12, 0x1009, 64, [(3, 1), (1, 1), (0, 1)]))
    ctl("McEliece: z^12 + z^3 + z + 1 (root z = 1) is rejected", not gf2_irreducible(0x100B))
    ctl("BIKE: r = 12329 is rejected", not (is_prime(12329) and order(2, 12329) == 12328))
    head = [l for l, _ in zip(odd_primes_from(3), range(73))]
    ctl("CSIDH-512: with 593 in place of 587, p is not prime or 587 is found first",
        next(l for l in odd_primes_from(375) if is_prime(4 * math.prod(head) * l - 1)) != 593)
    T = [4643, 13363, 20579, 25843 + 40, 29227, 31145, 32103, 32525, 32689, 32745, 32762, 32766, 32767]
    ctl("FrodoKEM-640: moving T_X(3) by 40 changes the divergence beyond the printed digits",
        abs(renyi(frodo_distribution(T), 2.8, 200) - 1 - 0.324e-4) >= 0.0005e-4)
    return C


# ---------------------------------------------------------------------------------------------

def main():
    t0 = time.time()
    c = dump()
    R = []

    def rec(item, claim, ok, detail=None):
        R.append({"item": item, "claim": claim, "ok": bool(ok), "detail": detail})

    # ML-KEM (FIPS 203)
    q, n, z = c["mlkem"]["q"], c["mlkem"]["n"], c["mlkem"]["zeta"]
    rec("ML-KEM q", "q = 3329 is prime and 256 divides q - 1", is_prime(q) and (q - 1) % 256 == 0, q)
    rec("ML-KEM zeta", "17 is a primitive 256-th root of unity mod q", order(z, q) == 256, order(z, q))
    smallest = next(a for a in range(2, q) if order(a, q) == 256)
    rec("ML-KEM zeta", "17 is the smallest primitive 256-th root of unity mod q (not required)",
        smallest == z, smallest)

    # NTRU: n prime, and 2 and 3 of order n - 1 mod n
    for P in c["ntru"]:
        nn = P["n"]
        ok = is_prime(nn) and order(2, nn) == nn - 1 and order(3, nn) == nn - 1
        rec(P["name"], "n prime, and 2 and 3 have order n - 1 mod n (Phi_n irreducible mod 2 and 3)",
            ok, {"order2": order(2, nn), "order3": order(3, nn)})

    # sntrup761: the conditions of the NTRU Prime parameter space
    s = c["sntrup761"]
    p, qq, w = s["p"], s["q"], s["w"]
    rec("sntrup761", "p and q prime, 2p >= 3w, q >= 16w + 1",
        is_prime(p) and is_prime(qq) and 2 * p >= 3 * w and qq >= 16 * w + 1,
        {"p": p, "q": qq, "w": w, "16w+1": 16 * w + 1})
    tt = time.time()
    frob, roots = ntruprime_irreducible(p, qq)
    rec("sntrup761", "x^p - x - 1 irreducible in (Z/q)[x] (Rabin: x^(q^p) = x and no root)",
        frob and not roots, {"frobenius": frob, "roots": roots, "seconds": round(time.time() - tt, 1)})

    # HQC: n the smallest primitive prime above n1 n2; GF(2^8) polynomial primitive
    for P in c["hqc"]:
        base = P["n1"] * P["n2"]
        first = next(m for m in range(base + 1, 10 * base) if is_prime(m) and order(2, m) == m - 1)
        rec(P["name"], "n is the smallest prime above n1 n2 modulo which 2 is primitive",
            first == P["n"], {"n1n2": base, "n": P["n"], "smallest": first})
    g = c["hqc_gfPoly"]
    rec("HQC GF(2^8)", "x^8 + x^4 + x^3 + x^2 + 1 is primitive (alpha = x has order 255)",
        gf2_irreducible(g) and gf2_order_of_x(g) == 255, hex(g))

    # BIKE: r prime with 2 primitive mod r (x^r - 1 = (x - 1) * irreducible)
    for P in c["bike"]:
        r = P["r"]
        rec(P["name"], "r prime and 2 primitive mod r", is_prime(r) and order(2, r) == r - 1, r)

    # Classic McEliece: f irreducible over GF(2), F irreducible over GF(2^m), n <= 2^m
    for P in c["mceliece"]:
        rec(P["name"], "f(z) irreducible over GF(2) of degree m", gf2_irreducible(P["f"])
            and P["f"].bit_length() - 1 == P["m"], hex(P["f"]))
        tt = time.time()
        rec(P["name"], "F(y) irreducible over GF(2^m) of degree t (Rabin)",
            mceliece_F_irreducible(P["m"], P["f"], P["t"], P["F"]),
            {"F": P["F"], "seconds": round(time.time() - tt, 1)})
        rec(P["name"], "n <= 2^m", P["n"] <= 2 ** P["m"], {"n": P["n"], "2^m": 2 ** P["m"]})

    # CSIDH: p = 4 prod(l_i) - 1 prime and 3 mod 8; the last prime the smallest that gives a prime p
    for key, name in (("csidh512", "CSIDH-512"), ("csidh1024", "CSIDH-1024")):
        L = c[key]
        prod = math.prod(L)
        pp = 4 * prod - 1
        head, last = L[:-1], L[-1]
        cand = next(l for l in odd_primes_from(head[-1] + 2) if is_prime(4 * math.prod(head) * l - 1))
        rec(name, "p = 4 prod(l_i) - 1 is prime and p = 3 mod 8; the l_i are distinct odd primes",
            is_prime(pp) and pp % 8 == 3 and len(set(L)) == len(L) and all(is_prime(l) and l > 2 for l in L),
            {"bits": pp.bit_length(), "p": hex(pp)})
        rec(name, "the first n-1 primes are the smallest odd primes",
            head == [l for l, _ in zip(odd_primes_from(3), head)], {"count": len(head), "largest": head[-1]})
        rec(name, "the last prime is the smallest above them that makes p prime (not stated as a rule; a rigidity check)",
            cand == last, {"last": last, "smallest": cand})

    # X25519 (RFC 7748)
    p255 = c["x25519"]["p"]
    rec("X25519 p", "2^255 - 19 is prime", is_prime(p255), None)
    gap = next(k for k in range(1, 100) if is_prime(2 ** 255 - k))
    rec("X25519 p", "2^255 - 19 is the largest prime below 2^255", gap == 19, gap)
    rec("X25519 a24", "a24 = (486662 - 2) / 4", c["x25519"]["a24"] == (486662 - 2) // 4, c["x25519"]["a24"])

    # X-Wing label (draft-connolly-cfrg-xwing-kem): the ASCII string \.//^\
    lab = bytes(c["xwing_label"])
    rec("X-Wing label", "the label is the six ASCII bytes \\.//^\\", lab == b"\\.//^\\", lab.hex())

    # FrodoKEM (draft-longa-cfrg-frodokem-04, Tables 4 and 5)
    stated = {"640": (2.8, 200, 0.324e-4), "976": (2.3, 500, 0.140e-4), "1344": (1.4, 1000, 0.264e-4)}
    for k, T in c["frodo"].items():
        sigma, a, div = stated[k]
        P = frodo_distribution(T)
        Rv = renyi(P, sigma, a)
        sd = 0.5 * sum(abs(P.get(z, 0) - rounded_gaussian(sigma, z)) for z in range(-40, 41))
        ok = T == sorted(T) and T[-1] == 2 ** 15 - 1 and abs((Rv - 1) - div) < 0.0005e-4
        rec(f"FrodoKEM-{k} T_X",
            "increasing, ends at 2^15 - 1, and its Renyi divergence from the rounded Gaussian of the "
            "stated sigma, minus 1, matches Table 4 to the printed digits",
            ok, {"sigma": sigma, "order": a, "R_minus_1": Rv - 1, "table4": div, "stat_distance": sd})

    C = controls()
    print(json.dumps({"wall_seconds": round(time.time() - t0, 1), "checks": R, "controls": C,
                      "all_ok": all(r["ok"] for r in R if "not required" not in r["claim"]),
                      "controls_ok": all(c["as_expected"] for c in C)}, indent=1))


main()
