#!/usr/bin/env python3
"""What does each key encapsulation mechanism cost a privacy protocol, natively?

Usage: python3 bench/data/bench_kems.py <liboqs-build-dir> <liboqs-commit> [seconds]

Written 2026-11-26 for a post on KEM agility for privacy protocols. Scanning
throughput per scheme decides whether a post-quantum scheme is deployable; this
measures every KEM family liboqs ships, natively, on one machine.

Method.
- liboqs's own `tests/speed_kem --info --duration <seconds> <alg>` for each KEM
  below. It reports keygen, encaps and decaps mean time and CPU cycles, and the
  implementation's public key, ciphertext, secret key and shared secret sizes,
  its claimed NIST level and whether it is IND-CCA. The build is the caller's;
  the build directory and the liboqs commit are recorded.
- `openssl speed ecdhx25519` for X25519, the classical KEM used in hybrids.
- `bench/data/ecdh_speed.c`, compiled here against the system OpenSSL, for one
  ECDH agreement through the EVP API on secp256k1, ERC-5564's scheme 1, and on
  X25519 for comparison with `openssl speed`. It sets up a context per
  agreement, as a scanner would.
- `hashlib.sha3_256` over the 1,120 bytes an X-Wing-style combiner hashes, by
  `timeit`, so a hybrid's scan cost can be summed from parts.

Exclusions: one shared cloud machine with no isolation, so the figures are a
scale, not a benchmark of record. liboqs chooses an implementation at run time
(AVX2 where it has one, reference code otherwise), and `speed_kem` does not say
which it chose; a KEM without an optimised implementation here, HQC for one,
may be much faster elsewhere. Desktop x86 only: no phone, no browser.
"""
import hashlib, os, re, subprocess, sys, timeit
sys.path.insert(0, "bench/data")
from _snapshot import write_snapshot

KEMS = [
    "ML-KEM-512", "ML-KEM-768", "ML-KEM-1024",
    "HQC-1", "HQC-3", "HQC-5",
    "BIKE-L1", "BIKE-L3", "BIKE-L5",
    "Classic-McEliece-348864", "Classic-McEliece-348864f", "Classic-McEliece-460896",
    "Classic-McEliece-6688128", "Classic-McEliece-8192128",
    "FrodoKEM-640-AES", "FrodoKEM-976-AES", "FrodoKEM-1344-AES",
    "sntrup761", "NTRU-HPS-2048-677",
]
ROW = re.compile(r"^(keygen|encaps|decaps)\s*\|\s*(\d+)\s*\|\s*([\d.]+)\s*\|\s*([\d.]+)\s*\|\s*([\d.]+)\s*\|\s*(\d+)")
INFO = re.compile(r"public key bytes: (\d+), ciphertext bytes: (\d+), secret key bytes: (\d+), "
                  r"shared secret key bytes: (\d+), NIST level: (\d+), IND-CCA: (\w)")


def oqs(build, alg, secs):
    out = subprocess.run([os.path.join(build, "tests", "speed_kem"), "--info", "--duration", secs, alg],
                         capture_output=True, text=True, timeout=1200).stdout
    row = {"alg": alg}
    for line in out.splitlines():
        m = ROW.match(line.strip())
        if m:
            row[m.group(1)] = {"iterations": int(m.group(2)), "mean_us": float(m.group(4)),
                               "stdev_us": float(m.group(5)), "cycles_mean": int(m.group(6))}
        m = INFO.search(line)
        if m:
            row.update(pk_bytes=int(m.group(1)), ct_bytes=int(m.group(2)), sk_bytes=int(m.group(3)),
                       ss_bytes=int(m.group(4)), nist_level=int(m.group(5)), ind_cca=m.group(6) == "Y")
    config = {k: v.strip() for k, v in re.findall(r"^(Compiler|OQS version|OpenSSL enabled|AES|SHA-3|"
                                                  r"OQS build flags|CPU exts active):\s*(.*)$", out, re.M)}
    return row, config


def x25519(secs):
    out = subprocess.run(["openssl", "speed", "-seconds", secs, "ecdhx25519"],
                         capture_output=True, text=True, timeout=600).stdout
    m = re.search(r"X25519\)\s+([\d.]+)s\s+([\d.]+)", out)
    ops = float(m.group(2))
    return {"alg": "X25519 (openssl speed)", "ops_per_s": ops, "decaps_equiv_us": round(1e6 / ops, 3),
            "pk_bytes": 32, "ct_bytes": 32, "ss_bytes": 32, "source_of_sizes": "RFC 7748"}


def evp(secs):
    exe = os.path.join(os.environ.get("TMPDIR", "/tmp"), "kem-agility-ecdh-speed")
    subprocess.run(["cc", "-O2", "-o", exe, "bench/data/ecdh_speed.c", "-lcrypto"], check=True)
    rows = []
    for curve, pk, src in (("secp256k1", 33, "SEC 1 compressed point, as ERC-5564 scheme 1 announces"),
                           ("X25519", 32, "RFC 7748")):
        out = subprocess.run([exe, curve, secs], capture_output=True, text=True, check=True).stdout.split()
        rows.append({"alg": f"{curve} ECDH (OpenSSL EVP, ecdh_speed.c)", "iterations": int(out[1]),
                     "decaps_equiv_us": float(out[2]), "pk_bytes": pk, "ct_bytes": pk, "ss_bytes": 32,
                     "source_of_sizes": src})
    return rows


def sha3_combiner():
    data = os.urandom(1120)
    n = 50000
    t = min(timeit.repeat(lambda: hashlib.sha3_256(data).digest(), number=n, repeat=5)) / n
    return {"op": "SHA3-256 over 1,120 bytes (python hashlib)", "mean_us": round(t * 1e6, 3)}


def main():
    build, commit = sys.argv[1], sys.argv[2]
    secs = sys.argv[3] if len(sys.argv) > 3 else "2"
    if os.environ.get("CI"):
        secs = "0.2"
    rows, config = [], {}
    for alg in KEMS:
        row, config = oqs(build, alg, secs)
        rows.append(row)
        print(alg, row.get("ct_bytes"), row.get("decaps", {}).get("mean_us"))
    cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "")
    ossl = subprocess.run(["openssl", "version"], capture_output=True, text=True).stdout.strip()
    path = write_snapshot("bench-kems", {
        "liboqs": {"tag": "0.16.0", "commit": commit, "build_dir": build, **config},
        "cpu": cpu, "nproc": os.cpu_count(), "openssl": ossl, "duration_s": float(secs),
        "kems": rows, "classical": [x25519(secs)] + evp(secs), "combiner": sha3_combiner(),
        "exclusions": ("one shared cloud machine with no isolation; liboqs picks an implementation at run "
                       "time and does not report which; desktop x86 only; python-timed rows carry call "
                       "overhead"),
    })
    print(path)


if __name__ == "__main__":
    main()
