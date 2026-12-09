"""Write SHA-3/SHAKE test vectors from Python's hashlib (OpenSSL's FIPS 202 code).

Usage: python3 gen_keccak.py OUT.json
"""
import hashlib, json, random, sys

rng = random.Random(202)
lens = [0, 1, 7, 8, 71, 72, 73, 135, 136, 137, 167, 168, 169, 300, 1000]
vecs = []
for n in lens:
    m = bytes(rng.randrange(256) for _ in range(n))
    vecs.append({
        "msg": m.hex(),
        "sha3_256": hashlib.sha3_256(m).hexdigest(),
        "sha3_512": hashlib.sha3_512(m).hexdigest(),
        "shake128_500": hashlib.shake_128(m).hexdigest(500),
        "shake256_300": hashlib.shake_256(m).hexdigest(300),
    })
json.dump({"source": "python3 hashlib " + sys.version.split()[0], "vectors": vecs},
          open(sys.argv[1], "w"), indent=1)
