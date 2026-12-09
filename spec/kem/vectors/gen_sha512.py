"""Write SHA-512 test vectors from Python's hashlib.

The lengths cover the padding boundaries of FIPS 180-4 (one 128-byte block holds at most 111
message bytes) and the input lengths sntrup761 hashes (1 + 191, 1 + 64, 1 + 1158, 1 + 32 + 1039).

Usage: python3 gen_sha512.py OUT.json
"""
import hashlib, json, random, sys

rng = random.Random(180)
lens = [0, 1, 3, 55, 56, 64, 65, 111, 112, 113, 127, 128, 129, 192, 239, 240, 256, 1000, 1072, 1159]
vecs = []
for n in lens:
    m = bytes(rng.randrange(256) for _ in range(n))
    vecs.append({"msg": m.hex(), "sha512": hashlib.sha512(m).hexdigest()})
json.dump({"source": "python3 hashlib " + sys.version.split()[0], "vectors": vecs},
          open(sys.argv[1], "w"), indent=1)
