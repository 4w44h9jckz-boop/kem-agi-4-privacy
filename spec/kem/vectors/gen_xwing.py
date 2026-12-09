"""Extract the X-Wing test vectors from Appendix C of draft-connolly-cfrg-xwing-kem-06.

Usage: python3 gen_xwing.py draft-06.txt OUT.json
Fields: seed, sk, pk, eseed, ct, ss (hex). Page headers and footers are skipped.
"""
import json, re, sys

text = open(sys.argv[1]).read()
app = text[text.index("Appendix C.  Test vectors", text.index("Appendix B.")):]
fields, cur = [], None
for line in app.splitlines():
    if re.match(r"^(Connolly, et al\.|Internet-Draft)", line):
        continue
    m = re.match(r"^(seed|sk|pk|eseed|ct|ss)\s*([0-9a-f]*)\s*$", line)
    if m:
        cur = {"name": m.group(1), "hex": m.group(2)}
        fields.append(cur)
        continue
    m = re.match(r"^\s+([0-9a-f]+)\s*$", line)
    if m and cur is not None:
        cur["hex"] += m.group(1)
vecs, v = [], {}
for f in fields:
    if f["name"] == "seed" and v:
        vecs.append(v); v = {}
    v[f["name"]] = f["hex"]
if v:
    vecs.append(v)
for v in vecs:
    assert len(v["sk"]) == 64 and len(v["pk"]) == 2 * 1216 and len(v["eseed"]) == 128, v.keys()
    assert len(v["ct"]) == 2 * 1120 and len(v["ss"]) == 64
json.dump({"source": "draft-connolly-cfrg-xwing-kem-06, Appendix C", "vectors": vecs},
          open(sys.argv[2], "w"), indent=1)
print(len(vecs), "vectors")
