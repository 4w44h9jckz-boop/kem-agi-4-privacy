"""Extracts the test vectors of draft-connolly-cfrg-xwing-kem (Appendix C) from
the IETF text of a draft into JSON.

Usage: python3 wallet/scripts/xwing_draft_vectors.py draft-connolly-cfrg-xwing-kem-11.txt > out.json
The texts are at https://www.ietf.org/archive/id/draft-connolly-cfrg-xwing-kem-NN.txt
"""
import json, re, sys

text = open(sys.argv[1]).read()
start = text.index("\nAppendix C.")
body = text[start + 1:]
end = re.search(r"\nAppendix D\.", body)
body = body[: end.start()] if end else body
# Drop page footers/headers (lines with "[Page" or the running header).
lines = [l for l in body.splitlines() if "[Page" not in l and not l.startswith("Internet-Draft")]
vectors, cur, key = [], {}, None
for l in lines[1:]:
    m = re.match(r"^(seed|sk|pk|eseed|ct|ss)\s*([0-9a-f]*)\s*$", l.strip())
    if m:
        key = m.group(1)
        if key == "seed" and cur:
            vectors.append(cur)
            cur = {}
        cur[key] = m.group(2)
        continue
    h = l.strip()
    if key and re.fullmatch(r"[0-9a-f]+", h):
        cur[key] += h
if cur:
    vectors.append(cur)
print(json.dumps({"source": sys.argv[1].split("/")[-1], "vectors": vectors}, indent=1))
