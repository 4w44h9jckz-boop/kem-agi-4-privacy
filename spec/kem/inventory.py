"""Run Inventory.lean over every module under CT/, KemSpec/ and KemImpl/ and print JSON lines.

Usage (from spec/kem, after `lake build`): python3 inventory.py LAKE > inventory.jsonl
"""
import json, os, pathlib, re, subprocess, sys, tempfile

lake = sys.argv[1] if len(sys.argv) > 1 else "lake"
here = pathlib.Path(__file__).resolve().parent
mods = sorted(str(p.relative_to(here).with_suffix("")).replace(os.sep, ".")
              for d in ("CT", "KemSpec", "KemImpl") for p in (here / d).rglob("*.lean"))
body = (here / "Inventory.lean").read_text()
with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
    f.write("".join(f"import {m}\n" for m in mods) + body)
    path = f.name
out = subprocess.run([lake, "env", "lean", path], cwd=here, capture_output=True, text=True)
os.unlink(path)
if out.returncode != 0:
    sys.stderr.write(out.stdout + out.stderr)
    sys.exit(1)
GENERATED = re.compile(r"\.(eq_\d+|eq_def|sizeOf_spec|inj|injEq|ofNat_ctorIdx|brecOn\.eq)$")
for line in out.stdout.splitlines():
    m = re.search(r"(\{.*\})\s*$", line)
    if m:
        j = json.loads(m.group(1))
        if not GENERATED.search(j["theorem"]):  # equation and constructor lemmas Lean generates
            print(json.dumps(j))
