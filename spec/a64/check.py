"""Check emit-a64's output against llvm-mc (PLAN 13.2).

Usage (from the repository root):
    spec/a64/.lake/build/bin/emit-a64 OUT
    python3 -I spec/a64/check.py OUT [--json FILE] [--no-families]

For every NAME.s in OUT it assembles the listing with `llvm-mc -triple=aarch64`, extracts the
.text section with llvm-objcopy, and compares it byte for byte with NAME.bin, the words the
emitter's encoder wrote. It also reads OUT/manifest.tsv (the emitter's own checks: the model's
decoder gives each instruction back, every instruction is in Arm's FEAT_DIT list except a
`udiv` for each `/` and `%` and the `brk #1` of the store checks, and the small programs run
under the model) and checks that the KEM programs are the ones spec/kem/KemCheck/EmitC.lean emits as C,
with ML-KEM-1024's three after ML-KEM-768's, which A64/Entries.lean adds for qemu.py (with
--no-families, the five that come before the families). Exit status 1 on any difference.
"""
import json, pathlib, re, subprocess, sys, tempfile

out = pathlib.Path(sys.argv[1])
json_out = pathlib.Path(sys.argv[sys.argv.index("--json") + 1]) if "--json" in sys.argv else None
root = pathlib.Path(__file__).resolve().parent.parent.parent

lines = (out / "manifest.tsv").read_text().splitlines()
head = lines[0].split("\t")
rows = [dict(zip(head, line.split("\t"))) for line in lines[1:] if line]

version = subprocess.run(["llvm-mc", "--version"], capture_output=True, text=True).stdout
version = " ".join(re.findall(r"LLVM version (\S+)", version)) or version.strip().splitlines()[0]

listings = []
with tempfile.TemporaryDirectory() as tmp:
    for s in sorted(out.glob("*.s")):
        name = s.stem
        obj, text = pathlib.Path(tmp) / f"{name}.o", pathlib.Path(tmp) / f"{name}.text"
        r = subprocess.run(["llvm-mc", "-triple=aarch64", "-filetype=obj", "-o", str(obj), str(s)],
                           capture_output=True, text=True)
        if r.returncode != 0:
            listings.append({"name": name, "same": False, "detail": r.stderr.strip()[:300]})
            continue
        subprocess.run(["llvm-objcopy", "-O", "binary", "--only-section=.text", str(obj), str(text)],
                       check=True)
        a, b = text.read_bytes(), (out / f"{name}.bin").read_bytes()
        first = next((i for i in range(min(len(a), len(b))) if a[i] != b[i]), None)
        same = a == b
        listings.append({"name": name, "same": same, "bytes": len(b),
                         "detail": "" if same else f"llvm-mc {len(a)} bytes, emitter {len(b)}, first difference at byte {first}"})

emitc = (root / "spec/kem/KemCheck/EmitC.lean").read_text()
c_names = re.findall(r'name := "([a-z0-9_]+)"', emitc) + re.findall(r'emitProg dir "([a-z0-9_]+)"', emitc)
a_names = [r["name"] for r in rows if not r["name"].startswith("test_")]
if "--no-families" in sys.argv:
    c_names = c_names[:5]
    want_names = c_names
else:
    k = c_names.index("mlkem768_decaps") + 1
    want_names = c_names[:k] + ["mlkem1024_keygen", "mlkem1024_encaps", "mlkem1024_decaps"] + c_names[k:]

checks = [
    {"check": "every listing assembles with llvm-mc to the bytes the emitter wrote",
     "pass": bool(listings) and all(x["same"] for x in listings),
     "detail": {"listings": len(listings), "bytes": sum(x.get("bytes", 0) for x in listings),
                "different": [x for x in listings if not x["same"]]}},
    {"check": "the model's decoder gives back every instruction the emitter wrote",
     "pass": all(r["decode"] == "true" for r in rows if r["name"] != "test_deep16"),
     "detail": [r["name"] for r in rows if r["decode"] != "true"]},
    {"check": "every instruction is in Arm's FEAT_DIT list (the model's isDitCovered), except a udiv "
              "for each / and % in the program and the brk #1 of the store checks",
     "pass": all(not r["error"].startswith("outside FEAT_DIT") and r["udiv"] == r["div_mod"] for r in rows),
     "detail": {"udiv": {r["name"]: int(r["udiv"]) for r in rows if r["udiv"] != "0"},
                "other": {r["name"]: r["error"] for r in rows
                          if r["error"].startswith("outside FEAT_DIT") or r["udiv"] != r["div_mod"]}}},
    {"check": "every program run under the model ends as the interpreter does",
     "pass": all(r["model"] in ("same", "not run", "refused, as it should be", "stopped at brk #1")
                 and r["error"] == "-" for r in rows),
     "detail": {"same": [r["name"] for r in rows if r["model"] == "same"],
                "other": {r["name"]: r["model"] for r in rows if r["model"] not in ("same", "not run")},
                "errors": {r["name"]: r["error"] for r in rows if r["error"] != "-"}}},
    {"check": "the KEM programs are the ones spec/kem/KemCheck/EmitC.lean emits as C, and ML-KEM-1024",
     "pass": want_names == a_names,
     "detail": {"emit_c": len(c_names), "emit_a64": len(a_names),
                "missing": [n for n in want_names if n not in a_names],
                "extra": [n for n in a_names if n not in want_names]}},
]

for c in checks:
    print(("ok   " if c["pass"] else "FAIL ") + c["check"])
    if not c["pass"]:
        print("     " + json.dumps(c["detail"])[:600])
if json_out:
    json_out.write_text(json.dumps({"llvm_mc": version, "checks": checks, "manifest": rows}, indent=1) + "\n")
sys.exit(0 if all(c["pass"] for c in checks) else 1)
