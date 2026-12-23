"""Check emit-wasm's output with wasm-tools (PLAN 14.2).

Usage (from the repository root):
    spec/wasm/.lake/build/bin/emit-wasm OUT
    python3 -I spec/wasm/check.py OUT --wasm-tools=PATH [--json FILE] [--no-families]

For every NAME.wasm in OUT it checks, with the wasm-tools at PATH:

- `wasm-tools validate` accepts the module, with the default features and with only those of
  WebAssembly 1.0 (`--features=wasm1`);
- `wasm-tools parse NAME.wat` (the emitter's text) gives the same bytes as NAME.wasm (the
  emitter's encoder);
- `wasm-tools print NAME.wasm` and `wasm-tools parse` of what it prints give NAME.wasm's bytes
  again.

It also reads OUT/manifest.tsv (the emitter's own checks: one `i64.div_u` or `i64.rem_u` for each
`/` and `%` in the program and one `unreachable` for each store; the programs that must not
compile do not) and checks that the KEM programs are the ones spec/kem/KemCheck/EmitC.lean emits
as C, with ML-KEM-512's three before ML-KEM-768's and ML-KEM-1024's three after them, where
spec/a64 and spec/x86 have ML-KEM-1024's too, and with the receiver's two programs of PLAN 16.1
(NAME_prepare, NAME_decaps_prepared) after each ML-KEM parameter set's and X-Wing's decapsulation
(with --no-families, the five that come before the families). It also checks that each capacity
list in spec/wasm/WasmProof/Fits/*.lean, which the proofs that a module never traps use, is the
list of arrays and capacities in the NAME.layout.json its file names (not with --no-families).
Exit status 1 on any difference.

With --json FILE it writes the checks and the manifest as a record: the commit, whether spec/wasm
or spec/kem had uncommitted changes, the command and the wasm-tools version. For bench/results,
run emit-wasm and this on a committed tree.
"""
import datetime, json, pathlib, re, subprocess, sys, tempfile

args = [a for a in sys.argv[1:] if not a.startswith("--")]
opts = dict(a[2:].split("=", 1) if "=" in a else (a[2:], "1") for a in sys.argv[1:] if a.startswith("--"))
if "json" in opts and opts["json"] == "1":
    # `--json FILE`, the form spec/x86/check.py takes
    i = sys.argv.index("--json")
    opts["json"] = sys.argv[i + 1]
    args = [a for a in args if a != opts["json"]]
if not args or "wasm-tools" not in opts:
    sys.exit(__doc__)
out = pathlib.Path(args[0])
WT = opts["wasm-tools"]
json_out = pathlib.Path(opts["json"]) if "json" in opts else None
root = pathlib.Path(__file__).resolve().parent.parent.parent

lines = (out / "manifest.tsv").read_text().splitlines()
head = lines[0].split("\t")
rows = [dict(zip(head, line.split("\t"))) for line in lines[1:] if line]

r = subprocess.run([WT, "--version"], capture_output=True, text=True)
if r.returncode != 0:
    sys.exit(f"{WT} --version failed: {r.stderr}")
version = r.stdout.strip()


def wt(*a):
    r = subprocess.run([WT, *map(str, a)], capture_output=True)
    return r.returncode, r.stdout, r.stderr.decode(errors="replace").strip()


modules = []
with tempfile.TemporaryDirectory() as tmp:
    tmp = pathlib.Path(tmp)
    for w in sorted(out.glob("*.wasm")):
        name = w.stem
        mine = w.read_bytes()
        res = {"name": name, "bytes": len(mine), "detail": []}
        rc, _, err = wt("validate", w)
        res["valid"] = rc == 0
        if rc:
            res["detail"].append(f"validate: {err[:300]}")
        rc, _, err = wt("validate", "--features=wasm1", w)
        res["valid_wasm1"] = rc == 0
        if rc:
            res["detail"].append(f"validate --features=wasm1: {err[:300]}")
        parsed = tmp / f"{name}.parsed.wasm"
        rc, _, err = wt("parse", out / f"{name}.wat", "-o", parsed)
        res["text_same"] = rc == 0 and parsed.read_bytes() == mine
        if not res["text_same"]:
            got = parsed.read_bytes() if rc == 0 else b""
            first = next((i for i in range(min(len(got), len(mine))) if got[i] != mine[i]), None)
            res["detail"].append(f"parse NAME.wat: exit {rc}, {len(got)} bytes, emitter {len(mine)}, "
                                 f"first difference at byte {first}" + (f": {err[:300]}" if rc else ""))
        printed = tmp / f"{name}.printed.wat"
        rc, text, err = wt("print", w)
        ok = rc == 0
        if ok:
            printed.write_bytes(text)
            rc, _, err = wt("parse", printed, "-o", parsed)
            ok = rc == 0 and parsed.read_bytes() == mine
        res["print_round_trip"] = ok
        if not ok:
            res["detail"].append(f"print then parse: exit {rc}" + (f": {err[:300]}" if rc else ", bytes differ"))
        res["detail"] = "; ".join(res["detail"])
        modules.append(res)
        for f in tmp.iterdir():
            f.unlink()
        print(("ok   " if res["valid"] and res["valid_wasm1"] and res["text_same"] and res["print_round_trip"]
               else "FAIL ") + name + (f" ({res['detail']})" if res["detail"] else ""), flush=True)

emitc = (root / "spec/kem/KemCheck/EmitC.lean").read_text()
c_names = re.findall(r'name := "([a-z0-9_]+)"', emitc) + re.findall(r'emitProg dir "([a-z0-9_]+)"', emitc)
w_names = [r["name"] for r in rows if not r["name"].startswith("test_")]
if "no-families" in opts:
    c_names = c_names[:5]
    want_names = c_names
else:
    j = c_names.index("mlkem768_keygen")
    k = c_names.index("mlkem768_decaps") + 1
    want_names = (c_names[:j] + ["mlkem512_keygen", "mlkem512_encaps", "mlkem512_decaps"] + c_names[j:k]
                  + ["mlkem1024_keygen", "mlkem1024_encaps", "mlkem1024_decaps"] + c_names[k:])
    # the receiver's prepared pair (PLAN 16.5), which the C emitter does not write
    for n in ("mlkem512", "mlkem768", "mlkem1024", "xwing"):
        i = want_names.index(f"{n}_decaps") + 1
        want_names[i:i] = [f"{n}_prepare", f"{n}_decaps_prepared"]

# the capacities the no-trap proofs use (WasmProof/Fits/*.lean, `def caps… : List (Arr × Nat)`):
# each file names the NAME.layout.json its list is copied from, and the list must be that file's
# arrays and capacities in order (the layout pads a capacity of 0 to 1), so that
# `layout prog caps` in the proof is the layout emit-wasm used for NAME.wasm
fits = []
for f in sorted((root / "spec/wasm/WasmProof/Fits").glob("*.lean")):
    t = f.read_text()
    m = re.search(r"def (caps\w*) : List \(Arr × Nat\) :=\s*\[(.*?)\]\n", t, re.S)
    names = sorted(set(re.findall(r"`(\w+)\.layout\.json`", t)))
    pairs = [(a, max(1, int(b))) for a, b in re.findall(r'\(\s*"([^"]+)"\s*,\s*(\d+)\s*\)', m.group(2))] if m else []
    lj = out / f"{names[0]}.layout.json" if len(names) == 1 else None
    arrs = ([(x["name"], x["cap"]) for x in json.loads(lj.read_text())["arrays"]]
            if lj is not None and lj.exists() else None)
    fits.append({"file": f.name, "caps": m.group(1) if m else None, "layout": names,
                 "arrays": len(pairs), "same": bool(pairs) and arrs == pairs})

emitted = {r["name"] for r in rows if r["status"] == "emitted"}
wasm_names = {m["name"] for m in modules}
checks = [
    {"check": "wasm-tools validates every module, also with WebAssembly 1.0's features only",
     "pass": bool(modules) and all(m["valid"] and m["valid_wasm1"] for m in modules),
     "detail": {"modules": len(modules), "bytes": sum(m["bytes"] for m in modules),
                "invalid": {m["name"]: m["detail"] for m in modules if not (m["valid"] and m["valid_wasm1"])}}},
    {"check": "wasm-tools parse of every NAME.wat gives NAME.wasm's bytes",
     "pass": bool(modules) and all(m["text_same"] for m in modules),
     "detail": {m["name"]: m["detail"] for m in modules if not m["text_same"]}},
    {"check": "wasm-tools print of every module parses back to the same bytes",
     "pass": bool(modules) and all(m["print_round_trip"] for m in modules),
     "detail": {m["name"]: m["detail"] for m in modules if not m["print_round_trip"]}},
    {"check": "every emitted program has a module, and every module an emitted program",
     "pass": emitted == wasm_names,
     "detail": {"no module": sorted(emitted - wasm_names), "no program": sorted(wasm_names - emitted)}},
    {"check": "the emitter's checks: a div_u or rem_u for each / and %, an unreachable for each store; "
              "the programs that must not compile do not",
     "pass": all(r["status"] in ("emitted", "refused, as it should be") and r["error"] == "-"
                 and r["div"] == r["div_mod"] and r["unreachable"] == r["stores"] for r in rows),
     "detail": {"refused": [r["name"] for r in rows if r["status"] == "refused, as it should be"],
                "div": {r["name"]: int(r["div"]) for r in rows if r["div"] != "0"},
                "mulhi": {r["name"]: int(r["mulhi"]) for r in rows if r["mulhi"] != "0"},
                "other": {r["name"]: r["error"] for r in rows
                          if r["status"] not in ("emitted", "refused, as it should be") or r["error"] != "-"
                          or r["div"] != r["div_mod"] or r["unreachable"] != r["stores"]}}},
    {"check": "the capacities in WasmProof/Fits/*.lean are the ones emit-wasm wrote to each NAME.layout.json",
     "pass": "no-families" in opts or (bool(fits) and all(x["same"] for x in fits)),
     "detail": {"not run": "--no-families"} if "no-families" in opts else
               {"files": len(fits), "different": [x for x in fits if not x["same"]]}},
    {"check": "the KEM programs are the ones spec/kem/KemCheck/EmitC.lean emits as C, and ML-KEM-512 and ML-KEM-1024, "
              "and the prepared pairs of ML-KEM and X-Wing",
     "pass": want_names == w_names,
     "detail": {"emit_c": len(c_names), "emit_wasm": len(w_names),
                "missing": [n for n in want_names if n not in w_names],
                "extra": [n for n in w_names if n not in want_names]}},
]

for c in checks:
    print(("ok   " if c["pass"] else "FAIL ") + c["check"])
    if not c["pass"]:
        print("     " + json.dumps(c["detail"])[:600])
if json_out:
    git = lambda *a: subprocess.run(["git", *a], cwd=root, capture_output=True, text=True).stdout.strip()  # noqa: E731
    record = {
        "what": "WebAssembly modules emit-wasm writes for spec/kem's programs, checked with wasm-tools "
                "(validation, the text format against the binary, print and parse back), with "
                "emit-wasm's own checks (PLAN 14.2)",
        "retrieved": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "commit": git("rev-parse", "HEAD"),
        "worktree_dirty": bool(git("status", "--porcelain", "--", "spec/wasm", "spec/kem")),
        "command": ["spec/wasm/.lake/build/bin/emit-wasm OUT",
                    "python3 -I spec/wasm/check.py OUT --wasm-tools=PATH --json " + json_out.name],
        "inputs": {"lean_toolchain": (root / "spec/wasm/lean-toolchain").read_text().strip(),
                   "wasm_tools": version},
        "pass": all(c["pass"] for c in checks),
        "checks": checks,
        "modules": modules,
        "manifest": rows,
    }
    json_out.write_text(json.dumps(record, indent=1) + "\n")
sys.exit(0 if all(c["pass"] for c in checks) else 1)
