"""Build spec/wasm cold, check the axioms of every theorem, emit and check every module, run the
specification's tests, and write a record (PLAN 14.1 to 14.5, 14.7 and 14.8).

Usage (from the repository root, on an idle machine, with spec/wasm and spec/kem committed):
    python3 -I spec/wasm/record.py LAKE WASM_TOOLS EMIT_DIR EMIT_DIR_LOCALS OUT.json

It deletes spec/wasm's own build output so that Wasm, WasmEmit and WasmProof build cold (spec/kem's
build is reused after Lake checks its hashes), runs `lake build`, `lake build emit-wasm` and
`lake build wasm-spectest`, prints the axioms of every theorem in Wasm/, WasmEmit/ and
WasmProof/, runs emit-wasm into EMIT_DIR and `emit-wasm --locals` (the second emitter, PLAN 14.8)
into EMIT_DIR_LOCALS (both kept, for v8.py), check.py on each, and spectest.py, and writes OUT.json with the commit, the command, the inputs, the wall times, every check, the
sha256 and size of every module, and the review lists: the files a reader reads to trust the
ML-KEM results, and the files X-Wing's, FrodoKEM-640's and the second emitter's ML-KEM results
add, and the files the kernel checks, with their line counts.
"""
import hashlib, json, os, pathlib, platform, re, shutil, subprocess, sys, tempfile, time

lake, wasm_tools = sys.argv[1], sys.argv[2]
emit_dir, emit_dir_l = pathlib.Path(sys.argv[3]).resolve(), pathlib.Path(sys.argv[4]).resolve()
out = pathlib.Path(sys.argv[5]).resolve()
root = pathlib.Path(subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True,
                                   text=True, check=True).stdout.strip())
pkg = root / "spec" / "wasm"
commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True,
                        check=True).stdout.strip()
dirty = subprocess.run(["git", "status", "--porcelain", "--", "spec/wasm", "spec/kem"], cwd=root,
                       capture_output=True, text=True, check=True).stdout.strip()
if dirty:
    sys.exit("spec/wasm or spec/kem has uncommitted changes; commit them first:\n" + dirty)

checks = []
shutil.rmtree(pkg / ".lake" / "build", ignore_errors=True)
load = os.getloadavg()
builds = {}
for target in (["build"], ["build", "emit-wasm"], ["build", "wasm-spectest"]):
    t0 = time.monotonic()
    r = subprocess.run([lake, *target], cwd=pkg, capture_output=True, text=True)
    wall = round(time.monotonic() - t0, 1)
    jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", r.stdout + r.stderr)
    builds[" ".join(["lake", *target])] = {
        "pass": r.returncode == 0 and bool(jobs), "wall_seconds": wall,
        "jobs": int(jobs[0]) if jobs else None,
        "tail": r.stdout.strip().splitlines()[-1:] + r.stderr.strip().splitlines()[-5:]}
checks.append({"check": "lake build (Wasm, WasmEmit and WasmProof, cold; spec/kem reused after its "
                        "hashes), lake build emit-wasm and lake build wasm-spectest",
               "pass": all(b["pass"] for b in builds.values()), "detail": builds})

# Every theorem's full name: the namespaces open at its line. Sections and mutual blocks also
# end with `end`, so they are pushed as unnamed scopes.
names, private = [], 0
for lib in ("Wasm", "WasmEmit", "WasmProof"):
    for f in sorted((pkg / lib).rglob("*.lean")):
        mod = ".".join(f.relative_to(pkg).with_suffix("").parts)
        scopes = []
        for line in f.read_text().splitlines():
            if m := re.match(r"namespace (\S+)", line):
                scopes.append(m.group(1))
            elif re.match(r"(noncomputable )?section\b|mutual\b", line):
                scopes.append(None)
            elif re.match(r"end\b", line) and scopes:
                scopes.pop()
            elif re.match(r"private theorem ", line):
                private += 1
            elif m := re.match(r"(?:@\[[^\]]*\]\s*)?(?:protected )?theorem (\S+)", line):
                names.append((mod, ".".join([s for s in scopes if s] + [m.group(1)])))
with tempfile.TemporaryDirectory(prefix="wasm-axioms-") as tmp:
    probe = pathlib.Path(tmp) / "Axioms.lean"
    probe.write_text("".join(f"import {m}\n" for m in sorted({m for m, _ in names}))
                     + "".join(f"#print axioms {n}\n" for _, n in names))
    r = subprocess.run([lake, "env", "lean", str(probe)], cwd=pkg, capture_output=True, text=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
theorems = []
for _, n in names:
    m = re.search(rf"'{re.escape(n)}' depends on axioms: \[([^\]]*)\]", r.stdout)
    ax = [a.strip() for a in m.group(1).split(",")] if m else None
    if m is None and f"'{n}' does not depend on any axioms" in r.stdout:
        ax = []
    theorems.append({"theorem": n, "axioms": ax})
checks.append({"check": "every public theorem in Wasm/, WasmEmit/ and WasmProof/ uses only propext, "
                        "Classical.choice, Quot.sound (private theorems are checked through the "
                        "public ones that use them)",
               "pass": r.returncode == 0 and bool(theorems) and all(
                   t["axioms"] is not None and set(t["axioms"]) <= allowed for t in theorems),
               "detail": {"public": len(theorems), "private": private, "theorems": theorems,
                          "errors": r.stderr.strip().splitlines()[-5:]}})
banned = subprocess.run(["git", "grep", "-n", "-E", r"\b(sorry|admit|native_decide|bv_decide)\b",
                         "--", "spec/wasm/*.lean"], cwd=root, capture_output=True, text=True).stdout
checks.append({"check": "no sorry, admit, native_decide or bv_decide in spec/wasm",
               "pass": banned.strip() == "", "detail": banned.strip().splitlines()[:5]})



def emit_and_check(d, flags, who):
    """Run emit-wasm (with `flags`) into `d` and check.py on it; returns check.py's JSON and the
    modules' sizes and hashes. `who` prefixes the checks of the second emitter."""
    global checks
    shutil.rmtree(d, ignore_errors=True)
    d.mkdir(parents=True)
    t0 = time.monotonic()
    r = subprocess.run([str(pkg / ".lake/build/bin/emit-wasm"), str(d), *flags], cwd=pkg,
                       capture_output=True, text=True)
    checks.append({"check": who + "emit-wasm" + "".join(" " + f for f in flags) + ": every program "
                            "compiles and encodes; the tests run under the interpreter; the programs "
                            "that must not compile do not",
                   "pass": r.returncode == 0,
                   "detail": {"wall_seconds": round(time.monotonic() - t0, 1),
                              "tail": r.stdout.strip().splitlines()[-1:] + r.stderr.strip().splitlines()[-5:]}})
    with tempfile.TemporaryDirectory(prefix="wasm-check-") as tmp:
        cj = pathlib.Path(tmp) / "check.json"
        r = subprocess.run([sys.executable, "-I", str(pkg / "check.py"), str(d),
                            f"--wasm-tools={wasm_tools}", "--json", str(cj)], capture_output=True, text=True)
        check = json.loads(cj.read_text()) if cj.exists() else {"checks": []}
    checks.append({"check": who + "check.py ran", "pass": r.returncode == 0 and bool(check.get("checks")),
                   "detail": r.stdout.strip().splitlines()[-8:]})
    checks += [{**c, "check": who + c["check"]} for c in check.get("checks", [])]
    mods = {}
    for f in sorted(d.glob("*.wasm")):
        b = f.read_bytes()
        mods[f.stem] = {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}
    return check, mods


check, modules = emit_and_check(emit_dir, [], "")
check_l, modules_l = emit_and_check(emit_dir_l, ["--locals"], "second emitter (compileL): ")

with tempfile.TemporaryDirectory(prefix="wasm-spectest-") as tmp:
    sj = pathlib.Path(tmp) / "spectest.json"
    r = subprocess.run([sys.executable, "-I", str(pkg / "spectest.py"), f"--wasm-tools={wasm_tools}",
                        f"--lake={lake}", "--json", str(sj)], cwd=root, capture_output=True, text=True)
    spec = json.loads(sj.read_text()) if sj.exists() else {}
checks.append({"check": "spectest.py: every assertion of the specification's tests whose module is "
                        "in the subset holds under the semantics",
               "pass": r.returncode == 0 and spec.get("total", {}).get("failed") == 0,
               "detail": {k: spec.get(k) for k in ("spec_repository", "spec_commit", "total", "failures")}})


def lines(paths):
    return {str(p.relative_to(root)): len(p.read_text().splitlines()) for p in paths}


kem = root / "spec" / "kem"
read = lines([kem / "KemSpec" / "MLKEM.lean", kem / "KemSpec" / "Keccak.lean",
              kem / "KemSpec" / "Refine.lean",
              *[pkg / "Wasm" / f for f in ("Syntax.lean", "Num.lean", "Exec.lean", "Binary.lean")],
              pkg / "WasmProof" / "Defs.lean", pkg / "WasmProof" / "MLKEM.lean", pkg / "run.mjs"])
read_more = {
    "X-Wing": lines([kem / "KemSpec" / "XWing.lean", kem / "KemSpec" / "XWing" / "Instance.lean",
                     kem / "KemSpec" / "X25519.lean", pkg / "WasmProof" / "XWing.lean"]),
    "FrodoKEM-640-SHAKE": lines([kem / "KemSpec" / "Frodo.lean", kem / "KemSpec" / "Frodo" / "AES.lean",
                                 kem / "KemSpec" / "FrodoRefine.lean", pkg / "WasmProof" / "Frodo.lean"]),
    "ML-KEM, second emitter": lines([pkg / "WasmProof" / "L" / "Defs.lean", pkg / "WasmProof" / "L" / "MLKEM.lean"]),
}
checked = {
    "spec/wasm/WasmProof": lines(sorted((pkg / "WasmProof").rglob("*.lean"))),
    "spec/wasm/WasmEmit": lines(sorted((pkg / "WasmEmit").rglob("*.lean"))),
    "spec/wasm/Wasm/Valid.lean": lines([pkg / "Wasm" / "Valid.lean"]),
    "spec/kem/CT": lines(sorted((kem / "CT").rglob("*.lean"))),
    "spec/kem/KemImpl": lines(sorted((kem / "KemImpl").rglob("*.lean"))),
}
mlkem = {k: v for k, v in modules.items() if k.startswith("mlkem1024_")}
mlkem_l = {k: v for k, v in modules_l.items() if k.startswith("mlkem1024_")}
record = {
    "what": "PLAN 14.1 to 14.5, 14.7 and 14.8: WebAssembly for spec/kem's programs from two Lean "
            "emitters (the second keeps the variables in Wasm locals), proved against a Lean "
            "semantics of the Wasm subset that runs the specification's tests; every module of "
            "both checked by wasm-tools; each emitter's correctness, trace, constant-time and "
            "decode-encode theorems, the theorems over the modules' bytes for ML-KEM-512, -768 and "
            "-1024, X-Wing and FrodoKEM-640 (outputs, return on every input, constant time) for "
            "both emitters, and the constant-time theorems for the first emitter's modules of the "
            "other families (WasmProof), checked by #print axioms; the review lists",
    "retrieved": time.strftime("%Y-%m-%d"),
    "commit": commit,
    "command": f"python3 -I spec/wasm/record.py LAKE WASM_TOOLS EMIT_DIR EMIT_DIR_LOCALS {os.path.relpath(out, root)}",
    "inputs": {
        "lean_toolchain": (pkg / "lean-toolchain").read_text().strip(),
        "lake_manifest_packages": [p["name"] + " (" + p["type"] + ", " + p.get("dir", p.get("url", "")) + ")"
                                   for p in json.loads((pkg / "lake-manifest.json").read_text())["packages"]],
        "wasm_tools": check.get("inputs", {}).get("wasm_tools"),
        "spec_tests": {k: spec.get(k) for k in ("spec_repository", "spec_commit")},
        "programs": "spec/kem/KemCheck/EmitC.lean's entries and families, and ML-KEM-512's and "
                    "ML-KEM-1024's three programs each (WasmEmit/Entries.lean)",
    },
    "machine": {"platform": platform.platform(), "cpus": os.cpu_count(),
                "loadavg_before_build": [round(x, 2) for x in load]},
    "mlkem1024_modules": mlkem,
    "mlkem1024_total_bytes": sum(v["bytes"] for v in mlkem.values()),
    "modules": modules,
    "mlkem1024_modules_second_emitter": mlkem_l,
    "mlkem1024_total_bytes_second_emitter": sum(v["bytes"] for v in mlkem_l.values()),
    "modules_second_emitter": modules_l,
    "manifest_second_emitter": check_l.get("manifest"),
    "manifest": check.get("manifest"),
    "spec_tests_per_file": spec.get("files"),
    "review": {
        "read": read, "read_total": sum(read.values()),
        "read_more": {k: {"files": v, "total": sum(v.values())} for k, v in read_more.items()},
        "kernel_checked": checked,
        "kernel_checked_totals": {k: sum(v.values()) for k, v in checked.items()},
        "agent_wall_minutes": {
            "note": "from the agents' task reports in this session, not measured by this script; "
                    "14.1's covers its second run, after a machine restart cut the first short",
            "14.1": 39, "14.2": 23, "14.3": 74, "14.5": 58, "14.6": 48, "14.7": 92, "14.8": 45,
            "note_14.8": "its second run only; an API limit stopped the first, whose length is not counted"},
    },
    "checks": checks,
    "pass": all(c["pass"] for c in checks),
}
out.write_text(json.dumps(record, indent=1) + "\n")
print(f"wrote {out}: {'PASS' if record['pass'] else 'FAIL'}")
for c in checks:
    print(("ok  " if c["pass"] else "FAIL") + " " + c["check"][:110])
sys.exit(0 if record["pass"] else 1)
