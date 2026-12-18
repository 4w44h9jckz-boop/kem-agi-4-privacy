"""Build spec/a64, emit every program as ARM64, check it, and write a record (PLAN 13.2).

Usage (from the repository root, on an idle machine, with spec/a64 and spec/kem committed):
    python3 -I spec/a64/record.py LAKE OUT.json

It runs fetch.py (the model, checked against model.lock.json), deletes spec/a64's own build
output so that A64 and emit-a64 build cold, runs `lake build` and `lake build emit-a64`,
`#print axioms` for every theorem in A64/, then emit-a64 and check.py on its output, and writes
OUT.json with the commit, the command, the inputs, the wall times and every check.

The build is in place: spec/a64 imports spec/kem's programs, and lake reuses spec/kem's build
after checking its hashes (`lake build` in spec/kem builds it). The PLAN 13.1 record
(2026-12-18-a64-model.json) came from this script's first version at 11d04bf, which built
spec/a64 alone from a clean export, before spec/a64 needed spec/kem.
"""
import json, os, pathlib, platform, re, shutil, subprocess, sys, tempfile, time

lake, out = sys.argv[1], pathlib.Path(sys.argv[2]).resolve()
root = pathlib.Path(subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True,
                                   text=True, check=True).stdout.strip())
pkg = root / "spec" / "a64"
commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True,
                        check=True).stdout.strip()
dirty = subprocess.run(["git", "status", "--porcelain", "--", "spec/a64", "spec/kem"], cwd=root,
                       capture_output=True, text=True, check=True).stdout.strip()
if dirty:
    sys.exit("spec/a64 or spec/kem has uncommitted changes; commit them first:\n" + dirty)

checks = []
r = subprocess.run([sys.executable, "-I", "fetch.py"], cwd=pkg, capture_output=True, text=True)
checks.append({"check": "fetch.py: the model at the pinned commit matches model.lock.json",
               "pass": r.returncode == 0, "detail": (r.stdout + r.stderr).strip()})
lock = json.loads((pkg / "model.lock.json").read_text())

shutil.rmtree(pkg / ".lake" / "build", ignore_errors=True)
load = os.getloadavg()
builds = {}
for target in (["build"], ["build", "emit-a64"]):
    t0 = time.monotonic()
    r = subprocess.run([lake, *target], cwd=pkg, capture_output=True, text=True)
    wall = round(time.monotonic() - t0, 1)
    jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", r.stdout + r.stderr)
    builds[" ".join(["lake", *target])] = {
        "pass": r.returncode == 0 and bool(jobs), "wall_seconds": wall,
        "jobs": int(jobs[0]) if jobs else None,
        "tail": r.stdout.strip().splitlines()[-1:] + r.stderr.strip().splitlines()[-5:]}
checks.append({"check": "lake build (A64, cold; the model and spec/kem reused after their hashes) "
                        "and lake build emit-a64",
               "pass": all(b["pass"] for b in builds.values()), "detail": builds})

names = []
for f in sorted((pkg / "A64").rglob("*.lean")):
    mod = ".".join(f.relative_to(pkg).with_suffix("").parts)
    ns = re.findall(r"^namespace (\S+)", f.read_text(), re.M)
    for t in re.findall(r"^theorem (\S+)", f.read_text(), re.M):
        names.append((mod, ".".join(ns + [t])))
with tempfile.TemporaryDirectory(prefix="a64-axioms-") as tmp:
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
checks.append({"check": "every theorem in A64/ uses only propext, Classical.choice, Quot.sound",
               "pass": r.returncode == 0 and bool(theorems) and all(
                   t["axioms"] is not None and set(t["axioms"]) <= allowed for t in theorems),
               "detail": theorems})

with tempfile.TemporaryDirectory(prefix="a64-emit-") as tmp:
    t0 = time.monotonic()
    r = subprocess.run([str(pkg / ".lake/build/bin/emit-a64"), tmp], cwd=pkg, capture_output=True, text=True)
    wall = round(time.monotonic() - t0, 1)
    checks.append({"check": "emit-a64: every program compiles, encodes and decodes; the tests and the "
                            "negative controls run under the model and end as the interpreter does",
                   "pass": r.returncode == 0,
                   "detail": {"wall_seconds": wall, "tail": r.stdout.strip().splitlines()[-1:]
                              + r.stderr.strip().splitlines()[-5:]}})
    cj = pathlib.Path(tmp) / "check.json"
    r = subprocess.run([sys.executable, "-I", str(pkg / "check.py"), tmp, "--json", str(cj)],
                       capture_output=True, text=True)
    check = json.loads(cj.read_text()) if cj.exists() else {"checks": [], "manifest": [], "llvm_mc": None}
    checks.append({"check": "check.py ran", "pass": r.returncode == 0 and bool(check["checks"]),
                   "detail": r.stdout.strip().splitlines()})
    checks += check["checks"]

manifest = [{k: (int(v) if v.isdigit() else v) for k, v in row.items()} for row in check["manifest"]]
progs = [m for m in manifest if not m["name"].startswith(("test_", "neg_"))]
record = {
    "what": "PLAN 13.2: an emitter from spec/kem's constant-time language to ARM64 machine code; "
            "every program spec/kem emits as C, emitted as ARM64, encoded, decoded back by the "
            "model's decoder and assembled by llvm-mc to the same bytes, using only instructions in "
            "Arm's FEAT_DIT list besides udiv for public division and brk; small programs run "
            "under the model and end as the interpreter does",
    "retrieved": time.strftime("%Y-%m-%d"),
    "commit": commit,
    "command": f"python3 -I spec/a64/record.py {lake} {os.path.relpath(out, root)}",
    "inputs": {
        "model_repository": lock["repository"], "model_commit": lock["commit"],
        "lean_toolchain": (pkg / "lean-toolchain").read_text().strip(),
        "llvm_mc": check["llvm_mc"],
        "programs": "spec/kem/KemCheck/EmitC.lean's entries and families, same inputs (A64/Entries.lean)",
    },
    "machine": {"platform": platform.platform(), "cpus": os.cpu_count(),
                "loadavg_before_build": [round(x, 2) for x in load]},
    "summary": {
        "spec_kem_programs": len(progs),
        "spec_kem_instructions": sum(m["instructions"] for m in progs),
        "largest": max(progs, key=lambda m: m["instructions"])["name"] if progs else None,
        "largest_instructions": max((m["instructions"] for m in progs), default=0),
        "max_registers_spec_kem": max((m["registers"] for m in progs), default=0),
        "max_registers": max((m["registers"] for m in manifest), default=0),
        "max_branch_instructions": max((m["max_branch"] for m in manifest), default=0),
        "max_slots": max((m["slots"] for m in manifest), default=0),
        "udiv_spec_kem": sum(m["udiv"] for m in progs),
        "programs_with_udiv": [m["name"] for m in progs if m["udiv"]],
        "run_under_model": [m["name"] for m in manifest if m["model"] == "same"],
    },
    "manifest": manifest,
    "checks": checks,
    "pass": all(c["pass"] for c in checks),
}
out.write_text(json.dumps(record, indent=1) + "\n")
print(f"{out.name}: pass={record['pass']}")
for c in checks:
    print(("ok   " if c["pass"] else "FAIL ") + c["check"])
