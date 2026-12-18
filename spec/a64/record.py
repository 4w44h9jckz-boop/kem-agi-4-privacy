"""Build spec/a64 from a clean export of HEAD and write a record (PLAN 13.1).

Usage (from the repository root, on an idle machine):
    python3 -I spec/a64/record.py LAKE OUT.json

It exports spec/a64 at HEAD into a temporary directory, so the build is cold and uses only
committed files. There it runs fetch.py (the model from GitHub, checked against
model.lock.json), `lake build`, and `#print axioms` for every theorem in A64/, and writes OUT.json
with the commit, the command, the inputs, the wall time and the disk the build used.
"""
import hashlib, json, os, pathlib, platform, re, subprocess, sys, tempfile, time

lake, out = sys.argv[1], pathlib.Path(sys.argv[2]).resolve()
root = pathlib.Path(subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True,
                                   text=True, check=True).stdout.strip())
commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True,
                        check=True).stdout.strip()
dirty = subprocess.run(["git", "status", "--porcelain", "--", "spec/a64"], cwd=root,
                       capture_output=True, text=True, check=True).stdout.strip()
if dirty:
    sys.exit("spec/a64 has uncommitted changes; commit them first:\n" + dirty)


def du(path):
    return sum(f.stat().st_size for f in pathlib.Path(path).rglob("*") if f.is_file())


checks = []
with tempfile.TemporaryDirectory(prefix="a64-record-") as tmp:
    archive = subprocess.run(["git", "archive", "HEAD", "spec/a64"], cwd=root, capture_output=True,
                             check=True).stdout
    subprocess.run(["tar", "-x", "-C", tmp], input=archive, check=True)
    pkg = pathlib.Path(tmp) / "spec" / "a64"
    lock = json.loads((pkg / "model.lock.json").read_text())

    r = subprocess.run([sys.executable, "-I", "fetch.py"], cwd=pkg, capture_output=True, text=True)
    checks.append({"check": "fetch.py: the model at the pinned commit matches model.lock.json",
                   "pass": r.returncode == 0, "detail": (r.stdout + r.stderr).strip()})

    load = os.getloadavg()
    t0 = time.monotonic()
    r = subprocess.run([lake, "build"], cwd=pkg, capture_output=True, text=True)
    wall = round(time.monotonic() - t0, 1)
    jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", r.stdout + r.stderr)
    checks.append({"check": "lake build (the model's asm-core and arm64 packages, and A64)",
                   "pass": r.returncode == 0 and bool(jobs),
                   "detail": {"wall_seconds": wall, "jobs": int(jobs[0]) if jobs else None,
                              "tail": r.stdout.strip().splitlines()[-1:] + r.stderr.strip().splitlines()[-5:]}})

    names = []
    for f in sorted((pkg / "A64").rglob("*.lean")):
        mod = ".".join(f.relative_to(pkg).with_suffix("").parts)
        ns = re.findall(r"^namespace (\S+)", f.read_text(), re.M)
        for t in re.findall(r"^theorem (\S+)", f.read_text(), re.M):
            names.append((mod, ".".join(ns + [t])))
    probe = pkg / "Axioms.lean"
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
                   "pass": r.returncode == 0 and all(t["axioms"] is not None and set(t["axioms"]) <= allowed
                                                    for t in theorems),
                   "detail": theorems})

    model = pkg / ".deps" / "code-verification" / "arm64-semantics"
    disk = {"model_sources_bytes": sum(du(model / d) - du(model / d / ".lake")
                                       for d in ("AsmCore", "Arm64", "Specs")),
            "model_build_bytes": du(model / "AsmCore" / ".lake") + du(model / "Arm64" / ".lake"),
            "a64_build_bytes": du(pkg / ".lake")}

record = {
    "what": "PLAN 13.1: the ARM64 model (asm-core and arm64 of arm64-semantics) pinned, fetched, "
            "checked against its lock and built with the toolchain of spec/kem; the smoke test "
            "checks that the model's decoder accepts the instructions the emitter will use",
    "retrieved": time.strftime("%Y-%m-%d"),
    "commit": commit,
    "command": f"python3 -I spec/a64/record.py {lake} {os.path.relpath(out, root)}",
    "inputs": {
        "model_repository": lock["repository"], "model_commit": lock["commit"],
        "model_license": lock["license"], "model_files": len(lock["sha256"]),
        "model_lock_sha256": hashlib.sha256((root / "spec/a64/model.lock.json").read_bytes()).hexdigest(),
        "lean_toolchain": (root / "spec/a64/lean-toolchain").read_text().strip(),
        "smoke_words_from": "llvm-mc -triple=aarch64 -show-encoding (LLVM 18.1.3)",
    },
    "machine": {"platform": platform.platform(), "cpus": os.cpu_count(),
                "loadavg_before_build": [round(x, 2) for x in load]},
    "disk": disk,
    "checks": checks,
    "pass": all(c["pass"] for c in checks),
}
out.write_text(json.dumps(record, indent=1) + "\n")
print(f"{out.name}: pass={record['pass']}, build {checks[1]['detail']['wall_seconds']} s")
