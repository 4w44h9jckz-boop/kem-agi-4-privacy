"""Run the taint and conditional-move checks of anthropics/crypto-notes' tools/ct on kem-ct, and
record the results (PLAN 16.16).

Usage, from the repository root:

    python3 spec/kem/analysis/ct-tools/record.py

CT_NOTES (the checkout of crypto-notes, default spec/kem/analysis/ct-tools/.deps/crypto-notes) and
CT_OUT (the builds and outputs, default spec/kem/analysis/ct-tools/out) are passed to ct.sh.

It runs `ct.sh selftest`, whose planted leaks the tools must report, then `ct.sh check`: the tools
fetched and checked against tools.lock.json, the adapter built for the default build and the build
without barriers, cmov on each build's machine code and steptaint on each build's 24 operations.
It records, for each build, each operation's verdict and what steptaint reported by kind, and
cmov's counts. The default build must have no report beyond the accepted ones (accept.py,
cmov-accept.txt); the build without barriers is recorded for comparison.

Writes bench/results/<date>-kem-ct-taint.json; exits non-zero if a check fails. Run it on a
committed tree: the record names the commit at the end of the run. The timing test (`ct.sh time`)
is not run here.
"""
import hashlib, os, pathlib, platform, re, subprocess, sys, time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RUST = ROOT / "spec" / "kem" / "rust"
sys.path.insert(0, str(ROOT / "bench" / "data"))
from _snapshot import write_snapshot  # noqa: E402

notes = pathlib.Path(os.environ.get("CT_NOTES", HERE / ".deps" / "crypto-notes"))
out = pathlib.Path(os.environ.get("CT_OUT", HERE / "out"))
env = {**os.environ, "CT_NOTES": str(notes), "CT_OUT": str(out)}
checks = []


def check(name, ok, detail=""):
    checks.append({"check": name, "pass": bool(ok), **({"detail": detail} if detail else {})})
    print(("ok   " if ok else "FAIL ") + name)


def rel(p):
    p = pathlib.Path(p).resolve()
    return str(p.relative_to(ROOT)) if p.is_relative_to(ROOT) else str(p)


def sha3(p):
    return hashlib.sha3_256(pathlib.Path(p).read_bytes()).hexdigest()


def first_line(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, stdin=subprocess.DEVNULL)
        return (p.stdout or p.stderr).strip().splitlines()[0]
    except (OSError, IndexError):
        return None


def ct(*args):
    t = time.monotonic()
    p = subprocess.run(["bash", str(HERE / "ct.sh"), *args], capture_output=True, text=True,
                       env=env, stdin=subprocess.DEVNULL)
    return {"command": "ct.sh " + " ".join(args), "returncode": p.returncode,
            "seconds": round(time.monotonic() - t, 1)}, p.stdout + p.stderr


OP = re.compile(r"^(ok  |FAIL) (kem-ct(?:-plain)?) (\w+) (\w+): (\d+) instructions")
TAINT_SUMMARY = re.compile(r"^(\d+) operations, (\d+) instructions a run, (\d+) with reports$")
CMOV_SUMMARY = re.compile(r"^(\d+) instructions, (\d+) conditional moves from memory, (\d+) more accepted$")


def steptaint(build):
    """Each operation's verdict and its indented lines counted by kind, and the summary."""
    path = out / f"steptaint-{build}.txt"
    ops, summary, cur = [], None, None
    for line in path.read_text().splitlines():
        m = OP.match(line)
        if m:
            cur = {"kem": m.group(3), "op": m.group(4), "pass": m.group(1) == "ok  ",
                   "instructions": int(m.group(5)), "lines": {}}
            ops.append(cur)
        elif line.startswith("     ") and cur is not None and ":" in line:
            kind = line.strip().split(":", 1)[0]
            cur["lines"][kind] = cur["lines"].get(kind, 0) + 1
        elif TAINT_SUMMARY.match(line):
            a, b, c = map(int, TAINT_SUMMARY.match(line).groups())
            summary = {"operations": a, "instructions_a_run": b, "with_reports": c}
    return {"file": rel(path), "sha3_256": sha3(path), "summary": summary, "operations": ops}


def cmov(build):
    path = out / f"cmov-{build}.txt"
    text = path.read_text().splitlines()
    m = next((CMOV_SUMMARY.match(l) for l in text if CMOV_SUMMARY.match(l)), None)
    # (a name of its own: := in a comprehension binds in the function, and would replace m)
    failing = sorted({f.group(1) for l in text if (f := re.match(r"^FAIL\s+(.*?): 0x", l))})
    return {"file": rel(path), "sha3_256": sha3(path),
            "summary": dict(zip(("instructions", "conditional_moves_from_memory", "accepted"),
                                map(int, m.groups()))) if m else None,
            "functions_with_reports": failing}


inputs = {}
for p in sorted([*HERE.glob("*.py"), HERE / "ct.sh", HERE / "cmov-accept.txt", HERE / "tools.lock.json",
                 *(q for q in (HERE / "adapter").rglob("*") if q.is_file() and "target" not in q.parts),
                 RUST / "Cargo.toml", RUST / "Cargo.lock", *(RUST / "src").glob("*.rs"),
                 *(RUST / "src" / "gen").glob("*.rs")]):
    if p.exists():
        inputs[rel(p)] = sha3(p)

selftest, text = ct("selftest")
check("ct.sh selftest exits 0", selftest["returncode"] == 0, text[-800:] if selftest["returncode"] else "")
selftest["output"] = text.strip().splitlines()[-4:]

run, text = ct("check")
check("ct.sh check exits 0 (no report on the default build beyond the accepted ones)",
      run["returncode"] == 0, text[-800:] if run["returncode"] else "")

builds = {}
for b in ("default", "plain"):
    try:
        builds[b] = {"steptaint": steptaint(b), "cmov": cmov(b)}
    except FileNotFoundError as e:
        builds[b] = {"missing": str(e)}
d = builds.get("default", {})
s = (d.get("steptaint") or {}).get("summary") or {}
check("steptaint ran the 24 operations of the default build, none with a report",
      s.get("operations") == 24 and s.get("with_reports") == 0, str(s))
c = (d.get("cmov") or {}).get("summary") or {}
check("cmov finds no conditional move from memory in the default build beyond the accepted ones",
      c.get("conditional_moves_from_memory") == 0, str(c))
check("no operation of the default build reports a branch, a load or a path",
      all(set(o["lines"]) <= {"accepted branch"} for o in (d.get("steptaint") or {}).get("operations", [])))

lock = (HERE / "tools.lock.json").read_text()
commit = re.search(r'"commit"\s*:\s*"([0-9a-f]{40})"', lock)
path = write_snapshot("kem-ct-taint", {
    "what": "crypto-notes' steptaint (secret bytes followed through the machine code one step at a "
            "time, runs under different secrets compared) and cmov (conditional moves from memory) "
            "on kem-ct's encapsulation with the receiver's key secret, decapsulation with the key "
            "secret, and the receiver's and the sender's prepared forms, for ML-KEM-512, -768, "
            "-1024 and X-Wing, on the default build and the build without value barriers",
    "versions": {"crypto-notes": commit.group(1) if commit else None,
                 "rustc": first_line(["rustc", "--version"]), "cc": first_line(["cc", "--version"]),
                 "python": platform.python_version(), "machine": platform.machine(),
                 "cpu": next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo")
                              if l.startswith("model name")), None)},
    "inputs_sha3_256": inputs,
    "pass": all(x["pass"] for x in checks),
    "checks": checks,
    "selftest": selftest,
    "run": run,
    "builds": builds,
    "not_covered": [
        "paths the inputs did not take: steptaint follows the runs it makes, with the inputs of "
        "classes.py, and compares them; it is a test, not a proof",
        "time: the timing test (ct.sh time) needs an idle machine and numpy and scipy, and is not "
        "run here",
        "speculation, caches and power",
        "other compilers, flags and targets than this build's",
    ],
})
print(path)
sys.exit(0 if all(x["pass"] for x in checks) else 1)
