"""Build spec/kem, run every vector check, the C emission with memcheck, and the theorem
inventory, and write one record to bench/results.

Usage (from spec/kem): python3 record.py LAKE OUT.json VECTORS

VECTORS is the vector root: `out/` from vectors/gen_kem.sh, `acvp/` (NIST ACVP-Server ML-KEM
internalProjection files), `kopis/` (CCTV kopis vectors and vectors/gen_kopis.py output),
`x25519.json`, `xwing-draft06.json` and `sha512.json` (vectors/gen_*.py). Each check is given
its directory explicitly, and the record lists the SHA3-256 of every vector file under VECTORS.
"""
import datetime, hashlib, json, os, pathlib, platform, re, subprocess, sys, tempfile, time

lake, out_path = sys.argv[1], pathlib.Path(sys.argv[2]).resolve()
vec = pathlib.Path(sys.argv[3]).resolve()
# arguments each check takes; a check not listed gets the vector root
EXE_ARGS = {
    "check-keccak": [],
    "check-mlkem": [str(vec / "out"), "--acvp", str(vec / "acvp")],
    "check-ntru": [str(vec / "out")],
    "check-kopis": [str(vec / "kopis")],
    "check-xwing": [str(vec)],
    "check-isogeny": [str(vec / "csidh" / "out")],
    "check-frodo": [str(vec / "out")],
    "check-hqc": [str(vec / "out")],
    "check-mceliece": [str(vec / "out")],
    "check-bike": [str(vec / "out")],
    "check-mulvar": [],
    "check-recipient": [],
}
here = pathlib.Path(__file__).resolve().parent
repo = here.parent.parent


def run(cmd, **kw):
    p = subprocess.run(cmd, cwd=kw.pop("cwd", here), capture_output=True, text=True, **kw)
    return p.returncode, p.stdout, p.stderr


def first_line(cmd):
    return run(cmd)[1].splitlines()[0].strip()


def cpu():
    for line in pathlib.Path("/proc/cpuinfo").read_text().splitlines():
        if line.startswith("model name"):
            return line.split(":", 1)[1].strip()
    return platform.processor()


def sha3(path):
    return hashlib.sha3_256(path.read_bytes()).hexdigest()


checks = []
code, so, se = run([lake, "build"])
checks.append({"check": "lake build (CT, KemSpec, KemImpl, KemCheck, and Checks: axiom scan, statements, kernel on)",
               "pass": code == 0,
               "detail": (so + se).strip().splitlines()[-1:] })

exes = sorted(f"check-{p.stem.lower()}" for p in (here / "KemCheck").glob("*.lean")
              if p.stem not in ("EmitC", "EmitRust", "Progs"))  # Progs.lean is the shared program list
for exe in exes:
    code, so, se = run([lake, "build", exe])
    if code != 0:
        checks.append({"check": exe, "pass": False, "detail": "build failed: " + (so + se)[-400:]})
        continue
    args = EXE_ARGS.get(exe, [str(vec)])
    t0 = time.monotonic()
    code, so, se = run([str(here / ".lake/build/bin" / exe)] + args)
    wall = round(time.monotonic() - t0, 1)
    lines = so.splitlines()
    n_pass = sum(1 for l in lines if l.startswith("PASS"))
    n_fail = sum(1 for l in lines if l.startswith("FAIL"))
    checks.append({"check": exe, "pass": code == 0 and n_fail == 0 and n_pass > 0,
                   "detail": {"args": [os.path.relpath(a, vec) if a.startswith(str(vec)) else a
                                       for a in args],
                              "wall_seconds": wall, "pass_lines": n_pass, "fail_lines": n_fail,
                              "fails": [l for l in lines if l.startswith("FAIL")][:20],
                              "notes": [l for l in lines if l.startswith("NOTE")]}})

code, so, se = run([lake, "build", "emit-c"])
with tempfile.TemporaryDirectory() as d:
    t0 = time.monotonic()
    code_e, so_e, se_e = run([str(here / ".lake/build/bin/emit-c"), d])
    t1 = time.monotonic()
    code_b, so_b, se_b = run(["bash", str(here / "ctc/run.sh"), str(pathlib.Path(d) / "barrier")])
    t2 = time.monotonic()
    code_p, so_p, se_p = run(["bash", str(here / "ctc/run.sh"), str(pathlib.Path(d) / "plain"), "--report"])
    t3 = time.monotonic()
    code_s, so_s, se_s = run(["bash", str(here / "ctc/sanitize.sh"), str(pathlib.Path(d) / "plain")])
    t4 = time.monotonic()
    progs = sorted(p.stem for p in (pathlib.Path(d) / "barrier").glob("*.c"))
emit = {"programs": progs, "emit_wall_seconds": round(t1 - t0, 1),
        "interpreter_ms": [l for l in so_e.splitlines() if l.startswith("wrote")],
        "round_trips": [l for l in so_e.splitlines() if l.startswith(("PASS", "FAIL"))]}
lb, lp = so_b.splitlines(), so_p.splitlines()
checks.append({"check": "emitted C with value barriers: gcc and clang at -O2 and -O3, output equals the "
                        "interpreter's, memcheck with secrets undefined reports nothing; neg_* controls "
                        "must be reported; each family's decapsulation returns the encapsulated key",
               "pass": code == 0 and code_e == 0 and code_b == 0,
               "detail": dict(emit, run_wall_seconds=round(t2 - t1, 1),
                              pass_lines=sum(1 for l in lb if l.startswith("PASS")),
                              fail_lines=[l for l in lb if l.startswith("FAIL")])})
checks.append({"check": "emitted C as printed (no barriers): output equals the interpreter's and neg_* "
                        "controls are reported; memcheck reports in other programs are listed, not failed",
               "pass": code == 0 and code_e == 0 and code_p == 0,
               "detail": {"run_wall_seconds": round(t3 - t2, 1),
                          "pass_lines": sum(1 for l in lp if l.startswith("PASS")),
                          "fail_lines": [l for l in lp if l.startswith("FAIL")],
                          "memcheck_reports": [l for l in lp if l.startswith("REPORT")]}})

ls_ = so_s.splitlines()
checks.append({"check": "emitted C as printed, under AddressSanitizer and UndefinedBehaviorSanitizer (gcc and "
                        "clang, -O1): no out-of-bounds access or undefined behaviour on the test inputs, output "
                        "equals the interpreter's",
               "pass": code == 0 and code_e == 0 and code_s == 0,
               "detail": {"run_wall_seconds": round(t4 - t3, 1),
                          "pass_lines": sum(1 for l in ls_ if l.startswith("PASS")),
                          "fail_lines": [l for l in ls_ if l.startswith("FAIL")]}})

code, so, se = run([sys.executable, str(here / "inventory.py"), lake])
inv = [json.loads(l) for l in so.splitlines() if l.strip()]
bad = [t["theorem"] for t in inv if any("sorry" in a for a in t.get("axioms", []))]
checks.append({"check": "theorem inventory: no theorem depends on sorryAx", "pass": code == 0 and not bad,
               "detail": {"theorems": len(inv), "with_sorry": bad}})

code, so, se = run([sys.executable, str(here / "check.py"), lake, "--no-records"])
checks.append({"check": "check.py: generated files current, kernel checking not turned off", "pass": code == 0,
               "detail": (so + se).strip().splitlines()})

rec = {
    "retrieved": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    "commit": run(["git", "rev-parse", "HEAD"])[1].strip(),
    "command": f"cd spec/kem && python3 record.py {lake} {os.path.relpath(out_path, here)} VECTORS",
    "inputs": {
        "lean_toolchain": (here / "lean-toolchain").read_text().strip(),
        "vectors_in_repo": {str(p.relative_to(repo)): sha3(p) for p in sorted((here / "vectors").glob("*.json"))},
        "vectors": {str(p.relative_to(vec)): sha3(p) for p in sorted(vec.rglob("*"))
                    if p.is_file() and "build" not in p.relative_to(vec).parts
                    and (p.suffix in (".json", ".jsonl", ".rsp") or p.name == "SHA3-256SUMS")},
        "gcc": first_line(["gcc", "--version"]),
        "clang": first_line(["clang", "--version"]),
        "valgrind": first_line(["valgrind", "--version"]),
    },
    "machine": {"cpu": cpu(), "nproc": os.cpu_count(), "os": f"{platform.system()} {platform.release()}"},
    "checks": checks,
    "theorems": inv,
    "pass": all(c["pass"] for c in checks),
}
out_path.write_text(json.dumps(rec, indent=1) + "\n")
print(json.dumps({"pass": rec["pass"], "checks": [(c["check"], c["pass"]) for c in checks]}, indent=1))
sys.exit(0 if rec["pass"] else 1)
