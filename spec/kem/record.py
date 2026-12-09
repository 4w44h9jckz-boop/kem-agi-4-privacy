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
checks.append({"check": "lake build (CT, KemSpec, KemImpl)", "pass": code == 0,
               "detail": (so + se).strip().splitlines()[-1:] })

exes = sorted(f"check-{p.stem.lower()}" for p in (here / "KemCheck").glob("*.lean")
              if p.stem != "EmitC")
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
                              "fails": [l for l in lines if l.startswith("FAIL")][:20]}})

code, so, se = run([lake, "build", "emit-c"])
with tempfile.TemporaryDirectory() as d:
    code_e, so_e, se_e = run([str(here / ".lake/build/bin/emit-c"), d])
    code_c, so_c, se_c = run(["bash", str(here / "ctc/run.sh"), d])
    progs = sorted(p.stem for p in pathlib.Path(d).glob("*.c"))
lines = so_c.splitlines()
checks.append({"check": "emitted C: gcc and clang at -O2 and -O3, output equals the interpreter's, "
                        "memcheck with secrets undefined; neg_* controls must be flagged",
               "pass": code == 0 and code_e == 0 and code_c == 0,
               "detail": {"programs": progs,
                          "pass_lines": sum(1 for l in lines if l.startswith("PASS")),
                          "fail_lines": [l for l in lines if l.startswith("FAIL")]}})

code, so, se = run([sys.executable, str(here / "inventory.py"), lake])
inv = [json.loads(l) for l in so.splitlines() if l.strip()]
bad = [t["theorem"] for t in inv if any("sorry" in a for a in t.get("axioms", []))]
checks.append({"check": "theorem inventory: no theorem depends on sorryAx", "pass": code == 0 and not bad,
               "detail": {"theorems": len(inv), "with_sorry": bad}})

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
