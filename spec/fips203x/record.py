"""Fetch and check note 000014, build the proof that KemSpec.MLKEM equals the note's FIPS 203, and
record the result (PLAN 14.10).

Usage, from the repository root, with Lake on PATH (or LAKE naming it):

    python3 spec/fips203x/record.py

It runs fetch.py, which checks the note's files against crypto-notes.lock.json; `lake build`, whose
default targets are Fips203x and Checks (Checks/Axioms.lean fails the build if a declaration under
Fips203x/ needs an axiom beyond Lean's three, if a theorem the README names is missing, or if the
kernel's type checking is off); and `#print axioms` on each theorem Checks/Axioms.lean names, with
the number of declarations under Fips203x/.

Writes bench/results/<date>-fips203x.json; exits non-zero if a check fails. Run it on a committed
tree: the record names the commit at the end of the run.
"""
import hashlib, json, os, pathlib, re, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "bench" / "data"))
from _snapshot import write_snapshot  # noqa: E402

lake = os.environ.get("LAKE", "lake")
STD = {"propext", "Classical.choice", "Quot.sound"}
checks = []


def check(name, ok, detail=""):
    checks.append({"check": name, "pass": bool(ok), **({"detail": detail} if detail else {})})
    print(("ok   " if ok else "FAIL ") + name)


def rel(p):
    return str(pathlib.Path(p).resolve().relative_to(ROOT))


def sha3(p):
    return hashlib.sha3_256(pathlib.Path(p).read_bytes()).hexdigest()


def run(cmd, **kw):
    t = time.monotonic()
    p = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True, stdin=subprocess.DEVNULL, **kw)
    return p, round(time.monotonic() - t, 1)


inputs = {rel(p): sha3(p) for p in sorted([
    *HERE.glob("*.py"), *HERE.glob("*.json"), HERE / "lakefile.toml", HERE / "lean-toolchain",
    HERE / "Fips203x.lean", *(HERE / "Fips203x").rglob("*.lean"), *(HERE / "Checks").rglob("*.lean")])}
lock = json.loads((HERE / "crypto-notes.lock.json").read_text())

p, s = run([sys.executable, "-I", str(HERE / "fetch.py")])
fetched = {"command": "python3 -I spec/fips203x/fetch.py", "returncode": p.returncode, "seconds": s,
           "output": (p.stdout + p.stderr).strip().splitlines()[-1:]}
check("fetch.py: the note's files match crypto-notes.lock.json", p.returncode == 0,
      (p.stdout + p.stderr)[-800:] if p.returncode else "")

p, s = run([lake, "build"])
out = p.stdout + p.stderr
jobs = re.search(r"Build completed successfully \((\d+) jobs?\)", out)
build = {"command": "lake build (in spec/fips203x)", "returncode": p.returncode, "seconds": s,
         "jobs": int(jobs.group(1)) if jobs else None}
check("lake build passes, Checks/Axioms.lean included", p.returncode == 0 and jobs is not None,
      out[-1500:] if p.returncode else "")
own = [l for l in out.splitlines() if re.match(r"warning: (\./)?(Fips203x|Checks)[/.]", l)]
build["warnings_elsewhere"] = sum(1 for l in out.splitlines() if l.startswith("warning:")) - len(own)
check("no warning in Fips203x/ or Checks/ (those of the modules it builds from spec/kem and the "
      "note are counted, not checked)", not own, "\n".join(own)[:1500])

headline = re.findall(r"`(Fips203x\.\w+)", (HERE / "Checks" / "Axioms.lean").read_text())
axioms, declarations = {}, None
with tempfile.TemporaryDirectory() as tmp:
    f = pathlib.Path(tmp) / "PrintAxioms.lean"
    f.write_text("import Lean\nimport Fips203x\nopen Lean\n"
                 "run_cmd do\n"
                 "  let env ← getEnv\n"
                 "  let mut n := 0\n"
                 "  for h : i in [0:env.header.moduleNames.size] do\n"
                 "    if env.header.moduleNames[i].getRoot == `Fips203x then\n"
                 "      n := n + env.header.moduleData[i]!.constNames.size\n"
                 "  logInfo m!\"DECLARATIONS {n}\"\n"
                 + "".join(f"#print axioms {n}\n" for n in headline))
    p, s = run([lake, "env", "lean", str(f)])
    out = p.stdout + p.stderr
for n in headline:
    m = re.search(rf"'{re.escape(n)}' depends on axioms: \[([^\]]*)\]", out)
    axioms[n] = [a.strip() for a in m.group(1).split(",") if a.strip()] if m else None
m = re.search(r"DECLARATIONS (\d+)", out)
declarations = int(m.group(1)) if m else None
check(f"the {len(headline)} theorems Checks/Axioms.lean names exist and rest on Lean's three "
      "standard axioms at most",
      len(headline) > 0 and all(a is not None and set(a) <= STD for a in axioms.values()),
      json.dumps({k: v for k, v in axioms.items() if v is None or not set(v) <= STD}) or out[-800:])

path = write_snapshot("fips203x", {
    "what": "KemSpec.MLKEM proved equal to note 000014's FIPS 203 (anthropics/crypto-notes, MIT or "
            "CC0, fetched at a pinned commit and not copied): for ML-KEM-512, -768 and -1024 and "
            "every input of the right lengths, the note's KeyGen_internal, Encaps_internal and "
            "Decaps_internal return some of KemSpec's when every matrix entry finishes within nb "
            "SHAKE128 blocks, for any nb, and none if and only if no nb exists; built with Lean "
            "v4.36.0",
    "versions": {"lean": (HERE / "lean-toolchain").read_text().strip(),
                 "crypto-notes": lock.get("commit"), "note_files": len(lock.get("sha256", {}))},
    "inputs_sha3_256": inputs,
    "pass": all(c["pass"] for c in checks),
    "checks": checks,
    "fetch": fetched,
    "build": build,
    "declarations_under_Fips203x": declarations,
    "axioms": axioms,
    "not_covered": [
        "FIPS 203 itself: both readings are transcriptions, and where they differ the README "
        "lists it; neither is proved to be the document",
        "the note's theorems/ package, which needs Mathlib and is not fetched",
        "inputs outside the lengths of a parameter set",
    ],
})
print(path)
sys.exit(0 if all(c["pass"] for c in checks) else 1)
