"""The differential trace, live: runs spec/lean/Trace.lean with Lean and the
crate's `trace` binary on the same fixed inputs, compares them line by line and
records the result in bench/results/<date>-differential-trace.json.

Usage (from the repository root): python3 wallet/scripts/differential.py [path-to-lake]
"""
import hashlib, os, subprocess, sys

ROOT = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True).stdout.strip()
sys.path.insert(0, os.path.join(ROOT, "bench", "data"))
os.chdir(ROOT)
from _snapshot import write_snapshot  # noqa: E402

lake = sys.argv[1] if len(sys.argv) > 1 else os.environ.get("LAKE", "lake")
spec = os.path.join(ROOT, "spec", "lean")
subprocess.run([lake, "build"], cwd=spec, check=True, capture_output=True)
lean = subprocess.run([lake, "env", "lean", "Trace.lean"], cwd=spec, check=True, capture_output=True, text=True).stdout
rust = subprocess.run(["cargo", "run", "--quiet", "--release", "--bin", "trace"], cwd=os.path.join(ROOT, "wallet"),
                      check=True, capture_output=True, text=True).stdout
L, R = lean.splitlines(), rust.splitlines()
diff = [i + 1 for i, (a, b) in enumerate(zip(L, R)) if a != b]
fixture = open(os.path.join(ROOT, "wallet/tests/fixtures/lean_trace.txt")).read()
path = write_snapshot("differential-trace", {
    "inputs": ["spec/lean/PQSAP.lean", "spec/lean/Trace.lean", "wallet/src/toy.rs", "wallet/src/sap.rs", "wallet/src/kem.rs"],
    "lean_lines": len(L), "rust_lines": len(R), "differing_lines": diff,
    "lean_sha256": hashlib.sha256(lean.encode()).hexdigest(), "rust_sha256": hashlib.sha256(rust.encode()).hexdigest(),
    "fixture_matches_lean": fixture == lean,
    "kinds": {k: sum(1 for l in L if l.startswith(k)) for k in ["sap a ", "sap b ", "sap ab ", "pool a ", "pool b ", "pool ab "]},
    "equal": L == R,
})
print(path, "equal" if L == R else f"DIFFER at lines {diff[:10]}")
sys.exit(0 if L == R else 1)
