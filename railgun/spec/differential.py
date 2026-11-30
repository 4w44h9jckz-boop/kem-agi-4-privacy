"""The Railgun receiver's differential trace, live: Lean's pool lines from
spec/lean/Trace.lean against railgun/spec/trace.mjs (the generic pool code the
Railgun receiver runs, on the specification's toy suites). Records
bench/results/<date>-railgun-differential-trace.json.

Usage (from the repository root): python3 railgun/spec/differential.py [path-to-lake]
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
L = [l for l in lean.splitlines() if l.startswith("pool ")]
J = subprocess.run(["node", "railgun/spec/trace.mjs"], check=True, capture_output=True, text=True).stdout.splitlines()
diff = [i + 1 for i, (a, b) in enumerate(zip(L, J)) if a != b]
equal = L == J
path = write_snapshot("railgun-differential-trace", {
    "inputs": ["spec/lean/PQSAP.lean", "spec/lean/Trace.lean", "railgun/spec/pool.mjs", "railgun/spec/trace.mjs"],
    "node": subprocess.run(["node", "--version"], capture_output=True, text=True).stdout.strip(),
    "lean_pool_lines": len(L), "js_pool_lines": len(J), "differing_lines": diff,
    "lean_sha256": hashlib.sha256("\n".join(L).encode()).hexdigest(),
    "js_sha256": hashlib.sha256("\n".join(J).encode()).hexdigest(),
    "equal": equal,
})
print(path, "equal" if equal else f"DIFFER at lines {diff[:10]}")
sys.exit(0 if equal else 1)
