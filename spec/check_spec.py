"""Check the Lean specification against PLAN.md section 3 and record the result.

Usage: python3 spec/check_spec.py [path-to-lake]

Runs `lake build` in spec/lean, then `lake env lean Axioms.lean`, and checks that
the build succeeds, that the #eval lines print true, true, true, some 42, some 42,
and that every theorem in Axioms.lean rests only on Lean's standard axioms.
Writes bench/results/<date>-lean-spec-check.json. Exits non-zero on any failure.
"""
import os, re, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "bench", "data"))
from _snapshot import write_snapshot  # noqa: E402

LAKE = sys.argv[1] if len(sys.argv) > 1 else os.environ.get("LAKE", "lake")
SPEC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lean")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_EVALS = ["true", "true", "true", "some 42", "some 42"]
REQUIRED = ["scan_correct", "spend_correct", "hybrid_correct", "agile_scan_correct",
            "pool_receive_correct"]


def run(args):
    p = subprocess.run(args, cwd=SPEC, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def main():
    _, version = run([LAKE, "env", "lean", "--version"])
    # Force a fresh elaboration so the #eval output is printed every time.
    run(["rm", "-rf", ".lake/build"])
    build_rc, build_out = run([LAKE, "build"])
    evals = re.findall(r"info: PQSAP\.lean:\d+:\d+: (.+)", build_out)
    errors = [l for l in build_out.splitlines() if l.startswith("error")]
    warnings = [l for l in build_out.splitlines() if l.startswith("warning")]
    ax_rc, ax_out = run([LAKE, "env", "lean", "Axioms.lean"])
    axioms = {}
    for m in re.finditer(r"'PQSAP\.(\w+)' depends on axioms: \[([^\]]*)\]", ax_out):
        axioms[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(r"'PQSAP\.(\w+)' does not depend on any axioms", ax_out):
        axioms[m.group(1)] = []
    checks = {
        "build_succeeds": build_rc == 0 and not errors,
        "no_warnings": not warnings,
        "evals_as_expected": evals == EXPECTED_EVALS,
        "required_theorems_printed": all(t in axioms for t in REQUIRED),
        "only_standard_axioms": ax_rc == 0 and all(set(a) <= STANDARD for a in axioms.values()),
    }
    path = write_snapshot("lean-spec-check", {
        "inputs": ["spec/lean/PQSAP.lean", "spec/lean/Axioms.lean", "spec/lean/lakefile.lean",
                   "spec/lean/lean-toolchain"],
        "lean_version": version.strip(),
        "commands": ["lake build", "lake env lean Axioms.lean"],
        "evals": evals,
        "expected_evals": EXPECTED_EVALS,
        "axioms": axioms,
        "errors": errors,
        "warnings": warnings,
        "checks": checks,
    })
    print(path)
    for k, v in checks.items():
        print(f"{k}: {v}")
    sys.exit(0 if all(checks.values()) else 1)


if __name__ == "__main__":
    main()
