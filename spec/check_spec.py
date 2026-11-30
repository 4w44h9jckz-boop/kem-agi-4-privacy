"""Check the Lean specification against PLAN.md section 3 and record the result.

Usage: python3 spec/check_spec.py [path-to-lake] [--swap COMMIT]

Runs `lake build` in spec/lean (PQSAP.lean and Lists.lean), then
`lake env lean Axioms.lean`, and checks that the build succeeds with no warnings, that
the #eval lines print what they should, and that every theorem in Axioms.lean rests
only on Lean's standard axioms.

With `--swap COMMIT`, it also records the diff of that commit, the swap of a new suite
into the specification (files and lines, from `git diff --numstat`), checks that it
changed only spec/lean/PQSAP.lean, and runs `lake env lean Swap.lean`, whose #eval lines
use the new suite through the list-level definitions of Lists.lean.

Writes bench/results/<date>-lean-spec-check.json. Exits non-zero on any failure.
"""
import os, re, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "bench", "data"))
from _snapshot import write_snapshot  # noqa: E402

ARGS = sys.argv[1:]
SWAP = None
if "--swap" in ARGS:
    i = ARGS.index("--swap")
    SWAP = ARGS[i + 1]
    del ARGS[i:i + 2]
LAKE = ARGS[0] if ARGS else os.environ.get("LAKE", "lake")
SPEC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lean")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_EVALS = [
    # PQSAP.lean
    "true", "true", "true", "some 42", "some 42",
    # Lists.lean: the sender's choice, the scanner, the pause rule
    "some (PQSAP.Suite.ab)", "some (PQSAP.Suite.a)", "none",
    "some (PQSAP.SpendId.account)", "some (PQSAP.SpendId.eoa)",
    "some (PQSAP.SpendId.account, 27, some 42)", "none",
    "none", "some 0", "some 1",
]
REQUIRED = ["scan_correct", "spend_correct", "hybrid_correct", "agile_scan_correct",
            "pool_receive_correct",
            # Lists.lean
            "pay_found", "pay_found_under_chosen", "pay_not_denied", "no_payment_if_all_denied",
            "no_payment_if_all_spends_denied", "pause", "pause_resumes", "pay_noninterference",
            "scan_noninterference", "scan_other_keys", "ercSpending_separated", "toy_pay_found",
            "toy_pay_found_under_chosen"]
# Swap.lean, once a fourth toy suite is swapped in.
EXPECTED_SWAP_EVALS = ["some (PQSAP.Suite.c)", "some (PQSAP.Suite.a)",
                       "some (PQSAP.SpendId.eoa, 17, some 42)"]
REQUIRED_SWAP = ["toyC_correct"]


def run(args):
    p = subprocess.run(args, cwd=SPEC, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def main():
    _, version = run([LAKE, "env", "lean", "--version"])
    # Force a fresh elaboration so the #eval output is printed every time.
    run(["rm", "-rf", ".lake/build"])
    build_rc, build_out = run([LAKE, "build"])
    evals = re.findall(r"info: (?:PQSAP|Lists)\.lean:\d+:\d+: (.+)", build_out)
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
    inputs = ["spec/lean/PQSAP.lean", "spec/lean/Lists.lean", "spec/lean/Axioms.lean",
              "spec/lean/lakefile.lean", "spec/lean/lean-toolchain"]
    commands = ["lake build", "lake env lean Axioms.lean"]
    swap = None
    if SWAP:
        git = lambda *a: subprocess.run(["git", *a], capture_output=True, text=True).stdout.strip()
        full = git("rev-parse", SWAP)
        numstat = git("diff", "--numstat", f"{full}^", full)
        files = []
        for line in numstat.splitlines():
            added, deleted, name = line.split("\t")
            files.append({"file": name, "added": int(added), "deleted": int(deleted)})
        sw_rc, sw_out = run([LAKE, "env", "lean", "Swap.lean"])
        # Run directly, Lean prints #eval results as plain lines and other messages as
        # "Swap.lean:line:col: severity: ...".
        sw_messages = [l for l in sw_out.splitlines() if re.match(r"Swap\.lean:\d+:\d+:", l)]
        sw_evals = [l for l in sw_out.splitlines() if l.strip() and l not in sw_messages]
        sw_errors = sw_messages
        swap = {
            "commit": full,
            "subject": git("log", "-1", "--format=%s", full),
            "diff_command": f"git diff --numstat {full[:7]}^ {full[:7]}",
            "files": files,
            "lines_added": sum(f["added"] for f in files),
            "lines_deleted": sum(f["deleted"] for f in files),
            "swap_lean_evals": sw_evals,
            "expected_swap_lean_evals": EXPECTED_SWAP_EVALS,
            "swap_lean_errors": sw_errors,
        }
        checks["swap_changes_only_PQSAP_lean"] = [f["file"] for f in files] == ["spec/lean/PQSAP.lean"]
        checks["swap_deletes_no_line"] = swap["lines_deleted"] == 0
        checks["swap_theorems_printed"] = all(t in axioms for t in REQUIRED_SWAP)
        checks["swap_lean_evals_as_expected"] = sw_rc == 0 and not sw_errors and sw_evals == EXPECTED_SWAP_EVALS
        inputs.append("spec/lean/Swap.lean")
        commands += [swap["diff_command"], "lake env lean Swap.lean"]
    path = write_snapshot("lean-spec-check", {
        "inputs": inputs,
        "lean_version": version.strip(),
        "commands": commands,
        "evals": evals,
        "expected_evals": EXPECTED_EVALS,
        "axioms": axioms,
        "errors": errors,
        "warnings": warnings,
        "swap": swap,
        "checks": checks,
    })
    print(path)
    for k, v in checks.items():
        print(f"{k}: {v}")
    sys.exit(0 if all(checks.values()) else 1)


if __name__ == "__main__":
    main()
