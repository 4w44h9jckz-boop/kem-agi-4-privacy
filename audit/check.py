"""Check audit/ against the repository.

Usage (from the repository root): python3 audit/check.py

- every repository path in backticks in audit/*.md exists (a `path:N` also needs line N)
- every Lean declaration that claims.md lists on a "- Lean:" line is declared in the file named
  before it
- every record named in audit/*.md exists in bench/results/
- for each record in RECORDS: whether it passed, whether a newer record of the same kind exists,
  and which of the files it ran on changed since its commit

It reads files and runs git; it builds nothing. Exit status 1 if a path, declaration or record is
missing or a record failed; stale records are reported but do not fail the check, since they are
an open item, not an error in this folder.
"""
import json, pathlib, re, subprocess, sys

repo = pathlib.Path(__file__).resolve().parent.parent
here = repo / "audit"
results = repo / "bench" / "results"
TOP = ("spec/", "wallet/", "erc/", "bench/", "audit/", "chain/", "railgun/", "background/")

# the correctness proofs: no program, printer or script imports or reads them
PROOFS = [":(exclude)spec/kem/KemImpl/Correct", ":(exclude)spec/kem/KemSpec/Refine.lean",
          ":(exclude)spec/kem/KemSpec/FrodoRefine.lean", ":(exclude)spec/kem/CT/Frame.lean"]

# the experiment binaries' profile reading (PLAN 12.3): only the scenarios, erc_behaviours and e2e
# binaries compile it, and only railgun/scenarios.js, baseline.js and e2e-leg.mjs load profiles.js
READBACK = [":(exclude)wallet/src/bin/scenarios.rs", ":(exclude)wallet/src/bin/erc_behaviours.rs",
            ":(exclude)wallet/src/bin/e2e.rs", ":(exclude)wallet/src/produced.rs"]

# record: the files it ran on, relative to the repository root (the spec/kem sets as in spec/kem/check.py;
# spec/kem/rust/wasm_record.py writes its own record and is read by neither record.py nor the crate)
# the crate's own record scripts, which qemu.py and native.py do not run
RUST_RECORD_SCRIPTS = [":(exclude)spec/kem/rust/record.py", ":(exclude)spec/kem/rust/scripts",
                       ":(exclude)spec/kem/rust/wasm_record.py"]

RECORDS = {
    # the model's pin and the decoder theorem; spec/a64's build since 13.2 is in the a64-emit records
    "2026-12-18-a64-model.json": ["spec/a64/fetch.py", "spec/a64/model.lock.json", "spec/a64/lean-toolchain",
                                  "spec/a64/A64/Smoke.lean"],
    # the emitter's proof (13.3) and the clang function's (13.6) import spec/kem's correctness proofs
    "2026-12-23-a64-emit.json": ["spec/a64", ":(exclude)*.md", "spec/kem/CT", "spec/kem/KemImpl",
                                 "spec/kem/KemSpec", "spec/kem/KemCheck/EmitC.lean", "spec/kem/lakefile.lean"],
    "2026-12-23-a64-qemu.json": ["spec/a64", ":(exclude)*.md", "spec/kem/CT", "spec/kem/KemImpl",
                                 "spec/kem/KemSpec", "spec/kem/rust", ":(exclude)spec/kem/rust/*.md",
                                 ":(exclude)spec/kem/rust/anneal", *RUST_RECORD_SCRIPTS],
    "2026-12-23-x64-emit.json": ["spec/x86", ":(exclude)*.md", ":(exclude)spec/x86/native.py",
                                 ":(exclude)spec/x86/stub.s", "spec/kem/CT", "spec/kem/KemImpl",
                                 "spec/kem/KemSpec", "spec/kem/KemCheck/EmitC.lean"],
    "2026-12-23-x64-native.json": ["spec/x86", ":(exclude)*.md", ":(exclude)spec/x86/check.py", "spec/kem/CT", "spec/kem/KemImpl",
                                   "spec/kem/KemSpec", "spec/kem/rust", ":(exclude)spec/kem/rust/*.md",
                                   ":(exclude)spec/kem/rust/anneal", *RUST_RECORD_SCRIPTS],
    # PLAN 14: the Wasm back end imports spec/kem's correctness proofs; v8.py runs emit-wasm's modules
    "2026-12-23-wasm.json": ["spec/wasm", ":(exclude)*.md", "spec/kem/CT", "spec/kem/KemImpl",
                           "spec/kem/KemSpec", "spec/kem/KemCheck/EmitC.lean", "spec/kem/lakefile.lean"],
    "2026-12-23-wasm-v8.json": ["spec/wasm", ":(exclude)*.md", "spec/kem/CT", "spec/kem/KemImpl",
                                "spec/kem/KemSpec", "spec/kem/KemCheck/EmitC.lean"],
    "2026-12-23-wasm-locals-v8.json": ["spec/wasm", ":(exclude)*.md", "spec/kem/CT", "spec/kem/KemImpl",
                                       "spec/kem/KemSpec", "spec/kem/KemCheck/EmitC.lean"],
    "2026-12-19-wasm-diff.json": ["spec/wasm/Wasm", "spec/wasm/Wasm.lean", "spec/wasm/WasmDiff.lean",
                                  "spec/wasm/diff.py", "spec/wasm/diff.mjs", "spec/wasm/spectest.py",
                                  "spec/wasm/lakefile.toml"],
    "2026-12-19-fips203-xcheck.json": ["spec/xcheck", ":(exclude)*.md", "spec/kem/KemSpec", "spec/kem/lakefile.lean"],
    "2026-12-23-lean-spec-check.json": ["spec/lean", "spec/vcvio", ":(exclude)*.md"],
    "2026-12-23-kem-ct-families.json": ["spec/kem", ":(exclude)*.md", ":(exclude)spec/kem/analysis",
                                        ":(exclude)spec/kem/check.py", ":(exclude)spec/kem/rust"],
    "2026-12-23-kem-ct-rust.json": ["spec/kem/rust", ":(exclude)spec/kem/rust/*.md", ":(exclude)spec/kem/rust/anneal",
                                    ":(exclude)spec/kem/rust/wasm_record.py", "spec/kem/CT",
                                    "spec/kem/KemSpec", "spec/kem/KemImpl", "spec/kem/KemCheck/EmitRust.lean",
                                    *PROOFS],
    "2026-12-23-kem-loop-bounds.json": ["spec/kem/analysis/bounds.py", "spec/kem/KemImpl", *PROOFS],
    "2026-12-10-kem-constants.json": ["spec/kem/analysis/constants.py", "spec/kem/KemSpec", *PROOFS],
    "2026-12-23-kem-differential.json": ["wallet/src", "wallet/diff", "wallet/scripts", "wallet/Cargo.toml",
                                       "wallet/Cargo.lock", "spec/kem/rust/src", *READBACK],
    "2026-12-23-wallet-suites.json": ["wallet/src", "wallet/Cargo.toml", "wallet/Cargo.lock", "spec/kem/rust/src", *READBACK],
    "2026-12-23-wallet-cargo-test.json": ["wallet/src", "wallet/tests", "wallet/Cargo.toml", "wallet/Cargo.lock",
                                          "spec/kem/rust/src", "erc/assets/vectors", ":(exclude)*.md"],
    "2026-12-23-vectors-regenerated.json": ["wallet/src", "wallet/Cargo.toml", "wallet/Cargo.lock", "spec/kem/rust/src",
                                            "erc/assets/vectors", ":(exclude)*.md", *READBACK],
    "2026-12-23-differential-trace.json": ["spec/lean/PQSAP.lean", "spec/lean/Trace.lean", "wallet/src/toy.rs",
                                           "wallet/src/sap.rs", "wallet/src/kem.rs", "wallet/scripts/differential.py"],
    "2026-12-23-erc-behaviour-tests.json": ["wallet/src", "wallet/contracts", "wallet/Cargo.toml", "wallet/Cargo.lock", "chain",
                                            ":(exclude)*.md"],
    "2026-12-23-wallet-scenarios.json": ["wallet/src", "wallet/contracts", "wallet/Cargo.toml", "wallet/Cargo.lock", "chain",
                                         ":(exclude)*.md"],
    "2026-12-23-e2e.json": ["wallet/src", "wallet/contracts", "wallet/Cargo.toml", "wallet/Cargo.lock", "chain", ":(exclude)*.md"],
    "2026-12-23-checklist.json": ["checklist", "wallet/src", "wallet/contracts", "wallet/Cargo.toml", "wallet/Cargo.lock", "railgun/src",
                                    "chain", "erc/assets/vectors", "wallet/tests/fixtures", "erc/assets/delivery-descriptor/schema",
                                    ":(exclude)*.md", ":(exclude)checklist/declarations", ":(exclude)checklist/check.py",
                                    ":(exclude)checklist/experiments", ":(exclude)railgun/src/profiles.js", *READBACK],
    "2026-12-17-mainnet-monitor.json": ["checklist/monitor.py", "checklist/kitlib.py"],
    "2026-12-22-experiments-under-profiles.json": ["checklist/experiments", "checklist/kitlib.py", "checklist/descriptors",
                                                   ":(exclude)*.md"],
    "2026-12-22-delivery-descriptor.json": ["checklist/kitlib.py", "checklist/descriptors", "erc/assets/delivery-descriptor",
                                            "erc/assets/vectors/meta_address.json", ":(exclude)*.md"],
    "2026-12-23-hidden-suite.json": ["bench/hidden-suite", "wallet/src", "wallet/Cargo.toml", "wallet/Cargo.lock",
                                   "spec/kem/rust/src", ":(exclude)*.md", *READBACK],
}

failed = []


def report(ok, what, detail=""):
    print(("ok   " if ok else "FAIL ") + what)
    if detail:
        print("     " + detail)
    if not ok:
        failed.append(what)


def git(*args):
    return subprocess.run(["git", *args], cwd=repo, capture_output=True, text=True).stdout


docs = {p.name: p.read_text() for p in sorted(here.glob("*.md"))}

# ------------------------------------------------------------------------------------ paths
missing = []
count = 0
for name, text in docs.items():
    for tok in re.findall(r"`([^`\s]+)`", text):
        m = re.fullmatch(r"([\w./-]+?)(?::(\d+))?", tok)
        if not m or not m[1].startswith(TOP):
            continue
        count += 1
        path = repo / m[1].rstrip("/")
        if not path.exists():
            missing.append(f"{name}: {tok}")
        elif m[2] and (not path.is_file() or int(m[2]) > len(path.read_text().splitlines())):
            missing.append(f"{name}: {tok} (no such line)")
report(not missing, f"the {count} repository paths in audit/*.md exist", "; ".join(missing[:10]))

# ----------------------------------------------------------------------- Lean declarations
DECL = r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*" \
       r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+(?:[\w.]*\.)?{}\b"
absent, names = [], 0
for line in docs["claims.md"].splitlines():
    if not line.startswith("- Lean:"):
        continue
    for part in line[len("- Lean:"):].split(";"):
        toks = re.findall(r"`([^`]+)`", part)
        if not toks:
            continue
        f, decls = repo / toks[0], toks[1:]
        src = f.read_text() if f.exists() else ""
        for d in decls:
            names += 1
            last = d.split(".")[-1]
            if not re.search(DECL.format(re.escape(last)), src, re.M):
                absent.append(f"{d} in {toks[0]}")
report(not absent and names > 0, f"the {names} Lean declarations in claims.md are declared where it says",
       "; ".join(absent[:10]))

# ------------------------------------------------------------------------------- records
named = sorted({r for t in docs.values() for r in re.findall(r"\d{4}-\d\d-\d\d-[\w-]+\.json", t)})
gone = [r for r in named if not (results / r).exists()]
report(not gone, f"the {len(named)} records named in audit/*.md exist", ", ".join(gone))
unlisted = [r for r in named if r not in RECORDS and (results / r).exists()]
report(not unlisted, "every record named is in check.py's RECORDS", ", ".join(unlisted))

print()
stale = []
for rec, paths in RECORDS.items():
    p = results / rec
    if not p.exists():
        report(False, f"{rec} exists")
        continue
    d = json.loads(p.read_text())
    commit = d.get("commit", "")
    ok = d.get("pass", d.get("all_pass", d.get("all_expectations_met", True)))
    report(ok is not False, f"{rec} passed (commit {commit[:7]})")
    kind = re.sub(r"-\d+$", "", rec[11:-5])
    # Newest by retrieval time, then by date and the -N suffix of the name (no suffix is 1).
    order = lambda q: (json.loads(q.read_text()).get("retrieved", ""), q.name[:10],  # noqa: E731
                       int(m.group(1)) if (m := re.search(r"-(\d+)\.json$", q.name[11:])) else 1)
    same = sorted((q for q in results.glob(f"*-{kind}*.json")
                   if re.fullmatch(rf"\d{{4}}-\d\d-\d\d-{re.escape(kind)}(-\d+)?\.json", q.name)), key=order)
    newest = same[-1].name if same else rec
    if newest != rec:
        report(False, f"{rec} is the newest {kind} record", f"newer: {newest}")
    changed = git("diff", "--name-only", commit, "--", *paths).split()
    changed += git("ls-files", "--others", "--exclude-standard", "--", *paths).split()
    if d.get("worktree_dirty"):
        print("     written from a dirty worktree")
    if changed:
        stale.append(rec)
        print(f"     ran on files that changed since: {', '.join(sorted(set(changed))[:6])}"
              + (f" and {len(set(changed)) - 6} more" if len(set(changed)) > 6 else ""))

print()
print(f"{len(stale)} of {len(RECORDS)} records ran on files that changed since: " + ", ".join(stale)
      if stale else "every record ran on the current files")
print("all present" if not failed else f"{len(failed)} failed")
sys.exit(1 if failed else 0)
