"""Run the WebAssembly specification's test suite against spec/wasm's semantics.

Usage (from anywhere):
    python3 -I spec/wasm/spectest.py --wasm-tools=PATH [--lake=PATH] [--json FILE] [--lock]
                                     [NAME ...]

It fetches test/core of the specification's repository (Apache-2.0, see test/LICENSE there) at
a pinned commit, as a shallow, sparse checkout in spec/wasm/.deps/spec that is not committed,
and checks every .wast it uses against spectest.lock.json (--lock writes the lock instead).
It builds the runner with `lake build wasm-spectest`, converts each test script with
`wasm-tools json-from-wast` into a temporary directory under .deps/, runs
.lake/build/bin/wasm-spectest on it, deletes the conversion, and prints for each file the number
of commands, passed, failed, and skipped by reason. NAME selects files (without .wast);
the default is the list below.

With --json FILE it writes a record: this repository's commit and whether spec/wasm had
uncommitted changes, the specification's commit, wasm-tools' version and sha256, the counts of
every file and every failure. Exit status 1 if a command failed.
"""
import hashlib, json, pathlib, shutil, subprocess, sys, tempfile

REPO = "https://github.com/WebAssembly/spec"
COMMIT = "281d7a72812a99624ab144b791c8349833ec2bb8"
HERE = pathlib.Path(__file__).resolve().parent
DEST = HERE / ".deps" / "spec"
LOCK = HERE / "spectest.lock.json"
EXE = HERE / ".lake" / "build" / "bin" / "wasm-spectest"
FILES = ["i32", "i64", "int_exprs", "int_literals", "address", "align", "load", "store",
         "memory", "memory_size", "endianness", "block", "loop", "if", "br", "br_if", "return",
         "call", "local_get", "local_set", "local_tee", "select", "nop", "unreachable",
         "labels", "stack", "fac", "forward", "traps", "binary", "binary-leb128", "custom"]


def option(name):
    for a in sys.argv[1:]:
        if a.startswith(name + "="):
            return a.split("=", 1)[1]
    if name in sys.argv:
        return sys.argv[sys.argv.index(name) + 1]
    return None


def git(*args, cwd=DEST):
    subprocess.run(["git", *args], cwd=cwd, check=True)


def fetch():
    head = None
    if (DEST / ".git").exists():
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=DEST, capture_output=True,
                              text=True).stdout.strip()
    if head == COMMIT:
        return
    DEST.mkdir(parents=True, exist_ok=True)
    if not (DEST / ".git").exists():
        git("init", "-q")
        git("remote", "add", "origin", REPO)
    git("sparse-checkout", "set", "--no-cone", "/test/core/", "/test/LICENSE")
    git("fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", COMMIT)
    git("checkout", "-q", "--force", "--detach", COMMIT)


def sha256(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    args = sys.argv[1:]
    skip_next = False
    names = []
    for a in args:
        if skip_next:
            skip_next = False
            continue
        if a in ("--json", "--wasm-tools", "--lake"):
            skip_next = True
            continue
        if a.startswith("--"):
            continue
        names.append(a)
    names = names or FILES
    wasm_tools = option("--wasm-tools")
    if not wasm_tools:
        sys.exit("give --wasm-tools=PATH")
    wasm_tools = pathlib.Path(wasm_tools).resolve()
    lake = option("--lake") or shutil.which("lake") or str(pathlib.Path.home() / ".elan/bin/lake")
    json_out = option("--json")

    fetch()
    core = DEST / "test" / "core"
    used = {f"test/core/{n}.wast": sha256(core / f"{n}.wast") for n in FILES}
    used["test/LICENSE"] = sha256(DEST / "test" / "LICENSE")
    if "--lock" in args:
        LOCK.write_text(json.dumps({"repository": REPO, "commit": COMMIT, "license": "Apache-2.0",
                                    "sha256": used}, indent=1) + "\n")
        print(f"wrote {LOCK.name}: {len(used)} files")
        return 0
    lock = json.loads(LOCK.read_text())
    if lock["commit"] != COMMIT or lock["sha256"] != used:
        bad = sorted(set(lock["sha256"].items()) ^ set(used.items()))
        sys.exit(f"the checkout does not match {LOCK.name}: {bad[:5]}")
    for n in names:
        if n not in FILES:
            sys.exit(f"{n} is not in the list of files of {LOCK.name}")

    subprocess.run([lake, "build", "wasm-spectest"], cwd=HERE, check=True,
                   stdout=subprocess.DEVNULL)
    version = subprocess.run([str(wasm_tools), "--version"], capture_output=True,
                             text=True, check=True).stdout.strip()

    results, failures, total = {}, [], {"commands": 0, "passed": 0, "failed": 0, "skipped": 0}
    tmp_root = HERE / ".deps"
    for n in names:
        with tempfile.TemporaryDirectory(dir=tmp_root, prefix="spectest-") as tmp:
            tmp = pathlib.Path(tmp)
            out_json = tmp / f"{n}.json"
            subprocess.run([str(wasm_tools), "json-from-wast", str(core / f"{n}.wast"),
                            "-o", str(out_json), "--wasm-dir", str(tmp)], check=True)
            run = subprocess.run([str(EXE), str(out_json)], capture_output=True, text=True)
        if run.returncode not in (0, 1):
            sys.exit(f"{n}: wasm-spectest exited with {run.returncode}: {run.stderr[-2000:]}")
        counts = {"commands": 0, "passed": 0, "failed": 0, "skipped": 0}
        reasons = {}
        for line in run.stdout.splitlines():
            cols = line.split("\t")
            if cols[0] == "summary" or len(cols) < 5:
                continue
            counts["commands"] += 1
            status, reason = cols[2], cols[3]
            if status == "pass":
                counts["passed"] += 1
            elif status == "fail":
                counts["failed"] += 1
                failures.append({"file": f"{n}.wast", "line": int(cols[0]), "command": cols[1],
                                 "reason": reason, "detail": cols[4]})
            else:
                counts["skipped"] += 1
                reasons[reason] = reasons.get(reason, 0) + 1
        for k in total:
            total[k] += counts[k]
        results[n] = {**counts, "skipped_by_reason": dict(sorted(reasons.items(),
                                                                 key=lambda kv: -kv[1]))}
        print(f"{n}.wast: {counts['commands']} commands, {counts['passed']} passed, "
              f"{counts['failed']} failed, {counts['skipped']} skipped")
        for r, c in results[n]["skipped_by_reason"].items():
            print(f"    skipped {c}: {r}")
    print(f"total: {total['commands']} commands, {total['passed']} passed, "
          f"{total['failed']} failed, {total['skipped']} skipped")
    for f in failures:
        print(f"FAIL {f['file']}:{f['line']} {f['command']}: {f['reason']} {f['detail']}")

    if json_out:
        root = HERE.parent.parent

        def rgit(*a):
            return subprocess.run(["git", *a], cwd=root, capture_output=True, text=True,
                                  check=True).stdout.strip()
        record = {
            "commit": rgit("rev-parse", "HEAD"),
            "worktree_dirty": bool(rgit("status", "--porcelain", "--", "spec/wasm")),
            "command": ["python3 -I spec/wasm/spectest.py --wasm-tools=PATH --json "
                        + pathlib.Path(json_out).name] + names,
            "spec_repository": REPO,
            "spec_commit": COMMIT,
            "wasm_tools_version": version,
            "wasm_tools_sha256": sha256(wasm_tools),
            "fuel": "see WasmSpectest.lean: fuel 100000000, call depth 1000, memory 1024 pages",
            "total": total,
            "files": results,
            "failures": failures,
        }
        pathlib.Path(json_out).write_text(json.dumps(record, indent=1) + "\n")
        print(f"wrote {json_out}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
