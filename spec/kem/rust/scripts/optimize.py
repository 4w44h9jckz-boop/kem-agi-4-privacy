"""Try one candidate change to kem-ct: run every check on it, count its instructions against the
committed tree, and keep it or set it aside.

Usage, from the repository root, with the candidate as uncommitted changes:

    python3 spec/kem/rust/scripts/optimize.py LAKE VECTORS [--note TEXT]

LAKE is the lake of spec/kem's toolchain; VECTORS the vector root `rust/record.py` takes.

1. Surface. A candidate may change only the files in SURFACE: the Rust printer and the program
   that runs it. Every other file is frozen, among them the Lean programs and their policies,
   the statements check, the specifications, the vectors, the tests and their data, the barrier
   and the crate's API (src/ct.rs, src/lib.rs), Cargo.toml, this script, the score example,
   check.py and the records. A candidate that changes a frozen file is set aside before anything
   runs: that diff is for a person to read. The generated files are not part of a candidate:
   step 3 writes them, and it must leave the interpreter's test data as it is, since the
   programs are frozen.
2. `lake build`: every constant-time and recipient-key theorem, the pinned statements, the axiom
   scan.
3. `emit-rust`: the generated files, from the candidate's printer. It refuses a function that
   fails `check` with every parameter secret.
4. `check.py LAKE --no-records`, never `--write`: Kem.lean, the pinned statements, the policy
   lists of the recipient-key theorems, REVIEW.md's table, the generated files, no kernel escape.
5. `cargo test --release`: the printed functions against the Lean interpreter (a case for each
   line of its test data), the vectors, and 1000 random rounds against libcrux for each scheme,
   with prepared keys too.
6. memcheck: no report with the secrets, the receiver's key and the prepared keys undefined;
   both controls reported.
7. Score: callgrind's instructions per call for the nine operations of the default build
   (`examples/score.rs`; the count for 11 calls minus the count for 1, over 10). The base is the
   same count for the crate at HEAD, built from `git archive HEAD` and kept in the log
   directory by commit.

The candidate is kept, that is left in the working tree, if every step passes, the geometric
mean of candidate over base across the nine operations is below 1 - MIN_GAIN, and no operation
is above 1 + MAX_LOSS. Otherwise it is set aside with `git stash push --include-untracked`, where
it can be read or restored. Each candidate adds a line to LOG/log.jsonl: the base commit, the
files changed, the SHA3-256 of the diff, each step's result and time, the counts and the
decision. Nothing is committed: committing a kept candidate, and re-running the records
(`rust/record.py`, `rust/scripts/profile.py`), is the operator's step.

Not covered here: WebAssembly and the timings (`rust/record.py` runs them), the other families
(`spec/kem/record.py`). Callgrind counts instructions, not time. The Lean programs are not a
surface yet: a change there could also weaken a policy (make a parameter array public) or add a
`declassify`, which the pinned statements do not show, so it needs a guard for both first.
"""
import hashlib, json, math, os, pathlib, re, subprocess, sys, tarfile, tempfile, time

ROOT = pathlib.Path(__file__).resolve().parents[4]
KEM = ROOT / "spec" / "kem"
CRATE = KEM / "rust"
LOG = CRATE / "target" / "optimize"
MIN_GAIN, MAX_LOSS = 0.005, 0.02
SURFACE = {"spec/kem/CT/EmitRust.lean", "spec/kem/KemCheck/EmitRust.lean"}
GENERATED = {f"spec/kem/rust/src/gen/{f}" for f in
             ("mlkem512.rs", "mlkem768.rs", "mlkem1024.rs", "xwing.rs", "sample.rs", "mod.rs")}
TEST_DATA = "spec/kem/rust/tests/data/interpreter.txt"
# the frozen programs' cases: a candidate leaves the test data as it is (step 3)
CASES = sum(1 for l in (ROOT / TEST_DATA).read_text().splitlines() if l and not l.startswith("#"))
OPS = [(k, o) for k in ("mlkem768", "mlkem1024", "xwing") for o in ("keygen", "encaps", "decaps")]
N_LO, N_HI = 1, 11
DIFF = {"KEM_DIFF_N": "1000", "KEM_DIFF_SEED": "20261211"}

argv = sys.argv[1:]
note = argv[argv.index("--note") + 1] if "--note" in argv else ""
args = [a for i, a in enumerate(argv) if not a.startswith("--") and not (i and argv[i - 1] == "--note")]
if len(args) != 2:
    sys.exit(__doc__)
LAKE, VECTORS = args[0], str(pathlib.Path(args[1]).resolve())


def git(*a, **kw):
    return subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True, **kw)


def changed_files():
    """Paths changed against HEAD, tracked or not, relative to the repository root."""
    out = git("status", "--porcelain", "--untracked-files=all").stdout.splitlines()
    return sorted({l[3:].split(" -> ")[-1] for l in out})


steps, entry = [], {"started": time.strftime("%Y-%m-%dT%H:%M:%S"), "note": note}


def step(name, cmd, cwd, ok=lambda rc, out: rc == 0, env=None, timeout=3600):
    t = time.time()
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout,
                       env=dict(os.environ, **(env or {})))
    out = p.stdout + p.stderr
    good = bool(ok(p.returncode, out))
    steps.append({"step": name, "pass": good, "seconds": round(time.time() - t, 1),
                  **({} if good else {"tail": out[-1500:]})})
    print(f"{'ok  ' if good else 'FAIL'} {name} ({steps[-1]['seconds']} s)", flush=True)
    return good, out


def callgrind(binary, kem, op, n, tmp):
    out = os.path.join(tmp, f"cg.{kem}.{op}.{n}")
    p = subprocess.run(["valgrind", "--tool=callgrind", f"--callgrind-out-file={out}", str(binary),
                        kem, op, str(n)], capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"callgrind {kem} {op} {n}: {p.stderr[-800:]}")
    total = next(int(l.split()[1]) for l in open(out) if l.startswith(("summary:", "totals:")))
    os.unlink(out)
    return total


def score(binary):
    with tempfile.TemporaryDirectory() as tmp:
        return {f"{k} {o}": (callgrind(binary, k, o, N_HI, tmp) - callgrind(binary, k, o, N_LO, tmp))
                // (N_HI - N_LO) for k, o in OPS}


def build_score(crate, target):
    """Build the score example of `crate` into `target`. The base gets a target directory of its
    own: the copy is the same package at another path, and in a shared directory cargo can take
    one build for the other."""
    p = subprocess.run(["cargo", "build", "--release", "--example", "score"], cwd=crate,
                       capture_output=True, text=True, env=dict(os.environ, CARGO_TARGET_DIR=str(target)))
    if p.returncode != 0:
        raise RuntimeError(p.stderr[-1500:])
    return pathlib.Path(target) / "release" / "examples" / "score"


def base_score(commit):
    """The counts for HEAD's crate, from the cache or from a fresh copy of it."""
    path = LOG / f"base-{commit}.json"
    if path.exists():
        return json.loads(path.read_text())
    with tempfile.TemporaryDirectory() as tmp:
        arc = subprocess.run(["git", "archive", "--format=tar", commit, "spec/kem/rust"], cwd=ROOT,
                             capture_output=True, check=True)
        tar = pathlib.Path(tmp) / "head.tar"
        tar.write_bytes(arc.stdout)
        with tarfile.open(tar) as t:
            t.extractall(tmp, filter="data")
        counts = score(build_score(pathlib.Path(tmp) / "spec" / "kem" / "rust", LOG / "target-base"))
    path.write_text(json.dumps(counts, indent=1))
    return counts


def finish(decision, why):
    entry.update(decision=decision, why=why, steps=steps)
    if decision == "set aside":
        r = git("stash", "push", "--include-untracked", "-m", f"optimize: set aside {entry['diff_sha3_256'][:12]}")
        entry["stash"] = r.stdout.strip() or r.stderr.strip()
    LOG.mkdir(parents=True, exist_ok=True)
    with open(LOG / "log.jsonl", "a") as f:
        f.write(json.dumps(entry) + "\n")
    print(f"\n{decision}: {why}")
    sys.exit(0 if decision == "kept" else 1)


LOG.mkdir(parents=True, exist_ok=True)
head = git("rev-parse", "HEAD").stdout.strip()
files = changed_files()
diff = git("diff", "HEAD", "--binary").stdout + "".join(
    f"\n--- untracked {f}\n" + (ROOT / f).read_text(errors="replace") for f in files
    if git("ls-files", "--error-unmatch", f).returncode != 0)
entry.update(base=head, files=files, diff_sha3_256=hashlib.sha3_256(diff.encode()).hexdigest())

# 1. surface
if not files:
    print("no candidate: the tree is HEAD")
    sys.exit(2)
frozen = [f for f in files if f not in SURFACE and f not in GENERATED]
if frozen:
    steps.append({"step": "surface", "pass": False, "frozen": frozen})
    finish("set aside", "changes frozen files: " + ", ".join(frozen[:8]))
steps.append({"step": "surface", "pass": True})

# 2-4. Lean
good, _ = step("lake build", [LAKE, "build"], KEM, timeout=7200)
good = good and step("lake build emit-rust", [LAKE, "build", "emit-rust"], KEM)[0]
if not good:
    finish("set aside", "lake build fails")
good, _ = step("emit-rust", [str(KEM / ".lake/build/bin/emit-rust"), "rust"], KEM,
               ok=lambda rc, out: rc == 0 and TEST_DATA not in changed_files())
if not good:
    finish("set aside", "emit-rust fails or changes the interpreter's test data")
good, _ = step("check.py --no-records", [sys.executable, "check.py", LAKE, "--no-records"], KEM)
if not good:
    finish("set aside", "check.py fails")


# 5-6. Rust
def tests_ok(rc, out):
    passes = re.findall(r"(?:^|\.\.\. )PASS (.+)$", out, re.M)
    interp = sum(1 for p in passes if re.fullmatch(r"(ML-KEM-512|ML-KEM-768|ML-KEM-1024|X-Wing|SampleNTT) \w+", p))
    rounds = [p for p in passes if re.fullmatch(r"\w+ against libcrux\S*: 1000 rounds.*", p)]
    prepared = [p for p in passes if re.fullmatch(r"\w+ (decaps_prepared against decaps|encaps_prepared_derand against "
                                                  r"encaps_derand).*: 1000 rounds", p)]
    return rc == 0 and "FAILED" not in out and interp == CASES and len(rounds) == 4 and len(prepared) == 8 and \
        "ACVP ML-KEM-768: 80 tests" in passes and "X-Wing draft-06 Appendix C: 3 vectors" in passes


good, _ = step("cargo test --release", ["cargo", "test", "--release", "--", "--include-ignored", "--nocapture",
                                         "--test-threads=1"], CRATE, ok=tests_ok,
               env=dict(KEM_VECTORS=VECTORS, **DIFF))
if not good:
    finish("set aside", "the tests fail")
good, _ = step("memcheck build", ["cargo", "build", "--release", "--features", "memcheck", "--example", "memcheck"], CRATE)
B = str(CRATE / "target/release/examples/memcheck")
good = good and step("memcheck: no report", ["valgrind", "--error-exitcode=9", B, "all"], CRATE,
                     ok=lambda rc, out: rc == 0 and "ERROR SUMMARY: 0 errors" in out
                     and out.count("no report expected") == 4)[0]
for mode in ("control-branch", "control-index"):
    good = good and step(f"memcheck: {mode} reported", ["valgrind", "--error-exitcode=9", B, mode], CRATE,
                         ok=lambda rc, out: rc == 9)[0]
if not good:
    finish("set aside", "memcheck fails")

# 7. score
t = time.time()
try:
    base = base_score(head)
    cand = score(build_score(CRATE, CRATE / "target"))
except RuntimeError as e:
    steps.append({"step": "score", "pass": False, "tail": str(e)})
    finish("set aside", "the score could not be counted")
ratios = {k: cand[k] / base[k] for k in base}
gmean = math.exp(sum(math.log(r) for r in ratios.values()) / len(ratios))
steps.append({"step": "score", "pass": True, "seconds": round(time.time() - t, 1)})
entry.update(instructions_base=base, instructions=cand, ratio={k: round(r, 4) for k, r in ratios.items()},
             geometric_mean=round(gmean, 4))
for k in base:
    print(f"  {k:18} {base[k]:>11,} -> {cand[k]:>11,}  x{ratios[k]:.3f}")
print(f"  geometric mean x{gmean:.4f}")
worst = max(ratios, key=ratios.get)
if ratios[worst] > 1 + MAX_LOSS:
    finish("set aside", f"{worst} is slower: x{ratios[worst]:.3f}")
if gmean >= 1 - MIN_GAIN:
    finish("set aside", f"not faster enough: x{gmean:.4f}")
finish("kept", f"every check passes; x{gmean:.4f} of the base instructions")
