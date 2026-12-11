"""Run every check of the Rust crate and record the results.

Usage, from the repository root: python3 spec/kem/rust/record.py VECTORS

VECTORS is the vector root spec/kem/record.py takes (`out/` from vectors/gen_kem.sh with
liboqs 0.16.0's ML-KEM vectors, `acvp/` with NIST's ACVP-Server ML-KEM keyGen and encapDecap
sets, `xwing-draft06.json`); the record lists the SHA3-256 of each file the tests read.

It runs, each with its output kept:
- `cargo test --release` with the vector tests (the printed functions against the Lean
  interpreter, the vectors, and random rounds against libcrux with a fixed seed)
- the memcheck harness under valgrind: no report with the secrets and the receiver's key
  undefined, and a report for each of the two controls
- the tests built for wasm32-wasip1 and run in Node's WASI
- the speed comparison with libcrux

Writes bench/results/<date>-kem-ct-rust.json; exits non-zero if a check fails. Run it on a
committed tree: the record names the commit at the end of the run.
"""
import hashlib, json, os, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
CRATE = ROOT / "spec" / "kem" / "rust"
sys.path.insert(0, str(ROOT / "bench" / "data"))
from _snapshot import write_snapshot  # noqa: E402

vec = pathlib.Path(sys.argv[1]).resolve()
VEC_FILES = ["out/ML-KEM-768.json", "out/ML-KEM-1024.json", "acvp/keyGen.internalProjection.json",
             "acvp/encapDecap.internalProjection.json", "xwing-draft06.json"]
DIFF = {"KEM_DIFF_N": "1000", "KEM_DIFF_SEED": "20261211"}
env = dict(os.environ, KEM_VECTORS=str(vec), **DIFF)
commands, checks = [], []


def run(cmd, expect=0, **kw):
    p = subprocess.run(cmd, cwd=CRATE, env=env, capture_output=True, text=True, **kw)
    out = p.stdout + p.stderr
    commands.append({"command": " ".join(cmd), "returncode": p.returncode,
                     "output": [l for l in out.splitlines()
                                if re.search(r"PASS|FAIL|panicked|test result|ERROR SUMMARY|"
                                             r"Conditional jump|uninitialised|expected| us$|ROUNDS|"
                                             r"^\s+at 0x[0-9A-F]+: memcheck::main", l)]})
    return p.returncode, out


def check(name, ok, detail=""):
    checks.append({"check": name, "pass": bool(ok), **({"detail": detail} if detail else {})})
    print(("ok   " if ok else "FAIL ") + name)


def first(cmd):
    return subprocess.run(cmd, capture_output=True, text=True).stdout.strip().splitlines()[0]


versions = {"rustc": first(["rustc", "--version"]), "cargo": first(["cargo", "--version"]),
            "valgrind": first(["valgrind", "--version"]), "node": first(["node", "--version"])}
inputs = {f: hashlib.sha3_256((vec / f).read_bytes()).hexdigest() for f in VEC_FILES}
gen = {str(p.relative_to(CRATE)): hashlib.sha3_256(p.read_bytes()).hexdigest()
       for p in sorted((CRATE / "src" / "gen").glob("*.rs")) + [CRATE / "tests/data/interpreter.txt"]}

# native tests
rc, out = run(["cargo", "test", "--release", "--", "--include-ignored", "--nocapture",
               "--test-threads=1"])
# with --nocapture, libtest prints "test <name> ... " without a newline, so a test's first line
# follows it on the same line
passes = re.findall(r"(?:^|\.\.\. )PASS (.+)$", out, re.M)
check("cargo test: every test passes", rc == 0 and "FAILED" not in out)
check("interpreter agreement: 22 cases", sum(1 for p in passes if re.fullmatch(r"(ML-KEM-768|ML-KEM-1024|X-Wing|SampleNTT) \w+", p)) == 22)
for want in ["liboqs ML-KEM-768: 3 vectors", "liboqs ML-KEM-1024: 3 vectors", "ACVP ML-KEM-768: 80 tests",
             "ACVP ML-KEM-1024: 80 tests", "X-Wing draft-06 Appendix C: 3 vectors",
             "mlkem768 against libcrux-ml-kem: 1000 rounds", "mlkem1024 against libcrux-ml-kem: 1000 rounds"]:
    check(want, want in passes)
check("xwing against libcrux-kem: 1000 rounds", any(p.startswith("xwing against libcrux-kem: 1000 rounds") for p in passes))

# memcheck
rc, _ = run(["cargo", "build", "--release", "--features", "memcheck", "--example", "memcheck"])
check("memcheck harness builds", rc == 0)
B = "target/release/examples/memcheck"
rc, out = run(["valgrind", "--error-exitcode=9", B, "all"])
check("memcheck: no report with the secrets and the receiver's key undefined",
      rc == 0 and "ERROR SUMMARY: 0 errors" in out and out.count("no report expected") == 3)
for mode in ["control-branch", "control-index"]:
    rc, out = run(["valgrind", "--error-exitcode=9", B, mode])
    m = re.search(r"at 0x[0-9A-F]+: memcheck::main \(memcheck.rs:(\d+)\)", out)
    check(f"memcheck: the {mode} is reported in the harness", rc == 9 and m is not None,
          f"memcheck.rs:{m.group(1)}" if m else "")

# WebAssembly
rc, out = run(["cargo", "test", "--release", "--target", "wasm32-wasip1", "--no-run"])
check("tests build for wasm32-wasip1", rc == 0)
wasms = sorted(set(re.findall(r"\((target/wasm32-wasip1/release/deps/[\w-]+\.wasm)\)", out)))
check("three wasm test binaries", len(wasms) == 3, ", ".join(wasms))
for w in wasms:
    rc, out = run(["node", "--no-warnings", "scripts/wasi-run.mjs", w, "--include-ignored",
                   "--nocapture", "--test-threads=1"])
    check(f"wasm32-wasip1 in Node: {pathlib.Path(w).name.split('-')[0]}",
          rc == 0 and "test result: ok" in out and "FAILED" not in out)

# speed
rc, _ = run(["cargo", "build", "--release", "--example", "speed"])
rc, out = run(["target/release/examples/speed"])
speed = {m.group(1).strip(): float(m.group(2)) for m in re.finditer(r"^(.+?)\s+([\d.]+) us$", out, re.M)}
check("speed comparison ran", rc == 0 and len(speed) == 18)
cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "")

ok = all(c["pass"] for c in checks)
os.chdir(ROOT)
path = write_snapshot("kem-ct-rust", {
    "what": "spec/kem/rust: ML-KEM-768, ML-KEM-1024 and X-Wing printed as Rust from the constant-time "
            "programs (lake exe emit-rust), tested against the Lean interpreter, vectors, libcrux, "
            "under memcheck and as WebAssembly",
    "pass": ok, "checks": checks, "versions": versions, "vector_root_files_sha3_256": inputs,
    "generated_files_sha3_256": gen, "differential": DIFF, "commands": commands,
    "speed_us_median": speed, "cpu": cpu, "nproc": os.cpu_count(),
    "not_shown": ["the printer CT/EmitRust.lean and the Rust compiler are not verified",
                  "memcheck covers one input per function on one machine, and does not see "
                  "variable-time instructions such as division",
                  "the value barrier is an empty asm on x86-64 and AArch64, core::hint::black_box elsewhere "
                  "(WebAssembly among them), which Rust documents as best effort",
                  "that the programs compute ML-KEM and X-Wing is tested, not proved"],
})
print(path)
sys.exit(0 if ok else 1)
