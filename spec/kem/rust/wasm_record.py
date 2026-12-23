"""The crate as WebAssembly: random rounds against libcrux and time per operation, in Node's WASI
and natively on the same machine.

Usage, from the repository root: python3 spec/kem/rust/wasm_record.py

`record.py` already builds the tests for wasm32-wasip1 and runs them in Node (vectors, the Lean
interpreter's outputs, and 1,000 random rounds per suite against libcrux). This script adds:
- the differential test with 10,000 random rounds per suite, built for wasm32-wasip1 and run in
  Node, and built natively, with the same seed; both must pass, print the lines in EXPECTED
  (each ML-KEM set and X-Wing against libcrux, and on a prepared key; X-Wing's combiner with
  libcrux's ML-KEM-768 secret), and print the same lines
- the speed example (`examples/speed.rs`, with the build without barriers) built for
  wasm32-wasip1 and natively, run one after the other on this machine, and the ratio of the two
  medians for each operation

Run it on a committed tree and an otherwise idle machine: the record names the commit at the end
of the run, and the timings are medians of one run each. Writes bench/results/<date>-kem-ct-wasm.json;
exits non-zero if a check fails.
"""
import hashlib, json, os, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
CRATE = ROOT / "spec" / "kem" / "rust"
sys.path.insert(0, str(ROOT / "bench" / "data"))
from _snapshot import write_snapshot  # noqa: E402

DIFF = {"KEM_DIFF_N": "10000", "KEM_DIFF_SEED": "20261217"}
MLKEM = ("mlkem512", "mlkem768", "mlkem1024")
EXPECTED = ([f"PASS {k} against libcrux-ml-kem: 10000 rounds" for k in MLKEM]
            + [f"PASS {k} decaps_prepared against decaps and libcrux-ml-kem: 10000 rounds" for k in MLKEM]
            + [f"PASS {k} encaps_prepared_derand against encaps_derand and libcrux-ml-kem: 10000 rounds"
               for k in MLKEM]
            + ["PASS xwing against libcrux-kem: 10000 rounds", "PASS xwing decaps_prepared against decaps: 10000 rounds",
               "PASS xwing encaps_prepared_derand against encaps_derand and libcrux-kem: 10000 rounds",
               "PASS xwing combine_prepared, with libcrux-ml-kem's ML-KEM-768 secret, against decaps_prepared: "
               "10000 rounds"])


def all_expected(lines):
    """Each EXPECTED line printed once (X-Wing's first line adds a count), and nothing else."""
    return len(lines) == len(EXPECTED) and all(
        sum(1 for l in lines if l == e or l.startswith(e + " (")) == 1 for e in EXPECTED)
env = dict(os.environ, **DIFF)
commands, checks = [], []


def run(cmd, keep=r"PASS|FAIL|panicked|test result| us$"):
    p = subprocess.run(cmd, cwd=CRATE, env=env, capture_output=True, text=True)
    out = p.stdout + p.stderr
    commands.append({"command": " ".join(cmd), "returncode": p.returncode,
                     "output": [l for l in out.splitlines() if re.search(keep, l)]})
    return p.returncode, out


def check(name, ok, detail=None):
    checks.append({"check": name, "pass": bool(ok), **({"detail": detail} if detail else {})})


def version(cmd):
    return subprocess.run(cmd, capture_output=True, text=True).stdout.strip()


versions = {"rustc": version(["rustc", "-V"]), "cargo": version(["cargo", "-V"]),
            "node": version(["node", "--version"])}
files = sorted([p for p in (CRATE / "src").rglob("*.rs")] +
               [CRATE / f for f in ["Cargo.toml", "Cargo.lock", "build.rs", "examples/speed.rs",
                                    "tests/differential.rs", "scripts/wasi-run.mjs"]])
inputs = {str(p.relative_to(ROOT)): hashlib.sha3_256(p.read_bytes()).hexdigest() for p in files}

# random rounds against libcrux, WebAssembly and native
rc, out = run(["cargo", "test", "--release", "--target", "wasm32-wasip1", "--test", "differential", "--no-run"])
wasm = re.findall(r"\((target/wasm32-wasip1/release/deps/differential-[\w]+\.wasm)\)", out)
check("differential test builds for wasm32-wasip1", rc == 0 and len(wasm) == 1)
pass_lines = {}
if wasm:
    rc, out = run(["node", "--no-warnings", "scripts/wasi-run.mjs", wasm[0], "--include-ignored",
                   "--nocapture", "--test-threads=1"])
    pass_lines["wasm32-wasip1"] = sorted(l for l in out.splitlines() if l.startswith("PASS"))
    check("10,000 rounds per suite in Node's WASI", rc == 0 and "test result: ok" in out
          and all_expected(pass_lines["wasm32-wasip1"]))
rc, out = run(["cargo", "test", "--release", "--test", "differential", "--", "--include-ignored",
               "--nocapture", "--test-threads=1"])
pass_lines["x86_64"] = sorted(l for l in out.splitlines() if l.startswith("PASS"))
check("10,000 rounds per suite natively", rc == 0 and "test result: ok" in out
      and all_expected(pass_lines["x86_64"]))
check("the two print the same lines", pass_lines.get("wasm32-wasip1") == pass_lines["x86_64"])

# time per operation
speed = {}
for target, build, exe in [
        ("x86_64", ["cargo", "build", "--release", "--features", "plain", "--example", "speed"],
         ["target/release/examples/speed"]),
        ("wasm32-wasip1", ["cargo", "build", "--release", "--features", "plain", "--example", "speed",
                           "--target", "wasm32-wasip1"],
         ["node", "--no-warnings", "scripts/wasi-run.mjs", "target/wasm32-wasip1/release/examples/speed.wasm"])]:
    rc, _ = run(build)
    check(f"speed example builds for {target}", rc == 0)
    rc, out = run(exe)
    speed[target] = {m.group(1).strip(): float(m.group(2))
                     for m in re.finditer(r"^(.+?)\s+([\d.]+) us$", out, re.M)}
    check(f"speed example ran for {target}", rc == 0 and len(speed[target]) == 27)
ratio = {k: round(v / speed["x86_64"][k], 2) for k, v in speed.get("wasm32-wasip1", {}).items()
         if speed["x86_64"].get(k)}
check("ratio for each of the 27 lines", len(ratio) == 27)
cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "")

os.chdir(ROOT)
dirty = subprocess.run(["git", "status", "--porcelain", "--untracked-files=no"],
                       capture_output=True, text=True).stdout.strip()
check("tracked files unchanged during the run", dirty == "", dirty or None)
ok = all(c["pass"] for c in checks)
path = write_snapshot("kem-ct-wasm", {
    "what": "spec/kem/rust as WebAssembly (wasm32-wasip1 in Node's WASI): 10,000 random rounds per "
            "suite against libcrux, each decapsulation also on a prepared key, WebAssembly and "
            "native with the same seed, and time per "
            "operation in both, for this crate, the same programs without value barriers, and libcrux",
    "pass": ok, "checks": checks, "versions": versions, "inputs_sha3_256": inputs,
    "differential": DIFF, "differential_pass_lines": pass_lines,
    "speed_us_median": speed, "wasm_over_native": ratio, "cpu": cpu, "nproc": os.cpu_count(),
    "worktree_dirty": dirty != "", "commands": commands,
    "not_shown": ["constant time on WebAssembly: the value barrier there is core::hint::black_box, "
                  "which Rust documents as best effort, and the engine compiles the code again",
                  "engines other than Node's (V8) and other WASI runtimes",
                  "a browser build (wasm32-unknown-unknown with JavaScript bindings)",
                  "that the printer and the Rust compiler keep the programs' meaning; the tests show "
                  "agreement on these inputs only"],
})
print(path)
sys.exit(0 if ok else 1)
