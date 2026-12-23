"""Run every check of the Rust crate and record the results.

Usage, from the repository root: python3 spec/kem/rust/record.py VECTORS [--qemu=PATH]

VECTORS is the vector root spec/kem/record.py takes (`out/` from vectors/gen_kem.sh with
liboqs 0.16.0's ML-KEM vectors, `acvp/` with NIST's ACVP-Server ML-KEM keyGen and encapDecap
sets, `xwing-draft06.json`); the record lists the SHA3-256 of each file the tests read.

It runs, each with its output kept:
- `cargo test --release` with the vector tests (the printed functions against the Lean
  interpreter, the vectors, and random rounds against libcrux with a fixed seed), each
  decapsulation also on a prepared key and each encapsulation also on a prepared encapsulation
  key; the guard of the processor modes (`tests/modes.rs` and `src/tests.rs`); and the caller's
  rules on stored and degenerate keys (`tests/caller.rs`)
- the guard's tests on AArch64 under qemu-aarch64 (`scripts/a64_modes.py`), when `--qemu` names
  one or `qemu-aarch64` is on the PATH; otherwise the record says they did not run
- the memcheck harness under valgrind: no report with the secrets, the receiver's key and the
  prepared keys (the receiver's and the sender's) undefined, and a report for each of the two
  controls
- the same programs without value barriers (feature `plain`): a test that they give the same
  bytes as the default build, and memcheck on them, whose reports are listed with the instruction
  at each one (valgrind loads the harness at 0x108000; the script checks that each address falls
  in the function valgrind names). build.rs keeps the line numbers of src/gen, so each report
  names a line of src/gen
- the tests built for wasm32-wasip1 and run in Node's WASI
- the speed comparison with libcrux and the build without barriers

Writes bench/results/<date>-kem-ct-rust.json; exits non-zero if a check fails. Run it on a
committed tree: the record names the commit at the end of the run.
"""
import hashlib, json, os, pathlib, re, shutil, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
CRATE = ROOT / "spec" / "kem" / "rust"
sys.path.insert(0, str(ROOT / "bench" / "data"))
from _snapshot import write_snapshot  # noqa: E402

vec = pathlib.Path(sys.argv[1]).resolve()
VEC_FILES = ["out/ML-KEM-512.json", "out/ML-KEM-768.json", "out/ML-KEM-1024.json", "acvp/keyGen.internalProjection.json",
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
# one case for each line of the interpreter's test data that is not a comment
cases = sum(1 for l in (CRATE / "tests/data/interpreter.txt").read_text().splitlines() if l and not l.startswith("#"))
check(f"interpreter agreement: {cases} cases",
      sum(1 for p in passes if re.fullmatch(r"(ML-KEM-512|ML-KEM-768|ML-KEM-1024|X-Wing|SampleNTT) \w+", p)) == cases)
for want in [*(f"liboqs {s}: 3 vectors" for s in ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024")),
             *(f"liboqs {s} decaps_prepared: 3 vectors" for s in ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024")),
             *(f"liboqs {s} encaps_prepared_derand: 3 vectors" for s in ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024")),
             *(f"ACVP {s}: 80 tests" for s in ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024")),
             *(f"ACVP {s} prepare and decaps_prepared: 20 tests" for s in ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024")),
             *(f"ACVP {s} prepare_ek and encaps_prepared_derand: 35 tests" for s in ("ML-KEM-512", "ML-KEM-768", "ML-KEM-1024")),
             "X-Wing draft-06 Appendix C: 3 vectors", "X-Wing draft-06 Appendix C decaps_prepared: 3 vectors",
             "X-Wing draft-06 Appendix C encaps_prepared_derand: 3 vectors",
             *(f"{m} against libcrux-ml-kem: 1000 rounds" for m in ("mlkem512", "mlkem768", "mlkem1024")),
             *(f"{m} decaps_prepared against decaps and libcrux-ml-kem: 1000 rounds"
               for m in ("mlkem512", "mlkem768", "mlkem1024")),
             *(f"{m} encaps_prepared_derand against encaps_derand and libcrux-ml-kem: 1000 rounds"
               for m in ("mlkem512", "mlkem768", "mlkem1024")),
             "xwing decaps_prepared against decaps: 1000 rounds",
             "xwing encaps_prepared_derand against encaps_derand and libcrux-kem: 1000 rounds"]:
    check(want, want in passes)
check("xwing against libcrux-kem: 1000 rounds", any(p.startswith("xwing against libcrux-kem: 1000 rounds") for p in passes))
check("processor modes: the guard holds MXCSR at 0x1fbf and restores the caller's values",
      any(p.startswith("modes: the guard holds MXCSR") for p in passes))
check("processor modes: each call to the API takes one guard",
      any(p.startswith("modes: each of") for p in passes))
check("processor modes: every function of the four KEMs returns with the caller's MXCSR",
      sum(1 for p in passes if re.match(r"modes: \w+ keeps MXCSR: \d+ calls, [1-9]\d* checks", p)) == 4)
check("caller's rules: stored keys (tests/caller.rs)",
      sum(1 for p in passes if p.startswith("stored keys: ")) == 10)
check("caller's rules: degenerate public keys (tests/caller.rs)",
      sum(1 for p in passes if p.startswith("degenerate keys: ")) == 4)

# memcheck
rc, _ = run(["cargo", "build", "--release", "--features", "memcheck", "--example", "memcheck"])
check("memcheck harness builds", rc == 0)
B = "target/release/examples/memcheck"
rc, out = run(["valgrind", "--error-exitcode=9", B, "all"])
check("memcheck: no report with the secrets, the receiver's key and the prepared keys undefined (both sides)",
      rc == 0 and "ERROR SUMMARY: 0 errors" in out and out.count("no report expected") == 4)
for mode in ["control-branch", "control-index"]:
    rc, out = run(["valgrind", "--error-exitcode=9", B, mode])
    m = re.search(r"at 0x[0-9A-F]+: memcheck::main \(memcheck.rs:(\d+)\)", out)
    check(f"memcheck: the {mode} is reported in the harness", rc == 9 and m is not None,
          f"memcheck.rs:{m.group(1)}" if m else "")

# the same programs without value barriers
rc, out = run(["cargo", "test", "--release", "--features", "plain", "--test", "plain", "--",
               "--nocapture", "--test-threads=1"])
passes = re.findall(r"(?:^|\.\.\. )PASS (.+)$", out, re.M)
for m in ["mlkem512", "mlkem768", "mlkem1024", "xwing"]:
    want = f"{m} without barriers equals the default build: 1000 rounds"
    check(want, rc == 0 and want in passes)
rc, _ = run(["cargo", "build", "--release", "--features", "memcheck,plain", "--example", "memcheck"])
check("memcheck harness builds with the programs without barriers", rc == 0)
rc, out = run(["valgrind", "--error-limit=no", B, "plain"])
check("memcheck without barriers ran to the end",
      rc == 0 and out.count("without barriers: reports listed") == 4)
summary = re.search(r"ERROR SUMMARY: (\d+) errors from (\d+) contexts", out)
lines, contexts = out.splitlines(), []
for i, l in enumerate(lines):
    m = re.match(r"==\d+==    at 0x([0-9A-F]+): (\S+) \((\S+)\)$", l)
    if not m or i == 0:
        continue
    kind = re.sub(r"^==\d+== ", "", lines[i - 1])
    frames = []
    for f in lines[i:]:
        g = re.match(r"==\d+==    (?:at|by) 0x[0-9A-F]+: (\S+)", f)
        if not g:
            break
        frames.append(g.group(1))
    contexts.append({"kind": kind, "address": "0x" + m.group(1), "function": m.group(2),
                     "line": m.group(3),
                     "called_from": next((f for f in frames if f.startswith("kem_ct::plain::")), "")})
sites = {}
for c in contexts:
    a = int(c["address"], 16) - 0x108000
    d = subprocess.run(["objdump", "-d", "--no-show-raw-insn", f"--start-address={a}",
                        f"--stop-address={a + 16}", B], cwd=CRATE, capture_output=True, text=True).stdout
    sym = re.search(r"<([^>+]+)(?:\+0x[0-9a-f]+)?>:", d)
    ins = re.search(r"^\s+[0-9a-f]+:\s+(\S+)", d, re.M)
    mod, fn = c["function"].split("::")[-2:]
    c["instruction"] = ins.group(1) if ins else ""
    c["address_in_function"] = bool(sym and f"{len(mod)}{mod}" in sym.group(1)
                                    and f"{len(fn)}{fn}" in sym.group(1))
    f_, n_ = c["line"].split(":")
    text = (CRATE / "src" / "gen" / f_).read_text().splitlines()[int(n_) - 1].strip()
    s_ = sites.setdefault((c["function"], c["line"]), {"function": c["function"], "line": c["line"],
                                                        "src_gen_text": text[:72] + " ...",
                                                        "contexts": 0, "instructions": {}})
    s_["contexts"] += 1
    s_["instructions"][c["address"]] = c["instruction"]
check("memcheck without barriers: each report's address is in the function valgrind names",
      contexts and all(c["address_in_function"] for c in contexts))
plain_memcheck = {
    "listed, not failed": "the default build has no report; these show what the barriers prevent",
    "error_summary": summary.group(0) if summary else "", "contexts": contexts,
    "sites": [dict(v, instructions=sorted(set(v["instructions"].values()))) for v in sites.values()],
}

# WebAssembly
rc, out = run(["cargo", "test", "--release", "--target", "wasm32-wasip1", "--no-run"])
check("tests build for wasm32-wasip1", rc == 0)
wasms = sorted(set(re.findall(r"\((target/wasm32-wasip1/release/deps/[\w-]+\.wasm)\)", out)))
# one binary per file of tests/ and one for src/; tests/plain.rs is empty without the feature
want = len(list((CRATE / "tests").glob("*.rs"))) + 1
check(f"{want} wasm test binaries", len(wasms) == want, ", ".join(wasms))
for w in wasms:
    rc, out = run(["node", "--no-warnings", "scripts/wasi-run.mjs", w, "--include-ignored",
                   "--nocapture", "--test-threads=1"])
    check(f"wasm32-wasip1 in Node: {pathlib.Path(w).name.split('-')[0]}",
          rc == 0 and "test result: ok" in out and "FAILED" not in out)

# the processor modes on AArch64, under qemu
qemu = next((a.split("=", 1)[1] for a in sys.argv[2:] if a.startswith("--qemu=")), shutil.which("qemu-aarch64"))
if qemu:
    versions["qemu-aarch64"] = first([qemu, "--version"])
    rc, out = run([sys.executable, "-I", "scripts/a64_modes.py", f"--qemu={qemu}"])
    aarch64_modes = re.findall(r"^(?:PASS|FAIL) a64 modes: .+$", out, re.M)
    check("processor modes on AArch64 under qemu-aarch64: PSTATE.DIT kept where FEAT_DIT is "
          "reported, no trap where it is not", rc == 0 and len(aarch64_modes) == 11)
else:
    aarch64_modes = "not run: no qemu-aarch64 given or on the PATH"

# speed
rc, _ = run(["cargo", "build", "--release", "--features", "plain", "--example", "speed"])
rc, out = run(["target/release/examples/speed"])
speed = {m.group(1).strip(): float(m.group(2)) for m in re.finditer(r"^(.+?)\s+([\d.]+) us$", out, re.M)}
check("speed comparison ran", rc == 0 and len(speed) == 27)
# "<op>, this crate" over "<op>, no barriers": what the value barriers cost
barrier_cost = {k.removesuffix(", this crate"): round(v / speed[k.replace(", this crate", ", no barriers")], 2)
                for k, v in speed.items()
                if k.endswith(", this crate") and k.replace(", this crate", ", no barriers") in speed}
check("barrier cost for each of the nine operations", len(barrier_cost) == 9)
cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "")

ok = all(c["pass"] for c in checks)
os.chdir(ROOT)
path = write_snapshot("kem-ct-rust", {
    "what": "spec/kem/rust: ML-KEM-512, ML-KEM-768, ML-KEM-1024 and X-Wing, with decapsulation on "
            "prepared keys, printed as Rust from the constant-time "
            "programs (lake exe emit-rust), tested against the Lean interpreter, vectors, libcrux, "
            "under memcheck and as WebAssembly; and the same programs without value barriers "
            "(feature plain), compared for bytes, memcheck reports and speed",
    "pass": ok, "checks": checks, "versions": versions, "vector_root_files_sha3_256": inputs,
    "generated_files_sha3_256": gen, "differential": DIFF, "commands": commands,
    "speed_us_median": speed, "barrier_cost_ratio": barrier_cost,
    "memcheck_without_barriers": plain_memcheck, "aarch64_modes_under_qemu": aarch64_modes,
    "cpu": cpu, "nproc": os.cpu_count(),
    "not_shown": ["the printer CT/EmitRust.lean and the Rust compiler are not verified",
                  "memcheck covers one input per function on one machine, and does not see "
                  "variable-time instructions such as division",
                  "the value barrier is an empty asm on x86-64 and AArch64, core::hint::black_box elsewhere "
                  "(WebAssembly among them), which Rust documents as best effort",
                  "that the programs compute ML-KEM and X-Wing is tested, not proved",
                  "the reports without barriers are for this rustc, target and profile; another "
                  "compiler can branch elsewhere, which is why the default build keeps the barriers",
                  "instruction timing under the processor modes: the tests check that each call "
                  "sets and restores them, and qemu says nothing about timing"],
})
print(path)
sys.exit(0 if ok else 1)
