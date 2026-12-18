"""Run the emitted x86-64 code natively on published vectors, time it, and write a record
(PLAN 13.5).

Usage, from the repository root, on a committed tree and an otherwise idle x86-64 Linux machine:
    python3 -I spec/x86/native.py EMIT_OUT VECTORS [--iters=N] [--rust] [--dry]

EMIT_OUT is the directory `lake exe emit-x64` wrote: NAME.bin (the code) and NAME.layout.json
(the block's layout) for each program. VECTORS is spec/kem's vector root (see spec/kem/record.py):
`out/ML-KEM-768.json` and `out/ML-KEM-1024.json` from vectors/gen_kem.sh (liboqs 0.16.0),
`acvp/keyGen.internalProjection.json` and `acvp/encapDecap.internalProjection.json` (NIST
ACVP-Server, ML-KEM-keyGen-FIPS203 and ML-KEM-encapDecap-FIPS203) and `xwing-draft06.json`
(vectors/gen_xwing.py, Appendix C of draft-connolly-cfrg-xwing-kem-06). The vectors and their
handling are the same as spec/a64/qemu.py's.

Each program is linked with `stub.s`, assembled by llvm-mc and linked by ld.lld with no libc.
The stub reads an iteration count and the initial block from stdin; then, that many times, it
copies the block in, sets rdi to the copy and calls the function; then it writes the block and
the start and end times (CLOCK_MONOTONIC, read just before the first copy and just after the
last call) to stdout. The function's code is the emitter's bytes, as they are (`.incbin`). A
store past an array's capacity would stop the process at `ud2` (SIGILL).

For every vector, the driver lays the inputs out in the block (one byte per 64-bit word, as the
IR programs keep them), runs the program once, and compares the output arrays with the vector.
It also runs every program emit-x64 wrote NAME.init.bin and NAME.expect.bin for (the tests, the
Keccak programs, the negative controls and every KEM family's programs, on emit-x64's inputs)
once from NAME.init.bin and compares the variables and arrays with NAME.expect.bin, the
interpreter's final state; and checks that the store past a capacity in test_trap ends at `ud2`.
For timing, it runs each program on its first vector with N iterations (default 100), five
times, and takes the median time per call. With `--rust`, it also builds spec/kem/rust's speed
example for this machine and runs it (in $CARGO_TARGET_DIR if set): both are native times on
the same machine.

Writes bench/results/<date>-x64-native.json (not with `--dry`); exits non-zero if a check fails.
"""
import atexit, hashlib, json, os, pathlib, platform, re, shutil, signal, statistics, struct, subprocess, sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "bench" / "data"))
from _snapshot import write_snapshot  # noqa: E402

args = [a for a in sys.argv[1:] if not a.startswith("--")]
opts = dict(a[2:].split("=", 1) if "=" in a else (a[2:], "1") for a in sys.argv[1:] if a.startswith("--"))
EMIT, VEC = pathlib.Path(args[0]).resolve(), pathlib.Path(args[1]).resolve()
ITERS = int(opts.get("iters", "100"))
REPS = 5
STUB = pathlib.Path(__file__).resolve().parent / "stub.s"

checks, commands = [], []


def check(name, ok, detail=None):
    checks.append({"check": name, "pass": bool(ok), **({"detail": detail} if detail else {})})
    print(("PASS " if ok else "FAIL ") + name + (f" ({detail})" if detail else ""), flush=True)


def sha3(p):
    return hashlib.sha3_256(pathlib.Path(p).read_bytes()).hexdigest()


def tool(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True)
    commands.append({"command": " ".join(map(str, cmd)), "returncode": r.returncode})
    if r.returncode != 0:
        sys.exit(f"{cmd[0]} failed:\n{r.stdout}{r.stderr}")
    return r.stdout


def version(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True)
    return (r.stdout or r.stderr).splitlines()[0].strip()


if platform.machine() not in ("x86_64", "AMD64"):
    sys.exit(f"native.py runs the code natively and needs an x86-64 machine, not {platform.machine()}")

# ---- building one program --------------------------------------------------------------------

work = pathlib.Path(tempfile.mkdtemp(prefix="x64-native-"))
atexit.register(shutil.rmtree, work, True)


def build(name):
    lay = json.loads((EMIT / f"{name}.layout.json").read_text())
    size = lay["block_bytes"]
    asm = work / f"{name}.s"
    asm.write_text(STUB.read_text()
                   .replace("@SIZE@", str(size))
                   .replace("@CODE@", str(EMIT / f"{name}.bin")))
    obj, exe = work / f"{name}.o", work / name
    tool(["llvm-mc", "-triple=x86_64-linux-gnu", "-filetype=obj", str(asm), "-o", str(obj)])
    tool(["ld.lld", "-static", "-e", "_start", str(obj), "-o", str(exe)])
    return lay, exe


def block(lay, arrays):
    b = bytearray(lay["block_bytes"])
    names = {a["name"]: a for a in lay["arrays"]}
    for n, data in arrays.items():
        a = names[n]
        assert len(data) <= a["cap"], (n, len(data), a["cap"])
        for j, x in enumerate(data):
            struct.pack_into("<Q", b, a["offset"] + 8 * j, x)
    return bytes(b)


def read(lay, blk, name, n):
    a = next(a for a in lay["arrays"] if a["name"] == name)
    ws = struct.unpack_from(f"<{n}Q", blk, a["offset"])
    if any(w > 255 for w in ws):
        return None
    return bytes(ws)


def run(exe, lay, init, iters=1):
    r = subprocess.run([str(exe)], input=struct.pack("<Q", iters) + init, capture_output=True)
    size = lay["block_bytes"]
    if r.returncode != 0 or len(r.stdout) != size + 32:
        return None, None, f"exit {r.returncode}, {len(r.stdout)} bytes, {r.stderr.decode()[-200:]}"
    s0, n0, s1, n1 = struct.unpack_from("<4Q", r.stdout, size)
    return r.stdout[:size], (s1 - s0) * 10**9 + (n1 - n0), None


# ---- programs and vectors (as in spec/a64/qemu.py) ---------------------------------------------

def h(s):
    return bytes.fromhex(s)


def mlkem_cases(name, k):
    """(program, inputs, expected outputs, label) for one ML-KEM parameter set."""
    pname = {3: "ML-KEM-768", 4: "ML-KEM-1024"}[k]
    ek_len, dk_len, ct_len = 384 * k + 32, 768 * k + 96, {3: 1088, 4: 1568}[k]
    cases = []

    def keygen(d, z, ek, dk, label):
        cases.append((f"{name}_keygen", {"d": d, "z": z}, {"ek": ek, "dk": dk}, label))

    def encaps(ek, m, ct, ss, label):
        cases.append((f"{name}_encaps", {"ek": ek, "m": m}, {"ct": ct, "ss": ss}, label))

    def decaps(dk, ct, ss, label):
        cases.append((f"{name}_decaps", {"dk": dk, "ek": dk[384 * k:768 * k + 32], "ct": ct},
                      {"ss": ss}, label))

    lo = json.loads((VEC / "out" / f"{pname}.json").read_text())
    for i, v in enumerate(lo["vectors"]):
        r = h(v["keygen_rand"][0])
        keygen(r[:32], r[32:], h(v["pk"]), h(v["sk"]), f"liboqs {i}")
        encaps(h(v["pk"]), h(v["encaps_rand"][0]), h(v["ct"]), h(v["ss"]), f"liboqs {i}")
        decaps(h(v["sk"]), h(v["ct"]), h(v["ss"]), f"liboqs {i}")
        decaps(h(v["sk"]), h(v["ct_bad"]), h(v["ss_bad"]), f"liboqs {i}, changed ciphertext")
    kg = json.loads((VEC / "acvp" / "keyGen.internalProjection.json").read_text())
    for g in kg["testGroups"]:
        if g["parameterSet"] != pname:
            continue
        for t in g["tests"]:
            keygen(h(t["d"]), h(t["z"]), h(t["ek"]), h(t["dk"]), f"ACVP tcId {t['tcId']}")
    ed = json.loads((VEC / "acvp" / "encapDecap.internalProjection.json").read_text())
    for g in ed["testGroups"]:
        if g["parameterSet"] != pname:
            continue
        for t in g["tests"]:
            if g["function"] == "encapsulation":
                encaps(h(t["ek"]), h(t["m"]), h(t["c"]), h(t["k"]), f"ACVP tcId {t['tcId']}")
            elif g["function"] == "decapsulation":
                decaps(h(t["dk"]), h(t["c"]), h(t["k"]), f"ACVP tcId {t['tcId']}")
    for c in cases:
        for n, want in c[2].items():
            assert len(want) == {"ek": ek_len, "dk": dk_len, "ct": ct_len, "ss": 32}[n]
    return cases


def xwing_cases():
    cases = []
    for i, v in enumerate(json.loads((VEC / "xwing-draft06.json").read_text())["vectors"]):
        cases.append(("xwing_keygen", {"sk": h(v["sk"])}, {"pk": h(v["pk"])}, f"draft-06 {i}"))
        cases.append(("xwing_encaps", {"pk": h(v["pk"]), "eseed": h(v["eseed"])},
                      {"ct": h(v["ct"]), "ss": h(v["ss"])}, f"draft-06 {i}"))
        cases.append(("xwing_decaps", {"sk": h(v["sk"]), "ct": h(v["ct"])}, {"ss": h(v["ss"])},
                      f"draft-06 {i}"))
    return cases


cases = mlkem_cases("mlkem768", 3) + mlkem_cases("mlkem1024", 4) + xwing_cases()
programs = sorted({c[0] for c in cases})
built = {p: build(p) for p in programs}

results = {}
for prog, ins, outs, label in cases:
    lay, exe = built[prog]
    blk, _, err = run(exe, lay, block(lay, {n: list(b) for n, b in ins.items()}))
    good = err is None and all(read(lay, blk, n, len(want)) == want for n, want in outs.items())
    r = results.setdefault(prog, {"pass": 0, "fail": []})
    if good:
        r["pass"] += 1
    else:
        r["fail"].append(label + (f": {err}" if err else ""))
for prog in programs:
    r = results[prog]
    check(f"{prog}: every vector gives the expected outputs natively",
          not r["fail"], f"{r['pass']} of {r['pass'] + len(r['fail'])}"
          + (f"; failed: {r['fail'][:5]}" if r["fail"] else ""))

# ---- every emitted program against the interpreter ------------------------------------------

def run_blocks(name):
    """Run NAME once from NAME.init.bin; compare the variables and arrays with NAME.expect.bin."""
    lay, exe = built[name] if name in built else build(name)
    init = (EMIT / f"{name}.init.bin").read_bytes()
    blk, _, err = run(exe, lay, init)
    if err:
        return err
    want = (EMIT / f"{name}.expect.bin").read_bytes()
    spans = [(0, 8 * lay["hidden"]), (8 * lay["slots"], lay["block_bytes"])]
    bad = next((i for lo, hi in spans for i in range(lo, hi, 8) if blk[i:i + 8] != want[i:i + 8]), None)
    return None if bad is None else f"word at byte {bad} differs"


others = sorted(p.name[:-len(".expect.bin")] for p in EMIT.glob("*.expect.bin"))
same, differ = [], {}
for name in others:
    err = run_blocks(name)
    if err:
        differ[name] = err
    else:
        same.append(name)
check("every program emit-x64 ran under the interpreter ends natively with the interpreter's "
      "variables and arrays", others and not differ,
      f"{len(same)} of {len(others)}" + (f"; different: {differ}" if differ else ""))
if (EMIT / "test_trap.init.bin").exists():
    lay, exe = build("test_trap")
    r = subprocess.run([str(exe)], input=struct.pack("<Q", 1) + (EMIT / "test_trap.init.bin").read_bytes(),
                       capture_output=True)
    check("a store past an array's capacity stops the process at ud2 (SIGILL)",
          r.returncode == -signal.SIGILL, f"exit {r.returncode}")

# ---- timing ----------------------------------------------------------------------------------

load = os.getloadavg()
timing = {}
for prog in programs:
    lay, exe = built[prog]
    ins = next(c[1] for c in cases if c[0] == prog)
    init = block(lay, {n: list(b) for n, b in ins.items()})
    per = []
    for _ in range(REPS):
        _, ns, err = run(exe, lay, init, ITERS)
        if err:
            sys.exit(f"{prog}: {err}")
        per.append(ns / ITERS / 1000)
    timing[prog] = round(statistics.median(per), 1)
    print(f"{prog:<24} {timing[prog]:>10.1f} us per call", flush=True)

rust = None
if "rust" in opts:
    crate = ROOT / "spec" / "kem" / "rust"
    r = subprocess.run(["cargo", "build", "--release", "--example", "speed"],
                       cwd=crate, capture_output=True, text=True)
    commands.append({"command": "cargo build --release --example speed", "returncode": r.returncode})
    check("spec/kem/rust's speed example builds for this machine", r.returncode == 0,
          None if r.returncode == 0 else r.stderr[-400:])
    if r.returncode == 0:
        target = pathlib.Path(os.environ.get("CARGO_TARGET_DIR", crate / "target"))
        exe = (crate / target) / "release" / "examples" / "speed"
        r = subprocess.run([str(exe)], capture_output=True, text=True)
        commands.append({"command": str(exe), "returncode": r.returncode})
        rust = {m.group(1).strip(): float(m.group(2))
                for m in re.finditer(r"^(.*?)\s+([\d.]+) us$", r.stdout, re.M)}
        check("the speed example runs", r.returncode == 0 and bool(rust))

ratio = {}
if rust:
    for prog, t in timing.items():
        kem, op = prog.rsplit("_", 1)
        key = f"{kem} {op}, this crate"
        if key in rust:
            ratio[prog] = round(t / rust[key], 2)
    print(f"{'program':<24} {'emitted':>10} {'rust':>10} {'ratio':>7}")
    for prog, t in timing.items():
        kem, op = prog.rsplit("_", 1)
        rt = rust.get(f"{kem} {op}, this crate")
        print(f"{prog:<24} {t:>10.1f} {rt if rt is not None else '-':>10} {ratio.get(prog, '-'):>7}")

ok = all(c["pass"] for c in checks)
if "dry" in opts:
    sys.exit(0 if ok else 1)
dirty = subprocess.run(["git", "status", "--porcelain", "--", "spec/x86", "spec/kem"], cwd=ROOT,
                       capture_output=True, text=True).stdout.strip()
vec_files = sorted(p for p in [VEC / "out" / "ML-KEM-768.json", VEC / "out" / "ML-KEM-1024.json",
                               VEC / "acvp" / "keyGen.internalProjection.json",
                               VEC / "acvp" / "encapDecap.internalProjection.json",
                               VEC / "xwing-draft06.json"])
cpu = next((l.split(":", 1)[1].strip() for l in pathlib.Path("/proc/cpuinfo").read_text().splitlines()
            if l.startswith("model name")), platform.processor() or platform.machine())
path = write_snapshot("x64-native", {
    "what": "the x86-64 code spec/x86 emits for ML-KEM-768, ML-KEM-1024 and X-Wing, linked with a "
            "start-up stub and run natively on liboqs 0.16.0's, NIST ACVP's and X-Wing draft-06's "
            "vectors; time per call, and the Rust crate's on the same machine",
    "pass": ok, "checks": checks,
    "vectors_sha3_256": {str(p.relative_to(VEC)): sha3(p) for p in vec_files},
    "code_sha3_256": {p: sha3(EMIT / f"{p}.bin") for p in programs},
    "stub_sha3_256": sha3(STUB),
    "versions": {"llvm-mc": version(["llvm-mc", "--version"]),
                 "ld.lld": version(["ld.lld", "--version"]),
                 **({"rustc": version(["rustc", "-V"])} if rust is not None else {})},
    "machine": {"cpu": cpu, "nproc": os.cpu_count(), "load_before_timing": load},
    "vectors_per_program": {p: results[p]["pass"] + len(results[p]["fail"]) for p in programs},
    "programs_against_interpreter": {"same": same, "different": differ},
    "us_per_call": timing, "iterations": ITERS, "repetitions": REPS,
    **({"rust_speed_us": rust, "emitted_over_rust": ratio} if rust is not None else {}),
    "worktree_dirty": dirty != "", "commands": commands,
    "not_shown": ["constant time: a native run says nothing about timing leaks; the emitted code "
                  "keeps to Intel's DOIT list on secret data, which is an assumption about the core "
                  "(and needs DOITM set on cores that have it), not something measured here",
                  "the emitted code is not tuned: every variable lives in the block, and each "
                  "expression is evaluated from memory"],
})
print(path)
sys.exit(0 if ok else 1)
