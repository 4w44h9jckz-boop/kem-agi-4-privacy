"""Run the emitted ARM64 code under qemu-aarch64 on published vectors, time it, and write a
record (PLAN 13.4).

Usage, from the repository root, on a committed tree and an otherwise idle machine:
    python3 -I spec/a64/qemu.py EMIT_OUT VECTORS [--qemu=PATH] [--iters=N] [--rust] [--dry]

EMIT_OUT is the directory `lake exe emit-a64` wrote: NAME.bin (the code) and NAME.layout.json
(the block's layout) for each program. VECTORS is spec/kem's vector root (see spec/kem/record.py):
`out/ML-KEM-768.json` and `out/ML-KEM-1024.json` from vectors/gen_kem.sh (liboqs 0.16.0),
`acvp/keyGen.internalProjection.json` and `acvp/encapDecap.internalProjection.json` (NIST
ACVP-Server, ML-KEM-keyGen-FIPS203 and ML-KEM-encapDecap-FIPS203) and `xwing-draft06.json`
(vectors/gen_xwing.py, Appendix C of draft-connolly-cfrg-xwing-kem-06).

Each program is linked with `stub.s`, assembled by llvm-mc and linked by ld.lld with no libc.
The stub reads an iteration count and the initial block from stdin; then, that many times, it
copies the block in, sets x0 to the copy and calls the function (x30 holds the return address);
then it writes the block and the start and end times (CLOCK_MONOTONIC, read just before the first
copy and just after the last call) to stdout. The function's code is the emitter's bytes, as
they are (`.incbin`). A store past an array's capacity would stop the process at `brk #1`.

For every vector, the driver lays the inputs out in the block (one byte per 64-bit word, as the
IR programs keep them), runs the program once, and compares the output arrays with the vector.
For timing, it runs each program on its first vector with N iterations (default 100), five
times, and takes the median time per call. With `--rust`, it also builds spec/kem/rust's speed
example for aarch64-unknown-linux-musl and runs it under the same qemu: both numbers are times
under emulation on this machine, comparable with each other and not with hardware.

Writes bench/results/<date>-a64-qemu.json (not with `--dry`); exits non-zero if a check fails.
"""
import hashlib, json, os, pathlib, platform, re, statistics, struct, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "bench" / "data"))
from _snapshot import write_snapshot  # noqa: E402

args = [a for a in sys.argv[1:] if not a.startswith("--")]
opts = dict(a[2:].split("=", 1) if "=" in a else (a[2:], "1") for a in sys.argv[1:] if a.startswith("--"))
EMIT, VEC = pathlib.Path(args[0]).resolve(), pathlib.Path(args[1]).resolve()
QEMU = opts.get("qemu", "qemu-aarch64")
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


# ---- building one program --------------------------------------------------------------------

work = pathlib.Path(tempfile.mkdtemp(prefix="a64-qemu-"))


def build(name):
    lay = json.loads((EMIT / f"{name}.layout.json").read_text())
    size = lay["block_bytes"]
    asm = work / f"{name}.s"
    asm.write_text(STUB.read_text()
                   .replace("@SIZE@", str(size))
                   .replace("@CODE@", str(EMIT / f"{name}.bin")))
    obj, exe = work / f"{name}.o", work / name
    tool(["llvm-mc", "-triple=aarch64-linux-gnu", "-filetype=obj", str(asm), "-o", str(obj)])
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
    r = subprocess.run([QEMU, str(exe)], input=struct.pack("<Q", iters) + init, capture_output=True)
    size = lay["block_bytes"]
    if r.returncode != 0 or len(r.stdout) != size + 32:
        return None, None, f"exit {r.returncode}, {len(r.stdout)} bytes, {r.stderr.decode()[-200:]}"
    s0, n0, s1, n1 = struct.unpack_from("<4Q", r.stdout, size)
    return r.stdout[:size], (s1 - s0) * 10**9 + (n1 - n0), None


# ---- programs and vectors --------------------------------------------------------------------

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
    check(f"{prog}: every vector gives the expected outputs under qemu-aarch64",
          not r["fail"], f"{r['pass']} of {r['pass'] + len(r['fail'])}"
          + (f"; failed: {r['fail'][:5]}" if r["fail"] else ""))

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
    print(f"{prog:<24} {timing[prog]:>10.1f} us per call under qemu", flush=True)

rust = None
if "rust" in opts:
    crate = ROOT / "spec" / "kem" / "rust"
    target = "aarch64-unknown-linux-musl"
    env = dict(os.environ, CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER="rust-lld")
    r = subprocess.run(["cargo", "build", "--release", "--example", "speed", "--target", target],
                       cwd=crate, env=env, capture_output=True, text=True)
    commands.append({"command": f"cargo build --release --example speed --target {target}",
                     "returncode": r.returncode})
    check("spec/kem/rust's speed example builds for aarch64-unknown-linux-musl", r.returncode == 0,
          None if r.returncode == 0 else r.stderr[-400:])
    if r.returncode == 0:
        exe = crate / "target" / target / "release" / "examples" / "speed"
        r = subprocess.run([QEMU, str(exe)], capture_output=True, text=True)
        commands.append({"command": f"{QEMU} {exe}", "returncode": r.returncode})
        rust = {m.group(1).strip(): float(m.group(2))
                for m in re.finditer(r"^(.*?)\s+([\d.]+) us$", r.stdout, re.M)}
        check("the speed example runs under qemu-aarch64", r.returncode == 0 and bool(rust))

ratio = {}
if rust:
    for prog, t in timing.items():
        kem, op = prog.rsplit("_", 1)
        key = f"{kem} {op}, this crate"
        if key in rust:
            ratio[prog] = round(t / rust[key], 2)

ok = all(c["pass"] for c in checks)
if "dry" in opts:
    sys.exit(0 if ok else 1)
dirty = subprocess.run(["git", "status", "--porcelain", "--", "spec/a64", "spec/kem"], cwd=ROOT,
                       capture_output=True, text=True).stdout.strip()
vec_files = sorted(p for p in [VEC / "out" / "ML-KEM-768.json", VEC / "out" / "ML-KEM-1024.json",
                               VEC / "acvp" / "keyGen.internalProjection.json",
                               VEC / "acvp" / "encapDecap.internalProjection.json",
                               VEC / "xwing-draft06.json"])
path = write_snapshot("a64-qemu", {
    "what": "the ARM64 code spec/a64 emits for ML-KEM-768, ML-KEM-1024 and X-Wing, linked with a "
            "start-up stub and run under qemu-aarch64 on liboqs 0.16.0's, NIST ACVP's and X-Wing "
            "draft-06's vectors; time per call under qemu, and the Rust crate's under the same qemu",
    "pass": ok, "checks": checks,
    "vectors_sha3_256": {str(p.relative_to(VEC)): sha3(p) for p in vec_files},
    "code_sha3_256": {p: sha3(EMIT / f"{p}.bin") for p in programs},
    "stub_sha3_256": sha3(STUB),
    "versions": {"qemu": version([QEMU, "--version"]), "llvm-mc": version(["llvm-mc", "--version"]),
                 "ld.lld": version(["ld.lld", "--version"]),
                 **({"rustc": version(["rustc", "-V"])} if rust is not None else {})},
    "machine": {"cpu": platform.processor() or platform.machine(), "nproc": os.cpu_count(),
                "load_before_timing": load},
    "vectors_per_program": {p: results[p]["pass"] + len(results[p]["fail"]) for p in programs},
    "us_per_call_under_qemu": timing, "iterations": ITERS, "repetitions": REPS,
    **({"rust_speed_us_under_qemu": rust, "emitted_over_rust": ratio} if rust is not None else {}),
    "worktree_dirty": dirty != "", "commands": commands,
    "not_shown": ["time on ARM64 hardware: qemu-user translates the code to x86-64, so these times "
                  "compare the emitted code with the Rust crate under the same emulator only",
                  "constant time: qemu says nothing about timing; that is PLAN 13.3's proof, against "
                  "the model"],
})
print(path)
sys.exit(0 if ok else 1)
