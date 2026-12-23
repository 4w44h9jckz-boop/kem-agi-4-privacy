"""Run the emitted WebAssembly in Node's V8 on published vectors and against the interpreter,
time it, and write a record (PLAN 14.2).

Usage, from the repository root, on a committed tree and an otherwise idle machine:
    python3 -I spec/wasm/v8.py EMIT_OUT VECTORS [--node=PATH] [--iters=N] [--warmup=N] [--dry]
        [--locals]

EMIT_OUT is the directory `emit-wasm` wrote: NAME.wasm, NAME.layout.json, NAME.init.bin and
NAME.expect.bin for each program; with `--locals`, the directory `emit-wasm --locals` wrote
(the second emitter's modules, PLAN 14.8), which only changes the record's name and text.
VECTORS is spec/kem's vector root (see spec/kem/record.py):
`out/ML-KEM-512.json`, `out/ML-KEM-768.json` and `out/ML-KEM-1024.json` from vectors/gen_kem.sh
(liboqs 0.16.0), `acvp/keyGen.internalProjection.json` and
`acvp/encapDecap.internalProjection.json` (NIST ACVP-Server, ML-KEM-keyGen-FIPS203 and
ML-KEM-encapDecap-FIPS203) and `xwing-draft06.json` (vectors/gen_xwing.py, Appendix C of
draft-connolly-cfrg-xwing-kem-06). The vectors and their handling are the same as
spec/x86/native.py's and spec/a64/qemu.py's (which have no ML-KEM-512).

Each module runs under `run.mjs` in Node (`--node`, default `node`), which instantiates it,
copies a block into its memory and calls `run(base)` (see run.mjs for the protocol, which is
spec/x86/stub.s's). The checks:

- every vector gives the expected outputs: the driver lays the inputs out in the block (one
  byte per 64-bit word, as the IR programs keep them), runs the module once, and compares the
  output arrays with the vector; one Node process per program runs all of its vectors;
- every program emit-wasm wrote NAME.expect.bin for (the tests, the Keccak programs, the
  negative controls and every KEM family's programs, on emit-wasm's inputs) ends, from
  NAME.init.bin, with NAME.expect.bin's variables and arrays (the interpreter's final state;
  hidden slots are not compared), with the block at address 0 and again at address 65,544,
  past the first page, so the code addresses the block from `base` only;
- the store past a capacity in test_trap traps at `unreachable` (`RuntimeError: unreachable`);
- every decapsulation vector of ML-KEM and X-Wing gives its shared secret through the prepared key
  (PLAN 16.5): NAME_prepare runs on the key (the encapsulation key inside dk for ML-KEM, the seed
  for X-Wing), and NAME_decaps_prepared runs on a block that holds the vector's other inputs and,
  in each array the preparation leaves (`preparedArrs`: `MEA` for ML-KEM, `WekM`, `WdkM`, `WskX`,
  `WpkXs` and `MdEA` for X-Wing), the words of the preparation's block after its run over the
  array's whole capacity, which is the same in the two layouts; this is the block the theorems
  `decapsPair_wasm_total` of WasmProof/Prepared.lean take.

For timing, it runs each vector program (the prepared pairs too) on its first vector, five times,
each time in a new
Node process that first runs `--warmup` iterations (default 10, so that V8 has tiered the
function up) and then N timed iterations (`--iters`, default 100), and takes the median time per
call of the five.

Writes bench/results/<date>-wasm-v8.json (not with `--dry`), and only when spec/wasm and
spec/kem have no uncommitted changes; exits non-zero if a check fails.
"""
import hashlib, json, os, pathlib, platform, statistics, struct, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
HERE = pathlib.Path(__file__).resolve().parent
RUN = HERE / "run.mjs"

args = [a for a in sys.argv[1:] if not a.startswith("--")]
opts = dict(a[2:].split("=", 1) if "=" in a else (a[2:], "1") for a in sys.argv[1:] if a.startswith("--"))
if len(args) != 2:
    sys.exit(__doc__)
EMIT, VEC = pathlib.Path(args[0]).resolve(), pathlib.Path(args[1]).resolve()
NODE = opts.get("node", "node")
ITERS = int(opts.get("iters", "100"))
WARMUP = int(opts.get("warmup", "10"))
REPS = 5
OTHER_BASE = 65536 + 8
DRY = "dry" in opts
LOCALS = "locals" in opts

if not DRY:
    dirty = subprocess.run(["git", "status", "--porcelain", "--", "spec/wasm", "spec/kem"], cwd=ROOT,
                           capture_output=True, text=True).stdout.strip()
    if dirty:
        sys.exit("spec/wasm or spec/kem has uncommitted changes; commit them, or run with --dry")

checks, commands = [], []


def check(name, ok, detail=None):
    checks.append({"check": name, "pass": bool(ok), **({"detail": detail} if detail else {})})
    print(("PASS " if ok else "FAIL ") + name + (f" ({detail})" if detail else ""), flush=True)


def sha3(p):
    return hashlib.sha3_256(pathlib.Path(p).read_bytes()).hexdigest()


r = subprocess.run([NODE, "--version"], capture_output=True, text=True)
if r.returncode != 0:
    sys.exit(f"{NODE} --version failed: {r.stderr}")
node_version = r.stdout.strip()

# ---- running one module ------------------------------------------------------------------------

layouts = {}


def layout(name):
    if name not in layouts:
        layouts[name] = json.loads((EMIT / f"{name}.layout.json").read_text())
    return layouts[name]


def run(name, records, base=0):
    """Run NAME on [(iterations, block)]; returns ([(block, ns)], None) or (None, error)."""
    lay = layout(name)
    size = lay["block_bytes"]
    stdin = b"".join(struct.pack("<Q", n) + blk for n, blk in records)
    cmd = [NODE, str(RUN), str(EMIT / f"{name}.wasm"), str(size), str(base)]
    r = subprocess.run(cmd, input=stdin, capture_output=True)
    commands.append({"command": " ".join(cmd[:1] + [RUN.name, f"{name}.wasm"] + cmd[3:]),
                     "returncode": r.returncode})
    if r.returncode != 0 or len(r.stdout) != len(records) * (size + 32):
        return None, f"exit {r.returncode}, {len(r.stdout)} bytes, {r.stderr.decode()[-300:].strip()}"
    outs = []
    for k in range(len(records)):
        o = k * (size + 32)
        s0, n0, s1, n1 = struct.unpack_from("<4Q", r.stdout, o + size)
        outs.append((r.stdout[o:o + size], (s1 - s0) * 10**9 + (n1 - n0)))
    return outs, None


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


# ---- programs and vectors (as in spec/x86/native.py) -------------------------------------------

def h(s):
    return bytes.fromhex(s)


def mlkem_cases(name, k):
    """(program, inputs, expected outputs, label) for one ML-KEM parameter set."""
    pname = {2: "ML-KEM-512", 3: "ML-KEM-768", 4: "ML-KEM-1024"}[k]
    ek_len, dk_len, ct_len = 384 * k + 32, 768 * k + 96, {2: 768, 3: 1088, 4: 1568}[k]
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


cases = mlkem_cases("mlkem1024", 4) + mlkem_cases("mlkem768", 3) + mlkem_cases("mlkem512", 2) + xwing_cases()
programs = list(dict.fromkeys(c[0] for c in cases))

results = {}
for prog in programs:
    lay = layout(prog)
    mine = [c for c in cases if c[0] == prog]
    outs, err = run(prog, [(1, block(lay, {n: list(b) for n, b in c[1].items()})) for c in mine])
    good, bad = 0, []
    for k, (_, _, want, label) in enumerate(mine):
        if err is None and all(read(lay, outs[k][0], n, len(w)) == w for n, w in want.items()):
            good += 1
        else:
            bad.append(label + (f": {err}" if err else ""))
    results[prog] = {"pass": good, "fail": bad}
    check(f"{prog}: every vector gives the expected outputs in V8",
          not bad, f"{good} of {len(mine)}" + (f"; failed: {bad[:5]}" if bad else ""))

# ---- the prepared key (PLAN 16.5) ---------------------------------------------------------------

PREPARED = [("mlkem1024", ["MEA"]), ("mlkem768", ["MEA"]), ("mlkem512", ["MEA"]),
            ("xwing", ["WekM", "WdkM", "WskX", "WpkXs", "MdEA"])]


def cap(lay, name):
    return next(a["cap"] for a in lay["arrays"] if a["name"] == name)


def words(lay, blk, name):
    """All the words of array NAME in BLK, over its whole capacity."""
    a = next(a for a in lay["arrays"] if a["name"] == name)
    return list(struct.unpack_from(f"<{a['cap']}Q", blk, a["offset"]))


prepared_init, prepared_programs = {}, []
for fam, keep in PREPARED:
    prep, dec = f"{fam}_prepare", f"{fam}_decaps_prepared"
    mine = [c for c in cases if c[0] == f"{fam}_decaps"]
    if not ((EMIT / f"{prep}.wasm").exists() and (EMIT / f"{dec}.wasm").exists()):
        check(f"{prep}.wasm and {dec}.wasm were emitted", False)
        continue
    lp, ld = layout(prep), layout(dec)
    if any(cap(lp, a) != cap(ld, a) for a in keep):
        check(f"{fam}: each prepared array has the same capacity in both layouts", False,
              {a: [cap(lp, a), cap(ld, a)] for a in keep})
        continue
    key = "sk" if fam == "xwing" else "ek"
    pin = [block(lp, {key: list(c[1][key])}) for c in mine]
    outs, err = run(prep, [(1, b) for b in pin])
    results[prep] = {"pass": 0 if err else len(mine), "fail": [err] if err else []}
    check(f"{prep}: returns in V8 on every decapsulation vector's key", err is None,
          err or f"{len(mine)} of {len(mine)}")
    if err:
        continue
    din = []
    for k, c in enumerate(mine):
        ins = {n: list(b) for n, b in c[1].items() if n != "sk"}
        ins.update({a: words(lp, outs[k][0], a) for a in keep})
        din.append(block(ld, ins))
    outs, err = run(dec, [(1, b) for b in din])
    good, bad = 0, []
    for k, (_, _, want, label) in enumerate(mine):
        if err is None and read(ld, outs[k][0], "ss", 32) == want["ss"]:
            good += 1
        else:
            bad.append(label + (f": {err}" if err else ""))
    results[dec] = {"pass": good, "fail": bad}
    check(f"{dec}: every decapsulation vector gives its shared secret in V8 from {prep}'s arrays",
          not bad, f"{good} of {len(mine)}" + (f"; failed: {bad[:5]}" if bad else ""))
    prepared_init[prep], prepared_init[dec] = pin[0], din[0]
    prepared_programs += [prep, dec]

# ---- every emitted program against the interpreter --------------------------------------------

def against_interpreter(name, base):
    """Run NAME once from NAME.init.bin; compare the variables and arrays with NAME.expect.bin."""
    lay = layout(name)
    outs, err = run(name, [(1, (EMIT / f"{name}.init.bin").read_bytes())], base)
    if err:
        return err
    blk = outs[0][0]
    want = (EMIT / f"{name}.expect.bin").read_bytes()
    if len(want) != lay["block_bytes"]:
        return f"expected block of {len(want)} bytes, layout says {lay['block_bytes']}"
    spans = [(0, 8 * lay["hidden"]), (8 * lay["slots"], lay["block_bytes"])]
    bad = next((i for lo, hi in spans for i in range(lo, hi, 8) if blk[i:i + 8] != want[i:i + 8]), None)
    return None if bad is None else f"word at byte {bad} differs"


others = sorted(p.name[:-len(".expect.bin")] for p in EMIT.glob("*.expect.bin"))
for base in (0, OTHER_BASE):
    same, differ = [], {}
    for name in others:
        err = against_interpreter(name, base)
        if err:
            differ[name] = err
        else:
            same.append(name)
    check(f"every program emit-wasm ran under the interpreter ends in V8 with the interpreter's "
          f"variables and arrays, block at {base}", others and not differ,
          f"{len(same)} of {len(others)}" + (f"; different: {differ}" if differ else ""))
if (EMIT / "test_trap.wasm").exists():
    lay = layout("test_trap")
    outs, err = run("test_trap", [(1, (EMIT / "test_trap.init.bin").read_bytes())])
    check("a store past an array's capacity traps at unreachable in V8",
          outs is None and "exit 3" in err and "RuntimeError: unreachable" in err, err)
else:
    check("test_trap.wasm was emitted", False)

# ---- timing ------------------------------------------------------------------------------------

load = os.getloadavg()
timing = {}
for prog in programs + prepared_programs:
    if prog in prepared_init:
        init = prepared_init[prog]
    else:
        ins = next(c[1] for c in cases if c[0] == prog)
        init = block(layout(prog), {n: list(b) for n, b in ins.items()})
    per = []
    for _ in range(REPS):
        outs, err = run(prog, [(WARMUP, init), (ITERS, init)] if WARMUP > 0 else [(ITERS, init)])
        if err:
            sys.exit(f"{prog}: {err}")
        per.append(outs[-1][1] / ITERS / 1000)
    timing[prog] = round(statistics.median(per), 1)
    print(f"{prog:<26} {timing[prog]:>10.1f} us per call", flush=True)

ok = all(c["pass"] for c in checks)
if DRY:
    print(f"load average before timing: {load}; nothing written (--dry)")
    sys.exit(0 if ok else 1)

sys.path.insert(0, str(ROOT / "bench" / "data"))
from _snapshot import write_snapshot  # noqa: E402

vec_files = sorted(p for p in [VEC / "out" / "ML-KEM-512.json", VEC / "out" / "ML-KEM-768.json",
                               VEC / "out" / "ML-KEM-1024.json",
                               VEC / "acvp" / "keyGen.internalProjection.json",
                               VEC / "acvp" / "encapDecap.internalProjection.json",
                               VEC / "xwing-draft06.json"])
cpu = next((l.split(":", 1)[1].strip() for l in pathlib.Path("/proc/cpuinfo").read_text().splitlines()
            if l.startswith("model name")), platform.processor() or platform.machine())
os.chdir(ROOT)
path = write_snapshot("wasm-locals-v8" if LOCALS else "wasm-v8", {
    "what": ("the WebAssembly spec/wasm's second emitter (compileL, emit-wasm --locals, PLAN 14.8) emits"
             if LOCALS else "the WebAssembly spec/wasm emits") +
            " for ML-KEM-1024, ML-KEM-768, ML-KEM-512 and X-Wing, with the prepared key "
            "(NAME_prepare, then NAME_decaps_prepared, PLAN 16.5), run in "
            "Node's V8 on liboqs 0.16.0's, NIST ACVP's and X-Wing draft-06's vectors, every "
            "emitted program against the interpreter's final state, and time per call",
    "emitter": "compileL" if LOCALS else "compile",
    "pass": ok, "checks": checks,
    "vectors_sha3_256": {str(p.relative_to(VEC)): sha3(p) for p in vec_files},
    "modules_sha3_256": {p.stem: sha3(p) for p in sorted(EMIT.glob("*.wasm"))},
    "run_mjs_sha3_256": sha3(RUN),
    "versions": {"node": node_version},
    "machine": {"cpu": cpu, "nproc": os.cpu_count(), "load_before_timing": load},
    "vectors_per_program": {p: results[p]["pass"] + len(results[p]["fail"]) for p in programs + prepared_programs},
    "programs_against_interpreter": others,
    "us_per_call": timing, "iterations": ITERS, "warmup_iterations": WARMUP, "repetitions": REPS,
    "commands": commands[:50] + ([{"command": f"... {len(commands) - 50} more"}] if len(commands) > 50 else []),
    "not_shown": ["constant time: a run in V8 says nothing about timing leaks; the module keeps "
                  "secret-dependent values out of branches and addresses, but V8's compiled code is "
                  "not checked here",
                  ("the module keeps the variables in Wasm locals and the arrays in the block in "
                   "linear memory, one 64-bit word per element, with a bounds check on every load "
                   "and store" if LOCALS else
                   "the module is not tuned: every variable lives in the block in linear memory, and "
                   "each expression is evaluated from memory on the operand stack")],
})
print(path)
sys.exit(0 if ok else 1)
