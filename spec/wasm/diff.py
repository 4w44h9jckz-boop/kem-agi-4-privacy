"""Differential tests of spec/wasm's semantics against V8 (PLAN 14.9), on modules that
`wasm-tools smith` generates from fixed seeds. DIFF.md explains what is compared and why.

Usage (from anywhere):
    python3 -I spec/wasm/diff.py --wasm-tools=PATH [--node=PATH] [--lake=PATH] [-n N]
        [--start S] [--seed I ...] [--jobs J] [--work DIR] [--node-limit MS] [--lean-limit S]
        [--no-rewrite] [--json FILE]

For each seed i in S..S+N-1 (default 0..199), or each --seed given, it writes SMITH_BYTES bytes
of SHAKE256(SEED_LABEL || u64le(i)) to a file and runs `wasm-tools smith` on it with
SMITH_FLAGS, and with --disallow-traps true when i is odd (see smith_flags). smith adds mutable
globals that it xors dropped values into (`global.get g; iN.xor; global.set g`), whatever
--max-globals says. Globals are outside the subset, so unless --no-rewrite is given, such a
module is printed, each of those three-instruction sequences is replaced by `drop` (the same
stack effect, and neither traps), the globals and their exports are removed, and the text is
parsed and validated again with wasm-tools. Only the globals' values change, and they are not
compared.

`wasm-diff info` (WasmDiff.lean, built with `lake build wasm-diff`) decodes and validates each
module; one outside the subset is skipped and counted by the decoder's reason. For each module
in the subset it reads SHAKE256(ARGS_LABEL || u64le(i)): its first byte, if odd, says to grow
the memory to its maximum before the first call (smith's memories mostly start with 0 pages;
both runners do it as an embedder does, the specification's `mem_grow`), and the rest gives the
arguments. It calls every exported function, in export order, ROUNDS times, all on one
instance, under `wasm-diff run` and under `node diff.mjs` (V8). Each prints, per call, the
outcome and the size and FNV-1a 64 hash of the memory after it. A pair is compared when both
sides return values or trap: the outcomes, the values or the trap's cause, and the memory must
agree. A resource limit on either side (Lean's fuel or call depth, `exhausted`; V8's stack
overflow; a time limit on either side) is counted by kind and ends that instance, since the
states may part from there on; the module then runs again on a fresh instance without the
calls of the export that hit the limit (see run_module). A difference ends the module. Lean's
`stuck`, an exception in V8 that is neither a trap nor a stack overflow, a crash of either
runner, and a module that one side rejects and smith generated are differences.

The work directory (--work, default a temporary directory that is deleted at the end) holds the
smith inputs, the modules and the jobs; give one outside the repository. With --json FILE it
writes a record: this repository's commit and whether spec/wasm had uncommitted changes, the
versions and sha256 of wasm-tools and node, the flags, the seed derivation, the limits, the
counts, and every difference. Without it, it prints a summary. Exit status 1 on any difference.
"""
import argparse, collections, concurrent.futures, hashlib, json, os, pathlib, re, shutil
import subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
import spectest  # noqa: E402  (sha256 of a file)

EXE = HERE / ".lake" / "build" / "bin" / "wasm-diff"
RUNNER = HERE / "diff.mjs"

SMITH_FLAGS = [
    "--allow-floats", "false",
    "--simd-enabled", "false",
    "--relaxed-simd-enabled", "false",
    "--reference-types-enabled", "false",
    "--bulk-memory-enabled", "false",
    "--multi-value-enabled", "false",
    "--tail-call-enabled", "false",
    "--threads-enabled", "false",
    "--shared-everything-threads-enabled", "false",
    "--exceptions-enabled", "false",
    "--gc-enabled", "false",
    "--memory64-enabled", "false",
    "--custom-descriptors-enabled", "false",
    "--custom-page-sizes-enabled", "false",
    "--wide-arithmetic-enabled", "false",
    "--extended-const-enabled", "false",
    "--saturating-float-to-int-enabled", "false",
    "--compact-imports-enabled", "false",
    "--sign-extension-ops-enabled", "true",
    "--max-imports", "0",
    "--max-tables", "0",
    "--max-globals", "0",
    "--max-tags", "0",
    "--max-data-segments", "0",
    "--max-element-segments", "0",
    "--min-memories", "1",
    "--max-memories", "1",
    "--max-memory32-bytes", "262144",
    "--memory-max-size-required", "true",
    "--allow-start-export", "false",
    "--export-everything", "true",
    "--min-types", "1",
    "--max-types", "10",
    "--min-funcs", "1",
    "--max-funcs", "8",
    "--max-instructions", "100",
    "--max-nesting-depth", "4",
]
SMITH_BYTES = 4096


def smith_flags(i):
    """SMITH_FLAGS, and --disallow-traps true for odd seeds: smith then guards each load and
    store with a bounds check and each division with a test of its operands, so that the code
    after them runs. With even seeds, more than half of the calls trap, nearly all at a memory
    access out of bounds."""
    return SMITH_FLAGS + ["--disallow-traps", "true" if i % 2 else "false"]


SEED_LABEL = b"spec/wasm/diff.py smith input "
ARGS_LABEL = b"spec/wasm/diff.py arguments "
ROUNDS = 3
MEM_BYTES = 262144  # --max-memory32-bytes

GLOBAL_DROP = re.compile(
    r"^([ \t]*)global\.get (\d+)\n[ \t]*i(?:32|64)\.xor\n[ \t]*global\.set \2\n", re.M)
GLOBAL_DEF = re.compile(
    r"^[ \t]*\(global \(;\d+;\) \(mut i(?:32|64)\) i(?:32|64)\.const 0\)\n", re.M)
GLOBAL_EXPORT = re.compile(r'^[ \t]*\(export "(?:[^"\\]|\\.)*" \(global \d+\)\)\n', re.M)

COMPARABLE = ("values", "trap")
LIMITS = ("exhausted", "timeout", "stack overflow")


def smith_input(i):
    return hashlib.shake_256(SEED_LABEL + i.to_bytes(8, "little")).digest(SMITH_BYTES)


class Stream:
    """The bytes of SHAKE256(ARGS_LABEL || u64le(i)), read in order."""

    def __init__(self, i):
        self.msg = ARGS_LABEL + i.to_bytes(8, "little")
        self.buf = hashlib.shake_256(self.msg).digest(4096)
        self.pos = 0

    def uint(self, bits):
        n = bits // 8
        while self.pos + n > len(self.buf):
            self.buf = hashlib.shake_256(self.msg).digest(2 * len(self.buf))
        v = int.from_bytes(self.buf[self.pos:self.pos + n], "little")
        self.pos += n
        return v


def argument(rs, t):
    """An argument of type t: an edge value (0, 1, -1, the least and the greatest signed value)
    with probability 4/16, a power of two 2/16, a byte 2/16, an address below the largest memory
    2/16, a uniform value 6/16."""
    bits = 32 if t == "i32" else 64
    m = 1 << bits
    k = rs.uint(8) % 16
    if k < 4:
        v = [0, 1, m - 1, m >> 1, (m >> 1) - 1][rs.uint(8) % 5]
    elif k < 6:
        v = 1 << (rs.uint(8) % bits)
    elif k < 8:
        v = rs.uint(8)
    elif k < 10:
        v = rs.uint(32) % MEM_BYTES
    else:
        v = rs.uint(bits)
    return f"{t}:{v}"


def plan(i, info):
    """The pages to grow the memory by before the first call, and the invocations: the first
    byte of the stream is odd for growing the memory to its maximum, then the arguments."""
    rs = Stream(i)
    mem = info["memory"]
    odd = rs.uint(8) % 2 == 1
    grow = mem["max"] - mem["min"] if odd and mem and mem["max"] is not None else 0
    funcs = [e for e in info["exports"] if e["kind"] == "func"]
    return grow, [{"export": e["name"], "args": [argument(rs, t) for t in e["params"]],
                   "results": e["results"]} for _ in range(ROUNDS) for e in funcs]


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, **kw)


def generate(i, wt, work, rewrite):
    """smith's module for seed i, rewritten if it has globals: a dict with the paths and hashes."""
    inp = work / f"{i}.in"
    raw = work / f"{i}.smith.wasm"
    inp.write_bytes(smith_input(i))
    r = run([wt, "smith", *smith_flags(i), str(inp), "-o", str(raw)])
    if r.returncode != 0:
        return {"seed": i, "smith": f"exit {r.returncode}: {r.stderr.decode()[-300:]}"}
    rec = {"seed": i, "smith": "ok", "smith_sha256": spectest.sha256(raw), "path": raw,
           "rewritten": False}
    if not rewrite:
        return rec
    text = run([wt, "print", str(raw)], check=True, text=True).stdout
    if "(global " not in text:
        return rec
    new = GLOBAL_EXPORT.sub("", GLOBAL_DEF.sub("", GLOBAL_DROP.sub(r"\1drop\n", text)))
    out = work / f"{i}.wasm"
    p = run([wt, "parse", "-", "-o", str(out)], input=new.encode())
    v = run([wt, "validate", str(out)]) if p.returncode == 0 else p
    if v.returncode != 0:
        return {**rec, "rewrite_error": v.stderr.decode()[-300:]}
    return {**rec, "path": out, "rewritten": True}


def lines(raw):
    out = []
    text = raw.decode(errors="replace") if isinstance(raw, bytes) else raw or ""
    for ln in text.splitlines():
        try:
            out.append(json.loads(ln))
        except json.JSONDecodeError:
            pass
    return out


def runner(cmd, timeout):
    """Run a runner; its JSON lines, with a `timeout` or `crash` record appended if it ended
    so."""
    try:
        r = run(cmd, timeout=timeout)
    except subprocess.TimeoutExpired as e:
        return lines(e.stdout) + [{"outcome": "timeout", "by": "driver"}]
    out = lines(r.stdout)
    if r.returncode != 0:
        out.append({"outcome": "crash", "error": f"exit {r.returncode}: "
                    + r.stderr.decode(errors="replace")[-300:]})
    return out


def split(out):
    """The module line and the invocation records, in order."""
    mod = out[0] if out and "module" in out[0] else None
    rest = out[1:] if mod else out
    return mod, [r for r in rest if "outcome" in r]


def zero_hash(size):
    """FNV-1a 64 of `size` zero bytes: the offset basis times the prime to the `size`."""
    return "%016x" % (0xcbf29ce484222325 * pow(0x100000001b3, size, 1 << 64) % (1 << 64))


def same(a, b):
    if a["outcome"] != b["outcome"]:
        return False
    if a["outcome"] == "values" and a["values"] != b["values"]:
        return False
    if a["outcome"] == "trap" and a["trap"] != b["trap"]:
        return False
    return a.get("mem_size") == b.get("mem_size") and a.get("mem_hash") == b.get("mem_hash")


def strip(r):
    return {k: v for k, v in (r or {"outcome": "not run"}).items() if k != "n"}


def run_module(g, info, node, work, node_limit, lean_limit):
    """Run one module on both sides and compare; a dict of counts and differences.

    The plan runs on one instance. When the comparison stops at a resource limit, the module
    runs again on a fresh instance, without the calls of the export that hit it, and so on until
    a run ends without a limit or no call is left. The calls before the first call of that
    export run in the same state as on the previous instance and are not counted again."""
    i = g["seed"]
    res = {"seed": i, "pairs": collections.Counter(), "lean": collections.Counter(),
           "v8": collections.Counter(), "traps": collections.Counter(), "planned": 0,
           "instances": 0, "compared": 0, "memory_nonzero": 0, "after_limit": 0,
           "after_difference": 0, "differences": []}
    grow, full = plan(i, info) if info["status"] == "ok" else (0, [])
    res["planned"] = len(full)
    res["grown"] = grow > 0
    excluded, skip = [], 0
    while True:
        invs = [x for x in full if x["export"] not in excluded]
        res["instances"] += 1
        job = work / f"{i}.{res['instances']}.job.json"
        job.write_text(json.dumps({"module": str(g["path"]), "grow": grow, "invocations": invs},
                                  ensure_ascii=False))
        v8 = runner([node, str(RUNNER), str(job), str(node_limit)],
                    node_limit / 1000 * (len(invs) + 2) + 60)
        v8_mod, v8_inv = split(v8)
        if info["status"] != "ok":
            res["differences"].append({"seed": i, "kind": "module", "lean": info,
                                       "v8": v8_mod or v8})
            return res
        if not v8_mod or v8_mod["module"] != "ok":
            res["differences"].append({"seed": i, "kind": "module", "lean": {"module": "ok"},
                                       "v8": v8_mod or v8})
            return res
        lean = runner([str(EXE), "run", str(job)], lean_limit)
        lean_mod, lean_inv = split(lean)
        if not lean_mod or lean_mod["module"] != "ok":
            res["differences"].append({"seed": i, "kind": "module", "lean": lean_mod or lean,
                                       "v8": v8_mod})
            return res
        limit = None
        for k, inv in enumerate(invs):
            a = lean_inv[k] if k < len(lean_inv) else None
            b = v8_inv[k] if k < len(v8_inv) else None
            ka = a["outcome"] if a else "not run"
            kb = b["outcome"] if b else "not run"
            new = k >= skip
            if new:
                res["pairs"][f"{ka} / {kb}"] += 1
                res["lean"][ka] += 1
                res["v8"][kb] += 1
            diff = {"seed": i, "kind": "invocation", "instance": res["instances"], "index": k,
                    "export": inv["export"], "args": inv["args"], "lean": strip(a),
                    "v8": strip(b)}
            if ka in COMPARABLE and kb in COMPARABLE:
                if new:
                    res["compared"] += 1
                if same(a, b):
                    if new and ka == "trap":
                        res["traps"][a["trap"]] += 1
                    if new and a["mem_hash"] != zero_hash(a["mem_size"]):
                        res["memory_nonzero"] += 1
                    continue
            elif ka in LIMITS + COMPARABLE and kb in LIMITS + COMPARABLE:
                limit = (k, inv["export"])
                break
            res["differences"].append(diff)
            res["after_difference"] += len(invs) - k - 1
            return res
        if limit is None:
            return res
        k, e = limit
        res["after_limit"] += sum(x["export"] == e for x in invs[k + 1:])
        excluded.append(e)
        skip = next(j for j, x in enumerate(invs) if x["export"] == e)
        if all(x["export"] in excluded for x in full):
            return res


def git(*a):
    return subprocess.run(["git", *a], cwd=HERE, capture_output=True, text=True,
                          check=True).stdout.strip()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--wasm-tools", required=True)
    ap.add_argument("--node", default=shutil.which("node") or "node")
    ap.add_argument("--lake", default=shutil.which("lake")
                    or str(pathlib.Path.home() / ".elan/bin/lake"))
    ap.add_argument("-n", type=int, default=200)
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--seed", type=int, action="append")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--work")
    ap.add_argument("--node-limit", type=int, default=2000,
                    help="V8's time limit per invocation, in ms")
    ap.add_argument("--lean-limit", type=float, default=120,
                    help="the interpreter's time limit per run of a module, in s")
    ap.add_argument("--no-rewrite", action="store_true")
    ap.add_argument("--json")
    opt = ap.parse_args()
    wt = str(pathlib.Path(opt.wasm_tools).resolve())
    node = shutil.which(opt.node) or opt.node
    seeds = opt.seed if opt.seed else list(range(opt.start, opt.start + opt.n))

    subprocess.run([opt.lake, "build", "wasm-diff"], cwd=HERE, check=True,
                   stdout=subprocess.DEVNULL)
    limits = json.loads(run([str(EXE), "limits"], check=True, text=True).stdout)
    wt_version = run([wt, "--version"], check=True, text=True).stdout.strip()
    node_version = run([node, "--version"], check=True, text=True).stdout.strip()
    v8_version = run([node, "-p", "process.versions.v8"], check=True, text=True).stdout.strip()

    tmp = None
    if opt.work:
        work = pathlib.Path(opt.work).resolve()
        work.mkdir(parents=True, exist_ok=True)
    else:
        tmp = tempfile.TemporaryDirectory(prefix="wasm-diff-")
        work = pathlib.Path(tmp.name)
    try:
        with concurrent.futures.ThreadPoolExecutor(opt.jobs) as pool:
            gens = list(pool.map(lambda i: generate(i, wt, work, not opt.no_rewrite), seeds))
            ok = [g for g in gens if g["smith"] == "ok" and "rewrite_error" not in g]
            infos = {}
            for b in range(0, len(ok), 256):
                batch = ok[b:b + 256]
                out = run([str(EXE), "info", *[str(g["path"]) for g in batch]], check=True,
                          text=True).stdout.splitlines()
                for g, ln in zip(batch, out, strict=True):
                    infos[g["seed"]] = json.loads(ln)
            todo = [g for g in ok if infos[g["seed"]]["status"] != "unsupported"]
            results = list(pool.map(lambda g: run_module(g, infos[g["seed"]], node, work,
                                                         opt.node_limit, opt.lean_limit), todo))
    finally:
        if tmp:
            tmp.cleanup()

    def digest(key):
        h = hashlib.sha256()
        for g in gens:
            h.update(f"{g['seed']} {g.get(key, '-')}\n".encode())
        return h.hexdigest()

    skipped = collections.Counter(infos[g["seed"]]["reason"] for g in ok
                                  if infos[g["seed"]]["status"] == "unsupported")
    rejected = collections.Counter(infos[g["seed"]]["status"] for g in ok
                                   if infos[g["seed"]]["status"] in ("malformed", "invalid"))
    tot = {k: sum(r[k] for r in results)
           for k in ("planned", "instances", "compared", "memory_nonzero", "after_limit",
                     "after_difference")}
    pairs, lean_k, v8_k, traps = (sum((r[k] for r in results), collections.Counter())
                                  for k in ("pairs", "lean", "v8", "traps"))
    diffs = [d for r in results for d in r["differences"]]
    modules = {
        "seeds": len(seeds),
        "generated": sum(g["smith"] == "ok" for g in gens),
        "smith_failed": sum(g["smith"] != "ok" for g in gens),
        "rewritten": sum(g.get("rewritten", False) for g in gens),
        "rewrite_failed": sum("rewrite_error" in g for g in gens),
        "in_subset": sum(infos[g["seed"]]["status"] == "ok" for g in ok),
        "rejected": dict(rejected),
        "skipped_by_reason": dict(skipped.most_common()),
        "with_invocations": sum(r["planned"] > 0 for r in results),
        "memory_grown_before_first_call": sum(r.get("grown", False) for r in results),
        "smith_output_sha256": digest("smith_sha256"),
    }
    parity = {}
    for flag, odd in (("--disallow-traps false", 0), ("--disallow-traps true", 1)):
        rs = [r for r in results if r["seed"] % 2 == odd]
        parity[flag] = {k: sum(r[k] for r in rs) for k in ("planned", "instances", "compared",
                                                            "memory_nonzero", "after_limit")}
        parity[flag]["outcome_pairs"] = dict(
            sum((r["pairs"] for r in rs), collections.Counter()).most_common())
    invs = {**tot, "outcome_pairs": dict(pairs.most_common()),
            "lean": dict(lean_k.most_common()), "v8": dict(v8_k.most_common()),
            "traps_compared": dict(traps.most_common()), "by_seed_parity": parity}

    seed_desc = (f"seeds {seeds[0]}..{seeds[-1]}" if not opt.seed
                 else "seeds " + ",".join(map(str, seeds)))
    print(f"{seed_desc}: {modules['generated']} modules generated "
          f"({modules['smith_failed']} smith failures), {modules['rewritten']} rewritten "
          f"({modules['rewrite_failed']} failed), {modules['in_subset']} in the subset, "
          f"rejected {modules['rejected']}")
    for r, c in modules["skipped_by_reason"].items():
        print(f"    skipped {c}: {r}")
    print(f"invocations: {tot['planned']} planned, run on {tot['instances']} instances, "
          f"{tot['compared']} compared ({tot['memory_nonzero']} of them leave a memory that is "
          f"not all zeros); not compared: {tot['after_limit']} later calls of an export that hit "
          f"a resource limit, {tot['after_difference']} after a difference")
    for p, c in invs["outcome_pairs"].items():
        print(f"    {c}: lean {p.split(' / ')[0]}, v8 {p.split(' / ')[1]}")
    print(f"traps compared: {invs['traps_compared']}")
    for flag, c in parity.items():
        print(f"with {flag}: {c['planned']} planned, {c['instances']} instances, "
              f"{c['compared']} compared ({c['memory_nonzero']} with memory not all zeros), "
              f"{c['after_limit']} later calls of an export that hit a resource limit")
    print(f"differences: {len(diffs)}")
    for d in diffs:
        print("DIFF " + json.dumps(d, default=str))

    if opt.json:
        command = ("python3 -I spec/wasm/diff.py --wasm-tools=PATH --node=PATH "
                   + (" ".join(f"--seed {i}" for i in seeds) if opt.seed
                      else f"-n {opt.n} --start {opt.start}")
                   + f" --node-limit {opt.node_limit} --lean-limit {opt.lean_limit:g}"
                   + (" --no-rewrite" if opt.no_rewrite else "")
                   + f" --json {pathlib.Path(opt.json).name}")
        record = {
            "commit": git("rev-parse", "HEAD"),
            "worktree_dirty": bool(git("status", "--porcelain", "--", ".")),
            "command": command,
            "wasm_tools_version": wt_version,
            "wasm_tools_sha256": spectest.sha256(pathlib.Path(wt)),
            "node_version": node_version,
            "v8_version": v8_version,
            "node_sha256": spectest.sha256(pathlib.Path(node).resolve()),
            "lean_toolchain": (HERE / "lean-toolchain").read_text().strip(),
            "smith_flags": SMITH_FLAGS,
            "smith_flags_by_seed": "--disallow-traps false for even i, true for odd i",
            "seed_derivation": {
                "smith_input": f"SHAKE256(label || u64le(i)), the first {SMITH_BYTES} bytes, "
                               "written to a file and passed to wasm-tools smith",
                "smith_label": SEED_LABEL.decode(),
                "arguments": "SHAKE256(label || u64le(i)) read in order after its first byte: "
                             "per argument a byte k; "
                             "k mod 16 < 4: 0, 1, -1, the least or the greatest signed value "
                             "(next byte mod 5); < 6: 2^(next byte mod bits); < 8: the next "
                             f"byte; < 10: next u32 mod {MEM_BYTES}; else a uniform value",
                "arguments_label": ARGS_LABEL.decode(),
                "memory": "the first byte of the arguments' stream, if odd, grows the memory "
                          "to its maximum before the first call (both runners, as an embedder)",
                "invocations": f"every exported function in export order, {ROUNDS} times, "
                               "on one instance; after a resource limit, again on a fresh "
                               "instance without the calls of that export",
                "seeds": seeds if opt.seed else {"start": opt.start, "count": opt.n},
            },
            "rewrite": None if opt.no_rewrite else
            "a module with globals is printed, each `global.get g; iN.xor; global.set g` "
            "becomes `drop`, the globals and their exports are removed, and it is parsed and "
            "validated with wasm-tools",
            "limits": {"lean": limits, "lean_seconds_per_run": opt.lean_limit,
                       "v8_ms_per_invocation": opt.node_limit,
                       "v8_worker_stack": "Node's default for worker threads"},
            "modules": modules,
            "invocations": invs,
            "differences": diffs,
        }
        pathlib.Path(opt.json).write_text(json.dumps(record, indent=1, default=str) + "\n")
        print(f"wrote {opt.json}")
    return 1 if diffs else 0


if __name__ == "__main__":
    sys.exit(main())
