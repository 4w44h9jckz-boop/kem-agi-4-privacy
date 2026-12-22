#!/usr/bin/env python3
"""C against Rust on the same programs (PLAN 16.8): time the six programs that `emit-c` prints
for ML-KEM-768 and X-Wing (key generation, encapsulation, decapsulation), compiled by gcc and
clang at -O2 and -O3, beside the Rust that `emit-rust` prints for the same programs, on the same
inputs, and write a record.

Usage, from the repository root, on an idle machine:

    python3 spec/kem/ctc/time.py LAKE [--calls N] [--passes P] [--record PATH]

1. `lake build emit-c` and `emit-c OUT` in spec/kem: each program printed twice, `barrier/` with a
   value barrier on every variable read and computed value, and `plain/` without (not safe to
   compile; `spec/kem/README.md`, "C and memcheck"), each with its inputs (`.in`) and the
   interpreter's outputs (`.expected`).
2. For each program and each form, a timing driver: the program's file with its `main` renamed,
   and a `main` that reads the same `.in`, restores every array from it before each call (outside
   the timed region), times each call alone with `clock_gettime(CLOCK_MONOTONIC)`, and prints the
   median and minimum of N calls after 50 warm-up calls, and the outputs of the last call.
3. The Rust side: `cargo build --release --features printed,plain --example printed_time`, which
   calls the printed Rust functions (`gen/` with barriers, `plain_gen/` without) on the same words
   in the same way (`examples/printed_time.rs`).
4. P passes; in each, every program runs under every build in turn. A build's time is the median
   of its P medians. Every run's outputs must equal the interpreter's.

Both printers keep every array cell in a 64-bit word and zero the program's arrays on each call
(C with `memset` on static arrays, Rust with `vec!`), so this compares the compilers, Rust's bounds
checks and the allocation. Both target the default x86-64 baseline. The programs are constant time,
so their time does not depend on the inputs beyond SampleNTT's rare branch.
"""
import argparse, datetime, hashlib, json, os, pathlib, platform, re, shutil, statistics, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
KEM = ROOT / "spec" / "kem"
CRATE = KEM / "rust"
PROGS = ["mlkem768_keygen", "mlkem768_encaps", "mlkem768_decaps", "xwing_keygen", "xwing_encaps", "xwing_decaps"]
CBUILDS = [(cc, opt) for cc in ("gcc", "clang") for opt in ("-O2", "-O3")]

DRIVER = r'''
#define main kem_ct_original_main
#include "{src}"
#undef main
#include <stdlib.h>
#include <time.h>
static double now_us(void) {{ struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec / 1e3; }}
static int cmp(const void *a, const void *b) {{ double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }}
int main(int argc, char **argv) {{
  long n = argc > 1 ? atol(argv[1]) : 1001;
{decls}
{reads}
  static double t[1000000];
  if (n < 1 || n > 1000000) return 2;
  for (long i = 0; i < 50 + n; i++) {{
{restores}
    double s = now_us();
    {call}
    double e = now_us();
    if (i >= 50) t[i - 50] = e - s;
  }}
  qsort(t, n, sizeof t[0], cmp);
  printf("median_us %.3f\nmin_us %.3f\n", t[n / 2], t[0]);
{prints}
  return 0;
}}
'''


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def sha3(p):
    return hashlib.sha3_256(pathlib.Path(p).read_bytes()).hexdigest()


def parse_main(src):
    """The arrays of the original main (name, size, in read order), its call and its outputs."""
    text = src.read_text()
    main = text[text.index("int main(void)"):]
    sizes = dict(re.findall(r"static uint64_t a_(\w+)\[(\d+)\];", main))
    order = re.findall(r"read_arr\(a_(\w+), (\d+)\)", main)
    call = re.search(r"\n  (\w+\(a_\w+(?:, a_\w+)*\);)", main).group(1)
    outs = re.findall(r'print_arr\("(\w+)", a_(\w+),', main)
    assert [a for a, _ in order] and all(a in sizes for a, _ in order), src
    return [(a, int(sizes[a])) for a, _ in order], call, outs


def read_in(path, arrays):
    """The `.in` file's words: per array, a count and that many hex words."""
    toks = path.read_text().split()
    pos, out = 0, []
    for name, cap in arrays:
        n = int(toks[pos]); pos += 1
        assert n <= cap, (path, name)
        words = [int(x, 16) for x in toks[pos:pos + n]]; pos += n
        out.append(words + [0] * (cap - n))
    return out


def driver(src, arrays, call, outs):
    decls = "\n".join(f"  static uint64_t a_{a}[{n}], s_{a}[{n}];" for a, n in arrays)
    reads = "\n".join(f"  if (read_arr(a_{a}, {n})) return 2; memcpy(s_{a}, a_{a}, sizeof a_{a});" for a, n in arrays)
    restores = "\n".join(f"    memcpy(a_{a}, s_{a}, sizeof a_{a});" for a, _ in arrays)
    prints = "\n".join(f'  print_arr("{o}", a_{a}, sizeof a_{a} / 8);' for o, a in outs)
    return DRIVER.format(src=src, decls=decls, reads=reads, restores=restores, call=call, prints=prints)


def parse_c_out(text):
    lines = text.strip().splitlines()
    med = float(lines[0].split()[1]); mn = float(lines[1].split()[1])
    return med, mn, "\n".join(lines[2:]).strip()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("lake")
    ap.add_argument("--calls", type=int, default=1001)
    ap.add_argument("--passes", type=int, default=3)
    ap.add_argument("--record", default=None)
    ap.add_argument("--emitted", default=None, help="use this emit-c output instead of building and running emit-c (for testing the script; a record needs LAKE)")
    args = ap.parse_args()

    commit = run(["git", "rev-parse", "HEAD"], cwd=ROOT).stdout.strip()
    dirty = run(["git", "status", "--porcelain", "--", "spec/kem"], cwd=ROOT).stdout.strip()
    tmp = pathlib.Path(tempfile.mkdtemp(prefix="ctc-time-"))
    out = tmp / "out"

    if args.emitted:
        if args.record:
            sys.exit("--emitted is for testing; a record runs emit-c itself")
        out = pathlib.Path(args.emitted).resolve()
    else:
        r = run([args.lake, "build", "emit-c"], cwd=KEM)
        if r.returncode != 0:
            sys.exit("lake build emit-c failed:\n" + r.stderr[-2000:])
        r = run([str(KEM / ".lake/build/bin/emit-c"), str(out)], cwd=KEM)
        if r.returncode != 0:
            sys.exit("emit-c failed:\n" + r.stderr[-2000:])

    r = run(["cargo", "build", "--release", "--features", "printed,plain", "--example", "printed_time"], cwd=CRATE)
    if r.returncode != 0:
        sys.exit("cargo build failed:\n" + r.stderr[-2000:])
    rust_bin = CRATE / "target" / "release" / "examples" / "printed_time"

    # Build every C driver, and write each program's inputs for the Rust side.
    bins, inputs, expected, meta, ins = {}, {}, {}, {}, {}
    for form in ("barrier", "plain"):
        for p in PROGS:
            src = out / form / f"{p}.c"
            arrays, call, outs = parse_main(src)
            words = read_in(out / form / f"{p}.in", arrays)
            meta[(form, p)] = {"arrays": [a for a, _ in arrays], "outputs": [a for _, a in outs]}
            expected[(form, p)] = (out / form / f"{p}.expected").read_text().strip()
            ins[(form, p)] = (out / form / f"{p}.in").read_text()
            if form == "barrier":
                inputs[p] = tmp / f"{p}.json"
                inputs[p].write_text(json.dumps({"arrays": words}))
            d = tmp / f"{form}-{p}.c"
            d.write_text(driver(src, arrays, call, outs))
            for cc, opt in CBUILDS:
                b = tmp / f"{form}-{p}.{cc}{opt}"
                r = run([cc, opt, "-o", str(b), str(d)])
                if r.returncode != 0:
                    sys.exit(f"{cc} {opt} {d} failed:\n" + r.stderr[-2000:])
                bins[(form, p, cc, opt)] = b

    # The two forms print the same programs: check that their inputs and outputs agree.
    for p in PROGS:
        assert expected[("barrier", p)] == expected[("plain", p)], p

    load_before = list(os.getloadavg())
    results = {p: {} for p in PROGS}
    ok = True
    for _ in range(args.passes):
        for p in PROGS:
            for form in ("barrier", "plain"):
                for cc, opt in CBUILDS:
                    r = run([str(bins[(form, p, cc, opt)]), str(args.calls)], input=ins[(form, p)])
                    if r.returncode != 0 or not r.stdout.startswith("median_us"):
                        sys.exit(f"{bins[(form, p, cc, opt)]} failed ({r.returncode}): {r.stderr[-500:]}")
                    med, mn, printed = parse_c_out(r.stdout)
                    good = r.returncode == 0 and printed == expected[(form, p)]
                    ok &= good
                    key = f"c {form}, {cc} {opt}"
                    results[p].setdefault(key, {"medians_us": [], "mins_us": [], "outputs_match": True})
                    results[p][key]["medians_us"].append(med); results[p][key]["mins_us"].append(mn)
                    results[p][key]["outputs_match"] &= good
            for plain in (False, True):
                cmd = [str(rust_bin), p, str(inputs[p]), str(args.calls)] + (["--plain"] if plain else [])
                r = run(cmd)
                if r.returncode != 0:
                    sys.exit(f"{' '.join(cmd)} failed ({r.returncode}): {r.stderr[-500:]}")
                v = json.loads(r.stdout)
                arrays = dict(zip(meta[("barrier", p)]["arrays"], v["arrays"]))
                lines = []
                for line in expected[("barrier", p)].splitlines():
                    name = line.split()[0]
                    src_arr = dict((o, a) for o, a in re.findall(r'print_arr\("(\w+)", a_(\w+),', (out / "barrier" / f"{p}.c").read_text()))[name]
                    w = arrays[src_arr]
                    lines.append(f"{name} {len(w)} " + " ".join(f"{x:x}" for x in w))
                good = r.returncode == 0 and "\n".join(lines) == expected[("barrier", p)]
                ok &= good
                key = "rust, no barriers" if plain else "rust"
                results[p].setdefault(key, {"medians_us": [], "mins_us": [], "outputs_match": True})
                results[p][key]["medians_us"].append(v["median_us"]); results[p][key]["mins_us"].append(v["min_us"])
                results[p][key]["outputs_match"] &= good
    load_after = list(os.getloadavg())

    summary, ratios = {}, {}
    for p in PROGS:
        summary[p] = {k: round(statistics.median(v["medians_us"]), 1) for k, v in results[p].items()}
        rs, rp = summary[p]["rust"], summary[p]["rust, no barriers"]
        ratios[p] = {}
        for cc, opt in CBUILDS:
            ratios[p][f"c barrier, {cc} {opt} / rust"] = round(summary[p][f"c barrier, {cc} {opt}"] / rs, 3)
            ratios[p][f"c plain, {cc} {opt} / rust, no barriers"] = round(summary[p][f"c plain, {cc} {opt}"] / rp, 3)

    def version(cmd):
        r = run(cmd)
        return (r.stdout or r.stderr).splitlines()[0] if r.returncode == 0 else None

    cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), platform.processor())
    rec = {
        "what": "C against Rust on the same programs (PLAN 16.8): the six ML-KEM-768 and X-Wing programs "
                "that emit-c prints, compiled by gcc and clang at -O2 and -O3, beside the Rust that emit-rust "
                "prints for them, on the same inputs; median microseconds per call",
        "retrieved": datetime.date.today().isoformat(),
        "commit": commit,
        "worktree_dirty_in_spec_kem": bool(dirty),
        "command": "python3 spec/kem/ctc/time.py " + " ".join(sys.argv[1:]),
        "pass": ok,
        "machine": {"cpu": cpu, "nproc": os.cpu_count(), "load_before_timing": load_before, "load_after_timing": load_after},
        "versions": {"gcc": version(["gcc", "--version"]), "clang": version(["clang", "--version"]),
                     "rustc": version(["rustc", "--version"]), "cargo": version(["cargo", "--version"])},
        "method": {"calls_per_run": args.calls, "warmup_calls": 50, "passes": args.passes,
                   "time": "each call timed alone (CLOCK_MONOTONIC), every array restored from the inputs before it, "
                           "outside the timed region; a build's time is the median of its per-pass medians",
                   "c_flags": [f"{cc} {opt}" for cc, opt in CBUILDS], "rust_profile": "release (opt-level 3, debug 1)"},
        "inputs_sha3_256": {p: sha3(out / "barrier" / f"{p}.in") for p in PROGS},
        "c_sources_sha3_256": {f"{form}/{p}.c": sha3(out / form / f"{p}.c") for form in ("barrier", "plain") for p in PROGS},
        "median_us": summary,
        "ratios": ratios,
        "runs": results,
        "not_shown": ["ML-KEM-1024, which emit-c does not print", "other CPUs, compilers and flags (-march)",
                      "the crate's API (input checks, byte conversions), which examples/speed.rs times",
                      "that the plain C is safe: memcheck reports on it (spec/kem/README.md)"],
    }
    text = json.dumps(rec, indent=1)
    if args.record:
        pathlib.Path(args.record).write_text(text + "\n")
    print(json.dumps({"pass": ok, "median_us": summary, "load_before_timing": load_before}, indent=1))
    shutil.rmtree(tmp, ignore_errors=True)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
