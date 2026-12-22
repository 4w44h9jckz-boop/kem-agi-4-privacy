#!/usr/bin/env python3
"""Time the crate's generated files at two commits on the same machine, interleaved.

Usage, from the repository root, on an idle machine:

    python3 spec/kem/rust/scripts/printer_ab.py BASE [--runs N] [--record PATH]

It builds `examples/speed.rs` (feature `plain`) twice: once on the working tree, and once on a copy
of the crate whose `src/gen/` is taken from commit BASE, everything else as in the working tree.
The two builds share `target/`, so only the crate itself is compiled twice. It then runs the two
binaries one after the other, N times each (default 5), and gives per operation the median over
the runs of each binary's median, and the ratio of the working tree's to BASE's. libcrux runs in
both binaries unchanged, so its ratio shows how much the machine moved between runs.

Use it for a change to the printer: BASE's `src/gen/` must define what the working tree's `lib.rs`
calls. The copy is made under `target/printer-ab/` and removed at the end.
"""
import argparse, datetime, hashlib, json, os, pathlib, platform, re, shutil, statistics, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
CRATE = ROOT / "spec" / "kem" / "rust"
TARGET = CRATE / "target"
WORK = TARGET / "printer-ab"
LINE = re.compile(r"^(.+?)\s+([\d.]+) us$", re.M)


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def git(*a):
    r = run(["git", *a], cwd=ROOT)
    if r.returncode != 0:
        sys.exit(f"git {' '.join(a)} failed:\n{r.stderr}")
    return r.stdout


def build(crate, out):
    env = dict(os.environ, CARGO_TARGET_DIR=str(TARGET))
    r = run(["cargo", "build", "--release", "--features", "plain", "--example", "speed"], cwd=crate, env=env)
    if r.returncode != 0:
        sys.exit(f"cargo build in {crate} failed:\n" + r.stderr[-3000:])
    shutil.copy2(TARGET / "release/examples/speed", out)
    return hashlib.sha256(out.read_bytes()).hexdigest()


def times(binary):
    r = run([str(binary)])
    if r.returncode != 0:
        sys.exit(f"{binary} failed:\n" + r.stderr[-2000:])
    t = {m.group(1).strip(): float(m.group(2)) for m in LINE.finditer(r.stdout)}
    if len(t) != 27:
        sys.exit(f"{binary}: expected 27 timings, got {len(t)}")
    return t


def gen_hashes(d):
    return {p.name: hashlib.sha3_256(p.read_bytes()).hexdigest() for p in sorted(d.glob("*.rs"))}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("base")
    ap.add_argument("--runs", type=int, default=5)
    ap.add_argument("--record", default=None)
    args = ap.parse_args()

    base = git("rev-parse", "--verify", args.base + "^{commit}").strip()
    head = git("rev-parse", "HEAD").strip()
    dirty = git("status", "--porcelain", "--", "spec/kem/rust").strip()
    base_files = [l for l in git("ls-tree", "--name-only", base, "spec/kem/rust/src/gen/").split() if l.endswith(".rs")]
    head_files = sorted(str(p.relative_to(ROOT)) for p in (CRATE / "src/gen").glob("*.rs"))
    if sorted(base_files) != head_files:
        sys.exit(f"src/gen/ differs in its files: {sorted(base_files)} at BASE, {head_files} here")

    if WORK.exists():
        shutil.rmtree(WORK)
    copy = WORK / "crate"
    copy.mkdir(parents=True)
    for name in ["Cargo.toml", "Cargo.lock", "build.rs"]:
        shutil.copy2(CRATE / name, copy / name)
    for name in ["src", "examples"]:
        shutil.copytree(CRATE / name, copy / name)
    for f in base_files:
        (copy / "src/gen" / pathlib.Path(f).name).write_bytes(
            subprocess.run(["git", "show", f"{base}:{f}"], cwd=ROOT, capture_output=True, check=True).stdout)

    bins = {"base": WORK / "speed-base", "head": WORK / "speed-head"}
    sha = {"base": build(copy, bins["base"]), "head": build(CRATE, bins["head"])}
    hashes = {"base": gen_hashes(copy / "src/gen"), "head": gen_hashes(CRATE / "src/gen")}

    load_before = list(os.getloadavg())
    runs = {"base": [], "head": []}
    for _ in range(args.runs):
        for k in ("base", "head"):
            runs[k].append(times(bins[k]))
    load_after = list(os.getloadavg())

    ops = list(runs["base"][0])
    med = {k: {op: statistics.median(r[op] for r in runs[k]) for op in ops} for k in runs}
    ratio = {op: round(med["head"][op] / med["base"][op], 3) for op in ops}
    for op in ops:
        print(f"{op:<40} {med['base'][op]:9.1f} {med['head'][op]:9.1f} {ratio[op]:7.3f}")

    shutil.rmtree(WORK)
    if not args.record:
        return
    cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "")
    rec = {
        "retrieved": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "commit": head,
        "base": base,
        "working_tree_changes_in_spec_kem_rust": dirty or None,
        "command": "python3 " + " ".join(sys.argv),
        "what": "examples/speed.rs built on the working tree's src/gen and on BASE's src/gen (all else "
                "as in the working tree), run alternately; per operation the median over the runs of "
                "each run's median of 21 batches of 50 calls, in microseconds",
        "runs": args.runs,
        "median_us": med,
        "head_over_base": ratio,
        "per_run_us": runs,
        "binary_sha256": sha,
        "gen_sha3_256": hashes,
        "load_before": load_before, "load_after": load_after,
        "cpu": cpu, "nproc": os.cpu_count(), "platform": platform.platform(),
        "versions": {"rustc": run(["rustc", "--version"]).stdout.strip(),
                     "cargo": run(["cargo", "--version"]).stdout.strip()},
        "not_shown": "one machine and one compiler; the libcrux rows are the same code in both binaries "
                     "and show the machine's drift; times, not instruction counts",
    }
    path = ROOT / args.record
    path.write_text(json.dumps(rec, indent=2) + "\n")
    print(path.relative_to(ROOT))


if __name__ == "__main__":
    main()
