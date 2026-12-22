#!/usr/bin/env python3
"""Time the crate's generated files at two commits on the same machine, interleaved.

Usage, from the repository root, on an idle machine:

    python3 spec/kem/rust/scripts/printer_ab.py BASE [--runs N] [--record PATH]

It builds `examples/speed.rs` (feature `plain`) twice, from two copies of the crate: one with the
working tree's `src/gen/`, one with BASE's, everything else as in the working tree. Each copy is a
package of its own name, so that cargo keeps their builds apart while they share `target/` and the
dependencies are compiled once; both are compiled again on every run, and the script stops if the
two binaries are equal. It then runs the two one after the other, N times each (default 11), and
gives per operation the median over the runs of each binary's median, and the ratio of the working
tree's to BASE's. libcrux runs in both binaries unchanged, so its ratio shows how much the machine
moved between runs.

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


def make_copy(name, gen):
    """A copy of the crate as package `name` (library still `kem_ct`), with `gen` as src/gen/{file: bytes}.
    Files are written afresh, so cargo sees them as newer than any earlier build."""
    copy = WORK / name
    copy.mkdir(parents=True)
    toml = (CRATE / "Cargo.toml").read_text()
    for a, b in [('name = "kem-ct"', f'name = "{name}"'), ('[lib]\n', '[lib]\nname = "kem_ct"\n')]:
        if toml.count(a) != 1:
            sys.exit(f"Cargo.toml: expected one {a!r}")
        toml = toml.replace(a, b)
    (copy / "Cargo.toml").write_text(toml)
    # The lock file keeps every dependency at the working tree's version; cargo renames its root.
    for f in ["build.rs", "Cargo.lock"]:
        (copy / f).write_bytes((CRATE / f).read_bytes())
    for d in ["src", "examples"]:
        shutil.copytree(CRATE / d, copy / d, copy_function=shutil.copyfile)
    for f, data in gen.items():
        (copy / "src/gen" / f).write_bytes(data)
    return copy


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
    ap.add_argument("--runs", type=int, default=11)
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
    WORK.mkdir(parents=True)
    gens = {"base": {pathlib.Path(f).name: subprocess.run(["git", "show", f"{base}:{f}"], cwd=ROOT,
                                                          capture_output=True, check=True).stdout
                     for f in base_files},
            "head": {pathlib.Path(f).name: (ROOT / f).read_bytes() for f in head_files}}
    copies = {k: make_copy(f"kem-ct-ab-{k}", gens[k]) for k in gens}
    bins = {k: WORK / f"speed-{k}" for k in gens}
    sha = {k: build(copies[k], bins[k]) for k in gens}
    if sha["base"] == sha["head"]:
        sys.exit("the two binaries are equal: the builds did not take the two src/gen/")
    hashes = {k: gen_hashes(copies[k] / "src/gen") for k in gens}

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
        "what": "examples/speed.rs built from two copies of the crate, one with the working tree's src/gen "
                "and one with BASE's (all else as in the working tree), run alternately; per operation the "
                "median over the runs of each run's median of 21 batches of 50 calls, in microseconds",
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
