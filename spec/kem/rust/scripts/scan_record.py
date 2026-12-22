#!/usr/bin/env python3
"""A scan on several cores (PLAN 16.9): run `examples/scan.rs` and write a record.

Usage, from the repository root, on an idle machine:

    python3 spec/kem/rust/scripts/scan_record.py [--batch B] [--rounds R] [--threads T] [--record PATH]

The example decapsulates B ciphertexts made for one receiver of ML-KEM-768, ML-KEM-1024 and X-Wing
on 1 to T threads, each taking the next ciphertext from a shared counter, with the decapsulation key
and with a prepared key (PLAN 16.1), and checks every result. The record gives, per KEM and thread count,
the median time of R scans of the batch and the decapsulations per second, and the speedup over one
thread.
"""
import argparse, datetime, json, os, pathlib, platform, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
CRATE = ROOT / "spec" / "kem" / "rust"


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--batch", type=int, default=512)
    ap.add_argument("--rounds", type=int, default=11)
    ap.add_argument("--threads", type=int, default=os.cpu_count())
    ap.add_argument("--record", default=None)
    args = ap.parse_args()

    commit = run(["git", "rev-parse", "HEAD"], cwd=ROOT).stdout.strip()
    dirty = run(["git", "status", "--porcelain", "--", "spec/kem/rust"], cwd=ROOT).stdout.strip()
    r = run(["cargo", "build", "--release", "--example", "scan"], cwd=CRATE)
    if r.returncode != 0:
        sys.exit("cargo build failed:\n" + r.stderr[-2000:])
    load_before = list(os.getloadavg())
    r = run([str(CRATE / "target/release/examples/scan"), str(args.batch), str(args.rounds), str(args.threads)])
    load_after = list(os.getloadavg())
    ok = r.returncode == 0
    rows = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    one = {row["kem"]: row["decaps_per_s"] for row in rows if row["threads"] == 1}
    for row in rows:
        row["speedup_over_one_thread"] = round(row["decaps_per_s"] / one[row["kem"]], 3)
        row["decaps_per_s"] = round(row["decaps_per_s"], 1)
    cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), platform.processor())
    rustc = run(["rustc", "--version"]).stdout.strip()
    rec = {
        "what": "a scan on several cores (PLAN 16.9): one receiver decapsulates a batch of ciphertexts split "
                "across threads; median scan time and decapsulations per second by thread count",
        "retrieved": datetime.date.today().isoformat(),
        "commit": commit,
        "worktree_dirty_in_spec_kem_rust": bool(dirty),
        "command": "python3 spec/kem/rust/scripts/scan_record.py " + " ".join(sys.argv[1:]),
        "pass": ok and bool(rows),
        "machine": {"cpu": cpu, "nproc": os.cpu_count(), "load_before_timing": load_before, "load_after_timing": load_after},
        "versions": {"rustc": rustc},
        "method": {"batch": args.batch, "rounds": args.rounds, "max_threads": args.threads,
                   "split": "a shared counter, one ciphertext at a time; std::thread::scope, threads started for each scan",
                   "api": "the crate's decaps (input checks included), and decaps_prepared on a key prepared once "
                          "before the scans (its preparation not timed); every result checked"},
        "rows": rows,
        "stderr_tail": r.stderr[-1000:] if not ok else "",
        "not_shown": ["the time to prepare the key", "a thread pool kept across scans",
                      "machines with more cores", "how the machine's vCPUs map to physical cores"],
    }
    text = json.dumps(rec, indent=1)
    if args.record:
        pathlib.Path(args.record).write_text(text + "\n")
    print(text)
    sys.exit(0 if rec["pass"] else 1)


if __name__ == "__main__":
    main()
