#!/usr/bin/env python3
"""A scan on several cores (PLAN 16.9): run `examples/scan.rs` and write a record.

Usage, from the repository root, on an idle machine:

    python3 spec/kem/rust/scripts/scan_record.py [--batch B] [--rounds R] [--threads T] [--fastpq] [--record PATH]

The example decapsulates B ciphertexts made for one receiver of ML-KEM-768, ML-KEM-1024 and X-Wing
on 1 to T threads, each taking the next ciphertext from a shared counter, with the decapsulation key
and with a prepared key (PLAN 16.1), and checks every result. The record gives, per KEM and thread count,
the median time of R scans of the batch and the decapsulations per second, and the speedup over one
thread.

With --fastpq (PLAN 16.15) it also builds and runs wallet/examples/scan_backends.rs, after the crate's
example on the same machine: the same inputs and harness, with the wallet's two backends for prepared
keys, kem-ct's and note 000003's library (wallet/src/suites/fastpq.rs), for ML-KEM-768, ML-KEM-1024,
X-Wing as suite 0x01 decapsulates, and the scan of suites 0x01 and 0x03. The library must have been
fetched (wallet/scripts/fetch-fastpq.sh); without it the run fails.
"""
import argparse, datetime, json, os, pathlib, platform, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
CRATE = ROOT / "spec" / "kem" / "rust"
WALLET = ROOT / "wallet"


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--batch", type=int, default=512)
    ap.add_argument("--rounds", type=int, default=11)
    ap.add_argument("--threads", type=int, default=os.cpu_count())
    ap.add_argument("--fastpq", action="store_true", help="also run the wallet's backends (wallet/examples/scan_backends.rs)")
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
    stderr = r.stderr
    fastpq = wallet_dirty = load_before_wallet = None
    if args.fastpq and ok:
        w = run(["cargo", "build", "--release", "--example", "scan_backends"], cwd=WALLET)
        if w.returncode != 0:
            sys.exit("cargo build of the wallet's example failed:\n" + w.stderr[-2000:])
        wallet_dirty = bool(run(["git", "status", "--porcelain", "--", "wallet"], cwd=ROOT).stdout.strip())
        load_before_wallet = list(os.getloadavg())
        w = run([str(WALLET / "target/release/examples/scan_backends"), str(args.batch), str(args.rounds), str(args.threads)])
        load_after = list(os.getloadavg())
        lines = [json.loads(l) for l in w.stdout.splitlines() if l.startswith("{")]
        fastpq = next((l["fastpq"] for l in lines if "fastpq" in l), None)
        wrows = [dict(l, binary="wallet/examples/scan_backends.rs") for l in lines if "kem" in l]
        ok = w.returncode == 0 and bool(fastpq and fastpq["available"]) and any("fastpq" in l["kem"] for l in wrows)
        rows += wrows
        stderr += w.stderr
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
        "worktree_dirty_in_wallet": wallet_dirty,
        "fastpq": fastpq,
        "command": "python3 spec/kem/rust/scripts/scan_record.py " + " ".join(sys.argv[1:]),
        "pass": ok and bool(rows),
        "machine": {"cpu": cpu, "nproc": os.cpu_count(), "load_before_timing": load_before,
                    "load_before_wallet_timing": load_before_wallet, "load_after_timing": load_after},
        "versions": {"rustc": rustc},
        "method": {"batch": args.batch, "rounds": args.rounds, "max_threads": args.threads,
                   "split": "a shared counter, one ciphertext at a time; std::thread::scope, threads started for each scan",
                   "api": "the crate's decaps (input checks included), and decaps_prepared on a key prepared once "
                          "before the scans (its preparation not timed); every result checked",
                   "fastpq_rows": "with --fastpq, rows from wallet/examples/scan_backends.rs (field binary), run after the "
                                  "crate's: kem-ct's decaps_prepared and note 000003's library on its prepared key for "
                                  "ML-KEM-768 and ML-KEM-1024, X-Wing as suite 0x01 decapsulates on each backend, and "
                                  "DynSuite::scan_under_prepared of suites 0x01 and 0x03 on announcements to another receiver"
                                  if args.fastpq else None},
        "rows": rows,
        "stderr_tail": stderr[-1000:] if not ok else "",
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
