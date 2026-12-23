"""Run the processor-mode tests on AArch64 under qemu-aarch64 user mode (README.md, "Processor
modes"): the guard's unit tests in src/tests.rs and tests/modes.rs, built for
aarch64-unknown-linux-musl and linked with rust-lld, as spec/a64/qemu.py builds the speed example.

Usage, from the repository root: python3 -I spec/kem/rust/scripts/a64_modes.py [--qemu=PATH]

Each binary runs under CPU models that report FEAT_DIT (max, neoverse-v1), where the tests set
PSTATE.DIT clear and set before each call and check it after, and under models that do not
(neoverse-n1, cortex-a72, cortex-a53), where every call must run without trapping. qemu says
nothing about timing. Writes no record; prints a PASS or FAIL line per run and exits non-zero if
one fails. record.py runs it when given --qemu or when qemu-aarch64 is on the PATH.
"""
import os, pathlib, re, subprocess, sys

CRATE = pathlib.Path(__file__).resolve().parents[1]
TARGET = "aarch64-unknown-linux-musl"
opts = dict(a[2:].split("=", 1) for a in sys.argv[1:] if a.startswith("--") and "=" in a)
QEMU = opts.get("qemu", "qemu-aarch64")
CPUS = {"max": True, "neoverse-v1": True, "neoverse-n1": False, "cortex-a72": False, "cortex-a53": False}

env = dict(os.environ, CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER="rust-lld")
b = subprocess.run(["cargo", "test", "--release", "--target", TARGET, "--lib", "--test", "modes", "--no-run"],
                   cwd=CRATE, env=env, capture_output=True, text=True)
exes = dict(re.findall(r"Executable (unittests src/lib\.rs|tests/modes\.rs) \(([^)]+)\)", b.stderr))
if b.returncode != 0 or len(exes) != 2:
    print(f"FAIL a64 modes: the tests do not build for {TARGET}")
    print(b.stderr[-2000:])
    sys.exit(1)
print(f"PASS a64 modes: the tests build for {TARGET}")

ok = True
for cpu, dit in CPUS.items():
    for name, exe in sorted(exes.items()):
        args = [QEMU, "-cpu", cpu, str(CRATE / exe), "--test-threads=1", "--nocapture"]
        if name.startswith("unittests"):
            args += ["modes", "entry_points"]
        r = subprocess.run(args, cwd=CRATE, capture_output=True, text=True)
        out = r.stdout + r.stderr
        passed = re.findall(r"PASS (modes: .+)$", out, re.M)
        if name.startswith("unittests"):
            want = "the guard holds PSTATE.DIT set" if dit else "no FEAT_DIT reported"
            good = any(want in p for p in passed) and any(p.startswith("modes: each of") for p in passed)
        else:
            counts = [int(n) for n in re.findall(r"keeps PSTATE\.DIT: \d+ calls, (\d+) checks", out)]
            good = len(counts) == 4 and all((n > 0) == dit for n in counts)
        good = good and r.returncode == 0 and "test result: ok" in out
        ok = ok and good
        what = "FEAT_DIT reported" if dit else "no FEAT_DIT"
        print(f"{'PASS' if good else 'FAIL'} a64 modes: {name} under -cpu {cpu} ({what}): "
              + "; ".join(passed))
sys.exit(0 if ok else 1)
