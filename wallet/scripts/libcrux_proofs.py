#!/usr/bin/env python3
"""Runs libcrux's F* proofs of ML-KEM for the libcrux-ml-kem version the wallet uses, and records
the result in bench/results/<date>-libcrux-mlkem-fstar.json.

libcrux-ml-kem 0.0.12 was published from libcrux commit 2433086 (its .cargo_vcs_info.json). This
script follows libcrux's own steps at that commit (libcrux-ml-kem/hax.py and
.github/workflows/mlkem-hax.yml): pin hax-lib 0.4.1, extract the Rust to F* with hax, then
type-check the extraction with F* and Z3 through libcrux's Makefile. libcrux's CI runs that last
step only with every SMT query admitted ("lax"); this script runs it in full. The Makefile's own
ADMIT_MODULES and SLOW_MODULES are admitted, as libcrux admits them.

Tools, all fetched outside the repository (nothing of libcrux, hax, F*, Z3 or HACL* is copied in):
  libcrux    /root/deps/libcrux-2433086     git, commit 24330863b3d1d4179e4bcea8cef6bf6fa313057e
  hax        /root/deps/hax-0.4.1           git tag hax-lib-v0.4.1, built by its setup.sh
  F*         /root/deps/fstar-v2026.03.24   release binary, the FSTAR_REV of libcrux's CI
  Z3         /root/deps/z3-4.13.3           release binary, the --z3version of libcrux's Makefile
  HACL*      /root/deps/hacl-star-b75b1a4   git, the hacl-star rev in libcrux's flake.lock

Usage: python3 wallet/scripts/libcrux_proofs.py [--admit] [--slow] [--jobs N] [--check MODULE ...]
  --admit  lax mode, as libcrux's CI (every SMT query admitted)
  --jobs   make's parallel jobs (default 4); fewer need less memory
  --slow   also verify SLOW_MODULES (VERIFY_SLOW_MODULES=yes)
  --check  verify these modules of the Makefile's ADMIT_MODULES instead of admitting them
           (e.g. --check Libcrux_ml_kem.Ind_cpa.fst Libcrux_ml_kem.Sampling.fst)
"""

import glob
import hashlib
import json
import os
import re
import subprocess
import sys
import time

DEPS = "/root/deps"
LIBCRUX = f"{DEPS}/libcrux-2433086"
LIBCRUX_COMMIT = "24330863b3d1d4179e4bcea8cef6bf6fa313057e"
HAX = f"{DEPS}/hax-0.4.1"
FSTAR = f"{DEPS}/fstar-v2026.03.24"
Z3 = glob.glob(f"{DEPS}/z3-4.13.3/*/bin")
HACL = f"{DEPS}/hacl-star-b75b1a4"
HACL_COMMIT = "b75b1a44f4663b369209f93fb6b5744b3a6a709b"
OPAMROOT = f"{DEPS}/opam"
MLKEM = f"{LIBCRUX}/libcrux-ml-kem"
EXTRACTION = f"{MLKEM}/proofs/fstar/extraction"
CACHE = f"{LIBCRUX}/.fstar-cache/checked"


def sh(cmd, cwd=None, env=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, env=env, shell=isinstance(cmd, str), capture_output=True, text=True)
    if check and r.returncode != 0:
        sys.exit(f"{cmd} failed:\n{r.stdout}{r.stderr}")
    return r.stdout.strip()


def sha3(data: bytes) -> str:
    return hashlib.sha3_256(data).hexdigest()


def tree_hash(paths):
    h = hashlib.sha3_256()
    for p in sorted(paths):
        h.update(os.path.basename(p).encode() + b"\0")
        h.update(open(p, "rb").read())
    return h.hexdigest()


def env():
    e = dict(os.environ)
    opam_bin = f"{OPAMROOT}/hax/bin"
    e["PATH"] = ":".join([f"{FSTAR}/bin", *Z3, opam_bin, f"{os.environ['HOME']}/.cargo/bin", e["PATH"]])
    e.update({"OPAMROOT": OPAMROOT, "OPAMSWITCH": "hax", "HACL_HOME": HACL, "HAX_HOME": HAX,
              "FSTAR_HOME": FSTAR, "NO_COLOR": "1"})
    return e


def module_list(var, makefile):
    text = open(makefile).read().replace("\\\n", " ")
    out = []
    for m in re.finditer(rf"^{var}\s*\+?=\s*(.*)$", text, re.M):
        out += m.group(1).split()
    return out


def main():
    args = sys.argv[1:]
    jobs = 4
    if "--jobs" in args:
        i = args.index("--jobs")
        jobs = int(args[i + 1])
        del args[i:i + 2]
    admit = "--admit" in args
    slow = "--slow" in args
    check = args[args.index("--check") + 1:] if "--check" in args else []
    e = env()
    root = sh(["git", "rev-parse", "--show-toplevel"])
    assert sh(["git", "-C", LIBCRUX, "rev-parse", "HEAD"]) == LIBCRUX_COMMIT
    assert sh(["git", "-C", HACL, "rev-parse", "HEAD"]) == HACL_COMMIT
    versions = {
        "fstar": sh([f"{FSTAR}/bin/fstar.exe", "--version"], env=e).splitlines(),
        "z3": sh(["z3", "--version"], env=e),
        "cargo_hax": sh(["cargo", "hax", "--version"], cwd=MLKEM, env=e),
        "hax_commit": sh(["git", "-C", HAX, "rev-parse", "HEAD"]),
        "rustc_for_hax": sh(["rustc", "--version"], cwd=HAX, env=e),
        "ocaml": sh(["ocamlc", "--version"], env=e),
    }

    # libcrux's CI: pin hax-lib, then extract.
    sh(["cargo", "update", "hax-lib", "--precise", "0.4.1"], cwd=LIBCRUX, env=e)
    for f in glob.glob(f"{EXTRACTION}/*.fst*"):
        os.remove(f)
    t0 = time.time()
    ex = subprocess.run(["python3", "hax.py", "extract"], cwd=MLKEM, env=e, capture_output=True, text=True)
    extract_s = round(time.time() - t0, 1)
    if ex.returncode != 0:
        sys.exit(f"extraction failed:\n{ex.stdout[-4000:]}{ex.stderr[-4000:]}")
    roots = sorted(os.path.basename(p) for p in glob.glob(f"{EXTRACTION}/*.fst") + glob.glob(f"{EXTRACTION}/*.fsti"))
    lock = open(f"{LIBCRUX}/Cargo.lock", "rb").read()

    # Check, keeping going past failures, from an empty cache.
    sh(["rm", "-rf", f"{LIBCRUX}/.fstar-cache"])
    menv = dict(e)
    if admit:
        menv["OTHERFLAGS"] = "--admit_smt_queries true"
    if slow:
        menv["VERIFY_SLOW_MODULES"] = "yes"
    makefile = f"{EXTRACTION}/Makefile"
    make_args = []
    if check:
        unknown = [m for m in check if m not in module_list("ADMIT_MODULES", makefile)]
        if unknown:
            sys.exit(f"not in ADMIT_MODULES: {unknown}")
        make_args = ["ADMIT_MODULES=" + " ".join(m for m in module_list("ADMIT_MODULES", makefile) if m not in check)]
    t0 = time.time()
    mk = subprocess.run(["make", "-k", f"-j{jobs}", "-C", EXTRACTION, *make_args], env=menv, capture_output=True, text=True)
    prove_s = round(time.time() - t0, 1)
    log = mk.stdout + mk.stderr
    logdir = f"{root}/wallet/target/libcrux-proofs"
    os.makedirs(logdir, exist_ok=True)
    open(f"{logdir}/make.log", "w").write(log)

    admitted = [m for m in module_list("ADMIT_MODULES", makefile) if m not in check]
    slow_modules = module_list("SLOW_MODULES", makefile)
    if not slow:
        admitted += slow_modules
    checked = {os.path.basename(p)[: -len(".checked")] for p in glob.glob(f"{CACHE}/*.checked")}
    per = {}
    for r in roots:
        if r not in checked:
            per[r] = "failed"
        elif admit or r in admitted:
            per[r] = "admitted"
        else:
            per[r] = "verified"
    deps = sorted(checked - set(roots))
    errors = [l for l in log.splitlines() if "* Error " in l or ("*** [" in l and "Error" in l) or "failed {reason-unknown" in l]
    # A process killed for lack of memory is not a proof failure: F* reports a killed Z3 as a parse
    # error of its output, and make reports a killed F* as "Killed".
    kills = [l[:300] for l in log.splitlines()
             if re.match(r"^bash: line \d+: +\d+ Killed", l) or 'Failure("Parse error: </result> not found")' in l]

    payload = {
        "retrieved": sh(["date", "-u", "+%Y-%m-%dT%H:%M:%SZ"]),
        "commit": sh(["git", "rev-parse", "HEAD"], cwd=root),
        "worktree_dirty": bool(sh(["git", "status", "--porcelain", "--untracked-files=no"], cwd=root)),
        "command": " ".join(["python3", "wallet/scripts/libcrux_proofs.py", *sys.argv[1:]]),
        "inputs": {
            "libcrux": {"commit": LIBCRUX_COMMIT, "crate": "libcrux-ml-kem 0.0.12 (.cargo_vcs_info.json)",
                        "source": "https://github.com/cryspen/libcrux"},
            "hacl_star": {"commit": HACL_COMMIT, "why": "the hacl-star rev in libcrux's flake.lock"},
            "tools": versions,
            "cargo_lock_sha3_256": sha3(lock),
            "mode": "lax: every SMT query admitted" if admit else "full, with the Makefile's ADMIT_MODULES"
                    + (f" except {', '.join(check)}" if check else "")
                    + ("" if slow else " and SLOW_MODULES") + " admitted",
            "steps": ["cargo update hax-lib --precise 0.4.1", "python3 hax.py extract (in libcrux-ml-kem)",
                      f"make -k -j{jobs} -C proofs/fstar/extraction" + (" OTHERFLAGS=--admit_smt_queries true" if admit else "")
                      + (" VERIFY_SLOW_MODULES=yes" if slow else "") + "".join(f" '{a}'" for a in make_args)],
        },
        "trusted": {
            "spec": "libcrux's hand-written F* specification, libcrux-ml-kem/proofs/fstar/spec (Spec.MLKEM*), "
                    "which this run does not compare with FIPS 203",
            "interfaces": "extracted as signatures only, so assumed: the platform crate, the SIMD intrinsics "
                          "(libcrux-intrinsics), and ML-KEM's hash functions (SHA-3) behind libcrux_ml_kem::hash_functions",
            "tools": "hax's translation of Rust to F*, F*, Z3, and the hax proof libraries' models of Rust's core library",
        },
        "results": {
            "extraction_seconds": extract_s,
            "extraction_modules": len(roots),
            "extraction_sha3_256": tree_hash(glob.glob(f"{EXTRACTION}/*.fst*")),
            "prove_seconds": prove_s,
            "make_exit": mk.returncode,
            "modules": per,
            "counts": {k: sum(1 for v in per.values() if v == k) for k in ["verified", "admitted", "failed"]},
            "admitted_by_makefile": admitted,
            "dependency_modules_checked": len(deps),
            "error_lines": errors[:200],
            "process_kills": kills,
            "log": {"file": "wallet/target/libcrux-proofs/make.log", "sha3_256": sha3(log.encode()), "lines": log.count("\n")},
        },
        "machine": {"cpu": sh("grep -m1 'model name' /proc/cpuinfo | cut -d: -f2").strip(), "nproc": os.cpu_count()},
    }
    day = payload["retrieved"][:10]
    name = "libcrux-mlkem-fstar" + ("-lax" if admit else "") + ("-checked-admits" if check else "")
    path = f"{root}/bench/results/{day}-{name}.json"
    k = 1
    while os.path.exists(path):
        k += 1
        path = f"{root}/bench/results/{day}-{name}-{k}.json"
    open(path, "w").write(json.dumps(payload, indent=1) + "\n")
    print(path, payload["results"]["counts"], "make exit", mk.returncode)
    if kills:
        print(f"{len(kills)} process(es) killed (see results.process_kills): the failures may not be proof failures")
    sys.exit(0 if mk.returncode == 0 else 1)


if __name__ == "__main__":
    main()
