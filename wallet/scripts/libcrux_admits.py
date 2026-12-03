#!/usr/bin/env python3
"""Lists what a run of libcrux_proofs.py did not prove, from the extraction and make log that run
left behind, and records it in bench/results/<date>-libcrux-mlkem-fstar-inventory.json.

It refuses to run unless the extraction and the log hash to the values in the run's record, so the
inventory describes that run. It reports:
  - the modules whose check reported an error, with the functions at the error sites, and the
    modules not checked because one they depend on failed
  - the functions whose postcondition is admitted after a panic-freedom check
    (`admit () (* Panic freedom *)`, hax's verification_status(panic_free))
  - the functions checked with every SMT query admitted (`--admit_smt_queries true`)
  - the Makefile's ADMIT_MODULES and SLOW_MODULES
  - the hash functions the specification assumes (`let v_G input = admit()` and the like)
  - the postconditions of the public ML-KEM API and of the multiplexing layer under it

Usage: python3 wallet/scripts/libcrux_admits.py [bench/results/<date>-libcrux-mlkem-fstar.json]
"""

import glob
import hashlib
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import libcrux_proofs as L  # noqa: E402

LET = re.compile(r"^(?:let|let rec|val|and)\s+([A-Za-z_][A-Za-z0-9_']*)")


def enclosing(lines, i):
    """Name of the top-level definition containing line i (0-based)."""
    for j in range(i, -1, -1):
        m = LET.match(lines[j])
        if m:
            return m.group(1)
    return None


def module_of(path):
    return os.path.basename(path)


def main():
    root = L.sh(["git", "rev-parse", "--show-toplevel"])
    recs = sys.argv[1:] or sorted(glob.glob(f"{root}/bench/results/*-libcrux-mlkem-fstar.json"))[-1:]
    rec_path = recs[0]
    rec = json.load(open(rec_path))
    ext = L.EXTRACTION
    if L.tree_hash(glob.glob(f"{ext}/*.fst*")) != rec["results"]["extraction_sha3_256"]:
        sys.exit("the extraction is not the one the record describes")
    log_path = f"{root}/{rec['results']['log']['file']}"
    log = open(log_path).read()
    if L.sha3(log.encode()) != rec["results"]["log"]["sha3_256"]:
        sys.exit("the make log is not the one the record describes")

    # Errors: "* Error N at <file>(line,col-line,col):"
    err = re.compile(r"^\* Error (\d+) at (.+?)\((\d+),\d+-\d+,\d+\):")
    direct = {}
    for l in log.splitlines():
        m = err.match(l)
        if not m:
            continue
        mod = module_of(m.group(2))
        line = int(m.group(3))
        src = m.group(2) if os.path.isabs(m.group(2)) else f"{ext}/{m.group(2)}"
        fn = enclosing(open(src).read().splitlines(), line - 1) if os.path.exists(src) else None
        d = direct.setdefault(mod, {"errors": 0, "functions": set(), "codes": set()})
        d["errors"] += 1
        d["codes"].add(int(m.group(1)))
        if fn:
            d["functions"].add(fn)
    failed = [m for m, s in rec["results"]["modules"].items() if s == "failed"]
    cascade = sorted(m for m in failed if m not in direct)

    panic_free, lax = {}, {}
    for p in sorted(glob.glob(f"{ext}/*.fst")):
        lines = open(p).read().splitlines()
        mod = module_of(p)
        inside = False
        for i, l in enumerate(lines):
            if "admit () (* Panic freedom *)" in l:
                panic_free.setdefault(mod, []).append(enclosing(lines, i))
            if l.startswith("#push-options") and "--admit_smt_queries true" in l:
                inside = True
                continue
            if inside and l.startswith("#pop-options"):
                inside = False
            if inside:
                m = LET.match(l)
                if m:
                    lax.setdefault(mod, []).append(m.group(1))

    spec_utils = f"{L.MLKEM}/proofs/fstar/spec/Spec.Utils.fst"
    assumed = [m.group(1) for m in re.finditer(r"^let (v_[A-Za-z]+)\b[^\n]*=\s*admit\(\)", open(spec_utils).read(), re.M)]

    def post(fsti, name):
        text = open(f"{ext}/{fsti}").read()
        m = re.search(rf"^val {name}\b(.*?)(?=^val |\Z)", text, re.M | re.S)
        if not m:
            return None
        body = "\n".join(l for l in m.group(1).splitlines() if not l.strip().startswith("///")).strip()
        if "Spec.MLKEM" in body.split("Prims.Pure", 1)[-1] and "ensures" in body:
            return "states the FIPS 203 specification (Spec.MLKEM)"
        if body.endswith("(fun _ -> Prims.l_True)"):
            return "True"
        return "other"

    api = {}
    for k in ["512", "768", "1024"]:
        fsti = f"Libcrux_ml_kem.Mlkem{k}.fsti"
        api[f"mlkem{k}"] = {
            f: {"postcondition": post(fsti, f),
                "admitted_after_panic_freedom_check": f in panic_free.get(fsti.replace(".fsti", ".fst"), [])}
            for f in ["generate_key_pair", "encapsulate", "decapsulate"]
        }
    mux = {f: post("Libcrux_ml_kem.Ind_cca.Multiplexing.fsti", f) for f in ["generate_keypair", "encapsulate", "decapsulate"]}

    makefile = f"{ext}/Makefile"
    payload = {
        "retrieved": L.sh(["date", "-u", "+%Y-%m-%dT%H:%M:%SZ"]),
        "commit": L.sh(["git", "rev-parse", "HEAD"], cwd=root),
        "worktree_dirty": bool(L.sh(["git", "status", "--porcelain", "--untracked-files=no"], cwd=root)),
        "command": " ".join(["python3", "wallet/scripts/libcrux_admits.py", *sys.argv[1:]]),
        "inputs": {
            "run_record": os.path.relpath(rec_path, root),
            "run_record_sha3_256": L.sha3(open(rec_path, "rb").read()),
            "extraction_sha3_256": rec["results"]["extraction_sha3_256"],
            "log_sha3_256": rec["results"]["log"]["sha3_256"],
            "libcrux_commit": L.LIBCRUX_COMMIT,
        },
        "results": {
            "failed_with_errors": {m: {"errors": d["errors"], "error_codes": sorted(d["codes"]),
                                       "functions": sorted(d["functions"])} for m, d in sorted(direct.items())},
            "not_checked_because_a_dependency_failed": cascade,
            "postcondition_admitted_after_panic_freedom_check": {m: v for m, v in sorted(panic_free.items())},
            "checked_with_smt_queries_admitted": {m: v for m, v in sorted(lax.items())},
            "counts": {
                "panic_freedom_admits": sum(len(v) for v in panic_free.values()),
                "lax_functions": sum(len(v) for v in lax.values()),
            },
            "admit_modules": L.module_list("ADMIT_MODULES", makefile),
            "slow_modules": L.module_list("SLOW_MODULES", makefile),
            "spec_hash_functions_assumed": {"file": "libcrux-ml-kem/proofs/fstar/spec/Spec.Utils.fst", "names": assumed},
            "public_api_postconditions": api,
            "multiplexing_postconditions": mux,
        },
    }
    day = payload["retrieved"][:10]
    path = f"{root}/bench/results/{day}-libcrux-mlkem-fstar-inventory.json"
    k = 1
    while os.path.exists(path):
        k += 1
        path = f"{root}/bench/results/{day}-libcrux-mlkem-fstar-inventory-{k}.json"
    open(path, "w").write(json.dumps(payload, indent=1) + "\n")
    print(path)
    print(json.dumps({k: payload["results"][k] for k in ["counts", "failed_with_errors", "public_api_postconditions", "multiplexing_postconditions"]}, indent=1))


if __name__ == "__main__":
    main()
