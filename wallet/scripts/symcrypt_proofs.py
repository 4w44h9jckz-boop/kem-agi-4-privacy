#!/usr/bin/env python3
"""Re-checks SymCrypt's Lean proofs of its Rust ML-KEM and SHA-3, and records the result in
bench/results/<date>-symcrypt-mlkem-lean.json.

SymCrypt published these proofs on its feature/verifiedcrypto branch (commit c2e575a, "Publish
ML-KEM and SHA3 proofs"). The Rust in SymCRust/src was translated to Lean by Charon and Aeneas
(SymCRust/lean/Symcrust/Code, committed with the Rust), and SymCRust/lean/Symcrust/Properties
proves each public function against a Lean transcription of FIPS 203 and FIPS 202
(SymCRust/lean/Spec). This script follows README-VERIFIEDCRYPTO.md section 4, step (0), the
"proof-only audit": it rebuilds every proof from the committed Code/, from an empty build
directory, then lists the axioms each top-level theorem depends on (`#print axioms`), runs the
Lean specification on the CAVP/ACVP vectors (`lake exe mlKemTests`), and lists the axioms,
`sorry`s and `native_decide`s in the Lean sources. It does not re-run the extraction (step 1),
so it relies on Code/ being the translation of src/ as committed; --extract is not implemented.

Tools, all outside the repository (nothing of SymCrypt, Aeneas or Lean is copied in):
  SymCrypt   /root/deps/symcrypt-c2e575a   git, commit c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be
  Aeneas     /root/deps/aeneas             git, commit d71d2e3f2cb763f7faf15ab606ac9cf32da8dead
                                           (the Aeneas commit in Code/EXTRACTION.md; its Lean
                                           library, backends/lean, is what the lakefile requires)
  Lean       leanprover/lean4:v4.31.0      the release tarball, linked into elan
  Mathlib and the other Lean packages at the revisions in SymCRust/lean/lake-manifest.json;
  `lake exe cache get` downloads Mathlib's prebuilt .olean files, as the README does.

Usage: python3 wallet/scripts/symcrypt_proofs.py
"""

import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

DEPS = "/root/deps"
SYMCRYPT = f"{DEPS}/symcrypt-c2e575a"
SYMCRYPT_COMMIT = "c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be"
AENEAS = f"{DEPS}/aeneas"
AENEAS_COMMIT = "d71d2e3f2cb763f7faf15ab606ac9cf32da8dead"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.31.0"
LEAN_TARBALL = f"{DEPS}/lean-4.31.0/lean.tar.zst"
LEAN_TARBALL_URL = "https://github.com/leanprover/lean4/releases/download/v4.31.0/lean-4.31.0-linux.tar.zst"
LEANDIR = f"{SYMCRYPT}/SymCRust/lean"

# The theorems for the functions the wallet calls, and the SHA-3 entry points ML-KEM rests on.
THEOREMS = {
    "Symcrust.Properties.MLKEM": [
        "mlkem.key_set_value.spec",
        "mlkem.key_get_value.spec",
        "mlkem.key_generate.spec",
        "mlkem.encapsulate_ex.spec",
        "mlkem.encapsulate.spec",
        "mlkem.decapsulate.spec",
    ],
    "symcrust.sha3.sha3_variants": ["OneShotSha3.hash.spec"],
    "symcrust.sha3.shake_variants": ["OneShotShake.xof.spec"],
}
KERNEL_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sh(cmd, cwd=None, env=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, env=env, shell=isinstance(cmd, str), capture_output=True, text=True)
    if check and r.returncode != 0:
        sys.exit(f"{cmd} failed:\n{r.stdout}{r.stderr}")
    return r.stdout.strip()


def sha3(data: bytes) -> str:
    return hashlib.sha3_256(data).hexdigest()


def tree_hash(root, pattern):
    h = hashlib.sha3_256()
    paths = sorted(glob.glob(f"{root}/{pattern}", recursive=True))
    for p in paths:
        if os.path.isfile(p):
            h.update(os.path.relpath(p, root).encode() + b"\0")
            h.update(open(p, "rb").read())
    return h.hexdigest(), sum(1 for p in paths if os.path.isfile(p))


def env():
    e = dict(os.environ)
    e["PATH"] = f"{os.environ['HOME']}/.elan/bin:" + e["PATH"]
    e["NO_COLOR"] = "1"
    return e


def run(cmd, cwd, e, log):
    t0 = time.time()
    r = subprocess.run(cmd, cwd=cwd, env=e, capture_output=True, text=True)
    out = r.stdout + r.stderr
    open(log, "w").write(out)
    return r.returncode, round(time.time() - t0, 1), out


def inventory():
    """Axioms, sorry, admit and native_decide in the Lean sources the build uses."""
    roots = {
        "symcrypt": (LEANDIR, ["Symcrust/**/*.lean", "Spec/**/*.lean", "Intrinsics/**/*.lean",
                                "Symcrust.lean", "Spec.lean", "Intrinsics.lean", "MLKEM.lean", "SHA3.lean"]),
        "aeneas_lean_library": (f"{AENEAS}/backends/lean", ["Aeneas/**/*.lean", "Aeneas.lean"]),
    }
    ax = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*axiom\s+([^\s:({\[]+)")
    out = {}
    for key, (root, pats) in roots.items():
        files = sorted({p for pat in pats for p in glob.glob(f"{root}/{pat}", recursive=True)})
        axioms, sorry, native = [], [], 0
        for p in files:
            rel = os.path.relpath(p, root)
            text = open(p).read()
            # Drop block and line comments before looking for sorry.
            code = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
            for i, l in enumerate(code.splitlines(), 1):
                l = l.split("--", 1)[0]
                m = ax.match(l)
                if m:
                    axioms.append(f"{rel}: {m.group(1)}")
                if re.search(r"\bsorry\b|\badmit\b", l):
                    sorry.append(f"{rel}:{i}")
                native += len(re.findall(r"\bnative_decide\b", l))
        out[key] = {"files": len(files), "axioms": axioms, "sorry_or_admit": sorry, "native_decide": native}
    return out


def main():
    if "--extract" in sys.argv:
        sys.exit("--extract (re-running Charon and Aeneas) is not implemented")
    e = env()
    root = sh(["git", "rev-parse", "--show-toplevel"])
    assert sh(["git", "-C", SYMCRYPT, "rev-parse", "HEAD"]) == SYMCRYPT_COMMIT
    assert sh(["git", "-C", AENEAS, "rev-parse", "HEAD"]) == AENEAS_COMMIT
    assert open(f"{LEANDIR}/lean-toolchain").read().strip() == LEAN_TOOLCHAIN
    dirty = sh(["git", "-C", SYMCRYPT, "status", "--porcelain", "--untracked-files=no"])
    if dirty:
        sys.exit(f"the SymCrypt checkout has local changes:\n{dirty}")
    logdir = f"{root}/wallet/target/symcrypt-proofs"
    os.makedirs(logdir, exist_ok=True)
    versions = {
        "lean": sh(["lean", "--version"], cwd=LEANDIR, env=e),
        "lake": sh(["lake", "--version"], cwd=LEANDIR, env=e),
        "lean_tarball": {"url": LEAN_TARBALL_URL, "sha256": hashlib.sha256(open(LEAN_TARBALL, "rb").read()).hexdigest()},
    }
    extraction_md = open(f"{LEANDIR}/Symcrust/Code/EXTRACTION.md").read()

    # From an empty build directory, for SymCrypt's library and Aeneas's.
    for d in [f"{LEANDIR}/.lake/build", f"{AENEAS}/backends/lean/.lake/build"]:
        shutil.rmtree(d, ignore_errors=True)
    steps = {}
    for name, cmd in [("cache_get", ["lake", "exe", "cache", "get"]),
                      ("build", ["lake", "build"]),
                      ("spec_vectors", ["lake", "exe", "mlKemTests"])]:
        code, secs, out = run(cmd, LEANDIR, e, f"{logdir}/{name}.log")
        steps[name] = {"command": " ".join(cmd), "exit": code, "seconds": secs,
                       "log": {"file": f"wallet/target/symcrypt-proofs/{name}.log", "sha3_256": sha3(out.encode()),
                               "lines": out.count("\n")},
                       "tail": out.strip().splitlines()[-15:]}
        print(name, code, secs, flush=True)
        if name == "build" and code != 0:
            break
    build_log = open(f"{logdir}/build.log").read()
    # Lean 4.31 quotes the word with backticks: "declaration uses `sorry`".
    sorry_warnings = sorted(set(re.findall(r"^warning: (\S+?:\d+:\d+): declaration uses [`']sorry[`']", build_log, re.M)))
    # The specification's tests print one verdict line per check; keep them, without timings.
    vec_log = open(f"{logdir}/spec_vectors.log").read() if os.path.exists(f"{logdir}/spec_vectors.log") else ""
    vec_lines = [re.sub(r"\s+\d+ ms", "", l).strip() for l in vec_log.splitlines()
                 if re.match(r"^\s*(===|ML-KEM-\d+ KAT|KeyGen:|Encaps|Decaps:|Total:|ByteEncode|NTT|MultiplyNTTs|Appendix)", l)]
    vectors = {"lines": vec_lines,
               "all_passed": "=== All ML-KEM tests passed ===" in vec_log,
               "what": "SymCRust/lean/SpecTests/MLKEM: one CAVP known-answer vector per parameter set for "
                       "KeyGen_internal, Encaps_internal and Decaps, run on the Lean specification, and "
                       "round-trip and constant checks"}
    built = len(re.findall(r"^✔ \[\d+/\d+\] Built ", build_log, re.M))

    # Axioms of the top-level theorems.
    probe = f"{logdir}/axioms.lean"
    lines = ["import Symcrust"]
    for ns, names in THEOREMS.items():
        for n in names:
            lines += [f"open {ns} in", f"#print axioms {n}"]
    open(probe, "w").write("\n".join(lines) + "\n")
    code, secs, out = run(["lake", "env", "lean", probe], LEANDIR, e, f"{logdir}/axioms.log")
    axioms = {}
    blocks = re.split(r"(?m)^(?=')", out)
    for b in blocks:
        m = re.match(r"'([^']+)' depends on axioms: \[(.*?)\]", b, re.S)
        if m:
            names = [a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()]
            axioms[m.group(1)] = {"kernel": sorted(a for a in names if a in KERNEL_AXIOMS),
                                  "other": sorted(a for a in names if a not in KERNEL_AXIOMS)}
        m = re.match(r"'([^']+)' does not depend on any axioms", b)
        if m:
            axioms[m.group(1)] = {"kernel": [], "other": []}
    union = sorted({a for v in axioms.values() for a in v["other"]})

    code_hash, code_files = tree_hash(LEANDIR, "Symcrust/Code/**/*.lean")
    src_hash, src_files = tree_hash(f"{SYMCRYPT}/SymCRust/src", "**/*.rs")
    payload = {
        "retrieved": sh(["date", "-u", "+%Y-%m-%dT%H:%M:%SZ"]),
        "commit": sh(["git", "rev-parse", "HEAD"], cwd=root),
        "worktree_dirty": bool(sh(["git", "status", "--porcelain", "--untracked-files=no"], cwd=root)),
        "command": " ".join(["python3", "wallet/scripts/symcrypt_proofs.py", *sys.argv[1:]]),
        "inputs": {
            "symcrypt": {"commit": SYMCRYPT_COMMIT, "branch": "feature/verifiedcrypto",
                         "source": "https://github.com/microsoft/SymCrypt"},
            "aeneas": {"commit": AENEAS_COMMIT, "source": "https://github.com/AeneasVerif/aeneas",
                       "why": "Code/EXTRACTION.md names it; the lakefile requires its Lean library"},
            "lake_manifest_sha3_256": sha3(open(f"{LEANDIR}/lake-manifest.json", "rb").read()),
            "tools": versions,
            "code_provenance": extraction_md.strip().splitlines()[4:12],
            "lean_code_tree_sha3_256": code_hash, "lean_code_files": code_files,
            "rust_src_tree_sha3_256": src_hash, "rust_src_files": src_files,
            "mode": "proof-only audit (README-VERIFIEDCRYPTO.md section 4 step 0) from an empty build directory; "
                    "Charon and Aeneas not re-run",
        },
        "trusted": {
            "extraction": "that Symcrust/Code is Charon and Aeneas's translation of SymCRust/src as committed "
                          "(not re-run here) and that the translation is faithful, with the Aeneas library's "
                          "model of Rust's standard library",
            "spec": "SymCrypt's Lean transcription of FIPS 203 and FIPS 202 (SymCRust/lean/Spec), which the "
                    "spec_vectors step runs on CAVP/ACVP vectors",
            "intrinsics": "the verify feature replaces SIMD intrinsics by Rust models; Intrinsics/ proves the models "
                          "against axioms transcribed from vendor manuals; production code calls the real intrinsics",
            "tools": "rustc, the Lean kernel, native code run by native_decide and bv_decide, Mathlib's prebuilt .oleans",
            "not_covered": "timing and other side channels (README-VERIFIEDCRYPTO.md section 3)",
        },
        "results": {
            "steps": steps,
            "modules_built": built,
            "declarations_using_sorry": sorry_warnings,
            "spec_vectors": vectors,
            "axioms_of_top_level_theorems": axioms,
            "non_kernel_axioms_union": union,
            "axioms_probe": {"file": "wallet/target/symcrypt-proofs/axioms.lean", "exit": code,
                             "output_sha3_256": sha3(out.encode()),
                             "errors": [l for l in out.splitlines() if "error" in l][:20]},
            "source_inventory": inventory(),
        },
        "machine": {"cpu": sh("grep -m1 'model name' /proc/cpuinfo | cut -d: -f2").strip(), "nproc": os.cpu_count()},
    }
    day = payload["retrieved"][:10]
    path = f"{root}/bench/results/{day}-symcrypt-mlkem-lean.json"
    k = 1
    while os.path.exists(path):
        k += 1
        path = f"{root}/bench/results/{day}-symcrypt-mlkem-lean-{k}.json"
    open(path, "w").write(json.dumps(payload, indent=1, ensure_ascii=False) + "\n")
    print(path)
    print(json.dumps({"steps": {k: (v["exit"], v["seconds"]) for k, v in steps.items()},
                      "sorry": sorry_warnings, "spec_vectors_passed": vectors["all_passed"],
                      "theorems_using_sorryAx": [t for t, v in axioms.items() if "sorryAx" in v["other"]],
                      "non_native_axioms": [a for a in union if "._native." not in a]}, indent=1))


if __name__ == "__main__":
    main()
