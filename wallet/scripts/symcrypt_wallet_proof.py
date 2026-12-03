#!/usr/bin/env python3
"""Checks wallet/symcrypt/WalletMlKem1024.lean, the Lean proofs that the wallet's three calls into
SymCrypt (wallet/src/suites/symcrypt.rs) compute FIPS 203's ML-KEM-1024, and records the result in
bench/results/<date>-symcrypt-wallet-lean.json.

The file imports SymCrypt's Lean library, so this runs after wallet/scripts/symcrypt_proofs.py has
built it (same SymCrypt, Aeneas and Lean, in /root/deps). It checks the file with `lake env lean`
from SymCrypt's Lean project, then lists the axioms each of the file's theorems depends on.

Usage: python3 wallet/scripts/symcrypt_wallet_proof.py
"""

import hashlib
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import symcrypt_proofs as sp  # noqa: E402

LEAN_FILE = "wallet/symcrypt/WalletMlKem1024.lean"
RUST_FILE = "wallet/src/suites/symcrypt.rs"
NAMESPACE = "Symcrust.Properties.MLKEM.Wallet"
THEOREMS = ["keygen.spec", "encaps.spec", "decaps.spec", "keycheck_of_wfEncapKey", "no_fips_flag_accepted"]


def main():
    e = sp.env()
    root = sp.sh(["git", "rev-parse", "--show-toplevel"])
    assert sp.sh(["git", "-C", sp.SYMCRYPT, "rev-parse", "HEAD"]) == sp.SYMCRYPT_COMMIT
    assert sp.sh(["git", "-C", sp.AENEAS, "rev-parse", "HEAD"]) == sp.AENEAS_COMMIT
    if not os.path.exists(f"{sp.LEANDIR}/.lake/build/lib/lean/Symcrust.olean"):
        sys.exit("SymCrypt's Lean library is not built: run wallet/scripts/symcrypt_proofs.py first")
    logdir = f"{root}/wallet/target/symcrypt-proofs"
    os.makedirs(logdir, exist_ok=True)

    src = open(f"{root}/{LEAN_FILE}").read()
    probe = f"{logdir}/wallet.lean"
    lines = [src, "", f"open {NAMESPACE} in"]
    lines += [f"#print axioms {NAMESPACE}.{t}" for t in THEOREMS]
    open(probe, "w").write("\n".join(lines) + "\n")
    code, secs, out = sp.run(["lake", "env", "lean", probe], sp.LEANDIR, e, f"{logdir}/wallet.log")

    axioms = {}
    for b in re.split(r"(?m)^(?=')", out):
        m = re.match(r"'([^']+)' depends on axioms: \[(.*?)\]", b, re.S)
        if m:
            names = [a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()]
            axioms[m.group(1)] = {"kernel": sorted(a for a in names if a in sp.KERNEL_AXIOMS),
                                  "other": sorted(a for a in names if a not in sp.KERNEL_AXIOMS)}
        m = re.match(r"'([^']+)' does not depend on any axioms", b)
        if m:
            axioms[m.group(1)] = {"kernel": [], "other": []}
    messages = [l for l in out.splitlines() if re.match(r"^\S+:\d+:\d+: (error|warning)", l)]
    every = sorted({a for v in axioms.values() for a in v["other"]})
    # Lean 4.31 records each native_decide and bv_decide result as an axiom named
    # <decl>._native.<tactic>.ax_<n>: the compiled evaluation of a decidable proposition.
    native = [a for a in every if "._native." in a]
    groups = {
        "native_computation": {t: sum(1 for a in native if f"._native.{t}." in a)
                               for t in sorted({a.split("._native.")[1].split(".")[0] for a in native})},
        "assumed": [a for a in every if "._native." not in a],
    }

    payload = {
        "retrieved": sp.sh(["date", "-u", "+%Y-%m-%dT%H:%M:%SZ"]),
        "commit": sp.sh(["git", "rev-parse", "HEAD"], cwd=root),
        "worktree_dirty": bool(sp.sh(["git", "status", "--porcelain", "--untracked-files=no"], cwd=root)),
        "command": " ".join(["python3", "wallet/scripts/symcrypt_wallet_proof.py", *sys.argv[1:]]),
        "inputs": {
            "lean_file": {"path": LEAN_FILE, "sha3_256": sp.sha3(src.encode())},
            "rust_file": {"path": RUST_FILE, "sha3_256": sp.sha3(open(f"{root}/{RUST_FILE}", "rb").read())},
            "symcrypt": {"commit": sp.SYMCRYPT_COMMIT, "branch": "feature/verifiedcrypto",
                         "source": "https://github.com/microsoft/SymCrypt"},
            "aeneas": {"commit": sp.AENEAS_COMMIT, "source": "https://github.com/AeneasVerif/aeneas"},
            "tools": {"lean": sp.sh(["lean", "--version"], cwd=sp.LEANDIR, env=e)},
            "steps": [f"lake env lean {LEAN_FILE} (from SymCRust/lean, after its lake build), "
                      "followed by #print axioms for each theorem"],
        },
        "trusted": {
            "transcription": "that keygen, encaps and decaps in the Lean file are what rustc makes of the "
                             "functions of the same name in the Rust file: they are written by hand, in the "
                             "shape Aeneas gives SymCrypt's workflows (Code/Funs.lean, mlkem.workflow.*), "
                             "not produced by Charon and Aeneas",
            "symcrypt": "everything symcrypt_proofs.py's record lists as trusted for SymCrypt's own proofs",
            "assumed": "the axioms under results.axiom_groups.assumed: SymCrypt's Rust functions that Aeneas "
                       "leaves opaque (allocation, constant-time compare and copy, wipe, CPU features, the build "
                       "target) and the specs SymCrypt states for them (Symcrust/Properties/Axioms, "
                       "Properties/MLKEM/Axioms)",
            "wallet_symbols": "two of those opaque functions call symbols the wallet defines in symcrypt.rs: "
                              "wipe_slice calls SymCryptWipe, which writes zeros, as common.wipe_slice.spec "
                              "assumes for integer buffers; cpu_features_present reads "
                              "SymCryptCpuFeaturesNeverPresent and g_SymCryptCpuFeaturesNotPresent, which say every "
                              "feature is present. Its spec leaves the answer arbitrary (featurePresent), so the "
                              "proofs cover both answers; ML-KEM asks only for SSE2 (x86-64) and NEON (AArch64), "
                              "which those targets always have",
            "native_computation": "the Lean compiler and runtime, for the results under "
                                  "results.axiom_groups.native_computation",
            "not_covered": "the wallet's other code: ek_valid and dk_valid, and the callers in suites/mlkem1024.rs",
        },
        "results": {
            "exit": code,
            "seconds": secs,
            "messages": messages[:50],
            "axioms": axioms,
            "non_kernel_axioms_union": every,
            "axiom_groups": groups,
            "sorry": [t for t, v in axioms.items() if "sorryAx" in v["other"]],
            "log": {"file": "wallet/target/symcrypt-proofs/wallet.log", "sha3_256": sp.sha3(out.encode()),
                    "lines": out.count("\n")},
        },
        "machine": {"cpu": sp.sh("grep -m1 'model name' /proc/cpuinfo | cut -d: -f2").strip(),
                    "nproc": os.cpu_count()},
    }
    day = payload["retrieved"][:10]
    path = f"{root}/bench/results/{day}-symcrypt-wallet-lean.json"
    k = 1
    while os.path.exists(path):
        k += 1
        path = f"{root}/bench/results/{day}-symcrypt-wallet-lean-{k}.json"
    if "--no-record" not in sys.argv:
        open(path, "w").write(json.dumps(payload, indent=1, ensure_ascii=False) + "\n")
        print(path)
    print(json.dumps({"exit": code, "seconds": secs, "axiom_groups": groups,
                      "sorry": payload["results"]["sorry"], "messages": messages}, indent=1))
    sys.exit(0 if code == 0 and not messages and not payload["results"]["sorry"] else 1)


if __name__ == "__main__":
    main()
