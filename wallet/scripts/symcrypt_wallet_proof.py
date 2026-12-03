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
            "not_covered": "the wallet's other code: ek_valid and dk_valid, the SymCrypt C symbols the wallet "
                           "defines (symcrypt.rs), and the callers in suites/mlkem1024.rs",
        },
        "results": {
            "exit": code,
            "seconds": secs,
            "messages": messages[:50],
            "axioms": axioms,
            "non_kernel_axioms_union": sorted({a for v in axioms.values() for a in v["other"]}),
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
    print(out[-6000:])
    print(json.dumps({"exit": code, "seconds": secs, "axioms": axioms}, indent=1))
    sys.exit(0 if code == 0 else 1)


if __name__ == "__main__":
    main()
