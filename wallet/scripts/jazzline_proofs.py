#!/usr/bin/env python3
"""Re-checks the Jazzline artifact's X-Wing (ACM CCS 2025, "Jazzline: Composable CryptoLine functional
correctness proofs for Jasmin programs", Zenodo 10.5281/zenodo.16604164) and records the result in
bench/results/<date>-jazzline-xwing.json.

Nothing of the artifact is copied into this repository: its X-Wing, ML-KEM and Keccak code carry no
license. The script unpacks the Zenodo tarball afresh into /root/deps/jazzline-work and runs:
  inventory   which EasyCrypt files each X-Wing proof loads, and the `admit`, `admitted` and `axiom`
              in them, with the lemmas they sit in. A lemma ending `admitted (* Proven by Cryptoline *)`
              is an obligation the artifact discharges with CryptoLine (the `cryptoline` step)
  jasmin      compiles X-Wing's jkem.jazz with the artifact's Jasmin and compares the assembly and the
              EasyCrypt extraction with the shipped jkem.s and extraction/xkem_avx2.ec
  test        builds the artifact's C test (test_kem.c, the draft's first test vector) on that assembly
  cryptoline  regenerates the X25519 CryptoLine models from the annotated Jasmin (jazz2cl), compares
              them with the shipped ones, checks each with `cv`, and compares the EasyCrypt files that
              state those models' semantics with the copies X-Wing's proof loads
  easycrypt   `easycrypt runtest tests.config xwing`, the artifact's check of X-Wing's proofs

Tools, all outside the repository (built by /root/deps/jazzline-tools/*.sh):
  Jasmin      the artifact's own jasmin/ (Jazzline's fork, with jazz2cl), Coq 8.19.2, mathcomp 2.2.0
  EasyCrypt   r2026.07, in the opam switch `easycrypt-r2026.07` (see EASYCRYPT_REF below; the
              Dockerfile names 0df85113 but builds from a tarball the artifact does not ship)
  CryptoLine  9c8f696 (the Dockerfile clones HEAD; this is the last commit before the artifact's date),
              Boolector 3.2.4, Singular 4.4.0p7 (CryptoLine's install scripts), in the opam switch `cryptoline`
  provers     the Dockerfile's, under the versioned names it installs them as: Alt-Ergo 2.4.2 and 2.5.2 (each
              in its own opam switch on the system OCaml, as the Dockerfile does), CVC4 1.8, CVC5 1.0.6,
              Z3 4.8.17 and 4.12.6. xwing/easycrypt.project names Alt-Ergo 2.4, CVC4 1.8, CVC5 1.0 and Z3 4.12;
              the Jasmin library's eclib/easycrypt.project names Z3 4.8 and Alt-Ergo 2.5

Usage: python3 wallet/scripts/jazzline_proofs.py [--only STEP ...] [--no-record]
"""

import collections
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

DEPS = "/root/deps"
TARBALL = f"{DEPS}/jazzline-artifact/ccs25-jazzline.tar.bz2"
TARBALL_SHA256 = "797d8257cf43070c5cc14edf68383a293eb437df217b95506376258f5de067cf"
TARBALL_MD5 = "5a9e572bc79d6c78df185fda47b6d8b6"  # Zenodo's checksum for the file
WORK = f"{DEPS}/jazzline-work"
TOOLS = f"{DEPS}/jazzline-tools"
OPAMROOT = f"{DEPS}/opam-jazzline"
JASMIN = f"{DEPS}/jazzline-build/jasmin"
# The Dockerfile's EASYCRYPT_COMMIT is 0df85113 (May 2024), but it builds EasyCrypt from an
# easycrypt.tar.gz the artifact does not ship, and 0df85113 cannot parse the `bind` command of
# specs/common/bindings.ec (bench/results/2026-12-03-jazzline-xwing-2.json). r2026.07 is EasyCrypt's
# first release with `bind`; it is built in its own opam switch (setup-easycrypt-2026.sh). It parses
# `bind bitstring` but not the file's `bind circuit OP "NAME".`: every public EasyCrypt commit with
# circuits writes `bind circuit OP <- "NAME"` (bada5a02, the first), and the releases add
# `from "FILE"`. Set JAZZLINE_EASYCRYPT_SWITCH=jazzline JAZZLINE_EASYCRYPT_REF=0df85113... for the
# Dockerfile's.
EASYCRYPT_SWITCH = os.environ.get("JAZZLINE_EASYCRYPT_SWITCH", "easycrypt-r2026.07")
EASYCRYPT_REF = os.environ.get("JAZZLINE_EASYCRYPT_REF", "r2026.07")
CRYPTOLINE_COMMIT = "9c8f696901156700bade9358a566840ac0424a9f"
PROVERS = f"{TOOLS}/bin"  # alt-ergo-2.4.2, cvc4-1.8, ... (setup-provers.sh, setup.sh)
PROVER_NAMES = ["alt-ergo-2.4.2", "alt-ergo-2.5.2", "cvc4-1.8", "cvc5-1.0.6", "z3-4.8.17", "z3-4.12.6"]
STEPS = ["inventory", "jasmin", "test", "cryptoline", "easycrypt"]
XWING_PROOFS = ["proof/X-Wing-Correction-Proof.ec", "proof/XWing_keccak_avx2.ec",
                "proof/X-Wing-Classical.ec", "proof/X-Wing-PQ.ec"]
# The EasyCrypt files that state the CryptoLine models' semantics, in the examples and in X-Wing's proof.
CL_EXTRACTIONS = [
    ("x25519_mulx/mul_x25519.ec", "Mul4MulxExtracted.ec"), ("x25519_mulx/sqr_x25519.ec", "Sqr4MulxExtracted.ec"),
    ("x25519_mulx/mula24_x25519.ec", "Mul4_a24MulxExtracted.ec"), ("x25519_ref/add_x25519.ec", "Add4Extracted.ec"),
    ("x25519_ref/sub_x25519.ec", "Sub4Extracted.ec"), ("x25519_ref/mul_x25519.ec", "Mul4RefExtracted.ec"),
    ("x25519_ref/srq_x25519.ec", "Sqr4RefExtracted.ec"), ("x25519_ref/mula24_x25519.ec", "Mul4_a24RefExtracted.ec"),
    ("x25519_ref/tobytes_0_p.ec", "CommonToBytes_0p.ec"), ("x25519_ref/tobytes_p_2_255.ec", "CommonToBytes_p2_255.ec"),
    ("x25519_ref/tobytes_2_255_2p.ec", "CommonToBytes_2_2552p.ec"),
    ("x25519_ref/tobytes_2p_2_256.ec", "CommonToBytes_2p2_256.ec"),
]


def sh(cmd, cwd=None, env=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, env=env, shell=isinstance(cmd, str), capture_output=True, text=True,
                       stdin=subprocess.DEVNULL)
    if check and r.returncode != 0:
        sys.exit(f"{cmd} failed:\n{r.stdout[-3000:]}{r.stderr[-3000:]}")
    return r.stdout.strip()


def run(cmd, cwd, env, log=None):
    t0 = time.time()
    r = subprocess.run(cmd, cwd=cwd, env=env, shell=isinstance(cmd, str), capture_output=True, text=True,
                       stdin=subprocess.DEVNULL)
    out = r.stdout + r.stderr
    if log:
        open(log, "w").write(out)
    return r.returncode, round(time.time() - t0, 1), out


def sha3(data: bytes) -> str:
    return hashlib.sha3_256(data).hexdigest()


def sha3_file(path):
    return sha3(open(path, "rb").read())


def env():
    e = dict(os.environ)
    sw = f"{OPAMROOT}/jazzline"
    e["PATH"] = ":".join([PROVERS, f"{JASMIN}/compiler", f"{TOOLS}/local/bin", f"{sw}/bin",
                          f"{OPAMROOT}/cryptoline/bin", e["PATH"]])
    e.update({"OPAMROOT": OPAMROOT, "OPAM_SWITCH_PREFIX": sw, "CAML_LD_LIBRARY_PATH": f"{sw}/lib/stublibs",
              "OCAMLPATH": f"{sw}/lib", "LD_LIBRARY_PATH": f"{TOOLS}/local/lib:" + e.get("LD_LIBRARY_PATH", ""),
              "HOME": f"{WORK}/home"})
    return e


# ---------------------------------------------------------------- inventory

def strip_comments(t):
    """Blank out EasyCrypt comments, which nest, keeping every offset and newline."""
    out, depth, i, n = [], 0, 0, len(t)
    while i < n:
        if t.startswith("(*", i):
            depth, i = depth + 1, i + 2
            out.append("  ")
        elif depth and t.startswith("*)", i):
            depth, i = depth - 1, i + 2
            out.append("  ")
        else:
            out.append(t[i] if depth == 0 or t[i] == "\n" else " ")
            i += 1
    return "".join(out)


def ec_index(root):
    """Theory name -> file, from easycrypt.project's idirs (one directory) and rdirs (recursive)."""
    dirs = []
    for l in open(f"{root}/easycrypt.project"):
        m = re.match(r"\s*(idirs|rdirs)\s*=\s*(?:(\w+):)?(\S+)", l)
        if m:
            dirs.append((m.group(1) == "rdirs", m.group(2), os.path.join(root, m.group(3))))
    index = {}
    for rec, ns, d in dirs:
        walk = os.walk(d) if rec else [(d, [], os.listdir(d) if os.path.isdir(d) else [])]
        for r, _, fs in walk:
            for f in sorted(fs):
                if f.endswith((".ec", ".eca")):
                    name = f.rsplit(".", 1)[0]
                    index.setdefault((ns, name), os.path.join(r, f))
                    index.setdefault((None, name), os.path.join(r, f))
    return index


DECL = re.compile(r"(?m)^\s*(?:local\s+|declare\s+)*(?:lemma|equiv|hoare|phoare|op|pred)\s+([\w']+)")
AXIOM = re.compile(r"(?m)^\s*(?:local\s+|declare\s+)*axiom\s+([\w']+)")


def closure(root, index, target):
    seen, todo, outside = set(), [os.path.join(root, target)], set()
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        t = strip_comments(open(p, errors="replace").read())
        for m in re.finditer(r"(?:from\s+(\w+)\s+)?require\s+(?:import\s+|export\s+)?([^.]*)\.", t):
            for name in m.group(2).split():
                if name in ("import", "export"):
                    continue
                q = index.get((m.group(1), name)) or index.get((None, name))
                if q:
                    todo.append(q)
                else:
                    outside.add(name)  # EasyCrypt's standard library
    return seen, outside


def scan(root, path):
    raw = open(path, errors="replace").read()
    t = strip_comments(raw)
    decls = [(m.start(), m.group(1)) for m in DECL.finditer(t)]
    line = lambda pos: t.count("\n", 0, pos) + 1
    admits = []
    for m in re.finditer(r"\b(admit|admitted)\b", t):
        name = max((d for d in decls if d[0] < m.start()), default=(0, "?"))[1]
        kind = "cryptoline" if re.match(r"\s*\(\*\s*Proven by Cryptoline", raw[m.end():m.end() + 80], re.I) \
            else m.group(1)
        admits.append({"line": line(m.start()), "in": name, "kind": kind})
    axioms = [{"line": line(m.start()), "name": m.group(1)} for m in AXIOM.finditer(t)]
    return admits, axioms


def inventory(xw):
    index = ec_index(xw)
    out = {}
    for target in XWING_PROOFS:
        files, outside = closure(xw, index, target)
        per_file = {}
        for p in sorted(files):
            admits, axioms = scan(xw, p)
            if admits or axioms:
                per_file[os.path.relpath(p, xw)] = {"admits": admits, "axioms": axioms}
        kinds = collections.Counter(a["kind"] for v in per_file.values() for a in v["admits"])
        lemmas = collections.defaultdict(set)
        for f, v in per_file.items():
            for a in v["admits"]:
                lemmas["cryptoline" if a["kind"] == "cryptoline" else "unproved"].add((f, a["in"]))
        out[target] = {
            "files_loaded": len(files),
            "standard_library_theories": sorted(outside),
            "admit_steps": dict(kinds),
            "lemmas_unproved": len(lemmas["unproved"]),
            "lemmas_discharged_by_cryptoline": len(lemmas["cryptoline"]),
            "axioms": sum(len(v["axioms"]) for v in per_file.values()),
            "unproved_by_file": {f: sorted({n for g, n in lemmas["unproved"] if g == f})
                                 for f in sorted({g for g, _ in lemmas["unproved"]})},
            "files": per_file,
        }
    return out


# ---------------------------------------------------------------- main

def main():
    only = sys.argv[sys.argv.index("--only") + 1:] if "--only" in sys.argv else STEPS
    only = [s for s in only if not s.startswith("--")]
    root = sh(["git", "rev-parse", "--show-toplevel"])
    tar = open(TARBALL, "rb").read()
    assert hashlib.sha256(tar).hexdigest() == TARBALL_SHA256
    assert hashlib.md5(tar).hexdigest() == TARBALL_MD5
    logdir = f"{root}/wallet/target/jazzline-proofs"
    os.makedirs(logdir, exist_ok=True)

    # A fresh copy: EasyCrypt and the Makefiles write caches and outputs next to the sources.
    shutil.rmtree(WORK, ignore_errors=True)
    os.makedirs(f"{WORK}/home")
    sh(["tar", "-xjf", TARBALL, "-C", WORK])
    art = f"{WORK}/ccs25-jazzline"
    sh(["tar", "-xzf", f"{art}/xwing.tar.gz", "-C", WORK])
    sh(["tar", "-xzf", f"{art}/examples.tar.gz", "-C", WORK])
    xw, ex = f"{WORK}/xwing", f"{WORK}/examples"
    e = env()
    results, tools = {}, {}

    if "inventory" in only:
        results["inventory"] = inventory(xw)
        cl = f"{xw}/x25519/proof/crypto_scalarmult/curve25519/amd64/cryptoline_extraction"
        body = lambda p: open(p).read().split("\nmodule M", 1)[1]
        results["cryptoline_extractions_match_examples"] = {
            b: body(f"{ex}/{a}") == body(f"{cl}/{b}") for a, b in CL_EXTRACTIONS}

    avx2 = f"{xw}/src/crypto_kem/xwing/amd64/avx2"
    inc = ["-I", f"Kyber:{xw}/ml-kem/code/jasmin/", "-I", f"Keccak:{xw}/keccak/src/amd64/",
           "-I", f"formosa25519:{xw}/x25519/src/"]
    if "jasmin" in only or "test" in only:
        tools["jasminc"] = sh(["jasminc", "-version"], env=e)
        shipped = open(f"{avx2}/jkem.s").read()
        code, secs, out = run(["jasminc", "-lazy-regalloc", "-o", f"{WORK}/jkem.s", *inc, f"{avx2}/jkem.jazz"],
                              avx2, e, f"{logdir}/jasminc.log")
        built = open(f"{WORK}/jkem.s").read() if code == 0 else ""
        ec_code, ec_secs, ec_out = run(
            ["jasminc", f"{avx2}/jkem.jazz", "-oec", f"{WORK}/xkem_avx2.ec",
             "-ec", "jade_kem_xwing_xwing_amd64_avx2_keypair_derand",
             "-ec", "jade_kem_xwing_xwing_amd64_avx2_enc_derand", "-ec", "jade_kem_xwing_xwing_amd64_avx2_dec", *inc],
            f"{avx2}/extraction", e, f"{logdir}/jasminc-ec.log")
        ec_built = open(f"{WORK}/xkem_avx2.ec").read() if ec_code == 0 else ""
        ec_shipped = open(f"{avx2}/extraction/xkem_avx2.ec").read()
        results["jasmin"] = {
            "exit": code, "seconds": secs, "same_as_shipped_jkem_s": built == shipped,
            "jkem_s": {"shipped_sha3_256": sha3(shipped.encode()), "built_sha3_256": sha3(built.encode())},
            "extraction": {"exit": ec_code, "seconds": ec_secs, "same_as_shipped_xkem_avx2_ec": ec_built == ec_shipped,
                           "shipped_sha3_256": sha3(ec_shipped.encode()), "built_sha3_256": sha3(ec_built.encode())},
        }

    if "test" in only:
        tools["cc"] = sh(["cc", "--version"], env=e).splitlines()[0]
        code, secs, out = run(["cc", "-O2", "-Wa,--noexecstack", "-o", f"{WORK}/test_kem", f"{avx2}/test/test_kem.c", f"{WORK}/jkem.s"],
                              f"{avx2}/test", e)
        t_code, t_secs, t_out = run([f"{WORK}/test_kem"], f"{avx2}/test", e, f"{logdir}/test_kem.log") \
            if code == 0 else (None, 0, out)
        # test_kem prints "ok!" or "BAD!" for each of four checks and exits 0 either way.
        oks = re.findall(r"(?m)^(pk|ct|ss \(decaps\)|ss decaps = ss encaps) ok!$", t_out)
        results["test"] = {"build_exit": code, "exit": t_code, "checks_ok": oks,
                           "passed": t_code == 0 and len(oks) == 4 and "BAD" not in t_out and "error" not in t_out,
                           "output": [l for l in t_out.splitlines() if l.strip()][:12]}

    if "cryptoline" in only:
        tools["cryptoline_commit"] = sh(["git", "-C", f"{TOOLS}/cryptoline", "rev-parse", "HEAD"])
        assert tools["cryptoline_commit"] == CRYPTOLINE_COMMIT
        tools["boolector"] = sh(["boolector", "--version"], env=e)
        tools["singular"] = sh("Singular --version | head -1", env=e)
        checks = []
        regen = f"{WORK}/cl-regenerated"
        os.makedirs(regen, exist_ok=True)
        ok = lambda code, out: code == 0 and bool(re.search(r"(?im)^\s*Verification result:\s*\[OK\]", out))
        for d in ["x25519_ref", "x25519_mulx"]:
            mk = open(f"{ex}/{d}/Makefile").read()
            for jazz, fn, cl in re.findall(r"jazz2cl (\S+\.jazz) -f (\S+) > (\S+\.cl)", mk):
                shipped = open(f"{ex}/{d}/{cl}").read()
                c_code, c_secs, c_out = run(["cv", "-v", cl], f"{ex}/{d}", e, f"{logdir}/cv-{d}-{cl}.log")
                g = subprocess.run(["jazz2cl", jazz, "-f", fn], cwd=f"{ex}/{d}", env=e, capture_output=True, text=True,
                                   stdin=subprocess.DEVNULL)
                row = {"dir": d, "model": cl, "function": fn,
                       "shipped": {"cv_exit": c_code, "cv_seconds": c_secs, "cv_verified": ok(c_code, c_out),
                                   "cv_result": [l for l in c_out.splitlines() if "result" in l.lower()][-1:]},
                       "jazz2cl_exit": g.returncode,
                       "regenerated_same_as_shipped": g.returncode == 0 and g.stdout == shipped}
                if g.returncode == 0:
                    path = f"{regen}/{d}-{cl}"
                    open(path, "w").write(g.stdout)
                    r_code, r_secs, r_out = run(["cv", "-v", path], f"{ex}/{d}", e, f"{logdir}/cv-regenerated-{d}-{cl}.log")
                    row["regenerated"] = {"cv_exit": r_code, "cv_seconds": r_secs, "cv_verified": ok(r_code, r_out),
                                          "lines": g.stdout.count("\n"), "shipped_lines": shipped.count("\n")}
                else:
                    row["jazz2cl_error"] = [l for l in (g.stdout + g.stderr).splitlines() if l.strip()][-2:]
                checks.append(row)
        results["cryptoline"] = checks

    if "easycrypt" in only:
        sw = f"{OPAMROOT}/{EASYCRYPT_SWITCH}"
        e = dict(e, PATH=f"{PROVERS}:{sw}/bin:" + e["PATH"], OPAM_SWITCH_PREFIX=sw, OCAMLPATH=f"{sw}/lib",
                 CAML_LD_LIBRARY_PATH=f"{sw}/lib/stublibs")
        pin = sh(f"opam pin list --switch={EASYCRYPT_SWITCH} | grep '^easycrypt'", env=e)
        tools["easycrypt_switch"] = EASYCRYPT_SWITCH
        tools["easycrypt_pin"] = pin
        tools["easycrypt_commit"] = sh(["git", "-C", f"{TOOLS}/easycrypt", "rev-parse", EASYCRYPT_REF + "^{commit}"])
        tools["easycrypt"] = sh("easycrypt config 2>&1 | head -12", env=e)
        tools["why3"] = sh("why3 --version 2>&1", env=e)
        tools["provers"] = {p: sh(f"{p} --version 2>&1 | head -1", env=e) for p in PROVER_NAMES}
        w_code, _, w_out = run(["easycrypt", "why3config"], xw, e, f"{logdir}/why3config.log")
        code, secs, out = run(["easycrypt", "runtest", "-jobs", "2", "tests.config", "xwing"], xw, e,
                              f"{logdir}/easycrypt.log")
        files = {}
        for mark, f in re.findall(r"(?m)^\[(.)\] \[\d+/\d+\] \[[^\]]*\] (\S+)$", out):
            files[f] = {"✓": "checked", "✗": "failed"}.get(mark, mark)
        results["easycrypt"] = {"why3config_exit": w_code, "exit": code, "seconds": secs, "files": files,
                                "messages": [l[:600] for l in out.splitlines() if re.match(r"\[[✗ϟ]\] proof/\S+: ", l)],
                                "log": {"file": "wallet/target/jazzline-proofs/easycrypt.log",
                                        "sha3_256": sha3(out.encode()), "lines": out.count("\n")}}

    payload = {
        "retrieved": sh(["date", "-u", "+%Y-%m-%dT%H:%M:%SZ"]),
        "commit": sh(["git", "rev-parse", "HEAD"], cwd=root),
        "worktree_dirty": bool(sh(["git", "status", "--porcelain", "--untracked-files=no"], cwd=root)),
        "command": " ".join([*(f"{k}={os.environ[k]}" for k in sorted(os.environ) if k.startswith("JAZZLINE_")),
                             "python3", "wallet/scripts/jazzline_proofs.py", *sys.argv[1:]]),
        "inputs": {
            "artifact": {"doi": "10.5281/zenodo.16604164", "file": "ccs25-jazzline.tar.bz2",
                         "sha256": TARBALL_SHA256, "md5": TARBALL_MD5,
                         "paper": "Jazzline: Composable CryptoLine functional correctness proofs for Jasmin programs, ACM CCS 2025"},
            "steps": only,
            "tools": tools,
        },
        "trusted": {
            "specification": "the artifact's EasyCrypt specifications of X-Wing, ML-KEM, FIPS 202 and X25519 (specs/, CC0)",
            "unproved": "the lemmas under results.inventory.<proof>.unproved_by_file, closed by admit or admitted, and the "
                        "axioms the files loaded state; the inventory reads the files, it does not ask EasyCrypt which "
                        "of them each theorem uses",
            "cryptoline": "for the lemmas marked 'Proven by Cryptoline': cv's verdict on the shipped models, and that "
                          "the EasyCrypt files stating their semantics are what Jazzline's certified translation yields",
            "tools": "the Jasmin compiler (whose translation to assembly is proved in Coq), its extraction to EasyCrypt, "
                     "EasyCrypt and its SMT provers, CryptoLine and its solvers",
        },
        "results": results,
        "machine": {"cpu": sh("grep -m1 'model name' /proc/cpuinfo | cut -d: -f2").strip(), "nproc": os.cpu_count()},
    }
    day = payload["retrieved"][:10]
    path = f"{root}/bench/results/{day}-jazzline-xwing.json"
    k = 1
    while os.path.exists(path):
        k += 1
        path = f"{root}/bench/results/{day}-jazzline-xwing-{k}.json"
    if "--no-record" not in sys.argv:
        open(path, "w").write(json.dumps(payload, indent=1) + "\n")
        print(path)
    brief = {t: {k: v[k] for k in ["files_loaded", "admit_steps", "lemmas_unproved",
                                    "lemmas_discharged_by_cryptoline", "axioms"]}
             for t, v in results.get("inventory", {}).items()}
    print(json.dumps({"inventory": brief, **{k: v for k, v in results.items() if k != "inventory"}}, indent=1)[:6000])


if __name__ == "__main__":
    main()
