"""Check the Anneal proof of kem-ct's helpers, run the probes, and record the results.

Usage, from the repository root, after `cargo anneal setup`:

    python3 spec/kem/rust/anneal/record.py

The environment variable CARGO_ANNEAL names the cargo-anneal binary (default `cargo-anneal` on
PATH; the record names its version). cargo-anneal finds its toolchain under XDG_CACHE_HOME, as `cargo anneal setup` left it.

It runs `cargo anneal verify` on:
- request.json: `ct::ix`, `ct::ct_div` and `ct::ct_mod` against Spec.lean, with Proof.lean.
  Each check below must pass.
- probe/request-ek-check.json: `gen::mlkem768::ek_check` as the crate is built (panic=unwind)
- probe/request-ek-check-abort.json: the same with panic=abort
- probe/request-helpers.json: `ct::declassified`, `ct::vb` and `ct::wipe`
The probes have a trivial contract and a proof that does not check: capture runs first, and
what it admits or refuses is the result. The record keeps each probe's verdict as Anneal gives it.

Writes bench/results/<date>-kem-ct-anneal.json; exits non-zero if a check fails. Run it on a
committed tree: the record names the commit at the end of the run.
"""
import hashlib, json, os, pathlib, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT / "bench" / "data"))
from _snapshot import write_snapshot  # noqa: E402

anneal = os.environ.get("CARGO_ANNEAL", "cargo-anneal")
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
checks = []


def check(name, ok, detail=""):
    checks.append({"check": name, "pass": bool(ok), **({"detail": detail} if detail else {})})
    print(("ok   " if ok else "FAIL ") + name)


def rel(p):
    return str(pathlib.Path(p).resolve().relative_to(ROOT))


def sha3(p):
    return hashlib.sha3_256(pathlib.Path(p).read_bytes()).hexdigest()


def verify(request):
    """Run `cargo anneal verify` with a fresh artifacts directory; return what it reported."""
    with tempfile.TemporaryDirectory() as tmp:
        receipt = pathlib.Path(tmp) / "receipt.json"
        cmd = [anneal, "anneal", "verify", "--request", str(request), "--artifacts",
               str(pathlib.Path(tmp) / "artifacts"), "--receipt-out", str(receipt), "--color", "never"]
        t = time.monotonic()
        p = subprocess.run(cmd, capture_output=True, text=True, stdin=subprocess.DEVNULL)
        seconds = round(time.monotonic() - t, 1)
        r = json.loads(receipt.read_text()) if receipt.exists() else {}
    verdict = next((l for l in p.stdout.splitlines() if l.startswith("[")), "")
    return {"command": f"cargo-anneal anneal verify --request {rel(request)} --artifacts TMP "
                       f"--receipt-out TMP/receipt.json --color never",
            "returncode": p.returncode, "seconds": seconds, "verdict": verdict}, r, p.stdout + p.stderr


version = subprocess.run([anneal, "anneal", "--version"], capture_output=True, text=True,
                         stdin=subprocess.DEVNULL).stdout.strip()
request = json.loads((HERE / "request.json").read_text())
src = (HERE / request["compilation"]["source_root"]).resolve()
inputs = {rel(src / f): sha3(src / f) for f in request["compilation"]["source_files"]}
for p in sorted([HERE / "request.json", HERE / "Spec.lean", HERE / "Proof.lean",
                 *(HERE / "probe").iterdir()]):
    inputs[rel(p)] = sha3(p)

# the proof
run, r, out = verify(HERE / "request.json")
audit = r.get("audit", {})
census = [c for c in r.get("census", []) if c.get("required")]
selected = [s["path"] for s in sorted(r.get("selected", []), key=lambda s: s["body_index"])]
check("cargo anneal verify exits 0", run["returncode"] == 0, out[-800:] if run["returncode"] else "")
check("status is selected_unit_verified, with no taint",
      r.get("status") == "selected_unit_verified" and not r.get("taint_reasons"),
      json.dumps({"status": r.get("status"), "taint_reasons": r.get("taint_reasons")}))
check("the verified bodies are ct::ix, ct::ct_div and ct::ct_mod",
      selected == ["ct::ix", "ct::ct_div", "ct::ct_mod"], ", ".join(selected))
check("the theorem is Proof.verify : Expected.claim (UnitTheorem)",
      audit.get("theorem") == "Proof.verify" and audit.get("expected") == "Expected.claim"
      and audit.get("canonicalRoot") == "Trusted.MirSemantics.UnitTheorem" and audit.get("exactType"))
check("no sorry, and only the axioms Anneal admits",
      audit.get("sorryDeclarations") == [] and set(audit.get("axioms", ["?"])) <= ALLOWED_AXIOMS,
      ", ".join(audit.get("axioms", [])))
check("the proof was replayed and checked by an independent kernel",
      audit.get("replay") is True and bool(audit.get("kernelsPassed")),
      ", ".join(audit.get("kernelsPassed", [])))

proof = {
    **run,
    "status": r.get("status"),
    "selected": selected,
    "required_items": len(census),
    "required_bodies": sum(1 for c in census if c.get("has_body")),
    "theorem": f"{audit.get('theorem')} : {audit.get('expected')} ({audit.get('canonicalRoot')})",
    "axioms": audit.get("axioms"),
    "sorry_declarations": audit.get("sorryDeclarations"),
    "replayed_declarations": audit.get("replayedDeclarations"),
    "kernels_passed": audit.get("kernelsPassed"),
    "lean": audit.get("toolchain"),
    "elaboration_sandbox": r.get("elaboration_sandbox"),
    "experimental": r.get("experimental"),
    "assumptions": r.get("assumptions"),
    "deferred": r.get("deferred"),
    "configuration": {k: v for k, v in r.get("configuration", {}).items()
                      if k != "declared_source_files"},
    "receipt_sha256": {k: r.get(k) for k in ("request_sha256", "capture_sha256",
                                              "capture_binary_sha256", "specification_manifest_sha256",
                                              "model_manifest_sha256")},
    "timing_ms": r.get("timing_ms"),
}

# the probes
probes = {}
for name in ("request-ek-check.json", "request-ek-check-abort.json", "request-helpers.json"):
    path = HERE / "probe" / name
    q = json.loads(path.read_text())
    run, r, _ = verify(path)
    detail = r.get("detail")
    try:
        detail = json.loads(detail)
    except (TypeError, ValueError):
        pass
    probes[name] = {**run, "roots": q["scope"]["roots"],
                    "panic": q["compilation"].get("panic", "unwind"),
                    "status": r.get("status"), "phase": r.get("phase"),
                    "unsupported": detail.get("unsupported") if isinstance(detail, dict) else detail}
    print(f"probe {name}: {r.get('status')} in {r.get('phase')}")

path = write_snapshot("kem-ct-anneal", {
    "what": "Anneal (google/anneal, experimental) proves, against its model of the MIR rustc emits, "
            "that kem-ct's helpers ct::ix, ct::ct_div and ct::ct_mod compute what the constant-time "
            "IR means by an index, a division and a remainder, for every input, return and do not "
            "diverge; and probes whether it admits a generated KEM function (ek_check) and the "
            "remaining helpers",
    "versions": {"cargo-anneal": version},
    "inputs_sha3_256": inputs,
    "pass": all(c["pass"] for c in checks),
    "checks": checks,
    "proof": proof,
    "probes": probes,
    "not_covered": [
        f"the other {proof['required_bodies'] - len(selected)} bodies the crate requires, among "
        "them every generated KEM function",
        "Anneal's MIR semantics against the machine code rustc and LLVM produce: capture is at "
        "opt-level 0 with overflow checks off, and the release build is not what was modeled",
        "Anneal itself: version 0.2.0-alpha.18, which its documentation calls stage 0, experimental",
        "constant time: the theorem is about values, termination and absence of faults; the trace "
        "theorems are the ones in spec/kem",
    ],
})
print(path)
sys.exit(0 if all(c["pass"] for c in checks) else 1)
