"""Check emit-x64's output against llvm-mc and llvm-objdump (PLAN 13.5).

Usage (from the repository root):
    spec/x86/.lake/build/bin/emit-x64 OUT
    python3 -I spec/x86/check.py OUT [--json FILE] [--no-families]

With --json FILE it writes the checks and emit-x64's manifest as a record: the commit, whether
spec/x86 or spec/kem had uncommitted changes, the command, the model's commit and the versions.
For bench/results, run emit-x64 and this on a committed tree.

For every NAME.s in OUT it assembles the listing with `llvm-mc -triple=x86_64-linux-gnu`,
extracts the .text section with llvm-objcopy, and compares it byte for byte with NAME.bin, the
bytes the emitter's encoder wrote. It then disassembles the object with `llvm-objdump -d` and
compares each instruction with the listing's: the same mnemonic and the same operands (registers,
immediates mod 2^64, memory operands, and each branch's target offset). It also reads
OUT/manifest.tsv (the emitter's own checks: each instruction's length in the model's syntax is
its encoding's, note 000015's decoder reads each instruction's bytes as the instruction the
leakage theorem is about, except `ud2` and `sar` by `cl`, which it has no row for, every instruction is a data instruction in Intel's DOIT list or control flow,
except a `div` for each `/` and `%` and a `ud2` for each store, and the small programs run under
the model) and checks that the KEM programs are the ones spec/kem/KemCheck/EmitC.lean emits as
C, with ML-KEM-1024's three after ML-KEM-768's, as spec/a64 has them (with --no-families, the
five that come before the families). Exit status 1 on any difference.
"""
import datetime, hashlib, json, pathlib, re, subprocess, sys, tempfile

out = pathlib.Path(sys.argv[1])
json_out = pathlib.Path(sys.argv[sys.argv.index("--json") + 1]) if "--json" in sys.argv else None
root = pathlib.Path(__file__).resolve().parent.parent.parent
TRIPLE = "x86_64-linux-gnu"

lines = (out / "manifest.tsv").read_text().splitlines()
head = lines[0].split("\t")
rows = [dict(zip(head, line.split("\t"))) for line in lines[1:] if line]

version = subprocess.run(["llvm-mc", "--version"], capture_output=True, text=True).stdout
version = " ".join(re.findall(r"LLVM version (\S+)", version)) or version.strip().splitlines()[0]

NUM = re.compile(r"^[-+]?(0x[0-9a-fA-F]+|\d+)$")
MEM = re.compile(r"^(?P<disp>[-+]?(0x[0-9a-fA-F]+|\d+))?\((?P<base>%\w+)?(,(?P<index>%\w+)(,(?P<scale>\d))?)?\)$")


def operands(text):
    """Split an operand list at the commas outside parentheses."""
    ops, depth, cur = [], 0, ""
    for c in text:
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        if c == "," and depth == 0:
            ops.append(cur.strip())
            cur = ""
        else:
            cur += c
    if cur.strip():
        ops.append(cur.strip())
    return ops


def norm_operand(op, labels):
    """A comparable form of an operand: registers by name, numbers mod 2^64, memory operands
    as (displacement, base, index, scale), branch targets as byte offsets."""
    if op.startswith("%"):
        return ("reg", op[1:])
    if op.startswith("$"):
        return ("imm", int(op[1:], 0) % 2**64)
    m = MEM.match(op)
    if m:
        disp = int(m["disp"], 0) if m["disp"] else 0
        return ("mem", disp, m["base"], m["index"], int(m["scale"] or 1) if m["index"] else None)
    if op in labels:
        return ("target", labels[op])
    if NUM.match(op):
        return ("target", int(op, 0))
    return ("?", op)


def from_listing(text):
    """The listing's instructions, in order, as (mnemonic, operands)."""
    body = [l.strip() for l in text.splitlines()]
    labels, offs = {}, 0
    for l in body:
        if l.endswith(":"):
            labels[l[:-1]] = int(l[2:-1])
    out = []
    for l in body:
        if not l or l == ".text" or l.endswith(":"):
            continue
        l = l.replace("{disp32}", "").strip()
        parts = l.split(None, 1)
        ops = operands(parts[1]) if len(parts) > 1 else []
        out.append((parts[0], tuple(norm_operand(o, labels) for o in ops)))
    return out


def from_objdump(obj):
    """llvm-objdump's instructions, in order, as (offset, mnemonic, operands)."""
    r = subprocess.run(["llvm-objdump", "-d", "--no-show-raw-insn", "--no-leading-addr", str(obj)],
                       capture_output=True, text=True, check=True)
    out = []
    for l in r.stdout.splitlines():
        l = l.split("#")[0].rstrip()
        if not l.startswith("\t") and not l.startswith(" "):
            continue
        l = re.sub(r"<[^>]*>", "", l).strip()
        if not l:
            continue
        parts = l.split(None, 1)
        ops = operands(parts[1]) if len(parts) > 1 else []
        out.append((parts[0], tuple(norm_operand(o, {}) for o in ops)))
    return out


listings = []
with tempfile.TemporaryDirectory() as tmp:
    for s in sorted(out.glob("*.s")):
        name = s.stem
        obj, text = pathlib.Path(tmp) / f"{name}.o", pathlib.Path(tmp) / f"{name}.text"
        r = subprocess.run(["llvm-mc", f"-triple={TRIPLE}", "-filetype=obj", "-o", str(obj), str(s)],
                           capture_output=True, text=True)
        if r.returncode != 0:
            listings.append({"name": name, "same": False, "readback": False,
                             "detail": r.stderr.strip()[:300]})
            continue
        subprocess.run(["llvm-objcopy", "-O", "binary", "--only-section=.text", str(obj), str(text)],
                       check=True)
        a, b = text.read_bytes(), (out / f"{name}.bin").read_bytes()
        first = next((i for i in range(min(len(a), len(b))) if a[i] != b[i]), None)
        same = a == b
        want, got = from_listing(s.read_text()), from_objdump(obj)
        diff = next((i for i in range(min(len(want), len(got))) if want[i] != got[i]), None)
        readback = len(want) == len(got) and diff is None
        detail = []
        if not same:
            detail.append(f"llvm-mc {len(a)} bytes, emitter {len(b)}, first difference at byte {first}")
        if not readback:
            detail.append(f"listing {len(want)} instructions, llvm-objdump {len(got)}"
                          + (f", first difference at {diff}: {want[diff]} vs {got[diff]}" if diff is not None else ""))
        listings.append({"name": name, "same": same, "readback": readback, "bytes": len(b),
                         "instructions": len(got), "detail": "; ".join(detail)})

emitc = (root / "spec/kem/KemCheck/EmitC.lean").read_text()
c_names = re.findall(r'name := "([a-z0-9_]+)"', emitc) + re.findall(r'emitProg dir "([a-z0-9_]+)"', emitc)
x_names = [r["name"] for r in rows if not r["name"].startswith("test_")]
if "--no-families" in sys.argv:
    c_names = c_names[:5]
    want_names = c_names
else:
    k = c_names.index("mlkem768_decaps") + 1
    want_names = c_names[:k] + ["mlkem1024_keygen", "mlkem1024_encaps", "mlkem1024_decaps"] + c_names[k:]

model_ok = ("same", "not run", "refused, as it should be", "stopped at ud2")
checks = [
    {"check": "every listing assembles with llvm-mc to the bytes the emitter wrote",
     "pass": bool(listings) and all(x["same"] for x in listings),
     "detail": {"listings": len(listings), "bytes": sum(x.get("bytes", 0) for x in listings),
                "different": [x for x in listings if not x["same"]]}},
    {"check": "llvm-objdump reads every program back as the listing's instructions",
     "pass": bool(listings) and all(x["readback"] for x in listings),
     "detail": {"instructions": sum(x.get("instructions", 0) for x in listings),
                "different": [x for x in listings if not x["readback"]]}},
    {"check": "every instruction's length in the model's syntax is its encoding's",
     "pass": all(r["encode"] == "true" for r in rows),
     "detail": [r["name"] for r in rows if r["encode"] != "true"]},
    {"check": "note 000015's decoder reads every instruction's bytes as the instruction the "
              "leakage theorem is about, except ud2 and sar by cl, which it reads as nothing",
     "pass": all(r["decode"] == "true" for r in rows),
     "detail": [r["name"] for r in rows if r["decode"] != "true"]},
    {"check": "every instruction is a data instruction in Intel's DOIT list or control flow, except "
              "a div for each / and % in the program and a ud2 for each store",
     "pass": all(not r["error"].startswith("not a DOIT") and r["div"] == r["div_mod"]
                 and r["ud2"] == r["stores"] for r in rows),
     "detail": {"div": {r["name"]: int(r["div"]) for r in rows if r["div"] != "0"},
                "other": {r["name"]: r["error"] for r in rows
                          if r["error"].startswith("not a DOIT") or r["div"] != r["div_mod"]
                          or r["ud2"] != r["stores"]}}},
    {"check": "every program run under the model ends as the interpreter does",
     "pass": all(r["model"] in model_ok and r["error"] == "-" for r in rows),
     "detail": {"same": [r["name"] for r in rows if r["model"] == "same"],
                "other": {r["name"]: r["model"] for r in rows if r["model"] not in ("same", "not run")},
                "errors": {r["name"]: r["error"] for r in rows if r["error"] != "-"}}},
    {"check": "the KEM programs are the ones spec/kem/KemCheck/EmitC.lean emits as C, and ML-KEM-1024",
     "pass": want_names == x_names,
     "detail": {"emit_c": len(c_names), "emit_x64": len(x_names),
                "missing": [n for n in want_names if n not in x_names],
                "extra": [n for n in x_names if n not in want_names]}},
]

for c in checks:
    print(("ok   " if c["pass"] else "FAIL ") + c["check"])
    if not c["pass"]:
        print("     " + json.dumps(c["detail"])[:600])
if json_out:
    git = lambda *a: subprocess.run(["git", *a], cwd=root, capture_output=True, text=True).stdout.strip()  # noqa: E731
    lock = json.loads((root / "spec/x86/model.lock.json").read_text())
    isa_lock = json.loads((root / "spec/x86/isa.lock.json").read_text())
    record = {
        "what": "x86-64 code emit-x64 writes for spec/kem's programs, checked against llvm-mc and "
                "llvm-objdump, with emit-x64's own checks (PLAN 13.5)",
        "retrieved": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "commit": git("rev-parse", "HEAD"),
        "worktree_dirty": bool(git("status", "--porcelain", "--", "spec/x86", "spec/kem")),
        "command": ["spec/x86/.lake/build/bin/emit-x64 OUT",
                    "python3 -I spec/x86/check.py OUT --json " + json_out.name],
        "inputs": {"model_repository": lock["repository"], "model_commit": lock["commit"],
                   "model_patch_sha256": hashlib.sha256((root / "spec/x86/v4.36.patch").read_bytes()).hexdigest(),
                   "isa_model_repository": isa_lock["repository"],
                   "isa_model_commit": isa_lock["commit"],
                   "lean_toolchain": (root / "spec/x86/lean-toolchain").read_text().strip(),
                   "llvm_mc": version},
        "pass": all(c["pass"] for c in checks),
        "checks": checks,
        "manifest": rows,
    }
    json_out.write_text(json.dumps(record, indent=1) + "\n")
sys.exit(0 if all(c["pass"] for c in checks) else 1)
