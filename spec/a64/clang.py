"""Check that clang compiles A64.Clang.source to A64.Clang.words (PLAN 13.6).

Usage, from the repository root, after `lake build print-clang` in spec/a64:
    python3 -I spec/a64/clang.py [--clang=PATH] [--json]

print-clang writes the C file that `A64.Clang.source` holds (the IR program `cmov32` as
EmitC prints it, with the value barrier) and the words `A64.Clang.Proof` is about. This script
compiles the C with `clang -O2 -ffreestanding --target=aarch64-linux-gnu -c`, takes `.text`
with llvm-objcopy, and compares it with the words, one by one. The proof covers those words;
this check ties them to what clang gives. Another clang version may give other words, and then
the proof says nothing about its output.

With --json, prints one JSON object (the commands, the versions, the hashes and the checks) for
record.py. Exits non-zero if a check fails.
"""
import hashlib, json, pathlib, struct, subprocess, sys, tempfile

PKG = pathlib.Path(__file__).resolve().parent
opts = dict(a[2:].split("=", 1) if "=" in a else (a[2:], "1") for a in sys.argv[1:] if a.startswith("--"))
CLANG = opts.get("clang", "clang")
FLAGS = ["-O2", "-ffreestanding", "--target=aarch64-linux-gnu", "-c"]
checks, commands = [], []


def run(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    commands.append({"command": " ".join(map(str, cmd)), "returncode": r.returncode})
    if r.returncode != 0:
        sys.exit(f"{cmd[0]} failed:\n{r.stdout}{r.stderr}")
    return r.stdout


def check(name, ok, detail=None):
    checks.append({"check": name, "pass": bool(ok), **({"detail": detail} if detail else {})})
    if "json" not in opts:
        print(("PASS " if ok else "FAIL ") + name + (f" ({detail})" if detail else ""), flush=True)


with tempfile.TemporaryDirectory(prefix="a64-clang-") as tmp:
    tmp = pathlib.Path(tmp)
    want = [int(w, 16) for w in run([PKG / ".lake" / "build" / "bin" / "print-clang", tmp]).split()]
    src = tmp / "cmov32.c"
    run([CLANG, *FLAGS, src, "-o", tmp / "cmov32.o"])
    run(["llvm-objcopy", "-O", "binary", "--only-section=.text", tmp / "cmov32.o", tmp / "text.bin"])
    text = (tmp / "text.bin").read_bytes()
    got = list(struct.unpack(f"<{len(text) // 4}I", text)) if len(text) % 4 == 0 else []
    version = run([CLANG, "--version"]).splitlines()[0]
    info = {
        "clang": version,
        "flags": " ".join(FLAGS),
        "source_sha3_256": hashlib.sha3_256(src.read_bytes()).hexdigest(),
        "text_sha3_256": hashlib.sha3_256(text).hexdigest(),
        "words": [f"{w:08x}" for w in got],
    }

check("clang is version 18.1.3, the version A64.Clang.words came from", "18.1.3" in version, version)
check("clang's .text for A64.Clang.source is A64.Clang.words, word for word", got == want,
      f"{len(got)} words" + ("" if got == want else f"; expected {len(want)}"))

if "json" in opts:
    print(json.dumps({**info, "commands": commands, "checks": checks}))
sys.exit(0 if all(c["pass"] for c in checks) else 1)
