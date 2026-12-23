"""Fetch the processor model of note 000015 at a pinned commit and check every file against
isa.lock.json.

Usage (from spec/x86): python3 -I fetch_isa.py            fetch if needed, then check
                       python3 -I fetch_isa.py --lock     write isa.lock.json from the checkout

The model is note 000015 of anthropics/crypto-notes (MIT or CC0, the repository's README), a
model of x86-64 and AArch64 whose steps yield the events an observer of timing sees. Only the
modules of its model (`IsaModel` in its lakefile, minus the statements on contracts and calls),
its decoder of x86-64 bytes (`Isa.X86.Decode`, which X64/Isa.lean runs on the emitter's bytes),
its package files, the note's README and the repository's licenses are fetched, as a shallow,
sparse checkout in .deps/ that is not committed. The note pins Lean v4.34.1; these modules build
unchanged with v4.36.0, the toolchain of spec/kem, so no patch is applied. The lock holds the
commit and the sha256 of every file. Lake reads the checkout through the path requirement in
lakefile.toml.
"""
import hashlib, json, pathlib, subprocess, sys

REPO = "https://github.com/anthropics/crypto-notes"
COMMIT = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
NOTE = "notes/000015-processor-model"
MODULES = ["Word", "Micro", "Instr", "X86/Syntax", "X86/Scalar", "X86/Vector", "A64/Syntax",
           "A64/Sem", "Observer", "Sem", "Run", "X86/Decode"] + [
    f"X86/Decode/{m}" for m in ("Fields", "Words", "Compiled", "Rare", "Lanes", "Products",
                                "Blocks", "Shuffles", "Masks", "Doubles", "Mixed")]
PATHS = (["/README.md", "/LICENSE-MIT", "/LICENSE-CC0", f"/{NOTE}/README.md"] +
         [f"/{NOTE}/lean/{p}" for p in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")] +
         [f"/{NOTE}/lean/Isa/{m}.lean" for m in MODULES])
HERE = pathlib.Path(__file__).resolve().parent
DEST = HERE / ".deps" / "crypto-notes"
LOCK = HERE / "isa.lock.json"


def git(*args, cwd=DEST):
    subprocess.run(["git", *args], cwd=cwd, check=True)


def fetch():
    DEST.mkdir(parents=True, exist_ok=True)
    if not (DEST / ".git").exists():
        git("init", "-q")
        git("remote", "add", "origin", REPO)
    git("sparse-checkout", "set", "--no-cone", *PATHS)
    git("fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", COMMIT)
    git("checkout", "-q", "--force", "--detach", COMMIT)


def files():
    return {str(p.relative_to(DEST)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(DEST.rglob("*"))
            if p.is_file() and ".lake" not in p.parts and ".git" not in p.parts}


def main():
    head, sparse = None, None
    if (DEST / ".git").exists():
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=DEST, capture_output=True,
                              text=True).stdout.strip()
        sparse = subprocess.run(["git", "sparse-checkout", "list"], cwd=DEST, capture_output=True,
                                text=True).stdout.split()
    if head != COMMIT or sparse != PATHS:
        fetch()
    got = files()
    if "--lock" in sys.argv:
        LOCK.write_text(json.dumps({"repository": REPO, "commit": COMMIT,
                                    "license": "MIT OR CC0-1.0", "paths": PATHS,
                                    "sha256": got}, indent=1) + "\n")
        print(f"wrote {LOCK.name}: {len(got)} files")
        return
    want = json.loads(LOCK.read_text())
    if want["commit"] != COMMIT or want["sha256"] != got:
        bad = sorted(set(want["sha256"].items()) ^ set(got.items()))
        sys.exit(f"the checkout does not match {LOCK.name}: {bad[:5]}")
    print(f"ok: {len(got)} files at {COMMIT[:12]} match {LOCK.name}")


if __name__ == "__main__":
    main()
