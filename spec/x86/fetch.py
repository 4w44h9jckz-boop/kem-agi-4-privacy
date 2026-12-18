"""Fetch the x86-64 model at a pinned commit, patch it for Lean v4.36.0, and check every file
against model.lock.json.

Usage (from spec/x86): python3 -I fetch.py            fetch and patch if needed, then check
                       python3 -I fetch.py --lock     write model.lock.json from the checkout

The model is bitminetech/x86lean (Apache-2.0, Lean core only). Only its model library (X86/,
X86.lean) and its package files are fetched, as a shallow, sparse checkout in .deps/ that is not
committed. x86lean pins Lean v4.32.0-rc1; v4.36.0.patch changes one proof step so that the
library builds with v4.36.0, the toolchain of spec/kem (see the patch's header). The lock holds
the commit and the sha256 of every file after the patch. Lake reads the checkout through the
path requirement in lakefile.toml.
"""
import hashlib, json, pathlib, subprocess, sys

REPO = "https://github.com/bitminetech/x86lean"
COMMIT = "34cb6ab9d736992086c6214de269a01f5707ed7b"
PATHS = ["/LICENSE", "/PROVENANCE.md", "/TRUSTBASE.md", "/lean-toolchain", "/lakefile.toml",
         "/lake-manifest.json", "/X86.lean", "/X86/"]
HERE = pathlib.Path(__file__).resolve().parent
DEST = HERE / ".deps" / "x86lean"
LOCK = HERE / "model.lock.json"
PATCH = HERE / "v4.36.patch"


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
    git("apply", str(PATCH))


def files():
    return {str(p.relative_to(DEST)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(DEST.rglob("*"))
            if p.is_file() and ".lake" not in p.parts and ".git" not in p.parts}


def main():
    head = None
    if (DEST / ".git").exists():
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=DEST, capture_output=True,
                              text=True).stdout.strip()
    patched = head == COMMIT and subprocess.run(
        ["git", "apply", "--reverse", "--check", str(PATCH)], cwd=DEST,
        capture_output=True).returncode == 0
    if not patched:
        fetch()
    got = files()
    if "--lock" in sys.argv:
        LOCK.write_text(json.dumps({"repository": REPO, "commit": COMMIT, "license": "Apache-2.0",
                                    "paths": PATHS, "patch": PATCH.name,
                                    "patch_sha256": hashlib.sha256(PATCH.read_bytes()).hexdigest(),
                                    "sha256": got}, indent=1) + "\n")
        print(f"wrote {LOCK.name}: {len(got)} files")
        return
    want = json.loads(LOCK.read_text())
    if (want["commit"] != COMMIT or want["sha256"] != got
            or want["patch_sha256"] != hashlib.sha256(PATCH.read_bytes()).hexdigest()):
        bad = sorted(set(want["sha256"].items()) ^ set(got.items()))
        sys.exit(f"the checkout does not match {LOCK.name}: {bad[:5]}")
    print(f"ok: {len(got)} files at {COMMIT[:12]}, patched, match {LOCK.name}")


if __name__ == "__main__":
    main()
