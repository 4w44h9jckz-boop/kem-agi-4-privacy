"""Fetch note 000014 of anthropics/crypto-notes at a pinned commit, patch it if PATCH names a file,
and check every file against crypto-notes.lock.json.

Usage (from spec/fips203x): python3 -I fetch.py            fetch if needed, then check
                            python3 -I fetch.py --lock     write crypto-notes.lock.json from the checkout

Note 000014 ("Cryptographic standards in Lean, clause by clause", MIT or CC0) transcribes FIPS 202
and FIPS 203, among other documents, into Lean definitions that depend on nothing but Lean. Only
what its FIPS 202 and FIPS 203 modules need is fetched, as a shallow, sparse, blobless checkout in
.deps/ that is not committed: the package files of `lean/`, the shared modules `Standards.Basic`
and `Standards.Pseudocode` with their folders, and `Standards.Fips202` and `Standards.Fips203`
with their folders (lemmas, clause tables, faster twins). The note's README and the repository's
README and licenses come along. The note's second package, `theorems/`, needs Mathlib and is not
fetched. The lock holds the commit and the sha256 of every file. Lake reads the checkout through
the path requirement in lakefile.toml.
"""
import hashlib, json, pathlib, subprocess, sys

REPO = "https://github.com/anthropics/crypto-notes"
COMMIT = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
NOTE = "/notes/000014-standards"
PATHS = (["/LICENSE-MIT", "/LICENSE-CC0", "/README.md", f"{NOTE}/README.md"]
         + [f"{NOTE}/lean/{f}" for f in ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]]
         + [f"{NOTE}/lean/Standards/{m}{e}" for m in ["Basic", "Pseudocode", "Fips202", "Fips203"]
            for e in [".lean", "/"]])
HERE = pathlib.Path(__file__).resolve().parent
DEST = HERE / ".deps" / "crypto-notes"
LOCK = HERE / "crypto-notes.lock.json"
PATCH = None  # a file next to this script, if the code ever needs one to build on v4.36.0


def git(*args, cwd=DEST):
    subprocess.run(["git", *args], cwd=cwd, check=True)


def patch_sha256():
    return hashlib.sha256((HERE / PATCH).read_bytes()).hexdigest() if PATCH else None


def fetch():
    DEST.mkdir(parents=True, exist_ok=True)
    if not (DEST / ".git").exists():
        git("init", "-q")
        git("remote", "add", "origin", REPO)
    git("sparse-checkout", "set", "--no-cone", *PATHS)
    git("fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", COMMIT)
    git("checkout", "-q", "--force", "--detach", COMMIT)
    if PATCH:
        git("apply", str(HERE / PATCH))


def files():
    return {str(p.relative_to(DEST)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(DEST.rglob("*"))
            if p.is_file() and ".lake" not in p.parts and ".git" not in p.parts}


def current():
    """Whether the checkout is at COMMIT with PATHS, and patched if there is a patch."""
    if not (DEST / ".git").exists():
        return False
    def out(*args):
        return subprocess.run(["git", *args], cwd=DEST, capture_output=True,
                              text=True).stdout.split()
    if out("rev-parse", "HEAD") != [COMMIT] or out("sparse-checkout", "list") != PATHS:
        return False
    return not PATCH or subprocess.run(["git", "apply", "--reverse", "--check", str(HERE / PATCH)],
                                       cwd=DEST, capture_output=True).returncode == 0


def main():
    if not current():
        fetch()
    got = files()
    if "--lock" in sys.argv:
        LOCK.write_text(json.dumps({"repository": REPO, "commit": COMMIT, "license": "MIT OR CC0-1.0",
                                    "paths": PATHS, "patch": PATCH, "patch_sha256": patch_sha256(),
                                    "sha256": got}, indent=1) + "\n")
        print(f"wrote {LOCK.name}: {len(got)} files")
        return
    want = json.loads(LOCK.read_text())
    if (want["commit"] != COMMIT or want["paths"] != PATHS or want["sha256"] != got
            or want["patch_sha256"] != patch_sha256()):
        bad = sorted(set(want["sha256"].items()) ^ set(got.items()))
        sys.exit(f"the checkout does not match {LOCK.name}: {bad[:5]}")
    print(f"ok: {len(got)} files at {COMMIT[:12]}, {'patched, ' if PATCH else ''}match {LOCK.name}")


if __name__ == "__main__":
    main()
