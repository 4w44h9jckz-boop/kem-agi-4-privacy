"""Fetch the trusted ARM64 model at a pinned commit and check every file against model.lock.json.

Usage (from spec/a64): python3 -I fetch.py            fetch if needed, then check
                       python3 -I fetch.py --lock     write model.lock.json from the checkout

The model is arm64-semantics in google-deepmind/code-verification (Apache-2.0). Only its two
trusted packages are fetched: asm-core (AsmCore/) and arm64 (Arm64/Trusted/ and Specs/), which
need Lean core and nothing else. The checkout is shallow and sparse, in .deps/, and is not
committed. Lake reads it through the path requirement in lakefile.toml.
"""
import hashlib, json, pathlib, subprocess, sys

REPO = "https://github.com/google-deepmind/code-verification"
COMMIT = "d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979"
ROOT = "arm64-semantics"
PATHS = [f"/{ROOT}/{p}" for p in (
    "LICENSE", "lean-toolchain", "AsmCore.lean", "Arm64.lean",
    "AsmCore/", "Arm64/Trusted/", "Arm64/Trusted.lean", "Arm64/lakefile.toml",
    "Arm64/lake-manifest.json", "Specs/")]
HERE = pathlib.Path(__file__).resolve().parent
DEST = HERE / ".deps" / "code-verification"
LOCK = HERE / "model.lock.json"


def git(*args, cwd=DEST):
    subprocess.run(["git", *args], cwd=cwd, check=True)


def fetch():
    DEST.mkdir(parents=True, exist_ok=True)
    if not (DEST / ".git").exists():
        git("init", "-q")
        git("remote", "add", "origin", REPO)
    git("sparse-checkout", "set", "--no-cone", *PATHS)
    git("fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", COMMIT)
    git("checkout", "-q", "--detach", COMMIT)


def files():
    base = DEST / ROOT
    return {str(p.relative_to(DEST)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(base.rglob("*")) if p.is_file() and ".lake" not in p.parts}


def main():
    head = None
    if (DEST / ".git").exists():
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=DEST, capture_output=True,
                              text=True).stdout.strip()
    if head != COMMIT:
        fetch()
    got = files()
    if "--lock" in sys.argv:
        LOCK.write_text(json.dumps({"repository": REPO, "commit": COMMIT, "license": "Apache-2.0",
                                    "paths": PATHS, "sha256": got}, indent=1) + "\n")
        print(f"wrote {LOCK.name}: {len(got)} files")
        return
    want = json.loads(LOCK.read_text())
    if want["commit"] != COMMIT or want["sha256"] != got:
        bad = sorted(set(want["sha256"].items()) ^ set(got.items()))
        sys.exit(f"the checkout does not match {LOCK.name}: {bad[:5]}")
    print(f"ok: {len(got)} files at {COMMIT[:12]} match {LOCK.name}")


if __name__ == "__main__":
    main()
