"""Fetch Axiom's FIPS 203 specification at a pinned commit and check every file against
lean-openssl.lock.json.

Usage (from spec/xcheck): python3 -I fetch.py            fetch if needed, then check
                          python3 -I fetch.py --lock     write lean-openssl.lock.json from the checkout

The specification is in AxiomMath/lean-openssl (Apache-2.0, Lean core only). Only what its
ML-KEM library needs is fetched, as a shallow, sparse, blobless checkout in .deps/ that is not
committed: the package `axm_spec` (spec/lakefile.toml and its manifest), the sources of ML-KEM,
SHA-3 and the shared base library, the package `theory_primefield` (the base library is
precompiled as one shared library, and its ZMod modules import PrimeField), and the package
files of the three other packages that spec/lakefile.toml requires (Lake reads their
configurations, and builds none of their modules). If PATCH names a file, it is applied after
the checkout; none is needed on Lean v4.36.0 (see README.md). The lock holds the commit and the sha256 of every file. Lake reads the
checkout through the path requirement in lakefile.toml.
"""
import hashlib, json, pathlib, subprocess, sys

REPO = "https://github.com/AxiomMath/lean-openssl"
COMMIT = "a539d749c64cc7b23d894fa443c4c766e073c321"
PACKAGE_FILES = ["lakefile.toml", "lake-manifest.json"]
PATHS = (["/LICENSE", "/spec/lean-toolchain", "/spec/lakefile.toml", "/spec/lake-manifest.json",
          "/spec/base/", "/spec/hash/sha3/", "/spec/key-exchange/mlkem/", "/theory/primefield/"]
         + [f"/{d}/{f}" for d in ["spec-framework", "theory/ecgroup", "theory/ntt"]
            for f in PACKAGE_FILES])
HERE = pathlib.Path(__file__).resolve().parent
DEST = HERE / ".deps" / "lean-openssl"
LOCK = HERE / "lean-openssl.lock.json"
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
        LOCK.write_text(json.dumps({"repository": REPO, "commit": COMMIT, "license": "Apache-2.0",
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
