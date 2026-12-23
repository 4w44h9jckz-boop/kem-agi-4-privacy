"""Fetch the leak tests of anthropics/crypto-notes (tools/ct) at a pinned commit and check every
file against tools.lock.json.

Usage: python3 -I fetch.py [--dest DIR]     fetch if needed, then check (DIR: .deps/crypto-notes)
       python3 -I fetch.py --lock           write tools.lock.json from the checkout

crypto-notes is dual-licensed MIT or CC0 (its README). Only tools/ct and the two license files
are fetched, as a shallow, sparse checkout that is not committed. Notes 000003 and 000004 of the
same commit run these tools on their own code; ct.sh runs them on kem-ct.
"""
import hashlib, json, pathlib, subprocess, sys

REPO = "https://github.com/anthropics/crypto-notes"
COMMIT = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
PATHS = ["/LICENSE-MIT", "/LICENSE-CC0", "/tools/ct/"]
HERE = pathlib.Path(__file__).resolve().parent
LOCK = HERE / "tools.lock.json"


def git(dest, *args):
    subprocess.run(["git", *args], cwd=dest, check=True)


def fetch(dest):
    dest.mkdir(parents=True, exist_ok=True)
    if not (dest / ".git").exists():
        git(dest, "init", "-q")
        git(dest, "config", "gc.auto", "0")
        git(dest, "remote", "add", "origin", REPO)
    git(dest, "sparse-checkout", "set", "--no-cone", *PATHS)
    git(dest, "fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", COMMIT)
    git(dest, "checkout", "-q", "--force", "--detach", COMMIT)


def files(dest):
    return {str(p.relative_to(dest)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(dest.rglob("*"))
            if p.is_file() and ".git" not in p.parts and "build" not in p.parts
            and "__pycache__" not in p.parts}


def main():
    dest = HERE / ".deps" / "crypto-notes"
    if "--dest" in sys.argv:
        dest = pathlib.Path(sys.argv[sys.argv.index("--dest") + 1]).resolve()
    head = None
    if (dest / ".git").exists():
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=dest, capture_output=True,
                              text=True).stdout.strip()
    if head != COMMIT:
        fetch(dest)
    got = files(dest)
    if "--lock" in sys.argv:
        LOCK.write_text(json.dumps({"repository": REPO, "commit": COMMIT, "license": "MIT OR CC0-1.0",
                                    "paths": PATHS, "sha256": got}, indent=1) + "\n")
        print(f"wrote {LOCK.name}: {len(got)} files")
        return
    want = json.loads(LOCK.read_text())
    if want["commit"] != COMMIT or want["sha256"] != got:
        bad = sorted(set(want["sha256"].items()) ^ set(got.items()))
        sys.exit(f"the checkout in {dest} does not match {LOCK.name}: {bad[:5]}")
    print(f"ok: {len(got)} files at {COMMIT[:12]} in {dest}, match {LOCK.name}")


if __name__ == "__main__":
    main()
