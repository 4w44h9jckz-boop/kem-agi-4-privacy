#!/usr/bin/env bash
# Fetches BoringSSL at commit c22d9ea into $BORINGSSL_SRC (default /root/deps/boringssl-c22d9ea),
# outside the repository, and builds its libcrypto with CMake and Ninja. The KEM differential
# test (src/bin/kemdiff.rs) links its X-Wing and ML-KEM against it. BoringSSL's code is under
# its own licenses (see its LICENSE file); nothing of it is copied into this repository.
# Idempotent.
set -euo pipefail
SRC="${BORINGSSL_SRC:-/root/deps/boringssl-c22d9ea}"
COMMIT=c22d9ea073e623b6232a25fa51aa468f733e81fe
if [ ! -d "$SRC/.git" ]; then
  git init --quiet "$SRC"
  git -C "$SRC" remote add origin https://boringssl.googlesource.com/boringssl
  git -C "$SRC" fetch --quiet --depth 1 origin "$COMMIT"
  git -C "$SRC" checkout --quiet FETCH_HEAD
fi
test "$(git -C "$SRC" rev-parse HEAD)" = "$COMMIT" || { echo "BoringSSL at $SRC is not $COMMIT" >&2; exit 1; }
if [ ! -f "$SRC/build/libcrypto.a" ]; then
  cmake -GNinja -S "$SRC" -B "$SRC/build" -DCMAKE_BUILD_TYPE=Release >/dev/null
  ninja -C "$SRC/build" crypto >/dev/null
fi
echo "BoringSSL $COMMIT at $SRC"
