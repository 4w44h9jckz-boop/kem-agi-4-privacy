#!/usr/bin/env bash
# Fetches liboqs at tag 0.16.0 (commit 5a1a854, the build the repository's benchmarks used) into
# $LIBOQS_SRC (default /root/deps/liboqs-0.16.0), outside the repository. wallet/build.rs builds
# FrodoKEM-640-AES from it with CMake. liboqs is MIT-licensed. Idempotent.
set -euo pipefail
SRC="${LIBOQS_SRC:-/root/deps/liboqs-0.16.0}"
COMMIT=5a1a854b0dc9f2141bdc771c555ee60c37950183
if [ ! -d "$SRC/.git" ]; then
  git clone --quiet --depth 1 --branch 0.16.0 https://github.com/open-quantum-safe/liboqs "$SRC"
fi
test "$(git -C "$SRC" rev-parse HEAD)" = "$COMMIT" || { echo "liboqs at $SRC is not $COMMIT" >&2; exit 1; }
echo "liboqs 0.16.0 ($COMMIT) at $SRC"
