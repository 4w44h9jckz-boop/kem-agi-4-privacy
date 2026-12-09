#!/usr/bin/env bash
# Build the CSIDH authors' reference implementation (public domain, csidh.isogeny.org,
# csidh-latest.tar.xz, version 20261201) for CSIDH-512 and CSIDH-1024, and write vectors with
# gen_csidh.c.
# Usage: gen_csidh.sh REFERENCE_SRC_DIR WORKDIR [COUNT512 [COUNT1024]]
set -euo pipefail
SRC=$1; W=$2; N512=${3:-16}; N1024=${4:-4}; HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$W/out"
for bits in 512 1024; do
  B="$W/b$bits"
  rm -rf "$B"; cp -r "$SRC" "$B"
  # The 1024-bit prime table is static in p1024/constants.c but extern in constants.h, which
  # C compilers reject; drop the static so that the file compiles.
  sed -i 's/^static const unsigned primes/const unsigned primes/' "$B/p$bits/constants.c"
  make -C "$B" BITS=$bits libcsidh.a >/dev/null
  ar d "$B/libcsidh.a" rng.o
  cc -O2 -I "$B" -I "$B/p$bits" "$HERE/gen_csidh.c" "$B/libcsidh.a" -o "$B/gen_csidh"
done
"$W/b512/gen_csidh" CSIDH-512 "$N512" > "$W/out/CSIDH-512.json"
"$W/b1024/gen_csidh" CSIDH-1024 "$N1024" > "$W/out/CSIDH-1024.json"
python3 -c "import json,sys; [json.load(open(f)) for f in sys.argv[1:]]" "$W"/out/CSIDH-*.json
echo done
