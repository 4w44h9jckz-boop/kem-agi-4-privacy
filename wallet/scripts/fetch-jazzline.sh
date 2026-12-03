#!/usr/bin/env bash
# Fetches the Jazzline artifact (ACM CCS 2025, "Jazzline: Composable CryptoLine functional
# correctness proofs for Jasmin programs", Zenodo 10.5281/zenodo.16604164) into $JAZZLINE_DIR
# (default /root/deps/jazzline-artifact), outside the repository, checks its SHA-256, and extracts
# X-Wing's x86-64 AVX2 assembly (xwing/src/crypto_kem/xwing/amd64/avx2/jkem.s) to
# $JAZZLINE_DIR/jkem.s, which wallet/build.rs assembles into suite 0x01. The artifact gives no
# license for its X-Wing, ML-KEM and Keccak code, so nothing of it is copied into this repository.
# wallet/scripts/jazzline_proofs.py re-checks the artifact's proofs and that jkem.s is what its
# Jasmin compiler makes of jkem.jazz. Idempotent.
set -euo pipefail
DIR="${JAZZLINE_DIR:-/root/deps/jazzline-artifact}"
TARBALL="$DIR/ccs25-jazzline.tar.bz2"
SHA256=797d8257cf43070c5cc14edf68383a293eb437df217b95506376258f5de067cf
URL="https://zenodo.org/records/16604164/files/ccs25-jazzline.tar.bz2?download=1"
mkdir -p "$DIR"
[ -f "$TARBALL" ] || curl -fsSL -o "$TARBALL" "$URL"
echo "$SHA256  $TARBALL" | sha256sum -c --quiet
if [ ! -f "$DIR/jkem.s" ]; then
  tmp=$(mktemp -d)
  tar -xjf "$TARBALL" -C "$tmp" ccs25-jazzline/xwing.tar.gz
  tar -xzf "$tmp/ccs25-jazzline/xwing.tar.gz" -C "$tmp" xwing/src/crypto_kem/xwing/amd64/avx2/jkem.s
  cp "$tmp/xwing/src/crypto_kem/xwing/amd64/avx2/jkem.s" "$DIR/jkem.s"
  rm -rf "$tmp"
fi
echo "Jazzline's X-Wing assembly at $DIR/jkem.s (SHA-256 $(sha256sum "$DIR/jkem.s" | cut -d' ' -f1))"
