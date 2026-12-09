#!/usr/bin/env bash
# Build liboqs (reference code, KEMs only), check it against the NIST KAT digests liboqs ships,
# and write vectors for every KEM the Lean specs cover.
# Usage: gen_kem.sh LIBOQS_SRC WORKDIR
set -euo pipefail
SRC=$1; W=$2; HERE=$(cd "$(dirname "$0")" && pwd)
ALGS_CMAKE="KEM_ml_kem_512;KEM_ml_kem_768;KEM_ml_kem_1024;KEM_frodokem_640_shake;KEM_frodokem_976_shake;KEM_frodokem_1344_shake;KEM_frodokem_640_aes;KEM_frodokem_976_aes;KEM_frodokem_1344_aes;KEM_efrodokem_640_shake;KEM_efrodokem_640_aes;KEM_hqc_1;KEM_hqc_3;KEM_hqc_5;KEM_bike_l1;KEM_bike_l3;KEM_bike_l5;KEM_classic_mceliece_348864;KEM_classic_mceliece_348864f;KEM_classic_mceliece_460896;KEM_ntru_hps2048509;KEM_ntru_hps2048677;KEM_ntru_hps4096821;KEM_ntru_hrss701;KEM_ntruprime_sntrup761"
mkdir -p "$W/out"
if [ ! -f "$W/build/lib/liboqs.a" ]; then
  cmake -S "$SRC" -B "$W/build" -G Ninja -DCMAKE_BUILD_TYPE=Release -DOQS_USE_OPENSSL=OFF \
    -DOQS_DIST_BUILD=OFF -DOQS_OPT_TARGET=generic -DOQS_MINIMAL_BUILD="$ALGS_CMAKE"
  ninja -C "$W/build"
fi
cc -O2 -I "$W/build/include" -I "$SRC/src" "$HERE/kemvec.c" "$W/build/lib/liboqs.a" \
  "$W/build/lib/liboqs-internal.a" -o "$W/kemvec"
ALGS="ML-KEM-512 ML-KEM-768 ML-KEM-1024 FrodoKEM-640-SHAKE FrodoKEM-976-SHAKE FrodoKEM-1344-SHAKE FrodoKEM-640-AES FrodoKEM-976-AES FrodoKEM-1344-AES eFrodoKEM-640-SHAKE eFrodoKEM-640-AES HQC-1 HQC-3 HQC-5 BIKE-L1 BIKE-L3 BIKE-L5 Classic-McEliece-348864 Classic-McEliece-348864f Classic-McEliece-460896 NTRU-HPS-2048-509 NTRU-HPS-2048-677 NTRU-HPS-4096-821 NTRU-HRSS-701 sntrup761"
# liboqs against the NIST KAT digests it ships (tests/KATs/kem/kats.json)
python3 - "$SRC" "$W" $ALGS <<'PY'
import hashlib, json, subprocess, sys
src, w, algs = sys.argv[1], sys.argv[2], sys.argv[3:]
kats = json.load(open(f"{src}/tests/KATs/kem/kats.json"))
res = {}
for a in algs:
    out = subprocess.run([f"{w}/build/tests/kat_kem", a], capture_output=True, check=True).stdout
    want = kats[a]["single"] if isinstance(kats[a], dict) else kats[a]
    got = hashlib.sha256(out).hexdigest()
    res[a] = {"kat_sha256": got, "expected": want, "match": got == want}
    print(("PASS" if got == want else "FAIL"), "liboqs NIST KAT", a)
json.dump(res, open(f"{w}/out/liboqs-kat-check.json", "w"), indent=1)
PY
for a in $ALGS; do
  n=3; case $a in Classic-McEliece-460896) n=1;; Classic-McEliece-*) n=2;; esac
  "$W/kemvec" "$a" "$n" > "$W/out/$a.json"
done
sha3sum() { python3 -c "import hashlib,sys;print(hashlib.sha3_256(open(sys.argv[1],'rb').read()).hexdigest())" "$1"; }
for f in "$W"/out/*.json; do echo "$(sha3sum "$f")  $(basename "$f")"; done > "$W/out/SHA3-256SUMS"
echo done
