#!/usr/bin/env bash
# Compile each emitted program with AddressSanitizer and UndefinedBehaviorSanitizer (gcc and
# clang, -O1), run it on its input, and compare the output with the interpreter's.
# The interpreter returns 0 for a load outside an array and grows an array on a store outside
# it; the emitted C sizes each array from one interpreter run. A load the interpreter answered
# with 0 from outside an array is out of bounds in C: AddressSanitizer reports it.
# Usage: ctc/sanitize.sh DIR   (DIR is OUT/plain or OUT/barrier from emit-c)
set -uo pipefail
D=$1

one() {
  D=$1; n=$2
  for cc in gcc clang; do
    b="$D/$n.$cc-san"
    if ! $cc -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all \
        -o "$b" "$D/$n.c" 2>"$b.log"; then echo "FAIL compile $n $cc"; continue; fi
    if ASAN_OPTIONS=detect_leaks=0 "$b" < "$D/$n.in" 2>"$b.err" | diff -q - "$D/$n.expected" >/dev/null \
        && [ ! -s "$b.err" ]; then
      echo "PASS sanitizers $n $cc"
    else
      echo "FAIL sanitizers $n $cc: $(grep -m1 -oE 'ERROR: AddressSanitizer: [a-z-]+|runtime error: .*' "$b.err" || echo 'output differs')"
    fi
    rm -f "$b"
  done > "$D/$n.san"
}
export -f one

for c in "$D"/*.c; do basename "$c" .c; done | grep -v '^neg_' \
  | xargs -P "${JOBS:-$(nproc)}" -I{} bash -c 'one "$0" "$1"' "$D" {}
cat "$D"/*.san
! grep -q '^FAIL' "$D"/*.san
