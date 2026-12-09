#!/usr/bin/env bash
# Compile each emitted program with gcc and clang at -O2 and -O3, compare its output with the
# Lean interpreter's, and run it under valgrind's memcheck with the secret inputs marked
# undefined: memcheck reports any branch, conditional move or memory address that depends on
# them, and a vector shift by such an amount. Negative controls (neg_*) must be reported.
# With --report, memcheck errors in the other programs are listed as REPORT lines instead of
# failing the run (for the plain printing, where the compiler is free to add such code).
# Programs run in parallel (JOBS, default nproc); the output lists them in name order.
# Binaries are deleted after their run unless KEEP=1; memcheck logs (*.vg) are kept.
# Usage: ctc/run.sh DIR [--report]
#   after: lake build emit-c && .lake/build/bin/emit-c OUT   (DIR is OUT/barrier or OUT/plain)
set -uo pipefail
D=$1; MODE=${2:-}

one() {
  D=$1; MODE=$2; n=$3
  for cc in gcc clang; do
    for opt in -O2 -O3; do
      b="$D/$n.$cc$opt"
      if ! $cc $opt -g -o "$b" "$D/$n.c" 2>"$b.log"; then echo "FAIL compile $n $cc $opt"; continue; fi
      if "$b" < "$D/$n.in" | diff -q - "$D/$n.expected" >/dev/null; then
        echo "PASS output $n $cc $opt"
      else echo "FAIL output $n $cc $opt"; fi
      valgrind -q --error-exitcode=1 --track-origins=yes "$b" < "$D/$n.in" >/dev/null 2>"$b.vg"; vg=$?
      kinds=$(grep -oE "Conditional jump or move depends|Use of uninitialised value of size [0-9]+" "$b.vg" \
        | sed 's/Conditional jump or move depends/branch or cmov/; s/Use of uninitialised value of size /use of size /' \
        | sort | uniq -c | awk '{c=$1; $1=""; print c " x" $0}' | paste -sd ',' -)
      case "$n" in
        neg_*)
          if [ $vg -ne 0 ]; then echo "PASS memcheck flags $n $cc $opt"; else echo "FAIL memcheck missed $n $cc $opt"; fi;;
        *)
          if [ $vg -eq 0 ]; then echo "PASS memcheck $n $cc $opt"
          elif [ "$MODE" = "--report" ]; then echo "REPORT memcheck $n $cc $opt: $kinds"
          else echo "FAIL memcheck $n $cc $opt: $kinds (see $b.vg)"; fi;;
      esac
      [ "${KEEP:-0}" = 1 ] || rm -f "$b"
    done
  done > "$D/$n.result"
}
export -f one

for c in "$D"/*.c; do basename "$c" .c; done | xargs -P "${JOBS:-$(nproc)}" -I{} bash -c 'one "$0" "$1" "$2"' "$D" "$MODE" {}
cat "$D"/*.result
! grep -q '^FAIL' "$D"/*.result
