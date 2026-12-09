#!/usr/bin/env bash
# Compile each emitted program with gcc and clang at -O2 and -O3, compare its output with the
# Lean interpreter's, and run it under valgrind's memcheck with the secret inputs marked
# undefined: memcheck reports any branch or memory address that depends on them.
# Usage: ctc/run.sh OUTDIR   (after: lake build emit-c && .lake/build/bin/emit-c OUTDIR)
set -uo pipefail
D=$1; fail=0
for c in "$D"/*.c; do
  n=$(basename "$c" .c)
  for cc in gcc clang; do
    for opt in -O2 -O3; do
      b="$D/$n.$cc$opt"
      if ! $cc $opt -g -o "$b" "$c" 2>"$b.log"; then echo "FAIL compile $n $cc $opt"; fail=1; continue; fi
      if "$b" < "$D/$n.in" | diff -q - "$D/$n.expected" >/dev/null; then
        echo "PASS output $n $cc $opt"
      else echo "FAIL output $n $cc $opt"; fail=1; fi
      valgrind -q --error-exitcode=1 --track-origins=yes "$b" < "$D/$n.in" >/dev/null 2>"$b.vg"; vg=$?
      case "$n" in
        neg_*) # negative controls: memcheck must report them
          if [ $vg -ne 0 ]; then echo "PASS memcheck flags $n $cc $opt"; else echo "FAIL memcheck missed $n $cc $opt"; fail=1; fi;;
        *) if [ $vg -eq 0 ]; then echo "PASS memcheck $n $cc $opt"; else echo "FAIL memcheck $n $cc $opt (see $b.vg)"; fail=1; fi;;
      esac
    done
  done
done
exit $fail
