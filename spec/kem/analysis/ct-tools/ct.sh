#!/bin/bash
# ct.sh COMMAND [OPTION...]: the leak tests of anthropics/crypto-notes (tools/ct, at the commit that
# fetch.py pins) on kem-ct, through the adapter in adapter/ (PLAN 16.16).
#
#   ct.sh build              fetch and check the tools, build them, and link the adapter of each
#                            build eight times (link.sh); also writes OUT/accept.txt (accept.py)
#   ct.sh selftest           the self-tests of steptaint and cmov: their planted leaks are reported
#   ct.sh taint [OPTION...]  steptaint on every operation of each build, with --one-path; OPTIONs
#                            go to steptaint.py (--only REGEX, --once, --workers N, --cleared)
#   ct.sh cmov               the conditional moves from memory in each build's machine code
#   ct.sh check              build, cmov and taint
#   ct.sh time DIR [OPTION...]
#                            the timing test (run.py), for an idle machine; results in DIR. OPTIONs
#                            go to run.py: --calls N (calls wanted per class, history and process),
#                            --least N, --seconds S, --processes N, --rounds N, --classes REGEX
#                            (the classes of classes.py, e.g. 'fixed' for a fixed key against
#                            random ones), --only REGEX (e.g. 'mlkem768 encaps'), --cpus 1,2,3
#                            (default: all but the first). CT_BUILDS=default times the default
#                            build alone. Needs numpy and scipy (pip install -r
#                            tools/ct/requirements.txt in a venv).
#
# The builds are "default" (no features; OUT/@/kem.so) and "plain" (--features plain, the programs
# without value barriers; OUT/@/kem-plain.so:plain). CT_BUILDS picks them (default: both),
# CT_NOTES is the checkout of crypto-notes (default .deps/crypto-notes) and CT_OUT holds the
# builds and outputs (default out/). taint and cmov write OUT/steptaint-BUILD.txt and
# OUT/cmov-BUILD.txt, and exit 1 if the default build has a report that is not accepted; the
# reports on the plain build are listed for comparison. Nothing is written to bench/results.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
notes=${CT_NOTES:-$here/.deps/crypto-notes}
out=${CT_OUT:-$here/out}
builds=${CT_BUILDS:-default plain}
tools=$notes/tools/ct

name() { [ "$1" = plain ] && echo kem-plain || echo kem; }
adapter() { [ "$1" = plain ] && echo "$out/@/kem-plain.so:plain" || echo "$out/@/kem.so"; }

build() {
    python3 -I "$here/fetch.py" --dest "$notes"
    mkdir -p "$out/tools"
    make -s -C "$tools" OUT="$out/tools"
    make -s -C "$tools/steptaint" OUT="$out/tools"
    for b in $builds; do
        local features=()
        [ "$b" = plain ] && features=(--features plain)
        cargo build --release --offline --manifest-path "$here/adapter/Cargo.toml" --target-dir "$out/target" \
            ${features[@]+"${features[@]}"}
        cp "$out/target/release/libkem_ct_adapter.a" "$out/$(name "$b").a"
        bash "$tools/link.sh" "$out" "$(name "$b")" "$out/$(name "$b").a" -lpthread -ldl -lm
    done
    python3 -I "$here/accept.py" > "$out/accept.txt"
}

selftest() {
    OUT="$out/tools" bash "$tools/steptaint/selftest.sh" | tail -n 1
    sh "$tools/cmov/selftest.sh" | tail -n 1
}

taint() {
    local status=0 path=(--one-path)
    [[ " $* " = *" --once "* || " $* " = *" --cold "* ]] && path=()
    python3 -I "$here/accept.py" > "$out/accept.txt"
    for b in $builds; do
        if ! python3 -I "$tools/steptaint/steptaint.py" --build "$out/tools" --inputs "$here/classes.py" \
            --accept "$out/accept.txt" ${path[@]+"${path[@]}"} "$@" "$(adapter "$b")" | tee "$out/steptaint-$b.txt"; then
            [ "$b" = plain ] || status=1
        fi
    done
    return $status
}

cmov() {
    local status=0
    for b in $builds; do
        if ! python3 -I "$tools/cmov/cmov.py" "$out/0/$(name "$b").so" --accept "$here/cmov-accept.txt" \
            | tee "$out/cmov-$b.txt"; then
            [ "$b" = plain ] || status=1
        fi
    done
    return $status
}

timing() {
    local dir=$1 adapters=()
    shift
    python3 -c 'import numpy, scipy' 2> /dev/null \
        || { echo "the timing test needs numpy and scipy: pip install -r $tools/requirements.txt" >&2; exit 2; }
    for b in $builds; do adapters+=("$(adapter "$b")"); done
    python3 "$tools/run.py" "$dir" "${adapters[@]}" --build "$out/tools" --inputs "$here/classes.py" "$@"
}

case ${1:-} in
build) build ;;
selftest) selftest ;;
taint) shift; taint "$@" ;;
cmov) cmov ;;
check) build; status=0; cmov || status=1; taint || status=1; exit $status ;;
time) [ $# -ge 2 ] || { echo "usage: ct.sh time DIR [OPTION...]" >&2; exit 2; }; shift; timing "$@" ;;
*) sed -n '2,/^set /p' "$0" | sed '$d' >&2; exit 2 ;;
esac
