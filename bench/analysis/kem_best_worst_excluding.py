#!/usr/bin/env python3
"""Best and worst per metric over the post-quantum KEMs, with named families left out.

Usage: python3 bench/analysis/kem_best_worst_excluding.py <kem-privacy-costs.json> <prefix> ...

Written 2026-11-30 to leave Classic McEliece out of the comparison: it has no unconditional
anonymity proof, so it is not a suite for ciphertexts that hide their receiver. Removing it changes several extremes, which this recomputes with exactly the
rule of `kem_privacy_costs.py` (rows of kind "pq", min for best, max for worst, every metric
smaller-is-better), over the rows already measured. Nothing is re-measured.

Exclusions: rows whose `alg` starts with any given prefix. Hybrids are not ranked, as in the
original. Stdlib only; under CI it prints and writes nothing.
"""
import json, os, sys
sys.path.insert(0, "bench/data")
from _snapshot import write_snapshot

METRICS = ["ct_bytes", "pk_bytes", "scan_us", "keygen_us", "calldata_floor_gas", "registry_state_gas"]


def main():
    src, prefixes = sys.argv[1], sys.argv[2:]
    rows = json.load(open(src))["rows"]
    pq = [r for r in rows if r["kind"] == "pq" and not any(r["alg"].startswith(p) for p in prefixes)]
    left_out = sorted(r["alg"] for r in rows if r["kind"] == "pq" and r not in pq)
    extremes = {}
    for m in METRICS:
        vals = [(r[m], r["alg"]) for r in pq if r.get(m) is not None]
        extremes[m] = {"best": min(vals), "worst": max(vals)}
    out = {"inputs": [src], "excluded_prefixes": prefixes, "left_out": left_out,
           "ranked": sorted(r["alg"] for r in pq), "best_and_worst_post_quantum": extremes}
    if os.environ.get("CI"):
        print(json.dumps(out)[:400])
        return
    print(write_snapshot("kem-best-worst-without-" + "-".join(p.lower().strip("-") for p in prefixes), out))
    print(json.dumps(extremes, indent=1))


if __name__ == "__main__":
    main()
