#!/usr/bin/env python3
"""What each key encapsulation mechanism costs a privacy protocol: per payment,
per receiver, and per day of scanning; and the stock of classical ciphertexts
already in permanent history.

Usage: python3 bench/analysis/kem_privacy_costs.py

Written 2026-11-26 for a post on KEM agility for privacy protocols. Standard
library only, and it reads only snapshots already in `bench/results/`, so it
runs under CI.

Inputs:
- `2026-11-26-bench-kems.json`: sizes and native timings, `bench/data/bench_kems.py`;
- `2026-11-26-erc5564-announcements.json`: ERC-5564's singleton, all time;
- `2026-11-26-railgun-commitment-tree-size.json`: Railgun's leaves, from its state;
- `2026-11-26-privacy-ciphertext-census-{railgun,umbra}.json`, when present.

Derived, per KEM:
- **entry bytes**: the KEM ciphertext, a one-byte view tag, and an 80-byte
  sealed note opening (64 bytes of plaintext and a 16-byte AEAD tag). The
  opening's size is this script's assumption, the same for every KEM;
- **calldata floor**: 64 gas per entry byte, EIP-7976's floor ("`64` gas per
  calldata byte (both zero and non-zero)"), the least an entry costs on L1 in
  calldata or a log;
- **entries per blob**: 4,095 field elements of 31 usable bytes, one element
  kept for a header, divided by the entry size; and blob gas per entry,
  131,072 over that. No per-entry index;
- **registry state gas**: the public key's 32-byte words times 97,920, EIP-8037's
  state gas for a new slot (`CPSB` 1530 times 64 bytes), as a meta-address
  registry kept in contract storage would pay;
- **scan time**: one decapsulation per entry, plus an X25519 agreement and a
  SHA3-256 combiner for a hybrid; core-seconds a day at four rates:
  ERC-5564's singleton over its last 365 days, Railgun's leaves over its
  lifetime (and its 2026 outputs when the census exists), a hypothetical
  million payments a day, and one full blob of this KEM's entries every
  12-second slot;
- **download**: entry bytes a scanner fetches a day at the same rates, in MiB.
X-Wing is derived, not measured: ML-KEM-768 plus X25519 plus the combiner,
with the sizes its draft states (1,216-byte key, 1,120-byte ciphertext). Four
hybrids across hardness families are derived the same way, added 2026-11-26:
ML-KEM-768 with Classic McEliece 348864, with HQC-1 and
with FrodoKEM-640-AES, and FrodoKEM-640-AES with Classic McEliece 348864. Their
level is the lower of the two; their sizes and times are sums, plus one
SHA3-256 combiner; no combiner is specified for them.

Exclusions: every exclusion of the inputs; one opening size for all; no
compression; scan time is decapsulation only, without fetching or the opening's
AEAD; best and worst are taken over the post-quantum KEMs only.
"""
import json, math, os, sys
sys.path.insert(0, "bench/data")
from _snapshot import write_snapshot

R = "bench/results/"
KEMS = R + "2026-11-26-bench-kems.json"
ANN = R + "2026-11-26-erc5564-announcements.json"
CENSUS = {p: R + f"2026-11-26-privacy-ciphertext-census-{p}.json" for p in ("railgun", "umbra")}
TREE = R + "2026-11-26-railgun-commitment-tree-size.json"
OPENING, VIEW_TAG = 80, 1
FLOOR_GAS_PER_BYTE = 64
BLOB_BYTES, BLOB_GAS = 4095 * 31, 131072
SLOT_STATE_GAS = 97920
SLOTS_PER_DAY = 7200


def load(p):
    return json.load(open(p)) if os.path.exists(p) else None


def main():
    k = load(KEMS)
    ann = load(ANN)
    census = {p: load(f) for p, f in CENSUS.items()}
    x25519 = next(c for c in k["classical"] if c["alg"].startswith("X25519 (openssl"))["decaps_equiv_us"]
    sha3 = k["combiner"]["mean_us"]
    rates = {"erc5564_singleton_last_365d": ann["last_365_days_to_last"] / 365.0,
             "hypothetical_1m_per_day": 1_000_000.0}
    import datetime
    tree = load(TREE)
    if tree:
        t0 = datetime.datetime.fromisoformat(tree["deployment_timestamp"].replace("Z", "+00:00"))
        t1 = datetime.datetime.fromisoformat(tree["retrieved"])
        rates["railgun_lifetime_mean_leaves"] = tree["leaves_upper_bound"] / ((t1 - t0).total_seconds() / 86400)
    rg = census.get("railgun")
    if rg:
        y = rg["ciphertexts_per_year"].get("2026", 0)
        last = rg["last"]["timestamp"][:10]
        days = (datetime.date.fromisoformat(last) - datetime.date(2026, 1, 1)).days + 1
        rates["railgun_2026_ciphertexts"] = y / days
    rows = []
    kems = [dict(r, kind="pq") for r in k["kems"]]
    ml768 = next(r for r in k["kems"] if r["alg"] == "ML-KEM-768")
    kems.append({"alg": "X-Wing (derived)", "kind": "hybrid", "nist_level": 3, "pk_bytes": 1216,
                 "ct_bytes": 1120, "keygen": {"mean_us": ml768["keygen"]["mean_us"] + x25519},
                 "encaps": {"mean_us": ml768["encaps"]["mean_us"] + 2 * x25519 + sha3},
                 "decaps": {"mean_us": ml768["decaps"]["mean_us"] + x25519 + sha3}})
    # hybrids across hardness families, derived: sizes add, scan adds, plus one combiner hash
    by = {r["alg"]: r for r in k["kems"]}
    for a_, b_ in (("ML-KEM-768", "Classic-McEliece-348864"), ("ML-KEM-768", "HQC-1"),
                   ("ML-KEM-768", "FrodoKEM-640-AES"), ("FrodoKEM-640-AES", "Classic-McEliece-348864")):
        ra, rb = by[a_], by[b_]
        kems.append({"alg": f"{a_} + {b_} (derived)", "kind": "pq-pq hybrid",
                     "nist_level": min(ra["nist_level"], rb["nist_level"]),
                     "pk_bytes": ra["pk_bytes"] + rb["pk_bytes"], "ct_bytes": ra["ct_bytes"] + rb["ct_bytes"],
                     "keygen": {"mean_us": ra["keygen"]["mean_us"] + rb["keygen"]["mean_us"]},
                     "encaps": {"mean_us": ra["encaps"]["mean_us"] + rb["encaps"]["mean_us"] + sha3},
                     "decaps": {"mean_us": ra["decaps"]["mean_us"] + rb["decaps"]["mean_us"] + sha3}})
    for c in k["classical"]:
        if c["alg"].startswith("X25519 (openssl") or c["alg"].startswith("secp256k1"):
            kems.append({"alg": c["alg"], "kind": "classical", "nist_level": 0, "pk_bytes": c["pk_bytes"],
                         "ct_bytes": c["ct_bytes"], "keygen": None, "encaps": None,
                         "decaps": {"mean_us": c["decaps_equiv_us"]}})
    for r in kems:
        entry = r["ct_bytes"] + VIEW_TAG + OPENING
        per_blob = BLOB_BYTES // entry
        scan = r["decaps"]["mean_us"]
        row = {"alg": r["alg"], "kind": r["kind"], "nist_level": r.get("nist_level"),
               "pk_bytes": r["pk_bytes"], "ct_bytes": r["ct_bytes"], "entry_bytes": entry,
               "keygen_us": r["keygen"]["mean_us"] if r.get("keygen") else None,
               "encaps_us": r["encaps"]["mean_us"] if r.get("encaps") else None,
               "scan_us": round(scan, 3), "scans_per_core_second": round(1e6 / scan, 1),
               "calldata_floor_gas": entry * FLOOR_GAS_PER_BYTE,
               "entries_per_blob": per_blob,
               "blob_gas_per_entry": round(BLOB_GAS / per_blob, 1) if per_blob else None,
               "registry_state_gas": math.ceil(r["pk_bytes"] / 32) * SLOT_STATE_GAS,
               "scan_core_seconds_per_day": {n: round(v * scan / 1e6, 3) for n, v in rates.items()}}
        row["scan_core_seconds_per_day"]["one_full_blob_per_slot"] = round(per_blob * SLOTS_PER_DAY * scan / 1e6, 1)
        row["download_mib_per_day"] = {n: round(v * entry / 2 ** 20, 2) for n, v in rates.items()}
        row["download_mib_per_day"]["one_full_blob_per_slot"] = round(per_blob * SLOTS_PER_DAY * entry / 2 ** 20, 1)
        rows.append(row)
    pq = [r for r in rows if r["kind"] == "pq"]
    metrics = {"ct_bytes": "smaller is better", "pk_bytes": "smaller is better",
               "scan_us": "smaller is better", "keygen_us": "smaller is better",
               "calldata_floor_gas": "smaller is better", "registry_state_gas": "smaller is better"}
    extremes = {}
    for m in metrics:
        vals = [(r[m], r["alg"]) for r in pq if r[m] is not None]
        extremes[m] = {"best": min(vals), "worst": max(vals)}
    stock = {"erc5564_singleton": {"announcements": ann["total_announcements"],
                                   "by_scheme_id": ann["by_scheme_id"],
                                   "ephemeral_pubkey_bytes": ann["ephemeral_pubkey_bytes_total"]}}
    if tree:
        stock["railgun_tree"] = {"leaves_upper_bound": tree["leaves_upper_bound"], "calls": tree["calls"],
                                 "deployment_timestamp": tree["deployment_timestamp"], "block": tree["block"]}
    for p, c in census.items():
        if c:
            stock[p] = {"ciphertexts_by_event": c["ciphertexts_by_event"],
                        "ciphertext_bytes_by_event": c["ciphertext_bytes_by_event"],
                        "undecoded_logs_by_event": c["undecoded_logs_by_event"],
                        "first": c["first"], "last": c["last"]}
    out = {"inputs": [KEMS, ANN, TREE] + [f for f in CENSUS.values() if os.path.exists(f)],
           "assumptions": {"opening_bytes": OPENING, "view_tag_bytes": VIEW_TAG,
                           "floor_gas_per_byte": FLOOR_GAS_PER_BYTE, "blob_payload_bytes": BLOB_BYTES,
                           "blob_gas": BLOB_GAS, "state_gas_per_new_slot": SLOT_STATE_GAS},
           "rates_per_day": {n: round(v, 3) for n, v in rates.items()},
           "rows": rows, "best_and_worst_post_quantum": extremes, "classical_stock": stock}
    if os.environ.get("CI"):
        print(json.dumps(out)[:400])
        return
    print(write_snapshot("kem-privacy-costs", out))
    for r in rows:
        print(f'{r["alg"]:<32} ct {r["ct_bytes"]:>6} pk {r["pk_bytes"]:>8} scan {r["scan_us"]:>9} us '
              f'blob {r["entries_per_blob"]:>4} 1M/day {r["scan_core_seconds_per_day"]["hypothetical_1m_per_day"]:>8} s')
    print(json.dumps(extremes))


if __name__ == "__main__":
    main()
