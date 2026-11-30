#!/usr/bin/env python3
"""Every ERC-5564 announcement on mainnet: how many, under which scheme, how
large, and how fast they arrive.

Usage: python3 bench/data/fetch_erc5564_announcements.py

Written 2026-11-26 for a post on KEM agility for privacy protocols. Two
questions:
- **The stock.** How many key-exchange ciphertexts sit in permanent public
  history today, for a later adversary to harvest. Under scheme 1 each
  announcement carries a 33-byte secp256k1 ephemeral key; with the registered
  viewing key, a quantum adversary recovers the shared secret and links the
  payment to its recipient.
- **The rate.** How many announcements a scanner has to try per day, which
  sets the per-KEM scanning budget in the derived costs.

Method. Every log of the singleton announcer at
`0x55649E01B5Df198D18D95b5cc5051630cfD45564`, the address ERC-5564 itself
gives ("utilizing a singleton contract deployed at ..."), from Blockscout's
public API (`/api/v2/addresses/<address>/logs`, paged to the end). Only logs
whose topic 0 is the keccak of `Announcement(uint256,address,address,bytes,bytes)`,
the event ERC-5564 specifies, are counted. For each: the scheme id from topic 1,
the lengths of `ephemeralPubKey` and `metadata` from the ABI data, and the block
timestamp Blockscout reports. Free RPC plans refused the range queries on
2026-11-26: publicnode wants a token for archive logs, drpc allows 100 blocks,
1rpc 50.

Exclusions: one indexer, Blockscout, whose completeness is not checked against
a node; the announcer on mainnet only, so payments never announced, and
announcers on other chains, are not counted; announcements are counted, not
verified as real payments, and spam is included.
"""
import datetime, json, sys, time, urllib.parse
sys.path.insert(0, "bench/data")
from _snapshot import get, write_snapshot
from _keccak import keccak256

ANNOUNCER = "0x55649E01B5Df198D18D95b5cc5051630cfD45564"
SIG = "Announcement(uint256,address,address,bytes,bytes)"
TOPIC0 = "0x" + keccak256(SIG.encode()).hex()


BASE = "https://eth.blockscout.com/api/v2/addresses/" + ANNOUNCER + "/logs"


def lengths(data):
    d = bytes.fromhex(data[2:])
    off1, off2 = int.from_bytes(d[0:32], "big"), int.from_bytes(d[32:64], "big")
    return int.from_bytes(d[off1:off1 + 32], "big"), int.from_bytes(d[off2:off2 + 32], "big")


def day(t):
    return t[:10]


def main():
    params, pages = "", 0
    by_scheme, eph_len, meta_len, per_day, per_month = {}, {}, {}, {}, {}
    total, other, eph_bytes, meta_bytes = 0, 0, 0, 0
    first = last = None
    while True:
        for attempt in range(5):
            try:
                j = json.loads(get(BASE + params, timeout=60))
                break
            except Exception:
                time.sleep(2 * (attempt + 1))
        else:
            raise RuntimeError("blockscout kept failing at page %d" % pages)
        pages += 1
        for lg in j["items"]:
            if not lg["topics"] or lg["topics"][0] != TOPIC0:
                other += 1
                continue
            s = int(lg["topics"][1], 16)
            by_scheme[s] = by_scheme.get(s, 0) + 1
            el, ml = lengths(lg["data"])
            eph_len[el] = eph_len.get(el, 0) + 1
            meta_len[ml] = meta_len.get(ml, 0) + 1
            eph_bytes += el; meta_bytes += ml; total += 1
            t = lg["block_timestamp"]
            per_day[day(t)] = per_day.get(day(t), 0) + 1
            per_month[t[:7]] = per_month.get(t[:7], 0) + 1
            n = int(lg["block_number"])
            if first is None or n < first[0]:
                first = (n, t)
            if last is None or n > last[0]:
                last = (n, t)
        nxt = j.get("next_page_params")
        if not nxt:
            break
        params = "?" + urllib.parse.urlencode(nxt)
        time.sleep(0.2)
    days = sorted(per_day)
    span = (datetime.date.fromisoformat(days[-1]) - datetime.date.fromisoformat(days[0])).days + 1 if days else 0
    end = datetime.date.fromisoformat(last[1][:10]) if last else None
    week = sum(v for k, v in per_day.items() if end and (end - datetime.date.fromisoformat(k)).days < 7)
    year = sum(v for k, v in per_day.items() if end and (end - datetime.date.fromisoformat(k)).days < 365)
    path = write_snapshot("erc5564-announcements", {
        "source": BASE, "announcer": ANNOUNCER, "event": SIG, "topic0": TOPIC0, "pages": pages,
        "total_announcements": total, "other_logs": other,
        "first": {"block": first[0], "timestamp": first[1]} if first else None,
        "last": {"block": last[0], "timestamp": last[1]} if last else None,
        "days_spanned": span, "mean_per_day_over_span": round(total / span, 3) if span else None,
        "last_7_days_to_last": week, "last_365_days_to_last": year,
        "by_scheme_id": {str(k): v for k, v in sorted(by_scheme.items())},
        "ephemeral_pubkey_length_histogram": {str(k): v for k, v in sorted(eph_len.items())},
        "metadata_length_histogram": {str(k): v for k, v in sorted(meta_len.items())},
        "ephemeral_pubkey_bytes_total": eph_bytes, "metadata_bytes_total": meta_bytes,
        "per_month": dict(sorted(per_month.items())), "max_per_day": max(per_day.values()) if per_day else 0,
        "exclusions": ("one indexer, Blockscout, not checked against a node; the singleton announcer on "
                       "mainnet only; announcements counted, not verified as payments; spam included"),
    })
    print(total, by_scheme, eph_len, span, week, path)


if __name__ == "__main__":
    main()
