"""Count messages in a checkout of ethereum/eth-rnd-archive and list keyword hits.

Usage: python3 bench/data/count_rnd_archive.py ARCHIVE SINCE OUT.json

ARCHIVE is a checkout of https://github.com/ethereum/eth-rnd-archive (one directory per
channel, a YYYY-MM-DD.json file per day, threads under <channel>/_threads/<name>/). SINCE is
an ISO date; messages created on or after it are counted. The record lists, for each channel,
the number of messages (day files and threads), and every message in the post-quantum
channels whose text matches one of the patterns below, with its channel, file, time and first
240 characters, with URL query strings cut. Author names are left out. Reading what each hit is about is left to the reader.
"""
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone

PQ_CHANNELS = ["post-quantum", "pq-cl", "pq-el", "pq-general", "pq-networking"]
OTHER_CHANNELS = ["privacy"]
PATTERNS = {
    "encrypt": r"encrypt",
    "stealth": r"stealth",
    "shielded": r"shielded",
    "privacy pool or private payment": r"privacy pool|private (payment|transfer|transaction)s?",
    "note": r"\bnotes? (encryption|ciphertext)",
    "harvest now": r"harvest[- ]now|\bhndl\b",
    "KEM": r"\bkem\b|ml-?kem|kyber|x-?wing",
    "pqai": r"pqai|pq-ai|pq ai",
}


def git(archive, *args):
    return subprocess.run(["git", "-C", archive, *args], capture_output=True, text=True,
                          check=True).stdout.strip()


def messages(archive, channel):
    root = os.path.join(archive, channel)
    for dirpath, _dirs, files in os.walk(root):
        for f in sorted(files):
            if not f.endswith(".json"):
                continue
            path = os.path.join(dirpath, f)
            with open(path, encoding="utf-8") as fh:
                data = json.load(fh)
            for m in data if isinstance(data, list) else []:
                yield os.path.relpath(path, archive), m


def main():
    archive, since, out = sys.argv[1], sys.argv[2], sys.argv[3]
    since_dt = datetime.fromisoformat(since).replace(tzinfo=timezone.utc)
    counts, hits, last = {}, [], None
    for channel in PQ_CHANNELS + OTHER_CHANNELS:
        n = 0
        for rel, m in messages(archive, channel):
            t = datetime.fromisoformat(m["created_at"])
            if t < since_dt:
                continue
            n += 1
            last = max(last, t) if last else t
            text = re.sub(r"(https?://[^\s?)]+)\?[^\s)]*", r"\1", m.get("content", ""))
            matched = [k for k, p in PATTERNS.items() if re.search(p, text, re.IGNORECASE)]
            if matched and (channel in PQ_CHANNELS or "pqai" in matched):
                hits.append({"channel": channel, "file": rel, "created_at": m["created_at"],
                             "patterns": matched, "text": text[:240]})
        counts[channel] = n
    hits.sort(key=lambda h: h["created_at"])
    record = {
        "retrieved": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "commit": git(os.path.dirname(os.path.abspath(__file__)), "rev-parse", "HEAD"),
        "command": "python3 bench/data/count_rnd_archive.py ARCHIVE " + since + " " + out,
        "inputs": {
            "archive": "https://github.com/ethereum/eth-rnd-archive",
            "archive_commit": git(archive, "rev-parse", "HEAD"),
            "archive_commit_date": git(archive, "log", "-1", "--format=%cI"),
            "since": since,
            "pq_channels": PQ_CHANNELS,
            "other_channels": OTHER_CHANNELS,
            "patterns": PATTERNS,
            "hits_listed": "messages in the post-quantum channels matching any pattern, and "
                           "messages in the other channels matching 'pqai'",
        },
        "results": {
            "messages_since": counts,
            "pq_channels_total": sum(counts[c] for c in PQ_CHANNELS),
            "latest_message": last.isoformat() if last else None,
            "hits_by_pattern_pq_channels": {
                k: sum(1 for h in hits if h["channel"] in PQ_CHANNELS and k in h["patterns"])
                for k in PATTERNS},
            "hits": hits,
        },
    }
    if os.path.exists(out):
        sys.exit(f"{out} exists; records are never overwritten")
    with open(out, "w", encoding="utf-8") as fh:
        json.dump(record, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    print(json.dumps(record["results"]["messages_since"]), record["results"]["pq_channels_total"])
    print(json.dumps(record["results"]["hits_by_pattern_pq_channels"]))


if __name__ == "__main__":
    main()
