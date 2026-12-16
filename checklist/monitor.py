"""Steps 2, 9 and 10 measured from a chain: the ciphertexts an ERC-5564 announcer has stored and
how many it adds a day, the share of ERC-6538 registry entries that list a backup suite, and the
receivers and announcements per suite.

    python3 checklist/monitor.py --rpc URL --announcer ADDR --registry ADDR [--from-block N]
    python3 checklist/monitor.py --mainnet            # the singletons, through Blockscout

It reads `Announcement` and `StealthMetaAddressSet` logs. An announcement's suite is the first byte
of its ephemeralPubKey under a scheme id that uses suite ids (the profile's, 0x50514147 here);
under any other scheme id it is counted by scheme alone. A registry entry under that scheme id is
decoded as a meta-address (versions 1 and 2) to count the suites it lists; a version 3 entry is a
commitment, whose list is off chain and is counted as such. It prints JSON; nothing is scored.
Standard library only.
"""
import argparse, datetime, json, os, platform, shlex, ssl, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kitlib import keccak256  # noqa: E402

T_ANNOUNCEMENT = "0x" + keccak256(b"Announcement(uint256,address,address,bytes,bytes)").hex()
T_SET = "0x" + keccak256(b"StealthMetaAddressSet(address,uint256,bytes)").hex()
ANNOUNCER = "0x55649E01B5Df198D18D95b5cc5051630cfD45564"  # ERC-5564, "Deployment"
REGISTRY = "0x6538E6bf4B0eBd30A8Ea093027Ac2422ce5d6538"  # ERC-6538, "Deployment"
SUITE_SCHEMES = {0x50514147}
BLOCKSCOUT = "https://eth.blockscout.com/api"
MAINNET_RPC = "https://ethereum-rpc.publicnode.com"


def _ctx():
    ca = os.environ.get("SSL_CERT_FILE") or ("/root/.ccr/ca-bundle.crt" if os.path.exists("/root/.ccr/ca-bundle.crt") else None)
    return ssl.create_default_context(cafile=ca)


def _open(req):
    """One request; a rate limit (429) or a server error is retried after 2, 8, 30 and 60 seconds."""
    for wait in (2, 8, 30, 60, None):
        try:
            return json.load(urllib.request.urlopen(req, context=_ctx() if req.full_url.startswith("https") else None, timeout=120))
        except urllib.error.HTTPError as e:
            reset = e.headers.get("x-ratelimit-reset")
            if wait is None or not (e.code == 429 or e.code >= 500) or (reset and int(reset) > 120_000):
                raise RuntimeError(f"{urllib.parse.urlsplit(req.full_url).hostname}: HTTP {e.code}"
                                   + (f", rate limit resets in {int(reset) // 1000} s" if reset else "")) from None
            time.sleep(wait)


class Rpc:
    def __init__(self, url):
        self.url = url

    def call(self, method, params):
        body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
        r = _open(urllib.request.Request(self.url, data=body, headers={"content-type": "application/json", "user-agent": "checklist-monitor"}))
        if "error" in r:
            raise RuntimeError(r["error"])
        return r["result"]

    def logs(self, address, topic, lo, hi, chunk=10_000):
        out, a = [], lo
        while a <= hi:
            b = min(hi, a + chunk - 1)
            time.sleep(0.25)
            out += self.call("eth_getLogs", [{"address": address, "topics": [topic], "fromBlock": hex(a), "toBlock": hex(b)}])
            a = b + 1
        return out

    def timestamp(self, n):
        return int(self.call("eth_getBlockByNumber", [hex(n), False])["timestamp"], 16)

    def head(self):
        return int(self.call("eth_blockNumber", []), 16)


def blockscout_logs(address, topic):
    """Every log of `address` with `topic`, through Blockscout's paged logs API (1,000 a page)."""
    out, lo, seen = [], 0, set()
    while True:
        u = f"{BLOCKSCOUT}?module=logs&action=getLogs&address={address}&topic0={topic}&fromBlock={lo}&toBlock=latest"
        r = _open(urllib.request.Request(u, headers={"user-agent": "checklist-monitor"}))
        page = r.get("result") or []
        new = [x for x in page if (x["transactionHash"], x["logIndex"]) not in seen]
        for x in new:
            seen.add((x["transactionHash"], x["logIndex"]))
        out += new
        if len(page) < 1000 or not new:
            return out
        time.sleep(1)
        lo = int(page[-1]["blockNumber"], 16)


def _words(data):
    b = bytes.fromhex(data[2:])
    return b


def _abi_bytes(b, word):
    off = int.from_bytes(b[32 * word:32 * word + 32], "big")
    n = int.from_bytes(b[off:off + 32], "big")
    return b[off + 32:off + 32 + n]


def suites_listed(meta):
    """The suite ids a version 1 or 2 meta-address lists, or a string for anything else."""
    if not meta:
        return "empty"
    v = meta[0]
    try:
        if v == 0x03:
            return "commitment (list off chain)"
        if v == 0x01:
            at = 1 + 33
        elif v == 0x02:
            at, m = 2, meta[1]
            for _ in range(m):
                at += 3 + int.from_bytes(meta[at + 1:at + 3], "big")
        else:
            return f"version {v}"
        n, at, ids = meta[at], at + 1, []
        for _ in range(n):
            ids.append(meta[at])
            at += 3 + int.from_bytes(meta[at + 1:at + 3], "big")
        return ids if at == len(meta) else "does not decode"
    except IndexError:
        return "does not decode"


def measure(ann_logs, set_logs, ts_first=None, ts_last=None):
    by_scheme, by_suite, stored = Counter(), Counter(), 0
    blocks = []
    for x in ann_logs:
        scheme = int(x["topics"][1], 16)
        b = _words(x["data"])
        eph, md = _abi_bytes(b, 0), _abi_bytes(b, 1)
        stored += len(eph) + len(md)
        by_scheme[hex(scheme)] += 1
        if scheme in SUITE_SCHEMES and eph:
            by_suite[f"0x{eph[0]:02x}"] += 1
        blocks.append(int(x["blockNumber"], 16))
    latest = {}
    for x in sorted(set_logs, key=lambda x: (int(x["blockNumber"], 16), int(x["logIndex"], 16))):
        latest[(x["topics"][1], int(x["topics"][2], 16))] = _abi_bytes(_words(x["data"]), 0)
    entries = Counter(hex(s) for (_, s) in latest)
    listed = [suites_listed(m) for (_, s), m in latest.items() if s in SUITE_SCHEMES]
    lists = [x for x in listed if isinstance(x, list)]
    per_suite = Counter(f"0x{i:02x}" for x in lists for i in set(x))
    secs = ts_last - ts_first if ts_first is not None and ts_last is not None else None
    days = secs / 86400 if secs and secs >= 86400 else None  # no daily rate from less than a day
    return {
        "step_2": {"announcements": len(ann_logs), "by_scheme_id": dict(by_scheme), "ephemeral_key_and_metadata_bytes": stored,
                   "first_block": min(blocks) if blocks else None, "last_block": max(blocks) if blocks else None,
                   "seconds_between_first_and_last": secs, "days_between_first_and_last": round(days, 2) if days else None,
                   "announcements_per_day": round(len(ann_logs) / days, 3) if days else None},
        "step_9": {"registrants_by_scheme_id": dict(entries), "entries_under_suite_schemes": len(listed),
                   "listing_two_or_more_suites": sum(len(x) >= 2 for x in lists),
                   "commitments_or_undecodable": [x for x in listed if not isinstance(x, list)]},
        "step_10": {"announcements_by_suite": dict(by_suite), "suites_in_announcements": len(by_suite),
                    "receivers_per_listed_suite": dict(per_suite)},
    }


def local(rpc_url, announcer, registry, from_block=0):
    rpc = Rpc(rpc_url)
    hi = rpc.head()
    ann = rpc.logs(announcer, T_ANNOUNCEMENT, from_block, hi)
    sets = rpc.logs(registry, T_SET, from_block, hi)
    blocks = [int(x["blockNumber"], 16) for x in ann]
    return measure(ann, sets, rpc.timestamp(min(blocks)) if blocks else None, rpc.timestamp(max(blocks)) if blocks else None)


def mainnet(window=9_000):
    ann = blockscout_logs(ANNOUNCER, T_ANNOUNCEMENT)
    sets = blockscout_logs(REGISTRY, T_SET)
    rpc = Rpc(MAINNET_RPC)
    blocks = [int(x["blockNumber"], 16) for x in ann]
    out = measure(ann, sets, rpc.timestamp(min(blocks)) if blocks else None, rpc.timestamp(max(blocks)) if blocks else None)
    # Blockscout's count, checked against a public node's on the most recent window: without a token the
    # node serves logs of about the last 10,000 blocks only ("Archive requests require a personal token").
    hi = rpc.head()
    lo = hi - window
    via_rpc = len(rpc.logs(ANNOUNCER, T_ANNOUNCEMENT, lo, hi))
    via_bs = sum(lo <= b <= hi for b in blocks)
    out["sources"] = {"logs": BLOCKSCOUT, "timestamps_and_cross_check": MAINNET_RPC, "announcer": ANNOUNCER, "registry": REGISTRY,
                      "head": hi, "cross_check": {"blocks": [lo, hi], "announcements_via_blockscout": via_bs, "via_rpc": via_rpc, "equal": via_bs == via_rpc}}
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--rpc")
    ap.add_argument("--announcer")
    ap.add_argument("--registry")
    ap.add_argument("--from-block", type=int, default=0)
    ap.add_argument("--mainnet", action="store_true")
    ap.add_argument("--record", help="also write a record here, with the commit and the command")
    a = ap.parse_args()
    out = mainnet() if a.mainnet else local(a.rpc, a.announcer, a.registry, a.from_block)
    print(json.dumps(out, indent=2))
    if a.record:
        repo = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        git = lambda *x: subprocess.run(["git", *x], cwd=repo, capture_output=True, text=True).stdout.strip()
        rec = {"what": "checklist/monitor.py: announcements and registry entries counted by scheme id"
                       + (" on mainnet's ERC-5564 announcer and ERC-6538 registry; aggregate counts only" if a.mainnet else ""),
               "retrieved": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
               "commit": git("rev-parse", "HEAD"),
               "uncommitted_changes_in_checked_code": git("status", "--porcelain", "--", "checklist/monitor.py", "checklist/kitlib.py").splitlines(),
               "command": "python3 " + " ".join(shlex.quote(x) for x in sys.argv),
               "machine": {"platform": platform.platform(), "python": platform.python_version()},
               "result": out}
        with open(a.record, "w") as f:
            f.write(json.dumps(rec, indent=1) + "\n")
