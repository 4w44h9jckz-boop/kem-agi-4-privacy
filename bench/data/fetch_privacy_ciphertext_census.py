#!/usr/bin/env python3
"""How many key-exchange ciphertexts a deployed privacy protocol has put into
Ethereum's permanent history, and how large they are.

Usage: python3 bench/data/fetch_privacy_ciphertext_census.py <protocol>
       protocol: railgun | umbra | railgun-state

Written 2026-11-26 for a post on KEM agility for privacy protocols, to cover the
deployed protocols beside ERC-5564's singleton, which has its own collector,
`fetch_erc5564_announcements.py`. Privacy Pools and Tornado Cash emit no
ciphertext, as their contract sources show, so they need no census.

Sources of the addresses:
- Railgun's mainnet proxy, `0xfa7093cdd9ee6932b4eb2c9e1cde7ce00b1fa4b9`,
  deployed at block 14,737,691, from Railgun's own `shared-models`
  `src/models/network-config.ts` (`RailgunProxyContract`,
  `RailgunProxyDeploymentBlock`), at commit `b37e643`.
- Umbra's mainnet contract, `0xFb2dc580Eed955B528407b4d36FfaFe3da685401`, from
  the deployments table in ScopeLift's `umbra-protocol` README, at commit
  `8def54a`.

Method. Every log of the contract from Blockscout's public API
(`/api/v2/addresses/<address>/logs`, paged to the end), counted by topic 0.
The events that carry ciphertexts, with the signatures Blockscout decodes them
to, which match the contract sources:
- Railgun `Transact(uint256,uint256,bytes32[],(bytes32[4],bytes32,bytes32,bytes,bytes)[])`:
  one `CommitmentCiphertext` per non-unshield output, whose bytes are the four
  words, the two blinded viewing keys, `annotationData` and `memo`.
- Railgun `Shield(...,(bytes32[3],bytes32)[],uint256[])`: one `ShieldCiphertext`
  per shielded commitment, 128 bytes.
- Umbra `Announcement(address,uint256,address,bytes32,bytes32)`: `pkx` and
  `ciphertext`, 64 bytes.
Sizes come from Blockscout's decoded parameters; a log it did not decode is
counted, and its bytes are not.

Exclusions: one indexer, Blockscout, not checked against a node; mainnet only;
the proxies and contracts named, not every deployment or chain; logs counted,
not verified as real payments.
"""
import json, sys, time, urllib.parse
sys.path.insert(0, "bench/data")
from _snapshot import get, write_snapshot

PROTOCOLS = {
    "railgun": {
        "address": "0xfa7093cdd9ee6932b4eb2c9e1cde7ce00b1fa4b9",
        "events": {
            "0x56a618cda1e34057b7f849a5792f6c8587a2dbe11c83d0254e72cb3daffda7d1": "Transact",
            "0x3a5b9dc26075a3801a6ddccf95fec485bb7500a91b44cec1add984c21ee6db3b": "Shield",
        },
    },
    "umbra": {
        "address": "0xFb2dc580Eed955B528407b4d36FfaFe3da685401",
        "events": {"0x29877766fa2bfe3b90008d6d92f965eca91cbc5757ed775740e460799fb92219": "Announcement"},
    },
}


def hexlen(v):
    if isinstance(v, str) and v.startswith("0x"):
        return (len(v) - 2) // 2
    if isinstance(v, list):
        return sum(hexlen(x) for x in v)
    return 0


def param(dec, name):
    for p in (dec or {}).get("parameters", []):
        if p.get("name") == name:
            return p.get("value")
    return None


def railgun_state(url="https://ethereum-rpc.publicnode.com"):
    """Railgun's commitment tree size from its own public state, one call each:
    `treeNumber()` and `nextLeafIndex()` of `Commitments.sol`, whose
    `TREE_DEPTH` is 16. A tree is abandoned when a batch would overflow it, so
    `treeNumber * 2**16 + nextLeafIndex` bounds the leaves ever inserted from
    above, by at most one batch per abandoned tree."""
    from _snapshot import rpc
    from _keccak import keccak256
    addr = PROTOCOLS["railgun"]["address"]
    out = {}
    for fn in ("treeNumber()", "nextLeafIndex()"):
        sel = "0x" + keccak256(fn.encode()).hex()[:8]
        out[fn] = int(rpc(url, "eth_call", [{"to": addr, "data": sel}, "latest"]), 16)
    head = int(rpc(url, "eth_blockNumber", []), 16)
    bound = out["treeNumber()"] * 2 ** 16 + out["nextLeafIndex()"]
    dep = 14737691  # RailgunProxyDeploymentBlock in shared-models' network-config.ts
    dep_ts = json.loads(get("https://eth.blockscout.com/api/v2/blocks/%d" % dep, timeout=60))["timestamp"]
    path = write_snapshot("railgun-commitment-tree-size", {
        "rpc": url, "address": addr, "block": head, "calls": out, "tree_depth": 16,
        "deployment_block": dep, "deployment_timestamp": dep_ts,
        "leaves_upper_bound": bound,
        "exclusions": "latest state at one block, one RPC; an upper bound, short by the unfilled tail of each abandoned tree"})
    print(out, bound, path)


def main():
    proto = sys.argv[1]
    if proto == "railgun-state":
        return railgun_state()
    cfg = PROTOCOLS[proto]
    base = "https://eth.blockscout.com/api/v2/addresses/" + cfg["address"] + "/logs"
    params, pages = "", 0
    counts, ct_items, ct_bytes, undecoded, per_year = {}, {}, {}, {}, {}
    first = last = None
    while True:
        for attempt in range(8):
            try:
                j = json.loads(get(base + params, timeout=90))
                break
            except Exception:
                time.sleep(3 * (attempt + 1))
        else:
            raise RuntimeError("blockscout kept failing at page %d" % pages)
        pages += 1
        for lg in j["items"]:
            t0 = lg["topics"][0] if lg["topics"] else None
            name = cfg["events"].get(t0)
            counts[name or "other"] = counts.get(name or "other", 0) + 1
            if not name:
                continue
            n, ts = int(lg["block_number"]), lg.get("block_timestamp") or ""
            first = (n, ts) if first is None or n < first[0] else first
            last = (n, ts) if last is None or n > last[0] else last
            dec = lg.get("decoded")
            if name == "Transact":
                v = param(dec, "ciphertext")
            elif name == "Shield":
                v = param(dec, "shieldCiphertext")
            else:
                v = [param(dec, "pkx"), param(dec, "ciphertext")] if dec else None
            if v is None:
                undecoded[name] = undecoded.get(name, 0) + 1
                continue
            items = len(v) if name in ("Transact", "Shield") else 1
            ct_items[name] = ct_items.get(name, 0) + items
            ct_bytes[name] = ct_bytes.get(name, 0) + hexlen(v)
            y = ts[:4]
            per_year[y] = per_year.get(y, 0) + items
        nxt = j.get("next_page_params")
        if not nxt:
            break
        params = "?" + urllib.parse.urlencode(nxt)
        if pages % 200 == 0:
            print(pages, counts, flush=True)
        time.sleep(0.1)
    path = write_snapshot(f"privacy-ciphertext-census-{proto}", {
        "protocol": proto, "address": cfg["address"], "source": base, "pages": pages,
        "events_by_name": counts, "ciphertexts_by_event": ct_items, "ciphertext_bytes_by_event": ct_bytes,
        "undecoded_logs_by_event": undecoded, "ciphertexts_per_year": dict(sorted(per_year.items())),
        "first": {"block": first[0], "timestamp": first[1]} if first else None,
        "last": {"block": last[0], "timestamp": last[1]} if last else None,
        "exclusions": ("one indexer, Blockscout, not checked against a node; mainnet only; the named "
                       "contract only; sizes only where Blockscout decoded the log"),
    })
    print(counts, ct_items, ct_bytes, undecoded, path)


if __name__ == "__main__":
    main()
