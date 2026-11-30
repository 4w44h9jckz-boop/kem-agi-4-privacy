"""Shared boilerplate for collection scripts: dated, non-overwriting snapshots
carrying retrieval time, commit and command, so every number names its source."""
import datetime, json, os, subprocess, sys, urllib.request, urllib.error

UA = {"User-Agent": "kem-agility-collector/1.0 (research)"}

def get(url, timeout=30, data=None, headers=None):
    h = dict(UA); h.update(headers or {})
    req = urllib.request.Request(url, headers=h, data=data)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()

def rpc(url, method, params, timeout=30):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    out = get(url, timeout=timeout, data=body, headers={"Content-Type": "application/json"})
    j = json.loads(out)
    if "error" in j: raise RuntimeError(j["error"])
    return j["result"]

def write_snapshot(name, payload):
    now = datetime.datetime.now(datetime.timezone.utc)
    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    payload = {"retrieved": now.isoformat(), "commit": commit,
               "command": "python3 " + " ".join(sys.argv), **payload}
    day = now.strftime("%Y-%m-%d")
    path = f"bench/results/{day}-{name}.json"; k = 1
    while os.path.exists(path):
        k += 1; path = f"bench/results/{day}-{name}-{k}.json"
    with open(path, "w") as fh: json.dump(payload, fh, indent=2)
    return path
