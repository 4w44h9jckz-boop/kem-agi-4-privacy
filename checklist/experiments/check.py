"""Experiments under profile ids (PLAN 12.3): the bytes each experiment sent, read under the
delivery profile it names.

Usage (from the repository root):
    python3 checklist/experiments/check.py                      # the newest record of each experiment
    python3 checklist/experiments/check.py RECORD...            # these records
    python3 checklist/experiments/check.py --record PATH [RECORD...]
    python3 checklist/experiments/check.py --profiles           # the experiments' own profiles: schema, rules, ids

An experiment that sends a ciphertext names, in its record, the profiles it runs under and lists
the bytes it produced:

    "profiles": {"<profile file, repository-relative>": "<the profile's id, as the experiment computed it>"},
    "produced": [
      {"kind": "announcement", "profile": "<file>", "where": "<scenario or test>", "expect": "valid",
       "schemeId": "0x..", "stealthAddress": "0x..", "ephemeralPubKey": "0x..", "metadata": "0x.."},
      {"kind": "registry-entry", "profile": "<file>", "where": "..", "expect": "valid", "schemeId": "0x..", "bytes": "0x.."},
      {"kind": "envelope", "profile": "<file>", "where": "..", "expect": "valid", "bytes": "0x.."},
      {"kind": "address", "profile": "<file>", "where": "..", "expect": "valid", "bytes": "0x..",
       "list": "0x.. (optional: the bytes the address commits to)", "commitment": "0x.. (optional)"},
      {"kind": "gap", "where": "..", "expect": "gap", "reason": ".."}
    ]

`profile` may be left out when the record names one profile. `expect` is what the experiment meant
the bytes to be, and this script reads them under the profile and gives its own verdict:

- valid: they decode under the profile. An announcement is under the profile's schemeId, its
  ephemeralPubKey and metadata join into an envelope that splits into the profile's fields with
  the suite's `ct` (the ciphertext length of the KEM the receiver lists), and the split between
  the two event fields is the one `notification` states. A registry entry or an address fits one
  of the profile's address forms, and each listed key has its suite's `pk` length.
- skipped: the envelope's suite id is not one of the profile's suites (a reserved or unknown id),
  which the profile's `unknown_suite` rule tells a receiver to skip.
- invalid: they do not decode under the profile.
- outside: an announcement or registry entry under another schemeId than the profile's.
- gap: a payment the draft cannot describe yet (PLAN 12.4), listed and not read.

A record passes if every id it names is the id of the profile file at this commit (keccak256 of the
RFC 8785 encoding of `profile`, from checklist/kitlib.py) and every verdict equals its `expect`.
The KEM descriptors are the kit's (checklist/descriptors/kems) and the experiments' own
(checklist/experiments/kems); profiles are found by path, so the kohaku-rs drill's profile in
checklist/experiments/profiles is read here and not by the kit or the draft's vectors.

Standard library only, except `--profiles`, which needs the jsonschema package.
"""
import datetime, hashlib, json, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parent.parent
sys.path.insert(0, str(HERE.parent))
import kitlib as K  # noqa: E402

RESULTS = REPO / "bench" / "results"

# the experiments that send a ciphertext: the kind of their records (bench/results/<date>-<kind>[-N].json)
EXPERIMENTS = ["wallet-scenarios", "erc-behaviour-tests", "e2e", "railgun-scenarios-devnode", "railgun-scenarios-hardhat",
               "railgun-baseline-devnode", "railgun-baseline-hardhat", "kem-swap-drill"]

# deliveries no profile here describes: two the draft cannot describe until it has a channel part
# (PLAN 12.4, notes/descriptor-gaps.md), and one the Railgun drill tries that has no channel in Railgun
GAPS = [
    {"where": "wallet scenario 8 (wallet/src/bin/scenarios.rs)",
     "reason": "no KEM per payment: Alice and Bob share a seed, and each payment goes to Alice's spending key tweaked by a PRF of it; there is no envelope to read"},
    {"where": "the public scheme 5 drafts' memos (pq-stealth-scheme5-public)",
     "reason": "a pairwise channel from a key the parties already share: the memo carries no KEM ciphertext, and the draft has no channel part to describe it"},
    {"where": "Railgun drill scenario 6, a shield to another user (railgun/scenarios.js)",
     "reason": "ShieldCiphertext has no room for a KEM ciphertext, and calldata appended to a shield does not reach the Shield event, so there is no channel to describe until the contract changes"},
]


def load_kems():
    kems = K.load_kems()
    for p in sorted((HERE / "kems").glob("*.json")):
        d = json.loads(p.read_text())
        d["_path"] = str(p.relative_to(REPO))
        kems[K.kem_id(d)] = d
    return kems


def load_profile_file(rel):
    p = REPO / rel
    d = json.loads(p.read_text())
    d["_path"] = rel
    return d


def experiment_profiles():
    return {str(p.relative_to(REPO)): load_profile_file(str(p.relative_to(REPO))) for p in sorted((HERE / "profiles").glob("*.json"))}


# ------------------------------------------------------------------------------------ reading bytes

def unhex(x):
    return K.unhex(x or "0x")


def suite_ct(p, s, kems):
    return K.suite_kem(p, s, kems)["sizes"]["ct"]


def split(fields, ct, b):
    """The envelope's fields as (name, bytes), or None if the bytes do not fit."""
    out, at = [], 0
    for f in fields:
        n = f["bytes"]
        if n == "rest":
            out.append((f["name"], b[at:]))
            at = len(b)
            continue
        n = ct if n == "ct" else n
        if at + n > len(b):
            return None
        out.append((f["name"], b[at:at + n]))
        at += n
    return out if at == len(b) else None


def read_envelope(p, kems, b):
    """(verdict, detail): an envelope under the profile, as the draft's readEnvelope reads it."""
    fields = p["envelope"]["fields"]
    if "agility" in p:
        a = p["agility"]
        w = a.get("suite_id_bytes", 1)
        if len(b) < w:
            return "invalid", "shorter than the suite id"
        sid = "0x" + b[:w].hex()
        s = next((s for s in a["suites"] if K.h2i(s["id"]) == K.h2i(sid)), None)
        if s is None:
            return "skipped", {"suite": sid, "reserved": sid in a.get("reserved_ids", [])}
        ct = suite_ct(p, s, kems)
    else:
        sid, ct = None, K.listed_kem(p, kems)["sizes"]["ct"]
    parts = split(fields, ct, b)
    if parts is None:
        return "invalid", {"suite": sid, "bytes": len(b), "kem_ct": ct, "fields": [f["name"] for f in fields]}
    return "valid", {"suite": sid, "lengths": {n: len(v) for n, v in parts}}


def carried(p, event_field):
    """The envelope fields an event field carries, from `notification.fields` ("suite_id || kem_ct"),
    or None if its text does not name envelope fields only."""
    text = p["notification"].get("fields", {}).get(event_field)
    if not text:
        return None
    names = [f["name"] for f in p["envelope"]["fields"]]
    got = [re.match(r"\s*([a-z_]+)", part).group(1) if re.match(r"\s*([a-z_]+)", part) else None for part in text.split("||")]
    return got if all(g in names for g in got) else None


def scheme_of(p):
    s = p["notification"].get("fields", {}).get("schemeId")
    return K.h2i(s) if s else None


def read_announcement(p, kems, it):
    want = scheme_of(p)
    got = K.h2i(it["schemeId"])
    if want is None:
        return "invalid", "the profile's notification has no schemeId field"
    if got != want:
        return "outside", {"schemeId": hex(got), "profile_schemeId": hex(want)}
    if len(unhex(it.get("stealthAddress"))) != 20:
        return "invalid", "stealthAddress is not 20 bytes"
    eph, meta = unhex(it["ephemeralPubKey"]), unhex(it["metadata"])
    v, d = read_envelope(p, kems, eph + meta)
    if v != "valid":
        return v, d
    first = carried(p, "ephemeralPubKey")
    if first is None:
        return "invalid", "the profile does not say which envelope fields ephemeralPubKey carries"
    if sum(d["lengths"][n] for n in first) != len(eph):
        return "invalid", {"ephemeralPubKey": len(eph), "carries": first, "lengths": d["lengths"]}
    return "valid", d


def read_keys(p, kems, vals):
    """Each listed key has its suite's pk length; ids the profile does not list are skipped by a sender."""
    out = {"listed": [], "skipped": []}
    by_id = {K.h2i(s["id"]): s for s in p.get("agility", {}).get("suites", [])}
    for i, pk in vals.get("suites", []):
        if i not in by_id:
            out["skipped"].append(f"0x{i:02x}")
            continue
        want = K.suite_kem(p, by_id[i], kems)["sizes"]["pk"]
        if len(pk) != want:
            return False, {"suite": f"0x{i:02x}", "pk": len(pk), "want": want}
        out["listed"].append(f"0x{i:02x}")
    if "kem_pk" in vals:
        want = K.listed_kem(p, kems)["sizes"]["pk"]
        if len(vals["kem_pk"]) != want:
            return False, {"kem_pk": len(vals["kem_pk"]), "want": want}
    if "spending" in vals:
        o = p.get("one_time_address", {})
        known = {K.h2i(i) for i in o.get("spending_schemes", {})}
        reserved = {K.h2i(i) for i in o.get("reserved_spending_schemes", [])}
        ids = [i for i, _ in vals["spending"]]
        if len(set(ids)) != len(ids) or set(ids) & reserved:
            return False, {"spending": [f"0x{i:02x}" for i in ids], "reserved": sorted(f"0x{i:02x}" for i in reserved)}
        out["spending"] = [f"0x{i:02x}" for i in ids if i in known]
        out["spending_skipped"] = [f"0x{i:02x}" for i in ids if i not in known]
    return True, out


def read_address(p, kems, b, it):
    try:
        form, vals = K.decode_address(p, b)
    except (ValueError, IndexError) as e:
        return "invalid", str(e)
    ok, keys = read_keys(p, kems, vals)
    if not ok:
        return "invalid", keys
    d = {"form": form, **keys}
    c = p["address"].get("commitment")
    if "commitment" in vals:
        if not c or bytes(vals["commitment"])[:1] != K.unhex(c["value"]):
            return "invalid", {"form": form, "commitment": "0x" + bytes(vals["commitment"]).hex(), "want first byte": c and c["value"]}
    if it.get("list"):
        lb = unhex(it["list"])
        try:
            lform, lvals = K.decode_address(p, lb)
        except (ValueError, IndexError) as e:
            return "invalid", f"the list: {e}"
        ok, lkeys = read_keys(p, kems, lvals)
        if not ok:
            return "invalid", {"list": lkeys}
        if not c or lform not in c["over"]:
            return "invalid", f"the list's form {lform} is not one the commitment is over"
        com = K.commitment(p, lb)
        have = vals.get("commitment")
        if have is not None and bytes(have) != com:
            return "invalid", {"commitment": "0x" + bytes(have).hex(), "of the list": "0x" + com.hex()}
        d.update({"list_form": lform, "list": lkeys, "commitment_matches": have is not None})
    if it.get("commitment"):
        if not c or form not in c["over"]:
            return "invalid", f"form {form} is not one the commitment is over"
        com = K.commitment(p, b)
        if "0x" + com.hex() != it["commitment"].lower():
            return "invalid", {"commitment": it["commitment"], "of the bytes": "0x" + com.hex()}
        d["commitment_matches"] = True
    return "valid", d


def read_entry(p, kems, it):
    want = scheme_of(p)
    got = K.h2i(it["schemeId"])
    if want is not None and got != want:
        return "outside", {"schemeId": hex(got), "profile_schemeId": hex(want)}
    return read_address(p, kems, unhex(it["bytes"]), it)


def verdict(p, kems, it):
    k = it.get("kind")
    if k == "gap":
        return "gap", it.get("reason")
    if k == "announcement":
        return read_announcement(p, kems, it)
    if k == "registry-entry":
        return read_entry(p, kems, it)
    if k == "envelope":
        return read_envelope(p, kems, unhex(it["bytes"]))
    if k == "address":
        return read_address(p, kems, unhex(it["bytes"]), it)
    return "invalid", f"unknown kind {k!r}"


# ------------------------------------------------------------------------------------ records

def newest(kind):
    pat = re.compile(rf"^\d{{4}}-\d{{2}}-\d{{2}}-{re.escape(kind)}(-\d+)?\.json$")
    recs = []
    for f in RESULTS.glob(f"*-{kind}*.json"):
        if not pat.match(f.name):
            continue
        try:
            r = json.loads(f.read_text())
        except json.JSONDecodeError:
            continue
        recs.append((r.get("retrieved") or r.get("date") or "", f.name))
    return RESULTS / max(recs)[1] if recs else None


def check_record(path, kems):
    r = json.loads(pathlib.Path(path).read_text())
    out = {"record": rel(path), "commit": r.get("commit"), "pass": True, "profiles": {}, "verdicts": {}, "mismatches": [], "gaps": []}
    profs = r.get("profiles")
    items = r.get("produced")
    if not profs or items is None:
        out.update(**{"pass": False, "error": "the record names no profile or lists no bytes"})
        return out
    loaded = {}
    for f, pid in profs.items():
        try:
            doc = load_profile_file(f)
        except FileNotFoundError:
            out["profiles"][f] = {"named": pid, "error": "no such file"}
            out["pass"] = False
            continue
        have = K.profile_id(doc)
        out["profiles"][f] = {"named": pid, "id": have, "equal": pid == have}
        out["pass"] &= pid == have
        loaded[f] = doc
    for n, it in enumerate(items):
        f = it.get("profile") or (next(iter(profs)) if len(profs) == 1 else None)
        if it.get("kind") == "gap":
            v, d = "gap", it.get("reason")
            out["gaps"].append({"where": it.get("where"), "reason": d})
        elif f not in loaded:
            v, d = "invalid", f"no profile for this item ({f})"
        else:
            v, d = verdict(loaded[f]["profile"], kems, it)
        key = f"{f}: {it.get('kind')}: {v}"
        out["verdicts"][key] = out["verdicts"].get(key, 0) + 1
        if v != it.get("expect"):
            out["pass"] = False
            if len(out["mismatches"]) < 50:
                out["mismatches"].append({"item": n, "where": it.get("where"), "kind": it.get("kind"), "expect": it.get("expect"),
                                          "verdict": v, "detail": d})
    return out


def differences(a, b):
    """The members of two profiles' identified parts that differ, by path."""
    out = []

    def walk(x, y, path):
        if isinstance(x, dict) and isinstance(y, dict):
            for k in sorted(set(x) | set(y)):
                walk(x.get(k), y.get(k), f"{path}/{k}")
        elif x != y:
            out.append(path or "/")
    walk(a["profile"], b["profile"], "")
    return out


def rel(p):
    p = pathlib.Path(p).resolve()
    return str(p.relative_to(REPO)) if p.is_relative_to(REPO) else str(p)


def sha3(p):
    return hashlib.sha3_256(pathlib.Path(p).read_bytes()).hexdigest()


def git(*a):
    return subprocess.run(["git", *a], cwd=REPO, capture_output=True, text=True).stdout.strip()


def check_profiles(kems):
    ok = True
    for rel, doc in experiment_profiles().items():
        errs = K.schema_errors(doc)
        bad = [w for good, w, _ in K.check_profile(doc, kems) if not good]
        print(f"{'ok  ' if not errs and not bad else 'FAIL'} {rel}: {K.profile_id(doc)}")
        for e in errs + bad:
            print("     " + e)
        ok &= not errs and not bad
    for p in sorted((HERE / "kems").glob("*.json")):
        d = json.loads(p.read_text())
        kid = K.kem_id(d)
        errs = K.schema_errors(d)
        bad = [w for good, w, _ in K.check_kem(kid, d, kems) if not good]
        print(f"{'ok  ' if not errs and not bad else 'FAIL'} {p.relative_to(REPO)}: {kid}")
        for e in errs + bad:
            print("     " + e)
        ok &= not errs and not bad
    return ok


def main(argv):
    kems = load_kems()
    if argv[:1] == ["--profiles"]:
        return 0 if check_profiles(kems) else 1
    record = None
    if argv[:1] == ["--record"]:
        record, argv = argv[1], argv[2:]
    paths = [pathlib.Path(a) for a in argv] or [p for p in (newest(k) for k in EXPERIMENTS) if p]
    missing = [k for k in EXPERIMENTS if not argv and newest(k) is None]
    results = [check_record(p, kems) for p in paths]
    for res in results:
        print(f"{'ok  ' if res['pass'] else 'FAIL'} {res['record']}")
        for f, d in res["profiles"].items():
            print(f"     profile {f}: {'id matches' if d.get('equal') else d}")
        for k, n in sorted(res["verdicts"].items()):
            print(f"     {n:5d} {k}")
        for m in res["mismatches"][:10]:
            print(f"     mismatch: {m}")
        if res.get("error"):
            print("     " + res["error"])
    for k in missing:
        print(f"FAIL no record of {k}")
    named = sorted({f for res in results for f in res["profiles"]})
    docs = {f: load_profile_file(f) for f in named if (REPO / f).exists()}
    diffs = {f"{a} vs {b}": differences(docs[a], docs[b]) for i, a in enumerate(named) for b in named[i + 1:] if a in docs and b in docs}
    for k, v in diffs.items():
        print(f"     {k}: {', '.join(v)}")
    print("gaps the draft cannot describe yet:")
    for g in GAPS:
        print(f"     {g['where']}: {g['reason']}")
    ok = all(r["pass"] for r in results) and not missing
    if record:
        dirty = git("status", "--porcelain", "--untracked-files=no")
        inputs = {rel(p): sha3(p) for p in paths}
        inputs.update({f: sha3(REPO / f) for f in named if (REPO / f).exists()})
        inputs.update({d["_path"]: sha3(REPO / d["_path"]) for d in kems.values()})
        inputs.update({rel: sha3(REPO / rel) for rel in ("checklist/kitlib.py", "checklist/experiments/check.py")})
        out = {"what": "the bytes each experiment produced, read under the delivery profile it names (PLAN 12.3)",
               "retrieved": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
               "commit": git("rev-parse", "HEAD"), "worktree_dirty": bool(dirty),
               "command": "python3 checklist/experiments/check.py --record " + " ".join([record, *argv]),
               "inputs": inputs, "pass": ok, "records": results, "missing": missing,
               "profile_differences": diffs, "gaps": GAPS}
        pathlib.Path(record).write_text(json.dumps(out, indent=1) + "\n")
        print(f"record: {record}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
