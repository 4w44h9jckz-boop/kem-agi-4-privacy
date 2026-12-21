"""The kit's agility module: the checks of a delivery profile's agility part (the extension of the
delivery descriptor draft that erc/erc-agile-kem-suites.md defines), derived from the profile and
run through the protocol's adapter.

The members of the agility part, and of each suite, are read from the extension's schema
(erc/assets/agile-kem-suites/agility.schema.json). Each one is
mapped, in steps.toml's `[[agility]]` tables, to the checks that test it: checks of steps 4 to 12
that kit.py already runs, the checks below that this module adds, the draft's validity rules and
the checklist's rules for the profile, or a step the protocol's team declares. kit.py records, per
adapter, each member's checks and their results (`member_table`).

The checks added here, each listed in steps.toml with its procedure and pass condition:
- s4.envelope_starts_with_the_suite_id (`suite_id_bytes`)
- s4.reserved_suite_skipped (`reserved_ids`, `unknown_suite`)
- s4.unknown_suite_listed_skipped (`unknown_suite`)
- s9.mandatory_suites_both_directions (`mandatory_suites`)
- s10.implemented_suites_within_max_active (`max_active_suites`)

The unknown suite id is chosen from the profile alone (`unknown_id`). A profile with one KEM gets
every agility check marked not applicable, and a report of what the agility part would change
(`one_kem_report`); so does a profile that delivers on a channel, without the report.
"""
import json, os

import kitlib as K

SCHEMA = K.AGILITY_SCHEMA
ACTIVE = ("default", "backup")


def members():
    """The agility part's members and each suite's, as the extension's schema names them."""
    d = json.loads(SCHEMA.read_text())["$defs"]
    top = [m for m in d["agility"]["properties"] if m != "suites"]
    return top + [f"suites.{m}" for m in d["suite"]["properties"]]


def mapping(steps_doc):
    """{member: its [[agility]] table} from steps.toml."""
    return {a["member"]: a for a in steps_doc.get("agility", [])}


def mapping_errors(steps_doc):
    """Members with no check and no declared step, tables for members the schema does not have, and
    mapped checks that steps.toml does not list."""
    mp = mapping(steps_doc)
    listed = {f"s{st['n']}.{c['id']}" for st in steps_doc["step"] for c in st.get("check", [])}
    errs = []
    for m in members():
        a = mp.get(m)
        if a is None:
            errs.append(f"{m}: no [[agility]] table")
        elif not a.get("checks") and not a.get("rules") and not a.get("declared"):
            errs.append(f"{m}: no check, no rule and no declared step")
    for m, a in mp.items():
        if m not in members():
            errs.append(f"{m}: not a member of the draft's agility part")
        for cid in a.get("checks", []):
            if cid not in listed:
                errs.append(f"{m}: {cid} is not listed in steps.toml")
    return errs


def present(prof, member):
    """Whether the profile states a member (optional members may be absent)."""
    ag = prof.get("agility")
    if ag is None:
        return False
    if member.startswith("suites."):
        return any(member[len("suites."):] in s for s in ag["suites"])
    return member in ag


def unknown_id(prof, avoid=()):
    """A suite id the profile does not know: the smallest that no suite of the profile uses, that is
    not reserved, not in the experimental range, and not in `avoid` (the adapter's own ids, such as
    its test aliases). A list carries one byte per id, so the id is below 256."""
    ag = prof["agility"]
    taken = {K.h2i(s["id"]) for s in ag["suites"]} | {K.h2i(x) for x in ag.get("reserved_ids", [])} | set(avoid)
    ex = ag.get("experimental_ids")
    lo, hi = (K.h2i(ex["first"]), K.h2i(ex["last"])) if ex else (1, 0)
    width = ag.get("suite_id_bytes", 1)
    return next(i for i in range(1, min(256, 2 ** (8 * width))) if i not in taken and not lo <= i <= hi)


def relabel(h, sid, width=1):
    """An envelope (hex) with its suite id replaced."""
    return sid.to_bytes(width, "big").hex() + h[2 * width:]


def envelope_suite(h, width=1):
    return int(h[:2 * width], 16) if len(h) >= 2 * width else None


def form_fields(prof, name):
    return next(f["fields"] for f in prof["address"]["forms"] if f["name"] == name)


def receiver_list(prof, r):
    """(form, values) of the bytes that carry a receiver's suite list: its `list` when the adapter
    gives one, else its address."""
    return K.decode_address(prof, bytes.fromhex(r.get("list", r["address"])))


def relisted(c, r, entries):
    """An address of receiver `r` whose suite list is `entries` [(id, key)], or None. When the
    address is the list's form, the kit encodes it from the profile; when the list is delivered
    beside an address that commits to it, the adapter's `relist` gives the address."""
    form, vals = receiver_list(c.prof, r)
    b = K.encode_form(form_fields(c.prof, form), {**vals, "suites": entries})
    if "list" not in r or r["list"] == r["address"]:
        return b.hex()
    if c.has("relist"):
        x = c.a("relist", rid=r["rid"], list=b.hex())
        return x.get("address")
    return None


def bad(r):
    return "error" in r or "unsupported_or_bad_request" in r


def not_found(r):
    return r.get("found") is False and not bad(r)


# ------------------------------------------------------------------ the checks this module adds

def envelope_starts_with_the_suite_id(run, c):
    p = c.pay1
    e, sid = p["envelope"], K.h2i(p["suite"])
    ct = c.ct_len(sid)
    first = envelope_suite(e, c.w)
    run.check(c.a.name, 4, "envelope_starts_with_the_suite_id", first == sid and len(e) // 2 >= c.w + ct,
              {"suite": sid, "first_field": first, "suite_id_bytes": c.w, "envelope_bytes": len(e) // 2, "kem_ct_bytes": ct,
               "fields": [f["name"] for f in c.prof["envelope"]["fields"]]})


def reserved_suite_skipped(run, c):
    e = c.pay1["envelope"]
    got = {}
    for x in c.ag.get("reserved_ids", []):
        rid = K.h2i(x)
        s = c.a("scan", rid=c.r1["rid"], pid=c.pay1["pid"], envelope=relabel(e, rid, c.w))
        got[x] = "skipped" if not_found(s) else s
    run.check(c.a.name, 4, "reserved_suite_skipped", bool(got) and all(v == "skipped" for v in got.values()), got)


def unknown_suite_listed_skipped(run, c):
    r = c.a("receiver", suites=[c.dflt, c.backup])
    _, vals = receiver_list(c.prof, r)
    first_key = bytes(vals["suites"][0][1])
    entries = [(c.unknown, os.urandom(len(first_key)))] + [(i, bytes(k)) for i, k in vals["suites"]]
    addr = relisted(c, r, entries)
    if addr is None:
        return run.gap(c.a.name, 4, "the list is delivered beside a commitment and the adapter has no relist")
    x = c.a("choose", address=addr, deny=[])
    chosen = (x.get("chosen") or {}).get("suite")
    run.check(c.a.name, 4, "unknown_suite_listed_skipped", K.h2i(chosen) == c.dflt and not bad(x),
              {"unknown": f"0x{c.unknown:02x}", "listed": [f"0x{i:02x}" for i, _ in entries], "chosen": chosen,
               **({"answer": x} if bad(x) else {})})


def mandatory_suites_both_directions(run, c):
    want = [K.h2i(x) for x in c.ag.get("mandatory_suites", [])]
    if not want:
        return
    offered = {K.h2i(s["id"]) for s in c.hello.get("suites", [])}
    got = {}
    for m in want:
        if m not in offered:
            got[f"0x{m:02x}"] = "not in the adapter's suites"
            continue
        r = c.a("receiver", suites=[m])
        if bad(r):
            got[f"0x{m:02x}"] = {"receiver": r}
            continue
        p = c.a("pay", address=r["address"])
        if "pid" not in p:
            got[f"0x{m:02x}"] = {"pay": p}
            continue
        s = c.a("scan", rid=r["rid"], pid=p["pid"], envelope=p["envelope"])
        ok = K.h2i(p.get("suite")) == m and s.get("found") is True and K.h2i(s.get("suite")) == m
        got[f"0x{m:02x}"] = "paid and found" if ok else {"paid_under": p.get("suite"), "scan": s}
    run.check(c.a.name, 9, "mandatory_suites_both_directions", all(v == "paid and found" for v in got.values()), got)


def implemented_suites_within_max_active(run, c):
    offered = [K.h2i(s["id"]) for s in c.hello.get("suites", []) if s.get("alias_of") is None]
    r = c.a("receiver", suites=offered)
    if bad(r):
        return run.check(c.a.name, 10, "implemented_suites_within_max_active", False, {"offered": offered, "receiver": r})
    _, vals = receiver_list(c.prof, r)
    listed = [i for i, _ in vals["suites"]]
    outside = [i for i in listed if i not in c.by_id]
    in_use = [i for i in listed if c.by_id.get(i, {}).get("role") != "retired"]
    mx = c.ag["max_active_suites"]
    run.check(c.a.name, 10, "implemented_suites_within_max_active", not outside and len(in_use) <= mx,
              {"offered": [f"0x{i:02x}" for i in offered], "listed": [f"0x{i:02x}" for i in listed],
               "outside_the_profile": [f"0x{i:02x}" for i in outside], "not_retired": len(in_use), "max_active_suites": mx})


CHECKS = [(4, envelope_starts_with_the_suite_id, ("pay",)),
          (4, reserved_suite_skipped, ("scan",)),
          (4, unknown_suite_listed_skipped, ("receiver", "choose")),
          (9, mandatory_suites_both_directions, ("receiver", "pay", "scan")),
          (10, implemented_suites_within_max_active, ("receiver",))]


def run_checks(run, c, guarded):
    """The agility module's own checks for one adapter, after kit.py's step 4 made its payment."""
    for step, f, ops in CHECKS:
        if not c.has(*ops):
            run.gap(c.a.name, step, f"{f.__name__}: the adapter has no {', '.join(ops)}")
        elif f in (envelope_starts_with_the_suite_id, reserved_suite_skipped) and not hasattr(c, "pay1"):
            run.gap(c.a.name, step, f"{f.__name__}: no payment was made")
        else:
            guarded(run, c.a.name, step, f, run, c)


# ------------------------------------------------------------------ results per member

def _match(cid, ch):
    """Whether a recorded check is the mapped check `sN.id` (for step 11, of any KEM)."""
    step, _, bare = cid[1:].partition(".")
    if ch["step"] != int(step):
        return False
    x = ch["id"].split(".", 1)[1]
    return (x.split(".", 1)[1] if ch["step"] == 11 and "." in x else x) == bare


def member_table(mp, doc, adapter, checks, gaps, rules):
    """For one adapter and its profile: each member's checks and their results. `rules` holds the
    (ok, what) of the draft's rules and of the checklist's rules for the profile."""
    prof = doc["profile"]
    out = {}
    for m in members():
        a = mp.get(m, {})
        if not present(prof, m):
            out[m] = {"status": "not in the profile" if "agility" in prof else
                      "not applicable: the profile delivers on a channel" if "channel" in prof else "not applicable: the profile has one KEM"}
            continue
        res = {}
        for cid in a.get("checks", []):
            got = [ch for ch in checks if ch["adapter"] == adapter and _match(cid, ch)]
            step = int(cid[1:].split(".", 1)[0])
            if got:
                res[cid] = "passed" if all(ch["ok"] for ch in got) else "failed"
            elif any(g["adapter"] == adapter and g["step"] == step for g in gaps):
                res[cid] = "gap"
            else:
                res[cid] = "not run"
        rr = {}
        for text in a.get("rules", []):
            hits = [ok for ok, what in rules if text in what]
            rr[text] = ("passed" if all(hits) else "failed") if hits else "not checked"
        vals = list(res.values()) + list(rr.values())
        if "failed" in vals:
            st = "failed"
        elif "passed" in vals:
            st = "passed"
        elif a.get("declared"):
            st = f"declared (step {a['declared']})"
        else:
            st = "not run"
        out[m] = {"status": st, "checks": res, "rules": rr, **({"declared": a["declared"]} if a.get("declared") else {})}
    return out


# ------------------------------------------------------------------ a profile with one KEM

def one_kem_report(doc, kems, mp, steps_doc=None):
    """What the agility part would change in a profile with one KEM, from the profile: the envelope
    gains the suite id in front, and each address form that carries `kem_pk` carries the suite list
    in its place, under a new version. The checks mapped to the agility part are not applicable,
    except step 11's, which test the KEM itself."""
    p = doc["profile"]
    k = kems.get(p["kem"], {}).get("kem", {})
    pk = k.get("sizes", {}).get("pk")
    fields = p["envelope"]["fields"]
    show = lambda f: f"{f['name']} ({f['bytes']})"  # noqa: E731
    forms = []
    for f in p["address"]["forms"]:
        if not any(x.get("name") == "kem_pk" for x in f["fields"]):
            continue
        now = [x["name"] + (f" ({x['bytes']})" if "bytes" in x else f" ({x['value']})" if "value" in x else " (list)") for x in f["fields"]]
        new = [("suites (list: count(1), then id(1), u16be(len) and the key per suite)" if x.get("name") == "kem_pk"
                else "version (a new value)" if x.get("name") == "version" and "value" in x else n)
               for x, n in zip(f["fields"], now)]
        forms.append({"form": f["name"], "now": now, "with_agility": new,
                      "bytes_added_for_one_suite": 4, "bytes_per_further_suite": "3 and the suite's listed key"})
    return {
        "kem": k.get("name"), "kem_id": p["kem"],
        "agility_checks": "not applicable: the profile has one KEM, so there is no suite id, suite list, order, deny, canary or pause rule to test",
        "members_not_applicable": members(),
        "checks_not_applicable": sorted({c for a in mp.values() for c in a.get("checks", []) if not c.startswith("s11.")}),
        "checks_that_still_apply": "step 11's checks of the KEM, and the descriptor checks of the profile and its KEM",
        "envelope": {"now": [show(f) for f in fields], "with_agility": ["suite_id (suite_id_bytes)"] + [show(f) for f in fields],
                     "bytes_added": "suite_id_bytes, 1 under the suites draft's core"},
        "address": forms or [{"form": None, "note": "no form carries kem_pk"}],
        "kem_pk_bytes": pk,
        "also_needed": ["a binding of the suite id into the secret (binding)", "a rule for unknown suite ids (unknown_suite)",
                        "the sender's order and deny rules (order, deny)", "max_active_suites and each suite's role",
                        "a new address version where a form's length is limited (step 6)"],
    }
