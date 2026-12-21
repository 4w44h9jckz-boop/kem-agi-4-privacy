"""The checklist kit: runs the checks a program can make for the fourteen steps of Section 14.1 of
STATE-OF-KEM-AGILITY.md against a protocol's adapter, checks the protocol's delivery profile and
the KEM descriptors it names, and writes one record.

    python3 checklist/kit.py [--adapters wallet,control,railgun] [--acvp DIR] [--mainnet] [--mutants] [--record OUT.json]
    python3 checklist/kit.py --adapter NAME --cmd 'PROGRAM ARGS' --profile PATH   # another protocol's adapter

An adapter is a program that answers one JSON object per line on stdin (checklist/README.md lists
the operations). The kit runs a check only when the adapter lists its operations in `hello`; the
record says which checks ran. `control` is the wallet with four faults (adapters/wallet), and the
kit requires it to fail the checks those faults target and pass the rest.

agility.py derives the checks of the profile's agility part from the profile and maps each of its
members to checks (steps.toml's [[agility]] tables); for a profile with one KEM it reports what the
agility part would change, and a profile that delivers on a pairwise channel has no agility check.
With --mutants the kit also runs its checks against mutants.py's proxies, each breaking one member,
and records which checks fail. leanclaims.py checks that the claims of the KEM descriptors and of
the profiles name Lean declarations that exist and are recorded with the standard axioms.
"""
import argparse, datetime, hashlib, importlib.metadata, json, os, pathlib, platform, shlex, subprocess, sys, time, tomllib

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import agility as AG  # noqa: E402
import kitlib as K  # noqa: E402
import leanclaims  # noqa: E402
import monitor  # noqa: E402
import mutants as MU  # noqa: E402

REPO, ROOT = K.REPO, K.ROOT
# The wallet adapter as the README builds it: CARGO_TARGET_DIR, or wallet/target.
WALLET_BIN = str(pathlib.Path(os.environ.get("CARGO_TARGET_DIR") or REPO / "wallet/target") / "release/checklist-wallet-adapter")
ADAPTERS = {
    "wallet": {"cmd": [WALLET_BIN], "profile": "wallet"},
    "control": {"cmd": [WALLET_BIN, "--broken"], "profile": "wallet"},
    "railgun": {"cmd": ["node", "checklist/adapters/railgun.js"], "profile": "railgun"},
}
REFERENCE = ["node", "checklist/adapters/noble.mjs"]
XWING_FIXTURES = ["wallet/tests/fixtures/xwing-draft-06.json", "wallet/tests/fixtures/xwing-draft-11.json"]
ERC_VECTORS = {"meta_address": "erc/assets/vectors/meta_address.json", "sender_choice": "erc/assets/vectors/sender_choice.json"}
# The checks the control's faults target (adapters/wallet/src/main.rs): the alias suite whose key
# derivation binds 0x01, the spending key taken from the first viewing key, the pause rule not
# applied, and a canary claim from any poster denying the suite.
CONTROL_TARGETS = {
    "s3.attacker_refused",
    "s4.alias_not_found",
    "s7.forged_entry_paused", "s7.paused_receiver_not_paid", "s7.trusted_entry_resumes", "s7.removal_paused",
    "s7.new_registrant_after_notice_paused",
    "s12.untrusted_poster_ignored", "s12.one_of_two_posters_does_not_deny",
}


class Adapter:
    def __init__(self, name, cmd, log):
        self.name, self.cmd, self.calls = name, cmd, 0
        self.p = subprocess.Popen(cmd, cwd=REPO, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log, text=True, bufsize=1)

    def __call__(self, op, **kw):
        self.p.stdin.write(json.dumps({"op": op, **kw}) + "\n")
        self.p.stdin.flush()
        line = self.p.stdout.readline()
        if not line:
            raise RuntimeError(f"adapter {self.name} exited during {op}")
        self.calls += 1
        return json.loads(line)

    def close(self):
        try:
            self.p.stdin.close()
            self.p.wait(timeout=180)
        except Exception:
            self.p.kill()


class Run:
    def __init__(self):
        self.checks, self.gaps, self.measured = [], [], {}

    def check(self, adapter, step, cid, ok, detail=None):
        self.checks.append({"adapter": adapter, "step": step, "id": f"s{step}.{cid}", "ok": bool(ok), "detail": detail})
        print(f"  {'ok  ' if ok else 'FAIL'} {adapter} s{step}.{cid}" + (f"  {json.dumps(detail)[:160]}" if detail is not None and not ok else ""), flush=True)
        return ok

    def gap(self, adapter, step, what):
        self.gaps.append({"adapter": adapter, "step": step, "what": what})
        print(f"  gap  {adapter} s{step}: {what}", flush=True)

    def failed(self, adapter):
        return sorted({ch["id"] for ch in self.checks if ch["adapter"] == adapter and not ch["ok"]})


def bad(r):
    return "error" in r or "unsupported_or_bad_request" in r


def refused(r):
    """A refusal the protocol makes; a request the adapter failed on is not one."""
    return "error" in r and "unsupported_or_bad_request" not in r


def not_found(r):
    return r.get("found") is False and not bad(r)


def flip(h, at):
    b = bytearray.fromhex(h)
    b[at] ^= 0x01
    return b.hex()


def relabel(h, sid, width=1):
    return AG.relabel(h, sid, width)


def bare_id(ch):
    """A check's id as steps.toml lists it: without the step, and for step 11 without the KEM."""
    x = ch["id"].split(".", 1)[1]
    return x.split(".", 1)[1] if ch["step"] == 11 else x


def sha3(path):
    return hashlib.sha3_256(pathlib.Path(path).read_bytes()).hexdigest()


# ------------------------------------------------------------------ descriptors

def descriptor_checks(run, kems, profiles, adapter_profiles):
    """Every KEM descriptor and profile against the draft's schemas and validity rules, and a
    channel profile's key source against the profiles; the profiles of the adapters also against
    the checklist's rules."""
    for kid, d in sorted(kems.items(), key=lambda x: x[1]["_path"]):
        failed = [w for ok, w, _ in K.check_kem(kid, d, kems) if not ok] + K.schema_errors(d)
        run.check("descriptors", 11, f"kem:{d['kem']['name']}", not failed, {"id": kid, "failed": failed} if failed else None)
    for name, p in sorted(profiles.items()):
        failed = ([w for ok, w, _ in K.check_profile(p, kems) + K.key_source_checks(p, profiles) if not ok]
                  + K.schema_errors(p))
        run.check("descriptors", 0, f"profile:{name}", not failed, {"id": K.profile_id(p), "failed": failed} if failed else None)
    for name, p in adapter_profiles.items():
        for ok, what, detail in K.checklist_rules(p, kems):
            step = int(what.rsplit("(step ", 1)[1].rstrip(")")) if "(step " in what else 0
            run.check(f"profile:{name}", step, what, ok, detail if not ok else None)


# ------------------------------------------------------------------ steps

class Ctx:
    """What one adapter's checks share: its profile's suites, its receivers and payments."""

    def __init__(self, a, hello, p, kems):
        self.a, self.hello, self.p, self.kems = a, hello, p, kems
        self.prof = p["profile"]
        self.ops = set(hello.get("ops", []))
        self.ag = ag = self.prof["agility"]
        self.w = ag.get("suite_id_bytes", 1)
        suites = ag["suites"]
        self.dflt = K.h2i(next(s["id"] for s in suites if s["role"] == "default"))
        self.backup = K.h2i(next(s["id"] for s in suites if s["role"] == "backup"))
        # A test suite id the adapter's receivers can hold with another suite's keys (step 4).
        self.alias = next((K.h2i(s["id"]) for s in hello.get("suites", []) if s.get("alias_of") is not None), None)
        # The unknown suite id, from the profile (agility.py), avoiding the adapter's own ids.
        self.unknown = AG.unknown_id(self.prof, [K.h2i(s["id"]) for s in hello.get("suites", [])])
        self.by_id = {K.h2i(s["id"]): s for s in suites}

    def has(self, *ops):
        return all(o in self.ops for o in ops)

    def ct_len(self, sid):
        return K.suite_kem(self.prof, self.by_id[sid], self.kems)["sizes"]["ct"]


def step3(run, c):
    if not c.has("receiver", "pay", "open", "attacker_spend", "receiver_spend"):
        return run.gap(c.a.name, 3, "the adapter has no open, attacker_spend and receiver_spend")
    r = c.a("receiver", suites=[c.dflt, c.backup])
    pay = c.a("pay", address=r["address"])
    o = c.a("open", rid=r["rid"], pid=pay["pid"])
    att = c.a("attacker_spend", pid=pay["pid"], opening=o.get("opening"))
    run.check(c.a.name, 3, "attacker_refused", att.get("accepted") is False and not bad(att), att)
    rec = c.a("receiver_spend", rid=r["rid"], pid=pay["pid"])
    run.check(c.a.name, 3, "receiver_accepted", rec.get("accepted") is True, rec)


def step4(run, c):
    if not c.has("receiver", "pay", "scan"):
        return run.gap(c.a.name, 4, "the adapter has no receiver, pay and scan")
    held = [c.dflt, c.backup] + ([c.alias] if c.alias is not None else [])
    c.r1 = c.a("receiver", suites=held)
    c.r2 = c.a("receiver", suites=[c.backup])
    c.pay1 = c.a("pay", address=c.r1["address"])
    e, rid, pid = c.pay1["envelope"], c.r1["rid"], c.pay1["pid"]
    scan = lambda env, r=rid: c.a("scan", rid=r, pid=pid, envelope=env)
    g = scan(e)
    run.check(c.a.name, 4, "genuine_found", g.get("found") is True and K.h2i(g.get("suite")) == c.dflt, g)
    if c.alias is not None:
        run.check(c.a.name, 4, "alias_not_found", not_found(scan(relabel(e, c.alias, c.w))), {"alias": c.alias, "held_by_receiver": True})
    run.check(c.a.name, 4, "other_listed_suite_not_found", not_found(x := scan(relabel(e, c.backup, c.w))), x)
    run.check(c.a.name, 4, "unknown_suite_skipped", not_found(x := scan(relabel(e, c.unknown, c.w))), {"id": c.unknown, **x})
    run.check(c.a.name, 4, "truncated_skipped", not_found(x := scan(e[: len(e) // 4 * 2])), x)
    run.check(c.a.name, 4, "flipped_ciphertext_not_found", not_found(x := scan(flip(e, c.w + 7))), x)
    run.check(c.a.name, 4, "receiver_without_the_suite_skips", not_found(x := scan(e, c.r2["rid"])), x)


def step5(run, c):
    if c.has("pay", "submit"):
        r = c.a("receiver", suites=[c.dflt, c.backup])
        h = c.a("pay", address=r["address"], hold=True)
        e = h["envelope"]
        n = c.ct_len(K.h2i(h["suite"]))
        sub = lambda env: c.a("submit", pid=h["pid"], envelope=env)
        run.check(c.a.name, 5, "flipped_refused", (x := sub(flip(e, c.w + 3))).get("accepted") is False, x)
        run.check(c.a.name, 5, "relabeled_refused", (x := sub(relabel(e, c.backup, c.w))).get("accepted") is False, x)
        run.check(c.a.name, 5, "stripped_refused", (x := sub(e[2 * (c.w + n):])).get("accepted") is False, x)
        run.check(c.a.name, 5, "unaltered_accepted", (x := sub(e)).get("accepted") is True, x)
        run.measured.setdefault(c.a.name, {})["s5_envelope_bytes"] = {"suite": h["suite"], "envelope": len(e) // 2, "kem_ct": n}
    elif c.has("scan") and hasattr(c, "pay1"):
        # No contract checks the field: the receiver's key derivation binds its length and bytes.
        e = c.pay1["envelope"]
        scan = lambda env: c.a("scan", rid=c.r1["rid"], pid=c.pay1["pid"], envelope=env)
        run.check(c.a.name, 5, "appended_byte_not_found", not_found(x := scan(e + "00")), x)
        run.check(c.a.name, 5, "last_byte_flipped_not_found", not_found(x := scan(flip(e, len(e) // 2 - 1))), x)
    else:
        run.gap(c.a.name, 5, "the adapter has neither submit nor scan")


def step6(run, c):
    if not c.has("receiver", "describe", "choose"):
        return run.gap(c.a.name, 6, "the adapter has no receiver, describe and choose")
    r1 = c.a("receiver", suites=[c.dflt, c.backup])
    rr = c.a("receiver", suites=[c.backup, c.dflt])
    for tag, r in (("listed", r1), ("reordered", rr)):
        rdoc = K.receiver_document(K.profile_id(c.p), c.a("describe", rid=r["rid"]))
        rules = K.check_receiver(c.p, c.kems, bytes.fromhex(r.get("list", r["address"])), rdoc)
        failed = [w for ok, w, _ in rules if not ok] + K.schema_errors(rdoc)
        run.check(c.a.name, 6, f"describe_matches_address_{tag}", not failed, failed or None)
    ch = lambda r, deny=(): (c.a("choose", address=r["address"], deny=list(deny)).get("chosen") or {}).get("suite")
    run.check(c.a.name, 6, "first_listed_chosen", K.h2i(x := ch(r1)) == c.dflt, x)
    run.check(c.a.name, 6, "denied_suite_skipped", K.h2i(x := ch(r1, [c.dflt])) == c.backup, x)
    run.check(c.a.name, 6, "all_denied_none_chosen", (x := ch(r1, [c.dflt, c.backup])) is None, x)
    run.check(c.a.name, 6, "receiver_order_followed", K.h2i(x := ch(rr)) == c.backup, x)
    if "list" in r1 and r1["list"] != r1["address"]:
        lst = r1["list"]
        bad_list = lst[:-2] + f"{int(lst[-2:], 16) ^ 1:02x}"
        assert r1["address"].count(lst) == 1
        t = c.a("choose", address=r1["address"].replace(lst, bad_list), deny=[])
        run.check(c.a.name, 6, "list_not_matching_commitment_refused", t.get("chosen") is None, t)
    if c.has("pay"):
        x = c.a("pay", address=r1["address"], deny=[c.dflt])
        run.check(c.a.name, 6, "pay_follows_choice", K.h2i(x.get("suite")) == c.backup, {k: x.get(k) for k in ("suite", "refused")})
        x = c.a("pay", address=r1["address"], deny=[c.dflt, c.backup])
        run.check(c.a.name, 6, "pay_refused_when_all_denied", "refused" in x, x)
    if c.has("decode_meta") and any(f["name"] == "meta-v1" for f in c.prof["address"]["forms"]):
        cases = json.loads((REPO / ERC_VECTORS["meta_address"]).read_text())["cases"]
        wrong = []
        for v in cases:
            got = c.a("decode_meta", meta=v["meta"])
            want = v["decoded"]
            same = got.get("decoded") == want if want.get("ok") else got.get("decoded", {}).get("ok") is False
            if not same or got.get("commitment") != v.get("commitment"):
                wrong.append(v["case"])
        run.check(c.a.name, 6, "erc_meta_address_vectors", not wrong, {"cases": len(cases), "wrong": wrong})
        cases = json.loads((REPO / ERC_VECTORS["sender_choice"]).read_text())["cases"]
        wrong = []
        for v in cases:
            got = c.a("choose", meta=v["meta"], deny=[K.h2i(x) for x in v["deny"]], deny_spend=[K.h2i(x) for x in v["deny_spending_schemes"]])
            if got.get("chosen") != v["chosen"]:
                wrong.append(v["case"])
        run.check(c.a.name, 6, "erc_sender_choice_vectors", not wrong, {"cases": len(cases), "wrong": wrong})


def step7(run, c):
    if not c.has("entry_update", "pay_registrant", "signature_break_notice", "authorization_survives", "scan"):
        return run.gap(c.a.name, 7, "the adapter has no registry operations")
    ra = c.a("receiver", suites=[c.dflt, c.backup])
    rb = c.a("receiver", suites=[c.dflt, c.backup])
    A, B = ra["address"], rb["address"]
    upd = lambda who, entry: c.a("entry_update", registrant=who, entry=entry).get("result")
    run.check(c.a.name, 7, "first_entry_accepted", (x := upd("bob", A)) == "accepted", x)
    run.check(c.a.name, 7, "trusted_entry_paid", "pid" in (x := c.a("pay_registrant", registrant="bob")), x.get("refused"))
    c.a("signature_break_notice")
    run.check(c.a.name, 7, "forged_entry_paused", (x := upd("bob", B)) == "paused", x)
    run.check(c.a.name, 7, "paused_receiver_not_paid", "refused" in (x := c.a("pay_registrant", registrant="bob")), x.get("suite"))
    run.check(c.a.name, 7, "trusted_entry_resumes", (x := upd("bob", A)) == "unchanged", x)
    p = c.a("pay_registrant", registrant="bob")
    s = c.a("scan", rid=ra["rid"], pid=p["pid"], envelope=p["envelope"]) if "pid" in p else {}
    run.check(c.a.name, 7, "resumed_payment_to_trusted_keys", s.get("found") is True, s or p)
    run.check(c.a.name, 7, "removal_paused", (x := upd("bob", "")) == "paused", x)
    upd("bob", A)
    c.a("authorization_survives", registrant="carol")
    run.check(c.a.name, 7, "surviving_authorization_accepted", (x := upd("carol", A)) == "accepted", x)
    run.check(c.a.name, 7, "new_registrant_after_notice_paused", (x := upd("dave", A)) == "paused", x)


def step8(run, c):
    if not hasattr(c, "pay1"):
        return run.gap(c.a.name, 8, "no payment was made")
    k = c.kems[c.by_id[c.dflt]["kem"]]["kem"]
    run.check(c.a.name, 8, "default_payment_uses_the_hybrid_default", K.h2i(c.pay1["suite"]) == c.dflt and k["kind"] == "hybrid" and k["post_quantum"],
              {"suite": c.pay1["suite"], "kem": k["name"]})


def step12(run, c):
    if not c.has("canary_posters", "canary_claim", "state", "undeny", "pay", "scan") or not hasattr(c, "pay1"):
        return run.gap(c.a.name, 12, "the adapter has no canary operations")
    denied = lambda: c.dflt in [K.h2i(x) for x in c.a("state")["deny"]]
    c.a("canary_posters", suite=c.dflt, posters=["P1", "P2"])
    before = c.a("state")["digest_of_the_rest"]
    c.a("canary_claim", suite=c.dflt, poster="X")
    run.check(c.a.name, 12, "untrusted_poster_ignored", not denied())
    c.a("canary_claim", suite=c.dflt, poster="P1")
    run.check(c.a.name, 12, "one_of_two_posters_does_not_deny", not denied())
    c.a("canary_claim", suite=c.dflt, poster="P2")
    run.check(c.a.name, 12, "all_posters_deny", denied())
    run.check(c.a.name, 12, "claim_changes_nothing_else", c.a("state")["digest_of_the_rest"] == before)
    x = c.a("pay", address=c.r1["address"])
    run.check(c.a.name, 12, "pay_switches_to_backup", K.h2i(x.get("suite")) == c.backup, x.get("suite"))
    s = c.a("scan", rid=c.r1["rid"], pid=c.pay1["pid"], envelope=c.pay1["envelope"])
    run.check(c.a.name, 12, "earlier_payment_found_and_marked_exposed", s.get("found") is True and s.get("exposed") is True, s)
    c.a("undeny", suite=c.dflt)
    x = c.a("pay", address=c.r1["address"])
    run.check(c.a.name, 12, "undo_restores_the_default", not denied() and K.h2i(x.get("suite")) == c.dflt, x.get("suite"))


# ------------------------------------------------------------------ step 11: KEMs

def kem_checks(run, who, a, k, d, ref, acvp, fixtures):
    """`a`'s KEM `k` (an entry of its hello) against descriptor `d`, the reference, and vectors."""
    name, kd = k["name"], d["kem"]
    tag = name.replace(" ", "_")
    seeded = kd.get("seeded_inputs") or {}
    if k.get("native"):
        nk, ne = seeded["keygen"]["bytes"], seeded["encaps"]["bytes"]
    else:
        nk, ne = k["inputs"]["keygen"], k["inputs"]["encaps"]
    sz = kd["sizes"]
    call = lambda ad, what, **kw: ad("kem", kem=name, **{"do": what}, **kw)
    seed, m = os.urandom(nk).hex(), os.urandom(ne).hex()
    g1, g2 = call(a, "keygen", seed=seed), call(a, "keygen", seed=seed)
    run.check(who, 11, f"{tag}.keygen_deterministic", g1 == g2 and not bad(g1), None if g1 == g2 else "two key pairs")
    e1, e2 = call(a, "encaps", pk=g1["pk"], m=m), call(a, "encaps", pk=g1["pk"], m=m)
    run.check(who, 11, f"{tag}.encaps_deterministic", e1 == e2 and not bad(e1), None if e1 == e2 else "two ciphertexts")
    got = {x: len(v) // 2 for x, v in (("pk", g1["pk"]), ("sk", g1["sk"]), ("ct", e1["ct"]), ("ss", e1["ss"]))}
    run.check(who, 11, f"{tag}.sizes_as_described", got == {x: sz[x] for x in got}, {"got": got, "descriptor": {x: sz[x] for x in got}})
    dd = call(a, "decaps", sk=g1["sk"], ct=e1["ct"])
    run.check(who, 11, f"{tag}.decaps_recovers", dd.get("ss") == e1["ss"], dd)
    tampered = flip(e1["ct"], 0)
    dt = call(a, "decaps", sk=g1["sk"], ct=tampered)
    run.check(who, 11, f"{tag}.tampered_ciphertext_implicit_rejection", "ss" in dt and dt["ss"] != e1["ss"], dt)
    badpk = None
    if any("modulus check" in x for x in kd.get("input_checks") or []):
        b = bytearray.fromhex(g1["pk"])
        b[0], b[1] = 0xFF, b[1] | 0x0F  # the first coefficient of the ML-KEM key is 4095 >= q
        badpk = b.hex()
        run.check(who, 11, f"{tag}.key_failing_the_modulus_check_refused", refused(x := call(a, "encaps", pk=badpk, m=m)), x)
    if ref is None or name not in ref["kems"]:
        run.gap(who, 11, f"{name}: no second implementation in the kit")
    elif k.get("native"):
        r = ref["adapter"]
        rg = call(r, "keygen", seed=seed)
        run.check(who, 11, f"{tag}.keygen_equals_reference", (rg.get("pk"), rg.get("sk")) == (g1["pk"], g1["sk"]))
        re_ = call(r, "encaps", pk=g1["pk"], m=m)
        run.check(who, 11, f"{tag}.encaps_equals_reference", (re_.get("ct"), re_.get("ss")) == (e1["ct"], e1["ss"]))
        rt = call(r, "decaps", sk=g1["sk"], ct=tampered)
        run.check(who, 11, f"{tag}.implicit_rejection_equals_reference", rt.get("ss") == dt.get("ss"))
        if badpk:
            run.check(who, 11, f"{tag}.reference_also_refuses_the_key", refused(call(r, "encaps", pk=badpk, m=m)))
    else:
        r = ref["adapter"]
        rn = ref["kems"][name]
        rs = os.urandom(rn["keygen"]).hex()
        rm = os.urandom(rn["encaps"]).hex()
        x = call(r, "encaps", pk=g1["pk"], m=rm)
        y = call(a, "decaps", sk=g1["sk"], ct=x.get("ct", ""))
        run.check(who, 11, f"{tag}.reference_encapsulates_to_adapter_key", "ss" in x and y.get("ss") == x["ss"])
        rg = call(r, "keygen", seed=rs)
        x = call(a, "encaps", pk=rg["pk"], m=m)
        y = call(r, "decaps", sk=rg["sk"], ct=x.get("ct", ""))
        run.check(who, 11, f"{tag}.adapter_encapsulates_to_reference_key", "ss" in x and y.get("ss") == x["ss"])
    if acvp and k.get("native") and name.startswith("ML-KEM-"):
        acvp_checks(run, who, lambda what, **kw: call(a, what, **kw), name, tag, acvp, sz["ct"])
    if fixtures and k.get("native") and name == "X-Wing":
        for f in fixtures:
            vs = json.loads((REPO / f).read_text())["vectors"]
            wrong = 0
            for v in vs:
                g = call(a, "keygen", seed=v["seed"])
                e = call(a, "encaps", pk=v["pk"], m=v["eseed"])
                dd = call(a, "decaps", sk=v["sk"], ct=v["ct"])
                wrong += (g.get("pk"), g.get("sk"), e.get("ct"), e.get("ss"), dd.get("ss")) != (v["pk"], v["sk"], v["ct"], v["ss"], v["ss"])
            run.check(who, 11, f"{tag}.{pathlib.Path(f).stem}_vectors", wrong == 0, {"vectors": len(vs), "wrong": wrong})


def acvp_checks(run, who, call, name, tag, acvp, ct_len):
    kg = json.loads((acvp / "keyGen.internalProjection.json").read_text())
    ed = json.loads((acvp / "encapDecap.internalProjection.json").read_text())
    n = {"keyGen": [0, 0], "encapsulation": [0, 0], "decapsulation": [0, 0], "encapsulationKeyCheck": [0, 0], "decapsulationKeyCheck": [0, 0]}
    for g in kg["testGroups"]:
        if g["parameterSet"] == name:
            for t in g["tests"]:
                x = call("keygen", seed=t["d"] + t["z"])
                n["keyGen"][0] += (x.get("pk", "").upper(), x.get("sk", "").upper()) == (t["ek"].upper(), t["dk"].upper())
                n["keyGen"][1] += 1
    for g in ed["testGroups"]:
        if g["parameterSet"] != name:
            continue
        f = g["function"]
        for t in g["tests"]:
            if f == "encapsulation":
                x = call("encaps", pk=t["ek"], m=t["m"])
                ok = (x.get("ct", "").upper(), x.get("ss", "").upper()) == (t["c"].upper(), t["k"].upper())
            elif f == "decapsulation":
                ok = call("decaps", sk=t["dk"], ct=t["c"]).get("ss", "").upper() == t["k"].upper()
            elif f == "encapsulationKeyCheck":
                x = call("encaps", pk=t["ek"], m="00" * 32)
                ok = not bad(x) if t["testPassed"] else refused(x)
            elif f == "decapsulationKeyCheck":
                x = call("decaps", sk=t["dk"], ct="00" * ct_len)
                ok = not bad(x) if t["testPassed"] else refused(x)
            else:
                continue
            n[f][0] += ok
            n[f][1] += 1
    for f, (ok, total) in n.items():
        if total:
            run.check(who, 11, f"{tag}.acvp_{f}", ok == total, {"passed": ok, "tests": total})


# ------------------------------------------------------------------ steps 2, 9, 10: chains

def chain_checks(run, c):
    if c.has("chain"):
        lists = [[c.dflt, c.backup]] * 7 + [[c.dflt]] * 2 + [[c.backup]]
        ch = c.a("chain", receivers=lists, payments=12)
        got = monitor.local(ch["rpc"], ch["announcer"], ch["registry"], ch["from_block"])
        t, sid = ch["truth"], hex(ch["scheme_id"])
        run.measured.setdefault(c.a.name, {})["local_chain"] = {"monitor": got, "truth": t, "scheme_id": sid}
        run.check(c.a.name, 2, "monitor_counts_announcements", got["step_2"]["announcements"] == t["announcements"]
                  and got["step_2"]["by_scheme_id"] == {sid: t["announcements"]}, got["step_2"]["by_scheme_id"])
        run.check(c.a.name, 9, "monitor_counts_receivers_listing_a_backup",
                  got["step_9"]["registrants_by_scheme_id"].get(sid) == t["registered"]
                  and got["step_9"]["listing_two_or_more_suites"] == t["listing_two_or_more_suites"], got["step_9"])
        run.check(c.a.name, 10, "monitor_counts_suites", got["step_10"]["announcements_by_suite"] == t["announcements_by_suite"]
                  and got["step_10"]["receivers_per_listed_suite"] == t["receivers_per_listed_suite"], got["step_10"])
        run.check(c.a.name, 10, "suites_in_use_within_max_active", got["step_10"]["suites_in_announcements"] <= c.ag["max_active_suites"],
                  {"in_use": got["step_10"]["suites_in_announcements"], "max_active_suites": c.ag["max_active_suites"]})
    elif c.has("ciphertexts"):
        x = c.a("ciphertexts")
        run.measured.setdefault(c.a.name, {})["ciphertexts"] = x
        run.check(c.a.name, 2, "ciphertexts_counted", isinstance(x.get("stored"), int) and x["stored"] > 0, x)
        ids = [k for k in x.get("by_suite", {}) if k.startswith("0x")]
        run.check(c.a.name, 10, "suites_in_use_within_max_active", len(ids) <= c.ag["max_active_suites"],
                  {"in_use": ids, "max_active_suites": c.ag["max_active_suites"]})
        run.gap(c.a.name, 9, "no registry on chain: which suites receivers list is not counted")
    else:
        run.gap(c.a.name, 2, "the adapter has neither chain nor ciphertexts")


# ------------------------------------------------------------------ driver

def guarded(run, who, step, f, *args):
    """Runs one step's checks; an exception is a failed check of that step, and the next step runs."""
    try:
        f(*args)
    except Exception as e:  # noqa: BLE001
        run.check(who, step, f"{f.__name__}_raised", False, f"{type(e).__name__}: {str(e)[:300]}")


def run_adapter(run, name, cmd, profile, kems, ref, acvp, fixtures, logdir, mutant=None):
    """Runs every check against one adapter, or against a mutant (mutants.py) wrapped around it."""
    tag = f"{name} with mutant {mutant.key}" if mutant else name
    print(f"[{tag}] {' '.join(cmd)}", flush=True)
    log = open(logdir / (f"{name}.{mutant.key}.stderr" if mutant else f"{name}.stderr"), "w")
    a = Adapter(name, cmd, log)
    if mutant:
        a = mutant(a, profile["profile"])
    t0 = time.time()
    info = {"cmd": cmd, "profile": profile["_path"], "profile_id": K.profile_id(profile)}
    try:
        hello = a("hello")
        info["hello"] = hello
        if "kem" in hello.get("ops", []):
            for k in hello.get("kems", []):
                dname = k.get("descriptor", k["name"])
                d = next((x for x in kems.values() if x["kem"]["name"] == dname), None)
                if d is None:
                    run.gap(name, 11, f"{dname}: no KEM descriptor")
                    continue
                guarded(run, name, 11, kem_checks, run, name, a, k, d, ref, acvp, fixtures)
        if "agility" not in profile["profile"]:
            # One KEM: no suite id, list, order, deny, canary or pause to test.
            info["not_applicable"] = ("the profile has one KEM: the kit's checks of steps 2 to 10 and 12 take the profile's suites, "
                                      "so only step 11's run; the record's agility.one_kem_profiles says what the agility part would change")
            print(f"  n/a  {name}: {info['not_applicable']}", flush=True)
        else:
            c = Ctx(a, hello, profile, kems)
            info["unknown_suite_id"] = f"0x{c.unknown:02x}"
            for n, f in ((3, step3), (4, step4), (5, step5), (6, step6)):
                guarded(run, name, n, f, run, c)
            AG.run_checks(run, c, guarded)
            for n, f in ((8, step8), (12, step12), (7, step7), (2, chain_checks)):
                guarded(run, name, n, f, run, c)
    except Exception as e:  # noqa: BLE001
        info["aborted"] = f"{type(e).__name__}: {e}"
        print(f"  ABORTED {info['aborted']}", flush=True)
    finally:
        a.close()
        log.close()
    info["calls"], info["seconds"] = a.calls, round(time.time() - t0, 1)
    return info


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--adapters", default="wallet,control,railgun")
    ap.add_argument("--adapter", help="the name of another protocol's adapter")
    ap.add_argument("--cmd", help="its command line")
    ap.add_argument("--profile", help="its delivery profile (JSON)")
    ap.add_argument("--acvp", help="directory with NIST ACVP-Server's ML-KEM keyGen and encapDecap internalProjection.json")
    ap.add_argument("--mainnet", action="store_true", help="also run monitor.py on the mainnet singletons")
    ap.add_argument("--mutants", action="store_true", help="also run the checks against mutants.py's mutants of each adapter but the control")
    ap.add_argument("--record", help="write the record here")
    ap.add_argument("--logs", default=None, help="directory for the adapters' stderr")
    args = ap.parse_args()
    t0 = time.time()
    kems = K.load_kems()
    steps_doc = tomllib.loads((ROOT / "steps.toml").read_text())
    steps = steps_doc["step"]
    amap = AG.mapping(steps_doc)
    jobs = []
    all_profiles = K.load_profiles()
    if args.adapter:
        p = K.load_json(args.profile)
        p["_path"] = args.profile
        jobs.append((args.adapter, shlex.split(args.cmd), p))
    else:
        for n in args.adapters.split(","):
            jobs.append((n, ADAPTERS[n]["cmd"], K.load_profile(ADAPTERS[n]["profile"])))
    profiles = {}
    for _, _, p in jobs:
        profiles.setdefault(pathlib.Path(p["_path"]).stem, p)
    logdir = pathlib.Path(args.logs or (pathlib.Path(os.environ.get("TMPDIR", "/tmp")) / "checklist-logs"))
    logdir.mkdir(parents=True, exist_ok=True)
    run = Run()
    print("[descriptors]", flush=True)
    for n, p in profiles.items():
        all_profiles.setdefault(n, p)
    descriptor_checks(run, kems, all_profiles, profiles)

    acvp = pathlib.Path(args.acvp).resolve() if args.acvp else None
    fixtures = [f for f in XWING_FIXTURES if (REPO / f).exists()]
    print("[reference] " + " ".join(REFERENCE), flush=True)
    rlog = open(logdir / "reference.stderr", "w")
    r = Adapter("reference", REFERENCE, rlog)
    rh = r("hello")
    ref = {"adapter": r, "hello": rh, "kems": {}}
    for k in rh["kems"]:
        d = next(x for x in kems.values() if x["kem"]["name"] == k["name"])
        s = d["kem"]["seeded_inputs"]
        ref["kems"][k["name"]] = {"keygen": s["keygen"]["bytes"], "encaps": s["encaps"]["bytes"]}
        # The reference is checked on the same vectors, so a vector misread shows here too.
        kem_checks(run, "reference", r, k, d, None, acvp, fixtures)
    run.gaps = [g for g in run.gaps if g["adapter"] != "reference"]

    adapters = {}
    for name, cmd, p in jobs:
        adapters[name] = run_adapter(run, name, cmd, p, kems, ref, acvp, fixtures, logdir)

    # Mutation tests: each mutant of each adapter but the control, with every check but ACVP's.
    mutation = None
    if args.mutants:
        mutation = {"what": "each mutant (mutants.py) is a proxy around the adapter that breaks one member of the agility part; "
                            "the kit runs its checks against it, without ACVP's vectors. caught: a check mapped to the member fails. "
                            "only_its_member: every check that fails, and passed without the mutant, is mapped to the member.",
                    "mutants": {m.key: {"member": m.member, "does": " ".join(m.__doc__.split())} for m in MU.ALL},
                    "runs": []}
        for name, cmd, p in jobs:
            if name == "control" or "agility" not in p["profile"]:
                continue
            hello = adapters[name].get("hello", {})
            for m in MU.ALL:
                ok_, why = MU.applicable(m, p["profile"], hello)
                row = {"adapter": name, "mutant": m.key, "member": m.member}
                if not ok_:
                    mutation["runs"].append({**row, "not_applicable": why})
                    print(f"[{name} with mutant {m.key}] not applicable: {why}", flush=True)
                    continue
                mrun = Run()
                info = run_adapter(mrun, name, cmd, p, kems, ref, None, fixtures, logdir, mutant=m)
                v = MU.verdict(amap[m.member].get("checks", []), mrun.failed(name), run.failed(name))
                mutation["runs"].append({**row, **v, "checks_run": sum(ch["adapter"] == name for ch in mrun.checks),
                                         "gaps": len([g for g in mrun.gaps if g["adapter"] == name]),
                                         **({"aborted": info["aborted"]} if "aborted" in info else {}), "seconds": info["seconds"]})
                print(f"  => caught {v['caught']}, only its member {v['only_its_member']}, failed {v['failed']}", flush=True)
    r.close()
    rlog.close()

    mainnet = None
    if args.mainnet:
        print("[mainnet] monitor.py --mainnet", flush=True)
        try:
            mainnet = monitor.mainnet()
        except Exception as e:  # noqa: BLE001
            mainnet = {"error": f"{type(e).__name__}: {e}"}

    by = {}
    for ch in run.checks:
        by.setdefault(ch["adapter"], {}).setdefault(str(ch["step"]), {"passed": 0, "failed": []})
        s = by[ch["adapter"]][str(ch["step"])]
        if ch["ok"]:
            s["passed"] += 1
        else:
            s["failed"].append(ch["id"])
    expect = {}
    if "control" in adapters:
        failed = {ch["id"] for ch in run.checks if ch["adapter"] == "control" and not ch["ok"]}
        expect["control_fails_exactly_its_targets"] = {"ok": failed == CONTROL_TARGETS and "aborted" not in adapters["control"],
                                                       "unexpected_failures": sorted(failed - CONTROL_TARGETS),
                                                       "targets_passed": sorted(CONTROL_TARGETS - failed)}
    if "wallet" in adapters:
        expect["wallet_passes_every_check"] = {"ok": not any(not ch["ok"] for ch in run.checks if ch["adapter"] == "wallet")
                                               and "aborted" not in adapters["wallet"]}
    expect["reference_passes_its_vectors"] = {"ok": all(ch["ok"] for ch in run.checks if ch["adapter"] == "reference")}
    expect["descriptors_meet_the_draft"] = {"ok": all(ch["ok"] for ch in run.checks if ch["adapter"] == "descriptors"),
                                            "failed": [ch["id"] for ch in run.checks if ch["adapter"] == "descriptors" and not ch["ok"]]}
    expect["no_adapter_aborted"] = {"ok": not any("aborted" in i for i in adapters.values())}
    listed = {(st["n"], c["id"]) for st in steps for c in st.get("check", [])}
    unlisted = sorted({ch["id"] for ch in run.checks if not ch["adapter"].startswith(("descriptors", "profile:"))
                       and not ch["id"].endswith("_raised") and (ch["step"], bare_id(ch)) not in listed})
    expect["every_check_is_listed_in_steps_toml"] = {"ok": not unlisted, "unlisted": unlisted}

    # The agility part: each member's checks and their results, per adapter; a profile with one KEM
    # gets the report of what the agility part would change; a channel profile has no agility check.
    agility = {"members": AG.members(), "mapping": amap, "adapters": {}, "one_kem_profiles": {}, "channel_profiles": {}}
    for name, cmd, p in jobs:
        if "agility" in p["profile"]:
            rules = [(ok_, w) for ok_, w, _ in K.check_profile(p, kems) + K.checklist_rules(p, kems)]
            agility["adapters"][name] = AG.member_table(amap, p, name, run.checks, run.gaps, rules)
    for n, p in sorted(all_profiles.items()):
        if "kem" in p["profile"]:
            agility["one_kem_profiles"][n] = AG.one_kem_report(p, kems, amap)
        elif "channel" in p["profile"]:
            ks = p["profile"]["channel"]["key_source"]
            agility["channel_profiles"][n] = {
                "agility_checks": "not applicable: the profile delivers on a pairwise channel, with no KEM per payment",
                "key_source": {"profiles": {x: next((m for m, q in all_profiles.items() if K.profile_id(q) == x), None) for x in ks["profiles"]}}
                if "profiles" in ks else {"text": ks["text"]}}
    merr = AG.mapping_errors(steps_doc) + [f"{m.member}: steps.toml names mutant {amap.get(m.member, {}).get('mutant')}, mutants.py has {m.key}"
                                           for m in MU.ALL if amap.get(m.member, {}).get("mutant") != m.key]
    expect["every_agility_member_mapped"] = {"ok": not merr, "errors": merr}
    if "wallet" in agility["adapters"]:
        st = {m: v["status"] for m, v in agility["adapters"]["wallet"].items()}
        expect["wallet_meets_every_agility_member"] = {"ok": all(x == "passed" or x.startswith("declared") or x == "not in the profile" for x in st.values()),
                                                       "status": st}
    if mutation is not None:
        tried = [x for x in mutation["runs"] if "not_applicable" not in x]
        expect["every_mutant_fails_its_member_only"] = {
            "ok": bool(tried) and all(x["caught"] and x["only_its_member"] and "aborted" not in x for x in tried),
            "not_caught": [f"{x['adapter']}:{x['mutant']}" for x in tried if not x["caught"]],
            "unrelated": {f"{x['adapter']}:{x['mutant']}": x["unrelated_failures"] for x in tried if x["unrelated_failures"]}}

    # The claims of the KEM descriptors and of the profiles, and the Lean declarations they name (leanclaims.py).
    recs = leanclaims.Records()
    claims = leanclaims.check_claims(kems, recs, all_profiles)
    lean = leanclaims.summary(claims, recs)
    expect["lean_claims_hold"] = {"ok": not lean["claims_failed"], "failed": lean["claims_failed"],
                                  "not_in_the_record_yet": len(lean["not_in_the_record_yet"])}
    print("[lean claims] " + json.dumps({k: lean[k] for k in ("claims", "claims_failed", "by_status")}), flush=True)
    ok = all(v["ok"] for v in expect.values())

    print("\n" + json.dumps({"summary": by, "expectations": expect}, indent=1))
    for name, tbl in agility["adapters"].items():
        print(f"[agility] {name}: " + ", ".join(f"{m} {v['status']}" for m, v in tbl.items()))
    if mutation is not None:
        for x in mutation["runs"]:
            print(f"[mutant] {x['adapter']} {x['mutant']} ({x['member']}): " + (x.get("not_applicable") or
                  f"caught {x['caught']}, only its member {x['only_its_member']}, failed {x['failed']}"))
    if args.record:
        commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO, capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(["git", "status", "--porcelain", "--", "checklist", "wallet/src", "railgun/src"], cwd=REPO,
                               capture_output=True, text=True).stdout.strip()
        rec = {
            "what": "checklist kit (checklist/kit.py): the checks a program can make for the fourteen steps of STATE-OF-KEM-AGILITY.md "
                    "Section 14.1, run against the wallet, the control (the wallet with four faults) and Railgun's adapter, with "
                    "noble-post-quantum as the second implementation; the checks of each profile's agility part by member "
                    "(checklist/agility.py)" + ("; the mutation tests of checklist/mutants.py" if mutation is not None else "")
                    + "; and the Lean declarations the claims of the KEM descriptors and the profiles name (checklist/leanclaims.py)",
            "date": datetime.date.today().isoformat(),
            "commit": commit,
            "uncommitted_changes_in_checked_code": dirty.splitlines(),
            "command": "python3 " + " ".join(shlex.quote(x) for x in sys.argv),
            "machine": {"platform": platform.platform(), "python": platform.python_version(), "cpus": os.cpu_count()},
            "inputs": {
                "steps": "checklist/steps.toml",
                "kem_descriptors": {d["_path"]: kid for kid, d in sorted(kems.items(), key=lambda x: x[1]["_path"])},
                "profiles": {n: {"path": p["_path"], "id": K.profile_id(p)} for n, p in sorted(all_profiles.items())},
                "schemas": {**{str((K.SCHEMA_DIR / f).relative_to(REPO)): sha3(K.SCHEMA_DIR / f) for f in sorted(K.SCHEMAS.values())},
                            str(K.AGILITY_SCHEMA.relative_to(REPO)): sha3(K.AGILITY_SCHEMA)},
                "jsonschema": importlib.metadata.version("jsonschema"),
                "acvp": ({"source": "NIST ACVP-Server, ML-KEM-keyGen-FIPS203 and ML-KEM-encapDecap-FIPS203 internalProjection.json",
                          "sha3_256": {f.name: sha3(f) for f in sorted(acvp.glob("*.json"))}} if acvp else None),
                "xwing_fixtures": {f: sha3(REPO / f) for f in fixtures},
                "erc_vectors": {f: sha3(REPO / f) for f in ERC_VECTORS.values()},
                "lean_records": lean["records"],
            },
            "steps": steps,
            "reference": {"cmd": REFERENCE, "hello": rh},
            "adapters": adapters,
            "control_targets": sorted(CONTROL_TARGETS),
            "expectations": expect,
            "all_expectations_met": ok,
            "summary": by,
            "checks": run.checks,
            "gaps": run.gaps,
            "measured": run.measured,
            "mainnet": mainnet,
            "agility": agility,
            "mutation": mutation,
            "lean_claims": {**lean, "claims": claims},
            "seconds": round(time.time() - t0, 1),
        }
        pathlib.Path(args.record).write_text(json.dumps(rec, indent=1) + "\n")
        print(f"record: {args.record}")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
