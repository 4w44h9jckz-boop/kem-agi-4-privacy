"""The Lean specification of the delivery descriptor draft against checklist/kitlib.py.

    python3 -I spec/descriptor/differential.py                  # prints a summary
    python3 -I spec/descriptor/differential.py --record PATH    # and writes a record

Builds spec/descriptor (the library, the axiom check and the executable), then runs the Lean
executable and kitlib.py on the same inputs:
- every KEM descriptor and profile in checklist/descriptors/ ("files");
- the valid and invalid cases of erc/assets/delivery-descriptor/vectors.json and of
  erc/assets/agile-kem-suites/vectors.json: descriptors, and receiver's parts with their
  profile and the receiver's bytes;
- the other sections of both files: the receiver's parts under the wallet profile, the number rule
  on raw texts, addresses, envelopes, the commitment's construction, lists and the sender's choice;
- cases this script adds ("extra"): a receiver's part for every form of every profile, built from
  bytes that kitlib encodes, with the part alone and changed in one place each; a part under each
  channel profile; those bytes decoded, and shortened or lengthened; more envelopes and raw texts;
- the ids and canonical texts, keccak256 and the commitment's hashes on given inputs, the
  secp256k1 check on given byte strings, and the KEM sizes of Descriptor/Sizes.lean.

For a descriptor or a receiver's part it compares the verdict, the format verdict (Lean's
reading, Section 1 and schema checks against the jsonschema package's errors) and, when both
sides find the format valid, the set of rules that fail (kitlib.rule_of of each failed check,
against the Lean labels). For a case that names its rule, both sides must reject it with that
rule among those that fail, or both reject its format. For the other sections it compares the
results with the vectors' and kitlib's.

A case where kitlib.py reads a descriptor differently from the draft goes in the group
"disagreement": it is listed and left out of the pass. There is none now. The first run found two,
a member name outside ASCII and a text with a lone surrogate escape, which kitlib.py accepted and
Section 1 rejects; kitlib.py now rejects both, and they are counted (`section1_cases`, and the
numbers of vectors.json).
"""
import argparse, copy, datetime, hashlib, json, os, pathlib, platform, shutil, subprocess, sys, tempfile
import importlib.metadata

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "checklist"))
import kitlib as K  # noqa: E402

BASE_VECTORS = REPO / "erc" / "assets" / "delivery-descriptor" / "vectors.json"
AGILITY_VECTORS = REPO / "erc" / "assets" / "agile-kem-suites" / "vectors.json"
EXE = HERE / ".lake" / "build" / "bin" / "differential"
KEM = REPO / "spec" / "kem"
WALLET = "checklist/descriptors/profiles/wallet.json"

# keccak256 inputs whose digests kitlib computes and the Lean executable recomputes: the empty
# string, "abc", and 136 bytes (one rate, so the padding takes a block of its own).
KECCAK_INPUTS = [b"", b"abc", bytes(range(136))]

# JSON texts of Section 1's subset with what the descriptors do not hold: every escape of RFC 8785,
# characters outside ASCII and outside the BMP, names that sort by code unit, nesting, and the
# largest integer. The Lean executable's canonical text of each is compared with kitlib's.
JCS_TEXTS = [
    '{"b": "\\"q\\" \\\\ \\/ \\b\\f\\n\\r\\t", "a": "\\u0000\\u0001\\u001f\\u007f\\u2028"}',
    '{"x": "caf\u00e9 \u20ac \U0001F600"}',
    '{"aa": 1, "a": [{"z": null, "y": true, "x": false}], "b": {"": 0}, "10": 2, "9": 3, "A": 4, "_": 5}',
    '[0, 10, 100, 9007199254740991, [], {}, ""]',
]

# Two secp256k1 points of the wallet's meta-address vectors, and byte strings that are not points.
SPEND_PK = bytes.fromhex("02e802923641efe329e0acf3dcaaa9eca9e2e2bb18e1a5a678fa5f22958501817d")
VIEW_PK = bytes.fromhex("0223a86a2c3666e6d14b9f02348fd665fcbfc2f6af8f9435ba1707e9283fc34c3e")
NOT_ON_CURVE = bytes.fromhex("02" + "ff" * 32)
G_X = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
POINTS = [SPEND_PK, VIEW_PK, NOT_ON_CURVE, b"\x03" + G_X.to_bytes(32, "big"), b"\x02" + G_X.to_bytes(32, "big"),
          b"\x04" + SPEND_PK[1:], b"\x02" + bytes(32), b"\x02" + (5).to_bytes(32, "big"),
          b"\x02" + K.P_SECP256K1.to_bytes(32, "big"), b"\x02" + (K.P_SECP256K1 + 1).to_bytes(32, "big"),
          SPEND_PK[:32], SPEND_PK + b"\x00", b""]


def rel(p):
    return str(pathlib.Path(p).relative_to(REPO))


def clean(d):
    return {k: v for k, v in d.items() if not k.startswith("_")}


def sha256(p):
    return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()


def hx(b):
    return "0x" + bytes(b).hex()


def filler(label, n):
    """n bytes that stand for a key or a ciphertext whose contents no rule reads."""
    return hashlib.shake_256(label.encode()).digest(n)


def flip(hexstr):
    """The same byte string with its last byte changed."""
    b = bytearray(K.unhex(hexstr))
    b[-1] ^= 0x01
    return hx(b)


def digest(name, data):
    if name == "keccak256":
        return K.keccak256(data)
    return hashlib.new({"SHA3-256": "sha3_256", "SHA-256": "sha256"}[name], data).digest()


class World:
    """The kit's descriptors, loaded once."""

    def __init__(self):
        self.kems, self.profiles = K.load_kems(), K.load_profiles()
        self.by_path = {p["_path"]: p for p in self.profiles.values()}
        self.byname = {d["kem"]["name"]: kid for kid, d in self.kems.items()}


# ------------------------------------------------------------------------------------ kitlib's side

def kit_verdict(w, kind, doc, profile=None, address=None):
    """kitlib's verdict on one document, as vectors.py computes it: the failed checks, their
    rules (kitlib.rule_of), and the schema errors."""
    try:
        if kind == "kem":
            checks = K.check_kem(K.kem_id(doc), doc, w.kems)
        elif kind == "profile":
            checks = K.check_profile(doc, w.kems) + K.key_source_checks(doc, w.profiles)
        else:
            checks = K.check_receiver(w.by_path[profile], w.kems, address, clean(doc))
        failed, error = [x for ok, x, _ in checks if not ok], None
    except (KeyError, TypeError, StopIteration, ValueError, IndexError, AttributeError) as e:
        failed, error = [], f"{type(e).__name__}: {e}"
    errs = K.schema_errors(clean(doc))
    return {"valid": not failed and not errs and error is None, "format_ok": not errs, "failed": failed,
            "rules": sorted({K.rule_of(x) for x in failed} - {"-"}), "exception": error, "schema_errors": errs}


def kit_address(prof, b, kems):
    """kitlib's decoding of bytes under a profile's forms, as vectors.json states it."""
    try:
        form, vals = K.decode_address(prof, b, kems)
    except K.DecodeError as e:
        return {"error": e.kind}
    out = {"form": form}
    for k, v in vals.items():
        out[k] = [{"id": i, "key_bytes": len(x)} for i, x in v] if isinstance(v, list) else len(v)
    return out


def kit_keys(prof, b, kems):
    """The keys kitlib's decoding states: the form, the suites, the spending keys (spend_pk as
    scheme 0x01), kem_pk and a commitment field."""
    try:
        form, vals = K.decode_address(prof, b, kems)
    except K.DecodeError:
        return None
    width = prof.get("agility", {}).get("suite_id_bytes", 1)
    spending = ([{"id": "0x01", "pk": hx(vals["spend_pk"])}] if "spend_pk" in vals
                else [{"id": f"0x{i:02x}", "pk": hx(k)} for i, k in vals["spending"]] if "spending" in vals else None)
    return {"form": form, "suites": [{"id": K.hexid(i, width), "pk": hx(k)} for i, k in vals["suites"]] if "suites" in vals else None,
            "spending": spending, "kem_pk": hx(vals["kem_pk"]) if "kem_pk" in vals else None,
            "commitment": hx(vals["commitment"]) if "commitment" in vals else None}


def kit_envelope(prof, data, kems):
    try:
        return {"fields": {k: len(v) for k, v in K.read_envelope(prof, data, kems).items()}}
    except K.DecodeError as e:
        return {"error": e.kind}


def kit_list(c):
    width = c["width"]
    known = {K.h2i(i): (k["bytes"], k.get("encoding")) for i, k in c["known"].items()} or None
    try:
        return {"entries": [{"id": K.hexid(i, width), "key": hx(k)} for i, k in
                            K.decode_list_all(K.unhex(c["bytes"]), width, {K.h2i(x) for x in c["reserved"]}, known)]}
    except K.DecodeError as e:
        return {"error": e.kind}


def kit_choice(c):
    prof = {"agility": {"suites": [{"id": i, "role": r} for i, r in c["roles"].items()]}}
    got = K.choose_suite(prof, [(K.h2i(i), b"") for i in c["listed"]], {K.h2i(i) for i in c["implemented"]},
                         {K.h2i(i) for i in c["denied"]}, lambda i, k: f"0x{i:02x}" not in c["key_fails_input_checks"])
    return f"0x{got:02x}" if got is not None else None


def kit_reads(text):
    try:
        K.loads(text)
        return "accepts"
    except ValueError:
        return "rejects"


def envelope_data(e):
    return K.unhex(e["data"]) if isinstance(e["data"], str) else {k: K.unhex(v) for k, v in e["data"].items()}


# ------------------------------------------------------------------------------------ the Lean side's shapes

def lean_address(res):
    """The Lean executable's decoding in vectors.json's shape."""
    if res is None:
        return None
    return {k: ([{"id": int(e["id"], 16), "key_bytes": e["key_bytes"]} for e in v] if isinstance(v, list) else v)
            for k, v in res.items()}


def lean_keys(d):
    if d is None:
        return None
    return {k: d[k] for k in ("form", "suites", "spending", "kem_pk", "commitment")}


# ------------------------------------------------------------------------------------ extra cases

def form_values(pdoc, form, kems):
    """Values for every field of one form: keys of the lengths and encodings the profile states,
    a list of the profile's active suites or spending schemes, and a commitment field led by the
    commitment's value."""
    p = pdoc["profile"]
    com = p.get("address", {}).get("commitment")
    vals = {}
    for f in form["fields"]:
        n = f["name"]
        if "value" in f:
            continue
        if f.get("list"):
            _, _, known = K.list_spec(p, n, kems)
            if n == "suites":
                vals[n] = suite_entries(p, kems)
            else:
                vals[n] = [(i, SPEND_PK if enc else filler(f"spending {i}", ln)) for i, (ln, enc) in sorted(known.items())]
        elif f.get("encoding"):
            vals[n] = SPEND_PK
        elif n == "commitment" and com:
            vals[n] = K.unhex(com["value"]) + filler("commitment", f["bytes"] - 1)
        else:
            vals[n] = filler(f"{form['name']} {n}", f["bytes"])
    return vals


def suite_entries(p, kems):
    _, _, known = K.list_spec(p, "suites", kems)
    return [(K.h2i(s["id"]), filler(f"{s['name']} pk", known[K.h2i(s["id"])][0]))
            for s in p["agility"]["suites"] if s["role"] in K.ACTIVE and K.h2i(s["id"]) in known]


def part_for(pdoc, form, vals, b, kems):
    """The receiver's part that states what bytes `b` of `form` state, with the commitment the
    profile's construction gives (or the bytes' commitment field)."""
    p = pdoc["profile"]
    width = p.get("agility", {}).get("suite_id_bytes", 1)
    rec = {"profile": K.profile_id(pdoc)}
    if "suites" in vals or "agility" in p:
        rec["suites"] = [{"id": K.hexid(i, width), "pk": hx(k)} for i, k in vals.get("suites", suite_entries(p, kems))]
    if "kem_pk" in vals:
        rec["kem_pk"] = hx(vals["kem_pk"])
    if "spend_pk" in vals:
        rec["spending"] = [{"id": "0x01", "pk": hx(vals["spend_pk"])}]
    elif "spending" in vals:
        rec["spending"] = [{"id": f"0x{i:02x}", "pk": hx(k)} for i, k in vals["spending"]]
    other = {n: hx(v) for n, v in vals.items() if isinstance(v, bytes) and n not in ("kem_pk", "spend_pk", "commitment")}
    if other:
        rec["fields"] = other
    com = p.get("address", {}).get("commitment")
    if com:
        if form["name"] in com["over"]:
            rec["commitment"] = hx(K.commitment(p, b))
        elif "commitment" in vals:
            rec["commitment"] = hx(vals["commitment"])
        else:
            rec["commitment"] = hx(K.unhex(com["value"]) + filler("commitment", com["take"]))
    return {"descriptor": "receiver/v1", "receiver": rec}


def extra_receivers(w):
    """A receiver's part for every form of every profile with an address, from bytes kitlib
    encodes; the part alone; the part changed in one place each; the bytes shortened and
    lengthened; and a part under each channel profile. Each names the rule it breaks, or none."""
    cases, addresses = [], []
    for name, pdoc in sorted(w.profiles.items()):
        p = pdoc["profile"]
        path = pdoc["_path"]
        if "channel" in p:
            rdoc = {"descriptor": "receiver/v1", "receiver": {"profile": K.profile_id(pdoc), "kem_pk": hx(filler("kem pk", 32))}}
            cases.append({"case": f"{name}: a receiver's part under a channel profile", "kind": "receiver", "rule": "A6",
                          "expect": False, "profile": path, "document": rdoc, "address": None, "group": "extra receivers"})
            continue
        for form in p["address"]["forms"]:
            vals = form_values(pdoc, form, w.kems)
            b = K.encode_form(form["fields"], vals, p)
            got, dec = K.decode_address(p, b, w.kems)
            assert got == form["name"], (name, form["name"], got)
            base = part_for(pdoc, form, dec, b, w.kems)
            rec = base["receiver"]
            tag = f"{name} {form['name']}"

            def add(what, rule, expect, change=None, address=b, tag=tag, base=base, path=path):
                d = copy.deepcopy(base)
                if change:
                    change(d["receiver"])
                cases.append({"case": f"{tag}: {what}", "kind": "receiver", "rule": rule, "expect": expect, "profile": path,
                              "document": d, "address": hx(address) if address is not None else None, "group": "extra receivers"})
            add("the part its bytes state", None, True)
            add("the part alone", None, True, address=None)
            if "fields" in rec:
                k0 = sorted(rec["fields"])[0]
                add(f"field {k0} changed", "receiver", False, lambda r, k0=k0: r["fields"].update({k0: flip(r["fields"][k0])}))
                add("a field the bytes do not have", "receiver", False, lambda r: r["fields"].update(other_field="0x00"))
            if "suites" in dec:
                if len(rec["suites"]) >= 2:
                    add("the suites in another order", "receiver", False, lambda r: r["suites"].reverse())
                    add("a suite dropped", "receiver", False, lambda r: r["suites"].pop())
                add("a suite's key changed", "receiver", False, lambda r: r["suites"][0].update(pk=flip(r["suites"][0]["pk"])))
                add("an unlisted suite added first", "receiver", False, lambda r: r["suites"].insert(0, {"id": "0x7e", "pk": "0x0102"}))
            elif "suites" in rec:
                add("the suites in another order (the bytes list none)", None, None, lambda r: r["suites"].reverse())
            if "suites" in rec:
                add("a reserved suite id", "B6", False, lambda r: r["suites"].append({"id": "0xff", "pk": "0x00"}))
                add("no suites", "B6", False, lambda r: r.update(suites=[]))
                add("kem_pk under the agility part", "A2", False, lambda r: r.update(kem_pk="0x00"))
            if "kem_pk" in rec:
                add("kem_pk changed", "receiver", False, lambda r: r.update(kem_pk=flip(r["kem_pk"])))
                add("kem_pk one byte short", "kem", False, lambda r: r.update(kem_pk=r["kem_pk"][:-2]))
                add("suites under one KEM", "A2", False, lambda r: r.update(suites=[{"id": "0x01", "pk": "0x00"}]))
            elif "kem" in p:
                add("no kem_pk", "kem", False)
            if "spending" in rec:
                add("a spending key changed", "receiver", False, lambda r: r["spending"][0].update(pk=hx(VIEW_PK)))
                add("the spending keys dropped", "receiver", False, lambda r: r.pop("spending"))
                add("a spending key not on the curve", "A11", False, lambda r: r["spending"][0].update(pk=hx(NOT_ON_CURVE)))
            elif not p.get("one_time_address", {}).get("spending_schemes"):
                add("spending keys where the profile has no spending schemes", "A11", False,
                    lambda r: r.update(spending=[{"id": "0x01", "pk": hx(SPEND_PK)}]))
            else:
                add("spending keys the bytes do not state", None, None, lambda r: r.update(spending=[{"id": "0x01", "pk": hx(SPEND_PK)}]))
            if "commitment" in rec:
                add("another commitment", "A9", False if form["name"] in p["address"]["commitment"]["over"] or "commitment" in dec else None,
                    lambda r: r.update(commitment=flip(r["commitment"])))
                add("no commitment", "A9", False, lambda r: r.pop("commitment"))
            else:
                add("a commitment where the profile has none", "A9", False, lambda r: r.update(commitment="0x03" + "00" * 30))
            add("another profile's id", "receiver", False, lambda r: r.update(profile="0x" + "11" * 32))
            add("a member no draft defines", "A2", False, lambda r: r.update(note="0x00"))
            add("the bytes one byte short", "A5", False, address=b[:-1])
            add("a byte after the bytes", "A5", False, address=b + b"\x00")
            for what, x in (("as encoded", b), ("one byte short", b[:-1]), ("one byte long", b + b"\x00"),
                            ("led by 0x7f", b"\x7f" + b[1:])):
                addresses.append({"case": f"{tag}: the bytes {what}", "profile": path, "bytes": hx(x),
                                  "result": kit_address(p, x, w.kems)})
    return cases, addresses


def section1_cases(w):
    """Section 1 says that member names are ASCII. A name outside ASCII in a member whose names the
    schema leaves free (here `derivation`) passes the schema, so only Section 1 rejects it."""
    d = clean(copy.deepcopy(w.profiles["wallet"]))
    d["profile"]["derivation"]["not\u00e9"] = "an input whose member name is not ASCII"
    return [{"case": "the wallet profile with a derivation member named not\u00e9 (Section 1: member names are ASCII)",
             "kind": "profile", "rule": None, "expect": False, "document": d, "group": "section 1"}]


def extra_numbers(w):
    """Raw texts of the X25519 descriptor and the schemeId 5 channel profile with one number or
    member written another way, beside vectors.json's."""
    x = (REPO / w.kems[w.byname["X25519"]]["_path"]).read_text()
    ch = (REPO / w.profiles["schemeid5-channel"]["_path"]).read_text()
    out = []
    for case, old, new, text in [
            ("pk written as 3.2E1", '"pk": 32', '"pk": 3.2E1', x), ("pk written as 320e-1", '"pk": 32', '"pk": 320e-1', x),
            ("pk written as -0", '"pk": 32', '"pk": -0', x), ("pk written as 032", '"pk": 32', '"pk": 032', x),
            ("pk written as 0", '"pk": 32', '"pk": 0', x), ("pk twice", '"pk": 32', '"pk": 32, "pk": 32', x),
            ("pk as a string", '"pk": 32', '"pk": "32"', x), ("pk 2^64", '"pk": 32', '"pk": 18446744073709551616', x),
            ("first_counter written as 3.2e1", '"first_counter": 1,', '"first_counter": 3.2e1,', ch),
            ("first_counter written as -0", '"first_counter": 1,', '"first_counter": -0,', ch),
            ("first_counter written as 0", '"first_counter": 1,', '"first_counter": 0,', ch),
            ("window written as 20.5", '"window": 20,', '"window": 20.5,', ch),
            ("the name with an escaped backslash before u", '"name": "X25519"', '"name": "X25519 \\\\ud800"', x)]:
        assert text.count(old) == 1, case
        t = text.replace(old, new)
        out.append({"case": case, "text": t, "reader": kit_reads(t)})
    # vectors.json's numbers have an escaped surrogate pair, a lone one, and a member name outside
    # ASCII in `kem`; here a lone low surrogate, and a name outside ASCII written as UTF-8.
    for case, old, new, reader in [
            ("the name with an escaped lone low surrogate", '"name": "X25519"', '"name": "X25519 \\udc00"', "rejects"),
            ("a member name outside ASCII written as UTF-8", '"pk": 32', '"pk": 32, "p\u00e9": 32', "rejects")]:
        t = x.replace(old, new)
        out.append({"case": case, "text": t, "reader": reader})
    return out


def extra_envelopes(w):
    """Envelopes under railgun-v1 (a rest with no min), railgun's suite 0xf2 and the wallet."""
    out = []

    def add(case, name, data):
        p = w.profiles[name]
        out.append({"case": case, "profile": p["_path"], "data": hx(data) if isinstance(data, bytes) else {k: hx(v) for k, v in data.items()},
                    "result": kit_envelope(p["profile"], data, w.kems)})
    ct = lambda n: w.kems[w.byname[n]]["kem"]["sizes"]["ct"]  # noqa: E731
    rv1 = w.kems[w.profiles["railgun-v1"]["profile"]["kem"]]["kem"]["sizes"]["ct"]
    add("railgun-v1: the ciphertext and an empty note (a rest with no min)", "railgun-v1", filler("ct", rv1))
    add("railgun-v1: the ciphertext and a note of 3 bytes", "railgun-v1", filler("ct", rv1) + b"abc")
    add("railgun-v1: the ciphertext one byte short", "railgun-v1", filler("ct", rv1 - 1))
    add("railgun, suite 0xf2: FrodoKEM-640's ciphertext and the memo", "railgun", b"\xf2" + filler("ct", ct("FrodoKEM-640-AES (salted)")) + b"m")
    add("railgun, suite 0xf2: the ciphertext one byte short", "railgun", b"\xf2" + filler("ct", ct("FrodoKEM-640-AES (salted)") - 1))
    add("railgun, suite 0xf1: an empty memo", "railgun", b"\xf1" + filler("ct", 1088))
    add("railgun, suite 0x00: reserved", "railgun", b"\x00" + filler("ct", 1088))
    add("wallet, suite 0x03: a sealed note of 15 bytes", "wallet", b"\x03" + filler("ct", ct("ML-KEM-1024")) + b"\x2a" + bytes(15))
    add("wallet, suite 0x03: a sealed note of 17 bytes", "wallet", b"\x03" + filler("ct", ct("ML-KEM-1024")) + b"\x2a" + bytes(17))
    add("wallet, empty", "wallet", b"")
    blob = w.profiles["erc-8441-blob"]["profile"]
    assert "blob" in K.parts(blob)
    ref = bytes([1]) + filler("versioned hash", 31) + (7).to_bytes(2, "big")
    add("ERC-8441 blob form: no blob part", "erc-8441-blob", {"announcement": VIEW_PK + ref + b"\x2a"})
    add("ERC-8441 blob form: token metadata of 3 bytes", "erc-8441-blob",
        {"announcement": VIEW_PK + ref + b"\x2a" + b"abc", "blob": filler("ct, ML-KEM-1024", 1568)})
    return out


def digest_inputs(w, base, addresses):
    """label || bytes for every profile's commitment over every receiver's bytes, under each hash."""
    metas = {K.unhex("0x" + r["meta"]) for r in base["receivers"]} | {K.unhex(a["bytes"]) for a in addresses}
    out = []
    for p in w.profiles.values():
        c = p["profile"].get("address", {}).get("commitment")
        if not c:
            continue
        for m in sorted(metas)[:12]:
            data = c["label"].encode() + m
            for h in K.HASHES:
                out.append({"hash": h, "input": hx(data), "digest": hx(digest(h, data))})
    return out


# ------------------------------------------------------------------------------------ comparisons

def compare_case(group, c, lean, kit, expect=None, rule=None):
    """One descriptor or receiver's part: the verdicts, the format verdicts, the rule sets when both
    sides find the format valid, and what the case expects."""
    row = {"group": group, "case": c, "rule": rule,
           "lean": {k: lean.get(k) for k in ("valid", "format_ok", "read_error", "section1", "schema", "rules_failed", "decoded")},
           "kitlib": {k: kit[k] for k in ("valid", "format_ok", "rules", "failed", "exception", "schema_errors")}}
    row["verdicts_agree"] = lean.get("valid") == kit["valid"]
    row["format_agrees"] = lean.get("format_ok") == kit["format_ok"]
    both = lean.get("format_ok") is True and kit["format_ok"] and kit["exception"] is None
    lean_rules = sorted(set(lean.get("rules_failed") or []))
    kit_rules = sorted(set(kit["rules"]) - {"format", "schema"})
    row["rules_agree"] = (lean_rules == kit_rules) if both else None
    if expect is True:
        row["as_expected"] = lean.get("valid") is True and kit["valid"]
    elif expect is False:
        if rule is None:
            row["as_expected"] = lean.get("valid") is False and not kit["valid"]
        else:
            lean_has = rule in lean_rules or (rule == "schema" and lean.get("format_ok") is False)
            kit_has = rule in kit["rules"]
            both_format = lean.get("format_ok") is False and not kit["format_ok"]
            row["as_expected"] = lean.get("valid") is False and not kit["valid"] and ((lean_has and kit_has) or both_format)
    else:
        row["as_expected"] = None
    row["agree"] = row["verdicts_agree"] and row["format_agrees"] and row["rules_agree"] is not False
    return row


def compare_ids(w, base, lean):
    """The ids and canonical texts: Lean's against vectors.json's and kitlib's."""
    by_path = {d["_path"]: d for d in list(w.kems.values()) + list(w.profiles.values())}
    vec_by_file = {x["file"]: x for x in base["kems"] + base["profiles"]}
    files = []
    for f in sorted(lean["kems"] + lean["profiles"], key=lambda x: x["file"]):
        d = by_path[f["file"]]
        kcanon = K.canonical(d["kem"] if "kem" in d else d["profile"])
        kid = hx(K.keccak256(kcanon))
        v = vec_by_file.get(f["file"])
        canon = f.get("lean_canonical")
        row = {"file": f["file"], "lean_id": f.get("lean_id"), "vector_id": v and v["id"], "kitlib_id": kid,
               "keccak_equals_sponge": f.get("keccak_equals_sponge"),
               "canonical_equals_kitlib": canon is not None and canon.encode() == kcanon}
        row["agree"] = (row["lean_id"] is not None and row["lean_id"] == row["vector_id"] == kid
                        and row["keccak_equals_sponge"] is True and row["canonical_equals_kitlib"])
        files.append(row)
    canonical = []
    for x in lean["registry"] + lean["profile_ids"]:
        v = vec_by_file[x["file"]]
        canon = x.get("lean_canonical")
        row = {"file": x["file"], "lean_id": x.get("lean_id"), "vector_id": v["id"],
               "canonical_bytes": len(v["canonical"].encode()),
               "lean_canonical_equals_vector": canon is not None and canon.encode() == v["canonical"].encode(),
               "lean_says_equal": x.get("canonical_equals_vector"), "lean_id_equals_vector": x.get("id_equals_vector")}
        row["agree"] = (row["lean_canonical_equals_vector"] and row["lean_says_equal"] is True
                        and row["lean_id_equals_vector"] is True and row["lean_id"] == v["id"])
        canonical.append(row)
    same = []
    for c, lc in zip(base["same_id"], lean["same_id"]):
        kid = hx(K.keccak256(K.canonical(K.loads(c["text"]))))
        row = {"what": c["what"], "vector_id": c["id"], "lean_id": lc.get("lean_id"), "kitlib_id": kid}
        row["agree"] = lc.get("lean_id") == c["id"] == kid and lc.get("id_equals_vector") is True
        same.append(row)
    return files, canonical, same


def compare_sizes(w, lean):
    """Descriptor/Sizes.lean's values against the KEM descriptor files, read by Python."""
    by_path = {d["_path"]: d for d in w.kems.values()}
    rows = []
    for f in lean["kems"]:
        if "sizes_lean" not in f:
            continue
        k = by_path[f["file"]]["kem"]
        stated = dict(k["sizes"])
        si = k.get("seeded_inputs")
        stated["keygen"] = si["keygen"]["bytes"] if si else None
        stated["encaps"] = si["encaps"]["bytes"] if si else None
        rows.append({"file": f["file"], "lean": f["sizes_lean"], "file_sizes": stated, "lean_says_equal": f["sizes_equal_lean"],
                     "agree": f["sizes_equal_lean"] is True and f["sizes_lean"] == stated})
    return rows


def compare_sections(w, base, agility, extra, lean):
    """The other sections: each Lean result against the vectors' (or this script's) and kitlib's."""
    rows = []

    def row(group, case, lean_v, kit_v, vec_v, has_vec=True):
        rows.append({"group": group, "case": case, "lean": lean_v, "kitlib": kit_v, "vector": vec_v if has_vec else None,
                     "agree": lean_v == kit_v, "as_expected": (kit_v == vec_v) if has_vec else None})
    nums = base["numbers"] + extra["numbers"]
    for c, lc in zip(nums, lean["numbers"]):
        assert c["case"] == lc["case"]
        row(c.get("group") or ("numbers" if c in base["numbers"] else "extra numbers"), c["case"], lc["lean"], kit_reads(c["text"]),
            c["reader"])
    addrs = base["addresses"] + extra["addresses"]
    for c, lc in zip(addrs, lean["addresses"]):
        assert c["case"] == lc["case"]
        kit = kit_address(w.by_path[c["profile"]]["profile"], K.unhex(c["bytes"]), w.kems)
        la = lean_address(lc["lean"])
        lean_v = la if la is not None else "rejected"
        kit_v = kit if "error" not in kit else "rejected"
        vec_v = c["result"] if "error" not in c["result"] else "rejected"
        row("addresses" if c in base["addresses"] else "extra addresses", c["case"], lean_v, kit_v, vec_v)
    envs = base["envelopes"] + agility["envelopes"] + extra["envelopes"]
    for c, lc in zip(envs, lean["envelopes"]):
        assert c["case"] == lc["case"]
        kit = kit_envelope(w.by_path[c["profile"]]["profile"], envelope_data(c), w.kems)
        lean_v = {"fields": lc["lean"]} if lc["lean"] is not None else "rejected"
        kit_v = kit if "error" not in kit else "rejected"
        vec_v = c["result"] if "error" not in c["result"] else "rejected"
        row("envelopes" if c in base["envelopes"] + agility["envelopes"] else "extra envelopes", c["case"], lean_v, kit_v, vec_v)
    for c, lc in zip(base["commitments"], lean["commitments"]):
        p = copy.deepcopy(w.profiles["wallet"]["profile"])
        p["address"]["commitment"].update(hash=c["hash"], label=c["label"], take=c["take"], value=c["value"])
        row("commitments", c["case"], lc["lean"], hx(K.commitment(p, K.unhex(c["bytes"]))), c["commitment"])
    for c, lc in zip(agility["lists"], lean["lists"]):
        assert c["case"] == lc["case"]
        kit = kit_list(c)
        lean_v = {"entries": lc["lean"]} if lc["lean"] is not None else "rejected"
        kit_v = kit if "error" not in kit else "rejected"
        vec_v = c["result"] if "error" not in c["result"] else "rejected"
        row("lists", c["case"], lean_v, kit_v, vec_v)
    for c, lc in zip(agility["choices"], lean["choices"]):
        assert c["case"] == lc["case"]
        row("choices", c["case"], lc["lean"], kit_choice(c), c["chosen"])
    for x, lc in zip(extra["points"], lean["points"]):
        row("points", x, lc["lean"], K.sec1_secp256k1(K.unhex(x)), None, has_vec=False)
    for d, lc in zip(extra["digests"], lean["digests"]):
        row("digests", f"{d['hash']} of {len(K.unhex(d['input']))} bytes", lc["lean"], d["digest"], None, has_vec=False)
        rows[-1]["agree"] = rows[-1]["agree"] and lc["agree"] is True
    for c, lc in zip(extra["keccak"], lean["keccak"]):
        row("keccak256", c["input"][:20], lc["lean"], c["digest"], None, has_vec=False)
        rows[-1]["agree"] = rows[-1]["agree"] and lc["lean"] == lc["lean_sponge"]
    for t, lc in zip(extra["jcs"], lean["jcs"]):
        row("canonical texts", t[:40], lc.get("lean_canonical"), K.canonical(json.loads(t)).decode(), None, has_vec=False)
    return rows


# ------------------------------------------------------------------------------------ running

def lake():
    for cand in (os.environ.get("LAKE"), str(pathlib.Path.home() / ".elan" / "bin" / "lake"), shutil.which("lake")):
        if cand and pathlib.Path(cand).exists():
            return cand
    raise SystemExit("lake not found: set LAKE or install elan")


def build():
    r = subprocess.run([lake(), "--dir", str(HERE), "build"], capture_output=True, text=True)
    tail = [ln for ln in (r.stdout + r.stderr).splitlines() if not ln.startswith(("info:", "trace:", "ℹ"))][-12:]
    return r.returncode == 0, tail


def run_lean(extra):
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / "extra.json"
        path.write_text(json.dumps(extra, ensure_ascii=False), encoding="utf-8")
        r = subprocess.run([str(EXE), str(REPO), str(path)], capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"the Lean executable failed: {r.stderr[-2000:]}")
    return json.loads(r.stdout)


def brief(v):
    """A side's verdict in a disagreement row."""
    if isinstance(v, dict) and "valid" in v:
        return {k: v[k] for k in ("valid", "section1", "failed", "schema_errors", "exception") if v.get(k) is not None}
    return v


def tally(rows):
    """Per group: the cases, those where Lean and kitlib agree, and those where they do not."""
    out = {}
    for x in rows:
        g = out.setdefault(x["group"], {"cases": 0, "agree": 0, "disagree": 0})
        g["cases"] += 1
        g["agree" if x["agree"] else "disagree"] += 1
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--record")
    args = ap.parse_args()

    built, build_tail = build()
    if not built:
        print("\n".join(build_tail))
        raise SystemExit("lake build failed")

    base = json.loads(BASE_VECTORS.read_text())
    agility = json.loads(AGILITY_VECTORS.read_text())
    w = World()
    rec_cases, rec_addresses = extra_receivers(w)
    extra = {"cases": rec_cases + section1_cases(w), "numbers": extra_numbers(w), "addresses": rec_addresses, "envelopes": extra_envelopes(w),
             "keccak": [{"input": hx(m), "digest": hx(K.keccak256(m))} for m in KECCAK_INPUTS],
             "jcs": JCS_TEXTS, "points": [hx(x) for x in POINTS]}
    extra["digests"] = digest_inputs(w, base, rec_addresses)
    lean = run_lean(extra)

    rows = []
    lean_kems = {x["file"]: x for x in lean["kems"]}
    for kid, d in sorted(w.kems.items(), key=lambda x: x[1]["_path"]):
        rows.append(compare_case("files", d["_path"], lean_kems.pop(d["_path"], {}), kit_verdict(w, "kem", clean(d)), True))
    lean_profiles = {x["file"]: x for x in lean["profiles"]}
    for _, p in sorted(w.profiles.items()):
        lp = lean_profiles.pop(p["_path"], {})
        r = compare_case("files", p["_path"], lp, kit_verdict(w, "profile", clean(p)), True)
        r["forms_equal_lean_example"] = lp.get("forms_equal_lean_example")
        r["agree"] = r["agree"] and r["forms_equal_lean_example"] is not False
        rows.append(r)
    unmatched = sorted(lean_kems) + sorted(lean_profiles)
    cases = ([("base", "valid", c) for c in base["valid"]] + [("base", "invalid", c) for c in base["invalid"]]
             + [("agility", "valid", c) for c in agility["valid"]] + [("agility", "invalid", c) for c in agility["invalid"]])
    for (src, group, c), lc in zip(cases, lean["cases"]):
        assert c["case"] == lc["case"] and lc["file"] == src and lc["group"] == group
        doc = K.load_json(REPO / c["file"]) if "file" in c else c["document"]
        address = K.unhex(c["address"]) if c.get("address") else None
        kit = kit_verdict(w, c["kind"], doc, c.get("profile"), address)
        rows.append(compare_case(f"{src} {group}", c["case"], lc, kit, group == "valid", None if group == "valid" else c["rule"]))
    for c, lc in zip(extra["cases"], lean["extra_cases"]):
        assert c["case"] == lc["case"]
        address = K.unhex(c["address"]) if c.get("address") else None
        kit = kit_verdict(w, c["kind"], c["document"], c.get("profile"), address)
        r = compare_case(c["group"], c["case"], lc, kit, c["expect"], c["rule"])
        if address is not None:
            prof = w.by_path[c["profile"]]["profile"]
            r["decoded_agree"] = lean_keys(lc.get("decoded")) == kit_keys(prof, address, w.kems)
            r["agree"] = r["agree"] and r["decoded_agree"]
        rows.append(r)
    for c, lc in zip(base["receivers"], lean["receivers"]):
        assert c["case"] == lc["case"]
        b = K.unhex("0x" + c["meta"])
        kit = kit_verdict(w, "receiver", c["receiver"], WALLET, b)
        r = compare_case("receivers", c["case"], lc, kit, True)
        lk, kk = lean_keys(lc.get("decoded")), kit_keys(w.by_path[WALLET]["profile"], b, w.kems)
        r["decoded_agree"] = lk == kk
        given = c["receiver"]["receiver"]
        r["decoded_is_the_vectors_part"] = (lk is not None and lk["form"] == c["form"] and lk["suites"] == given.get("suites")
                                            and lk["spending"] == given.get("spending"))
        r["commitment_is_meta_address_vectors"] = given["commitment"] == "0x" + (c["commitment_in_meta_address_vectors"] or "")
        r["agree"] = r["agree"] and r["decoded_agree"]
        r["as_expected"] = r["as_expected"] and r["decoded_is_the_vectors_part"] and r["commitment_is_meta_address_vectors"]
        rows.append(r)
    rows += compare_sections(w, base, agility, extra, lean)

    counted = [x for x in rows if x["group"] != "disagreement"]
    side = [x for x in rows if x["group"] == "disagreement"]
    id_files, id_canonical, id_same = compare_ids(w, base, lean)
    size_rows = compare_sizes(w, lean)
    ids_ok = all(x["agree"] for x in id_files + id_canonical + id_same)
    sizes_ok = len(size_rows) == 5 and all(x["agree"] for x in size_rows)
    rule_rows = [x for x in counted if "rules_agree" in x]
    passed = (all(x["agree"] for x in counted) and all(x["as_expected"] is not False for x in counted)
              and not unmatched and ids_ok and sizes_ok)
    summary = {
        "lean_build_and_axiom_check": built,
        "cases": len(counted),
        "agree": sum(x["agree"] for x in counted),
        "disagree": sum(not x["agree"] for x in counted),
        "disagreement_cases": len(side),
        "by_group": tally(rows),
        "verdicts_agree": f"{sum(x['verdicts_agree'] for x in rule_rows)} of {len(rule_rows)} descriptors and parts",
        "format_verdicts_agree": f"{sum(x['format_agrees'] for x in rule_rows)} of {len(rule_rows)}",
        "rule_sets_agree": f"{sum(x['rules_agree'] is True for x in rule_rows)} of {sum(x['rules_agree'] is not None for x in rule_rows)} compared",
        "decoded_keys_agree": f"{sum(x.get('decoded_agree') is True for x in counted)} of {sum('decoded_agree' in x for x in counted)}",
        "as_expected": f"{sum(x['as_expected'] is True for x in counted)} of {sum(x['as_expected'] is not None for x in counted)} with an expectation",
        "not_as_expected": [x["case"] for x in counted if x["as_expected"] is False],
        "disagreements": [{"group": x["group"], "case": x["case"]} for x in counted if not x["agree"]],
        "ids_computed_by_lean": f"{sum(x['lean_id'] is not None for x in id_files)} files and "
                                f"{sum(x['lean_id'] is not None for x in id_same)} same_id texts",
        "file_ids_equal_vectors_and_kitlib": f"{sum(x['agree'] for x in id_files)} of {len(id_files)}",
        "canonical_texts_equal_vectors": f"{sum(x['agree'] for x in id_canonical)} of {len(id_canonical)}",
        "canonical_texts_equal_kitlib": f"{sum(x['canonical_equals_kitlib'] for x in id_files)} of {len(id_files)}",
        "same_id_texts_agree": f"{sum(x['agree'] for x in id_same)} of {len(id_same)}",
        "keccak256_equals_spec_kem_sponge": f"{sum(x['keccak_equals_sponge'] is True for x in id_files)} of {len(id_files)} files",
        "sizes_equal_lean_values": f"{sum(x['agree'] for x in size_rows)} of {len(size_rows)}",
        "unmatched_lean_files": unmatched,
        "disagreement_group": [{"case": x["case"], "lean": brief(x["lean"]), "kitlib": brief(x["kitlib"]),
                                "expected": x.get("vector")} for x in side],
        "pass": passed,
    }
    print(json.dumps(summary, indent=1))
    if args.record:
        commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO, capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(["git", "status", "--porcelain"], cwd=REPO, capture_output=True, text=True).stdout.strip()
        lean_version = subprocess.run([lake(), "--dir", str(HERE), "env", "lean", "--version"],
                                      capture_output=True, text=True).stdout.strip()
        inputs = [BASE_VECTORS, AGILITY_VECTORS, REPO / "erc" / "assets" / "agile-kem-suites" / "agility.schema.json",
                  *sorted((REPO / "erc" / "assets" / "delivery-descriptor" / "schema").glob("*.json")),
                  *sorted((REPO / "checklist" / "descriptors").rglob("*.json")), REPO / "checklist" / "kitlib.py",
                  *sorted(HERE.glob("*.lean")), *sorted((HERE / "Descriptor").glob("*.lean")),
                  *sorted((HERE / "DescriptorChecks").glob("*.lean")), HERE / "lakefile.lean",
                  HERE / "lean-toolchain", HERE / "lake-manifest.json", HERE / "differential.py",
                  REPO / "spec" / "lean" / "Lists.lean", REPO / "spec" / "lean" / "PQSAP.lean",
                  *[KEM / "KemSpec" / f for f in ("Bytes.lean", "Keccak.lean", "MLKEM.lean", "X25519.lean", "XWing.lean",
                                                  "XWing/Instance.lean", "Refine.lean", "Frodo.lean", "Frodo/AES.lean")]]
        rec = {
            "what": "the Lean specification of the delivery descriptor draft and its agility part (spec/descriptor) against "
                    "checklist/kitlib.py: verdicts, format verdicts and failing rules of descriptors and receiver's parts, and "
                    "the vectors' numbers, addresses, envelopes, commitments, lists and choices, on the same inputs; ids and "
                    "canonical texts computed in Lean (RFC 8785, spec/kem's keccak256) against both vectors files and "
                    "kitlib.py; the KEM descriptors' sizes as Lean values against the files",
            "retrieved": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "commit": commit,
            "worktree_dirty": bool(dirty),
            "command": "python3 -I " + " ".join([rel(pathlib.Path(sys.argv[0]).resolve())] + sys.argv[1:]),
            "machine": {"platform": platform.platform(), "python": platform.python_version(),
                        "lean": lean_version, "jsonschema": importlib.metadata.version("jsonschema"),
                        "cpu": next((ln.split(":", 1)[1].strip() for ln in pathlib.Path("/proc/cpuinfo").read_text().splitlines()
                                     if ln.startswith("model name")), platform.processor()),
                        "nproc": os.cpu_count()},
            "inputs": {rel(p): sha256(p) for p in inputs},
            "pass": passed,
            "summary": summary,
            "rows": rows,
            "ids": id_files,
            "canonical_texts": id_canonical,
            "same_id": id_same,
            "sizes": size_rows,
        }
        pathlib.Path(args.record).write_text(json.dumps(rec, indent=1) + "\n")
        print(f"record: {args.record}")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
