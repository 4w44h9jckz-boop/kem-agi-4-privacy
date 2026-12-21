"""Vectors of the delivery descriptor draft (erc/erc-delivery-descriptor.md) and of its extension, the
agility part (erc/erc-agile-kem-suites.md), from the kit's descriptors.

    python3 erc/assets/delivery-descriptor/vectors.py --write          # writes both vectors.json files
    python3 erc/assets/delivery-descriptor/vectors.py                  # checks them, runs the cross-check
    python3 erc/assets/delivery-descriptor/vectors.py --record PATH    # the same, and writes a record

erc/assets/delivery-descriptor/vectors.json (the base draft) holds:
- the canonical encoding (RFC 8785) and id (keccak256) of every KEM descriptor and profile in
  checklist/descriptors/
- reformatted copies (members in reverse order, indented, with escaped characters) that must have
  the same id
- numbers: descriptor texts a reader accepts or rejects under Section 1's reading rules (A1):
  the number rule, I-JSON's lone surrogates, and ASCII member names
- receiver's parts under the ERC-5564 profile (wallet.json) for every case of
  erc/assets/vectors/meta_address.json that the wallet decodes, with the commitment the profile's
  construction gives, which must equal the case's
- addresses: each meta_address.json case decoded under wallet.json beside the wallet's verdict,
  and addresses under the other profiles' forms (A5)
- envelopes: envelopes split into the profile's fields, or rejected (A4)
- commitments: the commitment's construction under each of its hashes (A9)
- valid and invalid: descriptors, and receiver's parts, each naming the rule it tests

erc/assets/agile-kem-suites/vectors.json (the agility part) holds list decoding cases (B2, A5),
envelopes under suite ids, the sender's choice of suite (B3), receiver's parts (B6), and valid and
invalid profiles for the rules B1 to B5 and for the agility rules the base draft's Section 4 had.

A case's `rule` is a key of kitlib.RULES. An invalid case is rejected, and among the rules it breaks
(kitlib.rule_of of each failed check, or the schema) is its `rule`; a valid case passes every rule
and the schemas.

The default run regenerates the vectors and compares them with both files, runs the schemas and the
rules on every descriptor and case, and runs crosscheck/crosscheck.mjs (an RFC 8785 implementation,
keccak256, SHA-256 and SHA3-256, JSON Schema validation, the number rule and the list decoding in
JavaScript, independent of kitlib.py). --record also writes a record of that run.
"""
import argparse, copy, datetime, hashlib, json, pathlib, platform, subprocess, sys
import importlib.metadata

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[2]
AGILITY = REPO / "erc" / "assets" / "agile-kem-suites"
sys.path.insert(0, str(REPO / "checklist"))
import kitlib as K  # noqa: E402

META_VECTORS = REPO / "erc" / "assets" / "vectors" / "meta_address.json"
BASE_FILE, AGILITY_FILE = HERE / "vectors.json", AGILITY / "vectors.json"


def rel(p):
    return str(pathlib.Path(p).relative_to(REPO))


def clean(d):
    return {k: v for k, v in d.items() if not k.startswith("_")}


def hx(b):
    return "0x" + bytes(b).hex()


def reformat(obj):
    """The same JSON value written another way: members in reverse order, indented, and every
    non-ASCII-letter character of a string escaped as \\uXXXX where JSON allows it."""
    def rev(x):
        if isinstance(x, dict):
            return {k: rev(x[k]) for k in reversed(list(x))}
        if isinstance(x, list):
            return [rev(v) for v in x]
        return x
    text = json.dumps(rev(obj), indent=3, ensure_ascii=True)
    return text.replace("/", "\\/")


def filler(label, n):
    """n bytes that stand for a key or a ciphertext whose contents no rule reads."""
    return hashlib.shake_256(label.encode()).digest(n)


# Two secp256k1 points the wallet's meta-address vectors use (valid compressed points).
SPEND_PK = bytes.fromhex("02e802923641efe329e0acf3dcaaa9eca9e2e2bb18e1a5a678fa5f22958501817d")
VIEW_PK = bytes.fromhex("0223a86a2c3666e6d14b9f02348fd665fcbfc2f6af8f9435ba1707e9283fc34c3e")
NOT_ON_CURVE = bytes.fromhex("02" + "ff" * 32)


class World:
    """The kit's descriptors, loaded once."""

    def __init__(self):
        self.kems, self.profiles = K.load_kems(), K.load_profiles()
        self.byname = {d["kem"]["name"]: kid for kid, d in self.kems.items()}

    def prof(self, name):
        return clean(self.profiles[name])

    def kem(self, name):
        return clean(self.kems[self.byname[name]])


def mod(doc, f):
    d = copy.deepcopy(doc)
    f(d)
    return d


# ------------------------------------------------------------------------------------ verdicts

def verdict(w, kind, doc, address=None):
    """kitlib's verdict on one document: the failed checks, their rules, the schema errors."""
    try:
        if kind == "kem":
            checks = K.check_kem(K.kem_id(doc), doc, w.kems)
        elif kind == "profile":
            checks = K.check_profile(doc, w.kems) + K.key_source_checks(doc, w.profiles)
        else:
            prof = w.profiles[doc["_profile"]]
            checks = K.check_receiver(prof, w.kems, address, clean(doc))
        failed, error = [x for ok, x, _ in checks if not ok], None
    except (KeyError, TypeError, StopIteration, ValueError, IndexError, AttributeError) as e:
        failed, error = [], f"{type(e).__name__}: {e}"
    errs = K.schema_errors(clean(doc))
    return {"valid": not failed and not errs and error is None, "failed": failed,
            "rules": sorted({K.rule_of(x) for x in failed} - {"-"} | ({"schema"} if errs else set())),
            "schema_errors": errs, "exception": error}


# ------------------------------------------------------------------------------------ base cases

def number_cases(w):
    """A1: the reader accepts or rejects a descriptor's text, before its schema."""
    text = (REPO / w.kems[w.byname["X25519"]]["_path"]).read_text()
    assert text.count('"pk": 32') == 1
    out = [{"case": "a KEM descriptor as written", "rule": "A1", "text": text, "reader": "accepts"}]
    for case, new, ok in [("pk written as 32.0", "32.0", False), ("pk written as 3.2e1", "3.2e1", False),
                          ("pk written as 32e0", "32e0", False), ("pk negative", "-32", False), ("pk written as -0", "-0", False),
                          ("pk 2^53", "9007199254740992", False), ("pk 2^53 - 1", "9007199254740991", True)]:
        out.append({"case": case, "rule": "A1", "text": text.replace('"pk": 32', f'"pk": {new}'), "reader": "accepts" if ok else "rejects"})
    ch = (REPO / w.profiles["schemeid5-channel"]["_path"]).read_text()
    assert ch.count('"first_counter": 1,') == 1
    out.append({"case": "a channel profile as written", "rule": "A1", "text": ch, "reader": "accepts"})
    out.append({"case": "first_counter written as 1.0", "rule": "A1", "text": ch.replace('"first_counter": 1,', '"first_counter": 1.0,'), "reader": "rejects"})
    out.append({"case": "first_counter written as 1E0", "rule": "A1", "text": ch.replace('"first_counter": 1,', '"first_counter": 1E0,'), "reader": "rejects"})
    # I-JSON and ASCII member names: an escaped surrogate pair is one character, a lone one is not
    # I-JSON, and a member name outside ASCII breaks Section 1 before any schema sees it.
    assert text.count('"name": "X25519"') == 1
    for case, old, new, ok in [
            ("the name with an escaped surrogate pair", '"name": "X25519"', '"name": "X25519 \\ud83d\\ude00"', True),
            ("the name with an escaped lone surrogate", '"name": "X25519"', '"name": "X25519 \\ud800"', False),
            ("a member name outside ASCII", '"pk": 32', '"pk": 32, "p\\u00e9": 32', False)]:
        out.append({"case": case, "rule": "A1", "text": text.replace(old, new), "reader": "accepts" if ok else "rejects"})
    return out


def receiver_cases(w):
    """Receiver's parts under wallet.json for each case of meta_address.json the wallet decodes."""
    prof = w.profiles["wallet"]
    pid = K.profile_id(prof)
    out = []
    for c in json.loads(META_VECTORS.read_text())["cases"]:
        if not c["decoded"].get("ok"):
            continue
        b = bytes.fromhex(c["meta"])
        form, vals = K.decode_address(prof["profile"], b, w.kems)
        spending = ([{"id": "0x01", "pk": hx(vals["spend_pk"])}] if "spend_pk" in vals
                    else [{"id": f"0x{i:02x}", "pk": hx(k)} for i, k in vals["spending"]])
        suites = [{"id": f"0x{i:02x}", "pk": hx(k)} for i, k in vals["suites"]]
        rdoc = {"descriptor": "receiver/v1", "receiver": {"profile": pid, "suites": suites, "spending": spending,
                                                          "commitment": hx(K.commitment(prof["profile"], b))}}
        out.append({"case": c["case"], "meta": c["meta"], "form": form, "receiver": rdoc,
                    "commitment_in_meta_address_vectors": c.get("commitment")})
    return out


def decode_result(prof, b, kems):
    try:
        form, vals = K.decode_address(prof, b, kems)
    except K.DecodeError as e:
        return {"error": e.kind}
    out = {"form": form}
    for k, v in vals.items():
        out[k] = [{"id": i, "key_bytes": len(x)} for i, x in v] if isinstance(v, list) else len(v)
    return out


def address_cases(w):
    """A5: addresses decoded under a profile; the meta_address.json cases beside the wallet's verdict."""
    out = []
    wp = w.profiles["wallet"]["profile"]
    for c in json.loads(META_VECTORS.read_text())["cases"]:
        got = decode_result(wp, bytes.fromhex(c["meta"]), w.kems)
        agree = ("error" in got) != bool(c["decoded"].get("ok"))
        row = {"case": c["case"], "rule": "A5", "profile": "checklist/descriptors/profiles/wallet.json", "bytes": "0x" + c["meta"],
               "result": got, "wallet": c["decoded"].get("error") or "ok"}
        if not agree:
            row["why_they_differ"] = ("the bytes are the commitment form meta-v3, which the profile's address decodes; the wallet's "
                                      "meta-address decoder wants keys and answers IsCommitment")
        out.append(row)

    def add(case, name, b, rule="A5"):
        out.append({"case": case, "rule": rule, "profile": w.profiles[name]["_path"], "bytes": hx(b),
                    "result": decode_result(w.profiles[name]["profile"], b, w.kems)})
    ek768, ek1024 = filler("ek, ML-KEM-768", 1184), filler("ek, ML-KEM-1024", 1568)
    meta = SPEND_PK + VIEW_PK + ek768
    add("ERC-8441: a 1250-byte meta-address, its single form with no leading value", "erc-8441", meta)
    add("ERC-8441: 1249 bytes", "erc-8441", meta[:-1])
    add("ERC-8441: 1251 bytes", "erc-8441", meta + b"\x00")
    add("ERC-8441: spending_pk with tag 0x04", "erc-8441", b"\x04" + meta[1:])
    add("ERC-8441: spending_pk not on the curve", "erc-8441", NOT_ON_CURVE + meta[33:])
    add("ERC-8441 at ML-KEM-1024: a 1634-byte meta-address", "erc-8441-1024", SPEND_PK + VIEW_PK + ek1024)
    add("ERC-8441 at ML-KEM-1024: the 1250-byte meta-address of ML-KEM-768", "erc-8441-1024", meta)
    com = K.commitment(w.profiles["wallet"]["profile"], bytes.fromhex(json.loads(META_VECTORS.read_text())["cases"][0]["meta"]))
    add("wallet: the commitment form, led by the commitment's value 0x03", "wallet", com)
    add("wallet: a leading byte no form has (0x05)", "wallet", b"\x05" + com[1:])
    add("wallet: empty", "wallet", b"")
    xw = w.kems[w.byname["X-Wing"]]["kem"]["sizes"]["pk"]
    add("wallet meta-v2: spending scheme 0x01 and an unknown 0x7e, X-Wing", "wallet",
        b"\x02" + K.encode_list([(1, SPEND_PK), (0x7e, b"opaque")]) + K.encode_list([(1, filler("x-wing pk", xw))]))
    add("wallet meta-v2: spending scheme 0x02 not on the curve", "wallet",
        b"\x02" + K.encode_list([(2, NOT_ON_CURVE)]) + K.encode_list([(1, filler("x-wing pk", xw))]))
    return out


def envelope_cases(w, names):
    """A4: envelopes under single-KEM, channel and agility profiles."""
    out = []

    def add(case, name, data, rule="A4"):
        p = w.profiles[name]["profile"]
        try:
            vals = K.read_envelope(p, data, w.kems)
            res = {"fields": {k: len(v) for k, v in vals.items()}}
        except K.DecodeError as e:
            res = {"error": e.kind}
        out.append({"case": case, "rule": rule, "profile": w.profiles[name]["_path"],
                    "data": hx(data) if isinstance(data, bytes) else {k: hx(v) for k, v in data.items()}, "result": res})
    if "erc-8441" in names:
        epk_ct = VIEW_PK + filler("ct, ML-KEM-768", 1088)
        add("ERC-8441: epk || ct, the view tag, no token metadata", "erc-8441", epk_ct + b"\x2a")
        add("ERC-8441: with 56 bytes of token metadata", "erc-8441", epk_ct + b"\x2a" + bytes(56))
        add("ERC-8441: no view tag", "erc-8441", epk_ct)
        add("ERC-8441 at ML-KEM-1024, the calldata form", "erc-8441-1024", VIEW_PK + filler("ct, ML-KEM-1024", 1568) + b"\x2a")
        ref = bytes([1]) + filler("versioned hash", 31) + (7).to_bytes(2, "big")
        add("ERC-8441 blob form: the announcement's part and the ciphertext read from the blob", "erc-8441-blob",
            {"announcement": VIEW_PK + ref + b"\x2a", "blob": filler("ct, ML-KEM-1024", 1568)})
        add("ERC-8441 blob form: the ciphertext one byte short", "erc-8441-blob",
            {"announcement": VIEW_PK + ref + b"\x2a", "blob": filler("ct, ML-KEM-1024", 1567)})
        add("ERC-8441 blob form: the ciphertext one byte long", "erc-8441-blob",
            {"announcement": VIEW_PK + ref + b"\x2a", "blob": filler("ct, ML-KEM-1024", 1569)})
        add("ERC-8441 blob form: no view tag", "erc-8441-blob", {"announcement": VIEW_PK + ref, "blob": filler("ct, ML-KEM-1024", 1568)})
        add("schemeId 5 memo: the view tag", "schemeid5-channel", b"\x2a")
        add("schemeId 5 memo: the view tag and token metadata", "schemeid5-channel", b"\x2a" + bytes(56))
        add("schemeId 5 memo: empty metadata", "schemeid5-channel", b"")
        add("scenario 8: no memo", "wallet-scenario8", b"")
        add("scenario 8: a sealed empty memo (the tag)", "wallet-scenario8", bytes(16))
        add("scenario 8: a sealed memo of 10 bytes (26 bytes)", "wallet-scenario8", bytes(26))
        add("scenario 8: 10 bytes, shorter than the tag", "wallet-scenario8", bytes(10))
    if "wallet" in names:
        xwct = w.kems[w.byname["X-Wing"]]["kem"]["sizes"]["ct"]
        env = b"\x01" + filler("X-Wing ct", xwct) + b"\x2a"
        add("wallet, suite 0x01: no sealed note", "wallet", env)
        add("wallet, suite 0x01: a sealed note of 2 bytes", "wallet", env + bytes(2))
        add("wallet, suite 0x01: a sealed note of 15 bytes", "wallet", env + bytes(15))
        add("wallet, suite 0x01: a sealed note of 16 bytes", "wallet", env + bytes(16))
    if "agility" in names:
        ml = w.kems[w.byname["ML-KEM-1024"]]["kem"]["sizes"]["ct"]
        add("wallet, suite 0x03: the ciphertext is ML-KEM-1024's", "wallet", b"\x03" + filler("ML-KEM-1024 ct", ml) + b"\x2a", "agility")
        add("wallet, suite 0x00: reserved", "wallet", b"\x00" + bytes(40), "B2")
        add("wallet, suite 0x7e: not a suite of the profile", "wallet", b"\x7e" + bytes(40), "agility")
        add("wallet, suite 0x01: truncated ciphertext", "wallet", b"\x01" + bytes(100), "agility")
        add("railgun, suite 0xf1: the listed component's ciphertext, then the engine's memo", "railgun",
            b"\xf1" + filler("ML-KEM-768 ct", 1088) + b"memo", "agility")
    return out


def commitment_cases(w):
    """A9: the commitment over a meta-v1 form under each hash."""
    b = bytes.fromhex(json.loads(META_VECTORS.read_text())["cases"][0]["meta"])
    c = w.profiles["wallet"]["profile"]["address"]["commitment"]
    out = []
    for h in K.HASHES:
        p = mod(w.profiles["wallet"]["profile"], lambda d: d["address"]["commitment"].update(hash=h))
        out.append({"case": f"the wallet's construction under {h}", "rule": "A9", "hash": h, "label": c["label"], "take": c["take"],
                    "value": c["value"], "bytes": hx(b), "commitment": hx(K.commitment(p, b))})
    return out


def base_cases(w):
    """(valid, invalid): descriptors and receiver's parts, each naming its rule."""
    valid, invalid = [], []
    P = {n: w.prof(n) for n in w.profiles}
    for name, rule, why in [("erc-8441", "A2", "one KEM"), ("schemeid5-channel", "A2", "a channel"), ("wallet", "A2", "an extension member, agility"),
                            ("erc-8441-blob", "A3", "two parts, ledger-log and data-availability"), ("wallet-scenario8", "A3", "a transaction-calldata part"),
                            ("erc-8441", "A4", "one ciphertext field per component, in the components' order"),
                            ("erc-8441-blob", "A4", "a pointer to a field of another part"), ("wallet", "A4", "min and allow_empty on the rest"),
                            ("wallet", "A5", "three forms led by 0x01, 0x02 and the commitment's 0x03; an encoding on spend_pk"),
                            ("erc-8441", "A5", "a single form with no leading value"),
                            ("schemeid5-channel", "A6", "a key source of profiles, a consent option"), ("wallet-scenario8", "A6", "a key source of text, a ratchet"),
                            ("erc-8441-blob", "A7", "an option in the address"), ("railgun", "A9", "a commitment field inside a form the commitment is not over"),
                            ("wallet", "A10", "claims with the suites they cover"), ("schemeid5-channel", "A10", "a claim without suites"),
                            ("wallet", "A11", "spending schemes with a key's length and encoding")]:
        valid.append({"case": f"{name}.json: {why}", "rule": rule, "kind": "profile", "file": w.profiles[name]["_path"]})
    for name, rule, why in [("X-Wing", "kem", "a hybrid whose sizes, level and components agree"), ("secp256k1 ECDH", "kem", "a classical primitive without a level"),
                            ("ERC-8441 hybrid (secp256k1 ECDH + ML-KEM-768)", "claims", "a cited claim and an open one")]:
        valid.append({"case": f"{pathlib.Path(w.kems[w.byname[name]]['_path']).name}: {why}", "rule": rule, "kind": "kem",
                      "file": w.kems[w.byname[name]]["_path"]})
    valid.append({"case": "a two-byte option, bit 15", "rule": "A7", "kind": "profile",
                  "document": mod(P["erc-8441-blob"], lambda d: d["profile"]["address"]["option"].update(bytes=2, bit=15))})
    valid.append({"case": "the wallet's commitment under keccak256", "rule": "A9", "kind": "profile",
                  "document": mod(P["wallet"], lambda d: d["profile"]["address"]["commitment"].update(hash="keccak256"))})
    valid.append({"case": "a profile without note_encryption", "rule": "A6", "kind": "profile",
                  "document": mod(P["wallet"], lambda d: d["profile"].pop("note_encryption"))})

    def inv(case, rule, base, f, kind="profile"):
        invalid.append({"case": case, "rule": rule, "kind": kind, "document": mod(base, f)})
    xw, x25519 = w.kem("X-Wing"), w.kem("X25519")
    inv("a classical KEM with a level", "kem", x25519, lambda d: d["kem"].update(level=3), "kem")
    inv("a hybrid whose level is above its post-quantum component's", "kem", xw, lambda d: d["kem"].update(level=5), "kem")
    inv("a hybrid without a combiner", "kem", xw, lambda d: d["kem"].pop("combiner"), "kem")
    inv("a hybrid whose pk is not its components' concatenated", "kem", xw, lambda d: d["kem"]["sizes"].update(pk=1217), "kem")
    inv("a size of zero", "kem", x25519, lambda d: d["kem"]["sizes"].update(ct=0), "kem")
    inv("an unknown kind", "kem", x25519, lambda d: d["kem"].update(kind="combined"), "kem")
    inv("a claim without a source", "claims", xw, lambda d: d["claims"][0].pop("source"), "kem")
    e8, ch, wl, bl, s8 = P["erc-8441"], P["schemeid5-channel"], P["wallet"], P["erc-8441-blob"], P["wallet-scenario8"]
    # A2
    inv("one KEM and the agility part", "A2", wl, lambda d: d["profile"].update(kem=K.kem_id(xw)))
    inv("one KEM and a channel", "A2", ch, lambda d: d["profile"].update(kem=K.kem_id(xw)))
    inv("no delivery choice", "A2", e8, lambda d: d["profile"].pop("kem"))
    inv("a member the format does not define", "A2", wl, lambda d: d["profile"].update(extra="x"))
    inv("an object member no extension defines", "A2", e8, lambda d: d["profile"].update(suites2={"x": 1}))
    # A3
    inv("the notification as one object, the old format", "A3", e8, lambda d: d["profile"].update(notification=d["profile"]["notification"][0]))
    inv("an empty notification", "A3", e8, lambda d: d["profile"].update(notification=[]))
    inv("an unknown notification channel", "A3", e8, lambda d: d["profile"]["notification"][0].update(channel="email"))
    inv("two parts under one name", "A3", bl, lambda d: d["profile"]["notification"][1].update(part="announcement"))
    inv("a part name with a capital letter", "A3", e8, lambda d: d["profile"]["notification"][0].update(part="Announcement"))
    # A4
    inv("two envelope fields that take the rest", "A4", wl, lambda d: d["profile"]["envelope"]["fields"][2].update(bytes="rest"))
    inv("the rest before the part's last field", "A4", bl,
        lambda d: d["profile"]["envelope"]["fields"].insert(4, d["profile"]["envelope"]["fields"].pop(3)))
    inv("a field of a two-part notification without its part", "A4", bl, lambda d: d["profile"]["envelope"]["fields"][3].pop("part"))
    inv("a field naming a part the notification does not have", "A4", bl, lambda d: d["profile"]["envelope"]["fields"][3].update(part="calldata"))
    inv("a part on a field of a one-part notification", "A4", e8, lambda d: d["profile"]["envelope"]["fields"][2].update(part="announcement"))
    inv("the components' fields out of their order", "A4", e8, lambda d: d["profile"]["envelope"]["fields"].reverse() or
        d["profile"]["envelope"]["fields"].reverse() or d["profile"]["envelope"]["fields"].insert(0, d["profile"]["envelope"]["fields"].pop(1)))
    inv("a component that is not one of the KEM's", "A4", e8, lambda d: d["profile"]["envelope"]["fields"][1].update(component="ML-KEM-1024"))
    inv("kem_ct beside a component's field", "A4", e8, lambda d: d["profile"]["envelope"]["fields"][0].update(name="kem_ct") or
        d["profile"]["envelope"]["fields"][0].pop("component"))
    inv("a component on a field of a fixed length", "A4", e8, lambda d: d["profile"]["envelope"]["fields"][2].update(component="ML-KEM-768"))
    inv("a pointer to a field of its own part", "A4", bl, lambda d: d["profile"]["envelope"]["fields"][1].update(points_to="view_tag"))
    inv("a pointer to a field that does not exist", "A4", bl, lambda d: d["profile"]["envelope"]["fields"][1].update(points_to="blob_ct"))
    inv("a pointer whose length is ct", "A4", bl, lambda d: d["profile"]["envelope"]["fields"][1].update(bytes="ct"))
    inv("min on a field of a fixed length", "A4", wl, lambda d: d["profile"]["envelope"]["fields"][2].update(min=1))
    inv("allow_empty on a field of a fixed length", "A4", e8, lambda d: d["profile"]["envelope"]["fields"][2].update(allow_empty=True))
    inv("a ciphertext field under a channel", "A4", ch, lambda d: d["profile"]["envelope"]["fields"].insert(0, {"name": "kem_ct", "bytes": "ct"}))
    # A5
    inv("two forms with one leading value", "A5", wl, lambda d: d["profile"]["address"]["forms"][1]["fields"][0].update(value="0x01"))
    inv("one form's leading value a prefix of another's", "A5", wl, lambda d: d["profile"]["address"]["forms"][1]["fields"][0].update(value="0x0102"))
    inv("a form with no leading value beside others", "A5", wl, lambda d: d["profile"]["address"]["forms"][1]["fields"].pop(0))
    inv("an encoding on a 32-byte field", "A5", wl, lambda d: d["profile"]["address"]["forms"][0]["fields"][1].update(bytes=32))
    inv("a list with no id width", "A5", wl, lambda d: d["profile"]["address"]["forms"][1]["fields"][1].update(name="keys"))
    inv("a suite list without the agility part", "A5", e8, lambda d: d["profile"]["address"]["forms"][0]["fields"].append({"name": "suites", "list": True}))
    inv("a spending list without spending schemes", "A5", wl, lambda d: d["profile"]["one_time_address"].pop("spending_schemes"))
    inv("one field name twice in a form", "A5", e8, lambda d: d["profile"]["address"]["forms"][0]["fields"][1].update(name="spending_pk"))
    # A6
    inv("a channel profile with an address", "A6", ch, lambda d: d["profile"].update(address=e8["profile"]["address"]))
    inv("a key source with profiles and a text", "A6", ch, lambda d: d["profile"]["channel"]["key_source"].update(text="a seed"))
    inv("a key source with no profile", "A6", ch, lambda d: d["profile"]["channel"]["key_source"].update(profiles=[]))
    inv("a key source naming one profile twice", "A6", ch,
        lambda d: d["profile"]["channel"]["key_source"].update(profiles=d["profile"]["channel"]["key_source"]["profiles"][:1] * 2))
    inv("a key source naming a profile the reader does not have", "A6", ch,
        lambda d: d["profile"]["channel"]["key_source"].update(profiles=["0x" + "11" * 32]))
    inv("a window of 0", "A6", ch, lambda d: d["profile"]["channel"].update(window=0))
    inv("a channel without its consent requirement", "A6", s8, lambda d: d["profile"]["channel"]["requirements"].pop("consent"))
    # A7
    inv("an option's bit outside its byte", "A7", bl, lambda d: d["profile"]["address"]["option"].update(bit=8))
    inv("a consent option's bit outside its byte", "A7", ch, lambda d: d["profile"]["channel"]["consent_option"].update(bit=9))
    # A9
    inv("a commitment over a form that does not exist", "A9", wl, lambda d: d["profile"]["address"]["commitment"].update(over=["meta-v9"]))
    inv("a commitment field of the wrong length", "A9", wl, lambda d: d["profile"]["address"]["forms"][2]["fields"][0].update(bytes=32))
    inv("a commitment hash outside the three", "A9", wl, lambda d: d["profile"]["address"]["commitment"].update(hash="BLAKE2b"))
    inv("a commitment field without the commitment", "A9", wl, lambda d: d["profile"]["address"].pop("commitment"))
    # A10
    inv("a claim covering a suite the profile does not list", "A10", wl, lambda d: d["claims"][0].update(suites=["0x02"]))
    inv("a claim with suites on a profile without suites", "A10", ch, lambda d: d["claims"][0].update(suites=["0x01"]))
    # A11
    inv("a spending scheme as text, the old format", "A11", wl,
        lambda d: d["profile"]["one_time_address"]["spending_schemes"].update({"0x01": "the Ethereum address of spend_pk + tweak * G"}))
    inv("a spending key encoding on 32 bytes", "A11", wl, lambda d: d["profile"]["one_time_address"]["spending_schemes"]["0x02"]["key"].update(bytes=32))
    inv("a spending scheme under a reserved id", "A11", wl,
        lambda d: d["profile"]["one_time_address"]["spending_schemes"].update({"0xff": d["profile"]["one_time_address"]["spending_schemes"]["0x01"]}))
    return valid, invalid


def receiver_rule_cases(w):
    """Receiver's parts (A2, A6, A9, B6 in the agility file) with the address bytes they describe."""
    e8 = w.profiles["erc-8441"]
    meta = SPEND_PK + VIEW_PK + filler("ek, ML-KEM-768", 1184)
    good = {"descriptor": "receiver/v1", "receiver": {"profile": K.profile_id(e8), "kem_pk": hx(meta[33:]), "fields": {"spending_pk": hx(SPEND_PK)}}}
    wl = w.profiles["wallet"]
    m0 = json.loads(META_VECTORS.read_text())["cases"][0]
    wrec = receiver_cases(w)[0]["receiver"]
    out = {"valid": [], "invalid": []}

    def add(group, case, rule, prof, rdoc, b):
        out[group].append({"case": case, "rule": rule, "kind": "receiver", "profile": prof["_path"], "document": rdoc,
                           "address": hx(b) if b is not None else None})
    add("valid", "ERC-8441: kem_pk and the spending key, no commitment", "A9", e8, good, meta)
    add("valid", "wallet: the part alone, without the address's bytes", "A9", wl, wrec, None)
    add("invalid", "ERC-8441: a commitment where the profile has none", "A9", e8, mod(good, lambda d: d["receiver"].update(commitment="0x03" + "00" * 30)), meta)
    add("invalid", "wallet: no commitment where the profile has one", "A9", wl, mod(wrec, lambda d: d["receiver"].pop("commitment")), bytes.fromhex(m0["meta"]))
    add("invalid", "wallet: a commitment the construction does not give", "A9", wl,
        mod(wrec, lambda d: d["receiver"].update(commitment="0x03" + "00" * 30)), bytes.fromhex(m0["meta"]))
    add("invalid", "ERC-8441: suites under a profile with one KEM", "A2", e8,
        mod(good, lambda d: d["receiver"].update(suites=[{"id": "0x01", "pk": "0x00"}])), meta)
    add("invalid", "ERC-8441: kem_pk one byte short", "kem", e8, mod(good, lambda d: d["receiver"].update(kem_pk=hx(meta[33:-1]))), meta)
    add("invalid", "ERC-8441: a meta-address of 1249 bytes", "A5", e8, good, meta[:-1])
    add("invalid", "a receiver's part under a channel profile", "A6", w.profiles["schemeid5-channel"],
        {"descriptor": "receiver/v1", "receiver": {"profile": K.profile_id(w.profiles["schemeid5-channel"]), "kem_pk": hx(meta[33:])}}, None)
    return out


# ------------------------------------------------------------------------------------ agility cases

def list_cases(w):
    """B2 and A5: the list encoding, with its id width, reserved ids and known keys."""
    out = []

    def add(case, rule, b, width=1, reserved=(), known=None):
        try:
            entries = K.decode_list_all(b, width, set(reserved), known)
            res = {"entries": [{"id": K.hexid(i, width), "key": hx(k)} for i, k in entries]}
        except K.DecodeError as e:
            res = {"error": e.kind}
        out.append({"case": case, "rule": rule, "width": width, "reserved": [K.hexid(i, width) for i in reserved],
                    "known": {K.hexid(i, width): {"bytes": n, **({"encoding": e} if e else {})} for i, (n, e) in (known or {}).items()},
                    "bytes": hx(b), "result": res})
    R1, R2 = (0x00, 0xff), (0x0000, 0xffff)
    K1 = {0x01: (4, None), 0x03: (2, None)}
    add("one entry", "B2", K.encode_list([(1, b"\xaa" * 4)]), 1, R1, K1)
    add("two entries in the receiver's order", "B2", K.encode_list([(3, b"\xbb" * 2), (1, b"\xaa" * 4)]), 1, R1, K1)
    add("an unknown id, kept with its key", "B2", K.encode_list([(0x7e, b"opaque"), (1, b"\xaa" * 4)]), 1, R1, K1)
    add("only an unknown id", "B2", K.encode_list([(0x7e, b"")]), 1, R1, K1)
    add("count 0", "B2", b"\x00", 1, R1, K1)
    add("empty", "B2", b"", 1, R1, K1)
    add("a duplicate id", "B2", K.encode_list([(1, b"\xaa" * 4), (1, b"\xaa" * 4)]), 1, R1, K1)
    add("a duplicate unknown id", "B2", K.encode_list([(0x7e, b""), (0x7e, b"")]), 1, R1, K1)
    add("reserved id 0x00", "B2", K.encode_list([(0, b"\xaa" * 4)]), 1, R1, K1)
    add("reserved id 0xff after a known one", "B2", K.encode_list([(1, b"\xaa" * 4), (0xff, b"")]), 1, R1, K1)
    add("a known id whose key is one byte short", "B2", K.encode_list([(1, b"\xaa" * 3)]), 1, R1, K1)
    add("a trailing byte", "B2", K.encode_list([(1, b"\xaa" * 4)]) + b"\x00", 1, R1, K1)
    add("a key past the end", "B2", K.encode_list([(1, b"\xaa" * 4)])[:-1], 1, R1, K1)
    add("an entry's header past the end", "B2", b"\x02" + K.encode_list([(1, b"\xaa" * 4)])[1:] + b"\x03\x00", 1, R1, K1)
    K2 = {0x0001: (4, None), 0x0102: (1, None)}
    add("width 2: two entries", "B2", K.encode_list([(0x0102, b"\x01"), (0x0001, b"\xaa" * 4)], 2), 2, R2, K2)
    add("width 2: an unknown id 0x00ff, kept", "B2", K.encode_list([(0x00ff, b"x"), (0x0001, b"\xaa" * 4)], 2), 2, R2, K2)
    add("width 2: reserved id 0xffff", "B2", K.encode_list([(0xffff, b"")], 2), 2, R2, K2)
    add("width 2: a duplicate id", "B2", K.encode_list([(0x0001, b"\xaa" * 4), (0x0001, b"\xaa" * 4)], 2), 2, R2, K2)
    add("width 2 bytes read as width 1: a key past the end", "B2", K.encode_list([(0x0001, b"\xaa" * 4)], 2), 1, R1, None)
    KS = {0x01: (33, "sec1-compressed-secp256k1"), 0x02: (33, "sec1-compressed-secp256k1")}
    add("spending: 0x01, a point on secp256k1", "A5", K.encode_list([(1, SPEND_PK)]), 1, R1, KS)
    add("spending: 0x02, tag 0x04", "A5", K.encode_list([(2, b"\x04" + SPEND_PK[1:])]), 1, R1, KS)
    add("spending: 0x01, x not on the curve", "A5", K.encode_list([(1, NOT_ON_CURVE)]), 1, R1, KS)
    add("spending: 0x01, x at least p", "A5", K.encode_list([(1, b"\x02" + (K.P_SECP256K1 + 1).to_bytes(32, "big"))]), 1, R1, KS)
    return out


def choice_cases(w):
    """B3: the suite a sender takes from a receiver's list."""
    out = []
    wp = w.prof("wallet")

    def add(case, prof, listed, implemented, denied=(), bad_keys=()):
        got = K.choose_suite(prof["profile"], [(i, b"") for i in listed], set(implemented), set(denied), lambda i, k: i not in bad_keys)
        out.append({"case": case, "rule": "B3", "roles": {s["id"]: s["role"] for s in prof["profile"]["agility"]["suites"]},
                    "listed": [f"0x{i:02x}" for i in listed], "implemented": [f"0x{i:02x}" for i in implemented],
                    "denied": [f"0x{i:02x}" for i in denied], "key_fails_input_checks": [f"0x{i:02x}" for i in bad_keys],
                    "chosen": f"0x{got:02x}" if got is not None else None})
    add("the first listed suite", wp, [1, 3], [1, 3])
    add("the receiver's order", wp, [3, 1], [1, 3])
    add("an unknown suite skipped", wp, [0x7e, 1, 3], [1, 3])
    add("a suite the sender does not implement skipped", wp, [1, 3], [3])
    add("a denied suite skipped", wp, [1, 3], [1, 3], [1])
    add("every suite denied", wp, [1, 3], [1, 3], [1, 3])
    add("a key that fails its input checks skipped", wp, [1, 3], [1, 3], (), [1])
    retired = mod(wp, lambda d: d["profile"]["agility"]["suites"][1].update(role="retired"))
    add("a retired suite skipped", retired, [3, 1], [1, 3])
    add("only a retired suite: none", retired, [3], [1, 3])
    return out


def agility_cases(w):
    P = {n: w.prof(n) for n in w.profiles}
    wl, rg = P["wallet"], P["railgun"]
    valid = [{"case": "wallet.json", "rule": "agility", "kind": "profile", "file": w.profiles["wallet"]["_path"]},
             {"case": "railgun.json: suites that list one component's key", "rule": "agility", "kind": "profile", "file": w.profiles["railgun"]["_path"]},
             {"case": "an experimental range of one id", "rule": "B1", "kind": "profile",
              "document": mod(wl, lambda d: d["profile"]["agility"].update(experimental_ids={"first": "0xf3", "last": "0xf3"}))},
             {"case": "a retired suite beside two active ones", "rule": "B4", "kind": "profile",
              "document": mod(wl, lambda d: d["profile"]["agility"]["suites"].append(
                  {"id": "0x04", "name": "ML-KEM-768", "kem": w.byname["ML-KEM-768"], "role": "retired"}))},
             {"case": "no mandatory suite", "rule": "B5", "kind": "profile", "document": mod(wl, lambda d: d["profile"]["agility"].pop("mandatory_suites"))}]

    def width2(d):
        ag = d["profile"]["agility"]
        ag.update(suite_id_bytes=2, reserved_ids=["0x0000", "0xffff"], experimental_ids={"first": "0xff00", "last": "0xfffe"},
                  mandatory_suites=["0x0001", "0x0003"])
        for s in ag["suites"]:
            s["id"] = "0x00" + s["id"][2:]
        d["profile"]["envelope"]["fields"][0]["bytes"] = 2
        d["claims"] = [dict(c, suites=["0x00" + x[2:] for x in c["suites"]]) for c in d["claims"]]
    valid.append({"case": "suite ids two bytes wide", "rule": "B2", "kind": "profile", "document": mod(wl, width2)})
    invalid = []

    def inv(case, rule, base, f):
        invalid.append({"case": case, "rule": rule, "kind": "profile", "document": mod(base, f)})
    ag = lambda d: d["profile"]["agility"]  # noqa: E731
    inv("the experimental range as a list, the old format", "B1", wl, lambda d: ag(d).update(experimental_ids=["0xf0", "0xfe"]))
    inv("an experimental range whose first id is above its last", "B1", wl, lambda d: ag(d).update(experimental_ids={"first": "0xfe", "last": "0xf0"}))
    inv("an experimental range over a reserved id", "B1", wl, lambda d: ag(d).update(experimental_ids={"first": "0xf0", "last": "0xff"}))
    inv("an experimental id two bytes wide under one-byte ids", "B1", wl, lambda d: ag(d).update(experimental_ids={"first": "0x00f0", "last": "0x00fe"}))
    inv("two default suites", "B4", wl, lambda d: ag(d)["suites"][1].update(role="default"))
    inv("no default suite", "B4", wl, lambda d: ag(d)["suites"][0].update(role="backup"))
    inv("three active suites, at most two", "B4", wl, lambda d: ag(d)["suites"].append(
        {"id": "0x04", "name": "ML-KEM-768", "kem": w.byname["ML-KEM-768"], "role": "backup"}))
    inv("a mandatory suite that is not listed", "B5", wl, lambda d: ag(d).update(mandatory_suites=["0x02"]))
    inv("the suite id not first in the envelope", "agility", wl, lambda d: d["profile"]["envelope"]["fields"].insert(0, d["profile"]["envelope"]["fields"].pop(1)))
    inv("a suite under a reserved id", "agility", wl, lambda d: ag(d)["suites"][1].update(id="0x00"))
    inv("two suites under one id", "agility", wl, lambda d: ag(d)["suites"][1].update(id="0x01"))
    inv("a suite id two bytes wide under one-byte ids", "agility", wl, lambda d: ag(d)["suites"][1].update(id="0x0003"))
    inv("a reserved id two bytes wide under one-byte ids", "agility", wl, lambda d: ag(d).update(reserved_ids=["0x0000", "0xff"]))
    inv("a suite naming an unknown KEM", "agility", wl, lambda d: ag(d)["suites"][1].update(kem="0x" + "00" * 32))
    inv("a suite whose name differs from its KEM's", "agility", wl, lambda d: ag(d)["suites"][0].update(name="XWing"))
    inv("no binding of the suite id", "agility", wl, lambda d: ag(d).pop("binding"))
    inv("a listed component that is not a component", "agility", rg, lambda d: ag(d)["suites"][0].update(listed_component="ML-KEM-1024"))
    inv("component fields under a suite that is not a hybrid", "A4", wl, lambda d: d["profile"]["envelope"]["fields"].__setitem__(
        1, {"name": "kem_ct", "bytes": "ct", "component": "ML-KEM-768"}))
    return valid, invalid


def agility_receivers(w):
    """B6: receiver's parts under wallet.json, alone and with the address."""
    wl = w.profiles["wallet"]
    base = receiver_cases(w)[0]
    rec = base["receiver"]
    out = {"valid": [], "invalid": []}

    def add(group, case, rdoc, b=None, rule="B6"):
        out[group].append({"case": case, "rule": rule, "kind": "receiver", "profile": wl["_path"], "document": rdoc,
                           "address": hx(b) if b is not None else None})
    add("valid", "the receiver's suites as its address lists them", rec, bytes.fromhex(base["meta"]))
    add("valid", "the receiver's keys in the address's order", rec, bytes.fromhex(base["meta"]), "receiver")
    add("valid", "an unlisted suite 0x02 with a key of any length", mod(rec, lambda d: d["receiver"]["suites"].insert(0, {"id": "0x02", "pk": "0x0102"})))
    add("invalid", "a reserved suite id 0x00", mod(rec, lambda d: d["receiver"]["suites"].insert(0, {"id": "0x00", "pk": "0x0102"})))
    add("invalid", "reserved suite id 0xff", mod(rec, lambda d: d["receiver"]["suites"].append({"id": "0xff", "pk": "0x0102"})))
    add("invalid", "suite 0x01's key one byte short", mod(rec, lambda d: d["receiver"]["suites"][0].update(pk=d["receiver"]["suites"][0]["pk"][:-2])))
    add("invalid", "one suite id twice", mod(rec, lambda d: d["receiver"]["suites"].append(dict(d["receiver"]["suites"][0]))))
    add("invalid", "a suite id two bytes wide", mod(rec, lambda d: d["receiver"]["suites"][1].update(id="0x0003")))
    add("invalid", "the receiver's order differs from the address's", mod(rec, lambda d: d["receiver"]["suites"].reverse()), bytes.fromhex(base["meta"]),
        "receiver")
    return out


# ------------------------------------------------------------------------------------ build and evaluate

def build():
    w = World()
    xw = w.kems[w.byname["X-Wing"]]
    valid, invalid = base_cases(w)
    rr = receiver_rule_cases(w)
    base = {
        "header": {
            "what": "vectors of the delivery descriptor draft (erc/erc-delivery-descriptor.md)",
            "encoding": "RFC 8785 (JSON Canonicalization Scheme); id = keccak256 of the UTF-8 bytes of the canonical encoding of the identified part",
            "generator": "erc/assets/delivery-descriptor/vectors.py",
            "rules": {k: v for k, v in K.RULES.items() if not k.startswith("B")},
        },
        "kems": [{"file": d["_path"], "name": d["kem"]["name"], "id": kid, "canonical": K.canonical(d["kem"]).decode()}
                 for kid, d in sorted(w.kems.items(), key=lambda x: x[1]["_path"])],
        "profiles": [{"file": p["_path"], "id": K.profile_id(p), "canonical": K.canonical(p["profile"]).decode()}
                     for _, p in sorted(w.profiles.items())],
        "same_id": [
            {"what": "X-Wing's kem part, reformatted", "text": reformat(xw["kem"]), "id": K.kem_id(xw)},
            {"what": "the wallet profile's profile part, reformatted", "text": reformat(w.profiles["wallet"]["profile"]), "id": K.profile_id(w.profiles["wallet"])},
            {"what": "the schemeId 5 channel profile's profile part, reformatted", "text": reformat(w.profiles["schemeid5-channel"]["profile"]),
             "id": K.profile_id(w.profiles["schemeid5-channel"])},
        ],
        "numbers": number_cases(w),
        "receivers": receiver_cases(w),
        "addresses": address_cases(w),
        "envelopes": envelope_cases(w, {"erc-8441", "wallet"}),
        "commitments": commitment_cases(w),
        "valid": valid + rr["valid"],
        "invalid": invalid + rr["invalid"],
    }
    av, ai = agility_cases(w)
    ar = agility_receivers(w)
    agility = {
        "header": {
            "what": "vectors of the agility part, the extension of the delivery descriptor draft that the agile KEM suites draft defines (erc/erc-agile-kem-suites.md)",
            "schema": "erc/assets/agile-kem-suites/agility.schema.json, beside erc/assets/delivery-descriptor/schema/",
            "generator": "erc/assets/delivery-descriptor/vectors.py",
            "rules": {k: v for k, v in K.RULES.items() if k.startswith("B") or k == "agility"},
            "list_encoding": "count(1) || count x (id(width) || u16be(len) || key); width is suite_id_bytes for suites, 1 for spending",
        },
        "lists": list_cases(w),
        "envelopes": envelope_cases(w, {"agility"}),
        "choices": choice_cases(w),
        "valid": av + ar["valid"],
        "invalid": ai + ar["invalid"],
    }
    return base, agility


def judge(w, c):
    """kitlib's verdict on one valid or invalid case."""
    if "file" in c:
        doc = K.load_json(REPO / c["file"])
        doc["_path"] = c["file"]
    else:
        doc = copy.deepcopy(c["document"])
    if c["kind"] == "receiver":
        doc["_profile"] = pathlib.Path(c["profile"]).stem
        return verdict(w, "receiver", doc, K.unhex(c["address"]) if c.get("address") else None)
    return verdict(w, c["kind"], doc)


def evaluate(base, agility):
    """Run kitlib's rules and the schemas over every descriptor and case of both files."""
    w = World()
    res = {"kems": {}, "profiles": {}, "same_id": [], "numbers": [], "receivers": [], "addresses": [], "envelopes": [], "commitments": [],
           "lists": [], "choices": [], "valid": [], "invalid": []}
    for kid, d in sorted(w.kems.items(), key=lambda x: x[1]["_path"]):
        v = verdict(w, "kem", d)
        res["kems"][d["_path"]] = {"failed": v["failed"], "schema_errors": v["schema_errors"]}
    for n, p in sorted(w.profiles.items()):
        v = verdict(w, "profile", p)
        res["profiles"][p["_path"]] = {"failed": v["failed"], "schema_errors": v["schema_errors"]}
    for s in base["same_id"]:
        res["same_id"].append({"what": s["what"], "ok": "0x" + K.keccak256(K.canonical(K.loads(s["text"]))).hex() == s["id"]})
    for c in base["numbers"]:
        try:
            K.loads(c["text"])
            got = "accepts"
        except ValueError:
            got = "rejects"
        res["numbers"].append({"case": c["case"], "ok": got == c["reader"]})
    for r in base["receivers"]:
        rules = K.check_receiver(w.profiles["wallet"], w.kems, bytes.fromhex(r["meta"]), r["receiver"])
        res["receivers"].append({"case": r["case"], "failed": [x for ok, x, _ in rules if not ok],
                                 "schema_errors": K.schema_errors(r["receiver"]),
                                 "commitment_equals_vector": r["receiver"]["receiver"]["commitment"] == "0x" + (r["commitment_in_meta_address_vectors"] or "")})
    by_path = {p["_path"]: p for p in w.profiles.values()}
    for a in base["addresses"]:
        got = decode_result(by_path[a["profile"]]["profile"], K.unhex(a["bytes"]), w.kems)
        res["addresses"].append({"case": a["case"], "ok": got == a["result"]})
    for e in base["envelopes"] + agility["envelopes"]:
        data = K.unhex(e["data"]) if isinstance(e["data"], str) else {k: K.unhex(v) for k, v in e["data"].items()}
        try:
            got = {"fields": {k: len(v) for k, v in K.read_envelope(by_path[e["profile"]]["profile"], data, w.kems).items()}}
        except K.DecodeError as x:
            got = {"error": x.kind}
        res["envelopes"].append({"case": e["case"], "ok": got == e["result"]})
    for c in base["commitments"]:
        p = mod(w.profiles["wallet"]["profile"], lambda d: d["address"]["commitment"].update(hash=c["hash"]))
        res["commitments"].append({"case": c["case"], "ok": hx(K.commitment(p, K.unhex(c["bytes"]))) == c["commitment"]})
    for c in agility["lists"]:
        width = c["width"]
        known = {K.h2i(i): (k["bytes"], k.get("encoding")) for i, k in c["known"].items()} or None
        try:
            got = {"entries": [{"id": K.hexid(i, width), "key": hx(k)} for i, k in
                               K.decode_list_all(K.unhex(c["bytes"]), width, {K.h2i(x) for x in c["reserved"]}, known)]}
        except K.DecodeError as x:
            got = {"error": x.kind}
        res["lists"].append({"case": c["case"], "ok": got == c["result"]})
    for c in agility["choices"]:
        prof = {"agility": {"suites": [{"id": i, "role": r} for i, r in c["roles"].items()]}}
        got = K.choose_suite(prof, [(K.h2i(i), b"") for i in c["listed"]], {K.h2i(i) for i in c["implemented"]},
                             {K.h2i(i) for i in c["denied"]}, lambda i, k: f"0x{i:02x}" not in c["key_fails_input_checks"])
        res["choices"].append({"case": c["case"], "ok": (f"0x{got:02x}" if got is not None else None) == c["chosen"]})
    for group in ("valid", "invalid"):
        for src, cases in (("base", base[group]), ("agility", agility[group])):
            for c in cases:
                v = judge(w, c)
                ok = v["valid"] if group == "valid" else (not v["valid"] and c["rule"] in v["rules"])
                res[group].append({"file": src, "case": c["case"], "rule": c["rule"], "ok": ok, "rules": v["rules"], "failed": v["failed"],
                                   "schema_errors": v["schema_errors"], "exception": v["exception"]})
    ok = (all(not v["failed"] and not v["schema_errors"] for part in ("kems", "profiles") for v in res[part].values())
          and all(not r["failed"] and not r["schema_errors"] and r["commitment_equals_vector"] for r in res["receivers"])
          and all(x["ok"] for part in ("same_id", "numbers", "addresses", "envelopes", "commitments", "lists", "choices", "valid", "invalid")
                  for x in res[part]))
    return ok, res


def sha3(p):
    return hashlib.sha3_256(pathlib.Path(p).read_bytes()).hexdigest()


def text(vec):
    return json.dumps(vec, indent=1, ensure_ascii=False) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--record")
    args = ap.parse_args()
    base, agility = build()
    if args.write:
        BASE_FILE.write_text(text(base))
        AGILITY_FILE.write_text(text(agility))
        print(f"wrote {rel(BASE_FILE)}: {len(base['kems'])} KEMs, {len(base['profiles'])} profiles, {len(base['numbers'])} number cases, "
              f"{len(base['receivers'])} receivers, {len(base['addresses'])} addresses, {len(base['envelopes'])} envelopes, "
              f"{len(base['valid'])} valid and {len(base['invalid'])} invalid cases")
        print(f"wrote {rel(AGILITY_FILE)}: {len(agility['lists'])} lists, {len(agility['envelopes'])} envelopes, {len(agility['choices'])} choices, "
              f"{len(agility['valid'])} valid and {len(agility['invalid'])} invalid cases")
        return 0
    same = BASE_FILE.read_text() == text(base) and AGILITY_FILE.read_text() == text(agility)
    ok, res = evaluate(base, agility)
    cc = subprocess.run(["node", str(HERE / "crosscheck" / "crosscheck.mjs")], cwd=REPO, capture_output=True, text=True)
    try:
        cross = json.loads(cc.stdout)
    except json.JSONDecodeError:
        cross = {"ok": False, "stdout": cc.stdout[-2000:], "stderr": cc.stderr[-2000:]}
    py_schema_valid = sorted(f"{c['file']}: {c['case']}" for c in res["invalid"] if not c["schema_errors"])
    validators_agree = py_schema_valid == sorted(cross.get("invalid_schema_valid", [None]))
    all_ok = same and ok and cross.get("ok") is True and validators_agree
    bad = {part: [x["case"] for x in res[part] if not x.get("ok", True)] for part in
           ("same_id", "numbers", "addresses", "envelopes", "commitments", "lists", "choices", "valid", "invalid")}
    summary = {"vectors_json_are_current": same, "kitlib": ok, "crosscheck": cross.get("ok"),
               "jsonschema_and_ajv_agree_on_the_invalid_cases": validators_agree,
               "kems": len(base["kems"]), "profiles": len(base["profiles"]), "receivers": len(base["receivers"]),
               "numbers": len(base["numbers"]), "addresses": len(base["addresses"]), "envelopes": len(res["envelopes"]),
               "commitments": len(base["commitments"]), "lists": len(agility["lists"]), "choices": len(agility["choices"]),
               "valid_accepted": f"{sum(c['ok'] for c in res['valid'])} of {len(res['valid'])}",
               "invalid_rejected_under_their_rule": f"{sum(c['ok'] for c in res['invalid'])} of {len(res['invalid'])}",
               "not_ok": {k: v for k, v in bad.items() if v},
               **({"crosscheck_wrong": cross.get("wrong")} if cross.get("wrong") else {}),
               **({"schema_verdicts_differ": sorted(set(py_schema_valid) ^ set(cross.get("invalid_schema_valid", [])))} if not validators_agree else {})}
    print(json.dumps(summary, indent=1))
    if args.record:
        commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO, capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(["git", "status", "--porcelain", "--", "checklist/kitlib.py", "checklist/descriptors", "erc/assets/delivery-descriptor",
                                "erc/assets/agile-kem-suites"], cwd=REPO, capture_output=True, text=True).stdout.strip()
        pkg = json.loads((HERE / "crosscheck" / "package.json").read_text())
        rec = {
            "what": "the delivery descriptor draft's and the agility part's vectors and schemas: ids, reformatted copies, the number rule, receiver's parts, "
                    "addresses, envelopes, commitments, lists, the sender's choice, valid and invalid cases by rule; kitlib.py's rules and jsonschema, "
                    "and an independent JavaScript cross-check",
            "date": datetime.date.today().isoformat(),
            "commit": commit,
            "uncommitted_changes_in_checked_code": dirty.splitlines(),
            "command": "python3 " + " ".join(sys.argv),
            "machine": {"platform": platform.platform(), "python": platform.python_version(), "node": subprocess.run(["node", "--version"], capture_output=True, text=True).stdout.strip()},
            "inputs": {
                "descriptors": {rel(p): sha3(p) for p in sorted((REPO / "checklist" / "descriptors").rglob("*.json"))},
                "schemas": {rel(p): sha3(p) for p in sorted([*(HERE / "schema").glob("*.json"), K.AGILITY_SCHEMA])},
                "vectors": {rel(BASE_FILE): sha3(BASE_FILE), rel(AGILITY_FILE): sha3(AGILITY_FILE)},
                "meta_address_vectors": {rel(META_VECTORS): sha3(META_VECTORS)},
                "jsonschema": importlib.metadata.version("jsonschema"),
                "crosscheck_dependencies": pkg.get("dependencies"),
            },
            "pass": all_ok,
            "summary": summary,
            "ids": {"kems": {v["file"]: v["id"] for v in base["kems"]}, "profiles": {v["file"]: v["id"] for v in base["profiles"]}},
            "kitlib": res,
            "crosscheck": cross,
        }
        pathlib.Path(args.record).write_text(json.dumps(rec, indent=1) + "\n")
        print(f"record: {args.record}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
