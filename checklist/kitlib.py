"""Shared code of the checklist kit: keccak256, descriptor ids, reading descriptors, the descriptors'
rules, and the encoding and decoding of addresses and envelopes by a profile.

The descriptors follow the delivery descriptor draft (erc/erc-delivery-descriptor.md), whose JSON
schemas are in erc/assets/delivery-descriptor/schema/, and its extension the agility part, which the
agile KEM suites draft (erc/erc-agile-kem-suites.md) defines, with its schema in
erc/assets/agile-kem-suites/agility.schema.json.

A KEM descriptor (descriptors/kems/*.json, "kem/v1") has the identified part `kem`: the KEM's name,
specification, kind, level, sizes, seeded inputs, input checks, and for a hybrid its components,
combiner and layout. Its id is keccak256 of the RFC 8785 canonical encoding of `kem`. `claims` and
`notes` annotate it outside the id, so a new proof does not change the id.

A delivery profile (descriptors/profiles/*.json, "delivery-profile/v1") has the identified part
`profile`, holding what every sender of one protocol needs: the notification in parts (each a
channel kind, where it is and the fields it carries), the envelope's fields (each with its part,
length, KEM component, pointer, and for the field that takes the rest its minimum), the
derivations, the note encryption if any, the one-time address with its spending schemes, the match
rule, and one delivery choice: one KEM (`kem`, with the address forms, their commitment and an
option bit), a pairwise channel with no KEM per payment (`channel`), or an extension member (the
agility part, `agility`: suite ids bound to KEM descriptor ids, roles, the binding and the rules).
`implementations`, `claims` and `notes` sit outside the id. A receiver's part ("receiver/v1") gives
one receiver's keys under a profile with `kem` or an extension, in its order, and the commitment
its address carries.

`RULES` names each rule of the base draft (A1 to A11) and of the agility part (B1 to B6) with one
line; the vectors in erc/assets/delivery-descriptor/ and erc/assets/agile-kem-suites/ name the rule
each case tests by these names.

`loads` reads a descriptor's text (rule A1). `check_kem`, `check_profile` and `check_receiver` are
the validity rules. `checklist_rules` adds the rules of the checklist's steps 4, 8, 10 and 11, which
the kit applies to the profiles of its adapters. `encode_form`, `decode_form` and `decode_address`
turn an address's named values into bytes and back; `decode_list` is the list encoding;
`read_envelope` splits an envelope into the profile's fields.

Standard library only, except `schema_errors`, which needs the jsonschema package.
"""
import hashlib, json, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent
REPO = ROOT.parent


# ------------------------------------------------------------------------------------ keccak256
_RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
       0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
       0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
       0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
       0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
       0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
_ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]
_M = (1 << 64) - 1


def _rol(x, n):
    return ((x << n) | (x >> (64 - n))) & _M if n else x


def _f(a):
    for rc in _RC:
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ _rol(c[(x + 1) % 5], 1) for x in range(5)]
        a = [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                b[y][(2 * x + 3 * y) % 5] = _rol(a[x][y], _ROT[x][y])
        a = [[b[x][y] ^ (~b[(x + 1) % 5][y] & b[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]
        a[0][0] ^= rc
    return a


def keccak256(data: bytes) -> bytes:
    """Keccak-256 as Ethereum uses it (padding 0x01, not SHA3's 0x06)."""
    rate = 136
    m = bytearray(data) + b"\x01"
    m += b"\x00" * (-len(m) % rate)
    m[-1] |= 0x80
    a = [[0] * 5 for _ in range(5)]
    for off in range(0, len(m), rate):
        for i in range(rate // 8):
            a[i % 5][i // 5] ^= int.from_bytes(m[off + 8 * i: off + 8 * i + 8], "little")
        a = _f(a)
    return b"".join(a[i % 5][i // 5].to_bytes(8, "little") for i in range(4))


assert keccak256(b"").hex() == "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"

# ------------------------------------------------------------------------------------ rules

RULES = {
    "A1": "Section 1's reading rules: an integer is written without a fraction or an exponent, without a sign, and is below 2^53; the text is I-JSON and its member names are ASCII",
    "A2": "one delivery choice (kem, channel or an extension member), and no member that neither the base nor an extension defines",
    "A3": "the notification is a non-empty list of parts with distinct names and known channel kinds",
    "A4": "the envelope's fields: parts, the KEM ciphertext, the rest of each part, pointers, min and allow_empty",
    "A5": "address forms: leading values, prefix-free, one form per leading value, encodings, the list encoding and its rejections",
    "A6": "the channel delivery choice",
    "A7": "an option is a bit within its entry",
    "A9": "the commitment's hash, and a receiver's part carries a commitment if and only if the profile's address has one",
    "A10": "claims on a profile, and the suites a claim covers",
    "A11": "a spending scheme states its construction and its key's length and encoding",
    "B1": "the experimental range: two ids suite_id_bytes long, first at most last, no reserved id in it",
    "B2": "the suite list: ids suite_id_bytes wide, no empty list, no duplicate or reserved id, unknown ids kept",
    "B3": "a sender takes the first suite in the receiver's order that is active, implemented, not denied, with a key that passes",
    "B4": "exactly one default suite, and no more default and backup suites than max_active_suites",
    "B5": "mandatory suites are listed suites",
    "B6": "a receiver's part: unlisted suite ids allowed, reserved ids invalid, each key of a profile suite of its KEM's length",
    "kem": "a KEM descriptor's rules, and a profile's KEM and its key",
    "claims": "a claim's status, property and source, and for proved-here its files",
    "agility": "the agility part's rules that the base draft's Section 4 had: suite ids, roles, KEMs, binding, unknown suites, the list",
    "receiver": "a receiver's part names the profile and gives the address's keys, in its order",
}

# The rule each label of check_kem, check_profile, key_source_checks and check_receiver belongs to,
# by the label's start ("-" for a label that is not a rule).
LABEL_RULES = [
    ("format ", "format"),
    ("every member is one the base draft or an extension defines", "A2"), ("one delivery choice", "A2"),
    ("an address under kem or an extension", "A2"), ("every member of the receiver's part", "A2"), ("a kem_pk only under kem", "A2"),
    ("the notification is a non-empty list of parts", "A3"), ("a known notification channel", "A3"), ("notification part names", "A3"),
    ("envelope field names distinct", "A4"), ("every envelope field's length", "A4"), ("a part on every envelope field", "A4"),
    ("only a part's last envelope field", "A4"), ("min and allow_empty only", "A4"), ("a pointer has", "A4"),
    ("a component only on", "A4"), ("the ciphertext is one kem_ct field", "A4"), ("no ciphertext field under channel", "A4"),
    ("no suite id without the agility part", "A4"),
    ("address forms named and distinct", "A5"), ("field names distinct within each address form", "A5"), ("with more than one form", "A5"),
    ("the forms' leading values", "A5"), ("an encoding only on", "A5"), ("every list field has an id width", "A5"),
    ("a spending list with", "A5"), ("the address decodes under the profile", "A5"),
    ("a channel profile has no address", "A6"), ("the key source", "A6"), ("the channel", "A6"), ("a receiver's part only under", "A6"),
    ("an option's bit", "A7"),
    ("a commitment hash", "A9"), ("the commitment is over named forms", "A9"), ("a commitment field", "A9"),
    ("the receiver's part carries a commitment", "A9"), ("the commitment is the", "A9"),
    ("every spending scheme states", "A11"), ("no spending scheme uses a reserved id", "A11"), ("the receiver's spending keys", "A11"),
    ("the experimental range", "B1"), ("one default suite", "B4"), ("no more active suites than", "B4"), ("mandatory suites", "B5"),
    ("the receiver's suite ids", "B6"), ("the receiver lists no reserved suite id", "B6"),
    ("the suite id is the envelope's first", "agility"), ("suite ids", "agility"), ("reserved ids are", "agility"),
    ("no suite uses a reserved id", "agility"), ("every suite", "agility"), ("the suite id's binding", "agility"),
    ("what a receiver does with an unknown suite", "agility"), ("an address form carries the suite list", "agility"),
    ("the KEM is a known descriptor", "kem"), ("an address form carries kem_pk", "kem"), ("the receiver's kem_pk has", "kem"),
    ("the address fits form", "-"),
    ("the receiver's part names", "receiver"), ("the address lists", "receiver"), ("the receiver's kem_pk is", "receiver"),
    ("the spending key", "receiver"), ("the receiver's fields", "receiver"),
]
_SUITE_LABEL = re.compile(r"^suite (0x[0-9a-f]+)(?: \(.*\))?:? ")
_CLAIM_LABEL = re.compile(r"^claim .*: (a status, a source|the suites it covers)")


def rule_of(label):
    """The rule a check's label belongs to: a key of RULES, "format", or "-"."""
    if m := _CLAIM_LABEL.match(label):
        return "claims" if m.group(1).startswith("a status") else "A10"
    if _SUITE_LABEL.match(label):
        return "B6" if label.endswith("the key has the descriptor's length") else "agility"
    for start, rule in LABEL_RULES:
        if label.startswith(start):
            return rule
    return "kem"

# ------------------------------------------------------------------------------------ reading (A1)

MAX_INT = 1 << 53


class NumberRule(ValueError):
    """A number that breaks the draft's number rule (A1)."""


def _int(s):
    if s.startswith("-"):
        raise NumberRule(f"an integer with a sign: {s}")
    v = int(s)
    if v >= MAX_INT:
        raise NumberRule(f"an integer of 2^53 or more: {s}")
    return v


def _float(s):
    raise NumberRule(f"a number with a fraction or an exponent: {s}")


def _constant(s):
    raise NumberRule(f"not a JSON number: {s}")


def _members(pairs):
    names = [k for k, _ in pairs]
    if len(set(names)) != len(names):
        raise ValueError(f"a member name twice in one object: {sorted({k for k in names if names.count(k) > 1})}")
    return dict(pairs)


def section1_errors(x, path="(root)"):
    """What Section 1 asks of every value in a descriptor that a schema does not state for every
    member: member names are ASCII, and no string holds a lone surrogate, which I-JSON (RFC 7493,
    Section 2.1) excludes. Python's json reads an escaped lone surrogate such as \\ud800 into a
    string that UTF-8 cannot encode; an escaped pair is read as one character."""
    out = []
    if isinstance(x, str):
        if any(0xD800 <= ord(c) < 0xE000 for c in x):
            out.append(f"{path}: a string with a lone surrogate (I-JSON)")
    elif isinstance(x, dict):
        for k, v in x.items():
            if not k.isascii():  # a lone surrogate in a name is outside ASCII too
                out.append(f"{path}: member name {k!r} is not ASCII")
            out += section1_errors(v, f"{path}/{k}")
    elif isinstance(x, list):
        for i, v in enumerate(x):
            out += section1_errors(v, f"{path}/{i}")
    return out


def loads(text):
    """A descriptor from its text, under Section 1's reading rules (A1): an integer has no fraction,
    no exponent and no sign and is below 2^53, and no other number is accepted; a member name twice
    in one object, a member name outside ASCII and an escaped lone surrogate are refused too (the
    draft asks for I-JSON, and RFC 8785 takes I-JSON input)."""
    doc = json.loads(text, parse_int=_int, parse_float=_float, parse_constant=_constant, object_pairs_hook=_members)
    errs = section1_errors(doc)
    if errs:
        raise ValueError(errs[0])
    return doc


def load_json(path):
    return loads(pathlib.Path(path).read_text())


def is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


# ------------------------------------------------------------------------------------ descriptors


def canonical(obj) -> bytes:
    """RFC 8785 for these documents: sorted keys, no whitespace, no floats."""
    def walk(x):
        if isinstance(x, float):
            raise ValueError("descriptors hold no floats")
        if isinstance(x, dict):
            if not all(isinstance(k, str) and k.isascii() for k in x):
                raise ValueError("descriptor keys are ASCII strings")
            for v in x.values():
                walk(v)
        if isinstance(x, list):
            for v in x:
                walk(v)
    walk(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def kem_id(desc) -> str:
    return "0x" + keccak256(canonical(desc["kem"])).hex()


def profile_id(doc) -> str:
    return "0x" + keccak256(canonical(doc["profile"])).hex()


def load_kems(*dirs):
    """{id: descriptor} for every file in descriptors/kems (or in `dirs`), each with its path."""
    out = {}
    for dr in dirs or (ROOT / "descriptors" / "kems",):
        for p in sorted(pathlib.Path(dr).glob("*.json")):
            d = load_json(p)
            d["_path"] = str(p.resolve().relative_to(REPO))
            out[kem_id(d)] = d
    return out


def load_profile(name, dr=None):
    p = pathlib.Path(dr or ROOT / "descriptors" / "profiles") / f"{name}.json"
    d = load_json(p)
    d["_path"] = str(p.resolve().relative_to(REPO))
    return d


def load_profiles(dr=None):
    dr = pathlib.Path(dr or ROOT / "descriptors" / "profiles")
    return {p.stem: load_profile(p.stem, dr) for p in sorted(dr.glob("*.json"))}


_KEMS = {}


def default_kems():
    """The kit's KEM descriptors, loaded once."""
    if not _KEMS:
        _KEMS.update(load_kems())
    return _KEMS


def h2i(x):
    return int(x, 16) if isinstance(x, str) else x


def hexid(i, width=1):
    return f"0x{i:0{2 * width}x}"


def unhex(x: str) -> bytes:
    return bytes.fromhex(x[2:] if x.startswith("0x") else x)


# ------------------------------------------------------------------------------------ schemas

SCHEMA_DIR = REPO / "erc" / "assets" / "delivery-descriptor" / "schema"
AGILITY_SCHEMA = REPO / "erc" / "assets" / "agile-kem-suites" / "agility.schema.json"
SCHEMAS = {"kem/v1": "kem.schema.json", "delivery-profile/v1": "delivery-profile.schema.json", "receiver/v1": "receiver.schema.json"}
_VALIDATORS = {}


def _validator(key):
    import jsonschema  # noqa: PLC0415
    if key not in _VALIDATORS:
        if key.startswith("agility:"):
            s = json.loads(AGILITY_SCHEMA.read_text())
            schema = {"$schema": s["$schema"], "$defs": s["$defs"], "$ref": f"#/$defs/{key[len('agility:'):]}"}
        else:
            schema = json.loads((SCHEMA_DIR / key).read_text())
        _VALIDATORS[key] = jsonschema.Draft202012Validator(schema, format_checker=jsonschema.FormatChecker())
    return _VALIDATORS[key]


def _errors(key, value, prefix=""):
    return [f"{'/'.join([prefix] * bool(prefix) + list(map(str, e.absolute_path))) or '(root)'}: {e.message[:200]}"
            for e in _validator(key).iter_errors(value)]


def schema_errors(doc):
    """The JSON Schema (draft 2020-12) errors of a descriptor, by its `descriptor` member: the
    delivery descriptor draft's schema, and for a profile's `agility` member or a receiver's
    `suites` the agility part's definitions."""
    name = SCHEMAS.get(doc.get("descriptor"))
    if name is None:
        return [f"unknown descriptor format {doc.get('descriptor')!r}"]
    clean = {k: v for k, v in doc.items() if not k.startswith("_")}
    errs = section1_errors(clean) + _errors(name, clean)
    p = clean.get("profile")
    if name == SCHEMAS["delivery-profile/v1"] and isinstance(p, dict) and "agility" in p:
        errs += _errors("agility:agility", p["agility"], "profile/agility")
    rec = clean.get("receiver")
    if name == SCHEMAS["receiver/v1"] and isinstance(rec, dict) and "suites" in rec:
        errs += _errors("agility:suites", rec["suites"], "receiver/suites")
    return errs


# ------------------------------------------------------------------------------------ KEM descriptors

STATUSES = ("proved-here", "cited", "assumed", "open")
ROLES = ("default", "backup", "retired")
ACTIVE = ("default", "backup")
CHANNELS = ("ledger-log", "protocol-event", "data-availability", "off-ledger", "transaction-calldata")
HASHES = ("SHA3-256", "SHA-256", "keccak256")
ENCODINGS = {"sec1-compressed-secp256k1": 33}
KEM_FIELDS = ("name", "specification", "kind", "post_quantum", "level", "sizes")


def digest(name, data: bytes) -> bytes:
    """One of the commitment's hashes (A9)."""
    if name == "keccak256":
        return keccak256(data)
    return hashlib.new({"SHA3-256": "sha3_256", "SHA-256": "sha256"}[name], data).digest()


def claim_checks(d, suite_ids=None):
    """The claims' rule (outside the id): a status, a property, a source, and for proved-here the
    files. On a profile (`suite_ids` given), the suites a claim covers are suites of the profile."""
    r = []
    for c in d.get("claims", []):
        ok = c.get("status") in STATUSES and bool(c.get("property")) and bool(c.get("source"))
        if c.get("status") == "proved-here":
            ok = ok and bool(c.get("where")) and all((REPO / w.split("#")[0]).exists() for w in c["where"])
        r.append((ok, f"claim {c.get('property')}: a status, a source, and for proved-here the files", c.get("status")))
        if suite_ids is not None and "suites" in c:
            r.append((bool(c["suites"]) and all(s in suite_ids for s in c["suites"]),
                      f"claim {c.get('property')}: the suites it covers are suites of the profile", c["suites"]))
    return r


def check_kem(kid, d, kems):
    """The draft's validity rules for one KEM descriptor: a list of (ok, what, detail)."""
    k = d["kem"]
    r = [(d.get("descriptor") == "kem/v1", "format kem/v1", d.get("descriptor")),
         (all(f in k for f in KEM_FIELDS), "has " + ", ".join(KEM_FIELDS), [f for f in KEM_FIELDS if f not in k]),
         (all(is_int(k["sizes"].get(x)) and k["sizes"][x] > 0 for x in ("pk", "sk", "ct", "ss")), "sizes pk, sk, ct, ss", k.get("sizes")),
         (k["kind"] in ("primitive", "hybrid"), "kind is primitive or hybrid", k["kind"]),
         ((k["level"] is None) == (not k["post_quantum"]), "a level if and only if post-quantum", k["level"])]
    if k["kind"] == "hybrid":
        comps = k.get("components", [])
        known = all(c.get("id") in kems for c in comps)
        r.append((len(comps) >= 2 and known, "components are known descriptors, by id", [c.get("name") for c in comps]))
        r.append((bool(k.get("combiner")), "a combiner", None))
        if known:
            pq = [kems[c["id"]]["kem"] for c in comps if kems[c["id"]]["kem"]["post_quantum"]]
            r.append((k["post_quantum"] == bool(pq), "post-quantum if and only if a component is", None))
            want = min(x["level"] for x in pq) if pq else None
            r.append((k["level"] == want, "level is the lowest of the post-quantum components'", f"{k['level']} vs {want}"))
            r.append((all(c["name"] == kems[c["id"]]["kem"]["name"] for c in comps), "component names match their descriptors", None))
            for part in ("pk", "ct"):
                if k.get("layout", {}).get(part) == "concatenation":
                    total = sum(kems[c["id"]]["kem"]["sizes"][part] for c in comps)
                    r.append((k["sizes"][part] == total, f"{part} is the components' {part}s concatenated", f"{k['sizes'][part]} vs {total}"))
    else:
        r.append(("components" not in k and "combiner" not in k, "a primitive has no components or combiner", None))
    return r + claim_checks(d)


def claim(d, prop):
    return next((c for c in d.get("claims", []) if c.get("property") == prop), None)


# ------------------------------------------------------------------------------------ profiles

BASE_MEMBERS = ("name", "specification", "notification", "envelope", "derivation", "note_encryption",
                "one_time_address", "match", "address", "kem", "channel")
EXTENSIONS = ("agility",)          # the members an extension defines: the agile KEM suites draft's agility part
CHOICES = ("kem", "channel") + EXTENSIONS
REQUIREMENTS = ("same_inputs", "secrecy", "independence", "consent", "recovery")
PART_NAME = re.compile(r"[a-z][a-z0-9-]*")
ID = re.compile(r"0x[0-9a-f]{64}")


def suite_kem(prof, s, kems):
    """The KEM descriptor (its `kem` part) of the key a receiver lists for suite `s`: the suite's
    KEM, or the component named by `listed_component` when the list carries one component's key;
    None when the listed component is not one of the KEM's components or not a known descriptor."""
    k = kems[s["kem"]]["kem"]
    if s.get("listed_component"):
        c = next((c for c in k.get("components", []) if c.get("name") == s["listed_component"]), None)
        return kems[c["id"]]["kem"] if c is not None and c.get("id") in kems else None
    return k


def listed_kem(prof, kems):
    """For a profile with one KEM: that KEM's `kem` part."""
    return kems[prof["kem"]]["kem"]


def parts(prof):
    """The names of the notification's parts, in order."""
    n = prof.get("notification")
    return [x.get("part") for x in n if isinstance(x, dict)] if isinstance(n, list) else []


def part_of(prof, f):
    """The part that carries an envelope field: its `part`, or the notification's one part."""
    ps = parts(prof)
    return f.get("part") if len(ps) > 1 else (ps[0] if ps else None)


def leading_value(prof, fields):
    """The fixed bytes a form starts with: its first field's value, or the commitment's value when
    the first field is the commitment; None if it starts with neither."""
    if not fields:
        return None
    f = fields[0]
    if "value" in f:
        return unhex(f["value"])
    com = prof.get("address", {}).get("commitment")
    if f.get("name") == "commitment" and com and "value" in com:
        return unhex(com["value"])
    return None


def _ciphertext_ok(ct_fields, ct_kems):
    """A4: the KEM ciphertext is one kem_ct field without a component, or, for KEMs that are all
    hybrids whose ct is the components' concatenation, one field per component in their order."""
    if len(ct_fields) == 1 and ct_fields[0].get("name") == "kem_ct" and "component" not in ct_fields[0]:
        return True
    if not ct_fields or not ct_kems or any("component" not in f for f in ct_fields):
        return False
    return all(k.get("kind") == "hybrid" and k.get("layout", {}).get("ct") == "concatenation"
               and [c.get("name") for c in k.get("components", [])] == [f["component"] for f in ct_fields] for k in ct_kems)


def _scheme_ok(v):
    key = v.get("key") if isinstance(v, dict) else None
    return (isinstance(v, dict) and isinstance(v.get("construction"), str) and bool(v["construction"]) and isinstance(key, dict)
            and is_int(key.get("bytes")) and key["bytes"] >= 1
            and (key.get("encoding") is None or ENCODINGS.get(key["encoding"]) == key["bytes"]))


def _option_ok(o):
    return isinstance(o, dict) and is_int(o.get("bit")) and is_int(o.get("bytes")) and o["bytes"] >= 1 and 0 <= o["bit"] < 8 * o["bytes"]


def check_profile(doc, kems):
    """The draft's validity rules for a delivery profile: (ok, what, detail)."""
    p = doc.get("profile", {})
    unknown = sorted(set(p) - set(BASE_MEMBERS) - set(EXTENSIONS))
    choice = [m for m in CHOICES if m in p]
    r = [(doc.get("descriptor") == "delivery-profile/v1", "format delivery-profile/v1", doc.get("descriptor")),
         (not unknown, "every member is one the base draft or an extension defines", unknown),
         (len(choice) == 1, "one delivery choice: kem, channel or an extension member", choice)]

    # A3: the notification in parts
    n = p.get("notification")
    plist = [x for x in n if isinstance(x, dict)] if isinstance(n, list) else []
    pnames = parts(p)
    r += [(isinstance(n, list) and len(n) >= 1 and len(plist) == len(n), "the notification is a non-empty list of parts", type(n).__name__),
          (bool(plist) and all(x.get("channel") in CHANNELS for x in plist), "a known notification channel", [x.get("channel") for x in plist]),
          (len(set(pnames)) == len(pnames) and all(isinstance(x, str) and PART_NAME.fullmatch(x) for x in pnames),
           "notification part names distinct, of lowercase letters, digits and hyphens", pnames)]

    # A4: the envelope
    fields = p.get("envelope", {}).get("fields", [])
    names = [f.get("name") for f in fields]
    byname = {f.get("name"): f for f in fields}
    multi = len(pnames) > 1
    r.append((len(set(names)) == len(names), "envelope field names distinct", names))
    r.append((all((is_int(f.get("bytes")) and f["bytes"] >= 1) or f.get("bytes") in ("ct", "rest") for f in fields),
              "every envelope field's length is a positive integer, ct or rest", [f.get("bytes") for f in fields]))
    r.append((all(("part" in f) == multi and (not multi or f["part"] in pnames) for f in fields),
              "a part on every envelope field if and only if the notification has more than one, naming one of its parts",
              [f.get("part") for f in fields]))
    bad_rest = []
    for pn in dict.fromkeys(part_of(p, f) for f in fields):
        fs = [f for f in fields if part_of(p, f) == pn]
        rests = [i for i, f in enumerate(fs) if f.get("bytes") == "rest"]
        if len(rests) > 1 or (rests and rests[0] != len(fs) - 1):
            bad_rest.append(pn)
    r.append((not bad_rest, "only a part's last envelope field takes the rest", bad_rest))
    r.append((all(f.get("bytes") == "rest" and (is_int(f.get("min", 1)) and f.get("min", 1) >= 1) and isinstance(f.get("allow_empty", False), bool)
                  for f in fields if "min" in f or "allow_empty" in f),
              "min and allow_empty only on a field that takes the rest", [f.get("name") for f in fields if "min" in f or "allow_empty" in f]))
    r.append((all(is_int(f.get("bytes")) and f["points_to"] in byname and multi and part_of(p, byname[f["points_to"]]) != part_of(p, f)
                  for f in fields if "points_to" in f),
              "a pointer has an integer length and locates a field of another part", [f.get("name") for f in fields if "points_to" in f]))
    r.append((all(f.get("bytes") == "ct" for f in fields if "component" in f), "a component only on a ciphertext field", None))
    ct_fields = [f for f in fields if f.get("bytes") == "ct"]
    if "channel" in p:
        r.append((not ct_fields, "no ciphertext field under channel", [f.get("name") for f in ct_fields]))
    else:
        if "agility" in p:
            ct_kems = [kems[s["kem"]]["kem"] if "listed_component" not in s else suite_kem(p, s, kems)
                       for s in p["agility"].get("suites", []) if s.get("kem") in kems]
            ct_kems = [k for k in ct_kems if k is not None]
        else:
            ct_kems = [kems[p["kem"]]["kem"]] if p.get("kem") in kems else []
        r.append((_ciphertext_ok(ct_fields, ct_kems),
                  "the ciphertext is one kem_ct field, or one field per component of a concatenated hybrid, in its order",
                  [(f.get("name"), f.get("component")) for f in ct_fields]))
    if "agility" not in p:
        r.append(("suite_id" not in names, "no suite id without the agility part", None))

    # A11: spending schemes
    ota = p.get("one_time_address", {})
    schemes = ota.get("spending_schemes", {})
    r.append((all(_scheme_ok(v) for v in schemes.values()), "every spending scheme states its construction and its key's length and encoding",
              [k for k, v in schemes.items() if not _scheme_ok(v)]))
    r.append((not set(schemes) & set(ota.get("reserved_spending_schemes", [])), "no spending scheme uses a reserved id", None))

    # A5, A7, A9: the address
    a = p.get("address")
    if "channel" in p:
        r.append((a is None, "a channel profile has no address", None))
    else:
        r.append((isinstance(a, dict), "an address under kem or an extension", None))
    a = a if isinstance(a, dict) else {}
    forms_l = a.get("forms", [])
    forms = {f["name"]: f.get("fields", []) for f in forms_l if "name" in f}
    allf = [f for fs in forms.values() for f in fs]
    com = a.get("commitment")
    if a:
        r.append((len(forms) == len(forms_l) and bool(forms), "address forms named and distinct", list(forms)))
        r.append((all(len({f.get("name") for f in fs}) == len(fs) for fs in forms.values()), "field names distinct within each address form", None))
        if len(forms) > 1:
            leads = {nm: leading_value(p, fs) for nm, fs in forms.items()}
            r.append((all(v is not None for v in leads.values()), "with more than one form, every form starts with a value or the commitment",
                      [nm for nm, v in leads.items() if v is None]))
            vs = [v for v in leads.values() if v is not None]
            r.append((all(i == j or not vs[j].startswith(vs[i]) for i in range(len(vs)) for j in range(len(vs))),
                      "the forms' leading values are prefix-free", {nm: v.hex() if v is not None else None for nm, v in leads.items()}))
        r.append((all("bytes" in f and ENCODINGS.get(f["encoding"]) == f["bytes"] for f in allf if "encoding" in f),
                  "an encoding only on a bytes field of the encoding's length", [f.get("name") for f in allf if "encoding" in f]))
        lists = [f.get("name") for f in allf if f.get("list")]
        r.append((all(x == "spending" or (x == "suites" and "agility" in p) for x in lists),
                  "every list field has an id width: suites under the agility part, or spending", lists))
        if "spending" in lists:
            r.append(("spending_schemes" in ota, "a spending list with the profile's spending schemes", None))
        if com:
            r.append((com.get("hash") in HASHES, "a commitment hash the kit computes", com.get("hash")))
            r.append((all(o in forms for o in com.get("over", [])) and bool(com.get("over")), "the commitment is over named forms", com.get("over")))
            clen = 1 + com.get("take", 0)
            r.append((all(f.get("bytes") == clen for f in allf if f.get("name") == "commitment"), f"a commitment field is {clen} bytes", None))
        else:
            r.append((not any(f.get("name") == "commitment" for f in allf), "a commitment field only with the address's commitment", None))
        if "option" in a:
            r.append((_option_ok(a["option"]), "an option's bit is within its bytes", a["option"]))

    # the KEM
    if "kem" in p:
        r.append((p["kem"] in kems, "the KEM is a known descriptor, by id", p["kem"]))
        if p["kem"] in kems:
            want = kems[p["kem"]]["kem"]["sizes"]["pk"]
            keyf = [f for f in allf if f.get("name") == "kem_pk"]
            r.append((bool(keyf) and all(f.get("bytes") == want for f in keyf), "an address form carries kem_pk, of the KEM's pk length", want))

    # A6: the channel
    if "channel" in p:
        ch = p["channel"] if isinstance(p["channel"], dict) else {}
        ks = ch.get("key_source")
        ks = ks if isinstance(ks, dict) else {}
        r.append((("profiles" in ks) != ("text" in ks), "the key source names profiles or states a text", sorted(ks)))
        if "profiles" in ks:
            pr = ks["profiles"]
            r.append((isinstance(pr, list) and bool(pr) and len(set(pr)) == len(pr) and all(isinstance(x, str) and ID.fullmatch(x) for x in pr)
                      and bool(ks.get("derivation")), "the key source's profiles are distinct ids, with the channel key's derivation", pr))
        r.append((is_int(ch.get("first_counter")) and ch["first_counter"] >= 0 and is_int(ch.get("window")) and ch["window"] >= 1,
                  "the channel's first counter and window are integers, the window at least 1", [ch.get("first_counter"), ch.get("window")]))
        req = ch.get("requirements") if isinstance(ch.get("requirements"), dict) else {}
        r.append((all(isinstance(req.get(x), str) and req[x] for x in REQUIREMENTS), "the channel states how it meets the five requirements",
                  [x for x in REQUIREMENTS if not req.get(x)]))
        r.append((bool(ch.get("payment_secret")) and bool(ch.get("counter_rule")), "the channel states its payment secret and counter rule", None))
        if "consent_option" in ch:
            r.append((_option_ok(ch["consent_option"]), "an option's bit is within its bytes", ch["consent_option"]))

    # B: the agility part
    ids = []
    if "agility" in p:
        ag = p["agility"]
        suites = ag.get("suites", [])
        ids = [s.get("id") for s in suites]
        width = ag.get("suite_id_bytes", 1)
        reserved = ag.get("reserved_ids", [])
        r += [(bool(fields[:1]) and fields[0].get("name") == "suite_id" and fields[0].get("bytes") == width,
               "the suite id is the envelope's first field, suite_id_bytes long", None),
              (len(set(ids)) == len(ids) and bool(ids), "suite ids present and distinct", ids),
              (all(isinstance(i, str) and len(i) == 2 + 2 * width for i in ids), "suite ids are suite_id_bytes long", ids),
              (all(isinstance(i, str) and len(i) == 2 + 2 * width for i in reserved), "reserved ids are suite_id_bytes long", reserved),
              (not set(ids) & set(reserved), "no suite uses a reserved id", None),
              (all(s.get("role") in ROLES for s in suites), "every suite has a role", None),
              (all(s.get("kem") in kems for s in suites), "every suite names a known KEM descriptor by id",
               [s.get("id") for s in suites if s.get("kem") not in kems]),
              (set(ag.get("mandatory_suites", [])) <= set(ids), "mandatory suites are listed suites", ag.get("mandatory_suites")),
              (bool(ag.get("binding", {}).get("construction")) and bool(ag.get("binding", {}).get("where")), "the suite id's binding is stated", None),
              (bool(ag.get("unknown_suite")), "what a receiver does with an unknown suite", None),
              (any(f.get("name") == "suites" and f.get("list") for f in allf), "an address form carries the suite list", None)]
        ex = ag.get("experimental_ids")
        if ex is not None:
            ok = (isinstance(ex, dict) and all(isinstance(ex.get(x), str) and len(ex[x]) == 2 + 2 * width for x in ("first", "last"))
                  and h2i(ex["first"]) <= h2i(ex["last"]) and not any(h2i(ex["first"]) <= h2i(x) <= h2i(ex["last"]) for x in reserved))
            r.append((ok, "the experimental range is two ids suite_id_bytes long, first at most last, with no reserved id in it", ex))
        active = [s for s in suites if s.get("role") in ACTIVE]
        mx = ag.get("max_active_suites")
        r.append((sum(s.get("role") == "default" for s in suites) == 1, "one default suite", [s.get("id") for s in suites if s.get("role") == "default"]))
        r.append((is_int(mx) and len(active) <= mx, "no more active suites than max_active_suites", {"active": len(active), "max_active_suites": mx}))
        for s in suites:
            if s.get("kem") not in kems:
                continue
            k = kems[s["kem"]]["kem"]
            r.append((s.get("name") == k["name"], f"suite {s['id']} names its KEM as the descriptor does", s.get("name")))
            comps = [c["name"] for c in k.get("components", [])]
            if s.get("listed_component"):
                r.append((s["listed_component"] in comps, f"suite {s['id']}: the listed component is a component", s["listed_component"]))
            for cname, field in s.get("address_components", {}).items():
                c = next((c for c in k.get("components", []) if c["name"] == cname), None)
                want = kems[c["id"]]["kem"]["sizes"]["pk"] if c and c["id"] in kems else None
                have = [f.get("bytes") for f in allf if f.get("name") == field]
                r.append((c is not None and bool(have) and all(b == want for b in have),
                          f"suite {s['id']}: {cname}'s key is the address field {field}, of its pk length", have))

    # A10: claims
    return r + claim_checks(doc, ids)


def key_source_checks(doc, profiles):
    """For a channel profile: the profiles its key source names are profiles the reader has, by id,
    each with kem or an extension. `profiles` is {name: document}."""
    ks = doc.get("profile", {}).get("channel", {}).get("key_source", {})
    if "profiles" not in ks:
        return []
    by_id = {profile_id(d): d for d in profiles.values()}
    missing = [x for x in ks["profiles"] if x not in by_id]
    chan = [x for x in ks["profiles"] if x in by_id and "channel" in by_id[x]["profile"]]
    return [(not missing, "the key source's profiles are known profiles", missing),
            (not chan, "the key source's profiles deliver with a KEM", chan)]


def checklist_rules(doc, kems):
    """The checklist's rules for a profile with the agility part (steps 4, 8, 10 and 11)."""
    p = doc["profile"]
    a = p.get("agility")
    if a is None:
        return [(False, "the agility part is present (step 4)", None)]
    suites = a.get("suites", [])
    active = [s for s in suites if s.get("role") in ACTIVE]
    impls = {i.get("suite"): i for i in doc.get("implementations", [])}
    mx = a.get("max_active_suites")
    r = [(sum(s.get("role") == "default" for s in suites) == 1, "one default suite (step 10)", None),
         (is_int(mx) and len(active) <= mx, "no more active suites than max_active_suites (step 10)", {"active": len(active), "max_active_suites": mx}),
         (is_int(mx) and mx <= 2, "max_active_suites is at most two (step 10)", mx),
         (p["envelope"]["fields"][0]["name"] == "suite_id", "the suite id is the envelope's first byte (step 4)", None)]
    dflt = next((s for s in suites if s.get("role") == "default"), None)
    if dflt and dflt.get("kem") in kems:
        k = kems[dflt["kem"]]["kem"]
        r.append((k["kind"] == "hybrid" and k["post_quantum"], "the default suite is a post-quantum hybrid (step 8)", k["name"]))
    for s in active:
        if s.get("kem") in kems:
            d = kems[s["kem"]]
            for prop in ("IND-CCA", "ANO-CCA"):
                c = claim(d, prop)
                r.append((c is not None and c["status"] != "open", f"suite {s['id']} ({d['kem']['name']}): {prop} is proved, cited or assumed, not open (step 11)",
                          c and c["status"]))
            r.append((bool((suite_kem(p, s, kems) or {}).get("seeded_inputs")), f"suite {s['id']}: seeded key generation and encapsulation (step 11)", None))
        impl = impls.get(s["id"], {})
        r.append((bool(impl) and all((REPO / e).exists() for e in impl.get("evidence", [])) and all((REPO / c).exists() for c in impl.get("code", [])),
                  f"suite {s['id']}: its implementation's code and evidence exist (step 11)", impl.get("name")))
    return r


# ------------------------------------------------------------------------------------ decoding (A4, A5, B2)

P_SECP256K1 = 2 ** 256 - 2 ** 32 - 977


def sec1_secp256k1(b: bytes) -> bool:
    """A valid SEC1 compressed point on secp256k1: 33 bytes, tag 0x02 or 0x03, x < p, and x^3 + 7 a
    square mod p (Euler's criterion; x^3 + 7 is never 0 mod p, as the group has odd order)."""
    if len(b) != 33 or b[0] not in (2, 3):
        return False
    x = int.from_bytes(b[1:], "big")
    if x >= P_SECP256K1:
        return False
    return pow((x * x * x + 7) % P_SECP256K1, (P_SECP256K1 - 1) // 2, P_SECP256K1) == 1


def encoding_ok(name, b):
    return name == "sec1-compressed-secp256k1" and sec1_secp256k1(bytes(b))


class DecodeError(ValueError):
    """Bytes a decoder rejects. `kind` is one of: truncated, count 0, duplicate, reserved, key length,
    key encoding, trailing, value, commitment value, no form, rest, unknown suite, missing part."""

    def __init__(self, kind, detail=None):
        super().__init__(kind + (f": {detail}" if detail is not None else ""))
        self.kind, self.detail = kind, detail


class UnknownSuite(DecodeError):
    def __init__(self, sid, width=1):
        super().__init__("unknown suite", hexid(sid, width))
        self.suite = sid


def list_spec(prof, name, kems=None):
    """(width, reserved ids, {id: (key length, encoding)}) of an address list field: `suites` under
    the agility part (suite_id_bytes wide; the known ids are the profile's suites whose KEM
    descriptor is in `kems`), `spending` (1 byte wide; the known ids are the spending schemes)."""
    if name == "suites" and "agility" in prof:
        ag = prof["agility"]
        known = {h2i(s["id"]): (k["sizes"]["pk"], None)
                 for s in ag.get("suites", []) if kems is not None and s.get("kem") in kems and (k := suite_kem(prof, s, kems)) is not None}
        return ag.get("suite_id_bytes", 1), {h2i(x) for x in ag.get("reserved_ids", [])}, known
    if name == "spending":
        ota = prof.get("one_time_address", {})
        known = {h2i(k): (v["key"]["bytes"], v["key"].get("encoding"))
                 for k, v in ota.get("spending_schemes", {}).items() if isinstance(v, dict) and isinstance(v.get("key"), dict)}
        return 1, {h2i(x) for x in ota.get("reserved_spending_schemes", [])}, known
    raise DecodeError("no id width", name)


def decode_list(b, at=0, width=1, reserved=(), known=None):
    """count(1) || count x (id(width) || u16be(len) || key), from offset `at`: ([(id, key)], end).
    Rejects a count of 0, an entry past the end, a duplicate id, a reserved id, and a known id
    whose key has the wrong length or encoding; keeps an unknown id with its key as opaque bytes."""
    b = bytes(b)
    if at >= len(b):
        raise DecodeError("truncated", "no count")
    n, at = b[at], at + 1
    if n == 0:
        raise DecodeError("count 0")
    out, seen = [], set()
    for _ in range(n):
        if at + width + 2 > len(b):
            raise DecodeError("truncated", "an entry's id or length past the end")
        sid, ln = int.from_bytes(b[at:at + width], "big"), int.from_bytes(b[at + width:at + width + 2], "big")
        at += width + 2
        if at + ln > len(b):
            raise DecodeError("truncated", "an entry's key past the end")
        key, at = b[at:at + ln], at + ln
        if sid in seen:
            raise DecodeError("duplicate", hexid(sid, width))
        if sid in reserved:
            raise DecodeError("reserved", hexid(sid, width))
        if known and sid in known:
            want, enc = known[sid]
            if ln != want:
                raise DecodeError("key length", f"{hexid(sid, width)}: {ln} bytes, not {want}")
            if enc and not encoding_ok(enc, key):
                raise DecodeError("key encoding", f"{hexid(sid, width)}: not {enc}")
        seen.add(sid)
        out.append((sid, key))
    return out, at


def decode_list_all(b, width=1, reserved=(), known=None):
    """A list that is the whole of `b`: trailing bytes are rejected."""
    out, at = decode_list(b, 0, width, reserved, known)
    if at != len(b):
        raise DecodeError("trailing", f"{len(b) - at} bytes")
    return out


def encode_list(entries, width=1):
    """count(1) || count x (id(width) || u16be(len) || key), from [(id, key)]."""
    return bytes([len(entries)]) + b"".join(h2i(i).to_bytes(width, "big") + len(k).to_bytes(2, "big") + bytes(k) for i, k in entries)


def encode_form(fields, vals, prof=None):
    """The bytes of one address form from its named values (the inverse of decode_form)."""
    out = b""
    for f in fields:
        if "value" in f:
            out += unhex(f["value"])
        elif "bytes" in f:
            v = bytes(vals[f["name"]])
            if len(v) != f["bytes"]:
                raise ValueError(f"{f['name']} is {len(v)} bytes, not {f['bytes']}")
            out += v
        elif f.get("list"):
            width = prof["agility"].get("suite_id_bytes", 1) if prof and f["name"] == "suites" and "agility" in prof else 1
            out += encode_list(vals[f["name"]], width)
    return out


def decode_form(fields, b, prof=None, kems=None):
    """The named values of bytes `b` under one address form; raises DecodeError if they do not fit.
    With the profile, a list field has its id width, reserved ids and known keys (list_spec), a
    field with an encoding is checked, and a commitment field starts with the commitment's value."""
    b = bytes(b)
    com = (prof or {}).get("address", {}).get("commitment")
    out, at = {}, 0
    for f in fields:
        if "value" in f:
            v = unhex(f["value"])
            if b[at:at + len(v)] != v:
                raise DecodeError("value", f"{f['name']} is not {f['value']}")
            at += len(v)
        elif "bytes" in f:
            if at + f["bytes"] > len(b):
                raise DecodeError("truncated", f"{f['name']} past the end")
            v, at = b[at:at + f["bytes"]], at + f["bytes"]
            if f.get("encoding") and not encoding_ok(f["encoding"], v):
                raise DecodeError("key encoding", f"{f['name']}: not {f['encoding']}")
            if f["name"] == "commitment" and com and v[:1] != unhex(com["value"]):
                raise DecodeError("commitment value", f"the commitment does not start with {com['value']}")
            out[f["name"]] = v
        elif f.get("list"):
            width, reserved, known = list_spec(prof, f["name"], kems) if prof is not None else (1, (), None)
            out[f["name"]], at = decode_list(b, at, width, reserved, known)
    if at != len(b):
        raise DecodeError("trailing", f"{len(b) - at} bytes")
    return out


def decode_address(prof, b, kems=None):
    """(form name, values) of bytes under the profile's address (A5): a single form decodes the
    bytes directly; with more forms, the one form whose leading value starts the bytes does, and
    bytes that do not fit it are rejected. `kems` (the kit's by default) gives the suites' keys."""
    kems = default_kems() if kems is None else kems
    forms = prof["address"]["forms"]
    if len(forms) == 1:
        f = forms[0]
    else:
        f = next((f for f in forms if (lv := leading_value(prof, f["fields"])) is not None and bytes(b).startswith(lv)), None)
        if f is None:
            raise DecodeError("no form", "the bytes start with no form's leading value")
    return f["name"], decode_form(f["fields"], b, prof, kems)


def commitment(prof, b):
    """The profile's commitment over bytes `b` of one of its `over` forms (A9)."""
    c = prof["address"]["commitment"]
    return unhex(c["value"]) + digest(c["hash"], c["label"].encode() + bytes(b))[:c["take"]]


def _ct_length(prof, f, got, kems):
    """The length of a field of `ct`: the KEM's ct, or the component's; under the agility part, of
    the suite whose id the envelope's suite_id field carries."""
    if "agility" in prof:
        ag = prof["agility"]
        width = ag.get("suite_id_bytes", 1)
        if "suite_id" not in got:
            raise DecodeError("truncated", "the suite id comes before the ciphertext")
        sid = int.from_bytes(got["suite_id"], "big")
        if sid in {h2i(x) for x in ag.get("reserved_ids", [])}:
            raise DecodeError("reserved", hexid(sid, width))
        s = next((s for s in ag.get("suites", []) if h2i(s["id"]) == sid), None)
        if s is None or s.get("kem") not in kems:
            raise UnknownSuite(sid, width)
        k = kems[s["kem"]]["kem"] if "component" in f else suite_kem(prof, s, kems)
        if k is None:
            raise UnknownSuite(sid, width)
    else:
        k = kems[prof["kem"]]["kem"]
    if "component" in f:
        c = next(c for c in k["components"] if c["name"] == f["component"])
        return kems[c["id"]]["kem"]["sizes"]["ct"]
    return k["sizes"]["ct"]


def read_envelope(prof, data, kems=None):
    """The envelope's fields by name (A4). `data` is the bytes of the envelope when the notification
    has one part, or {part name: the bytes of the envelope's fields in that part} (a pointer's target
    part as the pointer locates it). Rejects a part too short or too long, and a rest that is
    neither empty with allow_empty nor at least `min` bytes; raises UnknownSuite for a suite id the
    profile does not list."""
    kems = default_kems() if kems is None else kems
    ps = parts(prof)
    if isinstance(data, (bytes, bytearray)):
        if len(ps) != 1:
            raise ValueError("a notification of more than one part is read from {part: bytes}")
        data = {ps[0]: bytes(data)}
    fields = prof["envelope"]["fields"]
    out = {}
    for pn in ps:
        fs = [f for f in fields if part_of(prof, f) == pn]
        if not fs:
            continue
        if pn not in data:
            raise DecodeError("missing part", pn)
        b, at = bytes(data[pn]), 0
        for f in fs:
            n = _ct_length(prof, f, out, kems) if f["bytes"] == "ct" else f["bytes"]
            if n == "rest":
                v, at = b[at:], len(b)
                if not (len(v) >= f.get("min", 0) or (not v and f.get("allow_empty"))):
                    raise DecodeError("rest", f"{f['name']} is {len(v)} bytes; at least {f.get('min', 0)}"
                                      + (" or none" if f.get("allow_empty") else ""))
            else:
                if at + n > len(b):
                    raise DecodeError("truncated", f"{f['name']} past the end of part {pn}")
                v, at = b[at:at + n], at + n
            out[f["name"]] = v
        if at != len(b):
            raise DecodeError("trailing", f"{len(b) - at} bytes after part {pn}'s fields")
    return out


def choose_suite(prof, listed, implemented, denied=(), key_ok=None):
    """B3: the suite a sender takes from a receiver's list [(id, key)] in the receiver's order: the
    first that the profile lists as default or backup, that the sender implements and has not
    denied, and whose key passes the suite's input checks (`key_ok(id, key)`); None if none."""
    by_id = {h2i(s["id"]): s for s in prof["agility"]["suites"]}
    for i, k in listed:
        s = by_id.get(i)
        if s is None or s.get("role") not in ACTIVE or i not in implemented or i in denied:
            continue
        if key_ok is not None and not key_ok(i, k):
            continue
        return i
    return None


# ------------------------------------------------------------------------------------ receiver's part

RECEIVER_MEMBERS = ("profile", "kem_pk", "spending", "fields", "commitment")
RECEIVER_EXTENSIONS = {"agility": ("suites",)}


def receiver_document(pid, described):
    """A receiver's part ("receiver/v1") from an adapter's `describe` answer."""
    hx = lambda x: x if x.startswith("0x") else "0x" + x  # noqa: E731
    rec = {"profile": pid}
    if described.get("suites") is not None:
        rec["suites"] = [{"id": f"0x{h2i(s['id']):02x}", "pk": hx(s["pk"])} for s in described["suites"]]
    if described.get("kem_pk"):
        rec["kem_pk"] = hx(described["kem_pk"])
    if described.get("spending"):
        rec["spending"] = [{"id": f"0x{h2i(s['id']):02x}", "pk": hx(s["pk"])} for s in described["spending"]]
    if described.get("commitment"):
        rec["commitment"] = hx(described["commitment"])
    return {"descriptor": "receiver/v1", "receiver": rec}


def check_receiver(doc, kems, address_bytes, rdoc):
    """A receiver's part against the bytes of its address (or of the form its address commits to),
    under the profile: its members, the keys and their order and lengths (B6), the spending keys,
    the commitment (A9). `address_bytes` None checks the part alone."""
    p = doc["profile"]
    rec = rdoc["receiver"]
    r = [(rec.get("profile") == profile_id(doc), "the receiver's part names the profile's id", rec.get("profile"))]
    if "channel" in p:
        return r + [(False, "a receiver's part only under kem or an extension", None)]
    allowed = set(RECEIVER_MEMBERS) | {m for e, ms in RECEIVER_EXTENSIONS.items() if e in p for m in ms}
    r.append((set(rec) <= allowed, "every member of the receiver's part is one the base draft or the profile's extension defines",
              sorted(set(rec) - allowed)))
    if "kem" in p:
        want = kems[p["kem"]]["kem"]["sizes"]["pk"] if p["kem"] in kems else None
        r.append((isinstance(rec.get("kem_pk"), str) and len(unhex(rec["kem_pk"])) == want, "the receiver's kem_pk has the KEM's pk length", want))
    else:
        r.append(("kem_pk" not in rec, "a kem_pk only under kem", None))
    if "agility" in p:
        ag = p["agility"]
        width = ag.get("suite_id_bytes", 1)
        ids = [s.get("id") for s in rec.get("suites", [])]
        r.append((bool(ids) and len(set(map(h2i, ids))) == len(ids) and all(len(i) == 2 + 2 * width for i in ids),
                  "the receiver's suite ids are distinct and suite_id_bytes long", ids))
        reserved = {h2i(x) for x in ag.get("reserved_ids", [])}
        r.append((not any(h2i(i) in reserved for i in ids), "the receiver lists no reserved suite id", ids))
        by_id = {h2i(s["id"]): s for s in ag.get("suites", [])}
        for s in rec.get("suites", []):
            i = h2i(s["id"])
            if i in by_id and by_id[i].get("kem") in kems and suite_kem(p, by_id[i], kems) is not None:
                want = suite_kem(p, by_id[i], kems)["sizes"]["pk"]
                r.append((len(unhex(s["pk"])) == want, f"suite 0x{i:02x}: the key has the descriptor's length", f"{len(unhex(s['pk']))} vs {want}"))
    ota = p.get("one_time_address", {})
    if "spending" in rec:
        width, reserved, known = list_spec(p, "spending")
        sp = [(h2i(s["id"]), unhex(s["pk"])) for s in rec["spending"]]
        ok = "spending_schemes" in ota and len({i for i, _ in sp}) == len(sp) and not any(i in reserved for i, _ in sp)
        ok = ok and all(len(k) == known[i][0] and (known[i][1] is None or encoding_ok(known[i][1], k)) for i, k in sp if i in known)
        r.append((ok, "the receiver's spending keys are distinct, unreserved, of their schemes' lengths and encodings", [s["id"] for s in rec["spending"]]))
    com = p.get("address", {}).get("commitment")
    r.append(((com is not None) == ("commitment" in rec), "the receiver's part carries a commitment if and only if the profile's address has one",
              rec.get("commitment")))
    if address_bytes is None:
        return r
    try:
        form, vals = decode_address(p, address_bytes, kems)
    except DecodeError as e:
        return r + [(False, "the address decodes under the profile", str(e))]
    r.append((True, f"the address fits form {form}", None))
    if "suites" in vals:
        listed = [(i, bytes(pk)) for i, pk in vals["suites"]]
        desc = [(h2i(s["id"]), unhex(s["pk"])) for s in rec.get("suites", [])]
        r.append((listed == desc, "the address lists the receiver's keys in the receiver's order", [hexid(x, p["agility"].get("suite_id_bytes", 1)) for x, _ in listed]))
    if "kem_pk" in vals:
        r.append((rec.get("kem_pk") == "0x" + vals["kem_pk"].hex(), "the receiver's kem_pk is the address's", None))
    if "spend_pk" in vals:
        r.append((rec.get("spending") == [{"id": "0x01", "pk": "0x" + vals["spend_pk"].hex()}], "the spending key is the address's", None))
    if "spending" in vals:
        want = [{"id": f"0x{i:02x}", "pk": "0x" + bytes(k).hex()} for i, k in vals["spending"]]
        r.append((rec.get("spending") == want, "the spending keys are the address's, in its order", None))
    if "fields" in rec:
        r.append((all(isinstance(vals.get(k), bytes) and "0x" + vals[k].hex() == v for k, v in rec["fields"].items()),
                  "the receiver's fields are the address's", sorted(rec["fields"])))
    if com:
        if form in com.get("over", []):
            r.append((rec.get("commitment") == "0x" + commitment(p, address_bytes).hex(),
                      "the commitment is the profile's construction over the address form", rec.get("commitment")))
        elif "commitment" in vals:
            r.append((rec.get("commitment") == "0x" + vals["commitment"].hex(), "the commitment is the address's commitment field", rec.get("commitment")))
    return r
