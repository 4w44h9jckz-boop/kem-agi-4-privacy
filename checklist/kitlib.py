"""Shared code of the checklist kit: keccak256, descriptor ids, and the descriptors' rules.

The descriptors follow the delivery descriptor draft (erc/erc-delivery-descriptor.md), whose JSON
schemas are in erc/assets/delivery-descriptor/schema/.

A KEM descriptor (descriptors/kems/*.json, "kem/v1") has the identified part `kem`: the KEM's name,
specification, kind, level, sizes, seeded inputs, input checks, and for a hybrid its components and
combiner. Its id is keccak256 of the RFC 8785 canonical encoding of `kem`. `claims` and `notes`
annotate it outside the id, so a new proof does not change the id.

A delivery profile (descriptors/profiles/*.json, "delivery-profile/v1") has the identified part
`profile`, holding what every sender of one protocol needs to deliver a ciphertext to a receiver:
the notification channel, the envelope's fields, the derivations, the note encryption, the one-time
address, the match rule, the address forms and their commitment, and either one KEM (`kem`) or the
agility part (`agility`: suite ids bound to KEM descriptor ids, roles, the binding and the rules).
`implementations` and `notes` sit outside the id. A receiver's part ("receiver/v1") gives one
receiver's keys under a profile, in its order, and the commitment its address carries.

`check_kem` and `check_profile` are the draft's validity rules. `checklist_rules` adds the rules
of the checklist's steps 4, 8, 10 and 11, which the kit applies to the profiles of its adapters.
`encode_form` and `decode_form` turn an address form's named values into bytes and back.

Standard library only, except `schema_errors`, which needs the jsonschema package.
"""
import hashlib, json, pathlib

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


def load_kems():
    """{id: descriptor} for every file in descriptors/kems, each with its path."""
    out = {}
    for p in sorted((ROOT / "descriptors" / "kems").glob("*.json")):
        d = json.loads(p.read_text())
        d["_path"] = str(p.relative_to(REPO))
        out[kem_id(d)] = d
    return out


def load_profile(name):
    p = ROOT / "descriptors" / "profiles" / f"{name}.json"
    d = json.loads(p.read_text())
    d["_path"] = str(p.relative_to(REPO))
    return d


def load_profiles():
    return {p.stem: load_profile(p.stem) for p in sorted((ROOT / "descriptors" / "profiles").glob("*.json"))}


def profile_id(doc) -> str:
    return "0x" + keccak256(canonical(doc["profile"])).hex()


def h2i(x):
    return int(x, 16) if isinstance(x, str) else x


def unhex(x: str) -> bytes:
    return bytes.fromhex(x[2:] if x.startswith("0x") else x)


# ------------------------------------------------------------------------------------ schemas

SCHEMA_DIR = REPO / "erc" / "assets" / "delivery-descriptor" / "schema"
SCHEMAS = {"kem/v1": "kem.schema.json", "delivery-profile/v1": "delivery-profile.schema.json", "receiver/v1": "receiver.schema.json"}


def schema_errors(doc):
    """The JSON Schema (draft 2020-12) errors of a descriptor, by its `descriptor` member."""
    import jsonschema  # noqa: PLC0415
    name = SCHEMAS.get(doc.get("descriptor"))
    if name is None:
        return [f"unknown descriptor format {doc.get('descriptor')!r}"]
    schema = json.loads((SCHEMA_DIR / name).read_text())
    v = jsonschema.Draft202012Validator(schema, format_checker=jsonschema.FormatChecker())
    clean = {k: v_ for k, v_ in doc.items() if not k.startswith("_")}
    return [f"{'/'.join(map(str, e.absolute_path)) or '(root)'}: {e.message[:200]}" for e in v.iter_errors(clean)]


# ------------------------------------------------------------------------------------ KEM descriptors

STATUSES = ("proved-here", "cited", "assumed", "open")
ROLES = ("default", "backup", "retired")
CHANNELS = ("ledger-log", "protocol-event", "data-availability", "off-ledger")
HASHES = {"SHA3-256": "sha3_256", "SHA-256": "sha256", "keccak256": None}
KEM_FIELDS = ("name", "specification", "kind", "post_quantum", "level", "sizes")


def check_kem(kid, d, kems):
    """The draft's validity rules for one KEM descriptor: a list of (ok, what, detail)."""
    k = d["kem"]
    r = [(d.get("descriptor") == "kem/v1", "format kem/v1", d.get("descriptor")),
         (all(f in k for f in KEM_FIELDS), "has " + ", ".join(KEM_FIELDS), [f for f in KEM_FIELDS if f not in k]),
         (all(isinstance(k["sizes"].get(x), int) and k["sizes"][x] > 0 for x in ("pk", "sk", "ct", "ss")), "sizes pk, sk, ct, ss", k.get("sizes")),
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
    for c in d.get("claims", []):
        ok = c.get("status") in STATUSES and bool(c.get("property")) and bool(c.get("source"))
        if c.get("status") == "proved-here":
            ok = ok and bool(c.get("where")) and all((REPO / w.split("#")[0]).exists() for w in c["where"])
        r.append((ok, f"claim {c.get('property')}: a status, a source, and for proved-here the files", c.get("status")))
    return r


def claim(d, prop):
    return next((c for c in d.get("claims", []) if c.get("property") == prop), None)


# ------------------------------------------------------------------------------------ profiles

def suite_kem(prof, s, kems):
    """The KEM descriptor (its `kem` part) of the key a receiver lists for suite `s`: the suite's
    KEM, or the component named by `listed_component` when the list carries one component's key."""
    k = kems[s["kem"]]["kem"]
    if s.get("listed_component"):
        c = next(c for c in k["components"] if c["name"] == s["listed_component"])
        return kems[c["id"]]["kem"]
    return k


def listed_kem(prof, kems):
    """For a profile with one KEM: that KEM's `kem` part."""
    return kems[prof["kem"]]["kem"]


def check_profile(doc, kems):
    """The draft's validity rules for a delivery profile: (ok, what, detail)."""
    p = doc.get("profile", {})
    r = [(doc.get("descriptor") == "delivery-profile/v1", "format delivery-profile/v1", doc.get("descriptor")),
         (("kem" in p) != ("agility" in p), "one KEM or the agility part, not both", sorted(k for k in ("kem", "agility") if k in p))]
    n = p.get("notification", {})
    r.append((n.get("channel") in CHANNELS, "a known notification channel", n.get("channel")))
    fields = p.get("envelope", {}).get("fields", [])
    names = [f.get("name") for f in fields]
    r.append((len(set(names)) == len(names), "envelope field names distinct", names))
    r.append((sum(f.get("bytes") == "ct" for f in fields) == 1 and "kem_ct" in names
              and next(f for f in fields if f.get("name") == "kem_ct").get("bytes") == "ct", "one kem_ct field, of the KEM's ct length", None))
    r.append((all(f.get("bytes") != "rest" for f in fields[:-1]), "only the last envelope field takes the rest", None))
    a = p.get("address", {})
    forms = {f["name"]: f["fields"] for f in a.get("forms", []) if "name" in f}
    r.append((len(forms) == len(a.get("forms", [])) and forms, "address forms named and distinct", list(forms)))
    com = a.get("commitment")
    if com:
        r.append((com.get("hash") in HASHES and HASHES[com["hash"]] is not None, "a commitment hash the kit computes", com.get("hash")))
        r.append((all(o in forms for o in com.get("over", [])) and com.get("over"), "the commitment is over named forms", com.get("over")))
        clen = 1 + com.get("take", 0)
        carried = [f for fs in forms.values() for f in fs if f.get("name") == "commitment"]
        r.append((all(f.get("bytes") == clen for f in carried), f"a commitment field is {clen} bytes", None))
    if "kem" in p:
        r.append((p["kem"] in kems, "the KEM is a known descriptor, by id", p["kem"]))
        if p["kem"] in kems:
            want = kems[p["kem"]]["kem"]["sizes"]["pk"]
            keyf = [f for fs in forms.values() for f in fs if f.get("name") == "kem_pk"]
            r.append((keyf and all(f.get("bytes") == want for f in keyf), "an address form carries kem_pk, of the KEM's pk length", want))
        r.append(("suite_id" not in names, "no suite id without the agility part", None))
    if "agility" in p:
        ag = p["agility"]
        suites = ag.get("suites", [])
        ids = [s.get("id") for s in suites]
        width = ag.get("suite_id_bytes", 1)
        r += [(fields[:1] and fields[0].get("name") == "suite_id" and fields[0].get("bytes") == width,
               "the suite id is the envelope's first field, suite_id_bytes long", None),
              (len(set(ids)) == len(ids) and ids, "suite ids present and distinct", ids),
              (all(isinstance(i, str) and len(i) == 2 + 2 * width for i in ids), "suite ids are suite_id_bytes long", ids),
              (not set(ids) & set(ag.get("reserved_ids", [])), "no suite uses a reserved id", None),
              (all(s.get("role") in ROLES for s in suites), "every suite has a role", None),
              (all(s.get("kem") in kems for s in suites), "every suite names a known KEM descriptor by id",
               [s.get("id") for s in suites if s.get("kem") not in kems]),
              (set(ag.get("mandatory_suites", [])) <= set(ids), "mandatory suites are listed suites", ag.get("mandatory_suites")),
              (bool(ag.get("binding", {}).get("construction")) and bool(ag.get("binding", {}).get("where")), "the suite id's binding is stated", None),
              (bool(ag.get("unknown_suite")), "what a receiver does with an unknown suite", None),
              (any(f.get("name") == "suites" and f.get("list") for fs in forms.values() for f in fs), "an address form carries the suite list", None)]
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
                have = [f.get("bytes") for fs in forms.values() for f in fs if f.get("name") == field]
                r.append((c is not None and have and all(b == want for b in have),
                          f"suite {s['id']}: {cname}'s key is the address field {field}, of its pk length", have))
    return r


def checklist_rules(doc, kems):
    """The checklist's rules for a profile with the agility part (steps 4, 8, 10 and 11)."""
    p = doc["profile"]
    a = p.get("agility")
    if a is None:
        return [(False, "the agility part is present (step 4)", None)]
    suites = a.get("suites", [])
    active = [s for s in suites if s.get("role") in ("default", "backup")]
    impls = {i.get("suite"): i for i in doc.get("implementations", [])}
    mx = a.get("max_active_suites")
    r = [(sum(s.get("role") == "default" for s in suites) == 1, "one default suite (step 10)", None),
         (isinstance(mx, int) and len(active) <= mx, "no more active suites than max_active_suites (step 10)", {"active": len(active), "max_active_suites": mx}),
         (isinstance(mx, int) and mx <= 2, "max_active_suites is at most two (step 10)", mx),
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
            r.append((bool(suite_kem(p, s, kems).get("seeded_inputs")), f"suite {s['id']}: seeded key generation and encapsulation (step 11)", None))
        impl = impls.get(s["id"], {})
        r.append((bool(impl) and all((REPO / e).exists() for e in impl.get("evidence", [])) and all((REPO / c).exists() for c in impl.get("code", [])),
                  f"suite {s['id']}: its implementation's code and evidence exist (step 11)", impl.get("name")))
    return r


# ------------------------------------------------------------------------------------ addresses

def decode_list(b, at):
    """count(1) || count x (id(1) || u16be(len) || bytes), from offset `at`: ([(id, bytes)], end)."""
    n, at, out = b[at], at + 1, []
    for _ in range(n):
        sid, ln = b[at], int.from_bytes(b[at + 1:at + 3], "big")
        if at + 3 + ln > len(b):
            raise ValueError("entry past the end")
        out.append((sid, b[at + 3:at + 3 + ln]))
        at += 3 + ln
    return out, at


def encode_list(entries):
    """count(1) || count x (id(1) || u16be(len) || bytes), from [(id, bytes)]."""
    return bytes([len(entries)]) + b"".join(bytes([i]) + len(k).to_bytes(2, "big") + bytes(k) for i, k in entries)


def encode_form(fields, vals):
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
            out += encode_list(vals[f["name"]])
    return out


def decode_form(fields, b):
    """The named values of bytes `b` under one address form; raises ValueError if they do not fit."""
    out, at = {}, 0
    for f in fields:
        if "value" in f:
            v = unhex(f["value"])
            if b[at:at + len(v)] != v:
                raise ValueError(f"{f['name']} is not {f['value']}")
            at += len(v)
        elif "bytes" in f:
            if at + f["bytes"] > len(b):
                raise ValueError(f"{f['name']} past the end")
            out[f["name"]], at = b[at:at + f["bytes"]], at + f["bytes"]
        elif f.get("list"):
            out[f["name"]], at = decode_list(b, at)
    if at != len(b):
        raise ValueError("trailing bytes")
    return out


def decode_address(prof, b):
    """(form name, values) of the first form of the profile that the bytes fit."""
    for f in prof["address"]["forms"]:
        try:
            return f["name"], decode_form(f["fields"], b)
        except (ValueError, IndexError):
            continue
    raise ValueError("the bytes fit no address form of the profile")


def commitment(prof, b):
    c = prof["address"]["commitment"]
    h = hashlib.new(HASHES[c["hash"]], c["label"].encode() + b).digest()
    return unhex(c["value"]) + h[:c["take"]]


def receiver_document(pid, described):
    """A receiver's part ("receiver/v1") from an adapter's `describe` answer."""
    hx = lambda x: x if x.startswith("0x") else "0x" + x  # noqa: E731
    rec = {"profile": pid, "suites": [{"id": f"0x{h2i(s['id']):02x}", "pk": hx(s["pk"])} for s in described["suites"]]}
    if described.get("spending"):
        rec["spending"] = [{"id": f"0x{h2i(s['id']):02x}", "pk": hx(s["pk"])} for s in described["spending"]]
    if described.get("commitment"):
        rec["commitment"] = hx(described["commitment"])
    return {"descriptor": "receiver/v1", "receiver": rec}


def check_receiver(doc, kems, address_bytes, rdoc):
    """A receiver's part against the bytes of its address (or of the list its address commits to),
    under the profile: the keys and their order, their lengths, the spending keys, the commitment."""
    p = doc["profile"]
    rec = rdoc["receiver"]
    r = [(rec.get("profile") == profile_id(doc), "the receiver's part names the profile's id", rec.get("profile"))]
    form, vals = decode_address(p, address_bytes)
    r.append((True, f"the address fits form {form}", None))
    by_id = {h2i(s["id"]): s for s in p["agility"]["suites"]}
    listed = [(i, bytes(pk)) for i, pk in vals.get("suites", [])]
    desc = [(h2i(s["id"]), unhex(s["pk"])) for s in rec["suites"]]
    r.append((listed == desc, "the address lists the receiver's keys in the receiver's order", [x for x, _ in listed]))
    r.append((all(i in by_id for i, _ in listed), "every listed suite is in the profile", None))
    for i, pk in listed:
        if i in by_id:
            want = suite_kem(p, by_id[i], kems)["sizes"]["pk"]
            r.append((len(pk) == want, f"suite 0x{i:02x}: the key has the descriptor's length", f"{len(pk)} vs {want}"))
    if "spend_pk" in vals:
        r.append((rec.get("spending") == [{"id": "0x01", "pk": "0x" + vals["spend_pk"].hex()}], "the spending key is the address's", None))
    if "spending" in vals:
        want = [{"id": f"0x{i:02x}", "pk": "0x" + bytes(k).hex()} for i, k in vals["spending"]]
        r.append((rec.get("spending") == want, "the spending keys are the address's, in its order", None))
    c = p["address"].get("commitment")
    if c and form in c["over"]:
        r.append((rec.get("commitment") == "0x" + commitment(p, address_bytes).hex(),
                  "the commitment is the profile's construction over the address form", rec.get("commitment")))
    return r
