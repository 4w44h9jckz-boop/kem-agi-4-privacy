"""Shared code of the checklist kit: keccak256, descriptor ids and the descriptors' rules.

A KEM descriptor (descriptors/kems/*.json) has two parts. `kem` defines the KEM: its name,
specification, kind, level, sizes, seeded inputs, and for a hybrid its components and combiner.
Its id is keccak256 of `kem`'s canonical encoding (RFC 8785; for these documents, which hold only
strings, integers, booleans, lists and objects with ASCII keys, that is sorted keys and no
whitespace). `claims` and `notes` annotate the KEM and are outside the id, so a new proof does not
change it.

A delivery profile (descriptors/profiles/*.json) holds what every sender of one protocol needs to
deliver a ciphertext to a receiver: the notification channel, the envelope, the derivations, the
note encryption, the one-time address, how the address commits to the receiver's part, and the
agility sub-part (suite ids bound to KEM descriptor ids, roles, the binding, the rules). A
receiver's part (`receiver_descriptor`) adds the receiver's keys in its order and the commitment.

Standard library only.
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


def profile_id(p):
    return "0x" + keccak256(canonical({k: v for k, v in p.items() if not k.startswith("_")})).hex()


STATUSES = ("proved-here", "cited", "assumed", "open")
ROLES = ("default", "backup", "retired")
KEM_FIELDS = ("name", "specification", "kind", "post_quantum", "level", "sizes")
PROFILE_MODULES = ("notification", "envelope", "derivation", "note_encryption", "one_time_address", "address", "agility")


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
    for c in d.get("claims", []):
        ok = c.get("status") in STATUSES and bool(c.get("property")) and bool(c.get("source"))
        if c.get("status") == "proved-here":
            ok = ok and bool(c.get("where")) and all((REPO / w.split("#")[0]).exists() for w in c["where"])
        r.append((ok, f"claim {c.get('property')}: a status, a source, and for proved-here the files", c.get("status")))
    return r


def claim(d, prop):
    return next((c for c in d.get("claims", []) if c.get("property") == prop), None)


def suite_kem(p, s, kems):
    """The KEM descriptor of the key a receiver lists for suite `s`: the suite's KEM, or the
    component named by `listed_key` when the list carries one component's key."""
    k = kems[s["kem"]]["kem"]
    if s.get("listed_key"):
        c = next(c for c in k["components"] if c["name"] == s["listed_key"])
        return kems[c["id"]]["kem"]
    return k


def check_profile(p, kems):
    """The draft's rules for a delivery profile and its agility sub-part: (ok, what, detail)."""
    a = p.get("agility", {})
    suites = a.get("suites", [])
    ids = [s["id"] for s in suites]
    active = [s for s in suites if s.get("role") in ("default", "backup")]
    r = [(p.get("descriptor") == "delivery-profile/v1", "format delivery-profile/v1", p.get("descriptor")),
         (all(m in p for m in PROFILE_MODULES), "has every module: " + ", ".join(PROFILE_MODULES), [m for m in PROFILE_MODULES if m not in p]),
         (bool(p.get("notification", {}).get("channel")), "names its notification channel", p.get("notification", {}).get("channel")),
         (bool(p.get("address", {}).get("commitment", {}).get("label")), "states how the address commits to the receiver's part", None),
         (len(set(ids)) == len(ids), "suite ids distinct", ids),
         (not set(ids) & set(a.get("reserved_ids", [])), "no suite uses a reserved id", None),
         (all(s.get("role") in ROLES for s in suites), "every suite has a role", None),
         (all(s.get("kem") in kems for s in suites), "every suite names a known KEM descriptor by id", [s["id"] for s in suites if s.get("kem") not in kems]),
         (sum(s.get("role") == "default" for s in suites) == 1, "one default suite", None),
         (len(active) <= a.get("max_active_suites", 2) <= 2, "at most two active suites (step 10)", len(active)),
         (bool(a.get("binding", {}).get("construction")), "the suite id's binding is stated (step 4)", None),
         (p.get("envelope", {}).get("suite_id_offset") == 0, "the suite id is the envelope's first byte (step 4)", None),
         (bool(a.get("unknown_suite")), "what a receiver does with an unknown suite (step 4)", None)]
    for s in suites:
        if s.get("kem") in kems:
            r.append((s.get("name") == kems[s["kem"]]["kem"]["name"], f"suite {s['id']} names its KEM as the descriptor does", s.get("name")))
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
        impl = s.get("implementation", {})
        r.append((all((REPO / e).exists() for e in impl.get("evidence", [])) and all((REPO / c).exists() for c in impl.get("code", [])),
                  f"suite {s['id']}: its implementation's code and evidence exist", impl.get("name")))
    return r


def h2i(x):
    return int(x, 16) if isinstance(x, str) else x


def decode_list(encoding, b):
    """The suites (id, pk) of a receiver's address under the profile's encoding, in order."""
    at = {"erc-meta-address-v1": 1 + 33, "railgun-suite-list-v1": 1}[encoding]
    if encoding == "erc-meta-address-v1" and b[0] != 0x01 or encoding == "railgun-suite-list-v1" and b[0] != 0x01:
        raise ValueError("version")
    n, at, out = b[at], at + 1, []
    for _ in range(n):
        sid, ln = b[at], int.from_bytes(b[at + 1:at + 3], "big")
        out.append((sid, b[at + 3:at + 3 + ln]))
        at += 3 + ln
    if at != len(b):
        raise ValueError("trailing bytes")
    return out


def commitment(p, b):
    c = p["address"]["commitment"]
    h = hashlib.new(c["hash"].lower().replace("-", "_"), c["label"].encode() + b).digest()
    return bytes([h2i(c["version_byte"])]) + h[:c["take"]]


def check_receiver(p, kems, address_bytes, described):
    """A receiver's part against its address: the adapter's own account of the receiver's keys
    (`described`: suites in order, each id and pk, and the commitment its address carries)
    against the address bytes, under the profile."""
    by_id = {h2i(s["id"]): s for s in p["agility"]["suites"]}
    listed = decode_list(p["address"]["encoding"], address_bytes)
    desc = [(h2i(s["id"]), bytes.fromhex(s["pk"])) for s in described["suites"]]
    r = [(listed == desc, "the address lists the receiver's keys in the receiver's order", [x for x, _ in listed]),
         (all(i in by_id for i, _ in listed), "every listed suite is in the profile", None)]
    for i, pk in listed:
        if i in by_id:
            want = suite_kem(p, by_id[i], kems)["sizes"]["pk"]
            r.append((len(pk) == want, f"suite 0x{i:02x}: the key has the descriptor's length", f"{len(pk)} vs {want}"))
    c = commitment(p, address_bytes).hex()
    r.append((described.get("commitment") == c, "the commitment the address carries is the profile's construction over the list", described.get("commitment")))
    return r
