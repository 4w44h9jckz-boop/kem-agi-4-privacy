"""The Lean specification of the delivery descriptor draft against checklist/kitlib.py.

    python3 -I spec/descriptor/differential.py                  # prints a summary
    python3 -I spec/descriptor/differential.py --record PATH    # and writes a record

Builds spec/descriptor (the library, the axiom check and the executable), then runs the Lean
executable and kitlib.py on the same inputs:
- every KEM descriptor and profile in checklist/descriptors/;
- the invalid descriptors of erc/assets/delivery-descriptor/vectors.json;
- the receiver's parts of vectors.json, with the receiver's bytes (`meta`) they come from;
- receiver's parts changed in one place each (the "mutation" group), which both must reject;
- two cases built to show where the draft and kitlib.py differ (the "disagreement" group),
  recorded apart and left out of the pass.

It compares, for each case, the verdict (valid or not), the format verdict (Lean's reading and
schema checks against the jsonschema package's errors), the numbered rules that fail (kitlib's
checks mapped to the draft's rule numbers), and for each receiver the decoded receiver's part
(form, suites, spending keys).

The Lean executable computes the ids (RFC 8785 and spec/kem's keccak256). This script compares
each descriptor file's id with vectors.json's and kitlib's, Lean's canonical text with
vectors.json's `canonical` and kitlib's encoding byte for byte, the `same_id` texts' ids, and
keccak256 of a few inputs with kitlib's. It also compares the sizes in Descriptor/Sizes.lean
with the KEM descriptor files'. The commitment's hash comes from Python's hashlib (and kitlib's
keccak256): this script passes the digests to the Lean executable, which checks the commitment's
construction around them.
"""
import argparse, copy, datetime, hashlib, json, os, pathlib, platform, re, shutil, subprocess, sys, tempfile
import importlib.metadata

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "checklist"))
import kitlib as K  # noqa: E402

VECTORS = REPO / "erc" / "assets" / "delivery-descriptor" / "vectors.json"
EXE = HERE / ".lake" / "build" / "bin" / "differential"
KEM = REPO / "spec" / "kem"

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

# kitlib's check labels, by the draft rule they check. "schema" marks a check the schema also
# makes; "-" a check that cannot fail.
EXACT = {
    "format kem/v1": "schema", "format delivery-profile/v1": "schema",
    "has name, specification, kind, post_quantum, level, sizes": "schema",
    "kind is primitive or hybrid": "schema", "a known notification channel": "schema",
    "every suite has a role": "schema",
    "sizes pk, sk, ct, ss": "2.1",
    "a level if and only if post-quantum": "2.2",
    "components are known descriptors, by id": "2.3",
    "post-quantum if and only if a component is": "2.3",
    "level is the lowest of the post-quantum components'": "2.3",
    "component names match their descriptors": "2.3",
    "pk is the components' pks concatenated": "2.3",
    "ct is the components' cts concatenated": "2.3",
    "a primitive has no components or combiner": "2.4",
    "a combiner": "2.table",
    "one KEM or the agility part, not both": "3.0",
    "envelope field names distinct": "3.1",
    "one kem_ct field, of the KEM's ct length": "3.1",
    "only the last envelope field takes the rest": "3.1",
    "address forms named and distinct": "3.2",
    "the commitment is over named forms": "3.3",
    "a commitment hash the kit computes": "kitlib: a hash hashlib computes",
    "the KEM is a known descriptor, by id": "3.4",
    "an address form carries kem_pk, of the KEM's pk length": "3.4",
    "no suite id without the agility part": "3.4",
    "the suite id is the envelope's first field, suite_id_bytes long": "4.1",
    "suite ids present and distinct": "4.2", "suite ids are suite_id_bytes long": "4.2",
    "no suite uses a reserved id": "4.2",
    "every suite names a known KEM descriptor by id": "4.3",
    "mandatory suites are listed suites": "4.5", "the suite id's binding is stated": "4.5",
    "what a receiver does with an unknown suite": "4.5", "an address form carries the suite list": "4.5",
    "the receiver's part names the profile's id": "5.table",
    "the address lists the receiver's keys in the receiver's order": "5.2",
    "every listed suite is in the profile": "5.1",
    "the spending key is the address's": "5.2",
    "the spending keys are the address's, in its order": "5.2",
    "the commitment is the profile's construction over the address form": "5.3",
}
PATTERNS = [
    (r"^a commitment field is \d+ bytes$", "3.3"),
    (r"^claim .*: a status, a source, and for proved-here the files$", "2.claims"),
    (r"^suite .* names its KEM as the descriptor does$", "4.3"),
    (r"^suite .*: the listed component is a component$", "4.4"),
    (r"^suite .*: .*'s key is the address field .*, of its pk length$", "4.4"),
    (r"^suite 0x[0-9a-f]+: the key has the descriptor's length$", "5.1"),
    (r"^the address fits form .*$", "-"),
]


def rule_of(label):
    if label in EXACT:
        return EXACT[label]
    for pat, rule in PATTERNS:
        if re.match(pat, label):
            return rule
    return "unmapped: " + label


def rel(p):
    return str(pathlib.Path(p).relative_to(REPO))


def clean(d):
    return {k: v for k, v in d.items() if not k.startswith("_")}


def sha256(p):
    return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()


def flip(hexstr):
    """The same byte string with its last byte changed."""
    b = bytearray(K.unhex(hexstr))
    b[-1] ^= 0x01
    return "0x" + b.hex()


# ------------------------------------------------------------------------------------ kitlib's side

def kit_descriptor(kind, doc, kems):
    """kitlib's verdict on one descriptor, as vectors.py computes it: its rules and the schema."""
    try:
        if kind == "kem":
            checks = K.check_kem("0x" + K.keccak256(K.canonical(doc["kem"])).hex(), doc, kems)
        else:
            checks = K.check_profile(doc, kems)
        failed, error = [w for ok, w, _ in checks if not ok], None
    except (KeyError, TypeError, StopIteration, ValueError) as e:
        failed, error = [], f"{type(e).__name__}: {e}"
    errs = K.schema_errors(doc)
    rules = sorted({rule_of(w) for w in failed} - {"schema", "-"})
    return {"valid": not failed and not errs and error is None, "schema_ok": not errs,
            "failed": failed, "rules_failed": rules, "exception": error, "schema_errors": errs}


def kit_decode(prof, b):
    """kitlib's decoding of a receiver's bytes: the form, the suites and the spending keys."""
    try:
        form, vals = K.decode_address(prof["profile"], b)
    except ValueError:
        return None
    spending = ([{"id": "0x01", "pk": "0x" + vals["spend_pk"].hex()}] if "spend_pk" in vals
                else [{"id": f"0x{i:02x}", "pk": "0x" + bytes(k).hex()} for i, k in vals["spending"]] if "spending" in vals
                else None)
    suites = [{"id": f"0x{i:02x}", "pk": "0x" + bytes(k).hex()} for i, k in vals["suites"]] if "suites" in vals else None
    return {"form": form, "suites": suites, "spending": spending}


def kit_receiver(prof, kems, b, rdoc):
    try:
        checks = K.check_receiver(prof, kems, b, rdoc)
        failed, error = [w for ok, w, _ in checks if not ok], None
    except (KeyError, TypeError, StopIteration, ValueError, IndexError) as e:
        failed, error = [], f"{type(e).__name__}: {e}"
    errs = K.schema_errors(rdoc)
    return {"valid": not failed and not errs and error is None, "schema_ok": not errs,
            "failed": failed, "rules_failed": sorted({rule_of(w) for w in failed} - {"schema", "-"}),
            "exception": error, "schema_errors": errs}


# ------------------------------------------------------------------------------------ the cases

def extra_cases(vec, profiles, kems):
    """Receiver's parts changed in one place, and the disagreement cases."""
    receivers, descriptors = [], []
    for r in vec["receivers"]:
        base = r["receiver"]
        rec = base["receiver"]

        def add(what, change, group="mutation"):
            d = copy.deepcopy(base)
            change(d["receiver"])
            receivers.append({"case": f"{r['case']}: {what}", "meta": r["meta"], "receiver": d,
                              "group": group, "profile_file": "checklist/descriptors/profiles/wallet.json"})

        if len(rec["suites"]) >= 2:
            add("suites in another order", lambda x: x["suites"].reverse())
            add("a suite dropped", lambda x: x["suites"].pop())
        add("a suite's key changed", lambda x: x["suites"][0].update(pk=flip(x["suites"][0]["pk"])))
        add("a suite id the profile does not list", lambda x: x["suites"][0].update(id="0x02"))
        add("a spending key changed", lambda x: x["spending"][0].update(pk=flip(x["spending"][0]["pk"])))
        add("the spending keys dropped", lambda x: x.pop("spending"))
        add("another commitment", lambda x: x.update(commitment=flip(x["commitment"])))
        add("an id no profile has", lambda x: x.update(profile="0x" + "11" * 32))
    r0 = vec["receivers"][0]
    d = copy.deepcopy(r0["receiver"])
    d["receiver"].pop("commitment")
    receivers.append({"case": f"{r0['case']}: no commitment stated", "meta": r0["meta"], "receiver": d,
                      "group": "disagreement", "profile_file": "checklist/descriptors/profiles/wallet.json"})
    w = clean(copy.deepcopy(profiles["wallet"]))
    w["profile"]["address"]["commitment"]["hash"] = "keccak256"
    descriptors.append({"case": "the wallet profile with a keccak256 commitment", "kind": "profile",
                        "document": w, "group": "disagreement"})
    x = clean(copy.deepcopy(next(d for d in kems.values() if d["kem"]["name"] == "X25519")))
    x["kem"]["sizes"]["pk"] = 32.0
    descriptors.append({"case": "X25519 with its pk size written 32.0", "kind": "kem",
                        "document": x, "group": "disagreement"})
    return receivers, descriptors


def digests(vec, receivers, profiles):
    """hash(UTF-8(label) || bytes) for every profile's commitment and every receiver's bytes."""
    out = []
    metas = {r["meta"] for r in vec["receivers"]} | {r["meta"] for r in receivers}
    for p in profiles.values():
        c = p["profile"]["address"].get("commitment")
        if not c:
            continue
        for m in sorted(metas):
            data = c["label"].encode() + bytes.fromhex(m)
            if c["hash"] == "keccak256":
                d = K.keccak256(data)
            else:
                d = hashlib.new({"SHA3-256": "sha3_256", "SHA-256": "sha256"}[c["hash"]], data).digest()
            out.append({"hash": c["hash"], "input": "0x" + data.hex(), "digest": "0x" + d.hex()})
    return out


def kit_id(doc):
    """kitlib's id and canonical encoding of a descriptor's identified part."""
    part = doc["kem"] if "kem" in doc else doc["profile"]
    c = K.canonical(part)
    return "0x" + K.keccak256(c).hex(), c


def compare_ids(vec, kems, profiles, lean):
    """The ids and canonical texts: Lean's against vectors.json's and kitlib's."""
    by_path = {d["_path"]: d for d in list(kems.values()) + list(profiles.values())}
    vec_by_file = {x["file"]: x for x in vec["kems"] + vec["profiles"]}
    files = []
    for f in sorted(lean["kems"] + lean["profiles"], key=lambda x: x["file"]):
        kid, kcanon = kit_id(by_path[f["file"]])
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
    for c, lc in zip(vec["same_id"], lean["same_id"]):
        kid = "0x" + K.keccak256(K.canonical(json.loads(c["text"]))).hex()
        row = {"what": c["what"], "vector_id": c["id"], "lean_id": lc.get("lean_id"), "kitlib_id": kid}
        row["agree"] = lc.get("lean_id") == c["id"] == kid and lc.get("id_equals_vector") is True
        same.append(row)
    return files, canonical, same


def compare_keccak(extra, lean):
    rows = []
    for c, lc in zip(extra["keccak"], lean["keccak"]):
        rows.append({"input": c["input"], "kitlib": c["digest"], "lean": lc["lean"], "lean_sponge": lc["lean_sponge"],
                     "agree": c["digest"] == lc["lean"] == lc["lean_sponge"]})
    return rows


def compare_jcs(extra, lean):
    rows = []
    for t, lc in zip(extra["jcs"], lean["jcs"]):
        kit = K.canonical(json.loads(t))
        canon = lc.get("lean_canonical")
        rows.append({"text": t, "kitlib": kit.decode(), "lean": canon,
                     "agree": canon is not None and canon.encode() == kit})
    return rows


def compare_sizes(kems, lean):
    """Descriptor/Sizes.lean's values against the KEM descriptor files, read by Python."""
    by_path = {d["_path"]: d for d in kems.values()}
    rows = []
    for f in lean["kems"]:
        if "sizes_lean" not in f:
            continue
        k = by_path[f["file"]]["kem"]
        stated = dict(k["sizes"])
        si = k.get("seeded_inputs")
        stated["keygen"] = si["keygen"]["bytes"] if si else None
        stated["encaps"] = si["encaps"]["bytes"] if si else None
        rows.append({"file": f["file"], "lean": f["sizes_lean"], "file_sizes": stated,
                     "lean_says_equal": f["sizes_equal_lean"],
                     "agree": f["sizes_equal_lean"] is True and f["sizes_lean"] == stated})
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


def compare_descriptor(name, kind, lean, kit, expect_valid, group):
    row = {"case": name, "kind": kind, "group": group,
           "lean": {"valid": lean["valid"], "format_ok": lean.get("format_ok"),
                    "read_error": lean.get("read_error"), "section1": lean.get("section1"),
                    "rules_failed": lean.get("rules_failed", []), "advice": lean.get("advice")},
           "kitlib": {"valid": kit["valid"], "schema_ok": kit["schema_ok"], "failed": kit["failed"],
                      "rules_failed": kit["rules_failed"], "exception": kit["exception"],
                      "schema_errors": kit["schema_errors"]}}
    row["verdicts_agree"] = lean["valid"] == kit["valid"]
    row["format_agrees"] = lean.get("format_ok") == kit["schema_ok"]
    read = lean.get("read_error") is None and kit["exception"] is None
    row["rules_compared"] = read
    row["rules_agree"] = (sorted(lean.get("rules_failed", [])) == kit["rules_failed"]) if read else None
    row["expected_verdict"] = expect_valid
    row["as_expected"] = expect_valid is None or (lean["valid"] == expect_valid and kit["valid"] == expect_valid)
    row["agree"] = row["verdicts_agree"] and row["format_agrees"] and row["rules_agree"] is not False
    if "forms_equal_lean_example" in lean:
        row["lean"]["forms_equal_lean_example"] = lean["forms_equal_lean_example"]
        row["agree"] = row["agree"] and lean["forms_equal_lean_example"] is not False
    return row


def compare_receiver(case, lean, kit, kit_dec, given, expect_valid, group):
    ld = lean.get("decoded")
    lean_dec = None if ld is None else {"form": ld["form"], "suites": ld["suites"], "spending": ld["spending"]}
    row = {"case": case, "group": group,
           "lean": {"valid": lean["valid"], "format_ok": lean.get("format_ok"),
                    "rules_failed": lean.get("rules_failed"), "error": lean.get("error") or lean.get("read_error"),
                    "used_by_sender": lean.get("used_by_sender"), "decoded": ld},
           "kitlib": {"valid": kit["valid"], "schema_ok": kit["schema_ok"], "failed": kit["failed"],
                      "exception": kit["exception"], "decoded": kit_dec}}
    row["verdicts_agree"] = lean["valid"] == kit["valid"]
    row["format_agrees"] = lean.get("format_ok") == kit["schema_ok"]
    # A part that names no profile the vectors give has no profile to decode under on the Lean
    # side, which looks the profile up by the part's id; the comparison does not apply.
    no_profile = "names no profile" in (lean.get("error") or "")
    row["decoded_agree"] = None if no_profile else lean_dec == kit_dec
    row["expected_verdict"] = expect_valid
    row["as_expected"] = lean["valid"] == expect_valid and kit["valid"] == expect_valid
    if given is not None:
        g = given["receiver"]
        row["decoded_is_given_part"] = (lean_dec is not None and lean_dec["suites"] == g.get("suites")
                                        and lean_dec["spending"] == g.get("spending"))
    row["agree"] = (row["verdicts_agree"] and row["format_agrees"] and row["decoded_agree"] is not False
                    and row.get("decoded_is_given_part", True))
    return row


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--record")
    args = ap.parse_args()

    built, build_tail = build()
    if not built:
        print("\n".join(build_tail))
        raise SystemExit("lake build failed")

    vec = json.loads(VECTORS.read_text())
    kems, profiles = K.load_kems(), K.load_profiles()
    by_file = {p["_path"]: p for p in profiles.values()}
    extra_recs, extra_docs = extra_cases(vec, profiles, kems)
    extra = {"digests": digests(vec, extra_recs, profiles), "receivers": extra_recs, "descriptors": extra_docs,
             "keccak": [{"input": "0x" + m.hex(), "digest": "0x" + K.keccak256(m).hex()} for m in KECCAK_INPUTS],
             "jcs": JCS_TEXTS}
    lean = run_lean(extra)

    rows = []
    lean_kems = {x["file"]: x for x in lean["kems"]}
    for kid, d in sorted(kems.items(), key=lambda x: x[1]["_path"]):
        rows.append(compare_descriptor(d["_path"], "kem", lean_kems.pop(d["_path"], {"valid": None}),
                                       kit_descriptor("kem", clean(d), kems), True, "files"))
    lean_profiles = {x["file"]: x for x in lean["profiles"]}
    for _, p in sorted(profiles.items()):
        rows.append(compare_descriptor(p["_path"], "profile", lean_profiles.pop(p["_path"], {"valid": None}),
                                       kit_descriptor("profile", clean(p), kems), True, "files"))
    unmatched = sorted(lean_kems) + sorted(lean_profiles)
    for c, lc in zip(vec["invalid"], lean["invalid"]):
        assert c["case"] == lc["case"]
        rows.append(compare_descriptor(c["case"], c["kind"], lc, kit_descriptor(c["kind"], c["document"], kems),
                                       False, "vectors: invalid"))
    for c, lc in zip(extra_docs, lean["extra_descriptors"]):
        rows.append(compare_descriptor(c["case"], c["kind"], lc, kit_descriptor(c["kind"], c["document"], kems),
                                       None, c["group"]))

    recs = []
    wallet = by_file["checklist/descriptors/profiles/wallet.json"]
    for r, lr in zip(vec["receivers"], lean["receivers"]):
        b = bytes.fromhex(r["meta"])
        recs.append(compare_receiver(r["case"], lr, kit_receiver(wallet, kems, b, r["receiver"]),
                                     kit_decode(wallet, b), r["receiver"], True, "vectors: receivers"))
    for r, lr in zip(extra_recs, lean["extra_receivers"]):
        b = bytes.fromhex(r["meta"])
        prof = by_file[r["profile_file"]]
        recs.append(compare_receiver(r["case"], lr, kit_receiver(prof, kems, b, r["receiver"]),
                                     kit_decode(prof, b), None, False if r["group"] == "mutation" else None, r["group"]))
    for row in recs:
        if row["group"] == "disagreement":
            row["as_expected"] = None

    counted = [x for x in rows + recs if x["group"] != "disagreement"]
    side = [x for x in rows + recs if x["group"] == "disagreement"]
    registry_ok = all(x.get("canonical_is_file_part") for x in lean["registry"] + lean["profile_ids"])
    id_files, id_canonical, id_same = compare_ids(vec, kems, profiles, lean)
    keccak_rows = compare_keccak(extra, lean)
    jcs_rows = compare_jcs(extra, lean)
    size_rows = compare_sizes(kems, lean)
    ids_ok = all(x["agree"] for x in id_files + id_canonical + id_same + keccak_rows + jcs_rows)
    sizes_ok = len(size_rows) == 5 and all(x["agree"] for x in size_rows)
    passed = (all(x["agree"] for x in counted) and all(x["as_expected"] is not False for x in counted)
              and registry_ok and not unmatched and ids_ok and sizes_ok)
    summary = {
        "lean_build_and_axiom_check": built,
        "descriptors": len(rows) - len([x for x in rows if x["group"] == "disagreement"]),
        "receivers": len(recs) - len([x for x in recs if x["group"] == "disagreement"]),
        "verdicts_agree": f"{sum(x['verdicts_agree'] for x in counted)} of {len(counted)}",
        "format_verdicts_agree": f"{sum(x['format_agrees'] for x in counted)} of {len(counted)}",
        "rule_sets_agree": f"{sum(x.get('rules_agree') is True for x in counted)} of {sum(x.get('rules_compared', False) for x in counted)} compared",
        "decoded_parts_agree": f"{sum(x.get('decoded_agree') is True for x in counted)} of {sum(x.get('decoded_agree') is not None for x in counted if 'decoded_agree' in x)} compared",
        "decoded_parts_are_the_vectors_parts": f"{sum(x.get('decoded_is_given_part') is True for x in counted)} of {sum('decoded_is_given_part' in x for x in counted)}",
        "as_expected": f"{sum(x['as_expected'] is not False for x in counted)} of {len(counted)}",
        "registry_canonical_is_file_part": registry_ok,
        "ids_computed_by_lean": f"{sum(x['lean_id'] is not None for x in id_files)} files and "
                                f"{sum(x['lean_id'] is not None for x in id_same)} same_id texts",
        "file_ids_equal_vectors_and_kitlib": f"{sum(x['agree'] for x in id_files)} of {len(id_files)}",
        "canonical_texts_equal_vectors": f"{sum(x['agree'] for x in id_canonical)} of {len(id_canonical)}",
        "canonical_texts_equal_kitlib": f"{sum(x['canonical_equals_kitlib'] for x in id_files)} of {len(id_files)}",
        "same_id_texts_agree": f"{sum(x['agree'] for x in id_same)} of {len(id_same)}",
        "jcs_texts_equal_kitlib": f"{sum(x['agree'] for x in jcs_rows)} of {len(jcs_rows)}",
        "keccak256_known_answers_agree": f"{sum(x['agree'] for x in keccak_rows)} of {len(keccak_rows)}",
        "keccak256_equals_spec_kem_sponge": f"{sum(x['keccak_equals_sponge'] is True for x in id_files) + sum(x['lean'] == x['lean_sponge'] for x in keccak_rows)} of {len(id_files) + len(keccak_rows)}",
        "sizes_equal_lean_values": f"{sum(x['agree'] for x in size_rows)} of {len(size_rows)}",
        "disagreement_cases": {x["case"]: {"lean_valid": x["lean"]["valid"], "kitlib_valid": x["kitlib"]["valid"],
                                           "lean_format_ok": x["lean"]["format_ok"], "jsonschema_ok": x["kitlib"]["schema_ok"]}
                               for x in side},
        "pass": passed,
    }
    print(json.dumps(summary, indent=1))
    if args.record:
        commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO, capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(["git", "status", "--porcelain"], cwd=REPO, capture_output=True, text=True).stdout.strip()
        lean_version = subprocess.run([lake(), "--dir", str(HERE), "env", "lean", "--version"],
                                      capture_output=True, text=True).stdout.strip()
        inputs = [VECTORS, *sorted((REPO / "erc" / "assets" / "delivery-descriptor" / "schema").glob("*.json")),
                  *sorted((REPO / "checklist" / "descriptors").rglob("*.json")), REPO / "checklist" / "kitlib.py",
                  *sorted(HERE.glob("*.lean")), *sorted((HERE / "Descriptor").glob("*.lean")),
                  *sorted((HERE / "DescriptorChecks").glob("*.lean")), HERE / "lakefile.lean",
                  HERE / "lean-toolchain", HERE / "lake-manifest.json", HERE / "differential.py",
                  REPO / "spec" / "lean" / "Lists.lean", REPO / "spec" / "lean" / "PQSAP.lean",
                  *[KEM / "KemSpec" / f for f in ("Bytes.lean", "Keccak.lean", "MLKEM.lean", "X25519.lean", "XWing.lean",
                                                  "XWing/Instance.lean", "Refine.lean", "Frodo.lean", "Frodo/AES.lean")]]
        rec = {
            "what": "the Lean specification of the delivery descriptor draft (spec/descriptor) against checklist/kitlib.py: "
                    "verdicts, format verdicts, failing rules and decoded receiver's parts on the same inputs; "
                    "ids and canonical texts computed in Lean (RFC 8785, spec/kem's keccak256) against vectors.json and "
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
            "unmatched_lean_files": unmatched,
            "descriptors": rows,
            "receivers": recs,
            "lean_registry": lean["registry"],
            "lean_profile_ids": lean["profile_ids"],
            "ids": id_files,
            "canonical_texts": id_canonical,
            "same_id": id_same,
            "keccak256": keccak_rows,
            "jcs_texts": jcs_rows,
            "sizes": size_rows,
        }
        pathlib.Path(args.record).write_text(json.dumps(rec, indent=1) + "\n")
        print(f"record: {args.record}")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
