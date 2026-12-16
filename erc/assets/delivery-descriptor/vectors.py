"""Vectors of the delivery descriptor draft (erc/erc-delivery-descriptor.md), from the kit's descriptors.

    python3 erc/assets/delivery-descriptor/vectors.py --write          # writes vectors.json here
    python3 erc/assets/delivery-descriptor/vectors.py --record PATH    # checks, cross-checks, records

vectors.json holds:
- the canonical encoding (RFC 8785) and id (keccak256) of every KEM descriptor and profile in
  checklist/descriptors/
- reformatted copies (members in reverse order, indented, with escaped characters) that must have
  the same id
- receiver's parts under the ERC-5564 profile for every case of erc/assets/vectors/meta_address.json
  that decodes with known suites, with the commitment the profile's construction gives, which must
  equal the case's
- invalid descriptors, each with the rule or the schema it breaks

--record regenerates the vectors and compares them with vectors.json, runs the schema and the rules
on every descriptor and invalid case, runs crosscheck/crosscheck.mjs (an RFC 8785 implementation,
keccak256 and JSON Schema validation in JavaScript, independent of kitlib.py), and writes a record.
"""
import argparse, copy, datetime, hashlib, json, pathlib, platform, subprocess, sys
import importlib.metadata

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(REPO / "checklist"))
import kitlib as K  # noqa: E402

META_VECTORS = REPO / "erc" / "assets" / "vectors" / "meta_address.json"


def rel(p):
    return str(pathlib.Path(p).relative_to(REPO))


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


def invalid_cases(kems, profiles):
    """Descriptors that break one rule each; (name, document, kind)."""
    xw = next(d for d in kems.values() if d["kem"]["name"] == "X-Wing")
    x25519 = next(d for d in kems.values() if d["kem"]["name"] == "X25519")
    w = profiles["wallet"]
    out = []

    def kem_case(name, base, f):
        d = copy.deepcopy({k: v for k, v in base.items() if not k.startswith("_")})
        f(d)
        out.append((name, d, "kem"))

    def prof_case(name, f):
        d = copy.deepcopy({k: v for k, v in w.items() if not k.startswith("_")})
        f(d)
        out.append((name, d, "profile"))

    kem_case("a classical KEM with a level", x25519, lambda d: d["kem"].update(level=3))
    kem_case("a hybrid whose level is above its post-quantum component's", xw, lambda d: d["kem"].update(level=5))
    kem_case("a hybrid without a combiner", xw, lambda d: d["kem"].pop("combiner"))
    kem_case("a hybrid whose pk is not its components' concatenated", xw, lambda d: d["kem"]["sizes"].update(pk=1217))
    kem_case("a size of zero", x25519, lambda d: d["kem"]["sizes"].update(ct=0))
    kem_case("an unknown kind", x25519, lambda d: d["kem"].update(kind="combined"))
    kem_case("a claim without a source", xw, lambda d: d["claims"][0].pop("source"))
    prof_case("one KEM and the agility part", lambda d: d["profile"].update(kem=K.kem_id(xw)))
    prof_case("an unknown notification channel", lambda d: d["profile"]["notification"].update(channel="email"))
    prof_case("the suite id not first in the envelope", lambda d: d["profile"]["envelope"]["fields"].reverse())
    prof_case("two envelope fields that take the rest", lambda d: d["profile"]["envelope"]["fields"][2].update(bytes="rest"))
    prof_case("a suite under a reserved id", lambda d: d["profile"]["agility"]["suites"][1].update(id="0x00"))
    prof_case("two suites under one id", lambda d: d["profile"]["agility"]["suites"][1].update(id="0x01"))
    prof_case("a suite naming an unknown KEM", lambda d: d["profile"]["agility"]["suites"][1].update(kem="0x" + "00" * 32))
    prof_case("a suite whose name differs from its KEM's", lambda d: d["profile"]["agility"]["suites"][0].update(name="XWing"))
    prof_case("a mandatory suite that is not listed", lambda d: d["profile"]["agility"].update(mandatory_suites=["0x02"]))
    prof_case("a commitment over a form that does not exist", lambda d: d["profile"]["address"]["commitment"].update(over=["meta-v9"]))
    prof_case("a commitment field of the wrong length", lambda d: d["profile"]["address"]["forms"][2]["fields"][0].update(bytes=32))
    prof_case("no binding of the suite id", lambda d: d["profile"]["agility"].pop("binding"))
    prof_case("a member the format does not define", lambda d: d["profile"].update(extra="x"))
    return out


def receiver_cases(kems, w):
    pid = K.profile_id(w)
    known = {K.h2i(s["id"]) for s in w["profile"]["agility"]["suites"]}
    out = []
    for c in json.loads(META_VECTORS.read_text())["cases"]:
        dec = c["decoded"]
        if not dec.get("ok") or not dec.get("suites") or dec.get("skipped_unknown") or dec.get("skipped_unknown_spending_schemes"):
            continue
        b = bytes.fromhex(c["meta"])
        form, vals = K.decode_address(w["profile"], b)
        spending = ([{"id": "0x01", "pk": "0x" + vals["spend_pk"].hex()}] if "spend_pk" in vals
                    else [{"id": f"0x{i:02x}", "pk": "0x" + bytes(k).hex()} for i, k in vals["spending"]])
        suites = [{"id": f"0x{i:02x}", "pk": "0x" + bytes(k).hex()} for i, k in vals["suites"]]
        if any(K.h2i(s["id"]) not in known for s in suites):
            continue
        rdoc = {"descriptor": "receiver/v1", "receiver": {"profile": pid, "suites": suites, "spending": spending,
                                                          "commitment": "0x" + K.commitment(w["profile"], b).hex()}}
        out.append({"case": c["case"], "meta": c["meta"], "form": form, "receiver": rdoc,
                    "commitment_in_meta_address_vectors": c.get("commitment")})
    return out


def build():
    kems, profiles = K.load_kems(), K.load_profiles()
    clean = lambda d: {k: v for k, v in d.items() if not k.startswith("_")}  # noqa: E731
    xw = next(d for d in kems.values() if d["kem"]["name"] == "X-Wing")
    return {
        "header": {
            "what": "vectors of the delivery descriptor draft (erc/erc-delivery-descriptor.md)",
            "encoding": "RFC 8785 (JSON Canonicalization Scheme); id = keccak256 of the UTF-8 bytes of the canonical encoding of the identified part",
            "generator": "erc/assets/delivery-descriptor/vectors.py",
        },
        "kems": [{"file": d["_path"], "name": d["kem"]["name"], "id": kid, "canonical": K.canonical(d["kem"]).decode()}
                 for kid, d in sorted(kems.items(), key=lambda x: x[1]["_path"])],
        "profiles": [{"file": p["_path"], "id": K.profile_id(p), "canonical": K.canonical(p["profile"]).decode()}
                     for _, p in sorted(profiles.items())],
        "same_id": [
            {"what": "X-Wing's kem part, reformatted", "text": reformat(xw["kem"]), "id": K.kem_id(xw)},
            {"what": "the wallet profile's profile part, reformatted", "text": reformat(profiles["wallet"]["profile"]), "id": K.profile_id(profiles["wallet"])},
        ],
        "receivers": receiver_cases(kems, profiles["wallet"]),
        "invalid": [{"case": n, "kind": kind, "document": clean(d)} for n, d, kind in invalid_cases(kems, profiles)],
    }


def evaluate(vec):
    """Run kitlib's rules and the schemas over every descriptor and case of `vec`."""
    kems, profiles = K.load_kems(), K.load_profiles()
    res = {"kems": {}, "profiles": {}, "same_id": [], "receivers": [], "invalid": []}
    for kid, d in sorted(kems.items(), key=lambda x: x[1]["_path"]):
        res["kems"][d["_path"]] = {"rules_failed": [w for ok, w, _ in K.check_kem(kid, d, kems) if not ok], "schema_errors": K.schema_errors(d)}
    for n, p in sorted(profiles.items()):
        res["profiles"][p["_path"]] = {"rules_failed": [w for ok, w, _ in K.check_profile(p, kems) if not ok], "schema_errors": K.schema_errors(p)}
    for s in vec["same_id"]:
        got = "0x" + K.keccak256(K.canonical(json.loads(s["text"]))).hex()
        res["same_id"].append({"what": s["what"], "ok": got == s["id"]})
    for r in vec["receivers"]:
        rules = K.check_receiver(profiles["wallet"], kems, bytes.fromhex(r["meta"]), r["receiver"])
        res["receivers"].append({"case": r["case"], "rules_failed": [w for ok, w, _ in rules if not ok],
                                 "schema_errors": K.schema_errors(r["receiver"]),
                                 "commitment_equals_vector": r["receiver"]["receiver"]["commitment"] == "0x" + (r["commitment_in_meta_address_vectors"] or "")})
    for c in vec["invalid"]:
        d = c["document"]
        if c["kind"] == "kem":
            kid = "0x" + K.keccak256(K.canonical(d["kem"])).hex()
            try:
                failed = [w for ok, w, _ in K.check_kem(kid, d, kems) if not ok]
            except (KeyError, TypeError) as e:
                failed = [f"{type(e).__name__}: {e}"]
        else:
            try:
                failed = [w for ok, w, _ in K.check_profile(d, kems) if not ok]
            except (KeyError, TypeError, StopIteration) as e:
                failed = [f"{type(e).__name__}: {e}"]
        errs = K.schema_errors(d)
        res["invalid"].append({"case": c["case"], "rules_failed": failed, "schema_errors": errs, "rejected": bool(failed or errs)})
    ok = (all(not v["rules_failed"] and not v["schema_errors"] for part in ("kems", "profiles") for v in res[part].values())
          and all(s["ok"] for s in res["same_id"])
          and all(not r["rules_failed"] and not r["schema_errors"] and r["commitment_equals_vector"] for r in res["receivers"])
          and all(c["rejected"] for c in res["invalid"]))
    return ok, res


def sha3(p):
    return hashlib.sha3_256(pathlib.Path(p).read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--record")
    args = ap.parse_args()
    vec = build()
    text = json.dumps(vec, indent=1, ensure_ascii=False) + "\n"
    if args.write:
        (HERE / "vectors.json").write_text(text)
        print(f"wrote {rel(HERE / 'vectors.json')}: {len(vec['kems'])} KEMs, {len(vec['profiles'])} profiles, "
              f"{len(vec['receivers'])} receivers, {len(vec['invalid'])} invalid cases")
        return 0
    same = (HERE / "vectors.json").read_text() == text
    ok, res = evaluate(vec)
    cc = subprocess.run(["node", str(HERE / "crosscheck" / "crosscheck.mjs")], cwd=REPO, capture_output=True, text=True)
    try:
        cross = json.loads(cc.stdout)
    except json.JSONDecodeError:
        cross = {"ok": False, "stdout": cc.stdout[-2000:], "stderr": cc.stderr[-2000:]}
    py_schema_valid = sorted(c["case"] for c in res["invalid"] if not c["schema_errors"])
    validators_agree = py_schema_valid == sorted(cross.get("invalid_schema_valid", [None]))
    all_ok = same and ok and cross.get("ok") is True and validators_agree
    summary = {"vectors_json_is_current": same, "kitlib": ok, "crosscheck": cross.get("ok"),
               "jsonschema_and_ajv_agree_on_the_invalid_cases": validators_agree,
               "kems": len(vec["kems"]), "profiles": len(vec["profiles"]), "receivers": len(vec["receivers"]),
               "invalid_rejected": f"{sum(c['rejected'] for c in res['invalid'])} of {len(res['invalid'])}"}
    print(json.dumps(summary, indent=1))
    if args.record:
        commit = subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO, capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(["git", "status", "--porcelain", "--", "checklist/kitlib.py", "checklist/descriptors", "erc/assets/delivery-descriptor"],
                               cwd=REPO, capture_output=True, text=True).stdout.strip()
        pkg = json.loads((HERE / "crosscheck" / "package.json").read_text())
        rec = {
            "what": "the delivery descriptor draft's vectors and schemas: ids, reformatted copies, receiver's parts under the ERC-5564 profile, "
                    "invalid descriptors; kitlib.py's rules and jsonschema, and an independent JavaScript cross-check",
            "date": datetime.date.today().isoformat(),
            "commit": commit,
            "uncommitted_changes_in_checked_code": dirty.splitlines(),
            "command": "python3 " + " ".join(sys.argv),
            "machine": {"platform": platform.platform(), "python": platform.python_version(), "node": subprocess.run(["node", "--version"], capture_output=True, text=True).stdout.strip()},
            "inputs": {
                "descriptors": {rel(p): sha3(p) for p in sorted((REPO / "checklist" / "descriptors").rglob("*.json"))},
                "schemas": {rel(p): sha3(p) for p in sorted((HERE / "schema").glob("*.json"))},
                "vectors.json": sha3(HERE / "vectors.json"),
                "meta_address_vectors": {rel(META_VECTORS): sha3(META_VECTORS)},
                "jsonschema": importlib.metadata.version("jsonschema"),
                "crosscheck_dependencies": pkg.get("dependencies"),
            },
            "pass": all_ok,
            "summary": summary,
            "ids": {"kems": {v["file"]: v["id"] for v in vec["kems"]}, "profiles": {v["file"]: v["id"] for v in vec["profiles"]}},
            "kitlib": res,
            "crosscheck": cross,
        }
        pathlib.Path(args.record).write_text(json.dumps(rec, indent=1) + "\n")
        print(f"record: {args.record}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
