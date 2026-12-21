"""Claims that point at Lean: the `where` entries of the claims of KEM descriptors and of delivery
profiles that name a Lean declaration, as `path#Namespace.declaration`, checked against the Lean
source and the latest axiom record of the declaration's package.

    python3 checklist/leanclaims.py        # prints each claim's declarations and their status

A declaration's status is one of:
- `recorded`: declared in the file named, and listed in the latest axiom record of its package with
  no axiom outside propext, Classical.choice and Quot.sound
- `not in the record yet`: declared in the file named, absent from the latest record, and the file
  changed since that record's commit (and, for spec/vcvio, the package's Axioms.lean prints it), so
  the next run of the record lists it
- `not printed`: declared, absent from the record, and a new run of the record would not list it
  either (the file did not change since the record's commit, or spec/vcvio/Axioms.lean does not
  print it)
- `other axioms`: listed in the record with an axiom outside the standard three
- `missing`: not declared in the file named

A claim fails if a declaration is missing, not printed, or rests on other axioms, and a claim
with status proved-here fails if it names no Lean declaration. `not in the record yet` does not
fail a claim; it is listed so that the record can be run again.

The packages and their records:
- spec/vcvio: `bench/results/*-lean-spec-check*.json` written with `spec/check_spec.py --privacy`,
  key `privacy.axioms` (names without the `PQSAP.` prefix)
- spec/lean: the same records, key `axioms` (names without the `PQSAP.` prefix)
- spec/kem: `bench/results/*-kem-ct-families*.json` (spec/kem/record.py), key `theorems`, each with
  its `theorem`, `module` and `axioms`

Standard library only. The latest record of a kind is the newest by date and by the -N suffix of
its name (no suffix is 1), as audit/check.py orders them.
"""
import json, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent
REPO = ROOT.parent
RESULTS = REPO / "bench" / "results"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FAILING = ("missing", "not printed", "other axioms")

DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s(:{\[]+)")


def declarations(path):
    """The full names of the declarations of a Lean file, by its namespace and section lines."""
    out, scopes, depth = set(), [], 0
    for line in pathlib.Path(path).read_text().splitlines():
        # Block comments, nested as Lean nests them; a line that opens or closes one is skipped.
        opens, closes = line.count("/-"), line.count("-/")
        if depth or opens:
            depth = max(0, depth + opens - closes)
            continue
        s = line.split("--", 1)[0]
        if m := re.match(r"^\s*namespace\s+(\S+)", s):
            scopes.append(("ns", m.group(1)))
        elif m := re.match(r"^\s*(?:noncomputable\s+)?section\b\s*(\S*)", s):
            scopes.append(("sec", m.group(1)))
        elif re.match(r"^\s*mutual\b", s):
            scopes.append(("mutual", ""))
        elif m := re.match(r"^\s*end\b\s*(\S*)\s*$", s):
            name = m.group(1)
            for i in range(len(scopes) - 1, -1, -1):
                if not name or scopes[i][1] == name:
                    del scopes[i:]
                    break
        elif m := DECL.match(s):
            n = m.group(1)
            if n.startswith("_root_."):
                out.add(n[len("_root_."):])
            else:
                ns = [x for k, x in scopes if k == "ns"]
                out.add(".".join(ns + [n]))
    return out


def _order(p):
    m = re.search(r"-(\d+)\.json$", p.name[11:])
    return (p.name[:10], int(m.group(1)) if m else 1)


def latest(pattern, keep=lambda d: True):
    """(path, record) of the newest record matching `pattern` that `keep` accepts."""
    for p in sorted(RESULTS.glob(pattern), key=_order, reverse=True):
        d = json.loads(p.read_text())
        if keep(d):
            return p, d
    return None, None


def _git(*args):
    return subprocess.run(["git", *args], cwd=REPO, capture_output=True, text=True)


def changed_since(commit, path):
    """Whether `path` differs between `commit` and the working tree (True if the commit is unknown)."""
    r = _git("diff", "--quiet", commit, "--", path)
    return r.returncode != 0


class Records:
    """The latest axiom record of each package, loaded once."""

    def __init__(self):
        self.vcvio_path, v = latest("*-lean-spec-check*.json", lambda d: isinstance(d.get("privacy"), dict))
        self.lean_path, l_ = latest("*-lean-spec-check*.json", lambda d: isinstance(d.get("axioms"), dict))
        self.kem_path, k = latest("*-kem-ct-families*.json", lambda d: isinstance(d.get("theorems"), list))
        self.vcvio = {"commit": v["commit"], "axioms": v["privacy"]["axioms"], "checks": v.get("checks", {})} if v else None
        self.lean = {"commit": l_["commit"], "axioms": l_["axioms"], "checks": l_.get("checks", {})} if l_ else None
        self.kem = ({"commit": k["commit"], "theorems": {t["theorem"]: t for t in k["theorems"]}, "pass": k.get("pass")}
                    if k else None)
        printed = (REPO / "spec/vcvio/Axioms.lean").read_text() if (REPO / "spec/vcvio/Axioms.lean").exists() else ""
        self.vcvio_printed = set(re.findall(r"^#print axioms PQSAP\.(\S+)", printed, re.M))

    def paths(self):
        return {"spec/vcvio": rel(self.vcvio_path), "spec/lean": rel(self.lean_path), "spec/kem": rel(self.kem_path)}


def rel(p):
    return str(p.relative_to(REPO)) if p else None


def lean_refs(where):
    """The (path, declaration) pairs of a claim's `where` that name a Lean declaration."""
    out = []
    for w in where or []:
        path, _, decl = w.partition("#")
        if path.endswith(".lean") and decl:
            out.append((path, decl))
    return out


def status(path, decl, recs, cache):
    """One declaration's status and the axioms the record gives it."""
    f = REPO / path
    if not f.exists():
        return "missing", None, "no such file"
    if path not in cache:
        cache[path] = declarations(f)
    if decl not in cache[path]:
        return "missing", None, f"not declared in {path}"
    if path.startswith("spec/vcvio/") or path.startswith("spec/lean/"):
        rec = recs.vcvio if path.startswith("spec/vcvio/") else recs.lean
        key = decl[len("PQSAP."):] if decl.startswith("PQSAP.") else None
        if rec is None or key is None:
            return "missing", None, "outside the PQSAP namespace or no record for the package"
        if key in rec["axioms"]:
            ax = rec["axioms"][key]
            return ("recorded" if set(ax) <= STANDARD else "other axioms"), ax, None
        printed = key in recs.vcvio_printed if path.startswith("spec/vcvio/") else True
        if changed_since(rec["commit"], path) and printed:
            return "not in the record yet", None, f"{path} changed since {rec['commit'][:7]}"
        return "not printed", None, ("spec/vcvio/Axioms.lean does not print it" if not printed
                                     else f"{path} is as it was at {rec['commit'][:7]}")
    if path.startswith("spec/kem/"):
        rec = recs.kem
        if rec is None:
            return "missing", None, "no record for spec/kem"
        module = path[len("spec/kem/"):-len(".lean")].replace("/", ".")
        t = rec["theorems"].get(decl)
        if t is not None:
            if t["module"] != module:
                return "missing", t["axioms"], f"the record has it in {t['module']}"
            return ("recorded" if set(t["axioms"]) <= STANDARD else "other axioms"), t["axioms"], None
        if changed_since(rec["commit"], path):
            return "not in the record yet", None, f"{path} changed since {rec['commit'][:7]}"
        return "not printed", None, f"{path} is as it was at {rec['commit'][:7]}; the record lists theorems only"
    return "missing", None, "not in spec/vcvio, spec/lean or spec/kem"


def check_claims(kems, recs=None, profiles=None):
    """For every claim of every KEM descriptor and of every profile (`profiles`, {name: document};
    the kit's profiles when None): a dict with the KEM or the profile, the property, its status, the
    declarations and their status, and `ok`."""
    recs = recs or Records()
    if profiles is None:
        sys.path.insert(0, str(ROOT))
        import kitlib as K  # noqa: PLC0415
        profiles = K.load_profiles()
    docs = [("kem", d["kem"]["name"], d) for d in sorted(kems.values(), key=lambda d: d["_path"])]
    docs += [("profile", n, d) for n, d in sorted(profiles.items(), key=lambda x: x[1]["_path"])]
    cache, out = {}, []
    for kind, name, d in docs:
        for c in d.get("claims", []):
            refs = lean_refs(c.get("where"))
            decls = []
            for path, decl in refs:
                st, ax, why = status(path, decl, recs, cache)
                decls.append({"path": path, "declaration": decl, "status": st, "axioms": ax, "why": why})
            bad = [x for x in decls if x["status"] in FAILING]
            ok = not bad and (bool(refs) or c.get("status") != "proved-here")
            out.append({kind: name, "descriptor": d["_path"], "property": c.get("property"),
                        **({"suites": c["suites"]} if "suites" in c else {}),
                        "status": c.get("status"), "declarations": decls, "ok": ok,
                        "why": None if ok else ("names no Lean declaration" if not refs else
                                                "; ".join(f"{x['declaration']}: {x['status']}" for x in bad))})
    return out


def label(r):
    """The KEM's name, or `profile NAME`, with the suites a profile's claim covers."""
    if "kem" in r:
        return r["kem"]
    return f"profile {r['profile']}" + (f" (suites {', '.join(r['suites'])})" if r.get("suites") else "")


def summary(results, recs):
    decls = [x for r in results for x in r["declarations"]]
    by = {}
    for x in decls:
        by[x["status"]] = by.get(x["status"], 0) + 1
    pending = sorted({f"{x['path']}#{x['declaration']}" for x in decls if x["status"] == "not in the record yet"})
    return {"records": recs.paths(), "claims": len(results), "claims_failed": [f"{label(r)}: {r['property']}" for r in results if not r["ok"]],
            "declarations": len(decls), "by_status": by, "not_in_the_record_yet": pending}


def main():
    sys.path.insert(0, str(ROOT))
    import kitlib as K  # noqa: PLC0415
    recs = Records()
    res = check_claims(K.load_kems(), recs)
    for r in res:
        print(f"{'ok  ' if r['ok'] else 'FAIL'} {label(r)}: {r['property']} ({r['status']})" + (f"  {r['why']}" if not r["ok"] else ""))
        for x in r["declarations"]:
            print(f"       {x['status']:<22} {x['path']}#{x['declaration']}")
    s = summary(res, recs)
    print(json.dumps(s, indent=1))
    sys.exit(0 if not s["claims_failed"] else 1)


if __name__ == "__main__":
    main()
