"""Checks a protocol's declaration (checklist/declarations/*.toml) against the steps and the kit's record.

    python3 checklist/check.py [DECLARATION.toml ...]     # default: every file in checklist/declarations

A declaration gives each of the fourteen steps a status (met, not-applicable or open), says how,
and names its evidence. It fails when a step is missing or repeated, a status is unknown, `how` is
empty, an evidence path does not exist, or the record it names is missing, was not a kit record,
or did not meet the kit's own expectations (the control failing exactly its targets among them).
For a step the kit tests, measures or reads from descriptors, "met" also needs every check of the
declared adapter or its profile at that step in the record passed, and at least one such check;
where the record has a gap for the step (the adapter could not reach it), the declaration's `gap`
must say how the step is met without the kit, with evidence. The profile the record checked must be
the declared profile as it is now.

It then checks the KEM descriptors' claims (leanclaims.py): every Lean declaration a claim names
must exist in the file named, and be listed in the latest axiom record of its package with no axiom
outside propext, Classical.choice and Quot.sound. A declaration that is declared but not in the
record yet, because its file changed since the record was made, is listed and does not fail.
Standard library only.
"""
import json, pathlib, sys, tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import kitlib as K  # noqa: E402
import leanclaims  # noqa: E402

STATUSES = ("met", "not-applicable", "open")


def check(path):
    errs = []
    d = tomllib.loads(pathlib.Path(path).read_text())
    steps = {s["n"]: s for s in tomllib.loads((K.ROOT / "steps.toml").read_text())["step"]}
    for k in ("protocol", "adapter", "profile", "record"):
        if not d.get(k):
            errs.append(f"no {k}")
    if errs:
        return errs
    rec_path = K.REPO / d["record"]
    if not rec_path.exists():
        return [f"record {d['record']} does not exist"]
    rec = json.loads(rec_path.read_text())
    if "checks" not in rec or "adapters" not in rec:
        return [f"{d['record']} is not a kit record"]
    if not rec.get("all_expectations_met"):
        errs.append(f"{d['record']}: the kit's expectations were not met: {rec.get('expectations')}")
    a = d["adapter"]
    info = rec["adapters"].get(a)
    if info is None:
        return errs + [f"{d['record']} has no adapter {a}"]
    if "aborted" in info:
        errs.append(f"adapter {a} aborted in the record: {info['aborted']}")
    prof = K.REPO / d["profile"]
    p = json.loads(prof.read_text())
    if info.get("profile") != d["profile"]:
        errs.append(f"the record checked {info.get('profile')}, the declaration names {d['profile']}")
    if info.get("profile_id") != K.profile_id(p):
        errs.append(f"{d['profile']} changed since the record ({info.get('profile_id')} then, {K.profile_id(p)} now)")
    pname = f"profile:{pathlib.Path(d['profile']).stem}"
    seen = {}
    for s in d.get("step", []):
        n = s.get("n")
        if n in seen:
            errs.append(f"step {n} declared twice")
        seen[n] = s
        if n not in steps:
            errs.append(f"step {n} is not one of the fourteen")
            continue
        if s.get("status") not in STATUSES:
            errs.append(f"step {n}: status {s.get('status')!r} is not one of {STATUSES}")
        if not str(s.get("how", "")).strip():
            errs.append(f"step {n}: no how")
        for e in s.get("evidence", []):
            if not (K.REPO / e.split("#")[0]).exists():
                errs.append(f"step {n}: evidence {e} does not exist")
        if s.get("status") != "met":
            continue
        kinds = set(steps[n]["kinds"])
        if kinds == {"declared"}:
            if not s.get("evidence"):
                errs.append(f"step {n}: met with no evidence")
            continue
        mine = [c for c in rec["checks"] if c["step"] == n and c["adapter"] in (a, pname)]
        failed = [c["id"] for c in mine if not c["ok"]]
        gaps = [g["what"] for g in rec.get("gaps", []) if g["adapter"] == a and g["step"] == n]
        if failed:
            errs.append(f"step {n}: met, but these checks failed: {failed}")
        if gaps and not (str(s.get("gap", "")).strip() and s.get("evidence")):
            errs.append(f"step {n}: met, but the record has gaps the declaration does not answer: {gaps}")
        if not mine and not gaps:
            errs.append(f"step {n}: met, but the record has no check of {a} at this step")
    for n in steps:
        if n not in seen:
            errs.append(f"step {n} not declared")
    return errs


def main():
    paths = sys.argv[1:] or sorted(str(p) for p in (K.ROOT / "declarations").glob("*.toml"))
    bad = 0
    for p in paths:
        errs = check(p)
        d = tomllib.loads(pathlib.Path(p).read_text())
        counts = {st: sum(s.get("status") == st for s in d.get("step", [])) for st in STATUSES}
        print(f"{'ok  ' if not errs else 'FAIL'} {pathlib.Path(p).name}: " + ", ".join(f"{v} {k}" for k, v in counts.items()))
        for e in errs:
            print(f"     {e}")
        bad += bool(errs)
    recs = leanclaims.Records()
    claims = leanclaims.check_claims(K.load_kems(), recs)
    s = leanclaims.summary(claims, recs)
    failed = [c for c in claims if not c["ok"]]
    print(f"{'ok  ' if not failed else 'FAIL'} lean claims: {s['claims']} claims, {s['declarations']} declarations named, "
          + ", ".join(f"{v} {k}" for k, v in sorted(s["by_status"].items())) + f"; records {s['records']}")
    for c in failed:
        print(f"     {c['descriptor']}: {c['property']}: {c['why']}")
    if s["not_in_the_record_yet"]:
        print(f"     not in the record yet ({len(s['not_in_the_record_yet'])}): " + ", ".join(s["not_in_the_record_yet"]))
    bad += bool(failed)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
