"""Recompute the public-variable lists in KemImpl/RecipientKey.lean.

Each `<name>_pub` there carries a comment "Inferred from `POLICY` without `KEYS`"; its theorem
names the program. This script runs `CT.Infer.infer` on each (POLICY without KEYS), drops every
array and runs it again on the result, so that a variable loaded only from an array public under
POLICY (a table of constants, say) is dropped too; it then checks that `check .std` accepts the
result in compiled code, and rewrites the lists in place. The lists are only witnesses: the
`_trace` theorems do not mention them.

Usage (from spec/kem, after `lake build`): python3 analysis/recipient_policies.py LAKE [--check]
With --check it writes nothing and exits 1 if a list differs.
"""
import os, re, subprocess, sys, tempfile, textwrap

args = [a for a in sys.argv[1:] if a != "--check"]
lake = args[0] if args else "lake"
path = "KemImpl/RecipientKey.lean"
src = open(path).read()

DEF = re.compile(r"/-- Inferred from `(?P<pol>[^`]+)` without `(?P<keys>[^`]+)`\. -/\n"
                 r"def (?P<id>\w+)_pub : Policy :=\n  ⟨\[\n(?P<list>.*?)\], \[\]⟩\n", re.S)
entries = []
for m in DEF.finditer(src):
    t = re.search(rf"theorem {m['id']}_keySecret(?:_check)? : (?:ConstantTime|check) \.std "
                  rf"{m['id']}_pub \((?P<prog>.*?)\)(?: = true)? :=", src)
    entries.append(dict(m.groupdict(), prog=t["prog"], span=m.span("list")))
imports = [l for l in src.splitlines() if l.startswith("import ")]

lean = imports + ["import CT.Infer", "open CT CT.Infer"]
for e in entries:
    p0 = f"(⟨({e['pol']}).pubVars, ({e['pol']}).pubArrs.filter (!({e['keys']} : List Arr).contains ·)⟩ : Policy)"
    p1 = f"(⟨(infer {p0} ({e['prog']})).pubVars, []⟩ : Policy)"
    q = f"(⟨(infer {p1} ({e['prog']})).pubVars, []⟩ : Policy)"
    lean.append(f'#eval IO.println ("@@{e["id"]} " ++ toString {q}.pubVars ++ " " ++ '
                f'toString (check .std {q} ({e["prog"]})))')
with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
    f.write("\n".join(lean) + "\n")
    tmp = f.name
out = subprocess.run([lake, "env", "lean", tmp], capture_output=True, text=True)
os.unlink(tmp)
if out.returncode != 0:
    sys.exit(out.stdout + out.stderr)

lists = {}
for line in out.stdout.splitlines():
    m = re.match(r"@@(\w+) \[(.*)\] (true|false)$", line.strip())
    if m:
        if m[3] != "true":
            sys.exit(f"{m[1]}: check rejects the inferred policy")
        lists[m[1]] = [x.strip() for x in m[2].split(",") if x.strip()]
assert set(lists) == {e["id"] for e in entries}, "missing output"

for e in sorted(entries, key=lambda e: -e["span"][0]):  # from the end, so spans stay valid
    body = textwrap.fill(", ".join(f'"{v}"' for v in lists[e["id"]]), width=96,
                         initial_indent="    ", subsequent_indent="    ", break_on_hyphens=False)
    src = src[:e["span"][0]] + body + src[e["span"][1]:]
if "--check" in sys.argv:
    if src != open(path).read():
        sys.exit(f"{path}: a list differs from the inferred one; run without --check")
    print(f"{len(entries)} lists as inferred")
else:
    open(path, "w").write(src)
    print(f"{len(entries)} lists written")
