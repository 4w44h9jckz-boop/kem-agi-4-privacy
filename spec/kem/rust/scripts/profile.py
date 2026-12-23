"""Count where kem-ct spends its instructions, against the same programs without value barriers
and against libcrux, and record the counts.

Usage, from the repository root: python3 spec/kem/rust/scripts/profile.py

It builds `examples/profile.rs` (feature `plain`) and, for each of the twelve operations
(ML-KEM-512, ML-KEM-768, ML-KEM-1024 and X-Wing; key generation, encapsulation, decapsulation) and
each build (`barriers`, this crate; `plain`, the same programs without value barriers; `libcrux`),
and for the sixteen operations on prepared keys (`prepare` and `decaps_prepared`, `prepare_ek` and
`encaps_prepared` of each KEM) with `barriers` and `plain`, runs it under valgrind's callgrind with n = 1 and n = 11 calls. The
difference, divided by 10, is the count for one call, with the set-up before the loop cancelled
out.

For `barriers` and `plain` it also splits each call's instructions in the example binary:
- by source: the file of the innermost inlined frame of each instruction (`addr2line -i`): the
  generated code itself, the barrier and index conversion of `src/ct.rs`, the standard
  library's integer operations (`wrapping_add` and the like are functions of `core`, so this is
  the arithmetic itself), its slice indexing (the loads and stores with their bounds checks),
  its range iterator (the loop counters), code with no line information, and the rest
- by section: each instruction goes to the line of the generated file that it was inlined
  into, and each line to the scalar variable it assigns or, for a line that assigns none (an
  array store, a loop header), the last one assigned above it. The variable names carry the
  call path of the Lean program (`M` ML-KEM, then `K`, `E`, `D` for K-PKE's key generation,
  encryption and decryption, `a` for SampleNTT, `ah` for its SHAKE128, `n` NTT, `m` products,
  `r` and `q` PRF and CBD; `Mk`, `Me`, `Md` for ML-KEM inside X-Wing, `X` for X25519, `W` for
  X-Wing's own steps), which gives the sections below. An instruction of a generated function
  with no line number goes to "generated code, no line number"
Instructions outside the binary (the C library's memcpy, malloc and free) are counted by object.

These are instruction counts, not times: they do not depend on the machine's load, but an
instruction can take more or less than a cycle. The timings are in the kem-ct-rust record.
Writes bench/results/<date>-kem-ct-profile.json. Run it on a committed tree: the record names the
commit at the end of the run.
"""
import collections, hashlib, json, os, pathlib, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[4]
CRATE = ROOT / "spec" / "kem" / "rust"
sys.path.insert(0, str(ROOT / "bench" / "data"))
from _snapshot import write_snapshot  # noqa: E402

KEMS, OPS, BUILDS = ["mlkem512", "mlkem768", "mlkem1024", "xwing"], ["keygen", "encaps", "decaps"], ["barriers", "plain", "libcrux"]
# operations on prepared keys: libcrux has none
PREP_OPS, PREP_BUILDS = ["prepare", "decaps_prepared", "prepare_ek", "encaps_prepared"], ["barriers", "plain"]
N_LO, N_HI = 1, 11
BIN = CRATE / "target" / "release" / "examples" / "profile"
BIN_REAL = os.path.realpath(BIN)
GEN = re.compile(r"(?:src/gen|out/plain)/(mlkem512|mlkem768|mlkem1024|xwing)\.rs$")


def first(cmd):
    return subprocess.run(cmd, capture_output=True, text=True).stdout.strip().splitlines()[0]


b = subprocess.run(["cargo", "build", "--release", "--features", "plain", "--example", "profile"],
                   cwd=CRATE, capture_output=True, text=True)
if b.returncode != 0:
    sys.exit(b.stderr[-3000:])


def callgrind(build, kem, op, n, out):
    p = subprocess.run(["valgrind", "--tool=callgrind", f"--callgrind-out-file={out}", "--dump-instr=yes",
                        "--compress-pos=no", "--compress-strings=no", str(BIN), build, kem, op, str(n)],
                       capture_output=True, text=True)
    if p.returncode != 0:
        sys.exit(f"callgrind failed on {build} {kem} {op} {n}:\n{p.stderr[-2000:]}")


def parse(path):
    """Total Ir, self Ir per instruction address in the example binary, self Ir per other
    object, and the functions with any cost."""
    total, addr, objs, fns = None, collections.Counter(), collections.Counter(), set()
    obj = fn = None
    skip = False
    with open(path) as fh:
        for l in fh:
            if l.startswith("ob="):
                obj = os.path.realpath(l[3:].strip())
            elif l.startswith("fn="):
                fn = l[3:].strip()
            elif l.startswith("calls="):
                skip = True
            elif l.startswith(("summary:", "totals:")):
                total = int(l.split()[1])
            elif l.startswith("0x") or l[:1].isdigit():
                if skip:
                    skip = False
                    continue
                parts = l.split()
                ir = int(parts[-1])
                if obj == BIN_REAL:
                    addr[int(parts[0], 16)] += ir
                else:
                    objs[pathlib.Path(obj).name] += ir
                if ir:
                    fns.add(fn)
    return total, addr, objs, fns


def ml_section(sub):
    """Section of an ML-KEM variable, its operation prefix removed. SampleNTT's names are those
    of `genMatrixS` (`KemImpl/MLKEM/Sample.lean`): `h`, `S`, `C`, `B`, `p` its SHAKE128, sponge,
    output block, input and the copy of rho; `x`, `y`, `r`, `s` the compaction rounds and the
    copy of the first 256 slots; the rest the candidates and their slots, and the rare branch."""
    if sub[:1] in ("K", "E", "D"):
        s = sub[1:]
        if s.startswith("a"):
            t = s[1:]
            if t[:1] in ("h", "S", "C", "B", "p"):
                return "Â: SHAKE128"
            if t in ("x", "y", "r", "s"):
                return "Â: compaction of the accepted candidates"
            return "Â: candidates from the SHAKE128 output"
        if s.startswith("n"):
            return "NTT and inverse NTT"
        if s.startswith("m"):
            return "products in the NTT domain"
        if s.startswith(("r", "q")):
            return "PRF and CBD noise"
        return "K-PKE: encode, decode, compress, add, copies"
    if sub.startswith("H"):
        return "G, H and J (SHA3, SHAKE256)"
    if sub in ("Z", "G"):
        return "NTT tables"
    if sub.startswith(("q", "eq", "v", "c2")):
        return "decapsulation: compare and select"
    return "ML-KEM: copies and buffers"


def section(kem, ident):
    if kem != "xwing":
        return ml_section(ident[1:]) if ident.startswith("M") else "other"
    if ident.startswith(("Xk_", "Xd_", "Xe_", "Xs_")):
        return "X25519"
    if ident.startswith("WH"):
        return "X-Wing: SHAKE256 expansion and SHA3-256 combiner"
    if ident.startswith("W"):
        return "X-Wing: copies and buffers"
    if ident[:2] in ("Mk", "Me", "Md"):
        return ml_section(ident[2:])
    return "other"


def part(kem, op, ident):
    """For X-Wing, which component a variable belongs to."""
    if kem != "xwing":
        return None
    if op == "prepare" and ident.startswith("Md"):
        return "ML-KEM-768's matrix for decapsulation"
    if op == "prepare_ek" and ident.startswith("Me"):
        return "ML-KEM-768's matrix for encapsulation"
    return {"Mk": "ML-KEM-768 key generation", "Me": "ML-KEM-768 encapsulation",
            "Md": "ML-KEM-768 decapsulation", "Xk": "X25519 (public key)", "Xd": "X25519 (shared secret)",
            "Xe": "X25519 (ephemeral key)", "Xs": "X25519 (shared secret)"}.get(ident[:2], "X-Wing's own steps")


_text, _owner = {}, {}


def line_owner(path, n):
    """(function, identifier) for line n of a generated file: the function it is in, and the
    scalar variable the line assigns or, failing that, the last one assigned above it."""
    if path not in _text:
        t = pathlib.Path(path).read_text().splitlines()
        fn, last, owners = None, "?", []
        for l in t:
            m = re.match(r"pub\(crate\) fn (\w+)", l)
            if m:
                fn, last = m.group(1), "?"
            a = re.match(r"\s*v_([A-Za-z0-9_]+) = ", l)
            if a:
                last = a.group(1)
            owners.append((fn, last))
        _text[path] = owners
    return _text[path][n - 1]


def source_kind(frame_file):
    f = frame_file
    if GEN.search(f):
        return "generated code"
    if f == "??":
        return "no line information"
    if f.endswith("src/ct.rs") or f.endswith("plain_gen.rs"):
        return "barrier and index conversion (src/ct.rs)"
    if "/slice/" in f or f.endswith("/index.rs"):
        return "array loads and stores with bounds checks (core::slice)"
    if "uint_macros" in f or "/num/" in f or "/ops/" in f:
        return "integer operations (core::num)"
    if f.endswith("iter/range.rs") or f.endswith("core/src/cmp.rs"):
        return "loop counters (core::iter::range)"
    return "other: src/lib.rs, wiping, allocation"


GEN_FN = re.compile(r"kem_ct::(?:plain_)?gen::(mlkem512|mlkem768|mlkem1024|xwing)::(\w+)")


MAIN_FN = {"keygen": "keygen", "encaps": "encaps", "decaps": "decaps", "prepare": "prepare",
           "decaps_prepared": "decaps_prepared", "prepare_ek": "prepare_ek",
           "encaps_prepared": "encaps_prepared"}


def main_fn(kem, op):
    """The printed function an operation runs: ML-KEM's `prepare_ek` calls the printed `prepare`
    (`prepareEkProg_eq`), X-Wing's its own `prepare_ek`."""
    return "prepare" if op == "prepare_ek" and kem != "xwing" else MAIN_FN[op]


runs, all_addrs, deltas = {}, set(), {}
with tempfile.TemporaryDirectory() as tmp:
    for kem in KEMS:
        for op in OPS + PREP_OPS:
            for build in (BUILDS if op in OPS else PREP_BUILDS):
                res = []
                for n in (N_LO, N_HI):
                    out = os.path.join(tmp, f"cg.{build}.{kem}.{op}.{n}")
                    callgrind(build, kem, op, n, out)
                    res.append(parse(out))
                    os.unlink(out)
                (t1, a1, o1, f1), (t2, a2, o2, f2) = res
                d_addr = {k: (a2[k] - a1.get(k, 0)) / (N_HI - N_LO) for k in a2 if a2[k] != a1.get(k, 0)}
                d_obj = {k: (o2[k] - o1.get(k, 0)) / (N_HI - N_LO) for k in o2 if o2[k] != o1.get(k, 0)}
                runs[(kem, op, build)] = {"per_call": (t2 - t1) / (N_HI - N_LO), "obj": d_obj,
                                          "avx2_functions": sorted((f for f in f2 if f and "libcrux" in f and "avx2" in f), key=len)}
                deltas[(kem, op, build)] = d_addr
                all_addrs.update(d_addr)
                print(f"{kem} {op} {build}: {runs[(kem, op, build)]['per_call']:.0f} instructions per call")

# one addr2line pass over every address seen
ks = sorted(all_addrs)
r = subprocess.run(["addr2line", "-a", "-i", "-f", "-C", "-e", str(BIN)], input="\n".join(hex(k) for k in ks),
                   capture_output=True, text=True).stdout.splitlines()
# per address, its inlined frames from the innermost out: (function, file, line or None)
chains, cur, i = {}, None, 0
while i < len(r):
    if r[i].startswith("0x"):
        cur = int(r[i], 16)
        chains[cur] = []
        i += 1
        continue
    func, loc = r[i], r[i + 1]
    file, _, ln = loc.rpartition(":")
    m = re.match(r"\d+", ln)
    chains[cur].append((func, file or "??", int(m.group()) if m and int(m.group()) else None))
    i += 2

results = {}
for (kem, op, build), run in runs.items():
    entry = {"instructions_per_call": round(run["per_call"])}
    entry["outside_the_binary"] = {k: round(v) for k, v in sorted(run["obj"].items(), key=lambda x: -x[1]) if abs(v) >= 1}
    if build == "libcrux":
        entry["libcrux_avx2_functions_that_ran"] = {"count": len(run["avx2_functions"]),
                                                    "shortest_names": run["avx2_functions"][:3]}
    else:
        by_source, by_section, by_part = collections.Counter(), collections.Counter(), collections.Counter()
        for k, ir in deltas[(kem, op, build)].items():
            frames = chains.get(k, [])
            by_source[source_kind(frames[0][1]) if frames else "no line information"] += ir
            g = next(((p, n) for _, p, n in frames if GEN.search(p) and n), None)
            if g is None:
                gf = next((GEN_FN.search(f) for f, _, _ in reversed(frames) if GEN_FN.search(f)), None)
                if gf is None:
                    by_section["outside the generated code: src/lib.rs, allocation"] += ir
                elif gf.group(2) != main_fn(kem, op) or gf.group(1) != kem:
                    by_section[f"{gf.group(1)}::{gf.group(2)}"] += ir
                else:
                    by_section["generated code, no line number"] += ir
                continue
            fn, ident = line_owner(g[0], g[1])
            stem = GEN.search(g[0]).group(1)
            if fn != main_fn(kem, op) or stem != kem:
                by_section[f"{stem}::{fn}"] += ir
                continue
            by_section[section(kem, ident)] += ir
            pt = part(kem, op, ident)
            if pt:
                by_part[pt] += ir
        entry["in_the_binary_by_source"] = {k: round(v) for k, v in by_source.most_common()}
        entry["in_the_binary_by_section"] = {k: round(v) for k, v in by_section.most_common()}
        if by_part:
            entry["xwing_parts"] = {k: round(v) for k, v in by_part.most_common()}
    results.setdefault(kem, {}).setdefault(op, {})[build] = entry

ratios = {f"{kem} {op}": {"barriers_over_plain": round(results[kem][op]["barriers"]["instructions_per_call"]
                                                      / results[kem][op]["plain"]["instructions_per_call"], 2),
                          "barriers_over_libcrux": round(results[kem][op]["barriers"]["instructions_per_call"]
                                                         / results[kem][op]["libcrux"]["instructions_per_call"], 1)}
          for kem in KEMS for op in OPS}
# what decapsulation and encapsulation on a prepared key cost, against decapsulation and encapsulation
prepared_ratios = {kem: {f"{p}_over_{o}_{b}": round(results[kem][p][b]["instructions_per_call"]
                                                    / results[kem][o][b]["instructions_per_call"], 3)
                         for p, o in [("decaps_prepared", "decaps"), ("encaps_prepared", "encaps")]
                         for b in PREP_BUILDS} for kem in KEMS}

cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "")
flags = next((l.split(":", 1)[1].split() for l in open("/proc/cpuinfo") if l.startswith("flags")), [])
gen = {f: hashlib.sha3_256((CRATE / "src" / "gen" / f).read_bytes()).hexdigest()
       for f in ("mlkem512.rs", "mlkem768.rs", "mlkem1024.rs", "xwing.rs")}
path = write_snapshot("kem-ct-profile", {
    "what": "instructions per call of kem-ct (default build, value barriers), the same programs without "
            "barriers (feature plain) and libcrux, counted with callgrind as the difference between 11 "
            "calls and 1; for kem-ct, where they go, by source and by section of the generated programs; "
            "and kem-ct's prepare and decaps_prepared (decapsulation on a prepared key) and prepare_ek and "
            "encaps_prepared (encapsulation on a prepared key), which libcrux does not have",
    "versions": {"rustc": first(["rustc", "--version"]), "valgrind": first(["valgrind", "--version"]),
                 "libcrux-ml-kem": "0.0.12", "libcrux-kem": "0.0.11"},
    "cpu": cpu, "cpu_flags": {f: f in flags for f in ("avx2", "bmi2", "adx", "avx512f")},
    "example_sha3_256": hashlib.sha3_256((CRATE / "examples" / "profile.rs").read_bytes()).hexdigest(),
    "generated_files_sha3_256": gen,
    "method": "valgrind --tool=callgrind --dump-instr=yes; per call = (Ir(n=11) - Ir(n=1)) / 10. Sections: "
              "each instruction of the binary goes to the generated line it was inlined into "
              "(addr2line -i), each line to the variable it assigns or the last one above it, and the "
              "variable's prefix to a section (see scripts/profile.py). An instruction can take more or "
              "less than a cycle, so these are not times",
    "results": results, "ratios": ratios, "prepared_ratios": prepared_ratios,
    "not_shown": ["time: see the kem-ct-rust record for timings",
                  "libcrux's own breakdown",
                  "lines that assign no scalar go to the scalar assigned last above them, so array "
                  "stores, loop headers and closing braces join the section before them",
                  "the split by source names the innermost inlined function, which is not always "
                  "the cause: the moves and reloads that a barrier forces can carry another line"],
})
print(path)
