import XCheck

/-!
# `xcheck`: our FIPS 203 against Axiom's, on the same inputs

For ML-KEM-512, -768 and -1024 it runs both specifications on every input and compares their
outputs byte for byte, one row per function and kind of input:

- key generation from `(d, z)`: ours against their `KeyGen_internal`
- encapsulation from `(ek, m)` with the check of §7.2: ours against their `Encaps`, on keys
  that pass the check and on keys that fail it (a value of `t̂` at least `q`, wrong lengths)
- Algorithm 17 alone: ours against the lines in `XCheck.lean` over their `KPKE.Encrypt`
- decapsulation with the checks of §7.3: ours against their `Decaps`, on valid ciphertexts, on
  changed ciphertexts (the implicit-rejection path) and on inputs that must be rejected (wrong
  lengths of `c` or `dk`, a changed `H(ek)` or a changed `ek` inside `dk`)
- the checks alone: ours `checkEncapsKey` and `checkDecapsInput` against their
  `checkEncapsulationKey` and `checkDecapsulationInput`

The inputs: the liboqs 0.16.0 and NIST ACVP ML-KEM vectors that spec/kem's `check-mlkem`
reads, a few edge cases, and `--count` inputs drawn from a fixed seed (`XCheck.derive`). Where
an input has a known answer (a vector's output, the encapsulated `K` for a valid ciphertext,
`J(z ‖ c)` for a changed one, a rejection), each specification is also compared with it.

Usage (from spec/xcheck): `.lake/build/bin/xcheck [--vectors DIR] [--count N] [--json FILE]`.
`DIR` holds `out/ML-KEM-*.json` (spec/kem/vectors/gen_kem.sh) and `acvp/` (the ACVP-Server
internalProjection files); the default is `../kem/vectors/data`. Exit status 1 on any
difference or wrong known answer.
-/

open KemSpec XCheck Lean

namespace XCheck

/-- Where an input comes from: `liboqs`, `acvp`, `edge` or `seed`, and which one. -/
abbrev Src := String × String

structure Row where
  name : String
  n : Nat := 0
  agree : Nat := 0
  /-- Inputs both specifications rejected. -/
  rejected : Nat := 0
  sources : List (String × Nat) := []
  /-- Inputs with a known answer, and how many each specification gave. -/
  expN : Nat := 0
  expOurs : Nat := 0
  expTheirs : Nat := 0
  oursNs : Nat := 0
  theirsNs : Nat := 0
  first : Option String := none
  firstExp : Option String := none
  deriving Inhabited

def Row.ok (r : Row) : Bool := r.agree == r.n && r.expOurs == r.expN && r.expTheirs == r.expN

def rKeyGen : Nat := 0
def rEncaps : Nat := 1
def rEncapsBad : Nat := 2
def rAlg17 : Nat := 3
def rDecaps : Nat := 4
def rDecapsIR : Nat := 5
def rDecapsBad : Nat := 6
def rEkCheck : Nat := 7
def rDkCheck : Nat := 8

def rowNames : Array String :=
  #["keygen", "encaps", "encaps, key rejected", "encaps_internal (Alg. 17 over their K-PKE)",
    "decaps, valid ciphertext", "decaps, implicit rejection", "decaps, input rejected",
    "ek check (7.2)", "dk and c check (7.3)"]

def showOut : Out → String
  | none => "none (rejected)"
  | some [] => "accepted"
  | some l => " ".intercalate (l.map toHex)

def describe (src : Src) (input : List (String × ByteArray)) (o a : Out) (exp : Option Out) :
    String :=
  s!"{src.1} {src.2}: " ++ ", ".intercalate (input.map fun (k, v) => s!"{k} = {toHex v}") ++
    s!"\n    ours:     {showOut o}\n    theirs:   {showOut a}" ++
    (match exp with | some e => s!"\n    expected: {showOut e}" | none => "")

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  if l.any (·.1 == k) then l.map fun (a, n) => (a, if a == k then n + 1 else n)
  else l ++ [(k, 1)]

def Row.add (r : Row) (src : Src) (input : List (String × ByteArray)) (o a : Out)
    (exp : Option Out) (tO tA : Nat) : Row :=
  let same := o == a
  let expOk := fun x => exp.all (· == x)
  { r with
    n := r.n + 1
    agree := r.agree + (if same then 1 else 0)
    rejected := r.rejected + (if same && o.isNone then 1 else 0)
    sources := bump r.sources src.1
    expN := r.expN + (if exp.isSome then 1 else 0)
    expOurs := r.expOurs + (if exp.isSome && expOk o then 1 else 0)
    expTheirs := r.expTheirs + (if exp.isSome && expOk a then 1 else 0)
    oursNs := r.oursNs + tO
    theirsNs := r.theirsNs + tA
    first := if r.first.isNone && !same then some (describe src input o a exp) else r.first
    firstExp := if r.firstExp.isNone && !(expOk o && expOk a) then
      some (describe src input o a exp) else r.firstExp }

/-- Run `f ()` and measure it in nanoseconds. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

structure Ctx where
  p : Pair
  rows : IO.Ref (Array Row)

/-- Run both specifications on one input, add the result to `row`, and return ours. -/
def Ctx.run (cx : Ctx) (row : Nat) (src : Src) (input : List (String × ByteArray))
    (ours theirs : Unit → Out) (exp : Option Out := none) : IO Out := do
  let (o, tO) ← timed ours
  let (a, tA) ← timed theirs
  cx.rows.modify fun rs => rs.modify row fun r => r.add src input o a exp tO tA
  return o

def Ctx.keyGen (cx : Ctx) (src : Src) (d z : ByteArray) (exp : Option Out := none) : IO Out :=
  cx.run rKeyGen src [("d", d), ("z", z)] (fun _ => Ours.keyGen cx.p d z)
    (fun _ => Theirs.keyGen cx.p d z) exp

/-- On a key that passes §7.2: `Encaps` both ways, Algorithm 17 both ways, and the key check. -/
def Ctx.encaps (cx : Ctx) (src : Src) (ek m : ByteArray) (exp : Option Out := none) : IO Out := do
  let input := [("ek", ek), ("m", m)]
  let o ← cx.run rEncaps src input (fun _ => Ours.encaps cx.p ek m)
    (fun _ => Theirs.encaps cx.p ek m) exp
  let _ ← cx.run rAlg17 src input (fun _ => Ours.encapsInternal cx.p ek m)
    (fun _ => Theirs.encapsAlg17 cx.p ek m) exp
  let _ ← cx.run rEkCheck src [("ek", ek)] (fun _ => Ours.ekCheck cx.p ek)
    (fun _ => Theirs.ekCheck cx.p ek) (some (some []))
  return o

/-- On a key that fails §7.2: `Encaps` both ways and the key check, both of which must reject. -/
def Ctx.encapsBad (cx : Ctx) (src : Src) (ek m : ByteArray) : IO Unit := do
  let _ ← cx.run rEncapsBad src [("ek", ek), ("m", m)] (fun _ => Ours.encaps cx.p ek m)
    (fun _ => Theirs.encaps cx.p ek m) (some none)
  let _ ← cx.run rEkCheck src [("ek", ek)] (fun _ => Ours.ekCheck cx.p ek)
    (fun _ => Theirs.ekCheck cx.p ek) (some none)

/-- `Decaps` both ways, and the checks of §7.3, which must reject in row `rDecapsBad` and accept
in the others. -/
def Ctx.decaps (cx : Ctx) (row : Nat) (src : Src) (dk c : ByteArray) (exp : Option Out := none) :
    IO Unit := do
  let input := [("dk", dk), ("c", c)]
  let _ ← cx.run row src input (fun _ => Ours.decaps cx.p dk c) (fun _ => Theirs.decaps cx.p dk c)
    exp
  let _ ← cx.run rDkCheck src input (fun _ => Ours.dkCheck cx.p dk c)
    (fun _ => Theirs.dkCheck cx.p dk c) (some (if row == rDecapsBad then none else some []))

/-! ## The inputs -/

/-- liboqs 0.16.0 (`out/ML-KEM-*.json`): `keygen_rand` is `d ‖ z`, `encaps_rand` is `m`. -/
def liboqs (cx : Ctx) (dir : System.FilePath) : IO Unit := do
  let j ← loadJson (dir / "out" / s!"{cx.p.ours.name}.json")
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  for (vj, i) in vs.zipIdx do
    let kr ← IO.ofExcept (Json.hexList vj "keygen_rand")
    let er ← IO.ofExcept (Json.hexList vj "encaps_rand")
    let f := fun k => IO.ofExcept (Json.hexField vj k)
    let (pk, sk, ct, ss, ctBad, ssBad) := (← f "pk", ← f "sk", ← f "ct", ← f "ss", ← f "ct_bad",
      ← f "ss_bad")
    let src : Src := ("liboqs", s!"vector {i}")
    let _ ← cx.keyGen src (kr[0]!.extract 0 32) (kr[0]!.extract 32 64) (some (some [pk, sk]))
    let _ ← cx.encaps src pk er[0]! (some (some [ss, ct]))
    cx.decaps rDecaps src sk ct (some (some [ss]))
    cx.decaps rDecapsIR src sk ctBad (some (some [ssBad]))

def groupsFor (cx : Ctx) (j : Json) : IO (Array Json) := do
  let gs ← IO.ofExcept (j.getObjValAs? (Array Json) "testGroups")
  gs.filterM fun g => return (← IO.ofExcept (g.getObjValAs? String "parameterSet")) == cx.p.ours.name

/-- NIST ACVP-Server (`acvp/keyGen.internalProjection.json`,
`acvp/encapDecap.internalProjection.json`). The key-check groups give a key and the expected
verdict; each key is also run through `Encaps` (with `m`) or `Decaps` (with `c = 0`). -/
def acvp (cx : Ctx) (dir : System.FilePath) (m : ByteArray) : IO Unit := do
  for g in ← groupsFor cx (← loadJson (dir / "acvp" / "keyGen.internalProjection.json")) do
    for t in ← IO.ofExcept (g.getObjValAs? (Array Json) "tests") do
      let f := fun k => IO.ofExcept (Json.hexField t k)
      let tc ← IO.ofExcept (t.getObjValAs? Nat "tcId")
      let _ ← cx.keyGen ("acvp", s!"keyGen tcId {tc}") (← f "d") (← f "z")
        (some (some [← f "ek", ← f "dk"]))
  for g in ← groupsFor cx (← loadJson (dir / "acvp" / "encapDecap.internalProjection.json")) do
    let fn ← IO.ofExcept (g.getObjValAs? String "function")
    for t in ← IO.ofExcept (g.getObjValAs? (Array Json) "tests") do
      let f := fun k => IO.ofExcept (Json.hexField t k)
      let tc ← IO.ofExcept (t.getObjValAs? Nat "tcId")
      let src : Src := ("acvp", s!"{fn} tcId {tc}")
      let passed := (t.getObjValAs? Bool "testPassed").toOption.getD true
      match fn with
      | "encapsulation" => let _ ← cx.encaps src (← f "ek") (← f "m") (some (some [← f "k", ← f "c"]))
      | "decapsulation" =>
        cx.decaps (if passed then rDecaps else rDecapsIR) src (← f "dk") (← f "c") (some (some [← f "k"]))
      | "encapsulationKeyCheck" =>
        if passed then let _ ← cx.encaps src (← f "ek") m else cx.encapsBad src (← f "ek") m
      | "decapsulationKeyCheck" =>
        cx.decaps (if passed then rDecapsIR else rDecapsBad) src (← f "dk") (bytes cx.p.ours.ctLen 0)
          (if passed then none else some none)
      | _ => throw (IO.userError s!"unknown ACVP function {fn}")

/-- A few inputs at the edges: keys whose `t̂` is all 0 or all `q − 1`, keys with one value
`q` or `2^12 − 1`, empty inputs, ciphertexts of all-0 or all-1 bytes, and a `dk` whose `ŝ`
bytes are all `0xff`, so that every value decodes to `4095 mod q`. -/
def edge (cx : Ctx) : IO Unit := do
  let p := cx.p.ours
  let b := derive cx.p "edge"
  let (d, z, m) := (b.extract 0 32, b.extract 32 64, b.extract 64 96)
  let src : String → Src := fun s => ("edge", s)
  let some [ek, dk] ← cx.keyGen (src "key") d z | throw (IO.userError s!"{p.name}: edge key")
  let t := 384 * p.k
  let ρ := ek.extract t p.ekLen
  let _ ← cx.encaps (src "t̂ all 0") (bytes t 0 ++ ρ) m
  let _ ← cx.encaps (src "t̂ all 3328")
    ((List.range (256 * p.k)).foldl (fun e j => setCoeff12 e j 3328) ek) m
  cx.encapsBad (src "t̂[0] = 3329") (setCoeff12 ek 0 3329) m
  cx.encapsBad (src s!"t̂[{256 * p.k - 1}] = 4095") (setCoeff12 ek (256 * p.k - 1) 4095) m
  cx.encapsBad (src "t̂ all 4095") (bytes t 0xff ++ ρ) m
  cx.encapsBad (src "ek empty") .empty m
  let some [K, c] ← cx.encaps (src "key") ek m | throw (IO.userError s!"{p.name}: edge encaps")
  cx.decaps rDecaps (src "key") dk c (some (some [K]))
  cx.decaps rDecapsIR (src "c all 0") dk (bytes p.ctLen 0)
  cx.decaps rDecapsIR (src "c all 0xff") dk (bytes p.ctLen 0xff)
  cx.decaps rDecapsIR (src "ŝ bytes all 0xff") (bytes t 0xff ++ dk.extract t p.dkLen) c
  let ekBad := setCoeff12 ek 0 3329
  cx.decaps rDecapsIR (src "dk holds ek with t̂[0] = 3329 and its H")
    (dk.extract 0 t ++ ekBad ++ MLKEM.H ekBad ++ z) c (some (some [MLKEM.J (z ++ c)]))
  cx.decaps rDecapsBad (src "c empty") dk .empty (some none)
  cx.decaps rDecapsBad (src "dk and c empty") .empty .empty (some none)
  cx.decaps rDecapsBad (src "dk and c swapped") c dk (some none)

/-- `count` inputs from `derive`: a key pair from `(d, z)`, an encapsulation with `m`, its
decapsulation, and changed inputs chosen by bytes 96–127 (`f`): a changed byte of `c`; a value
of `t̂` set to at least `q`, in `ek` and in a `dk` whose `H(ek)` is made to match; `ek`, `c` and
`dk` one byte short or long; a changed byte of `H(ek)` or of `ek` inside `dk`. -/
def seeded (cx : Ctx) (count : Nat) : IO Unit := do
  let p := cx.p.ours
  for i in [0:count] do
    let b := derive cx.p (toString i)
    let (d, z, m, f) := (b.extract 0 32, b.extract 32 64, b.extract 64 96, b.extract 96 128)
    let src : String → Src := fun s => ("seed", s!"{i}{s}")
    let some [ek, dk] ← cx.keyGen (src "") d z | throw (IO.userError s!"{p.name} seed {i}: keygen")
    let some [K, c] ← cx.encaps (src "") ek m | throw (IO.userError s!"{p.name} seed {i}: encaps")
    cx.decaps rDecaps (src "") dk c (some (some [K]))
    let j := u16 f 0 % p.ctLen
    let c' := flip c j (nz f 2)
    cx.decaps rDecapsIR (src s!", c[{j}] changed") dk c' (some (some [MLKEM.J (z ++ c')]))
    let j := u16 f 3 % (256 * p.k)
    let v := 3329 + f[5]!.toNat % 767
    let ekBad := setCoeff12 ek j v
    cx.encapsBad (src s!", t̂[{j}] = {v}") ekBad m
    -- §7.3 does not check ek's modulus: the key is accepted, and re-encryption rejects c
    cx.decaps rDecapsIR (src s!", dk holds ek with t̂[{j}] = {v} and its H")
      (dk.extract 0 (384 * p.k) ++ ekBad ++ MLKEM.H ekBad ++ z) c (some (some [MLKEM.J (z ++ c)]))
    cx.encapsBad (src ", ek one byte short") (ek.extract 0 (p.ekLen - 1)) m
    cx.encapsBad (src ", ek one byte long") (ek.push f[6]!) m
    cx.decaps rDecapsBad (src ", c one byte short") dk (c.extract 0 (p.ctLen - 1)) (some none)
    cx.decaps rDecapsBad (src ", c one byte long") dk (c.push f[7]!) (some none)
    cx.decaps rDecapsBad (src ", dk one byte short") (dk.extract 0 (p.dkLen - 1)) c (some none)
    cx.decaps rDecapsBad (src ", dk one byte long") (dk.push f[8]!) c (some none)
    let j := 768 * p.k + 32 + f[9]!.toNat % 32
    cx.decaps rDecapsBad (src s!", dk[{j}] changed (in H(ek))") (flip dk j (nz f 10)) c (some none)
    let j := 384 * p.k + u16 f 11 % p.ekLen
    cx.decaps rDecapsBad (src s!", dk[{j}] changed (in ek)") (flip dk j (nz f 13)) c (some none)
    if (i + 1) % 250 == 0 then IO.eprintln s!"{p.name}: {i + 1}/{count} seeded inputs"

def checkPair (p : Pair) (dir : System.FilePath) (count : Nat) : IO (Array Row) := do
  let rows ← IO.mkRef (rowNames.map fun n => ({ name := n } : Row))
  let cx : Ctx := ⟨p, rows⟩
  liboqs cx dir
  acvp cx dir ((derive p "acvp").extract 0 32)
  edge cx
  seeded cx count
  rows.get

/-! ## Output -/

/-- Mean time per call in milliseconds, to 0.01 ms. -/
def ms (ns calls : Nat) : String :=
  if calls == 0 then "-" else
  let h := (ns / calls + 5000) / 10000
  let frac := toString (h % 100)
  s!"{h / 100}.{if frac.length < 2 then "0" ++ frac else frac} ms"

def Row.line (r : Row) (pname : String) : String :=
  let srcs := ", ".intercalate (r.sources.map fun (k, n) => s!"{k} {n}")
  let rej := if r.rejected > 0 then s!", {r.rejected} rejected by both" else ""
  let exp := if r.expN > 0 then
    s!"; known answers: ours {r.expOurs}/{r.expN}, theirs {r.expTheirs}/{r.expN}" else ""
  s!"{if r.ok then "PASS" else "FAIL"} {pname} {r.name}: {r.agree}/{r.n} agree ({srcs}){rej}{exp}; " ++
    s!"per call ours {ms r.oursNs r.n}, theirs {ms r.theirsNs r.n}"

def Row.json (r : Row) (pname : String) : Json :=
  let opt : Option String → Json := fun o => match o with | some s => toJson s | none => Json.null
  Json.mkObj [
    ("parameter_set", toJson pname), ("function", toJson r.name), ("inputs", toJson r.n),
    ("agree", toJson r.agree), ("rejected_by_both", toJson r.rejected),
    ("sources", Json.mkObj (r.sources.map fun (k, n) => (k, toJson n))),
    ("known_answers", Json.mkObj [("inputs", toJson r.expN), ("ours", toJson r.expOurs),
      ("theirs", toJson r.expTheirs)]),
    ("ours_ns_total", toJson r.oursNs), ("theirs_ns_total", toJson r.theirsNs),
    ("ours_us_per_call", toJson (r.oursNs / max r.n 1 / 1000)),
    ("theirs_us_per_call", toJson (r.theirsNs / max r.n 1 / 1000)),
    ("first_difference", opt r.first), ("first_wrong_known_answer", opt r.firstExp),
    ("pass", toJson r.ok)]

/-! ## The record -/

def cmdOut (cmd : String) (args : Array String) : IO String := do
  let o ← IO.Process.output { cmd, args }
  return o.stdout.trimAscii.toString

def sha3File (path : System.FilePath) : IO String := do
  return toHex (Keccak.sha3_256 ⟨(← IO.FS.readBinFile path).data⟩)

/-- Whether every file the lock lists has its sha256 in `.deps/lean-openssl`, and the checkout
is at the lock's commit. -/
def checkoutMatchesLock (here : System.FilePath) (lock : Json) : IO Bool := do
  let dest := here / ".deps" / "lean-openssl"
  let files := (← IO.ofExcept ((← IO.ofExcept (lock.getObjVal? "sha256")).getObj?)).toList
  let out ← cmdOut "sha256sum" (files.toArray.map fun (f, _) => (dest / f).toString)
  let got := out.splitOn "\n" |>.map fun l => (l.splitOn "  ").headD ""
  let want := files.map fun (_, h) => h.getStr?.toOption.getD ""
  let commit ← cmdOut "git" #["-C", dest.toString, "rev-parse", "HEAD"]
  return got == want && some commit == (lock.getObjValAs? String "commit").toOption

/-- The load averages over 1, 5 and 15 minutes, and the running and total tasks. -/
def loadAvg : IO String := do
  return (← IO.FS.readFile "/proc/loadavg").trimAscii.toString

def cpuName : IO String := do
  let s ← IO.FS.readFile "/proc/cpuinfo"
  let l := (s.splitOn "\n").find? (·.startsWith "model name") |>.getD ""
  return ((l.splitOn ":").getD 1 "").trimAscii.toString

structure Opts where
  vectors : System.FilePath := "../kem/vectors/data"
  count : Nat := 2000
  json : Option System.FilePath := none

def parseArgs (o : Opts) : List String → Except String Opts
  | [] => .ok o
  | "--vectors" :: d :: r => parseArgs { o with vectors := d } r
  | "--count" :: n :: r => match n.toNat? with
    | some k => parseArgs { o with count := k } r
    | none => .error s!"--count {n}: not a number"
  | "--json" :: f :: r => parseArgs { o with json := some f } r
  | a :: _ => .error s!"unknown argument {a}; usage: xcheck [--vectors DIR] [--count N] [--json FILE]"

end XCheck

open XCheck in
def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs {} args with
    | .ok o => pure o
    | .error e => throw (IO.userError e)
  -- spec/xcheck: the executable is .lake/build/bin/xcheck
  let some here := (← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | throw (IO.userError "cannot find spec/xcheck from the executable's path")
  let loadBefore ← loadAvg
  let lock ← loadJson (here / "lean-openssl.lock.json")
  let theirCommit ← IO.ofExcept (lock.getObjValAs? String "commit")
  IO.println s!"xcheck: KemSpec.MLKEM (spec/kem) against Axiom's FIPS 203 (lean-openssl {theirCommit.take 7}), {o.count} seeded inputs per parameter set, seed \"{seed}\""
  let mut ok := true
  for p in pairs do
    ok := (← report s!"{p.ours.name}: the same parameters (k, η₁, η₂, du, dv) in both" p.same) && ok
  let mut results : Array Json := #[]
  let mut total := 0
  let mut diffs := 0
  let mut speed : Array String := #[]
  for p in pairs do
    let rows ← checkPair p o.vectors o.count
    for r in rows do
      IO.println (r.line p.ours.name)
      if let some s := r.first then IO.println s!"  first difference: {s}"
      if let some s := r.firstExp then IO.println s!"  first wrong known answer: {s}"
      ok := r.ok && ok
      total := total + r.n
      diffs := diffs + (r.n - r.agree)
      results := results.push (r.json p.ours.name)
    let sp := fun (i : Nat) => s!"{rows[i]!.name} ours {ms rows[i]!.oursNs rows[i]!.n}, theirs {ms rows[i]!.theirsNs rows[i]!.n}"
    speed := speed.push s!"{p.ours.name}: {sp rKeyGen}; {sp rEncaps}; {sp rDecaps}"
    (← IO.getStdout).flush
  IO.println "speed, mean per call:"
  for s in speed do IO.println s!"  {s}"
  IO.println s!"xcheck: {total} comparisons, {diffs} differences"
  IO.println (if ok then "ALL AGREE" else "DIFFERENCES FOUND")
  if let some path := o.json then
    let root ← cmdOut "git" #["-C", here.toString, "rev-parse", "--show-toplevel"]
    let dirty := fun (d : String) => do
      return (← cmdOut "git" #["-C", root, "status", "--porcelain", "--", d]) != ""
    let vecFiles : List String := ["out/ML-KEM-512.json", "out/ML-KEM-768.json", "out/ML-KEM-1024.json",
      "acvp/keyGen.internalProjection.json", "acvp/encapDecap.internalProjection.json"]
    let lockSha := ((← cmdOut "sha256sum" #[(here / "lean-openssl.lock.json").toString]).splitOn " ").headD ""
    let rec_ := Json.mkObj [
      ("what", toJson ("PLAN 14.6: KemSpec.MLKEM (spec/kem) against Axiom's FIPS 203 in Lean " ++
        "(AxiomMath/lean-openssl spec/key-exchange/mlkem), run in one Lean program on the same " ++
        "inputs for ML-KEM-512, -768 and -1024, outputs compared byte for byte")),
      ("retrieved", toJson (← cmdOut "date" #["-u", "+%Y-%m-%d"])),
      ("commit", toJson (← cmdOut "git" #["-C", root, "rev-parse", "HEAD"])),
      ("dirty", Json.mkObj [("spec/xcheck", toJson (← dirty "spec/xcheck")),
        ("spec/kem", toJson (← dirty "spec/kem"))]),
      ("command", toJson ("cd spec/xcheck && python3 -I fetch.py && lake build && " ++
        s!".lake/build/bin/xcheck --vectors VECTORS --count {o.count} --json {path}")),
      ("inputs", Json.mkObj [
        ("lean_openssl", Json.mkObj [
          ("repository", (lock.getObjVal? "repository").toOption.getD Json.null),
          ("commit", toJson theirCommit), ("lock_sha256", toJson lockSha),
          ("checkout_matches_lock", toJson (← checkoutMatchesLock here lock)),
          ("patch_sha256", (lock.getObjVal? "patch_sha256").toOption.getD Json.null)]),
        ("lean_toolchain", toJson (← IO.FS.readFile (here / "lean-toolchain")).trimAscii.toString),
        ("seed", toJson seed), ("seeded_inputs_per_parameter_set", toJson o.count),
        ("vectors", Json.mkObj (← vecFiles.mapM fun (f : String) => do
          return (f, toJson (← sha3File (o.vectors / f))))),
        ("vectors_hash", toJson "SHA3-256")]),
      ("machine", Json.mkObj [("cpu", toJson (← cpuName)),
        ("loadavg_before", toJson loadBefore), ("loadavg_after", toJson (← loadAvg))]),
      ("results", toJson results),
      ("comparisons", toJson total), ("differences", toJson diffs),
      ("pass", toJson ok)]
    IO.FS.writeFile path (rec_.pretty ++ "\n")
    IO.println s!"wrote {path}"
  return if ok then 0 else 1
