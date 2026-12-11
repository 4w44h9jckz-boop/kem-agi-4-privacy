import KemSpec.MLKEM
import KemImpl.MLKEM

/-! Check the ML-KEM specification and the constant-time implementation against the liboqs
vectors and, when given (`--acvp DIR`), the NIST ACVP vectors: `DIR/keyGen.internalProjection.json`
and `DIR/encapDecap.internalProjection.json`, from `gen-val/json-files/ML-KEM-keyGen-FIPS203`
and `ML-KEM-encapDecap-FIPS203` of NIST's ACVP-Server repository. -/

open KemSpec Lean

namespace KemCheck.MLKEM
open KemSpec.MLKEM

def defaultDir : String :=
  "vectors/data/out"

/-- One liboqs vector: `keygen_rand` is the single 64-byte request `d ‖ z`, `encaps_rand` the
single 32-byte request `m`. -/
def checkSpecVector (p : Params) (vj : Json) (i : Nat) : IO Bool := do
  let kr ← IO.ofExcept (Json.hexList vj "keygen_rand")
  let er ← IO.ofExcept (Json.hexList vj "encaps_rand")
  let pk ← IO.ofExcept (Json.hexField vj "pk")
  let sk ← IO.ofExcept (Json.hexField vj "sk")
  let ct ← IO.ofExcept (Json.hexField vj "ct")
  let ss ← IO.ofExcept (Json.hexField vj "ss")
  let ctBad ← IO.ofExcept (Json.hexField vj "ct_bad")
  let ssBad ← IO.ofExcept (Json.hexField vj "ss_bad")
  let rnd := kr[0]!
  let d := rnd.extract 0 32
  let z := rnd.extract 32 64
  let m := er[0]!
  let mut ok := true
  ok := (← report s!"{p.name} spec vector {i}: randomness is d ‖ z (64 bytes) and m (32 bytes)"
    (kr.size == 1 && rnd.size == 64 && er.size == 1 && m.size == 32)) && ok
  let kg := keyGen p d z
  ok := (← report s!"{p.name} spec vector {i}: keygen" (kg == some (pk, sk))) && ok
  ok := (← report s!"{p.name} spec vector {i}: encaps" (encaps p pk m == some (ss, ct))) && ok
  ok := (← report s!"{p.name} spec vector {i}: decaps" (decaps p sk ct == some ss)) && ok
  ok := (← report s!"{p.name} spec vector {i}: decaps (implicit rejection)"
    (decaps p sk ctBad == some ssBad)) && ok
  return ok

/-! ## The constant-time programs, run with `CT.run` -/

/-- The three programs of a parameter set, built once. -/
structure Progs where
  keyGen : CT.Stmt
  encaps : CT.Stmt
  decaps : CT.Stmt
  ekCheck : CT.Stmt
  dkCheck : CT.Stmt

def Progs.of (p : Params) : Progs :=
  ⟨KemImpl.MLKEM.keyGenProg p, KemImpl.MLKEM.encapsProg p, KemImpl.MLKEM.decapsProg p,
    KemImpl.MLKEM.ekCheckProg p, KemImpl.MLKEM.dkCheckProg p⟩

/-- §7.2: the type check on the length, then the modulus check in the language. -/
def implCheckEk (pr : Progs) (p : Params) (ek : Bytes) : Bool :=
  ek.size == p.ekLen &&
    (CT.run pr.ekCheck (CT.State.ofInputs [] [("ek", Bytes.toWords ek)])).get "Mok" == 1

/-- §7.3: the type checks on the lengths, then the hash check in the language. -/
def implCheckDk (pr : Progs) (p : Params) (dk c : Bytes) : Bool :=
  c.size == p.ctLen && dk.size == p.dkLen &&
    (CT.run pr.dkCheck (CT.State.ofInputs [] [("dk", Bytes.toWords dk)])).get "Mok" == 1

def implKeyGen (pr : Progs) (p : Params) (d z : Bytes) : Bytes × Bytes :=
  let σ := CT.run pr.keyGen (CT.State.ofInputs [] [("d", (Bytes.toWords d)), ("z", (Bytes.toWords z))])
  (Bytes.ofWords (σ.take "ek" p.ekLen), Bytes.ofWords (σ.take "dk" p.dkLen))

/-- Returns `(K, c)`, as `encapsInternal` does. -/
def implEncaps (pr : Progs) (p : Params) (ek m : Bytes) : Bytes × Bytes :=
  let σ := CT.run pr.encaps (CT.State.ofInputs [] [("ek", (Bytes.toWords ek)), ("m", (Bytes.toWords m))])
  (Bytes.ofWords (σ.take "ss" 32), Bytes.ofWords (σ.take "ct" p.ctLen))

/-- `ek` is passed as its own (public) array, a copy of `dk[384k : 768k + 32]`. -/
def implDecaps (pr : Progs) (p : Params) (dk c : Bytes) : Bytes :=
  let ek := dk.extract (384 * p.k) (768 * p.k + 32)
  let σ := CT.run pr.decaps
    (CT.State.ofInputs [] [("dk", (Bytes.toWords dk)), ("ek", (Bytes.toWords ek)), ("ct", (Bytes.toWords c))])
  Bytes.ofWords (σ.take "ss" 32)

/-- Run `f ()` and measure it in milliseconds. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoMsNow
  return (r, t1 - t0)

def checkImplVector (pr : Progs) (p : Params) (vj : Json) (i : Nat) : IO Bool := do
  let kr ← IO.ofExcept (Json.hexList vj "keygen_rand")
  let er ← IO.ofExcept (Json.hexList vj "encaps_rand")
  let pk ← IO.ofExcept (Json.hexField vj "pk")
  let sk ← IO.ofExcept (Json.hexField vj "sk")
  let ct ← IO.ofExcept (Json.hexField vj "ct")
  let ss ← IO.ofExcept (Json.hexField vj "ss")
  let ctBad ← IO.ofExcept (Json.hexField vj "ct_bad")
  let ssBad ← IO.ofExcept (Json.hexField vj "ss_bad")
  let rnd := kr[0]!
  let m := er[0]!
  let mut ok := true
  let (kg, t) ← timed (fun _ => (implKeyGen pr p (rnd.extract 0 32) (rnd.extract 32 64)))
  ok := (← report s!"{p.name} impl vector {i}: keygen ({t} ms)" (kg == (pk, sk))) && ok
  let (en, t) ← timed (fun _ => (implEncaps pr p pk m))
  ok := (← report s!"{p.name} impl vector {i}: encaps ({t} ms)" (en == (ss, ct))) && ok
  let (de, t) ← timed (fun _ => (implDecaps pr p sk ct))
  ok := (← report s!"{p.name} impl vector {i}: decaps ({t} ms)" (de == ss)) && ok
  let (de, t) ← timed (fun _ => (implDecaps pr p sk ctBad))
  ok := (← report s!"{p.name} impl vector {i}: decaps, implicit rejection ({t} ms)" (de == ssBad)) && ok
  ok := (← report s!"{p.name} impl vector {i}: input checks accept pk, sk and ct"
    (implCheckEk pr p pk && implCheckDk pr p sk ct)) && ok
  return ok

def checkFile (p : Params) (dir : String) : IO Bool := do
  let j ← loadJson s!"{dir}/{p.name}.json"
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  let pr := Progs.of p
  let mut ok := true
  for (vj, i) in vs.zipIdx do
    ok := (← checkSpecVector p vj i) && ok
  for (vj, i) in vs.zipIdx do
    ok := (← checkImplVector pr p vj i) && ok
  return ok

/-! ## NIST ACVP vectors (`internalProjection.json` of ML-KEM-keyGen-FIPS203 and
ML-KEM-encapDecap-FIPS203) -/

def paramsByName (s : String) : Option Params := allParams.find? (·.name == s)

def checkAcvpKeyGen (path : String) : IO Bool := do
  let j ← loadJson path
  let groups ← IO.ofExcept (j.getObjValAs? (Array Json) "testGroups")
  let mut ok := true
  for g in groups do
    let ps ← IO.ofExcept (g.getObjValAs? String "parameterSet")
    let some p := paramsByName ps | throw (IO.userError s!"unknown parameter set {ps}")
    let pr := Progs.of p
    let tests ← IO.ofExcept (g.getObjValAs? (Array Json) "tests")
    let mut pass := 0
    let mut passImpl := 0
    for t in tests do
      let d ← IO.ofExcept (Json.hexField t "d")
      let z ← IO.ofExcept (Json.hexField t "z")
      let ek ← IO.ofExcept (Json.hexField t "ek")
      let dk ← IO.ofExcept (Json.hexField t "dk")
      if keyGenInternal p d z == (ek, dk) then pass := pass + 1
      if implKeyGen pr p d z == (ek, dk) then passImpl := passImpl + 1
    ok := (← report s!"{p.name} spec ACVP keyGen: {pass}/{tests.size}" (pass == tests.size)) && ok
    ok := (← report s!"{p.name} impl ACVP keyGen: {passImpl}/{tests.size}"
      (passImpl == tests.size)) && ok
  return ok

def checkAcvpEncapDecap (path : String) : IO Bool := do
  let j ← loadJson path
  let groups ← IO.ofExcept (j.getObjValAs? (Array Json) "testGroups")
  let mut ok := true
  for g in groups do
    let ps ← IO.ofExcept (g.getObjValAs? String "parameterSet")
    let fn ← IO.ofExcept (g.getObjValAs? String "function")
    let some p := paramsByName ps | throw (IO.userError s!"unknown parameter set {ps}")
    let tests ← IO.ofExcept (g.getObjValAs? (Array Json) "tests")
    let pr := Progs.of p
    let mut pass := 0
    let mut passImpl := 0
    for t in tests do
      let (good, goodImpl) ← match fn with
        | "encapsulation" => do
          let ek ← IO.ofExcept (Json.hexField t "ek")
          let m ← IO.ofExcept (Json.hexField t "m")
          let c ← IO.ofExcept (Json.hexField t "c")
          let k ← IO.ofExcept (Json.hexField t "k")
          pure (encapsInternal p ek m == (k, c) && encaps p ek m == some (k, c),
            implEncaps pr p ek m == (k, c))
        | "decapsulation" => do
          let dk ← IO.ofExcept (Json.hexField t "dk")
          let c ← IO.ofExcept (Json.hexField t "c")
          let k ← IO.ofExcept (Json.hexField t "k")
          pure (decapsInternal p dk c == k && decaps p dk c == some k, implDecaps pr p dk c == k)
        | "encapsulationKeyCheck" => do
          let ek ← IO.ofExcept (Json.hexField t "ek")
          let exp ← IO.ofExcept (t.getObjValAs? Bool "testPassed")
          pure (checkEncapsKey p ek == exp, implCheckEk pr p ek == exp)
        | "decapsulationKeyCheck" => do
          let dk ← IO.ofExcept (Json.hexField t "dk")
          let exp ← IO.ofExcept (t.getObjValAs? Bool "testPassed")
          let c := ByteArray.mk (Array.replicate p.ctLen 0)
          pure (checkDecapsInput p dk c == exp, implCheckDk pr p dk c == exp)
        | _ => throw (IO.userError s!"unknown function {fn}")
      if good then pass := pass + 1
      if goodImpl then passImpl := passImpl + 1
    ok := (← report s!"{p.name} spec ACVP {fn}: {pass}/{tests.size}" (pass == tests.size)) && ok
    ok := (← report s!"{p.name} impl ACVP {fn}: {passImpl}/{tests.size}"
      (passImpl == tests.size)) && ok
  return ok

/-! ## SampleNTT with fewer blocks

The constant-time SampleNTT squeezes `KemImpl.MLKEM.sampleBlocks = 5` blocks per entry and
takes its rare branch (continuing as Algorithm 7 does) only when they give fewer than 256
coefficients, with probability `2^-261.2`. The vectors never reach that branch, so here the
program runs with 1 to 5 blocks first and is compared with the specification's `genMatrix`;
with 1 or 2 blocks every entry takes the branch, with 3 about one in 140. -/

/-- The number of three-byte groups Algorithm 7 reads for input `B`. -/
def groupsRead (B : Bytes) : Nat := Id.run do
  let mut ctx := XOF.absorb B
  let mut j := 0
  let mut t := 0
  while j < 256 do
    let (ctx', C) := ctx.squeeze 3
    ctx := ctx'
    t := t + 1
    let d₁ := C[0]!.toNat + 256 * (C[1]!.toNat % 16)
    let d₂ := C[1]!.toNat / 16 + 16 * C[2]!.toNat
    if d₁ < q then j := j + 1
    if d₂ < q ∧ j < 256 then j := j + 1
  return t

def checkSampler : IO Bool := do
  let mut ok := true
  for (k, nb, count) in [(2, 1, 3), (2, 2, 3), (3, 3, 60), (4, 4, 4), (2, 5, 6), (3, 5, 6), (4, 5, 6)] do
    let mut good := 0
    let mut rare := 0
    for n in [0:count] do
      let seed := 1000 * k + 100 * nb + n
      let rho : Bytes := ⟨(Array.range 32).map fun i => ((i * 131 + seed * 7919 + i * i * 17) % 256).toUInt8⟩
      let σ := CT.run (KemImpl.MLKEM.genMatrixS "Ta" k ⟨"rho", 0⟩ "A" nb)
        (CT.State.ofInputs [] [("rho", rho.toWords)])
      let want := ((genMatrix k rho).toList.flatMap fun row => row.toList.flatMap (·.toList)).toArray
      if σ.take "A" (256 * k * k) == want.map (·.toUInt64) then good := good + 1
      for i in [0:k] do
        for j in [0:k] do
          if groupsRead ((rho.push j.toUInt8).push i.toUInt8) > 56 * nb then rare := rare + 1
    ok := (← report (s!"SampleNTT, k = {k}, {nb} blocks first: {good}/{count} seeds give the " ++
      s!"specification's Â; the rare branch ran for {rare} of {count * k * k} entries") (good == count)) && ok
    (← IO.getStdout).flush
  return ok

end KemCheck.MLKEM

open KemCheck.MLKEM KemSpec.MLKEM in
/-- `check-mlkem [vector dir] [--acvp dir]` -/
def main (args : List String) : IO UInt32 := do
  let (acvp, rest) : Option String × List String :=
    match args with
    | "--acvp" :: d :: r => (some d, r)
    | a :: "--acvp" :: d :: r => (some d, a :: r)
    | _ => (none, args)
  let dir := rest.headD defaultDir
  let mut ok := true
  for p in allParams do
    ok := (← checkFile p dir) && ok
  ok := (← checkSampler) && ok
  if let some d := acvp then
    ok := (← checkAcvpKeyGen s!"{d}/keyGen.internalProjection.json") && ok
    ok := (← checkAcvpEncapDecap s!"{d}/encapDecap.internalProjection.json") && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
