import KemSpec.HQC
import KemImpl.HQC

/-! Check the HQC specification and its constant-time implementation on the known-answer vectors.

Usage: `check-hqc [vector dir] [parameter sets]`, e.g. `check-hqc dir HQC-1,HQC-3`. -/

open KemSpec Lean

def defaultDir : String :=
  "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/out"

structure Vec where
  seedKem : Bytes
  m : Bytes
  salt : Bytes
  pk : Bytes
  sk : Bytes
  ct : Bytes
  ss : Bytes
  ctBad : Bytes
  ssBad : Bytes

def Vec.ofJson (j : Json) : Except String Vec := do
  let kr ← Json.hexList j "keygen_rand"
  let er ← Json.hexList j "encaps_rand"
  if kr.size ≠ 1 then throw "keygen_rand: expected one request"
  if er.size ≠ 2 then throw "encaps_rand: expected two requests"
  pure { seedKem := kr[0]!, m := er[0]!, salt := er[1]!,
         pk := ← Json.hexField j "pk", sk := ← Json.hexField j "sk", ct := ← Json.hexField j "ct",
         ss := ← Json.hexField j "ss", ctBad := ← Json.hexField j "ct_bad",
         ssBad := ← Json.hexField j "ss_bad" }

def checkSpec (P : HQC.Params) (i : Nat) (vec : Vec) : IO Bool := do
  let (pk, sk) := HQC.keygen P vec.seedKem
  let mut ok ← report s!"{P.name} spec keygen vector {i}" (pk == vec.pk && sk == vec.sk)
  let (ct, ss) := HQC.encaps P vec.pk vec.m vec.salt
  ok := (← report s!"{P.name} spec encaps vector {i}" (ct == vec.ct && ss == vec.ss)) && ok
  ok := (← report s!"{P.name} spec decaps vector {i}" (HQC.decaps P vec.sk vec.ct == vec.ss)) && ok
  ok := (← report s!"{P.name} spec decaps (rejection) vector {i}"
    (HQC.decaps P vec.sk vec.ctBad == vec.ssBad)) && ok
  return ok

/-- The three programs of a parameter set, built once. -/
structure Progs where
  keygen : CT.Stmt
  encaps : CT.Stmt
  decaps : CT.Stmt

def out (σ : CT.State) (a : String) (n : Nat) : Bytes := Bytes.ofWords (σ.take a n)

def firstDiff (a b : Bytes) : String :=
  match (List.range (max a.size b.size)).find? (fun i => a[i]? != b[i]?) with
  | some i => s!"first difference at byte {i} of {a.size}/{b.size}"
  | none => "equal"

def checkImpl (P : HQC.Params) (pr : Progs) (i : Nat) (vec : Vec) : IO Bool := do
  let σ := CT.run pr.keygen (CT.State.ofInputs [] [("seed", vec.seedKem.toWords)])
  let mut ok ← report s!"{P.name} impl keygen vector {i}"
    (out σ "pk" P.pkBytes == vec.pk && out σ "sk" P.skBytes == vec.sk)
  let σ := CT.run pr.encaps (CT.State.ofInputs []
    [("pk", vec.pk.toWords), ("m", vec.m.toWords), ("salt", vec.salt.toWords)])
  ok := (← report s!"{P.name} impl encaps vector {i}"
    (out σ "ct" P.ctBytes == vec.ct && out σ "ss" 32 == vec.ss)) && ok
  let dec (ct : Bytes) : Bytes :=
    out (CT.run pr.decaps (CT.State.ofInputs [] [("sk", vec.sk.toWords), ("ct", ct.toWords)])) "ss" 32
  ok := (← report s!"{P.name} impl decaps vector {i}" (dec vec.ct == vec.ss)) && ok
  ok := (← report s!"{P.name} impl decaps (rejection) vector {i}" (dec vec.ctBad == vec.ssBad)) && ok
  return ok

/-! ## Component tests on pseudo-random inputs (SHAKE256 of a label) -/

def rnd (label : String) (n : Nat) : Bytes := Keccak.shake256 label.toUTF8 n

def runWith (prog : CT.Stmt) (arrs : List (String × Array UInt64)) : CT.State :=
  CT.run prog (CT.State.ofInputs [] arrs)

def wordsOfNat (W : Nat) (x : Nat) : Array UInt64 :=
  (Array.range W).map fun i => ((x >>> (64 * i)) % 2 ^ 64).toUInt64

def natOfWords (a : Array UInt64) : Nat :=
  a.foldr (fun w acc => acc * 2 ^ 64 + w.toNat) 0

def componentTests (P : HQC.Params) : IO Bool := do
  let mut ok := true
  let W := KemImpl.HQC.words P.n
  -- GF(2^8) multiplication on a sample of pairs
  let r := rnd "gf" 512
  let gfOk := (List.range 256).all fun i =>
    let a := r[2 * i]!.toNat; let b := r[2 * i + 1]!.toNat
    (CT.run (KemImpl.HQC.gfMulS "r" (CT.v "a") (CT.v "b"))
      (CT.State.ofInputs [("a", a.toUInt64), ("b", b.toUInt64)] [])).get "r" == (HQC.gfMul a b).toUInt64
  ok := (← report s!"{P.name} component gfMul" gfOk) && ok
  -- fixed-weight sampling without rejection
  let buf := rnd (P.name ++ "fw") (4 * P.omegaR)
  let ctx := HQC.Xof.init (rnd "seed" 32)
  let (spos, _) := HQC.sampleFixedWeight P ⟨ctx.s, buf ++ ctx.buf⟩ P.omegaR
  let σ := runWith (KemImpl.HQC.sampleFixedWeight P.n P.omegaR "b" 0 "S") [("b", buf.toWords)]
  let ipos := (σ.take "S" P.omegaR).map (·.toNat)
  ok := (← report s!"{P.name} component sampleFixedWeight" (ipos == spos)) && ok
  -- sparse times dense
  let dense := HQC.natOfBytes (rnd (P.name ++ "dense") P.nBytes) % 2 ^ P.n
  let σ := runWith (KemImpl.HQC.mulSparse P.n P.omegaR "S" "D" "O")
    [("S", spos.map (·.toUInt64)), ("D", wordsOfNat W dense)]
  let prod := natOfWords (σ.take "O" W)
  ok := (← report s!"{P.name} component mulSparse"
    (prod == HQC.mul P.n (HQC.ofSupport spos) dense)) && ok
  -- code encoding
  let msg := rnd (P.name ++ "msg") P.kBytes
  let σ := runWith (KemImpl.HQC.codeEncode P "m" "V") [("m", msg.toWords)]
  let enc := natOfWords (σ.take "V" (P.n1n2 / 64))
  let encSpec := HQC.codeEncode P (msg.data.map (·.toNat))
  ok := (← report s!"{P.name} component codeEncode" (enc == encSpec)) && ok
  -- code decoding: the codeword with noise, and a random word
  for (label, word) in [("noisy", encSpec ^^^ (HQC.natOfBytes (rnd "noise" P.n1n2Bytes) &&&
        HQC.natOfBytes (rnd "noise2" P.n1n2Bytes) &&& HQC.natOfBytes (rnd "noise3" P.n1n2Bytes))),
      ("random", HQC.natOfBytes (rnd "rword" P.n1n2Bytes))] do
    let σ := runWith (KemImpl.HQC.codeDecode P "V" "out") [("V", wordsOfNat (P.n1n2 / 64) word)]
    let dec := (σ.take "out" P.kBytes).map (·.toNat)
    let decSpec := HQC.codeDecode P word
    ok := (← report s!"{P.name} component codeDecode {label}" (dec == decSpec)) && ok
    if label == "noisy" then
      ok := (← report s!"{P.name} component codeDecode corrects" (decSpec == msg.data.map (·.toNat))) && ok
  return ok

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD defaultDir
  let sets := match args with
    | _ :: s :: _ => s.splitOn ","
    | _ => ["HQC-1", "HQC-3", "HQC-5"]
  let mut ok := true
  for P in [HQC.hqc1, HQC.hqc3, HQC.hqc5] do
    if !sets.contains P.name then continue
    let pr : Progs := ⟨KemImpl.HQC.keygen P, KemImpl.HQC.encaps P, KemImpl.HQC.decaps P⟩
    ok := (← componentTests P) && ok
    let j ← loadJson (dir / s!"{P.name}.json")
    let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
    for (vj, i) in vs.zipIdx do
      let vec ← IO.ofExcept (Vec.ofJson vj)
      let t0 ← IO.monoMsNow
      ok := (← checkSpec P i vec) && ok
      let t1 ← IO.monoMsNow
      ok := (← checkImpl P pr i vec) && ok
      let t2 ← IO.monoMsNow
      IO.println s!"  {P.name} vector {i}: spec {t1 - t0} ms, impl {t2 - t1} ms"
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
