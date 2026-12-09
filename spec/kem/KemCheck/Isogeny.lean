import KemSpec.Isogeny
import KemImpl.Isogeny

/-!
Check the CSIDH specification against the reference implementation's vectors (CSIDH-512 and
CSIDH-1024, written by `vectors/gen_csidh.sh`), and the constant-time implementation against the
specification: the field operations on random and edge inputs (CSIDH-512, CSIDH-1024, the toy
prime and two primes just below `2^64` and `2^128`), private-key sampling on the recorded and on
random requests, and key generation and the group action on the toy prime.

Usage: `check-isogeny [DIR] [--fp-only | --impl-only] [--full512]`. `--full512` also runs the
constant-time key generation and shared-secret action on the first CSIDH-512 vector, which takes
several minutes in the interpreter.
-/

open KemSpec Lean KemImpl.CSIDH

def vecDir : String :=
  "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/csidh/out"

def checkSpec (P : CSIDH.Params) (path : System.FilePath) : IO Bool := do
  let j ← loadJson path
  let mut ok := true
  let pj ← IO.ofExcept (Json.hexField j "p")
  ok := (← report s!"{P.name} p = 4·∏ℓᵢ − 1 matches the reference" (CSIDH.natOfLE pj == P.p)) && ok
  let prs ← IO.ofExcept (j.getObjValAs? (Array Nat) "primes")
  ok := (← report s!"{P.name} primes match the reference" (prs.toList == P.primes)) && ok
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  for (vj, i) in vs.zipIdx do
    let t0 ← IO.monoMsNow
    let ra ← IO.ofExcept (Json.hexList vj "keygen_rand_a")
    let rb ← IO.ofExcept (Json.hexList vj "keygen_rand_b")
    let ska ← IO.ofExcept (vj.getObjValAs? (Array Int) "sk_a")
    let skb ← IO.ofExcept (vj.getObjValAs? (Array Int) "sk_b")
    let pka ← IO.ofExcept (Json.hexField vj "pk_a")
    let pkb ← IO.ofExcept (Json.hexField vj "pk_b")
    let ss ← IO.ofExcept (Json.hexField vj "ss")
    let bad ← IO.ofExcept (Json.hexField vj "pk_bad")
    let badOk ← IO.ofExcept (vj.getObjValAs? Bool "pk_bad_ok")
    let kgA := CSIDH.keygen P ra.toList
    let kgB := CSIDH.keygen P rb.toList
    let kgOk := kgA == some (ska.toList, pka) && kgB == some (skb.toList, pkb)
    let ssA := CSIDH.shared P ska.toList pkb
    let ssB := CSIDH.shared P skb.toList pka
    let badRes := CSIDH.shared P ska.toList bad
    let t1 ← IO.monoMsNow
    ok := (← report s!"{P.name} spec keygen vector {i}" kgOk) && ok
    ok := (← report s!"{P.name} spec shared secret vector {i}" (ssA == some ss && ssB == some ss)) && ok
    ok := (← report s!"{P.name} spec rejects/accepts pk_bad as the reference, vector {i} ({t1 - t0} ms)"
      (badRes.isSome == badOk)) && ok
  let inv ← IO.ofExcept (j.getObjValAs? (Array Json) "invalid")
  for (ij, i) in inv.zipIdx do
    let pk ← IO.ofExcept (Json.hexField ij "pk")
    let exp ← IO.ofExcept (ij.getObjValAs? Bool "ok")
    ok := (← report s!"{P.name} spec validation edge case {i}"
      ((CSIDH.validate P (CSIDH.natOfLE pk)) == exp)) && ok
  return ok

/-! ## Field arithmetic -/

/-- splitmix64, for test inputs. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := s
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

/-- A pseudo-random number below `bound`, and the next state. -/
def randBelow (bound : Nat) (s : UInt64) : Nat × UInt64 := Id.run do
  let mut x := 0
  let mut s := s
  for _ in [0:(Nat.log2 bound) / 64 + 2] do
    let (w, s') := splitmix s
    x := x * 2 ^ 64 + w.toNat
    s := s'
  return (x % bound, s)

def runFp (c : FpCfg) (prog : CT.Stmt) (a b : Nat) : Nat :=
  let σ := CT.State.ofInputs [] [("a", wordsOf c.n a), ("b", wordsOf c.n b)]
  natOfWords ((CT.run (CT.block [fpInit c, prog]) σ).take "c" c.n)

/-- `fmul`, `fadd`, `fsub` against the specification's `F_p` operations on `count` random
pairs and on edge values (0, 1, p − 1, p − 2, ⌊p/2⌋). Inputs are converted to Montgomery form
in Lean; the result of `fmul` is converted back. -/
def checkFp (name : String) (c : FpCfg) (count : Nat) : IO Bool := do
  let p := c.p
  let edge := [0, 1, p - 1, p - 2, p / 2]
  let mut pairs : Array (Nat × Nat) := #[]
  for a in edge do
    for b in edge do pairs := pairs.push (a, b)
  let mut s : UInt64 := 0x1234 + c.n.toUInt64
  for _ in [0:count] do
    let (a, s1) := randBelow p s
    let (b, s2) := randBelow p s1
    s := s2
    pairs := pairs.push (a, b)
  let t0 ← IO.monoMsNow
  let mut okMul := true
  let mut okAdd := true
  let mut okSub := true
  for (a, b) in pairs do
    let (am, bm) := (c.toMont a, c.toMont b)
    okMul := okMul && c.ofMont (runFp c (fmul c "c" "a" "b") am bm) == CSIDH.fmul p a b
    okAdd := okAdd && c.ofMont (runFp c (fadd c "c" "a" "b") am bm) == CSIDH.fadd p a b
    okSub := okSub && c.ofMont (runFp c (fsub c "c" "a" "b") am bm) == CSIDH.fsub p a b
  let t1 ← IO.monoMsNow
  let k := pairs.size
  let r1 ← report s!"{name} impl fmul = spec on {k} inputs" okMul
  let r2 ← report s!"{name} impl fadd = spec on {k} inputs" okAdd
  let r3 ← report s!"{name} impl fsub = spec on {k} inputs" okSub
  IO.println s!"  ({t1 - t0} ms for {3 * k} operations in the interpreter)"
  return r1 && r2 && r3

/-! ## The group action -/

def wordOfInt (x : Int) : UInt64 := (x % (2 ^ 64 : Int)).toNat.toUInt64

/-- Run the constant-time action; also return the number of rounds it used. -/
def runAction (a : ActCfg) (A : Nat) (e : List Int) (seed : UInt64) : Nat × Nat := Id.run do
  let mut rnd : Array UInt64 := #[]
  let mut s := seed
  for _ in [0:a.rounds * a.n] do
    let (w, s') := splitmix s
    rnd := rnd.push w
    s := s'
  let σ := CT.State.ofInputs []
    [("inA", wordsOf a.n A), ("e", (e.map wordOfInt).toArray), ("rnd", rnd)]
  let σ' := CT.run (action a) σ
  (natOfWords (σ'.take "out" a.n), (σ'.get "roff").toNat / a.n)

def randKey (P : CSIDH.Params) (s : UInt64) : List Int × UInt64 := Id.run do
  let mut e : Array Int := #[]
  let mut s := s
  for _ in [0:P.n] do
    let (x, s') := randBelow (2 * P.m + 1) s
    e := e.push ((x : Int) - P.m)
    s := s'
  return (e.toList, s)

/-- Random requests concatenated and padded with zero bytes to `keyBufs` requests. -/
def padRequests (a : ActCfg) (reqs : List Bytes) : Array UInt64 :=
  let b := reqs.foldl (· ++ ·) ByteArray.empty
  (Array.range (64 * a.keyBufs)).map fun i => (b[i]?.getD 0).toUInt64

def intOfWord (w : UInt64) : Int := if w.toNat ≥ 2 ^ 63 then (w.toNat : Int) - 2 ^ 64 else w.toNat

/-- Run the constant-time private-key sampling; `none` if it kept fewer than `n` values. -/
def runSample (a : ActCfg) (reqs : List Bytes) : Option (List Int) :=
  let σ := CT.run (sampleKey a) (CT.State.ofInputs [] [("kr", padRequests a reqs)])
  if σ.get "kfull" = 1 then some ((σ.take "e" a.np).toList.map intOfWord) else none

def randBytes (len : Nat) (s : UInt64) : Bytes × UInt64 := Id.run do
  let mut b := ByteArray.emptyWithCapacity len
  let mut s := s
  for _ in [0:len] do
    let (w, s') := splitmix s
    b := b.push w.toUInt8
    s := s'
  return (b, s)

/-- Private-key sampling against the specification: on the reference's recorded requests (if a
vector file is given) and on `count` random byte strings. -/
def checkSample (a : ActCfg) (path : Option System.FilePath) (count : Nat) : IO Bool := do
  let P := a.params
  let mut ok := true
  if let some path := path then
    let j ← loadJson path
    let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
    let mut allOk := true
    for vj in vs do
      for (rk, sk) in [("keygen_rand_a", "sk_a"), ("keygen_rand_b", "sk_b")] do
        let r ← IO.ofExcept (Json.hexList vj rk)
        let e ← IO.ofExcept (vj.getObjValAs? (Array Int) sk)
        allOk := allOk && runSample a r.toList == some e.toList &&
          CSIDH.privateOfRandom P r.toList == some e.toList
    ok := (← report s!"{P.name} impl private-key sampling = reference on {2 * vs.size} recorded requests" allOk) && ok
  let mut s : UInt64 := 0x5A3
  let mut allOk := true
  for _ in [0:count] do
    let (b, s') := randBytes (64 * a.keyBufs) s
    s := s'
    let reqs := (List.range a.keyBufs).map fun i => b.extract (64 * i) (64 * i + 64)
    allOk := allOk && runSample a reqs == CSIDH.privateOfRandom P reqs
  ok := (← report s!"{P.name} impl private-key sampling = spec on {count} random inputs" allOk) && ok
  return ok

/-- Run the constant-time key generation on random requests: private key, public `A`, rounds. -/
def runKeygen (a : ActCfg) (reqs : List Bytes) (seed : UInt64) : List Int × Nat × Nat := Id.run do
  let mut rnd : Array UInt64 := #[]
  let mut t := seed
  for _ in [0:a.rounds * a.n] do
    let (w, t') := splitmix t
    rnd := rnd.push w
    t := t'
  let σ := CT.run (keygen a) (CT.State.ofInputs []
    [("inA", wordsOf a.n 0), ("kr", padRequests a reqs), ("rnd", rnd)])
  ((σ.take "sk" a.np).toList.map intOfWord, natOfWords (σ.take "out" a.n),
    (σ.get "roff").toNat / a.n)

/-- The configuration's literals agree with its parameter set. -/
def cfgOk (a : ActCfg) : Bool :=
  a.n == a.params.limbs && a.np == a.params.n && a.m == a.params.m

/-- Key pairs and shared secrets on random keys and on the keys `0`, `m`, `−m`: the constant-time
action against the specification's action, with fresh randomness for each run. -/
def checkAction (a : ActCfg) (count : Nat) : IO Bool := do
  let P := a.params
  let mut ok ← report s!"{P.name} impl configuration matches the parameters" (cfgOk a)
  let mut s : UInt64 := 0xC51D
  let mut keys : Array (List Int) := #[List.replicate P.n 0, List.replicate P.n (P.m : Int),
    List.replicate P.n (-(P.m : Int))]
  for _ in [0:2 * count] do
    let (e, s') := randKey P s
    keys := keys.push e
    s := s'
  let mut pairs : Array (List Int × List Int) := #[(keys[0]!, keys[1]!), (keys[1]!, keys[2]!)]
  for i in [0:count] do
    pairs := pairs.push (keys[3 + 2 * i]!, keys[4 + 2 * i]!)
  let mut seed : UInt64 := 77
  let mut maxRounds := 0
  for (ea, eb) in pairs do
    let t0 ← IO.monoMsNow
    let pkA := (CSIDH.action P 0 ea).getD 0
    let pkB := (CSIDH.action P 0 eb).getD 0
    let ss := (CSIDH.action P pkB ea).getD 0
    let ss' := (CSIDH.action P pkA eb).getD 0
    let specOk := ss == ss' && CSIDH.validate P pkA && CSIDH.validate P pkB
    let t1 ← IO.monoMsNow
    let (ia, r1) := runAction a 0 ea (seed + 1)
    let (ib, r2) := runAction a 0 eb (seed + 2)
    let (sa, r3) := runAction a pkB ea (seed + 3)
    let (sb, r4) := runAction a pkA eb (seed + 4)
    seed := seed + 4
    maxRounds := max maxRounds (max (max r1 r2) (max r3 r4))
    let t2 ← IO.monoMsNow
    ok := (← report s!"{P.name} spec: [a][b]E₀ = [b][a]E₀, public keys valid ({t1 - t0} ms)" specOk) && ok
    ok := (← report s!"{P.name} impl action = spec: 2 key pairs, 2 shared secrets (rounds {r1} {r2} {r3} {r4}; {t2 - t1} ms)"
      (ia == pkA && ib == pkB && sa == ss && sb == ss)) && ok
  IO.println s!"  (at most {maxRounds} of {a.rounds} rounds used)"
  -- key generation end to end: random requests → (e, [a]E₀)
  for i in [0:2] do
    let (b, s') := randBytes (64 * a.keyBufs) s
    s := s'
    let reqs := (List.range a.keyBufs).map fun k => b.extract (64 * k) (64 * k + 64)
    let (sk, A, _) := runKeygen a reqs (900 + i.toUInt64)
    let got := (sk, A)
    let want := CSIDH.keygen P reqs
    ok := (← report s!"{P.name} impl keygen (sampling + action) = spec keygen, random requests {i}"
      (want == some (got.1, CSIDH.leOfNat P.byteLen got.2))) && ok
  return ok

/-- The constant-time key generation and action on the reference vectors: Alice's key pair from
her recorded random requests, and the shared secret from Bob's public key (`count` vectors; slow in the interpreter). -/
def checkActionVectors (a : ActCfg) (path : System.FilePath) (count : Nat) : IO Bool := do
  let P := a.params
  let mut ok ← report s!"{P.name} impl configuration matches the parameters" (cfgOk a)
  let j ← loadJson path
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  for (vj, i) in (vs.toList.take count).zipIdx do
    let ska ← IO.ofExcept (vj.getObjValAs? (Array Int) "sk_a")
    let pka ← IO.ofExcept (Json.hexField vj "pk_a")
    let pkb ← IO.ofExcept (Json.hexField vj "pk_b")
    let ss ← IO.ofExcept (Json.hexField vj "ss")
    let ra ← IO.ofExcept (Json.hexList vj "keygen_rand_a")
    let t0 ← IO.monoMsNow
    let (sk, A, r1) := runKeygen a ra.toList (1000 + i.toUInt64)
    let okA := sk == ska.toList && CSIDH.leOfNat P.byteLen A == pka
    let t1 ← IO.monoMsNow
    ok := (← report s!"{P.name} impl keygen (sampling + action) vector {i} ({r1} rounds, {t1 - t0} ms)" okA) && ok
    let (S, r2) := runAction a (CSIDH.natOfLE pkb) ska.toList (2000 + i.toUInt64)
    let okS := CSIDH.leOfNat P.byteLen S == ss
    let t2 ← IO.monoMsNow
    ok := (← report s!"{P.name} impl shared-secret action vector {i} ({r2} rounds, {t2 - t1} ms)" okS) && ok
  return ok

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := (args.filter (!·.startsWith "--")).headD vecDir
  let mut ok := true
  ok := (← checkFp "CSIDH-512" ⟨8, CSIDH.csidh512.p⟩ 1000) && ok
  ok := (← checkFp "CSIDH-1024" ⟨16, CSIDH.csidh1024.p⟩ 300) && ok
  ok := (← checkFp "toy" ⟨2, CSIDH.toy.p⟩ 2000) && ok
  ok := (← checkFp "p = 2^64 - 59" ⟨1, 2 ^ 64 - 59⟩ 2000) && ok
  ok := (← checkFp "p = 2^128 - 159" ⟨2, 2 ^ 128 - 159⟩ 2000) && ok
  let done (ok : Bool) : IO UInt32 := do
    IO.println (if ok then "ALL PASS" else "SOME FAILED")
    return if ok then 0 else 1
  if args.contains "--fp-only" then return (← done ok)
  ok := (← checkSample csidh512Cfg (some (dir / "CSIDH-512.json")) 200) && ok
  ok := (← checkSample csidh1024Cfg (some (dir / "CSIDH-1024.json")) 50) && ok
  ok := (← checkSample toyCfg none 200) && ok
  ok := (← checkAction toyCfg 4) && ok
  if args.contains "--full512" then
    ok := (← checkActionVectors csidh512Cfg (dir / "CSIDH-512.json") 1) && ok
  if args.contains "--impl-only" then return (← done ok)
  ok := (← checkSpec CSIDH.csidh512 (dir / "CSIDH-512.json")) && ok
  ok := (← checkSpec CSIDH.csidh1024 (dir / "CSIDH-1024.json")) && ok
  done ok
