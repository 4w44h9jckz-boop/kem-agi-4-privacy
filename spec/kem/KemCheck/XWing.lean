import KemSpec.X25519
import KemImpl.X25519
import KemSpec.XWing.Instance
import KemImpl.XWing

/-!
Check X25519, the classical half of X-Wing: the specification and the constant-time
implementation, on the test vectors of RFC 7748 (sections 5.2 and 6.1, copied below) and on
`x25519.json` from the vector directory (written by `vectors/gen_x25519.py`).

It then checks X-Wing (draft-06), the specification over the ML-KEM-768 and X25519
specifications and the constant-time programs, on the three vectors of draft-06 Appendix C
(`xwing-draft06.json`, written by `vectors/gen_xwing.py`), and on each vector's ciphertext with
its first byte (in `ct_M`) or its last byte (in `ct_X`) flipped, where the implementation must
agree with the specification and the shared secret must change.

Usage: `check-xwing [vector dir] [--million]`. `--million` adds the 1,000,000-iteration test
of section 5.2 for the specification (the implementation always runs 1 and 1,000).
-/

open KemSpec Lean

namespace KemCheck.XWing

def defaultDir : String :=
  "vectors/data"

def hex! (s : String) : Bytes := (ofHex s).getD ByteArray.empty

/-- RFC 7748 section 5.2, single calls: (scalar, u-coordinate, output). -/
def rfcScalarMult : List (String × String × String) := [
  ("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
   "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
   "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"),
  ("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d",
   "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
   "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957")]

/-- RFC 7748 section 5.2, iterated: (iterations, final k). -/
def rfcIterated : List (Nat × String) := [
  (1, "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"),
  (1000, "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"),
  (1000000, "7c3911e0ab2586fd864497297e575e6f3bc601c0883c30df5f4dd2d24f665424")]

/-- RFC 7748 section 6.1. -/
def dhAlicePriv := "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
def dhAlicePub := "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
def dhBobPriv := "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"
def dhBobPub := "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
def dhShared := "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"

/-- The constant-time program run with `CT.run` on scalar `k` and u-coordinate `u`. -/
def implX25519 (k u : Bytes) : Bytes :=
  let σ := CT.State.ofInputs [] [("k", k.toWords), ("u", u.toWords)]
  Bytes.ofWords ((CT.run KemImpl.X25519.x25519Prog σ).take "out" 32)

/-- Section 5.2's iteration with a given X25519 function. -/
def iterateWith (f : Bytes → Bytes → Bytes) (n : Nat) : Bytes := Id.run do
  let mut k := X25519.basePoint
  let mut u := X25519.basePoint
  for _ in [0:n] do
    let k' := f k u
    u := k
    k := k'
  return k

def timed {α : Type} (act : IO α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r ← act
  let t1 ← IO.monoMsNow
  return (r, t1 - t0)

/-- Run every check with one X25519 function; `name` is `spec` or `impl`. -/
def checkAll (name : String) (f : Bytes → Bytes → Bytes) (iters : List Nat)
    (vecs : Array (String × Bytes × Bytes × Bytes)) : IO Bool := do
  let mut ok := true
  for (k, u, out) in rfcScalarMult, i in [0:rfcScalarMult.length] do
    ok := (← report s!"x25519 {name} RFC 7748 5.2 vector {i}" (f (hex! k) (hex! u) == hex! out)) && ok
  for (n, out) in rfcIterated do
    if iters.contains n then
      let (r, ms) ← timed (IO.lazyPure fun _ => iterateWith f n)
      ok := (← report s!"x25519 {name} RFC 7748 5.2 after {n} iterations ({ms} ms)" (r == hex! out)) && ok
  let base := X25519.basePoint
  ok := (← report s!"x25519 {name} RFC 7748 6.1 Alice's public key"
    (f (hex! dhAlicePriv) base == hex! dhAlicePub)) && ok
  ok := (← report s!"x25519 {name} RFC 7748 6.1 Bob's public key"
    (f (hex! dhBobPriv) base == hex! dhBobPub)) && ok
  ok := (← report s!"x25519 {name} RFC 7748 6.1 shared secret, Alice's side"
    (f (hex! dhAlicePriv) (hex! dhBobPub) == hex! dhShared)) && ok
  ok := (← report s!"x25519 {name} RFC 7748 6.1 shared secret, Bob's side"
    (f (hex! dhBobPriv) (hex! dhAlicePub) == hex! dhShared)) && ok
  for (note, k, u, out) in vecs, i in [0:vecs.size] do
    ok := (← report s!"x25519 {name} x25519.json vector {i} ({note})" (f k u == out)) && ok
  return ok

def loadVectors (path : System.FilePath) : IO (Array (String × Bytes × Bytes × Bytes)) := do
  let j ← loadJson path
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  vs.mapM fun vj => IO.ofExcept do
    let note ← vj.getObjValAs? String "note"
    return (note, ← Json.hexField vj "scalar", ← Json.hexField vj "u", ← Json.hexField vj "out")

/-! ## X-Wing -/

structure XVec where
  sk : Bytes
  pk : Bytes
  eseed : Bytes
  ct : Bytes
  ss : Bytes

def loadXWing (path : System.FilePath) : IO (Array XVec) := do
  let j ← loadJson path
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  vs.mapM fun vj => IO.ofExcept do
    return { sk := ← Json.hexField vj "sk", pk := ← Json.hexField vj "pk",
             eseed := ← Json.hexField vj "eseed", ct := ← Json.hexField vj "ct",
             ss := ← Json.hexField vj "ss" }

def implXKeyGen (sk : Bytes) : Bytes :=
  let σ := CT.run KemImpl.XWing.keyGenProg (CT.State.ofInputs [] [("sk", sk.toWords)])
  Bytes.ofWords (σ.take "pk" 1216)

def implXEncaps (pk eseed : Bytes) : Bytes × Bytes :=
  let σ := CT.run KemImpl.XWing.encapsProg
    (CT.State.ofInputs [] [("pk", pk.toWords), ("eseed", eseed.toWords)])
  (Bytes.ofWords (σ.take "ss" 32), Bytes.ofWords (σ.take "ct" 1120))

def implXDecaps (ct sk : Bytes) : Bytes :=
  let σ := CT.run KemImpl.XWing.decapsProg
    (CT.State.ofInputs [] [("sk", sk.toWords), ("ct", ct.toWords)])
  Bytes.ofWords (σ.take "ss" 32)

def flipAt (b : Bytes) (i : Nat) : Bytes := b.set! i (b.get! i ^^^ 1)

def checkXWing (vecs : Array XVec) : IO Bool := do
  let P := KemSpec.XWing.spec
  let mut ok := true
  for x in vecs, i in [0:vecs.size] do
    let (sk', pk) := KemSpec.XWing.generateKeyPairDerand P x.sk
    ok := (← report s!"xwing spec vector {i} keygen" (sk' == x.sk && pk == x.pk)) && ok
    ok := (← report s!"xwing spec vector {i} encaps"
      (KemSpec.XWing.encapsulateDerand P x.pk x.eseed == (x.ss, x.ct))) && ok
    ok := (← report s!"xwing spec vector {i} decaps" (KemSpec.XWing.decapsulate P x.ct x.sk == x.ss)) && ok
    ok := (← report s!"xwing impl vector {i} keygen" (implXKeyGen x.sk == x.pk)) && ok
    ok := (← report s!"xwing impl vector {i} encaps" (implXEncaps x.pk x.eseed == (x.ss, x.ct))) && ok
    ok := (← report s!"xwing impl vector {i} decaps" (implXDecaps x.ct x.sk == x.ss)) && ok
    for (part, j) in [("ct_M", 0), ("ct_X", 1119)] do
      let bad := flipAt x.ct j
      let s := KemSpec.XWing.decapsulate P bad x.sk
      ok := (← report s!"xwing vector {i} decaps with a byte of {part} flipped: impl = spec, ss changes"
        (implXDecaps bad x.sk == s && s != x.ss)) && ok
  return ok

end KemCheck.XWing

open KemCheck.XWing in
def main (args : List String) : IO UInt32 := do
  let million := args.contains "--million"
  let dir := (args.filter (· ≠ "--million")).headD defaultDir
  let vecs ← loadVectors (System.FilePath.mk dir / "x25519.json")
  let mut ok := true
  let specIters := if million then [1, 1000, 1000000] else [1, 1000]
  let (r, ms) ← timed (checkAll "spec" X25519.x25519 specIters vecs)
  ok := r && ok
  IO.println s!"spec checks: {ms} ms"
  let (r, ms) ← timed (checkAll "impl" implX25519 [1, 1000] vecs)
  ok := r && ok
  IO.println s!"impl checks: {ms} ms"
  let xv ← loadXWing (System.FilePath.mk dir / "xwing-draft06.json")
  let (r, ms) ← timed (checkXWing xv)
  ok := r && ok
  IO.println s!"X-Wing checks: {ms} ms"
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
