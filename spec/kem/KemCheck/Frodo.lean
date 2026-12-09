import KemSpec.Frodo
import KemImpl.Frodo

/-! Check the FrodoKEM specification and the constant-time implementation on the liboqs
vectors. -/

open KemSpec Lean

namespace KemCheck.Frodo

def defaultDir : String :=
  "/tmp/claude-0/-home-user-kem-agi-4-privacy/58897219-6f24-5d93-b3da-d72f63eeeb22/scratchpad/kemvec/out"

def paramSets : List Frodo.Params := [
  Frodo.frodo640 false .shake, Frodo.frodo640 false .aes,
  Frodo.frodo976 false .shake, Frodo.frodo976 false .aes,
  Frodo.frodo1344 false .shake, Frodo.frodo1344 false .aes,
  Frodo.frodo640 true .shake, Frodo.frodo640 true .aes]

def concatAll (bs : Array Bytes) : Bytes := bs.foldl (· ++ ·) ByteArray.empty

/-- FIPS 197 Appendix B. -/
def aesOk : Bool :=
  match ofHex "2b7e151628aed2a6abf7158809cf4f3c", ofHex "3243f6a8885a308d313198a2e0370734",
      ofHex "3925841d02dc09fbdc118597196a0b32" with
  | some k, some m, some c => AES.aes128 k m == c
  | _, _, _ => false

open CT in
/-- The AES program of the implementation on FIPS 197 Appendix B: key in `key`, plaintext in
`pt`, ciphertext out of `ae_n0..3`. -/
def aesImplOk : Bool :=
  match ofHex "2b7e151628aed2a6abf7158809cf4f3c", ofHex "3243f6a8885a308d313198a2e0370734",
      ofHex "3925841d02dc09fbdc118597196a0b32" with
  | some k, some m, some c =>
    let w := fun c => KemImpl.Frodo.AES.packE (v ("p" ++ toString (4 * c))) (v ("p" ++ toString (4 * c + 1)))
      (v ("p" ++ toString (4 * c + 2))) (v ("p" ++ toString (4 * c + 3)))
    let prog := block <|
      [KemImpl.Frodo.AES.setup "key" 0] ++
      (List.range 16).map (fun i => ld ("p" ++ toString i) "pt" (.const i.toUInt64)) ++
      [KemImpl.Frodo.AES.encrypt ((List.range 4).map w)] ++
      (List.range 16).map (fun i => st "out" (.const i.toUInt64)
        (KemImpl.Frodo.AES.byteOf (v (KemImpl.Frodo.AES.nxt (i / 4))) (i % 4)))
    let σ := CT.State.ofInputs [] [("key", k.toWords), ("pt", m.toWords)]
    Bytes.ofWords ((CT.run prog σ).take "out" 16) == c
  | _, _, _ => false

/-- Run key generation in the constant-time language. -/
def implKeyGen (p : Frodo.Params) (rand : Bytes) : Bytes × Bytes :=
  let σ := CT.State.ofInputs [] [("rand", rand.toWords)]
  let σ' := CT.run (KemImpl.Frodo.keyGen p) σ
  (Bytes.ofWords (σ'.take "pk" p.pkBytes), Bytes.ofWords (σ'.take "sk" p.skBytes))

def implEncaps (p : Frodo.Params) (pk rand : Bytes) : Bytes × Bytes :=
  let σ := CT.State.ofInputs [] [("pk", pk.toWords), ("rand", rand.toWords)]
  let σ' := CT.run (KemImpl.Frodo.encaps p) σ
  (Bytes.ofWords (σ'.take "ct" p.ctBytes), Bytes.ofWords (σ'.take "ss" p.lenSec))

/-- Decapsulation takes the secret key's four fields as separate arrays. -/
def implDecaps (p : Frodo.Params) (sk ct : Bytes) : Bytes :=
  let stOff := p.lenSec + p.pkBytes
  let σ := CT.State.ofInputs [] [("ct", ct.toWords),
    ("sk_s", (sk.slice 0 p.lenSec).toWords),
    ("pk", (sk.slice p.lenSec p.pkBytes).toWords),
    ("sk_ST", (sk.slice stOff (2 * p.n * p.nbar)).toWords),
    ("pkh", (sk.slice (stOff + 2 * p.n * p.nbar) p.lenSec).toWords)]
  Bytes.ofWords ((CT.run (KemImpl.Frodo.decaps p) σ).take "ss" p.lenSec)

def timeIt {α} (x : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoMsNow
  let r := x ()
  let t1 ← IO.monoMsNow
  pure (r, t1 - t0)

end KemCheck.Frodo

open KemCheck.Frodo in
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD defaultDir
  let flags := ["--spec-only", "--impl-only"]
  let only := (args.drop 1).filter (!flags.contains ·)
  let skipImpl := (args.drop 1).contains "--spec-only"
  let skipSpec := (args.drop 1).contains "--impl-only"
  let mut ok := true
  ok := (← report "AES-128 spec, FIPS 197 Appendix B" aesOk) && ok
  ok := (← report "AES-128 impl, FIPS 197 Appendix B" aesImplOk) && ok
  for p in paramSets do
    if !only.isEmpty && !only.contains p.name then continue
    let j ← loadJson (dir / s!"{p.name}.json")
    let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
    for (vj, i) in vs.zipIdx do
      let kr ← IO.ofExcept (Json.hexList vj "keygen_rand")
      let er ← IO.ofExcept (Json.hexList vj "encaps_rand")
      let pk ← IO.ofExcept (Json.hexField vj "pk")
      let sk ← IO.ofExcept (Json.hexField vj "sk")
      let ct ← IO.ofExcept (Json.hexField vj "ct")
      let ss ← IO.ofExcept (Json.hexField vj "ss")
      let ctBad ← IO.ofExcept (Json.hexField vj "ct_bad")
      let ssBad ← IO.ofExcept (Json.hexField vj "ss_bad")
      if !skipSpec then
        let ((pk', sk'), t1) ← timeIt fun _ => Frodo.keyGen p (concatAll kr)
        ok := (← report s!"{p.name} spec keygen vector {i} ({t1} ms)" (pk' == pk && sk' == sk)) && ok
        let ((ct', ss'), t2) ← timeIt fun _ => Frodo.encaps p pk (concatAll er)
        ok := (← report s!"{p.name} spec encaps vector {i} ({t2} ms)" (ct' == ct && ss' == ss)) && ok
        let (ssD, t3) ← timeIt fun _ => Frodo.decaps p sk ct
        ok := (← report s!"{p.name} spec decaps vector {i} ({t3} ms)" (ssD == ss)) && ok
        let (ssB, t4) ← timeIt fun _ => Frodo.decaps p sk ctBad
        ok := (← report s!"{p.name} spec decaps ct_bad vector {i} ({t4} ms)" (ssB == ssBad)) && ok
      if skipImpl then continue
      let ((pk', sk'), t1) ← timeIt fun _ => implKeyGen p (concatAll kr)
      ok := (← report s!"{p.name} impl keygen vector {i} ({t1} ms)" (pk' == pk && sk' == sk)) && ok
      let ((ct', ss'), t2) ← timeIt fun _ => implEncaps p pk (concatAll er)
      ok := (← report s!"{p.name} impl encaps vector {i} ({t2} ms)" (ct' == ct && ss' == ss)) && ok
      let (ssD, t3) ← timeIt fun _ => implDecaps p sk ct
      ok := (← report s!"{p.name} impl decaps vector {i} ({t3} ms)" (ssD == ss)) && ok
      let (ssB, t4) ← timeIt fun _ => implDecaps p sk ctBad
      ok := (← report s!"{p.name} impl decaps ct_bad vector {i} ({t4} ms)" (ssB == ssBad)) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
