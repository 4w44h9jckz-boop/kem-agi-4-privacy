import KemSpec.Keccak
import KemImpl.Keccak
import KemImpl.MLKEM.Hash

/-! Check the SHA-3/SHAKE spec and the constant-time implementations on `vectors/keccak.json`:
the array sponge of `KemImpl.Keccak`, which the other families use, and ML-KEM's sponge and
SampleNTT's XOF on 25 lane variables (`KemImpl.MLKEM.spongeS`, `xofAbsorbS`, `xofBlockS`). -/

open KemSpec Lean

def runImpl (prog : Bytes → CT.Stmt) (m : Bytes) (outLen : Nat) : Bytes :=
  let σ := CT.State.ofInputs [] [("in", m.toWords)]
  Bytes.ofWords ((CT.run (prog m) σ).take "out" outLen)

/-- SampleNTT's XOF on `m` (fewer than 168 bytes): absorb, then `blocks` blocks of 168 bytes. -/
def runXof (m : Bytes) (blocks : Nat) : Bytes := Id.run do
  let σ := CT.State.ofInputs [] [("in", m.toWords)]
  let mut σ := CT.run (CT.block [KemImpl.MLKEM.keccakTablesS ("x_" ++ "f"),
    KemImpl.MLKEM.xofAbsorbS "x_" "S" "in" 0 m.size]) σ
  let mut out : Array UInt64 := #[]
  for _ in [0:blocks] do
    σ := CT.run (KemImpl.MLKEM.xofBlockS "x_" "S" "out") σ
    out := out ++ σ.take "out" 168
  return Bytes.ofWords out

def main (args : List String) : IO UInt32 := do
  let path := args.headD "vectors/keccak.json"
  let j ← loadJson path
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "vectors")
  let mut ok := true
  for (vj, i) in vs.zipIdx do
    let m ← IO.ofExcept (Json.hexField vj "msg")
    let e256 ← IO.ofExcept (Json.hexField vj "sha3_256")
    let e512 ← IO.ofExcept (Json.hexField vj "sha3_512")
    let e128 ← IO.ofExcept (Json.hexField vj "shake128_500")
    let es256 ← IO.ofExcept (Json.hexField vj "shake256_300")
    let n := m.size
    let specOk := Keccak.sha3_256 m == e256 && Keccak.sha3_512 m == e512 &&
      Keccak.shake128 m 500 == e128 && Keccak.shake256 m 300 == es256
    let implOk :=
      runImpl (fun _ => KemImpl.Keccak.sha3_256 "h_" "in" 0 n "out" 0) m 32 == e256 &&
      runImpl (fun _ => KemImpl.Keccak.sha3_512 "h_" "in" 0 n "out" 0) m 64 == e512 &&
      runImpl (fun _ => KemImpl.Keccak.shake128 "h_" "in" 0 n "out" 0 500) m 500 == e128 &&
      runImpl (fun _ => KemImpl.Keccak.shake256 "h_" "in" 0 n "out" 0 300) m 300 == es256
    let laneOk :=
      runImpl (fun _ => KemImpl.MLKEM.sha3_256S "h_" "T" "in" 0 n "out" 0) m 32 == e256 &&
      runImpl (fun _ => KemImpl.MLKEM.sha3_512S "h_" "T" "in" 0 n "out" 0) m 64 == e512 &&
      runImpl (fun _ => KemImpl.MLKEM.spongeS "h_" "T" 168 0x1F "in" 0 n "out" 0 500) m 500 ==
        e128 &&
      runImpl (fun _ => KemImpl.MLKEM.shake256S "h_" "T" "in" 0 n "out" 0 300) m 300 == es256 &&
      (168 ≤ n || (runXof m 3).extract 0 500 == e128)
    ok := (← report s!"keccak spec vector {i} (len {n})" specOk) && ok
    ok := (← report s!"keccak impl vector {i} (len {n})" implOk) && ok
    ok := (← report s!"keccak lane impl vector {i} (len {n})" laneOk) && ok
  IO.println (if ok then "ALL PASS" else "SOME FAILED")
  return if ok then 0 else 1
