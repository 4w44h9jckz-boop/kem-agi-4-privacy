import Lean.Data.Json

/-!
# Bytes, hex and test-vector files

Shared by every family's specification and check.
-/

namespace KemSpec

abbrev Bytes := ByteArray

def hexDigit (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10).toUInt8
  else none

def ofHex (s : String) : Option Bytes := Id.run do
  let cs := s.toList.toArray
  if cs.size % 2 ≠ 0 then return none
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    match hexDigit cs[2 * i]!, hexDigit cs[2 * i + 1]! with
    | some h, some l => out := out.push (h * 16 + l)
    | _, _ => return none
  return some out

def toHex (b : Bytes) : String :=
  let d := "0123456789abcdef".toList.toArray
  b.foldl (fun s x => s.push d[(x / 16).toNat]! |>.push d[(x % 16).toNat]!) ""

def Bytes.ofList (l : List UInt8) : Bytes := ⟨l.toArray⟩

/-- Bytes as words, one byte per word (the layout the constant-time programs use). -/
def Bytes.toWords (b : Bytes) : Array UInt64 := b.data.map (·.toUInt64)
def Bytes.ofWords (w : Array UInt64) : Bytes := ⟨w.map (·.toUInt8)⟩

def Bytes.slice (b : Bytes) (off len : Nat) : Bytes := b.extract off (off + len)

/-! ## Test-vector files

`vectors.json` files hold, per algorithm, a list of objects whose fields are hex strings or
lists of hex strings. -/

open Lean in
def loadJson (path : System.FilePath) : IO Json := do
  let s ← IO.FS.readFile path
  match Json.parse s with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{path}: {e}")

open Lean in
def Json.hexField (j : Json) (k : String) : Except String Bytes := do
  let s ← j.getObjValAs? String k
  match ofHex s with
  | some b => pure b
  | none => throw s!"field {k}: not hex"

open Lean in
def Json.hexList (j : Json) (k : String) : Except String (Array Bytes) := do
  let a ← j.getObjValAs? (Array String) k
  a.mapM fun s => match ofHex s with
    | some b => pure b
    | none => throw s!"field {k}: not hex"

/-- Print a pass/fail line and return whether it passed. -/
def report (name : String) (ok : Bool) : IO Bool := do
  IO.println s!"{if ok then "PASS" else "FAIL"} {name}"
  pure ok

end KemSpec
