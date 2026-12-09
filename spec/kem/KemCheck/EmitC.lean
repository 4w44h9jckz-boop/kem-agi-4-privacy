import CT.EmitC
import KemImpl.Keccak

/-!
Write each registered program as C with a test driver, its input, and the output the Lean
interpreter computes, for `ctc/run.sh` to compile, compare and run under valgrind.
-/

open CT KemSpec

structure Entry where
  name : String
  prog : Stmt
  /-- Parameter arrays with their sizes and input contents (outputs start empty). -/
  io : List (Arr × Nat × Array Word)
  secret : List Arr
  out : List Arr

def deterministicBytes (seed n : Nat) : Array Word :=
  (Array.range n).map fun i => ((i * 131 + seed * 7919 + i * i * 17) % 256).toUInt64

/-- A table lookup at a secret index. -/
def negSecretIndex : Stmt := block [
  forR "i" 0 16 (st "tbl" (v "i") (v "i" * 3)),
  ld "s" "in" 0, ld "x" "tbl" (v "s" &&& 15), st "out" 0 (v "x")]

/-- A branch on a secret bit. One arm runs a loop, so compilers cannot turn the branch into a
conditional move (with single assignments in both arms, gcc and clang both do, and memcheck then
has nothing to report; with a loop that only updates a scalar, clang -O3 still does). -/
def negSecretBranch : Stmt := block [
  ld "s" "in" 0,
  ifNZ (v "s" &&& 1)
    (forR "i" 0 64 (st "tbl" (v "i") (v "i" * 3)))
    (st "out" 0 2),
  ld "x" "tbl" 5, ld "y" "out" 0, st "out" 0 (v "x" + v "y")]

example : check .std ⟨["i"], ["tbl"]⟩ negSecretIndex = false := by decide +kernel
example : check .std ⟨[], []⟩ negSecretBranch = false := by decide +kernel

def entries : List Entry := [
  { name := "shake256_100_200", prog := KemImpl.Keccak.shake256 "h_" "in" 0 100 "out" 0 200,
    io := [("in", 100, deterministicBytes 1 100), ("out", 200, #[])], secret := ["in"], out := ["out"] },
  { name := "sha3_512_200", prog := KemImpl.Keccak.sha3_512 "h_" "in" 0 200 "out" 0,
    io := [("in", 200, deterministicBytes 2 200), ("out", 64, #[])], secret := ["in"], out := ["out"] },
  { name := "shake128_34_840", prog := KemImpl.Keccak.shake128 "h_" "in" 0 34 "out" 0 840,
    io := [("in", 34, deterministicBytes 3 34), ("out", 840, #[])], secret := ["in"], out := ["out"] },
  -- Negative controls: `check` rejects these, and memcheck must flag them.
  { name := "neg_secret_index", prog := negSecretIndex,
    io := [("in", 1, #[7]), ("out", 1, #[])], secret := ["in"], out := ["out"] },
  { name := "neg_secret_branch", prog := negSecretBranch,
    io := [("in", 1, #[7]), ("out", 1, #[])], secret := ["in"], out := ["out"] }]



def emit (dir : System.FilePath) (e : Entry) : IO Unit := do
  let σ0 := State.ofInputs [] (e.io.map fun (a, _, xs) => (a, xs))
  let σ := run e.prog σ0
  let ioNames := e.io.map (·.1)
  let tmp := EmitC.sizesFromRun σ ioNames
  let io := e.io.map fun (a, n, _) => (a, n)
  let c := EmitC.prelude ++ EmitC.function e.name e.prog io tmp ++ EmitC.driver e.name io e.secret e.out
  IO.FS.writeFile (dir / s!"{e.name}.c") c
  IO.FS.writeFile (dir / s!"{e.name}.in") (EmitC.driverInput (e.io.map (·.2.2)))
  let expected := e.out.foldl (fun acc a =>
    let n := (e.io.find? (·.1 == a)).map (·.2.1) |>.getD 0
    let xs := σ.take a (max n 1)
    acc ++ a ++ " " ++ toString xs.size ++
      xs.foldl (fun s w => s ++ " " ++ String.ofList (Nat.toDigits 16 w.toNat)) "" ++ "\n") ""
  IO.FS.writeFile (dir / s!"{e.name}.expected") expected
  IO.println s!"wrote {e.name}"

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "ctc/out"
  IO.FS.createDirAll dir
  for e in entries do emit dir e
  return 0
