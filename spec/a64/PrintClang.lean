import A64.Clang.Code

/-!
`print-clang DIR`: write `DIR/cmov32.c` (`A64.Clang.source`) and print `A64.Clang.words`, one
hex word per line, for `clang.py` to compare with what clang gives.
-/

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "."
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "cmov32.c") A64.Clang.source
  for w in A64.Clang.words do
    IO.println (String.ofList (Nat.toDigits 16 w.toNat))
  return 0
