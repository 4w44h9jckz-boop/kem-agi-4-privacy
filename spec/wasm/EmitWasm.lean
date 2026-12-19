import WasmEmit.Entries

/-!
`emit-wasm [DIR] [--no-families]`: write the tests' and the KEM programs' modules (`NAME.wasm`,
`NAME.wat`), layouts and blocks to `DIR` (default `out`), with `DIR/manifest.tsv` listing each
one's size and checks. With `--no-families`, only the tests, the Keccak programs and the
negative controls.
-/

open WasmEmit

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := (args.filter (!·.startsWith "--")).headD "out"
  IO.FS.createDirAll dir
  IO.println header
  let acc ← IO.mkRef ([] : List Result)
  let ts ← Tests.run dir
  acc.modify (· ++ ts)
  Entries.small dir acc
  unless args.contains "--no-families" do Entries.families dir acc
  let rs ← acc.get
  IO.FS.writeFile (dir / "manifest.tsv") (header ++ "\n" ++ "\n".intercalate (rs.map (·.line)) ++ "\n")
  let bad := rs.filter (!·.ok)
  IO.println s!"{rs.length - bad.length} of {rs.length} ok"
  return if bad.isEmpty then 0 else 1
