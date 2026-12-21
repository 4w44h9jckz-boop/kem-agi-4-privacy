import WasmEmit.Entries
import WasmEmit.EmitL

/-!
`emit-wasm [DIR] [--no-families] [--locals]`: write the tests' and the KEM programs' modules
(`NAME.wasm`, `NAME.wat`), layouts and blocks to `DIR` (default `out`), with `DIR/manifest.tsv`
listing each one's size and checks. With `--no-families`, only the tests, the Keccak programs and
the negative controls. With `--locals`, the modules of the second emitter (`compileL`, PLAN 14.8),
which keeps the variables in Wasm locals; the other files are the same.
-/

open WasmEmit

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := (args.filter (!·.startsWith "--")).headD "out"
  let comp : Layout → CT.Stmt → M Wasm.Module := if args.contains "--locals" then compileL else compile
  IO.FS.createDirAll dir
  IO.println header
  let acc ← IO.mkRef ([] : List Result)
  let ts ← Tests.run dir comp
  acc.modify (· ++ ts)
  Entries.small dir acc comp
  unless args.contains "--no-families" do Entries.families dir acc comp
  let rs ← acc.get
  IO.FS.writeFile (dir / "manifest.tsv") (header ++ "\n" ++ "\n".intercalate (rs.map (·.line)) ++ "\n")
  let bad := rs.filter (!·.ok)
  IO.println s!"{rs.length - bad.length} of {rs.length} ok"
  return if bad.isEmpty then 0 else 1
