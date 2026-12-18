import A64.Tests
import A64.Entries

/-!
`emit-a64 [DIR] [--model-fuel=N] [--no-families]`: write the tests' and the KEM programs'
listings and code to `DIR` (default `out`), with `DIR/manifest.tsv` listing each one's size and
checks. The tests always run under the model; with `--model-fuel=N`, the Keccak programs and
the negative controls also do, for at most `N` steps each.
-/

open A64

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := (args.filter (!·.startsWith "--")).headD "out"
  let fuel := ((args.find? (·.startsWith "--model-fuel=")).bind
    fun a => (a.drop "--model-fuel=".length).toString.toNat?).getD 0
  IO.FS.createDirAll dir
  IO.println header
  let acc ← IO.mkRef ([] : List Result)
  let ts ← Tests.run dir
  acc.modify (· ++ ts)
  Entries.small dir acc fuel
  unless args.contains "--no-families" do Entries.families dir acc
  let rs ← acc.get
  IO.FS.writeFile (dir / "manifest.tsv") (header ++ "\n" ++ "\n".intercalate (rs.map (·.line)) ++ "\n")
  let bad := rs.filter (!·.ok)
  IO.println s!"{rs.length - bad.length} of {rs.length} ok"
  return if bad.isEmpty then 0 else 1
