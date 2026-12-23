import CT.EmitRust
import KemImpl.MLKEMPrepared
import KemImpl.XWingPrepared
import KemImpl.XWingCombine
import KemImpl.MLKEMEncapsPrepared
import KemImpl.XWingEncapsPrepared

/-!
Write the generated files of the Rust crate in `spec/kem/rust`: one module per scheme with the
programs of `KemImpl.MLKEM` (ML-KEM-512, ML-KEM-768 and ML-KEM-1024) and `KemImpl.XWing`, and
their prepared-key programs for the receiver (`KemImpl.MLKEMPrepared`, `KemImpl.XWingPrepared`)
and for the sender (`KemImpl.MLKEMEncapsPrepared`, `KemImpl.XWingEncapsPrepared`), X-Wing's X25519
half and combiner (`KemImpl.XWingCombine`), printed by `CT.EmitRust`, a test-only module with
SampleNTT on its own, and the inputs and outputs of the
Lean interpreter on fixed inputs, which the crate's tests compare against. The prepared-key
functions come after the others in each module, the sender's last, so adding them left the
others as they were. ML-KEM's `prepareEkProg p` is `prepareProg p` (`prepareEkProg_eq`), so the
crate's ML-KEM `prepare_ek` calls the printed `prepare`; X-Wing's reads `pk` and is printed as
`prepare_ek`.

Each program is run in the interpreter first: the sizes of its temporary arrays are the sizes
that run reached (for these programs indices depend only on public lengths, and Rust's bounds
checks stop the program if one is ever exceeded), and the interpreter's outputs are the expected
values. A parameter array the run grows beyond the size given is an error.

Barriers go on the values `CT.EmitRust.strict` leaves secret: every parameter array is secret,
the receiver's public key and the ciphertext included. Each function is printed only if `check`
passes with that policy, evaluated here by compiled code, not by the kernel.

Usage, from spec/kem: `lake exe emit-rust [DIR]` (default `rust`).
-/

open CT KemSpec

namespace KemCheck.EmitRust

def bytes (seed n : Nat) : Array Word :=
  (Array.range n).map fun i => ((i * 131 + seed * 7919 + i * i * 17) % 256).toUInt64

def arrSize (σ : State) (a : Arr) : Nat := (σ.mem[a]?.map (·.size)).getD 0

/-- An array for the test data: `a=HEX` with two hex digits a word if every word is below 256,
else `a:w=HEX` with four. -/
def field (a : Arr) (xs : Array Word) : String :=
  let wide := xs.any (· > 255)
  let w := if wide then 4 else 2
  let body := xs.foldl (fun s x =>
    let d := Nat.toDigits 16 x.toNat
    s ++ String.ofList (List.replicate (w - d.length) '0') ++ String.ofList d) ""
  s!" {a}{if wide then ":w" else ""}={body}"

/-- The Rust function for `prog`, a line for the test data, and the outputs. Parameter arrays
are the inputs (with their contents) and the outputs (with their sizes); `ret` is a variable
the function returns. -/
def gen (fn : String) (prog : Stmt) (ins : List (Arr × Array Word)) (outs : List (Arr × Nat))
    (ret : Option Var := none) : IO (String × String × Array (Array Word)) := do
  let σ ← IO.lazyPure fun _ => run prog (State.ofInputs [] ins)
  let io := ins.map (fun (a, xs) => (a, xs.size)) ++ outs
  for (a, n) in io do
    if arrSize σ a > n then throw <| IO.userError s!"{fn}: the run grows {a} to {arrSize σ a} > {n}"
  let tmp := EmitC.sizesFromRun σ (io.map (·.1))
  let pol := EmitRust.strict prog (io.map (·.1))
  unless check .std pol prog do
    throw <| IO.userError s!"{fn}: check fails with every parameter array secret"
  let res := outs.map fun (a, n) => σ.take a n
  let line := s!"{fn}" ++
    ins.foldl (fun s (a, xs) => s ++ field a xs) "" ++ " ->" ++
    (outs.zip res).foldl (fun s ((a, _), xs) => s ++ field a xs) "" ++
    (match ret with | some x => s!" ret={σ.get x}" | none => "")
  IO.println (s!"{fn}: {tmp.length} temporary arrays; public without a barrier: " ++
    s!"{pol.pubVars.length} of {(EmitC.dedup (EmitC.vars prog)).length} variables, " ++
    s!"{pol.pubArrs.length} of {(EmitC.dedup (EmitRust.arrs prog)).length} arrays")
  (← IO.getStdout).flush
  return (EmitRust.function fn prog io tmp ret pol, line, res.toArray)

/-- The module for one ML-KEM parameter set, and its test lines. The decapsulation cases are run
on the ciphertext encapsulation produced and on one with a byte changed. The prepared
encapsulation is run on the encapsulation's inputs and must give its outputs. -/
def mlkem (p : KemSpec.MLKEM.Params) (seed : Nat) : IO (String × List String) := do
  let (kg, l1, o) ← gen "keygen" (KemImpl.MLKEM.keyGenProg p) [("d", bytes seed 32), ("z", bytes (seed + 1) 32)]
    [("ek", p.ekLen), ("dk", p.dkLen)]
  let (ek, dk) := (o[0]!, o[1]!)
  let (en, l2, o) ← gen "encaps" (KemImpl.MLKEM.encapsProg p) [("ek", ek), ("m", bytes (seed + 2) 32)]
    [("ct", p.ctLen), ("ss", 32)]
  let (ct, ss) := (o[0]!, o[1]!)
  let ekc := dk.extract (384 * p.k) (768 * p.k + 32)
  let (de, l3, _) ← gen "decaps" (KemImpl.MLKEM.decapsProg p) [("dk", dk), ("ek", ekc), ("ct", ct)]
    [("ss", 32)]
  let bad := ct.set! 5 (ct[5]! ^^^ 1)
  let (_, l4, _) ← gen "decaps" (KemImpl.MLKEM.decapsProg p) [("dk", dk), ("ek", ekc), ("ct", bad)]
    [("ss", 32)]
  let (ec, l5, _) ← gen "ek_check" (KemImpl.MLKEM.ekCheckProg p) [("ek", ek)] [] (some "Mok")
  -- an encapsulation key with a coefficient ≥ q: bytes 0..2 = ff ff ff
  let ekBad := (ek.set! 0 255).set! 1 255
  let (_, l6, _) ← gen "ek_check" (KemImpl.MLKEM.ekCheckProg p) [("ek", ekBad)] [] (some "Mok")
  let (dc, l7, _) ← gen "dk_check" (KemImpl.MLKEM.dkCheckProg p) [("dk", dk)] [] (some "Mok")
  let dkBad := dk.set! (768 * p.k + 40) (dk[768 * p.k + 40]! ^^^ 1)
  let (_, l8, _) ← gen "dk_check" (KemImpl.MLKEM.dkCheckProg p) [("dk", dkBad)] [] (some "Mok")
  let (pr, l9, o) ← gen "prepare" (KemImpl.MLKEM.prepareProg p) [("ek", ekc)]
    [("MEA", 256 * p.k * p.k)]
  let a := o[0]!
  let (dp, l10, _) ← gen "decaps_prepared" (KemImpl.MLKEM.decapsPreparedProg p)
    [("dk", dk), ("ek", ekc), ("MEA", a), ("ct", ct)] [("ss", 32)]
  let (_, l11, _) ← gen "decaps_prepared" (KemImpl.MLKEM.decapsPreparedProg p)
    [("dk", dk), ("ek", ekc), ("MEA", a), ("ct", bad)] [("ss", 32)]
  let (ep, l12, o) ← gen "encaps_prepared" (KemImpl.MLKEM.encapsPreparedProg p)
    [("ek", ek), ("MEA", a), ("m", bytes (seed + 2) 32)] [("ct", p.ctLen), ("ss", 32)]
  unless o[0]! == ct && o[1]! == ss do
    throw <| IO.userError s!"{p.name}: encaps_prepared differs from encaps"
  return (EmitRust.prelude ++ "\n" ++ kg ++ "\n" ++ en ++ "\n" ++ de ++ "\n" ++ ec ++ "\n" ++ dc ++
      "\n" ++ pr ++ "\n" ++ dp ++ "\n" ++ ep,
    [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12].map (s!"{p.name} " ++ ·))

/-- ML-KEM-768's shared secret of `ct` (1088 bytes) under `dk` and the `ek` it holds, from the
interpreter: `combine`'s input `WssM`. -/
def mlkem768Ss (dk ek ct : Array Word) : Array Word :=
  (run (KemImpl.MLKEM.decapsProg KemSpec.MLKEM.mlkem768)
    (State.ofInputs [] [("dk", dk), ("ek", ek), ("ct", ct)])).take "ss" 32

/-- The module for X-Wing, and its test lines, as for ML-KEM. -/
def xwing (seed : Nat) : IO (String × List String) := do
  let sk := bytes seed 32
  let (kg, l1, o) ← gen "keygen" KemImpl.XWing.keyGenProg [("sk", sk)] [("pk", 1216)]
  let pk := o[0]!
  let (en, l2, o) ← gen "encaps" KemImpl.XWing.encapsProg [("pk", pk), ("eseed", bytes (seed + 1) 64)]
    [("ct", 1120), ("ss", 32)]
  let (ct, ss) := (o[0]!, o[1]!)
  let (de, l3, _) ← gen "decaps" KemImpl.XWing.decapsProg [("sk", sk), ("ct", ct)] [("ss", 32)]
  let bad := ct.set! 5 (ct[5]! ^^^ 1)
  let (_, l4, _) ← gen "decaps" KemImpl.XWing.decapsProg [("sk", sk), ("ct", bad)] [("ss", 32)]
  let (pr, l5, o) ← gen "prepare" KemImpl.XWing.prepareProg [("sk", sk)]
    [("WekM", 1184), ("WdkM", 2400), ("WskX", 32), ("WpkXs", 32), ("MdEA", 2304)]
  let key := [("WekM", o[0]!), ("WdkM", o[1]!), ("WskX", o[2]!), ("WpkXs", o[3]!), ("MdEA", o[4]!)]
  let (dp, l6, _) ← gen "decaps_prepared" KemImpl.XWing.decapsPreparedProg (key ++ [("ct", ct)])
    [("ss", 32)]
  let (_, l7, _) ← gen "decaps_prepared" KemImpl.XWing.decapsPreparedProg (key ++ [("ct", bad)])
    [("ss", 32)]
  -- `combine` on the prepared key's X25519 arrays, with `WssM` the ML-KEM-768 shared secret of the
  -- ciphertext's first 1088 bytes under the prepared key, so its outputs are `decaps_prepared`'s
  let comb (c : Array Word) := [("WskX", o[2]!), ("WpkXs", o[3]!),
    ("WssM", mlkem768Ss o[1]! o[0]! (c.extract 0 1088)), ("ct", c)]
  let (cb, l8, _) ← gen "combine" KemImpl.XWing.combineProg (comb ct) [("ss", 32)]
  let (_, l9, _) ← gen "combine" KemImpl.XWing.combineProg (comb bad) [("ss", 32)]
  let (pe, l10, o) ← gen "prepare_ek" KemImpl.XWing.prepareEkProg [("pk", pk)] [("MeEA", 2304)]
  let (ep, l11, o) ← gen "encaps_prepared" KemImpl.XWing.encapsPreparedProg
    [("pk", pk), ("MeEA", o[0]!), ("eseed", bytes (seed + 1) 64)] [("ct", 1120), ("ss", 32)]
  unless o[0]! == ct && o[1]! == ss do
    throw <| IO.userError "X-Wing: encaps_prepared differs from encaps"
  return (EmitRust.prelude ++ "\n" ++ kg ++ "\n" ++ en ++ "\n" ++ de ++ "\n" ++ pr ++ "\n" ++ dp ++
      "\n" ++ cb ++ "\n" ++ pe ++ "\n" ++ ep,
    [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11].map ("X-Wing " ++ ·))

/-- SampleNTT on its own, for ML-KEM-768's `k = 3`, with the usual 5 blocks and with 1 block,
which takes the rare branch on every entry (`KemImpl/MLKEM/Sample.lean`). -/
def sample (seed : Nat) : IO (String × List String) := do
  let rho := bytes seed 32
  let (f5, l1, _) ← gen "gen_matrix_5" (KemImpl.MLKEM.genMatrixS "Ta" 3 ⟨"rho", 0⟩ "A" 5)
    [("rho", rho)] [("A", 2304)]
  let (f1, l2, _) ← gen "gen_matrix_1" (KemImpl.MLKEM.genMatrixS "Ta" 3 ⟨"rho", 0⟩ "A" 1)
    [("rho", rho)] [("A", 2304)]
  return (EmitRust.prelude ++ "\n" ++ f5 ++ "\n" ++ f1, [l1, l2].map ("SampleNTT " ++ ·))

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "rust"
  IO.FS.createDirAll (dir / "src" / "gen")
  IO.FS.createDirAll (dir / "tests" / "data")
  let (m512, t0) ← mlkem KemSpec.MLKEM.mlkem512 50
  let (m768, t1) ← mlkem KemSpec.MLKEM.mlkem768 10
  let (m1024, t2) ← mlkem KemSpec.MLKEM.mlkem1024 20
  let (xw, t3) ← xwing 30
  let (sm, t4) ← sample 40
  IO.FS.writeFile (dir / "src" / "gen" / "mlkem512.rs") m512
  IO.FS.writeFile (dir / "src" / "gen" / "mlkem768.rs") m768
  IO.FS.writeFile (dir / "src" / "gen" / "mlkem1024.rs") m1024
  IO.FS.writeFile (dir / "src" / "gen" / "xwing.rs") xw
  IO.FS.writeFile (dir / "src" / "gen" / "sample.rs") sm
  IO.FS.writeFile (dir / "src" / "gen" / "mod.rs") <|
    "// Generated by `lake exe emit-rust` from the programs in spec/kem. Do not edit.\n" ++
    "pub(crate) mod mlkem512;\npub(crate) mod mlkem768;\npub(crate) mod mlkem1024;\n" ++
    "pub(crate) mod xwing;\n" ++
    "#[cfg(test)]\npub(crate) mod sample;\n"
  IO.FS.writeFile (dir / "tests" / "data" / "interpreter.txt") <|
    "# Generated by `lake exe emit-rust`: each line is a function, its inputs and the outputs the\n" ++
    "# Lean interpreter computes, arrays as hex bytes.\n" ++
    "\n".intercalate (t1 ++ t2 ++ t3 ++ t4 ++ t0) ++ "\n"
  return 0

end KemCheck.EmitRust

def main (args : List String) : IO UInt32 := KemCheck.EmitRust.main args
