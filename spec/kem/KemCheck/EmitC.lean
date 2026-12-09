import CT.EmitC
import KemImpl.Keccak
import KemImpl.MLKEM
import KemImpl.NTRU
import KemImpl.NTRUPrime
import KemImpl.Kopis
import KemImpl.X25519
import KemImpl.XWing
import KemImpl.Isogeny
import KemImpl.Frodo
import KemImpl.HQC
import KemImpl.McEliece.KeyGen
import KemImpl.McEliece.Encap
import KemImpl.McEliece.Decap
import KemImpl.BIKE

/-!
Write each registered program as C with a test driver, its input, and the output the Lean
interpreter computes, for `ctc/run.sh` to compile, compare and run under valgrind. Each program
is written twice: `plain/` as printed, `barrier/` with every computed value passed through a
value barrier (`CT.EmitC.prelude`).

Besides the Keccak programs and two negative controls, one parameter set of each family runs
key generation, then encapsulation on its public key, then decapsulation of that ciphertext,
all from fixed pseudorandom inputs. The arrays marked secret for memcheck are the inputs that
the program's policy does not declare public.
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



def arrSize (σ : State) (a : Arr) : Nat := (σ.mem[a]?.map (·.size)).getD 0

/-- Write the C file, its input and the interpreter's output. A parameter array's size is the
larger of the size given and the size the run reached. Returns the final state and the sizes. -/
def emit (dir : System.FilePath) (e : Entry) : IO (State × List (Arr × Nat)) := do
  let σ0 := State.ofInputs [] (e.io.map fun (a, _, xs) => (a, xs))
  let t0 ← IO.monoMsNow
  let σ ← IO.lazyPure fun _ => run e.prog σ0
  let _ := σ.mem.size
  let t1 ← IO.monoMsNow
  let ioNames := e.io.map (·.1)
  let tmp := EmitC.sizesFromRun σ ioNames
  let io := e.io.map fun (a, n, _) => (a, max n (arrSize σ a))
  let input := EmitC.driverInput (e.io.map (·.2.2))
  for (sub, vb) in [("plain", false), ("barrier", true)] do
    let c := EmitC.prelude ++ EmitC.function e.name e.prog io tmp vb ++ EmitC.driver e.name io e.secret e.out
    IO.FS.writeFile (dir / sub / s!"{e.name}.c") c
    IO.FS.writeFile (dir / sub / s!"{e.name}.in") input
  let expected := e.out.foldl (fun acc a =>
    let n := (io.find? (·.1 == a)).map (·.2) |>.getD 0
    let xs := σ.take a (max n 1)
    acc ++ a ++ " " ++ toString xs.size ++
      xs.foldl (fun s w => s ++ " " ++ String.ofList (Nat.toDigits 16 w.toNat)) "" ++ "\n") ""
  for sub in ["plain", "barrier"] do IO.FS.writeFile (dir / sub / s!"{e.name}.expected") expected
  IO.println s!"wrote {e.name} (interpreter {t1 - t0} ms)"
  (← IO.getStdout).flush
  return (σ, io)

/-- Emit `prog` on the inputs `ins`; the secret inputs are those `pol` does not declare
public. Returns the outputs `outs` (a size of 0 means the size the run reached). -/
def emitProg (dir : System.FilePath) (name : String) (prog : Stmt) (pol : Policy)
    (ins : List (Arr × Array Word)) (outs : List (Arr × Nat)) : IO (Array (Array Word)) := do
  let (σ, io) ← emit dir {
    name, prog,
    io := ins.map (fun (a, xs) => (a, xs.size, xs)) ++ outs.map (fun (a, n) => (a, n, #[])),
    secret := (ins.map (·.1)).filter (!pol.pubArrs.contains ·),
    out := outs.map (·.1) }
  return (outs.map fun (a, _) => σ.take a ((io.find? (·.1 == a)).map (·.2) |>.getD 0)).toArray

/-- 64-bit words from a splitmix64 stream. -/
def deterministicWords (seed n : Nat) : Array Word := Id.run do
  let mut s : UInt64 := seed.toUInt64
  let mut out := #[]
  for _ in [0:n] do
    s := s + 0x9e3779b97f4a7c15
    let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
    let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
    out := out.push (z ^^^ (z >>> 31))
  return out

/-- Print whether decapsulation returned the key encapsulation produced. -/
def roundTrip (ok : IO.Ref Bool) (name : String) (enc dec : Array Word) : IO Unit := do
  let good := enc == dec && !enc.isEmpty
  IO.println s!"{if good then "PASS" else "FAIL"} {name}: decapsulation returns the encapsulated key"
  unless good do ok.set false

/-- Key generation, encapsulation and decapsulation of one parameter set per family. Returns
whether every decapsulation returned the encapsulated key. -/
def families (dir : System.FilePath) : IO Bool := do
  let ok ← IO.mkRef true
  let b := deterministicBytes
  -- ML-KEM-768
  let p := KemSpec.MLKEM.mlkem768
  let o ← emitProg dir "mlkem768_keygen" (KemImpl.MLKEM.keyGenProg p) (KemImpl.MLKEM.keyGenPolicy p)
    [("d", b 10 32), ("z", b 11 32)] [("ek", p.ekLen), ("dk", p.dkLen)]
  let (ek, dk) := (o[0]!, o[1]!)
  let o ← emitProg dir "mlkem768_encaps" (KemImpl.MLKEM.encapsProg p) (KemImpl.MLKEM.encapsPolicy p)
    [("ek", ek), ("m", b 12 32)] [("ct", p.ctLen), ("ss", 32)]
  let d ← emitProg dir "mlkem768_decaps" (KemImpl.MLKEM.decapsProg p) (KemImpl.MLKEM.decapsPolicy p)
    [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)), ("ct", o[0]!)] [("ss", 32)]
  roundTrip ok "ML-KEM-768" o[1]! d[0]!
  -- X25519 and X-Wing (draft-06)
  let _ ← emitProg dir "x25519" KemImpl.X25519.x25519Prog KemImpl.X25519.policy
    [("k", b 20 32), ("u", #[9] ++ Array.replicate 31 0)] [("out", 32)]
  let o ← emitProg dir "xwing_keygen" KemImpl.XWing.keyGenProg KemImpl.XWing.keyGenPolicy
    [("sk", b 21 32)] [("pk", 1216)]
  let o ← emitProg dir "xwing_encaps" KemImpl.XWing.encapsProg KemImpl.XWing.encapsPolicy
    [("pk", o[0]!), ("eseed", b 22 64)] [("ct", 1120), ("ss", 32)]
  let d ← emitProg dir "xwing_decaps" KemImpl.XWing.decapsProg KemImpl.XWing.decapsPolicy
    [("sk", b 21 32), ("ct", o[0]!)] [("ss", 32)]
  roundTrip ok "X-Wing" o[1]! d[0]!
  -- NTRU-HPS-2048-509
  let P := KemSpec.NTRU.hps2048509
  let o ← emitProg dir "ntru_hps2048509_keygen" (KemImpl.NTRU.keygen P) (KemImpl.NTRU.keygenPolicy P)
    [("rand", b 30 (P.sampleKeyBytes + P.prfKeyBytes))]
    [("pk", P.kemPublicKeyBytes), ("sk", P.kemPrivateKeyBytes)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← emitProg dir "ntru_hps2048509_encaps" (KemImpl.NTRU.encaps P) (KemImpl.NTRU.encapsPolicy P)
    [("pk", pk), ("rand", b 31 P.sampleKeyBytes)] [("ct", P.kemCiphertextBytes), ("ss", 32)]
  let d ← emitProg dir "ntru_hps2048509_decaps" (KemImpl.NTRU.decaps P) (KemImpl.NTRU.decapsPolicy P)
    [("sk", sk), ("ct", o[0]!)] [("ss", 32)]
  roundTrip ok "NTRU-HPS-2048-509" o[1]! d[0]!
  -- sntrup761: key generation reads at most 16 candidates `g`, then `f` and `rho`
  let P := KemSpec.NTRUPrime.sntrup761
  let o ← emitProg dir "sntrup761_keygen" (KemImpl.NTRUPrime.keygen P) KemImpl.NTRUPrime.keygenPolicy
    [("rand", b 40 (18 * 4 * P.p + P.smallBytes))] [("pk", KemImpl.NTRUPrime.pkBytes), ("sk", 0)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← emitProg dir "sntrup761_encaps" (KemImpl.NTRUPrime.encaps P) KemImpl.NTRUPrime.encapsPolicy
    [("pk", pk), ("rand", b 41 (4 * P.p))] [("ct", KemImpl.NTRUPrime.ctBytes), ("ss", 32)]
  let d ← emitProg dir "sntrup761_decaps" (KemImpl.NTRUPrime.decaps P) KemImpl.NTRUPrime.decapsPolicy
    [("sk", sk), ("ct", o[0]!)] [("ss", 32)]
  roundTrip ok "sntrup761" o[1]! d[0]!
  -- Kopis-768
  let P := KemSpec.Kopis.kopis768
  let o ← emitProg dir "kopis768_keygen" (KemImpl.Kopis.keygen P) KemImpl.Kopis.keygenPolicy
    [("sk", b 50 32)] [("pk", P.PK_SIZE)]
  let o ← emitProg dir "kopis768_encaps" (KemImpl.Kopis.encaps P) KemImpl.Kopis.encapsPolicy
    [("pk", o[0]!), ("m", b 51 32)] [("ss", 32), ("ct", P.CT_SIZE)]
  let d ← emitProg dir "kopis768_decaps" (KemImpl.Kopis.decaps P) KemImpl.Kopis.decapsPolicy
    [("sk", b 50 32), ("ct", o[1]!)] [("ss", 32)]
  roundTrip ok "Kopis-768" o[0]! d[0]!
  -- CSIDH-512 key generation: private-key sampling, then the action on E₀
  let a := KemImpl.CSIDH.csidh512Cfg
  let _ ← emitProg dir "csidh512_keygen" (KemImpl.CSIDH.keygen a) KemImpl.CSIDH.keygenPolicy
    [("inA", Array.replicate a.n 0), ("kr", b 60 (64 * a.keyBufs)), ("rnd", deterministicWords 61 (a.rounds * a.n))]
    [("sk", a.np), ("out", a.n)]
  -- FrodoKEM-640-SHAKE (salted)
  let p := KemSpec.Frodo.frodo640 false .shake
  let o ← emitProg dir "frodo640shake_keygen" (KemImpl.Frodo.keyGen p) (KemImpl.Frodo.keyGenPolicy p)
    [("rand", b 70 (p.lenSec + p.lenSE + p.lenA))] [("pk", p.pkBytes), ("sk", p.skBytes)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← emitProg dir "frodo640shake_encaps" (KemImpl.Frodo.encaps p) (KemImpl.Frodo.encapsPolicy p)
    [("pk", pk), ("rand", b 71 (p.lenSec + p.lenSalt))] [("ct", p.ctBytes), ("ss", p.lenSec)]
  let stOff := p.lenSec + p.pkBytes
  let d ← emitProg dir "frodo640shake_decaps" (KemImpl.Frodo.decaps p) (KemImpl.Frodo.decapsPolicy p)
    [("ct", o[0]!), ("sk_s", sk.extract 0 p.lenSec), ("pk", sk.extract p.lenSec stOff),
     ("sk_ST", sk.extract stOff (stOff + 2 * p.n * p.nbar)),
     ("pkh", sk.extract (stOff + 2 * p.n * p.nbar) (stOff + 2 * p.n * p.nbar + p.lenSec))]
    [("ss", p.lenSec)]
  roundTrip ok "FrodoKEM-640-SHAKE" o[1]! d[0]!
  -- HQC-1
  let P := KemSpec.HQC.hqc1
  let o ← emitProg dir "hqc1_keygen" (KemImpl.HQC.keygen P) KemImpl.HQC.policyRej
    [("seed", b 80 32)] [("pk", P.pkBytes), ("sk", P.skBytes)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← emitProg dir "hqc1_encaps" (KemImpl.HQC.encaps P) KemImpl.HQC.policy
    [("pk", pk), ("m", b 81 P.kBytes), ("salt", b 82 16)] [("ct", P.ctBytes), ("ss", 32)]
  let d ← emitProg dir "hqc1_decaps" (KemImpl.HQC.decaps P) KemImpl.HQC.policyRej
    [("sk", sk), ("ct", o[0]!)] [("ss", 32)]
  roundTrip ok "HQC-1" o[1]! d[0]!
  -- Classic-McEliece-348864: encapsulation gets random bytes for all its attempts
  let P := KemSpec.McEliece.mceliece348864
  let o ← emitProg dir "mceliece348864_keygen" (KemImpl.McEliece.keyGen P) KemImpl.McEliece.keyGenPolicy
    [("seed", b 90 32)] [("pk", P.pkBytes), ("sk", P.skBytes)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← emitProg dir "mceliece348864_encaps" (KemImpl.McEliece.encap P) KemImpl.McEliece.encapPolicy
    [("pk", pk), ("rnd", b 91 (2 * P.tau * 256))] [("ct", P.ctBytes), ("ss", 32)]
  let d ← emitProg dir "mceliece348864_decaps" (KemImpl.McEliece.decap P) KemImpl.McEliece.decapPolicy
    [("sk", sk), ("ct", o[0]!)] [("ss", 32)]
  roundTrip ok "Classic-McEliece-348864" o[1]! d[0]!
  -- BIKE-L1
  let p := KemSpec.BIKE.L1
  let o ← emitProg dir "bike_l1_keygen" (KemImpl.BIKE.keygen p) (KemImpl.BIKE.keygenPolicy p)
    [("rand", b 100 64)] [("pk", p.pkBytes), ("sk", p.skBytes)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← emitProg dir "bike_l1_encaps" (KemImpl.BIKE.encaps p) (KemImpl.BIKE.encapsPolicy p)
    [("pk", pk), ("rand", b 101 64)] [("ct", p.ctBytes), ("ss", 32)]
  let d ← emitProg dir "bike_l1_decaps" (KemImpl.BIKE.decaps p) (KemImpl.BIKE.decapsPolicy p)
    [("ct", o[0]!), ("sk", sk)] [("ss", 32)]
  roundTrip ok "BIKE-L1" o[1]! d[0]!
  ok.get

def main (args : List String) : IO UInt32 := do
  -- arguments: [output directory] [--no-families]
  -- Each program is written twice: as printed (DIR/plain) and with value barriers (DIR/barrier).
  let dir : System.FilePath := (args.filter (!·.startsWith "--")).headD "ctc/out"
  IO.FS.createDirAll (dir / "plain")
  IO.FS.createDirAll (dir / "barrier")
  for e in entries do let _ ← emit dir e
  if args.contains "--no-families" then return 0
  return if (← families dir) then 0 else 1
