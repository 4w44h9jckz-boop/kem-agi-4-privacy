import WasmEmit.Tests
import KemImpl.Keccak
import KemImpl.MLKEM
import KemImpl.MLKEMPrepared
import KemImpl.NTRU
import KemImpl.NTRUPrime
import KemImpl.Kopis
import KemImpl.X25519
import KemImpl.XWing
import KemImpl.XWingPrepared
import KemImpl.Isogeny
import KemImpl.Frodo
import KemImpl.HQC
import KemImpl.McEliece.KeyGen
import KemImpl.McEliece.Encap
import KemImpl.McEliece.Decap
import KemImpl.BIKE

/-!
# The programs `spec/kem`'s C printer emits, emitted as WebAssembly

The same programs on the same inputs as `spec/kem/KemCheck/EmitC.lean`,
`spec/a64/A64/Entries.lean` and `spec/x86/X64/Entries.lean`: three Keccak programs, the two
negative controls, and key generation, encapsulation and decapsulation of one parameter set per
family (and ML-KEM-1024), each fed the outputs of the one before. None of those modules can be
imported here (the first defines `main`, the others need their machine models), so this file is
`spec/x86/X64/Entries.lean` with the namespace changed and without the model runs, and
`check.py` compares the names with `spec/kem`'s list. ML-KEM-512's three programs come first,
before ML-KEM-768's, so that each ML-KEM parameter set has modules for `WasmProof/MLKEM.lean`.

After the decapsulation of each ML-KEM parameter set and of X-Wing come the receiver's
prepared-key pair of PLAN 16.1 (`KemImpl/MLKEMPrepared.lean`, `KemImpl/XWingPrepared.lean`):
`NAME_prepare` on the key that decapsulation was given, and `NAME_decaps_prepared` on that key,
the arrays `NAME_prepare` wrote, and the same ciphertext, as `spec/kem`'s Rust test data chains
them (`KemCheck/EmitRust.lean`). `check.py` expects these names after each family's three.
-/

namespace WasmEmit.Entries

open CT WasmEmit

def deterministicBytes (seed n : Nat) : Array Word :=
  (Array.range n).map fun i => ((i * 131 + seed * 7919 + i * i * 17) % 256).toUInt64

def deterministicWords (seed n : Nat) : Array Word := Id.run do
  let mut s : UInt64 := seed.toUInt64
  let mut out := #[]
  for _ in [0:n] do
    s := s + 0x9e3779b97f4a7c15
    let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
    let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
    out := out.push (z ^^^ (z >>> 31))
  return out

def negSecretIndex : Stmt := block [
  forR "i" 0 16 (st "tbl" (v "i") (v "i" * 3)),
  ld "s" "in" 0, ld "x" "tbl" (v "s" &&& 15), st "out" 0 (v "x")]

def negSecretBranch : Stmt := block [
  ld "s" "in" 0,
  ifNZ (v "s" &&& 1)
    (forR "i" 0 64 (st "tbl" (v "i") (v "i" * 3)))
    (st "out" 0 2),
  ld "x" "tbl" 5, ld "y" "out" 0, st "out" 0 (v "x" + v "y")]

def arrSize (σ : CT.State) (a : Arr) : Nat := (σ.mem[a]?.map (·.size)).getD 0

/-- Emit `prog` on `ins`; returns the result and the outputs (a size of 0 means the size the run
reached). -/
def emitProg (dir : System.FilePath) (acc : IO.Ref (List Result)) (name : String) (prog : Stmt)
    (ins : List (Arr × Array Word)) (outs : List (Arr × Nat))
    (comp : Layout → Stmt → M Wasm.Module := compile) : IO (Array (Array Word)) := do
  let (r, σ) ← emitCase dir name prog ins outs none comp
  acc.modify (· ++ [r])
  return (outs.map fun (a, n) => σ.take a (max n (arrSize σ a))).toArray

/-- The Keccak programs and the negative controls, compiled with `comp`. -/
def small (dir : System.FilePath) (acc : IO.Ref (List Result))
    (comp : Layout → Stmt → M Wasm.Module := compile) : IO Unit := do
  let b := deterministicBytes
  let _ ← emitProg dir acc "shake256_100_200" (KemImpl.Keccak.shake256 "h_" "in" 0 100 "out" 0 200)
    [("in", b 1 100)] [("out", 200)] comp
  let _ ← emitProg dir acc "sha3_512_200" (KemImpl.Keccak.sha3_512 "h_" "in" 0 200 "out" 0)
    [("in", b 2 200)] [("out", 64)] comp
  let _ ← emitProg dir acc "shake128_34_840" (KemImpl.Keccak.shake128 "h_" "in" 0 34 "out" 0 840)
    [("in", b 3 34)] [("out", 840)] comp
  let _ ← emitProg dir acc "neg_secret_index" negSecretIndex [("in", #[7])] [("out", 1)] comp
  let _ ← emitProg dir acc "neg_secret_branch" negSecretBranch [("in", #[7])] [("out", 1)] comp

/-- Key generation, encapsulation and decapsulation of one parameter set per family, and also
ML-KEM-1024, which the Rust crate has too, and ML-KEM-512, compiled with `comp`. -/
def families (dir : System.FilePath) (acc : IO.Ref (List Result))
    (comp : Layout → Stmt → M Wasm.Module := compile) : IO Unit := do
  let b := deterministicBytes
  let e := fun name prog ins outs => emitProg dir acc name prog ins outs comp
  -- ML-KEM-512, ML-KEM-768 and ML-KEM-1024
  for (n, p) in [("mlkem512", KemSpec.MLKEM.mlkem512), ("mlkem768", KemSpec.MLKEM.mlkem768),
      ("mlkem1024", KemSpec.MLKEM.mlkem1024)] do
    let o ← e s!"{n}_keygen" (KemImpl.MLKEM.keyGenProg p) [("d", b 10 32), ("z", b 11 32)]
      [("ek", p.ekLen), ("dk", p.dkLen)]
    let (ek, dk) := (o[0]!, o[1]!)
    let o ← e s!"{n}_encaps" (KemImpl.MLKEM.encapsProg p) [("ek", ek), ("m", b 12 32)]
      [("ct", p.ctLen), ("ss", 32)]
    let ekc := dk.extract (384 * p.k) (768 * p.k + 32)
    let _ ← e s!"{n}_decaps" (KemImpl.MLKEM.decapsProg p)
      [("dk", dk), ("ek", ekc), ("ct", o[0]!)] [("ss", 32)]
    -- the prepared key: `Â` sampled once, then decapsulation that reads it
    let a ← e s!"{n}_prepare" (KemImpl.MLKEM.prepareProg p) [("ek", ekc)]
      [("MEA", 256 * p.k * p.k)]
    let _ ← e s!"{n}_decaps_prepared" (KemImpl.MLKEM.decapsPreparedProg p)
      [("dk", dk), ("ek", ekc), ("MEA", a[0]!), ("ct", o[0]!)] [("ss", 32)]
  -- X25519 and X-Wing (draft-06)
  let _ ← e "x25519" KemImpl.X25519.x25519Prog [("k", b 20 32), ("u", #[9] ++ Array.replicate 31 0)]
    [("out", 32)]
  let o ← e "xwing_keygen" KemImpl.XWing.keyGenProg [("sk", b 21 32)] [("pk", 1216)]
  let o ← e "xwing_encaps" KemImpl.XWing.encapsProg [("pk", o[0]!), ("eseed", b 22 64)]
    [("ct", 1120), ("ss", 32)]
  let ct := o[0]!
  let _ ← e "xwing_decaps" KemImpl.XWing.decapsProg [("sk", b 21 32), ("ct", ct)] [("ss", 32)]
  -- the prepared key: the expanded key pair and `Â`, then decapsulation that reads them
  let o ← e "xwing_prepare" KemImpl.XWing.prepareProg [("sk", b 21 32)]
    [("WekM", 1184), ("WdkM", 2400), ("WskX", 32), ("WpkXs", 32), ("MdEA", 2304)]
  let _ ← e "xwing_decaps_prepared" KemImpl.XWing.decapsPreparedProg
    [("WekM", o[0]!), ("WdkM", o[1]!), ("WskX", o[2]!), ("WpkXs", o[3]!), ("MdEA", o[4]!),
     ("ct", ct)] [("ss", 32)]
  -- NTRU-HPS-2048-509
  let P := KemSpec.NTRU.hps2048509
  let o ← e "ntru_hps2048509_keygen" (KemImpl.NTRU.keygen P)
    [("rand", b 30 (P.sampleKeyBytes + P.prfKeyBytes))]
    [("pk", P.kemPublicKeyBytes), ("sk", P.kemPrivateKeyBytes)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← e "ntru_hps2048509_encaps" (KemImpl.NTRU.encaps P) [("pk", pk), ("rand", b 31 P.sampleKeyBytes)]
    [("ct", P.kemCiphertextBytes), ("ss", 32)]
  let _ ← e "ntru_hps2048509_decaps" (KemImpl.NTRU.decaps P) [("sk", sk), ("ct", o[0]!)] [("ss", 32)]
  -- sntrup761
  let P := KemSpec.NTRUPrime.sntrup761
  let o ← e "sntrup761_keygen" (KemImpl.NTRUPrime.keygen P) [("rand", b 40 (18 * 4 * P.p + P.smallBytes))]
    [("pk", KemImpl.NTRUPrime.pkBytes), ("sk", 0)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← e "sntrup761_encaps" (KemImpl.NTRUPrime.encaps P) [("pk", pk), ("rand", b 41 (4 * P.p))]
    [("ct", KemImpl.NTRUPrime.ctBytes), ("ss", 32)]
  let _ ← e "sntrup761_decaps" (KemImpl.NTRUPrime.decaps P) [("sk", sk), ("ct", o[0]!)] [("ss", 32)]
  -- Kopis-768
  let P := KemSpec.Kopis.kopis768
  let o ← e "kopis768_keygen" (KemImpl.Kopis.keygen P) [("sk", b 50 32)] [("pk", P.PK_SIZE)]
  let o ← e "kopis768_encaps" (KemImpl.Kopis.encaps P) [("pk", o[0]!), ("m", b 51 32)]
    [("ss", 32), ("ct", P.CT_SIZE)]
  let _ ← e "kopis768_decaps" (KemImpl.Kopis.decaps P) [("sk", b 50 32), ("ct", o[1]!)] [("ss", 32)]
  -- CSIDH-512 key generation
  let a := KemImpl.CSIDH.csidh512Cfg
  let _ ← e "csidh512_keygen" (KemImpl.CSIDH.keygen a)
    [("inA", Array.replicate a.n 0), ("kr", b 60 (64 * a.keyBufs)),
     ("rnd", deterministicWords 61 (a.rounds * a.n))] [("sk", a.np), ("out", a.n)]
  -- FrodoKEM-640-SHAKE (salted)
  let p := KemSpec.Frodo.frodo640 false .shake
  let o ← e "frodo640shake_keygen" (KemImpl.Frodo.keyGen p) [("rand", b 70 (p.lenSec + p.lenSE + p.lenA))]
    [("pk", p.pkBytes), ("sk", p.skBytes)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← e "frodo640shake_encaps" (KemImpl.Frodo.encaps p) [("pk", pk), ("rand", b 71 (p.lenSec + p.lenSalt))]
    [("ct", p.ctBytes), ("ss", p.lenSec)]
  let stOff := p.lenSec + p.pkBytes
  let _ ← e "frodo640shake_decaps" (KemImpl.Frodo.decaps p)
    [("ct", o[0]!), ("sk_s", sk.extract 0 p.lenSec), ("pk", sk.extract p.lenSec stOff),
     ("sk_ST", sk.extract stOff (stOff + 2 * p.n * p.nbar)),
     ("pkh", sk.extract (stOff + 2 * p.n * p.nbar) (stOff + 2 * p.n * p.nbar + p.lenSec))]
    [("ss", p.lenSec)]
  -- HQC-1
  let P := KemSpec.HQC.hqc1
  let o ← e "hqc1_keygen" (KemImpl.HQC.keygen P) [("seed", b 80 32)] [("pk", P.pkBytes), ("sk", P.skBytes)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← e "hqc1_encaps" (KemImpl.HQC.encaps P) [("pk", pk), ("m", b 81 P.kBytes), ("salt", b 82 16)]
    [("ct", P.ctBytes), ("ss", 32)]
  let _ ← e "hqc1_decaps" (KemImpl.HQC.decaps P) [("sk", sk), ("ct", o[0]!)] [("ss", 32)]
  -- Classic-McEliece-348864
  let P := KemSpec.McEliece.mceliece348864
  let o ← e "mceliece348864_keygen" (KemImpl.McEliece.keyGen P) [("seed", b 90 32)]
    [("pk", P.pkBytes), ("sk", P.skBytes)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← e "mceliece348864_encaps" (KemImpl.McEliece.encap P) [("pk", pk), ("rnd", b 91 (2 * P.tau * 256))]
    [("ct", P.ctBytes), ("ss", 32)]
  let _ ← e "mceliece348864_decaps" (KemImpl.McEliece.decap P) [("sk", sk), ("ct", o[0]!)] [("ss", 32)]
  -- BIKE-L1
  let p := KemSpec.BIKE.L1
  let o ← e "bike_l1_keygen" (KemImpl.BIKE.keygen p) [("rand", b 100 64)] [("pk", p.pkBytes), ("sk", p.skBytes)]
  let (pk, sk) := (o[0]!, o[1]!)
  let o ← e "bike_l1_encaps" (KemImpl.BIKE.encaps p) [("pk", pk), ("rand", b 101 64)]
    [("ct", p.ctBytes), ("ss", 32)]
  let _ ← e "bike_l1_decaps" (KemImpl.BIKE.decaps p) [("ct", o[0]!), ("sk", sk)] [("ss", 32)]

end WasmEmit.Entries
