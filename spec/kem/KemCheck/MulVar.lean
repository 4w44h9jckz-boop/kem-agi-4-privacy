import KemImpl.Keccak
import KemImpl.SHA512
import KemImpl.MLKEM
import KemImpl.NTRU
import KemImpl.NTRUPrime
import KemImpl.Kopis
import KemImpl.Kopis.Xiphos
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
Run the checker on one parameter set of each family under both leakage models. Under
`LeakModel.std` every program must pass: these are the programs the constant-time theorems
are about, so a FAIL line means the theorem statements and this list disagree. Under
`LeakModel.mulVar` (a multiplier whose timing depends on its operands) the result is printed
as a NOTE: it says which programs would also be constant time on such a core.

The checker runs compiled here, not in the kernel; the theorems are the kernel's result.
-/

open CT

def progs : List (String × Policy × Stmt) :=
  let mk := KemSpec.MLKEM.mlkem768
  let ntru := KemSpec.NTRU.hps2048509
  let sntrup := KemSpec.NTRUPrime.sntrup761
  let kopis := KemSpec.Kopis.kopis768
  let csidh := KemImpl.CSIDH.csidh512Cfg
  let frodo := KemSpec.Frodo.frodo640 false .shake
  let frodoA := KemSpec.Frodo.frodo640 false .aes
  let hqc := KemSpec.HQC.hqc1
  let mce := KemSpec.McEliece.mceliece348864
  let bike := KemSpec.BIKE.L1
  [("SHAKE256 (100 to 200 bytes)", KemImpl.Keccak.policy "h_", KemImpl.Keccak.shake256 "h_" "in" 0 100 "out" 0 200),
   ("SHA-512 (200 bytes)", KemImpl.SHA512.policy "s_", KemImpl.SHA512.sha512 "s_" "in" 0 200 "out" 0),
   ("ML-KEM-768 keygen", KemImpl.MLKEM.keyGenPolicy mk, KemImpl.MLKEM.keyGenProg mk),
   ("ML-KEM-768 encaps", KemImpl.MLKEM.encapsPolicy mk, KemImpl.MLKEM.encapsProg mk),
   ("ML-KEM-768 decaps", KemImpl.MLKEM.decapsPolicy mk, KemImpl.MLKEM.decapsProg mk),
   ("ML-KEM-768 ek check", KemImpl.MLKEM.ekCheckPolicy mk, KemImpl.MLKEM.ekCheckProg mk),
   ("ML-KEM-768 dk check", KemImpl.MLKEM.dkCheckPolicy mk, KemImpl.MLKEM.dkCheckProg mk),
   ("X25519", KemImpl.X25519.policy, KemImpl.X25519.x25519Prog),
   ("X-Wing keygen", KemImpl.XWing.keyGenPolicy, KemImpl.XWing.keyGenProg),
   ("X-Wing encaps", KemImpl.XWing.encapsPolicy, KemImpl.XWing.encapsProg),
   ("X-Wing decaps", KemImpl.XWing.decapsPolicy, KemImpl.XWing.decapsProg),
   ("NTRU-HPS-2048-509 keygen", KemImpl.NTRU.keygenPolicy ntru, KemImpl.NTRU.keygen ntru),
   ("NTRU-HPS-2048-509 encaps", KemImpl.NTRU.encapsPolicy ntru, KemImpl.NTRU.encaps ntru),
   ("NTRU-HPS-2048-509 decaps", KemImpl.NTRU.decapsPolicy ntru, KemImpl.NTRU.decaps ntru),
   ("sntrup761 keygen", KemImpl.NTRUPrime.keygenPolicy, KemImpl.NTRUPrime.keygen sntrup),
   ("sntrup761 encaps", KemImpl.NTRUPrime.encapsPolicy, KemImpl.NTRUPrime.encaps sntrup),
   ("sntrup761 decaps", KemImpl.NTRUPrime.decapsPolicy, KemImpl.NTRUPrime.decaps sntrup),
   ("Kopis-768 keygen", KemImpl.Kopis.keygenPolicy, KemImpl.Kopis.keygen kopis),
   ("Kopis-768 encaps", KemImpl.Kopis.encapsPolicy, KemImpl.Kopis.encaps kopis),
   ("Kopis-768 decaps", KemImpl.Kopis.decapsPolicy, KemImpl.Kopis.decaps kopis),
   ("Xiphos-768 keygen", KemImpl.Kopis.Xiphos.keygenPolicy, KemImpl.Kopis.Xiphos.keygen kopis KemImpl.Kopis.Xiphos.d11),
   ("Xiphos-768 encaps", KemImpl.Kopis.Xiphos.encapsPolicy, KemImpl.Kopis.Xiphos.encaps kopis),
   ("Xiphos-768 decaps phase 1", KemImpl.Kopis.Xiphos.decapsPolicy, KemImpl.Kopis.Xiphos.decaps1 kopis),
   ("Xiphos-768 decaps phase 2", KemImpl.Kopis.Xiphos.decapsPolicy, KemImpl.Kopis.Xiphos.decaps2 kopis KemImpl.Kopis.Xiphos.d11),
   ("CSIDH-512 keygen", KemImpl.CSIDH.keygenPolicy, KemImpl.CSIDH.keygen csidh),
   ("CSIDH-512 action", KemImpl.CSIDH.actPolicy, KemImpl.CSIDH.action csidh),
   ("FrodoKEM-640-SHAKE keygen", KemImpl.Frodo.keyGenPolicy frodo, KemImpl.Frodo.keyGen frodo),
   ("FrodoKEM-640-SHAKE encaps", KemImpl.Frodo.encapsPolicy frodo, KemImpl.Frodo.encaps frodo),
   ("FrodoKEM-640-SHAKE decaps", KemImpl.Frodo.decapsPolicy frodo, KemImpl.Frodo.decaps frodo),
   ("FrodoKEM-640-AES keygen", KemImpl.Frodo.keyGenPolicy frodoA, KemImpl.Frodo.keyGen frodoA),
   ("HQC-1 keygen", KemImpl.HQC.policyRej, KemImpl.HQC.keygen hqc),
   ("HQC-1 encaps", KemImpl.HQC.policy, KemImpl.HQC.encaps hqc),
   ("HQC-1 decaps", KemImpl.HQC.policyRej, KemImpl.HQC.decaps hqc),
   ("Classic-McEliece-348864 keygen", KemImpl.McEliece.keyGenPolicy, KemImpl.McEliece.keyGen mce),
   ("Classic-McEliece-348864 encaps", KemImpl.McEliece.encapPolicy, KemImpl.McEliece.encap mce),
   ("Classic-McEliece-348864 decaps", KemImpl.McEliece.decapPolicy, KemImpl.McEliece.decap mce),
   ("BIKE-L1 keygen", KemImpl.BIKE.keygenPolicy bike, KemImpl.BIKE.keygen bike),
   ("BIKE-L1 encaps", KemImpl.BIKE.encapsPolicy bike, KemImpl.BIKE.encaps bike),
   ("BIKE-L1 decaps", KemImpl.BIKE.decapsPolicy bike, KemImpl.BIKE.decaps bike)]

/-! ## `--review`: what a reviewer has to check by hand

`check` verifies everything that flows into a public variable or array, so a reviewer only needs
the arrays the policy calls public that the program never writes (its public inputs) and the
variables it declassifies. `--review` prints them as a markdown table (used in `REVIEW.md`). -/

def declassVars : Stmt → List Var
  | .seq s t | .ite _ s t => declassVars s ++ declassVars t
  | .loop _ _ _ b | .whl _ _ b => declassVars b
  | .declassify x _ => [x]
  | _ => []

def storedArrs : Stmt → List Arr
  | .seq s t | .ite _ s t => storedArrs s ++ storedArrs t
  | .loop _ _ _ b | .whl _ _ b => storedArrs b
  | .store a _ _ => [a]
  | _ => []

def codeList (l : List String) : String :=
  if l.isEmpty then "none" else ", ".intercalate (l.map fun x => s!"`{x}`")

def reviewTable : List String :=
  ["| Program | Public inputs | Public arrays it writes | Declassified |", "|---|---|---|---|"] ++
  progs.map fun (name, pol, s) =>
    let st := (storedArrs s).eraseDups
    s!"| {name} | {codeList (pol.pubArrs.filter (!st.contains ·))} | " ++
      s!"{codeList (pol.pubArrs.filter (st.contains ·))} | {codeList (declassVars s).eraseDups} |"

def main (args : List String) : IO UInt32 := do
  if args == ["--review"] then
    for l in reviewTable do IO.println l
    return 0
  let mut ok := true
  for (name, pol, s) in progs do
    let std := check .std pol s
    IO.println s!"{if std then "PASS" else "FAIL"} {name}: check .std accepts"
    IO.println s!"NOTE {name}: check .mulVar {if check .mulVar pol s then "accepts" else "rejects"}"
    (← IO.getStdout).flush
    ok := ok && std
  return if ok then 0 else 1
