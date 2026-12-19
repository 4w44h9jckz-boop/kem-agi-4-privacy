import KemSpec.MLKEM
import MlKemTheorems

/-!
# Two readings of FIPS 203, side by side

`KemSpec.MLKEM` is ours (spec/kem). `Spec.Fips203` is Axiom's, in AxiomMath/lean-openssl
(`spec/key-exchange/mlkem`, Apache-2.0), which fetch.py fetches at a pinned commit into
`.deps/` and which this repository does not copy. Here both are wrapped so that they take and
return bytes: ours works on `ByteArray`, theirs on `Vector UInt8 n` and `List UInt8`.

Their `MlKem.lean` has key generation, K-PKE and decapsulation with the input checks of §7.3.
Their `MlKemTheorems.lean` adds `ML_KEM_512`, `ML_KEM_1024`, the encapsulation key check of
§7.2 and `Encaps` (Algorithm 20 with its random `m` as an argument), for their theorem that
decapsulation undoes encapsulation. The few lines under "Ours" below build Algorithm 17 a
second time from their `KPKE.Encrypt`, `G` and `H`.
-/

namespace XCheck

open KemSpec

/-- What a function returns: `none` when it rejects its input, else its byte strings in order.
A check that accepts returns `some []`. -/
abbrev Out := Option (List ByteArray)

/-- The bytes as a vector of length `n`. The callers pass `n` bytes; any other size is padded
with zeros or cut. -/
def toVec (n : Nat) (b : ByteArray) : Vector UInt8 n :=
  if h : b.data.size = n then ⟨b.data, h⟩ else Vector.ofFn fun i => b.get! i.val

def ofVec {n : Nat} (v : Vector UInt8 n) : ByteArray := ⟨v.toArray⟩

/-- A parameter set in both specifications. -/
structure Pair where
  ours : MLKEM.Params
  theirs : Spec.Fips203.ParameterSet

def pairs : List Pair :=
  [⟨MLKEM.mlkem512, Spec.Fips203.ML_KEM_512⟩, ⟨MLKEM.mlkem768, Spec.Fips203.ML_KEM_768⟩,
   ⟨MLKEM.mlkem1024, Spec.Fips203.ML_KEM_1024⟩]

/-- The five numbers of FIPS 203 Table 2 are the same in both. -/
def Pair.same (p : Pair) : Bool :=
  p.ours.k == p.theirs.k && p.ours.η₁ == p.theirs.η₁ && p.ours.η₂ == p.theirs.η₂ &&
    p.ours.du == p.theirs.du.val && p.ours.dv == p.theirs.dv.val

namespace Ours

def keyGen (p : Pair) (d z : ByteArray) : Out :=
  (MLKEM.keyGen p.ours d z).map fun (ek, dk) => [ek, dk]

/-- Algorithm 20 with the check of §7.2: `(K, c)`. -/
def encaps (p : Pair) (ek m : ByteArray) : Out :=
  (MLKEM.encaps p.ours ek m).map fun (K, c) => [K, c]

/-- Algorithm 17 alone: `(K, c)`. -/
def encapsInternal (p : Pair) (ek m : ByteArray) : Out :=
  let (K, c) := MLKEM.encapsInternal p.ours ek m
  some [K, c]

/-- Algorithm 21 with the checks of §7.3: `K`. -/
def decaps (p : Pair) (dk c : ByteArray) : Out :=
  (MLKEM.decaps p.ours dk c).map fun K => [K]

def ekCheck (p : Pair) (ek : ByteArray) : Out :=
  if MLKEM.checkEncapsKey p.ours ek then some [] else none

def dkCheck (p : Pair) (dk c : ByteArray) : Out :=
  if MLKEM.checkDecapsInput p.ours dk c then some [] else none

end Ours

namespace Theirs

open Spec.Fips203

def keyGen (p : Pair) (d z : ByteArray) : Out :=
  (KeyGen_internal p.theirs (toVec 32 d) (toVec 32 z)).map fun (ek, dk) => [ofVec ek, ofVec dk]

/-- Their `Encaps` (`MlKemTheorems.lean`): their check of §7.2, then Algorithm 17. -/
def encaps (p : Pair) (ek m : ByteArray) : Out :=
  (Encaps p.theirs ek.toList (toVec 32 m)).map fun (K, c) => [ofVec K, ofVec c]

/-- Their `Decaps`: their checks of §7.3 (`checkDecapsulationInput`), then Algorithm 18. -/
def decaps (p : Pair) (dk c : ByteArray) : Out :=
  (Decaps p.theirs dk.toList c.toList).map fun K => [ofVec K]

def ekCheck (p : Pair) (ek : ByteArray) : Out :=
  (checkEncapsulationKey p.theirs ek.toList).map fun _ => []

def dkCheck (p : Pair) (dk c : ByteArray) : Out :=
  (checkDecapsulationInput p.theirs dk.toList c.toList).map fun _ => []

/-! ### Ours: FIPS 203 Algorithm 17 over their K-PKE.Encrypt, G and H

These lines are ours, not Axiom's. They follow Algorithm 17 step by step and call only their
functions. -/

/-- ML-KEM.Encaps_internal(ek, m): `(K, c)`, or `none` if their SampleNTT does not end. -/
def encapsInternalAlg17 (P : ParameterSet) (ek : Vector UInt8 (ekLength P))
    (m : Vector UInt8 32) : Option (Vector UInt8 32 × Vector UInt8 (ciphertextLength P)) := do
  let (K, r) := G (m ++ H ek)                                           -- 1
  let c ← KPKE.Encrypt P ek m r                                         -- 2
  return (K, c)                                                         -- 3

def encapsAlg17 (p : Pair) (ek m : ByteArray) : Out :=
  (encapsInternalAlg17 p.theirs (toVec (ekLength p.theirs) ek) (toVec 32 m)).map
    fun (K, c) => [ofVec K, ofVec c]

end Theirs

/-! ## Inputs drawn from a fixed seed -/

def seed : String := "kem-agi-4-privacy spec/xcheck PLAN 14.6"

/-- `SHAKE256(seed ‖ "|" ‖ parameter set name ‖ "|" ‖ label, 128 bytes)`, the string in UTF-8.
For the `i`-th seeded input the label is `i` in decimal: `d`, `z`, `m` are bytes 0–31, 32–63
and 64–95, and bytes 96–127 choose the changes made to the inputs. -/
def derive (p : Pair) (label : String) : ByteArray :=
  Keccak.shake256 s!"{seed}|{p.ours.name}|{label}".toUTF8 128

def u16 (b : ByteArray) (i : Nat) : Nat := b[i]!.toNat + 256 * b[i + 1]!.toNat

/-- A nonzero byte from `b[i]`, to XOR into a byte so that it changes. -/
def nz (b : ByteArray) (i : Nat) : UInt8 := if b[i]! == 0 then 1 else b[i]!

def flip (b : ByteArray) (i : Nat) (x : UInt8) : ByteArray := b.set! i (b[i]! ^^^ x)

/-- Set the 12-bit value `j` of a ByteEncode₁₂ string to `v < 4096`. Values `2j` and `2j + 1`
share three bytes: the low 8 bits of the first, its high 4 bits and the low 4 bits of the
second, then the high 8 bits of the second (Algorithm 5 with `d = 12`). -/
def setCoeff12 (b : ByteArray) (j v : Nat) : ByteArray :=
  let o := 3 * (j / 2)
  if j % 2 = 0 then
    (b.set! o (v % 256).toUInt8).set! (o + 1) ((b[o + 1]! &&& 0xf0) ||| (v / 256).toUInt8)
  else
    (b.set! (o + 1) ((b[o + 1]! &&& 0x0f) ||| ((v % 16) * 16).toUInt8)).set! (o + 2) (v / 16).toUInt8

def bytes (n : Nat) (x : UInt8) : ByteArray := ⟨Array.replicate n x⟩

end XCheck
