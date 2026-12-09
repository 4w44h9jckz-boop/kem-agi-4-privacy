import KemImpl.MLKEM
import KemImpl.X25519

/-!
# X-Wing (draft-06) in the constant-time language

Key generation, encapsulation and decapsulation, built from the ML-KEM-768 builders
(`KemImpl.MLKEM`), two X25519 ladders (`KemImpl.X25519`) and the SHA-3 builders that ML-KEM
uses. Arrays hold one byte per cell.

| program | inputs | outputs |
|---|---|---|
| `keyGenProg` | `sk` (32) | `pk` (1216) |
| `encapsProg` | `pk` (1216), `eseed` (64) | `ct` (1120), `ss` (32) |
| `decapsProg` | `sk` (32), `ct` (1120) | `ss` (32) |

## Declassification

Decapsulation re-derives the whole key pair from the 32-byte seed `sk`, as draft-06 does. ML-KEM
decapsulation needs a public copy of the ML-KEM encapsulation key `pk_M` to expand `Â`, so the
program publishes `pk_M` (1184 bytes) with `declassify` once ML-KEM key generation has computed
it. `pk_M` is the first part of the X-Wing public key, so this reveals nothing the receiver does
not publish. ML-KEM key generation also publishes `ρ`, which is part of `pk_M`. Key generation
publishes only `ρ`; encapsulation publishes nothing.

## Policies

Public: `pk` and `ct`, the copies of them the programs make (`WctM`, `WctX`, `WpkX`, through the
temporary `Wqx`), the published `pk_M` (`Wekp`, through `Wdy`), every loop counter, and what the
ML-KEM builders compute from `ρ`. Secret: `sk`, `eseed` and everything else, including `pk_X` inside key generation and
decapsulation (it is hashed, never branched on or used as an index).
-/

namespace KemImpl.XWing

open CT KemImpl.MLKEM KemSpec.MLKEM

def p : Params := mlkem768

/-- `dst[0 .. 32) := 9, 0, …, 0`, the X25519 base point. -/
def basePointS (dst : Arr) : Stmt :=
  block [forR "Wbi" 0 32 (st dst (v "Wbi") 0), st dst 0 9]

/-- The combiner's input `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ 5c2e2f2f5e5c` in array `Wcin` (134 bytes),
then `ss := SHA3-256(Wcin)`. -/
def combinerS (ssM ssX ctX pkX ss : Arr) : Stmt := block [
  copyS "Wc" ⟨"Wcin", 0⟩ ⟨ssM, 0⟩ 32,
  copyS "Wc" ⟨"Wcin", 32⟩ ⟨ssX, 0⟩ 32,
  copyS "Wc" ⟨"Wcin", 64⟩ ⟨ctX, 0⟩ 32,
  copyS "Wc" ⟨"Wcin", 96⟩ ⟨pkX, 0⟩ 32,
  block ([0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c].zipIdx.map fun (b, i) =>
    st "Wcin" (cst (128 + i)) (cst b)),
  sha3_256S "WH" "WHS" "Wcin" 0 134 ss 0]

/-- Section 5.2: `Wexp := SHAKE256(sk, 96)`, ML-KEM-768.KeyGen_internal(Wexp[0:32], Wexp[32:64])
into `WekM`/`WdkM`, `sk_X := Wexp[64:96]` in `WskX`, `pk_X := X25519(sk_X, 9)` in `WpkXs`. -/
def expandS : Stmt := block [
  shake256S "WH" "WHS" "sk" 0 32 "Wexp" 0 96,
  keyGenS p "Mk" ⟨"Wexp", 0⟩ ⟨"Wexp", 32⟩ ⟨"WekM", 0⟩ ⟨"WdkM", 0⟩,
  copyS "Wc" ⟨"WskX", 0⟩ ⟨"Wexp", 64⟩ 32,
  basePointS "Wbase",
  KemImpl.X25519.x25519 "Xk_" "WskX" "Wbase" "WpkXs"]

/-- Section 5.2.1: `pk := pk_M ‖ pk_X`. -/
def keyGenProg : Stmt := block [
  expandS,
  copyS "Wc" ⟨"pk", 0⟩ ⟨"WekM", 0⟩ 1184,
  copyS "Wc" ⟨"pk", 1184⟩ ⟨"WpkXs", 0⟩ 32]

/-- Section 5.4.1. -/
def encapsProg : Stmt := block [
  copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32,                     -- public copy
  copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32,
  basePointS "Wbase",
  KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs",          -- ct_X = X25519(ek_X, 9)
  KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX",            -- ss_X = X25519(ek_X, pk_X)
  encapsS p "Me" ⟨"pk", 0⟩ ⟨"eseed", 0⟩ ⟨"ct", 0⟩ ⟨"WssM", 0⟩,  -- (ss_M, ct_M)
  copyS "Wc" ⟨"ct", 1088⟩ ⟨"WctXs", 0⟩ 32,
  combinerS "WssM" "WssX" "WctXs" "WpkX" "ss"]

/-- Section 5.5. -/
def decapsProg : Stmt := block [
  expandS,
  forR "Wdi" 0 1184 (block [ld "Wdx" "WekM" (v "Wdi"), .declassify "Wdy" (v "Wdx"),
    st "Wekp" (v "Wdi") (v "Wdy")]),
  copyS "Wq" ⟨"WctM", 0⟩ ⟨"ct", 0⟩ 1088,                      -- public copies
  copyS "Wq" ⟨"WctX", 0⟩ ⟨"ct", 1088⟩ 32,
  decapsS p "Md" ⟨"WdkM", 0⟩ ⟨"Wekp", 0⟩ ⟨"WdkM", cst (768 * 3 + 32)⟩
    ⟨"WdkM", cst (768 * 3 + 64)⟩ "WctM" "WssM",
  KemImpl.X25519.x25519 "Xd_" "WskX" "WctX" "WssX",
  combinerS "WssM" "WssX" "WctX" "WpkXs" "ss"]

/-! ## Policies -/

/-- The X25519 ladders' public counters (`bt` is computed from the loop counter `i`). -/
def xCounters (pfxs : List String) : List Var := pfxs.flatMap KemImpl.X25519.counters

def keyGenPolicy : Policy :=
  ⟨dedup (loopVars keyGenProg ++ xCounters ["Xk_"] ++ ["Mky"] ++ kpkePub "MkK"),
    "MkR" :: kpkePubArrs "MkK"⟩

def encapsPolicy : Policy :=
  ⟨dedup (loopVars encapsProg ++ xCounters ["Xe_", "Xs_"] ++ ["Wqx"] ++ kpkePub "MeE"), ["pk", "WpkX"] ++ kpkePubArrs "MeE"⟩

def decapsPolicy : Policy :=
  ⟨dedup (loopVars decapsProg ++ xCounters ["Xk_", "Xd_"] ++ ["Mky", "Wdy", "Wqx"] ++ kpkePub "MkK" ++ nttExtraPub "MdD" ++
      kpkePub "MdE"),
    ["ct", "WctM", "WctX", "Wekp", "MkR"] ++ kpkePubArrs "MkK" ++ kpkePubArrs "MdE"⟩

/-! ## Constant-time theorems

Encapsulation has no `declassify`, so its theorem is `ConstantTime`. Key generation and
decapsulation declassify (`ρ`; `ρ` and `pk_M`), so theirs are `ct_sound`'s: traces from states
that agree on the public inputs are equal, or equal up to a `declassify` whose values differ. -/

theorem xwing_encaps_ct : ConstantTime .std encapsPolicy encapsProg :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem xwing_keygen_ct : ∀ σ₁ σ₂, LowEq keyGenPolicy σ₁ σ₂ →
    Related keyGenPolicy (exec .std keyGenProg σ₁) (exec .std keyGenProg σ₂) :=
  ct_sound .std _ _ (by decide +kernel)

theorem xwing_decaps_ct : ∀ σ₁ σ₂, LowEq decapsPolicy σ₁ σ₂ →
    Related decapsPolicy (exec .std decapsProg σ₁) (exec .std decapsProg σ₂) :=
  ct_sound .std _ _ (by decide +kernel)

end KemImpl.XWing
