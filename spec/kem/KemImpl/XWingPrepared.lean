import KemImpl.XWing
import KemImpl.MLKEMPrepared

/-!
# X-Wing decapsulation with a prepared key

`decapsProg` expands the 32-byte seed `sk` into the ML-KEM-768 key pair and the X25519 key pair
(`expandS`, draft-06 section 5.2) every time it runs, and its ML-KEM-768 decapsulation samples
`Â` from `ρ`. A receiver can do both once per key:

| program | inputs | outputs |
|---|---|---|
| `prepareProg` | `sk` (32) | `WekM` (1184), `WdkM` (2400), `WskX` (32), `WpkXs` (32), `MdEA` (`Â`) |
| `decapsPreparedProg` | the five arrays above, `ct` (1120) | `ss` (32) |

`prepareProg` is `expandS` followed by the `genMatrixS` statement inside `decapsProg`'s
ML-KEM-768 decapsulation, with the same names. `decapsPreparedProg` is the rest of
`decapsProg`, with `decapsAS` for `decapsS`.

## Policies

Everything derived from `sk` stays secret, `pk_M`, `ρ` and `Â` included, as in `decapsPolicy`.
`prepareProg`: public are the loop counters, the X25519 ladder's counters, and what SampleNTT
needs public with `ρ` secret (`genMatrixPubKey`), for both samplings of `Â`. Its theorem is
`ct_sound`'s, as for `keyGenProg`. `decapsPreparedProg`: public are `ct` and its copies `WctM`
and `WctX`, the loop counters, the ladder's counters and the NTT's layer length and block start.
It has no `declassify`, so its theorem is `ConstantTime.of_check`'s.
-/

namespace KemImpl.XWing

open CT KemImpl.MLKEM KemSpec.MLKEM

/-- `expandS`, then `Â` from `ρ = WekM[1152 : 1184]` into `MdEA`, as `decapsProg`'s ML-KEM-768
decapsulation samples it. -/
def prepareProg : Stmt := block [
  expandS,
  genMatrixS ("Md" ++ "E" ++ "a") p.k (Loc.plusN ⟨"WekM", 0⟩ (384 * p.k)) ("Md" ++ "E" ++ "A")]

/-- The arrays a prepared key holds. -/
def preparedArrs : List Arr := ["WekM", "WdkM", "WskX", "WpkXs", "Md" ++ "E" ++ "A"]

/-- `decapsProg` without `expandS`, with `Â` read from `MdEA`. -/
def decapsPreparedProg : Stmt := block [
  copyS "Wq" ⟨"WctM", 0⟩ ⟨"ct", 0⟩ 1088,                      -- public copies
  copyS "Wq" ⟨"WctX", 0⟩ ⟨"ct", 1088⟩ 32,
  decapsAS p "Md" ⟨"WdkM", 0⟩ ⟨"WekM", 0⟩ ⟨"WdkM", cst (768 * 3 + 32)⟩
    ⟨"WdkM", cst (768 * 3 + 64)⟩ "WctM" "WssM",
  KemImpl.X25519.x25519 "Xd_" "WskX" "WctX" "WssX",
  combinerS "WssM" "WssX" "WctX" "WpkXs" "ss"]

def preparePolicy : Policy :=
  ⟨dedup (loopVars prepareProg ++ xCounters ["Xk_"] ++ kpkePubKey "MkK" ++
      genMatrixPubKey ("MdE" ++ "a")), []⟩

def decapsPreparedPolicy : Policy :=
  ⟨dedup (loopVars decapsPreparedProg ++ xCounters ["Xd_"] ++ ["Wqx"] ++ nttExtraPub "MdD" ++
      nttExtraPub "MdE"),
    ["ct", "WctM", "WctX"]⟩

theorem xwing_prepare_ct : ∀ σ₁ σ₂, LowEq preparePolicy σ₁ σ₂ →
    Related preparePolicy (exec .std prepareProg σ₁) (exec .std prepareProg σ₂) :=
  ct_sound .std _ _ (by decide +kernel)

theorem xwing_decaps_prepared_ct : ConstantTime .std decapsPreparedPolicy decapsPreparedProg :=
  .of_check (by decide +kernel) (by decide +kernel)

end KemImpl.XWing
