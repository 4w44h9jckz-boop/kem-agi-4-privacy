import KemImpl.XWing
import KemImpl.MLKEMEncapsPrepared

/-!
# X-Wing encapsulation with a prepared key

`encapsProg`'s ML-KEM-768 encapsulation samples `Â` from `ρ = pk[1152 : 1184]` every time it
runs. A sender who pays one recipient more than once can sample it once per key. Only the
ML-KEM-768 part is prepared: the X25519 part depends on the ephemeral key in `eseed` and runs as
in encapsulation.

| program | inputs | outputs |
|---|---|---|
| `prepareEkProg` | `pk` (1216) | `MeEA` (`Â`, 2304 coefficients) |
| `encapsPreparedProg` | `pk` (1216), `MeEA`, `eseed` (64) | `ct` (1120), `ss` (32) |

`prepareEkProg` is the `genMatrixS` statement inside `encapsProg`'s ML-KEM-768 encapsulation, with
the same names, and `encapsPreparedProg` is `encapsProg` with `encapsAS` for `encapsS`
(`encapsProg_split`, `encapsPreparedProg_split`).

## Policies

As for encapsulation (`encapsPolicy`). `prepareEkProg`: `pk` is public, and so is everything
SampleNTT computes from `ρ`. `encapsPreparedProg`: public are `pk`, the copy `WpkX` (through the
temporary `Wqx`), `MeEA` (computed from `pk`), the loop counters, the X25519 ladders' counters and
the NTT's layer length and block start; `eseed` and everything else are secret. The prepared
encapsulation has no `declassify`, so its theorem is `ConstantTime.of_check`'s.
-/

namespace KemImpl.XWing

open CT KemImpl.MLKEM KemSpec.MLKEM

/-- `Â` from `ρ = pk[1152 : 1184]` into `MeEA`, as `encapsProg`'s ML-KEM-768 encapsulation
samples it. -/
def prepareEkProg : Stmt :=
  genMatrixS ("Me" ++ "E" ++ "a") p.k (Loc.plusN ⟨"pk", 0⟩ (384 * p.k)) ("Me" ++ "E" ++ "A")

/-- `encapsProg` with `Â` read from `MeEA`. -/
def encapsPreparedProg : Stmt := block [
  copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32,                     -- public copy
  copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32,
  basePointS "Wbase",
  KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs",          -- ct_X = X25519(ek_X, 9)
  KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX",            -- ss_X = X25519(ek_X, pk_X)
  encapsAS p "Me" ⟨"pk", 0⟩ ⟨"eseed", 0⟩ ⟨"ct", 0⟩ ⟨"WssM", 0⟩,  -- (ss_M, ct_M)
  copyS "Wc" ⟨"ct", 1088⟩ ⟨"WctXs", 0⟩ 32,
  combinerS "WssM" "WssX" "WctXs" "WpkX" "ss"]

/-- The array `prepareEkProg` writes. -/
def preparedEkArrs : List Arr := ["Me" ++ "E" ++ "A"]

/-- The arrays of a prepared encapsulation key, as the crate's `PreparedEk` holds them: `pk` and
`Â`. -/
def ekKeyArrs : List Arr := "pk" :: preparedEkArrs

/-- `prepareEkProg` is the sampling step inside `encapsProg`. -/
theorem encapsProg_split : encapsProg = block [
    copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32,
    copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32,
    basePointS "Wbase",
    KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs",
    KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX",
    block (encapsHead p "Me" ⟨"pk", 0⟩ ⟨"eseed", 0⟩ ++
      [block (kpkeDecodeT p ("Me" ++ "E") ⟨"pk", 0⟩ :: prepareEkProg ::
          kpkeEncryptTail p ("Me" ++ "E") ("Me" ++ "H") ("Me" ++ "HS") ("Me" ++ "Z") ("Me" ++ "G")
            ⟨"Me" ++ "gi", 0⟩ ⟨"Me" ++ "go", 32⟩ ⟨"ct", 0⟩),
       copyS ("Me" ++ "c") ⟨"WssM", 0⟩ ⟨"Me" ++ "go", 0⟩ 32]),
    copyS "Wc" ⟨"ct", 1088⟩ ⟨"WctXs", 0⟩ 32,
    combinerS "WssM" "WssX" "WctXs" "WpkX" "ss"] := rfl

/-- `encapsPreparedProg` is `encapsProg` without that step. -/
theorem encapsPreparedProg_split : encapsPreparedProg = block [
    copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32,
    copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32,
    basePointS "Wbase",
    KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs",
    KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX",
    block (encapsHead p "Me" ⟨"pk", 0⟩ ⟨"eseed", 0⟩ ++
      [block (kpkeDecodeT p ("Me" ++ "E") ⟨"pk", 0⟩ ::
          kpkeEncryptTail p ("Me" ++ "E") ("Me" ++ "H") ("Me" ++ "HS") ("Me" ++ "Z") ("Me" ++ "G")
            ⟨"Me" ++ "gi", 0⟩ ⟨"Me" ++ "go", 32⟩ ⟨"ct", 0⟩),
       copyS ("Me" ++ "c") ⟨"WssM", 0⟩ ⟨"Me" ++ "go", 0⟩ 32]),
    copyS "Wc" ⟨"ct", 1088⟩ ⟨"WctXs", 0⟩ 32,
    combinerS "WssM" "WssX" "WctXs" "WpkX" "ss"] := rfl

def prepareEkPolicy : Policy :=
  ⟨dedup (loopVars prepareEkProg ++ genMatrixPub ("MeE" ++ "a")), "pk" :: kpkePubArrs "MeE"⟩

def encapsPreparedPolicy : Policy :=
  ⟨dedup (loopVars encapsPreparedProg ++ xCounters ["Xe_", "Xs_"] ++ ["Wqx"] ++ nttExtraPub "MeE"),
    ["pk", "WpkX", "MeEA"]⟩

theorem xwing_prepare_ek_ct : ConstantTime .std prepareEkPolicy prepareEkProg :=
  .of_checkPub (by decide +kernel) (by decide +kernel)

theorem xwing_encaps_prepared_ct : ConstantTime .std encapsPreparedPolicy encapsPreparedProg :=
  .of_check (by decide +kernel) (by decide +kernel)

end KemImpl.XWing
