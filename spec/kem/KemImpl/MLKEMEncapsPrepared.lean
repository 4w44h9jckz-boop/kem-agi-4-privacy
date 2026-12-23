import KemImpl.MLKEMPrepared

/-!
# ML-KEM encapsulation with a prepared key

`encapsProg` samples the matrix `Â` from `ρ` (the last 32 bytes of `ek`) every time it runs,
inside K-PKE.Encrypt (steps 3–8 of Algorithm 14). `Â` depends only on the recipient's key, so a
sender who pays one recipient more than once can sample it once per key:

| program | inputs | outputs |
|---|---|---|
| `prepareEkProg p` | `ek` (384k+32) | `MEA` (`256 k²` coefficients, `Â` in NTT form) |
| `encapsPreparedProg p` | `ek` (384k+32), `MEA`, `m` (32) | `ct`, `ss` (32) |

`prepareEkProg p` is the `genMatrixS` statement inside `encapsProg p`, with the same names, and
`encapsPreparedProg p` is `encapsProg p` without it (`encapsS_split`, `encapsProg_split`,
`encapsPreparedProg_split`): it reads `Â` from `MEA`, where `encapsProg` writes it. Decapsulation
re-encrypts with the same names, so `prepareEkProg p` is also decapsulation's `prepareProg p`
(`prepareEkProg_eq`). Neither program checks the encapsulation key (FIPS 203 §7.2); the Rust crate
does that once, when it prepares the key.

## Policies

As for encapsulation (`encapsPolicy`). `prepareEkProg`: `ek` is public, and so is everything
SampleNTT computes from `ρ`. `encapsPreparedProg`: public are `ek`, `MEA` (computed from `ek`),
the loop counters and the NTT's layer length and block start; `m` and everything else are
secret. The prepared encapsulation has no `declassify` (only SampleNTT had one), so its theorem
is `ConstantTime.of_check`'s.

`KemImpl/RecipientKey.lean` proves both traces independent of `ek` as well: the preparation's up
to SampleNTT's bit per entry of `Â`, which encapsulation publishes on every call, and the prepared
encapsulation's with no exception.
-/

namespace KemImpl.MLKEM
open CT KemSpec.MLKEM

/-- The steps of `encapsS` before K-PKE.Encrypt: the tables, `m` and `H(ek)` into `pfx ++ "gi"`,
and `(K, r) := G(m ‖ H(ek))` into `pfx ++ "go"`. -/
def encapsHead (p : Params) (pfx : String) (ek m : Loc) : List Stmt :=
  let Z := pfx ++ "Z"; let Γ := pfx ++ "G"; let Gi := pfx ++ "gi"; let Go := pfx ++ "go"
  let H := pfx ++ "H"; let HS := pfx ++ "HS"
  [ tablesS Z Γ,
    copyS (pfx ++ "c") ⟨Gi, 0⟩ m 32,
    sha3_256S H HS ek.arr ek.off p.ekLen Gi 32,
    sha3_512S H HS Gi 0 64 Go 0]

/-- `encapsS` with `kpkeEncryptAS` for `kpkeEncryptS`: it reads `Â` from `pfx ++ "EA"`. -/
def encapsAS (p : Params) (pfx : String) (ek m ct ss : Loc) : Stmt :=
  block (encapsHead p pfx ek m ++
    [kpkeEncryptAS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
      ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ct,
     copyS (pfx ++ "c") ss ⟨pfx ++ "go", 0⟩ 32])

/-- `encapsS` is the same steps with `kpkeEncryptS`. -/
theorem encapsS_split (p : Params) (pfx : String) (ek m ct ss : Loc) :
    encapsS p pfx ek m ct ss =
      block (encapsHead p pfx ek m ++
        [kpkeEncryptS p (pfx ++ "E") (pfx ++ "H") (pfx ++ "HS") (pfx ++ "Z") (pfx ++ "G") ek
          ⟨pfx ++ "gi", 0⟩ ⟨pfx ++ "go", 32⟩ ct,
         copyS (pfx ++ "c") ss ⟨pfx ++ "go", 0⟩ 32]) := rfl

/-- Samples `Â` from `ρ = ek[384k : 384k + 32]` into `MEA`: the statement `encapsProg p` runs
inside K-PKE.Encrypt. -/
def prepareEkProg (p : Params) : Stmt :=
  genMatrixS ("M" ++ "E" ++ "a") p.k (Loc.plusN ⟨"ek", 0⟩ (384 * p.k)) ("M" ++ "E" ++ "A")

/-- The sender's preparation is the receiver's: decapsulation re-encrypts with the names
encapsulation uses. -/
theorem prepareEkProg_eq (p : Params) : prepareEkProg p = prepareProg p := rfl

/-- `encapsProg p` with `Â` read from `MEA`. -/
def encapsPreparedProg (p : Params) : Stmt :=
  encapsAS p "M" ⟨"ek", 0⟩ ⟨"m", 0⟩ ⟨"ct", 0⟩ ⟨"ss", 0⟩

/-- The arrays of a prepared encapsulation key, as the crate's `PreparedEk` holds them: `ek`
and `Â` (`preparedArrs`). -/
def ekKeyArrs : List Arr := "ek" :: preparedArrs

/-- `prepareEkProg p` is the sampling step inside `encapsProg p`. -/
theorem encapsProg_split (p : Params) : encapsProg p =
    block (encapsHead p "M" ⟨"ek", 0⟩ ⟨"m", 0⟩ ++
      [block (kpkeDecodeT p ("M" ++ "E") ⟨"ek", 0⟩ :: prepareEkProg p ::
          kpkeEncryptTail p ("M" ++ "E") ("M" ++ "H") ("M" ++ "HS") ("M" ++ "Z") ("M" ++ "G")
            ⟨"M" ++ "gi", 0⟩ ⟨"M" ++ "go", 32⟩ ⟨"ct", 0⟩),
       copyS ("M" ++ "c") ⟨"ss", 0⟩ ⟨"M" ++ "go", 0⟩ 32]) := rfl

/-- `encapsPreparedProg p` is `encapsProg p` without that step. -/
theorem encapsPreparedProg_split (p : Params) : encapsPreparedProg p =
    block (encapsHead p "M" ⟨"ek", 0⟩ ⟨"m", 0⟩ ++
      [block (kpkeDecodeT p ("M" ++ "E") ⟨"ek", 0⟩ ::
          kpkeEncryptTail p ("M" ++ "E") ("M" ++ "H") ("M" ++ "HS") ("M" ++ "Z") ("M" ++ "G")
            ⟨"M" ++ "gi", 0⟩ ⟨"M" ++ "go", 32⟩ ⟨"ct", 0⟩),
       copyS ("M" ++ "c") ⟨"ss", 0⟩ ⟨"M" ++ "go", 0⟩ 32]) := rfl

/-- Preparation: `ek` public, and what SampleNTT computes from `ρ`, as in `encapsPolicy`. -/
def prepareEkPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (prepareEkProg p) ++ genMatrixPub ("ME" ++ "a")), "ek" :: kpkePubArrs "ME"⟩

/-- Prepared encapsulation: `m` secret; public are `ek`, `Â` (computed from `ek`), the loop
counters and the NTT's layer length and block start. -/
def encapsPreparedPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (encapsPreparedProg p) ++ nttExtraPub "ME"), ["ek", "MEA"]⟩

/-! ## Constant-time theorems

The preparation and its policy are decapsulation's (`prepareEkProg_eq`), so its theorems are
`mlkem512_prepare_ct` and the others. -/

theorem mlkem512_prepare_ek_ct :
    ConstantTime .std (prepareEkPolicy mlkem512) (prepareEkProg mlkem512) :=
  mlkem512_prepare_ct
theorem mlkem768_prepare_ek_ct :
    ConstantTime .std (prepareEkPolicy mlkem768) (prepareEkProg mlkem768) :=
  mlkem768_prepare_ct
theorem mlkem1024_prepare_ek_ct :
    ConstantTime .std (prepareEkPolicy mlkem1024) (prepareEkProg mlkem1024) :=
  mlkem1024_prepare_ct

theorem mlkem512_encaps_prepared_ct :
    ConstantTime .std (encapsPreparedPolicy mlkem512) (encapsPreparedProg mlkem512) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem mlkem768_encaps_prepared_ct :
    ConstantTime .std (encapsPreparedPolicy mlkem768) (encapsPreparedProg mlkem768) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem mlkem1024_encaps_prepared_ct :
    ConstantTime .std (encapsPreparedPolicy mlkem1024) (encapsPreparedProg mlkem1024) :=
  .of_check (by decide +kernel) (by decide +kernel)

end KemImpl.MLKEM
