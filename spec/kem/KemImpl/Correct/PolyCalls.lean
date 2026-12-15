import KemImpl.Correct.PolyDot

/-!
# Name conditions at the call sites

The prefixes are those the top-level programs give: `keyGenS`/`encapsS`/`decapsS` run with `"M"`
(tables at `"M" ++ "Z"`, `"M" ++ "G"`), K-PKE.KeyGen with `"MK"`, K-PKE.Encrypt with `"ME"`,
K-PKE.Decrypt with `"MD"`. The loop variable `pfx ++ "i"` of K-PKE is an outer variable, read by
the offsets and written by none of the builders.
-/

open CT KemImpl.MLKEM KemSpec.MLKEM KemImpl.Correct KemImpl.Correct.PolyProof

/-! ### nttS / invNttS -/

-- KeyGen 16–17: `nttS (pfx ++ "n") Z (polyAt SE (v i))`
example : NttNames ("MK" ++ "n") ("M" ++ "Z") (polyAt ("MK" ++ "V") (v ("MK" ++ "i"))) := by
  names_ok
-- Encrypt 18: `nttS (pfx ++ "n") Z (polyAt Y (v i))`
example : NttNames ("ME" ++ "n") ("M" ++ "Z") (polyAt ("ME" ++ "Y") (v ("ME" ++ "i"))) := by
  names_ok
-- Decrypt 6: `nttS (pfx ++ "n") Z (polyAt U (v i))`
example : NttNames ("MD" ++ "n") ("M" ++ "Z") (polyAt ("MD" ++ "U") (v ("MD" ++ "i"))) := by
  names_ok
-- Encrypt 19: `invNttS (pfx ++ "n") Z (polyAt U (v i))`
example : InvNames ("ME" ++ "n") ("M" ++ "Z") (polyAt ("ME" ++ "U") (v ("ME" ++ "i"))) := by
  names_ok
-- Encrypt 21: `invNttS (pfx ++ "n") Z ⟨V, 0⟩`
example : InvNames ("ME" ++ "n") ("M" ++ "Z") ⟨"ME" ++ "W", 0⟩ := by names_ok
-- Decrypt 6: `invNttS (pfx ++ "n") Z ⟨W, 0⟩`
example : InvNames ("MD" ++ "n") ("M" ++ "Z") ⟨"MD" ++ "X", 0⟩ := by names_ok

/-! ### dotS -/

-- KeyGen 18: `dotS (pfx ++ "m") Γ k A (fun j => (v i * cst k + j) <<< 8) SE (fun j => j <<< 8) (polyAt T (v i))`
example : DotNames ("MK" ++ "m") ("M" ++ "G") ("MK" ++ "A") ("MK" ++ "V")
    (polyAt ("MK" ++ "T") (v ("MK" ++ "i"))) := by names_ok
-- Encrypt 19: `dotS (pfx ++ "m") Γ k A (fun j => (j * cst k + v i) <<< 8) Y (fun j => j <<< 8) (polyAt U (v i))`
example : DotNames ("ME" ++ "m") ("M" ++ "G") ("ME" ++ "A") ("ME" ++ "Y")
    (polyAt ("ME" ++ "U") (v ("ME" ++ "i"))) := by names_ok
-- Encrypt 21: `dotS (pfx ++ "m") Γ k T (fun j => j <<< 8) Y (fun j => j <<< 8) ⟨V, 0⟩`
example : DotNames ("ME" ++ "m") ("M" ++ "G") ("ME" ++ "T") ("ME" ++ "Y") ⟨"ME" ++ "W", 0⟩ := by
  names_ok
-- Decrypt 6: `dotS (pfx ++ "m") Γ k S (fun j => j <<< 8) U (fun j => j <<< 8) ⟨W, 0⟩`
example : DotNames ("MD" ++ "m") ("M" ++ "G") ("MD" ++ "S") ("MD" ++ "U") ⟨"MD" ++ "X", 0⟩ := by
  names_ok

theorem w_shl (n s : Nat) (hs : s < 64) (h : n * 2 ^ s < 2 ^ 64) :
    n.toUInt64 <<< s.toUInt64 = (n * 2 ^ s).toUInt64 := by
  have hn : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (Nat.two_pow_pos s)) h
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, w_toNat _ hn, w_toNat _ h, w_toNat s (by omega),
    Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

/-- The offset hypothesis of `run_dotS` holds at KeyGen step 18, with `F j = 256 (k i + j)`. -/
example (σ : State) (k I : Nat) (hI : σ.get ("MK" ++ "i") = I.toUInt64)
    (hb : (I * k + k) * 256 < 2 ^ 64) :
    ∀ j < k, ∀ τ : State, (∀ x, x ∉ dotVars ("MK" ++ "m") → τ.get x = σ.get x) →
      τ.get ("MK" ++ "m" ++ "j") = j.toUInt64 →
      (eval τ ((fun j => (v ("MK" ++ "i") * cst k + j) <<< 8) (v ("MK" ++ "m" ++ "j")))).toNat =
        (I * k + j) * 256 := by
  intro j hj τ h1 h2
  have e1 : τ.get ("MK" ++ "i") = I.toUInt64 := by
    rw [h1 ("MK" ++ "i") (by decide +kernel)]; exact hI
  have h3 := Nat.mul_le_mul_right 256 (show I * k + j ≤ I * k + k by omega)
  have hb' : (I * k + j) * 2 ^ 8 < 2 ^ 64 := Nat.lt_of_le_of_lt h3 hb
  show ((τ.get ("MK" ++ "i") * k.toUInt64 + τ.get ("MK" ++ "m" ++ "j")) <<< (8 : Word)).toNat = _
  rw [e1, h2, w_mul, w_add, show (8 : Word) = (8 : Nat).toUInt64 from rfl,
    w_shl _ _ (by decide) hb', w_toNat _ hb']

/-- The offset hypothesis of `run_dotS` for `fun j => j <<< 8`, with `G j = 256 j`. -/
example (σ : State) (k : Nat) (hk : k ≤ 4) :
    ∀ j < k, ∀ τ : State, (∀ x, x ∉ dotVars ("MK" ++ "m") → τ.get x = σ.get x) →
      τ.get ("MK" ++ "m" ++ "j") = j.toUInt64 →
      (eval τ ((fun (j : Exp) => j <<< 8) (v ("MK" ++ "m" ++ "j")))).toNat = j * 256 := by
  intro j hj τ _ h2
  show (τ.get ("MK" ++ "m" ++ "j") <<< (8 : Word)).toNat = _
  rw [h2, show (8 : Word) = (8 : Nat).toUInt64 from rfl, w_shl _ _ (by decide) (by omega),
    w_toNat _ (by omega)]

/-! ### addS / subS -/

-- KeyGen 18: `addS (pfx ++ "s") (polyAt T (v i)) (polyAt SE (v i + cst k)) (polyAt T (v i))`
example : ZipNames ("MK" ++ "s") (polyAt ("MK" ++ "T") (v ("MK" ++ "i")))
    (polyAt ("MK" ++ "V") (v ("MK" ++ "i") + cst 3)) (polyAt ("MK" ++ "T") (v ("MK" ++ "i"))) := by
  names_ok
-- Encrypt 19: `addS (pfx ++ "s") (polyAt U (v i)) (polyAt E (v i)) (polyAt U (v i))`
example : ZipNames ("ME" ++ "s") (polyAt ("ME" ++ "U") (v ("ME" ++ "i")))
    (polyAt ("ME" ++ "E") (v ("ME" ++ "i"))) (polyAt ("ME" ++ "U") (v ("ME" ++ "i"))) := by
  names_ok
-- Encrypt 21: `addS (pfx ++ "s") ⟨V, 0⟩ (polyAt E (cst k)) ⟨V, 0⟩`
example : ZipNames ("ME" ++ "s") ⟨"ME" ++ "W", 0⟩ (polyAt ("ME" ++ "E") (cst 4))
    ⟨"ME" ++ "W", 0⟩ := by names_ok
-- Decrypt 6: `subS (pfx ++ "s") ⟨V, 0⟩ ⟨W, 0⟩ ⟨W, 0⟩`
example : ZipNames ("MD" ++ "s") ⟨"MD" ++ "W", 0⟩ ⟨"MD" ++ "X", 0⟩ ⟨"MD" ++ "X", 0⟩ := by names_ok

/-! ### compressS / decompressS -/

-- Encrypt 22: `compressS (pfx ++ "s") p.du (polyAt U (v i))`
example : MapNames ("ME" ++ "s") (polyAt ("ME" ++ "U") (v ("ME" ++ "i"))) := by names_ok
-- Encrypt 23: `compressS (pfx ++ "s") p.dv ⟨V, 0⟩`
example : MapNames ("ME" ++ "s") ⟨"ME" ++ "W", 0⟩ := by names_ok
-- Decrypt 1, 3: `decompressS (pfx ++ "s") p.du (polyAt U (v i))`
example : MapNames ("MD" ++ "s") (polyAt ("MD" ++ "U") (v ("MD" ++ "i"))) := by names_ok
-- Encrypt 20: `decompressS (pfx ++ "s") 1 ⟨Mu, 0⟩`
example : MapNames ("ME" ++ "s") ⟨"ME" ++ "M", 0⟩ := by names_ok
