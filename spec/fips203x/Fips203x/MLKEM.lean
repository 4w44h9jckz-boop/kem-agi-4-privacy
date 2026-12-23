import Fips203x.Kpke

/-!
# ML-KEM.KeyGen_internal, Encaps_internal and Decaps_internal

`KemSpec`'s Algorithms 16 to 18 are the note's, for any parameter set of the note and our `Params` with
the same five numbers. On an input of the right lengths whose matrix `Â` finishes within some number
`nb` of SHAKE128 blocks, the note returns `some` of our bytes (`Agrees`). The note returns `none` if
and only if no such `nb` exists (`Refuses`). `params_512`, `params_768` and `params_1024` say that the
three parameter sets of the note give `mlkem512`, `mlkem768` and `mlkem1024`.
-/

namespace Fips203x
open Standards Standards.Fips203
open KemSpec.MLKEM (Params kpkeKeyGen kpkeEncrypt kpkeDecrypt keyGenInternal encapsInternal decapsInternal
  MatrixWithin)

section
variable [P : ParameterSet]

theorem size_keyGenInternal (name : String) (d z : ByteArray) (hz : z.size = 32) :
    (keyGenInternal (params P name) d z).1.size = 384 * k + 32 ∧
      (keyGenInternal (params P name) d z).2.size = 768 * k + 96 := by
  simp only [keyGenInternal, ByteArray.size_append, (size_kpkeKeyGen name d).1, (size_kpkeKeyGen name d).2,
    size_H, hz]
  exact ⟨trivial, by omega⟩

/-- Algorithm 16 within the bound. -/
theorem KeyGen_internal_eq_some (name : String) (d z : ByteArray) (hd : d.size = 32) (hz : z.size = 32) (nb : Nat)
    (hw : MatrixWithin nb k (KemSpec.MLKEM.G (d.push k.toUInt8)).1) :
    ML_KEM.KeyGen_internal (bv d hd) (bv z hz) =
      some (bv (keyGenInternal (params P name) d z).1 (size_keyGenInternal name d z hz).1,
        bv (keyGenInternal (params P name) d z).2 (size_keyGenInternal name d z hz).2) := by
  unfold ML_KEM.KeyGen_internal
  rw [KeyGen_eq_some name d hd nb hw]
  simp only [Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq]
  have hk : keyGenInternal (params P name) d z = ((kpkeKeyGen (params P name) d).1,
      (kpkeKeyGen (params P name) d).2 ++ (kpkeKeyGen (params P name) d).1 ++
        KemSpec.MLKEM.H (kpkeKeyGen (params P name) d).1 ++ z) := rfl
  apply Prod.ext
  · simp only [hk]
  · apply Vector.toList_inj.mp
    simp only [Vector.toList_cast, Vector.toList_append, toList_bv]
    rw [← H_eq _ (size_H _), toList_bv, hk]
    simp only [bl_append]

theorem size_encapsInternal (name : String) (ek m : ByteArray) :
    (encapsInternal (params P name) ek m).1.size = 32 ∧
      (encapsInternal (params P name) ek m).2.size = 32 * (du * k + dv) :=
  ⟨size_G1 _, size_kpkeEncrypt name _ _ _⟩

/-- Algorithm 17 within the bound. -/
theorem Encaps_internal_eq_some (name : String) (ek m : ByteArray) (hek : ek.size = 384 * k + 32)
    (hm : m.size = 32) (nb : Nat) (hw : MatrixWithin nb k (ek.extract (384 * k) (384 * k + 32))) :
    ML_KEM.Encaps_internal (bv ek hek) (bv m hm) =
      some (bv (encapsInternal (params P name) ek m).1 (size_encapsInternal name ek m).1,
        bv (encapsInternal (params P name) ek m).2 (size_encapsInternal name ek m).2) := by
  unfold ML_KEM.Encaps_internal
  rw [toList_bv, toList_bv, ← H_eq _ (size_H _), toList_bv, ← bl_append, G_bv]
  simp only
  rw [Encrypt_eq_some name ek m _ hek hm (size_G2 _) nb hw]
  simp only [Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq]
  rfl

theorem size_decapsInternal (name : String) (dk c : ByteArray) : (decapsInternal (params P name) dk c).size = 32 := by
  unfold decapsInternal
  simp only
  split
  · exact size_J _
  · exact size_G1 _

/-- Algorithm 18 within the bound. The matrix is the one that re-encryption expands from the copy of
`ek` in `dk`. -/
theorem Decaps_internal_eq_some (name : String) (dk c : ByteArray) (hdk : dk.size = 768 * k + 96)
    (hc : c.size = 32 * (du * k + dv)) (nb : Nat) (hw : MatrixWithin nb k (dk.extract (768 * k) (768 * k + 32))) :
    ML_KEM.Decaps_internal (bv dk hdk) (bv c hc) =
      some (bv (decapsInternal (params P name) dk c) (size_decapsInternal name dk c)) := by
  have h1 : (dk.extract 0 (384 * k)).size = 384 * k := by simp [hdk]; omega
  have h2 : (dk.extract (384 * k) (768 * k + 32)).size = 384 * k + 32 := by simp [hdk]; omega
  have h3 : (dk.extract (768 * k + 32) (768 * k + 64)).size = 32 := by simp [hdk]
  have h4 : (dk.extract (768 * k + 64) (768 * k + 96)).size = 32 := by simp [hdk]
  have hw' : MatrixWithin nb k ((dk.extract (384 * k) (768 * k + 32)).extract (384 * k) (384 * k + 32)) := by
    rw [ByteArray.extract_extract, show 384 * k + 384 * k = 768 * k by omega,
      show min (384 * k + (384 * k + 32)) (768 * k + 32) = 768 * k + 32 by omega]
    exact hw
  unfold ML_KEM.Decaps_internal
  simp only
  rw [← bv_extract dk hdk 0 (384 * k) ⟨by omega, by omega⟩ h1,
    ← bv_extract dk hdk (384 * k) (768 * k + 32) ⟨by omega, by omega⟩ h2,
    ← bv_extract dk hdk (768 * k + 32) (768 * k + 64) ⟨by omega, by omega⟩ h3,
    ← bv_extract dk hdk (768 * k + 64) (768 * k + 96) ⟨by omega, by omega⟩ h4,
    Decrypt_eq name _ c h1 hc]
  simp only [toList_bv]
  rw [← bl_append, ← bl_append, G_bv, ← J_eq _ (size_J _)]
  simp only
  rw [Encrypt_eq_some name _ _ _ h2 (size_kpkeDecrypt _ _ _) (size_G2 _) nb hw']
  simp only [Option.bind_eq_bind, Option.bind_some, pure]
  simp only [ne_eq, bv_inj]
  split
  · rename_i h5
    congr 1
    apply (bv_inj _ _ _ _).mpr
    unfold decapsInternal
    simp only [bne_iff_ne, ne_eq, params_k]
    rw [ite_yes h5]
  · rename_i h5
    congr 1
    apply (bv_inj _ _ _ _).mpr
    unfold decapsInternal
    simp only [bne_iff_ne, ne_eq, params_k]
    rw [ite_no h5]

/-- Algorithm 16 returns `none` if and only if no bound covers `Â`. -/
theorem KeyGen_internal_eq_none (d z : ByteArray) (hd : d.size = 32) (hz : z.size = 32) :
    ML_KEM.KeyGen_internal (bv d hd) (bv z hz) = none ↔
      ∀ nb, ¬ MatrixWithin nb k (KemSpec.MLKEM.G (d.push k.toUInt8)).1 := by
  constructor
  · intro h nb hw
    rw [KeyGen_internal_eq_some "" d z hd hz nb hw] at h
    exact absurd h (Option.some_ne_none _)
  · intro h
    unfold ML_KEM.KeyGen_internal
    rw [KeyGen_eq_none d hd h]
    rfl

/-- Algorithm 17 returns `none` if and only if no bound covers `Â`. -/
theorem Encaps_internal_eq_none (ek m : ByteArray) (hek : ek.size = 384 * k + 32) (hm : m.size = 32) :
    ML_KEM.Encaps_internal (bv ek hek) (bv m hm) = none ↔
      ∀ nb, ¬ MatrixWithin nb k (ek.extract (384 * k) (384 * k + 32)) := by
  constructor
  · intro h nb hw
    rw [Encaps_internal_eq_some "" ek m hek hm nb hw] at h
    exact absurd h (Option.some_ne_none _)
  · intro h
    unfold ML_KEM.Encaps_internal
    rw [toList_bv, toList_bv, ← H_eq _ (size_H _), toList_bv, ← bl_append, G_bv]
    simp only
    rw [Encrypt_eq_none ek m _ hek hm (size_G2 _) h]
    rfl

/-- Algorithm 18 returns `none` if and only if no bound covers `Â`. -/
theorem Decaps_internal_eq_none (dk c : ByteArray) (hdk : dk.size = 768 * k + 96)
    (hc : c.size = 32 * (du * k + dv)) :
    ML_KEM.Decaps_internal (bv dk hdk) (bv c hc) = none ↔
      ∀ nb, ¬ MatrixWithin nb k (dk.extract (768 * k) (768 * k + 32)) := by
  constructor
  · intro h nb hw
    rw [Decaps_internal_eq_some "" dk c hdk hc nb hw] at h
    exact absurd h (Option.some_ne_none _)
  · intro h
    have h1 : (dk.extract 0 (384 * k)).size = 384 * k := by simp [hdk]; omega
    have h2 : (dk.extract (384 * k) (768 * k + 32)).size = 384 * k + 32 := by simp [hdk]; omega
    have h3 : (dk.extract (768 * k + 32) (768 * k + 64)).size = 32 := by simp [hdk]
    have hw' : ∀ nb, ¬ MatrixWithin nb k ((dk.extract (384 * k) (768 * k + 32)).extract (384 * k) (384 * k + 32)) := by
      rw [ByteArray.extract_extract, show 384 * k + 384 * k = 768 * k by omega,
        show min (384 * k + (384 * k + 32)) (768 * k + 32) = 768 * k + 32 by omega]
      exact h
    unfold ML_KEM.Decaps_internal
    simp only
    rw [← bv_extract dk hdk 0 (384 * k) ⟨by omega, by omega⟩ h1,
      ← bv_extract dk hdk (384 * k) (768 * k + 32) ⟨by omega, by omega⟩ h2,
      ← bv_extract dk hdk (768 * k + 32) (768 * k + 64) ⟨by omega, by omega⟩ h3,
      Decrypt_eq "" _ c h1 hc]
    simp only [toList_bv]
    rw [← bl_append, G_bv]
    simp only
    rw [Encrypt_eq_none _ _ _ h2 (size_kpkeDecrypt _ _ _) (size_G2 _) hw']
    rfl

end

theorem size_lo (c : ByteArray) (hc : c.size = 64) : (c.extract 0 32).size = 32 := by simp [hc]

theorem size_hi (c : ByteArray) (hc : c.size = 64) : (c.extract 32 64).size = 32 := by simp [hc]

open KemSpec.MLKEM (det domain mlkem512 mlkem768 mlkem1024) in
/-- On every input of the right lengths in `domain (params P name) nb`, where every entry of `Â` finishes
within `nb` blocks of SHAKE128, the note's three internal algorithms under `P` return `some` of
`KemSpec`'s (`det` runs them). Key generation reads its 64 coins as `d ‖ z`. -/
structure Agrees (P : ParameterSet) (name : String) (nb : Nat) : Prop where
  keyGen : ∀ (c : ByteArray) (hc : c.size = 64), (domain (params P name) nb).keyGen c →
    ML_KEM.KeyGen_internal (bv (c.extract 0 32) (size_lo c hc)) (bv (c.extract 32 64) (size_hi c hc)) =
      some (bv ((det (params P name)).keyGen c).1 (size_keyGenInternal name _ _ (size_hi c hc)).1,
        bv ((det (params P name)).keyGen c).2 (size_keyGenInternal name _ _ (size_hi c hc)).2)
  encaps : ∀ (ek m : ByteArray) (hek : ek.size = 384 * k + 32) (hm : m.size = 32),
    (domain (params P name) nb).encaps ek m →
    ML_KEM.Encaps_internal (bv ek hek) (bv m hm) =
      some (bv ((det (params P name)).encaps ek m).1 (size_encapsInternal name ek m).1,
        bv ((det (params P name)).encaps ek m).2 (size_encapsInternal name ek m).2)
  decaps : ∀ (dk c : ByteArray) (hdk : dk.size = 768 * k + 96) (hc : c.size = 32 * (du * k + dv)),
    (domain (params P name) nb).decaps dk c →
    ML_KEM.Decaps_internal (bv dk hdk) (bv c hc) =
      some (bv ((det (params P name)).decaps dk c) (size_decapsInternal name dk c))

open KemSpec.MLKEM (det domain mlkem512 mlkem768 mlkem1024) in
/-- On every input of the right lengths, the note's three internal algorithms return `none` if and only
if no bound covers every entry of `Â`: the input is in no `domain (params P name) nb`. -/
structure Refuses (P : ParameterSet) (name : String) : Prop where
  keyGen : ∀ (c : ByteArray) (hc : c.size = 64),
    ML_KEM.KeyGen_internal (bv (c.extract 0 32) (size_lo c hc)) (bv (c.extract 32 64) (size_hi c hc)) = none ↔
      ∀ nb, ¬ (domain (params P name) nb).keyGen c
  encaps : ∀ (ek m : ByteArray) (hek : ek.size = 384 * k + 32) (hm : m.size = 32),
    ML_KEM.Encaps_internal (bv ek hek) (bv m hm) = none ↔ ∀ nb, ¬ (domain (params P name) nb).encaps ek m
  decaps : ∀ (dk c : ByteArray) (hdk : dk.size = 768 * k + 96) (hc : c.size = 32 * (du * k + dv)),
    ML_KEM.Decaps_internal (bv dk hdk) (bv c hc) = none ↔ ∀ nb, ¬ (domain (params P name) nb).decaps dk c

theorem agrees (P : ParameterSet) (name : String) (nb : Nat) : Agrees P name nb where
  keyGen _ _ hD := KeyGen_internal_eq_some name _ _ _ _ nb hD
  encaps ek m hek hm hD := Encaps_internal_eq_some name ek m hek hm nb hD
  decaps dk c hdk hc hD := Decaps_internal_eq_some name dk c hdk hc nb hD

theorem refuses (P : ParameterSet) (name : String) : Refuses P name where
  keyGen _ _ := KeyGen_internal_eq_none _ _ _ _
  encaps ek m hek hm := Encaps_internal_eq_none ek m hek hm
  decaps dk c hdk hc := Decaps_internal_eq_none dk c hdk hc

theorem params_512 : params ML_KEM_512 "ML-KEM-512" = KemSpec.MLKEM.mlkem512 := rfl
theorem params_768 : params ML_KEM_768 "ML-KEM-768" = KemSpec.MLKEM.mlkem768 := rfl
theorem params_1024 : params ML_KEM_1024 "ML-KEM-1024" = KemSpec.MLKEM.mlkem1024 := rfl

/-! ## ML-KEM-512, ML-KEM-768 and ML-KEM-1024 -/

theorem agrees_512 (nb : Nat) : Agrees ML_KEM_512 "ML-KEM-512" nb := agrees _ _ nb
theorem agrees_768 (nb : Nat) : Agrees ML_KEM_768 "ML-KEM-768" nb := agrees _ _ nb
theorem agrees_1024 (nb : Nat) : Agrees ML_KEM_1024 "ML-KEM-1024" nb := agrees _ _ nb
theorem refuses_512 : Refuses ML_KEM_512 "ML-KEM-512" := refuses _ _
theorem refuses_768 : Refuses ML_KEM_768 "ML-KEM-768" := refuses _ _
theorem refuses_1024 : Refuses ML_KEM_1024 "ML-KEM-1024" := refuses _ _

end Fips203x
