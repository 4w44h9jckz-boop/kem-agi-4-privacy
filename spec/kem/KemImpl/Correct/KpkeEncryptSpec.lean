import KemImpl.Correct.KpkeDecrypt

/-!
# K-PKE.Encrypt on bytes read from cells, in closed form
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs)

theorem matTVec_genMatrix (k : Nat) (ρ : Bytes) (u : Array Poly) :
    matTVec (genMatrix k ρ) u = Array.ofFn (n := k) fun i =>
      dot (Array.ofFn (n := k) fun j => sampleNTT ((ρ.push i.val.toUInt8).push j.val.toUInt8)) u := by
  apply Array.ext
  · simp [matTVec, genMatrix]
  · intro i h1 h2
    simp only [matTVec, Array.getElem_ofFn]
    congr 1
    apply Array.ext
    · simp [genMatrix]
    · intro j g1 g2
      simp [genMatrix] at h2 g2 ⊢
      rw [getElem!_pos _ _ (by simp only [Array.size_ofFn]; exact h2), Array.getElem_ofFn]

theorem matVec_genMatrix (k : Nat) (ρ : Bytes) (u : Array Poly) :
    matVec (genMatrix k ρ) u = Array.ofFn (n := k) fun i =>
      dot (Array.ofFn (n := k) fun j => sampleNTT ((ρ.push j.val.toUInt8).push i.val.toUInt8)) u := by
  simp only [matVec, genMatrix, Array.map_ofFn]
  rfl

theorem zipWith_ofFn {α β γ : Type} (f : α → β → γ) (k : Nat) (a : Fin k → α) (b : Fin k → β) :
    Array.zipWith f (Array.ofFn a) (Array.ofFn b) = Array.ofFn fun i => f (a i) (b i) := by
  apply Array.ext
  · simp
  · intro i h1 h2; simp

/-- `ŷ[j]`. -/
def yHatF (p : Params) (R : Bytes) (j : Nat) : Poly := ntt (samplePolyCBD p.η₁ (PRF p.η₁ R j.toUInt8))

/-- `u[i]` of Algorithm 14 (before compression). -/
def encUF (p : Params) (ρ R : Bytes) (i : Nat) : Poly :=
  polyAdd (nttInv (dot (Array.ofFn (n := p.k) fun j => sampleNTT ((ρ.push i.toUInt8).push j.val.toUInt8))
      (Array.ofFn (n := p.k) fun j => yHatF p R j.val)))
    (samplePolyCBD p.η₂ (PRF p.η₂ R (p.k + i).toUInt8))

/-- `v` of Algorithm 14 (before compression). -/
def encVF (p : Params) (tHat : Array Poly) (R : Bytes) (μ : Poly) : Poly :=
  polyAdd (polyAdd (nttInv (dot tHat (Array.ofFn (n := p.k) fun j => yHatF p R j.val)))
    (samplePolyCBD p.η₂ (PRF p.η₂ R (p.k + p.k).toUInt8))) μ

set_option maxRecDepth 20000 in
theorem kpkeEncrypt_cells (p : Params) (σ : State) (ekA mA rA : Arr) (be bm br : Nat) :
    kpkeEncrypt p (bytesOf σ ekA be (384 * p.k + 32)) (bytesOf σ mA bm 32) (bytesOf σ rA br 32) =
      encodeVec p.du (Array.ofFn (n := p.k) fun i =>
        (encUF p (bytesOf σ ekA (be + 384 * p.k) 32) (bytesOf σ rA br 32) i.val).map (compress p.du)) ++
      byteEncode p.dv ((encVF p (Array.ofFn (n := p.k) fun j =>
          byteDecode 12 (bytesOf σ ekA (be + 384 * j.val) 384)) (bytesOf σ rA br 32)
        ((byteDecode 1 (bytesOf σ mA bm 32)).map (decompress 1))).map (compress p.dv)) := by
  rw [kpkeEncrypt_eq]
  unfold kpkeEncF
  simp only []
  rw [bytesOf_extract _ _ _ _ _ _ (Nat.zero_le _) (by omega),
    bytesOf_extract _ _ _ _ _ _ (by omega) (Nat.le_refl _)]
  rw [decodeVec_bytesOf _ _ _ _ _ _ (by omega), Array.map_ofFn, matTVec_genMatrix, Array.map_ofFn,
    zipWith_ofFn, Array.map_ofFn]
  rw [Nat.add_zero, Nat.add_sub_cancel_left]
  simp only [show (32 * 12 : Nat) = 384 from rfl, Nat.add_zero]
  rfl

end KemImpl.Correct.KPKE
