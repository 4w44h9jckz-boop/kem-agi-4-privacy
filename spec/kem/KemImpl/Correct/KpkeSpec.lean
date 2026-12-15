import KemImpl.Correct.KpkeCommon

/-!
# The K-PKE specification with its loops in closed form
-/

namespace KemImpl.Correct.KPKE
open KemSpec KemSpec.MLKEM

/-- Algorithm 14, K-PKE.Encrypt, with the sampling loops written as `Array.ofFn`. -/
def kpkeEncF (p : Params) (ekPKE m r : Bytes) : Bytes :=
  let tHat := decodeVec 12 p.k (ekPKE.extract 0 (384 * p.k))
  let A := genMatrix p.k (ekPKE.extract (384 * p.k) (384 * p.k + 32))
  let y := Array.ofFn (n := p.k) fun j => samplePolyCBD p.η₁ (PRF p.η₁ r j.val.toUInt8)
  let e₁ := Array.ofFn (n := p.k) fun j => samplePolyCBD p.η₂ (PRF p.η₂ r (p.k + j.val).toUInt8)
  let e₂ := samplePolyCBD p.η₂ (PRF p.η₂ r (p.k + p.k).toUInt8)
  let yHat := y.map ntt
  let u := ((matTVec A yHat).map nttInv).zipWith polyAdd e₁
  let μ := (byteDecode 1 m).map (decompress 1)
  let v := polyAdd (polyAdd (nttInv (dot tHat yHat)) e₂) μ
  encodeVec p.du (u.map fun f => f.map (compress p.du)) ++ byteEncode p.dv (v.map (compress p.dv))

theorem kpkeEncrypt_eq (p : Params) (ek m r : Bytes) : kpkeEncrypt p ek m r = kpkeEncF p ek m r := by
  unfold kpkeEncrypt kpkeEncF
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, bind_pure_comp,
      map_pure, Id.run_pure, Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one]
  rw [foldl_push_counter (fun n => samplePolyCBD p.η₁ (PRF p.η₁ r n.toUInt8)) 0 0 #[]]
  rw [foldl_push_counter (fun n => samplePolyCBD p.η₂ (PRF p.η₂ r n.toUInt8)) 0 (0 + p.k) #[]]
  simp only [Array.empty_append, Nat.zero_add]

/-- The part of Algorithm 13, K-PKE.KeyGen, after `(ρ, σ) ← G(d ‖ k)`: `ByteEncode_12(t̂)` and
`ByteEncode_12(ŝ)`. -/
def kgVecs (p : Params) (ρ σ : Bytes) : Array Poly × Array Poly :=
  let A := genMatrix p.k ρ
  let s := Array.ofFn (n := p.k) fun j => samplePolyCBD p.η₁ (PRF p.η₁ σ j.val.toUInt8)
  let e := Array.ofFn (n := p.k) fun j => samplePolyCBD p.η₁ (PRF p.η₁ σ (p.k + j.val).toUInt8)
  let sHat := s.map ntt
  let eHat := e.map ntt
  ((matVec A sHat).zipWith polyAdd eHat, sHat)

/-- K-PKE.KeyGen from `ρ` and `σ`: `(ByteEncode_12(t̂) ‖ ρ, ByteEncode_12(ŝ))`. -/
def kpkeKeyGenRS (p : Params) (ρ σ : Bytes) : Bytes × Bytes :=
  (encodeVec 12 (kgVecs p ρ σ).1 ++ ρ, encodeVec 12 (kgVecs p ρ σ).2)

theorem kpkeKeyGen_eq (p : Params) (d : Bytes) :
    kpkeKeyGen p d = kpkeKeyGenRS p (G (d.push p.k.toUInt8)).1 (G (d.push p.k.toUInt8)).2 := by
  unfold kpkeKeyGen kpkeKeyGenRS kgVecs
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, bind_pure_comp,
      map_pure, Id.run_pure, Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one]
  rw [foldl_push_counter (fun n => samplePolyCBD p.η₁ (PRF p.η₁ (G (d.push p.k.toUInt8)).2 n.toUInt8)) 0 0 #[]]
  rw [foldl_push_counter (fun n => samplePolyCBD p.η₁ (PRF p.η₁ (G (d.push p.k.toUInt8)).2 n.toUInt8)) 0 (0 + p.k) #[]]
  simp only [Array.empty_append, Nat.zero_add]

end KemImpl.Correct.KPKE
