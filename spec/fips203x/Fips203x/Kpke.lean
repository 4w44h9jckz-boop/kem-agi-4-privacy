import Fips203x.Codec
import KemImpl.Correct.KpkeSpec

/-!
# K-PKE

Our K-PKE.KeyGen, Encrypt and Decrypt (Algorithms 13 to 15) are the note's, for any parameter set of
the note and our `Params` with the same five numbers. KeyGen and Encrypt return the note's `some` when
every entry of the matrix finishes within some number of SHAKE128 blocks.
-/

namespace Fips203x
open Standards Standards.Fips203
open KemSpec.MLKEM (Params kpkeKeyGen kpkeEncrypt kpkeDecrypt genMatrix samplePolyCBD ntt nttInv
  polyAdd polySub matVec matTVec encodeVec decodeVec byteEncode byteDecode compress decompress MatrixWithin)
open KemImpl.Correct.KPKE (kpkeKeyGen_eq kpkeKeyGenRS kgVecs kpkeEncrypt_eq kpkeEncF)

/-- Our parameters with the five numbers of the note's parameter set. -/
def params (P : ParameterSet) (name : String) : Params := ⟨name, P.k, P.η₁, P.η₂, P.du, P.dv⟩

/-! ## Sizes -/

theorem size_byteEncode (d : Nat) (F : Array Nat) : (byteEncode d F).size = 32 * d :=
  (KemImpl.Correct.Codec.byteEncode_spec d F).1

theorem size_encodeVec (d : Nat) (v : Array (Array Nat)) : (encodeVec d v).size = 32 * d * v.size := by
  rw [← length_bl, bl_encodeVec, ← Array.length_toList]
  generalize v.toList = L
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih, length_bl,
      size_byteEncode, List.length_cons]; rw [Nat.mul_succ]; omega

theorem size_sha3_512 (c : ByteArray) : (KemSpec.Keccak.sha3_512 c).size = 64 :=
  size_sponge 72 rate72 _ _ _

theorem size_G1 (c : ByteArray) : (KemSpec.MLKEM.G c).1.size = 32 := by
  simp [KemSpec.MLKEM.G, ByteArray.size_extract, size_sha3_512]

theorem size_G2 (c : ByteArray) : (KemSpec.MLKEM.G c).2.size = 32 := by
  simp [KemSpec.MLKEM.G, ByteArray.size_extract, size_sha3_512]

theorem size_H (c : ByteArray) : (KemSpec.MLKEM.H c).size = 32 := size_sponge 136 rate136 _ _ _

theorem size_J (c : ByteArray) : (KemSpec.MLKEM.J c).size = 32 := size_sponge 136 rate136 _ _ _

theorem size_PRF (η : Nat) (s : ByteArray) (b : UInt8) : (KemSpec.MLKEM.PRF η s b).size = 64 * η :=
  size_sponge 136 rate136 _ _ _

/-! ## Canonical polynomials -/

theorem canon_polyAdd (f g : Array Nat) : Canon (polyAdd f g) :=
  ⟨KemImpl.Correct.PolyProof.size_polyAdd f g, fun c hc => by
    rw [KemImpl.Correct.PolyProof.polyAdd_get _ _ _ hc]; exact Nat.mod_lt _ (by decide)⟩

theorem canon_polySub (f g : Array Nat) : Canon (polySub f g) :=
  ⟨KemImpl.Correct.PolyProof.size_polySub f g, fun c hc => by
    rw [KemImpl.Correct.PolyProof.polySub_get _ _ _ hc]; exact Nat.mod_lt _ (by decide)⟩

theorem canon_dot (u v : Array (Array Nat)) : Canon (KemSpec.MLKEM.dot u v) :=
  ⟨KemImpl.Correct.PolyProof.dot_size u v, fun c hc => KemImpl.Correct.PolyProof.dot_lt u v c hc⟩

theorem canon_layerF (len i0 : Nat) (hl : Len len) (g : Array Nat) (hs : g.size = 256) :
    Canon (KemImpl.Correct.PolyProof.layerF len i0 g) := by
  obtain ⟨hl0, hd, -⟩ := len_facts len hl
  refine ⟨by rw [size_layerF _ _ hl0, hs], fun c hc => ?_⟩
  rw [layerF_eq _ _ hl0, getElem_layerG _ _ _ _ _ hl0 hd hs hc]
  split <;> exact Nat.mod_lt _ (by decide)

theorem canon_ntt (f : Array Nat) (hs : f.size = 256) : Canon (ntt f) := by
  rw [KemImpl.Correct.PolyProof.ntt_eq_layers, KemImpl.Correct.PolyProof.nttL7]
  exact canon_layerF 2 64 (by unfold Len; omega) _ (by simp (disch := decide) only [size_layerF, hs])

theorem size_samplePolyCBD (η : Nat) (B : ByteArray) : (samplePolyCBD η B).size = 256 :=
  (KemImpl.Correct.Codec.samplePolyCBD_spec η B).1

theorem size_byteDecode (d : Nat) (B : ByteArray) : (byteDecode d B).size = 256 :=
  (KemImpl.Correct.Codec.byteDecode_spec d B).1

theorem bv_inj (a b : ByteArray) {n : Nat} (ha : a.size = n) (hb : b.size = n) : bv a ha = bv b hb ↔ a = b := by
  constructor
  · intro h
    have h1 : bl a = bl b := by rw [← toList_bv a ha, ← toList_bv b hb, h]
    have h2 : a.data.toList = b.data.toList := by
      apply List.ext_getElem (by simp [ha, hb])
      intro i h3 h4
      have := congrArg (fun L => L[i]?) h1
      simp only [bl, List.getElem?_map, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4,
        Option.map_some, Option.some.injEq] at this
      exact UInt8.toBitVec_inj.mp this
    cases a; cases b; simp_all
  · rintro rfl; rfl

theorem bv_append (a b : ByteArray) {m n : Nat} (ha : a.size = m) (hb : b.size = n) (h : (a ++ b).size = m + n) :
    bv (a ++ b) h = bv a ha ++ bv b hb := by
  apply bv_eq_of_bl; rw [bl_append, Vector.toList_append, toList_bv, toList_bv]

theorem bl_toUInt8 (n : Nat) : [n.toUInt8.toBitVec] = [BitVec.ofNat 8 n] := by rw [toBitVec_toUInt8]

theorem G_bv (c : ByteArray) :
    Fips203.G (bl c) = (bv (KemSpec.MLKEM.G c).1 (size_G1 c), bv (KemSpec.MLKEM.G c).2 (size_G2 c)) :=
  (G_eq c _ _).symm

theorem noise_eq (η : Nat) (hη : η ≤ 3) (σ : ByteArray) (hσ : σ.size = 32) (N : Nat) :
    noise η (bv σ hσ) N = pq (samplePolyCBD η (KemSpec.MLKEM.PRF η σ N.toUInt8)) := by
  unfold noise
  rw [pq_samplePolyCBD η hη _ (size_PRF _ _ _), PRF_eq η σ hσ _ (size_PRF _ _ _), toBitVec_toUInt8]

theorem getElem!_zipWith (f : Array Nat → Array Nat → Array Nat) (a b : Array (Array Nat)) (i : Nat)
    (ha : i < a.size) (hb : i < b.size) : (Array.zipWith f a b)[i]! = f a[i]! b[i]! := by
  rw [getElem!_pos _ i (by simpa using Nat.lt_min.mpr ⟨ha, hb⟩), Array.getElem_zipWith, getElem!_pos a i ha,
    getElem!_pos b i hb]

theorem getElem!_ofFn {α : Type} [Inhabited α] (n : Nat) (F : Fin n → α) (i : Nat) (hi : i < n) :
    (Array.ofFn F)[i]! = F ⟨i, hi⟩ := by
  rw [getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]

theorem getElem!_amap {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (a : Array α) (i : Nat)
    (hi : i < a.size) : (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, getElem!_pos a i hi]

/-- `ŝ`, `ê` and `ŷ`: the NTT of the noise polynomials with counters `N0 + i`. -/
def noiseArr (η : Nat) (σ : ByteArray) (N0 k : Nat) : Array (Array Nat) :=
  (Array.ofFn (n := k) fun j => samplePolyCBD η (KemSpec.MLKEM.PRF η σ (N0 + j.val).toUInt8))

theorem canon_ntt_noise (η : Nat) (σ : ByteArray) (N0 k : Nat) :
    ∀ j < k, Canon ((noiseArr η σ N0 k).map ntt)[j]! := by
  intro j hj
  rw [getElem!_amap _ _ _ (by simp [noiseArr, hj]), noiseArr, getElem!_ofFn _ _ _ hj]
  exact canon_ntt _ (size_samplePolyCBD _ _)

theorem pv_ntt_noise (η : Nat) (hη : η ≤ 3) (σ : ByteArray) (hσ : σ.size = 32) (N0 k : Nat) :
    pv k ((noiseArr η σ N0 k).map ntt) = Vector.ofFn fun i => NTT (noise η (bv σ hσ) (N0 + i.val)) := by
  ext1 i hi
  simp only [pv, Vector.getElem_ofFn]
  rw [getElem!_amap _ _ _ (by simp [noiseArr, hi]), noiseArr, getElem!_ofFn _ _ _ hi,
    pq_ntt _ (size_samplePolyCBD _ _), noise_eq η hη σ hσ]

theorem pv_noise (η : Nat) (hη : η ≤ 3) (σ : ByteArray) (hσ : σ.size = 32) (N0 k : Nat) :
    pv k (noiseArr η σ N0 k) = Vector.ofFn fun i => noise η (bv σ hσ) (N0 + i.val) := by
  ext1 i hi
  simp only [pv, Vector.getElem_ofFn]
  rw [noiseArr, getElem!_ofFn _ _ _ hi, noise_eq η hη σ hσ]

theorem pv_matVec (A : Array (Array (Array Nat))) (u : Array (Array Nat)) (kk : Nat) (hA : A.size = kk)
    (hA' : ∀ i < kk, A[i]!.size = kk) :
    pv kk (matVec A u) = mulVec (pmat kk A) (pv kk u) := by
  ext1 i hi
  simp only [pv, Vector.getElem_ofFn, mulVec]
  rw [show matVec A u = A.map fun row => KemSpec.MLKEM.dot row u from rfl, getElem!_amap _ _ _ (by omega),
    pq_dot _ _ kk (hA' i hi)]
  unfold Fips203.dot
  apply congrArg (sum kk)
  funext j
  simp only [pv, pmat, Fin.getElem_fin, Vector.getElem_ofFn]

theorem pv_matTVec (A : Array (Array (Array Nat))) (u : Array (Array Nat)) (kk : Nat) (hA : A.size = kk) :
    pv kk (matTVec A u) = transposeMulVec (pmat kk A) (pv kk u) := by
  ext1 i hi
  simp only [pv, Vector.getElem_ofFn, transposeMulVec]
  rw [show matTVec A u = Array.ofFn (n := A.size) fun i => KemSpec.MLKEM.dot (A.map fun row => row[i.val]!) u
    from rfl, getElem!_ofFn _ _ _ (by omega), pq_dot _ _ kk (by simp [hA])]
  unfold Fips203.dot
  apply congrArg (sum kk)
  funext j
  simp only [pv, pmat, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [getElem!_amap _ _ _ (by omega)]

theorem pv_zipWith_polyAdd (a b : Array (Array Nat)) (kk : Nat) (ha : a.size = kk) (hb : b.size = kk) :
    pv kk (Array.zipWith polyAdd a b) = pv kk a + pv kk b := by
  ext1 i hi
  simp only [pv, Vector.getElem_ofFn, Vector.getElem_add]
  rw [getElem!_zipWith _ _ _ _ (by omega) (by omega), pq_polyAdd]

theorem canon_zipWith_polyAdd (a b : Array (Array Nat)) (kk : Nat) (ha : a.size = kk) (hb : b.size = kk) :
    ∀ j < kk, Canon (Array.zipWith polyAdd a b)[j]! := by
  intro j hj
  rw [getElem!_zipWith _ _ _ _ (by omega) (by omega)]
  exact canon_polyAdd _ _

theorem size_genMatrix (kk : Nat) (ρ : ByteArray) :
    (genMatrix kk ρ).size = kk ∧ ∀ i < kk, (genMatrix kk ρ)[i]!.size = kk := by
  refine ⟨by simp [genMatrix], fun i hi => ?_⟩
  rw [genMatrix, getElem!_ofFn _ _ _ hi]; simp

theorem byteDecode_lt (d : Nat) (hd : d < 12) (B : ByteArray) (i : Nat) (hi : i < 256) :
    (byteDecode d B)[i]! < 2 ^ d := by
  rw [(KemImpl.Correct.Codec.byteDecode_spec d B).2 i hi, ite_yes hd]
  exact Nat.mod_lt _ (Nat.two_pow_pos d)

theorem size_matTVec (A : Array (Array (Array Nat))) (u : Array (Array Nat)) : (matTVec A u).size = A.size := by
  simp [KemSpec.MLKEM.matTVec]

theorem canon_matTVec (A : Array (Array (Array Nat))) (u : Array (Array Nat)) :
    ∀ j < A.size, Canon (matTVec A u)[j]! := by
  intro j hj
  rw [show matTVec A u = Array.ofFn (n := A.size) fun i => KemSpec.MLKEM.dot (A.map fun row => row[i.val]!) u
    from rfl, getElem!_ofFn _ _ _ hj]
  exact canon_dot _ _

theorem pv_map_nttInv (u : Array (Array Nat)) (kk : Nat) (hu : u.size = kk) (hc : ∀ j < kk, Canon u[j]!) :
    pv kk (u.map nttInv) = (pv kk u).map NTTinv := by
  ext1 j hj
  simp only [pv, Vector.getElem_ofFn, Vector.getElem_map]
  rw [getElem!_amap _ _ _ (by omega), (pq_nttInv _ (hc j hj)).1]

theorem pv_map_ntt (u : Array (Array Nat)) (kk : Nat) (hu : u.size = kk) (hc : ∀ j < kk, u[j]!.size = 256) :
    pv kk (u.map ntt) = (pv kk u).map NTT := by
  ext1 j hj
  simp only [pv, Vector.getElem_ofFn, Vector.getElem_map]
  rw [getElem!_amap _ _ _ (by omega), pq_ntt _ (hc j hj)]

theorem size_decodeVec (d kk : Nat) (B : ByteArray) : (decodeVec d kk B).size = kk := by
  simp [decodeVec]

theorem compress_map_lt (d : Nat) (f : Array Nat) (hs : f.size = 256) :
    ∀ i < 256, (f.map (compress d))[i]! < 2 ^ d := by
  intro i hi
  rw [getElem!_map _ _ _ (by omega)]
  exact compress_lt _ _

theorem compress_vec_lt (d kk : Nat) (u : Array (Array Nat)) (hu : u.size = kk) (hc : ∀ j < kk, Canon u[j]!) :
    ∀ j < kk, ∀ i < 256, (u.map fun f => f.map (compress d))[j]![i]! < 2 ^ d := by
  intro j hj
  rw [getElem!_amap _ _ _ (by omega)]
  exact compress_map_lt d _ (hc j hj).1

theorem pq_map_decompress_byteDecode (d : Nat) [Modulus d (2 ^ d)] (hd : d < 12) (B : ByteArray)
    (hB : B.size = 32 * d) :
    pq ((byteDecode d B).map (decompress d)) = (ByteDecode d (bv B hB)).map (Decompress d) := by
  rw [pq_map_decompress d _ (size_byteDecode d B) (byteDecode_lt d hd B), pm_byteDecode (by rw [ite_yes hd])]

theorem size_kpkeDecrypt (p : Params) (dk c : ByteArray) : (kpkeDecrypt p dk c).size = 32 :=
  size_byteEncode 1 _

/-! ## K-PKE.KeyGen -/

section
variable [P : ParameterSet]

theorem range_facts : (k = 2 ∨ k = 3 ∨ k = 4) ∧ (η₁ = 2 ∨ η₁ = 3) ∧ (η₂ = 2 ∨ η₂ = 3) ∧
    1 ≤ du ∧ du < 12 ∧ 1 ≤ dv ∧ dv < 12 := by
  have := P.range; simp at this; omega

theorem size_kgVecs (name : String) (ρ σ : ByteArray) :
    (kgVecs (params P name) ρ σ).1.size = k ∧ (kgVecs (params P name) ρ σ).2.size = k := by
  simp [kgVecs, KemSpec.MLKEM.matVec, genMatrix, params]

theorem params_k (name : String) : (params P name).k = k := rfl

theorem kgVecs_eq (name : String) (ρ σ : ByteArray) :
    kgVecs (params P name) ρ σ = (Array.zipWith polyAdd (matVec (genMatrix k ρ) ((noiseArr η₁ σ 0 k).map ntt))
      ((noiseArr η₁ σ k k).map ntt), (noiseArr η₁ σ 0 k).map ntt) := by
  simp only [kgVecs, noiseArr, params, Nat.zero_add]

theorem size_kpkeKeyGen (name : String) (d : ByteArray) :
    (kpkeKeyGen (params P name) d).1.size = 384 * k + 32 ∧ (kpkeKeyGen (params P name) d).2.size = 384 * k := by
  rw [kpkeKeyGen_eq]
  simp only [kpkeKeyGenRS, ByteArray.size_append, size_encodeVec, (size_kgVecs name _ _).1, (size_kgVecs name _ _).2,
    size_G1]
  exact ⟨trivial, trivial⟩

/-- Algorithm 13: when every entry of `Â` finishes within `nb` blocks, the note's K-PKE.KeyGen returns
our `kpkeKeyGen`. -/
theorem KeyGen_eq_some (name : String) (d : ByteArray) (hd : d.size = 32) (nb : Nat)
    (hw : MatrixWithin nb k (KemSpec.MLKEM.G (d.push k.toUInt8)).1) :
    K_PKE.KeyGen (bv d hd) = some (bv (kpkeKeyGen (params P name) d).1 (size_kpkeKeyGen name d).1,
      bv (kpkeKeyGen (params P name) d).2 (size_kpkeKeyGen name d).2) := by
  rw [KeyGen_eq]
  have hg : ((bv d hd).toList ++ [BitVec.ofNat 8 k]) = bl (d.push k.toUInt8) := by
    rw [bl_push, toList_bv, toBitVec_toUInt8]
  simp only [hg, G_bv]
  rw [expand_eq _ (size_G1 _) nb hw]
  simp only [Option.map_some, Option.some.injEq]
  have hη := (range_facts (P := P)).2.1
  obtain ⟨hA1, hA2⟩ := size_genMatrix k (KemSpec.MLKEM.G (d.push k.toUInt8)).1
  have e1 := pv_ntt_noise η₁ (by omega) _ (size_G2 (d.push k.toUInt8)) 0 k
  have e2 := pv_ntt_noise η₁ (by omega) _ (size_G2 (d.push k.toUInt8)) k k
  simp only [Nat.zero_add] at e1
  rw [← e1, ← e2, ← pv_matVec _ _ k hA1 hA2,
    ← pv_zipWith_polyAdd _ _ k (by simp [KemSpec.MLKEM.matVec, genMatrix]) (by simp [noiseArr])]
  have hkg := kgVecs_eq name (KemSpec.MLKEM.G (d.push k.toUInt8)).1 (KemSpec.MLKEM.G (d.push k.toUInt8)).2
  have hs1 := (size_kgVecs name (KemSpec.MLKEM.G (d.push k.toUInt8)).1 (KemSpec.MLKEM.G (d.push k.toUInt8)).2).1
  have hs2 := (size_kgVecs name (KemSpec.MLKEM.G (d.push k.toUInt8)).1 (KemSpec.MLKEM.G (d.push k.toUInt8)).2).2
  rw [hkg] at hs1 hs2
  simp only at hs1 hs2
  have hc1 := canon_zipWith_polyAdd (matVec (genMatrix k (KemSpec.MLKEM.G (d.push k.toUInt8)).1)
    ((noiseArr η₁ (KemSpec.MLKEM.G (d.push k.toUInt8)).2 0 k).map ntt))
    ((noiseArr η₁ (KemSpec.MLKEM.G (d.push k.toUInt8)).2 k k).map ntt) k
    (by simp [KemSpec.MLKEM.matVec, genMatrix]) (by simp [noiseArr])
  have hc2 := canon_ntt_noise η₁ (KemSpec.MLKEM.G (d.push k.toUInt8)).2 0 k
  rw [pv_eq, pv_eq, ← bv_encodeVec k _ hs1 (fun j hj i hi => (hc1 j hj).2 i hi) (by rw [size_encodeVec, hs1]),
    ← bv_encodeVec k _ hs2 (fun j hj i hi => (hc2 j hj).2 i hi) (by rw [size_encodeVec, hs2])]
  apply Prod.ext
  · apply Vector.toList_inj.mp
    rw [Vector.toList_append, toList_bv, toList_bv, toList_bv, kpkeKeyGen_eq, params_k]
    simp only [kpkeKeyGenRS]
    rw [hkg, bl_append]
  · apply Vector.toList_inj.mp
    rw [toList_bv, toList_bv, kpkeKeyGen_eq, params_k]
    simp only [kpkeKeyGenRS]
    rw [hkg]

/-! ## K-PKE.Encrypt and K-PKE.Decrypt -/

theorem size_kpkeEncrypt (name : String) (ek m r : ByteArray) :
    (kpkeEncrypt (params P name) ek m r).size = 32 * (du * k + dv) := by
  rw [kpkeEncrypt_eq]
  simp only [kpkeEncF, ByteArray.size_append, size_encodeVec, size_byteEncode, Array.size_map, Array.size_zipWith,
    size_matTVec, size_genMatrix, Array.size_ofFn, params, Nat.min_self]
  rw [Nat.mul_add, Nat.mul_assoc]

theorem encF_eq (name : String) (ek m r : ByteArray) :
    kpkeEncrypt (params P name) ek m r =
      encodeVec du ((((matTVec (genMatrix k (ek.extract (384 * k) (384 * k + 32))) ((noiseArr η₁ r 0 k).map ntt)).map
        nttInv).zipWith polyAdd (noiseArr η₂ r k k)).map fun f => f.map (compress du)) ++
      byteEncode dv ((polyAdd (polyAdd (nttInv (KemSpec.MLKEM.dot (decodeVec 12 k (ek.extract 0 (384 * k)))
        ((noiseArr η₁ r 0 k).map ntt))) (samplePolyCBD η₂ (KemSpec.MLKEM.PRF η₂ r (k + k).toUInt8)))
        ((byteDecode 1 m).map (decompress 1))).map (compress dv)) := by
  rw [kpkeEncrypt_eq]
  simp only [kpkeEncF, noiseArr, params, Nat.zero_add]

/-- Algorithm 14: when every entry of `Â` finishes within `nb` blocks, the note's K-PKE.Encrypt returns
our `kpkeEncrypt`. -/
theorem Encrypt_eq_some (name : String) (ek m r : ByteArray) (hek : ek.size = 384 * k + 32) (hm : m.size = 32)
    (hr : r.size = 32) (nb : Nat) (hw : MatrixWithin nb k (ek.extract (384 * k) (384 * k + 32))) :
    K_PKE.Encrypt (bv ek hek) (bv m hm) (bv r hr) =
      some (bv (kpkeEncrypt (params P name) ek m r) (size_kpkeEncrypt name ek m r)) := by
  have hρ : (ek.extract (384 * k) (384 * k + 32)).size = 32 := by simp [hek]
  rw [Encrypt_eq, ← bv_extract ek hek (384 * k) (384 * k + 32) ⟨rfl, Nat.le_refl _⟩ hρ, expand_eq _ hρ nb hw]
  simp only [Option.map_some, Option.some.injEq]
  apply Vector.toList_inj.mp
  rw [Vector.toList_cast, Vector.toList_append, toList_bv, encF_eq, bl_append]
  have hr' := range_facts (P := P)
  have hA := size_genMatrix k (ek.extract (384 * k) (384 * k + 32))
  have hyS : ((noiseArr η₁ r 0 k).map ntt).size = k := by simp [noiseArr]
  have he1 : (noiseArr η₂ r k k).size = k := by simp [noiseArr]
  have hT : (matTVec (genMatrix k (ek.extract (384 * k) (384 * k + 32))) ((noiseArr η₁ r 0 k).map ntt)).size = k := by
    rw [size_matTVec, hA.1]
  have hTc := canon_matTVec (genMatrix k (ek.extract (384 * k) (384 * k + 32))) ((noiseArr η₁ r 0 k).map ntt)
  rw [hA.1] at hTc
  have hU : ((matTVec (genMatrix k (ek.extract (384 * k) (384 * k + 32))) ((noiseArr η₁ r 0 k).map ntt)).map
      nttInv).size = k := by rw [Array.size_map, hT]
  have hUc := canon_zipWith_polyAdd _ _ k hU he1
  have hUs : (((matTVec (genMatrix k (ek.extract (384 * k) (384 * k + 32))) ((noiseArr η₁ r 0 k).map ntt)).map
      nttInv).zipWith polyAdd (noiseArr η₂ r k k)).size = k := by simp [hU, he1]
  have e1 := pv_ntt_noise η₁ (by omega) r hr 0 k
  simp only [Nat.zero_add] at e1
  have hB : (ek.extract 0 (384 * k)).size = 32 * 12 * k := by simp [hek]
  rw [← toList_bv _ (show (encodeVec du _).size = 32 * du * k by rw [size_encodeVec, Array.size_map, hUs]),
    bv_encodeVec k _ (by rw [Array.size_map, hUs]) (compress_vec_lt du k _ hUs hUc),
    pvm_map_compress du k _ hUs hUc, pv_zipWith_polyAdd _ _ k hU he1, pv_map_nttInv _ k hT hTc,
    pv_matTVec _ _ k hA.1, e1, pv_noise η₂ (by omega) r hr k k]
  rw [← toList_bv _ (size_byteEncode dv _), bv_byteEncode _ (compress_map_lt dv _ (canon_polyAdd _ _).1),
    pm_map_compress dv _ (canon_polyAdd _ _), pq_polyAdd, pq_polyAdd, (pq_nttInv _ (canon_dot _ _)).1,
    pq_dot _ _ k (size_decodeVec 12 k _), e1, pv_eq, pvm_decodeVec (by rfl) k _ hB,
    bv_extract ek hek 0 (384 * k) ⟨by omega, by omega⟩ hB, ← noise_eq η₂ (by omega) r hr, ← Nat.two_mul,
    pq_map_decompress_byteDecode 1 (by omega) m hm]

/-- Algorithm 14: when no bound covers every entry of `Â`, the note's K-PKE.Encrypt returns `none`. -/
theorem Encrypt_eq_none (ek m r : ByteArray) (hek : ek.size = 384 * k + 32) (hm : m.size = 32)
    (hr : r.size = 32) (h : ∀ nb, ¬ MatrixWithin nb k (ek.extract (384 * k) (384 * k + 32))) :
    K_PKE.Encrypt (bv ek hek) (bv m hm) (bv r hr) = none := by
  have hρ : (ek.extract (384 * k) (384 * k + 32)).size = 32 := by simp [hek]
  rw [Encrypt_eq, ← bv_extract ek hek (384 * k) (384 * k + 32) ⟨rfl, Nat.le_refl _⟩ hρ, expand_eq_none _ hρ h]
  rfl

/-- Algorithm 13: when no bound covers every entry of `Â`, the note's K-PKE.KeyGen returns `none`. -/
theorem KeyGen_eq_none (d : ByteArray) (hd : d.size = 32)
    (h : ∀ nb, ¬ MatrixWithin nb k (KemSpec.MLKEM.G (d.push k.toUInt8)).1) :
    K_PKE.KeyGen (bv d hd) = none := by
  rw [KeyGen_eq]
  have hg : ((bv d hd).toList ++ [BitVec.ofNat 8 k]) = bl (d.push k.toUInt8) := by
    rw [bl_push, toList_bv, toBitVec_toUInt8]
  simp only [hg, G_bv]
  rw [expand_eq_none _ (size_G1 _) h]
  rfl

/-- Algorithm 15: the note's K-PKE.Decrypt is our `kpkeDecrypt` on every input of the right lengths. -/
theorem Decrypt_eq (name : String) (dk c : ByteArray) (hdk : dk.size = 384 * k) (hc : c.size = 32 * (du * k + dv)) :
    K_PKE.Decrypt (bv dk hdk) (bv c hc) = bv (kpkeDecrypt (params P name) dk c) (size_kpkeDecrypt _ dk c) := by
  have hr' := range_facts (P := P)
  have hc1 : (c.extract 0 (32 * du * k)).size = 32 * du * k := by
    simp [hc]; rw [Nat.mul_add, Nat.mul_assoc]; omega
  have hc2 : (c.extract (32 * du * k) (32 * (du * k + dv))).size = 32 * dv := by
    simp [hc]; rw [Nat.mul_add, Nat.mul_assoc]; omega
  have hdk' : dk.size = 32 * 12 * k := by rw [hdk]
  have hU : (decodeVec du k (c.extract 0 (32 * du * k))).size = k := size_decodeVec _ _ _
  have hUd : ∀ j < k, (decodeVec du k (c.extract 0 (32 * du * k)))[j]!.size = 256 ∧
      ∀ i < 256, (decodeVec du k (c.extract 0 (32 * du * k)))[j]![i]! < 2 ^ du := by
    intro j hj
    rw [decodeVec, getElem!_ofFn _ _ _ hj]
    exact ⟨size_byteDecode _ _, byteDecode_lt du (by omega) _⟩
  have hU' : ((decodeVec du k (c.extract 0 (32 * du * k))).map fun (f : Array Nat) => f.map (decompress du)).size = k := by
    rw [Array.size_map, hU]
  have hUs : ∀ j < k, ((decodeVec du k (c.extract 0 (32 * du * k))).map fun (f : Array Nat) => f.map (decompress du))[j]!.size
      = 256 := by
    intro j hj
    rw [getElem!_amap _ _ _ (by omega), Array.size_map, (hUd j hj).1]
  have hN := pq_nttInv _ (canon_dot (decodeVec 12 k dk)
    (((decodeVec du k (c.extract 0 (32 * du * k))).map fun (f : Array Nat) => f.map (decompress du)).map ntt))
  symm; apply bv_eq_of_bl; symm
  unfold K_PKE.Decrypt kpkeDecrypt
  simp only [params]
  rw [← toList_bv _ (size_byteEncode 1 _), bv_byteEncode _ (compress_map_lt 1 _ (canon_polySub _ _).1),
    pm_map_compress 1 _ (canon_polySub _ _), pq_polySub _ _ hN.2.2, hN.1,
    pq_dot _ _ k (size_decodeVec 12 k _), pv_map_ntt _ k hU' hUs, pv_map_decompress du k _ hU hUd,
    pq_map_decompress_byteDecode dv (by omega) _ hc2, pv_eq, pvm_decodeVec (by rfl) k _ hdk',
    pvm_decodeVec (by rw [ite_yes (by omega)]) k _ hc1,
    bv_extract c hc 0 (32 * du * k) ⟨by omega, by rw [Nat.mul_add, Nat.mul_assoc]; omega⟩ hc1,
    bv_extract c hc (32 * du * k) (32 * (du * k + dv)) ⟨by rw [Nat.mul_add, Nat.mul_assoc], Nat.le_refl _⟩ hc2]

end

end Fips203x
