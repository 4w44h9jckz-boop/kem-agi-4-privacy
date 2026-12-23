import Fips203x.Ntt
import KemImpl.Correct.Codec

/-!
# Encoding, decoding, compression and SamplePolyCBD

Our ByteEncode, ByteDecode, Compress, Decompress and SamplePolyCBD are the note's. The note computes
Compress and Decompress with rationals and rounds with `floor`; we compute them with a quotient of
naturals. ByteEncode is the note's on arrays whose entries are below the modulus.
-/

namespace Fips203x
open Standards Standards.Fips203
open KemSpec.MLKEM (byteEncode byteDecode compress decompress samplePolyCBD bytesToBits encodeVec decodeVec)
open KemImpl.Correct.Codec (bitsVal testBit_bitsVal byteEncode_spec byteDecode_spec bytesToBits_spec
  samplePolyCBD_spec)

/-! ## Rounding -/

theorem floor_div (N M : Nat) (hM : 0 < M) : ((N : Rat) / (M : Rat)).floor = ((N / M : Nat) : Int) := by
  have hM' : (0 : Rat) < (M : Rat) := Rat.natCast_pos.2 hM
  have h1 : ((N / M : Nat) : Int) ≤ ((N : Rat) / (M : Rat)).floor := by
    rw [Rat.le_floor_iff, Rat.intCast_natCast]
    apply Classical.byContradiction
    intro h
    rw [Rat.not_le, Rat.div_lt_iff hM', ← Rat.natCast_mul, Rat.natCast_lt_natCast] at h
    have := Nat.div_mul_le_self N M
    omega
  have h2 : ((N : Rat) / (M : Rat)).floor < ((N / M + 1 : Nat) : Int) := by
    rw [Rat.floor_lt_iff, Rat.intCast_natCast, Rat.div_lt_iff hM', ← Rat.natCast_mul, Rat.natCast_lt_natCast,
      Nat.mul_comm]
    exact Nat.lt_mul_div_succ N hM
  omega

theorem compress_eq (d x : Nat) (hx : x < q) :
    Compress d (Fin.ofNat q x) = Fin.ofNat (2 ^ d) (compress d x) := by
  have e : (2 : Rat) ^ d / ((q : Nat) : Rat) * ((x : Nat) : Rat) + 1 / 2 =
      (((2 ^ (d + 1) * x + q : Nat) : Rat) / ((2 * q : Nat) : Rat)) := by
    simp only [q]; grind
  unfold Compress round
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hx]
  rw [e, floor_div _ _ (by decide)]
  ext
  simp only [val_mod, Fin.val_ofNat, compress, KemSpec.MLKEM.q]
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_mod]

theorem decompress_eq (d y : Nat) (hy : y < 2 ^ d) :
    Decompress d (Fin.ofNat (2 ^ d) y) = Fin.ofNat q (decompress d y) := by
  have e : ((q : Nat) : Rat) / (2 : Rat) ^ d * ((y : Nat) : Rat) + 1 / 2 =
      (((2 * q * y + 2 ^ d : Nat) : Rat) / ((2 ^ (d + 1) : Nat) : Rat)) := by
    have h : (0 : Rat) < 2 ^ d := Rat.pow_pos (by decide)
    simp only [q]; grind
  unfold Decompress round
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hy]
  rw [e, floor_div _ _ (Nat.two_pow_pos _)]
  ext
  simp only [val_mod, Fin.val_ofNat, decompress, KemSpec.MLKEM.q]
  rw [← Int.natCast_emod, Int.toNat_natCast]

/-! ## Bits -/

theorem getElem_BytesToBits_bv (b : ByteArray) {l : Nat} (h : b.size = l) (t : Nat) (ht : t < 8 * l) :
    (BytesToBits (bv b h))[t] = (b[t / 8]!).toNat.testBit (t % 8) := by
  rw [getElem_BytesToBits, getElem_bv, getElem_toBitVec _ _ (Nat.mod_lt _ (by decide))]

theorem getElem!_bytesToBits (b : ByteArray) (t : Nat) (ht : t < 8 * b.size) :
    (bytesToBits b)[t]! = (b[t / 8]!).toNat.testBit (t % 8) := (bytesToBits_spec b).2 t ht

/-! ## ByteDecode and ByteEncode -/

theorem modulus_pos (d m : Nat) [h : Modulus d m] : 0 < d := by
  rcases h.valid with ⟨h1, -, -⟩ | ⟨h1, -⟩ <;> omega

section
variable {d m : Nat} [Modulus d m] [NeZero m]

theorem bitsVal_eq_segment (B : ByteArray) (hB : B.size = 32 * d) (i : Nat) (hi : i < 256) :
    bitsVal (fun k => (bytesToBits B)[k]!) (i * d) d = segment d (bv B hB) ⟨i, hi⟩ := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bitsVal, segment, testBit_sum]
  by_cases hj : j < d
  · rw [dite_eq_left_of_eq_true (eq_true hj), decide_eq_true hj, Bool.true_and, getElem!_bytesToBits _ _ (by rw [hB]; exact index_lt hi hj),
      getElem_BytesToBits_bv]
  · rw [dite_eq_right_of_eq_false (eq_false hj), decide_eq_false hj, Bool.false_and]

theorem pm_byteDecode (hm : m = if d < 12 then 2 ^ d else q) (B : ByteArray) (hB : B.size = 32 * d) :
    pm m (byteDecode d B) = ByteDecode d (bv B hB) := by
  ext i hi : 1
  apply Fin.ext
  rw [getElem_pm, val_ByteDecode, Fin.val_ofNat, (byteDecode_spec d B).2 i hi, bitsVal_eq_segment B hB i hi,
    show (if d < 12 then 2 ^ d else KemSpec.MLKEM.q) = m by rw [hm]; rfl, Nat.mod_mod]

omit [NeZero m] in
theorem getElem_BytesToBits_ByteEncode (F : Vector (Z m) 256) (t : Nat) (ht : t < 8 * (32 * d)) :
    (BytesToBits (ByteEncode d F))[t] = (F[t / d]'(by
      have := (modulus_pos d m); exact Nat.div_lt_of_lt_mul (by omega))).val.testBit (t % d) := by
  have hd := (modulus_pos d m)
  have hi : t / d < 256 := Nat.div_lt_of_lt_mul (by omega)
  have := getElem_ByteEncode F (t / d) (t % d) hi (Nat.mod_lt _ hd)
  simpa only [Nat.div_add_mod'] using this

/-- ByteEncode is the note's on an array whose entries are below the modulus. -/
theorem bv_byteEncode (F : Array Nat) (hF : ∀ i < 256, F[i]! < m) (h : (byteEncode d F).size = 32 * d) :
    bv (byteEncode d F) h = ByteEncode d (pm m F) := by
  have hd := (modulus_pos d m)
  ext J hJ : 1
  rw [getElem_bv]
  apply byte_ext
  intro i hi
  rw [(byteEncode_spec d F).2 J hJ i, decide_eq_true hi, Bool.true_and]
  have e : (ByteEncode d (pm m F))[J][i] = (BytesToBits (ByteEncode d (pm m F)))[8 * J + i]'(by omega) := by
    rw [getElem_BytesToBits]
    simp only [show (8 * J + i) / 8 = J by omega, show (8 * J + i) % 8 = i by omega]
  have hx : (8 * J + i) / d < 256 := Nat.div_lt_of_lt_mul (by omega)
  rw [e, getElem_BytesToBits_ByteEncode, getElem_pm, Fin.val_ofNat, Nat.mod_eq_of_lt (hF _ hx)]

end

theorem modulus_d (d : Nat) (hd : 1 ≤ d ∧ d < 12) : Modulus d (2 ^ d) := ⟨Or.inl ⟨hd.1, hd.2, rfl⟩⟩

/-! ## Compress and Decompress on arrays -/

theorem pm_map_compress (d : Nat) (f : Array Nat) (hf : Canon f) :
    pm (2 ^ d) (f.map (compress d)) = (pq f).map (Compress d) := by
  ext i hi : 1
  rw [getElem_pm, Vector.getElem_map, getElem_pm, getElem!_map _ _ _ (by rw [hf.1]; exact hi),
    compress_eq _ _ (hf.2 i hi)]

theorem pq_map_decompress (d : Nat) (f : Array Nat) (hs : f.size = 256) (hf : ∀ i < 256, f[i]! < 2 ^ d) :
    pq (f.map (decompress d)) = (pm (2 ^ d) f).map (Decompress d) := by
  ext i hi : 1
  rw [getElem_pm, Vector.getElem_map, getElem_pm, getElem!_map _ _ _ (by rw [hs]; exact hi),
    decompress_eq _ _ (hf i hi)]

theorem compress_lt (d x : Nat) : compress d x < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)

theorem decompress_lt (d y : Nat) (hd : d ≤ 11) (hy : y < 2 ^ d) : decompress d y < KemSpec.MLKEM.q := by
  unfold decompress
  have h1 : 2 ^ d ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hd
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.pow_succ]
  simp only [KemSpec.MLKEM.q]
  generalize 2 ^ d = P at *
  omega

/-! ## SamplePolyCBD -/

theorem finRange_map' {α : Type} (n : Nat) (F : Fin n → α) (G : Nat → α) (h : ∀ j : Fin n, F j = G j.val) :
    (List.finRange n).map F = (List.range n).map G := by
  rw [show F = fun j => G j.val from funext h, finRange_map]

theorem sum_le (n : Nat) (F : Fin n → Nat) (hF : ∀ j, F j ≤ 1) : sum n F ≤ n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum_succ]
    have := ih (fun j => F j.succ) (fun j => hF _)
    have := hF 0
    omega

theorem pq_samplePolyCBD (η : Nat) (hη : η ≤ 3) (B : ByteArray) (hB : B.size = 64 * η) :
    pq (samplePolyCBD η B) = SamplePolyCBD η (bv B hB) := by
  ext i hi : 1
  obtain ⟨-, h2⟩ := samplePolyCBD_spec η B
  rw [getElem_pm, h2 i hi]
  unfold SamplePolyCBD
  simp only [Vector.getElem_ofFn]
  have hi2 : 2 * i * η + η + η ≤ 8 * (64 * η) := by
    have := Nat.mul_le_mul_right η (show 2 * i ≤ 510 by omega); omega
  have hb : ∀ t (ht : t < 8 * (64 * η)), (if (bytesToBits B)[t]! = true then 1 else 0) =
      ((BytesToBits (bv B hB))[t]'ht).toNat := by
    intro t ht
    rw [getElem!_bytesToBits _ _ (by rw [hB]; exact ht), getElem_BytesToBits_bv]
    cases (B[t / 8]!).toNat.testBit (t % 8) <;> rfl
  have ex : ((List.range η).map fun j => if (bytesToBits B)[2 * i * η + j]! = true then 1 else 0).sum =
      sum η fun j => ((BytesToBits (bv B hB))[2 * i * η + j.val]'(by omega)).toNat := by
    unfold sum
    rw [finRange_map' η _ (fun j => if (bytesToBits B)[2 * i * η + j]! = true then 1 else 0)
      (fun j => (hb (2 * i * η + j.val) (by omega)).symm)]
  have ey : ((List.range η).map fun j => if (bytesToBits B)[2 * i * η + η + j]! = true then 1 else 0).sum =
      sum η fun j => ((BytesToBits (bv B hB))[2 * i * η + η + j.val]'(by omega)).toNat := by
    unfold sum
    rw [finRange_map' η _ (fun j => if (bytesToBits B)[2 * i * η + η + j]! = true then 1 else 0)
      (fun j => (hb (2 * i * η + η + j.val) (by omega)).symm)]
  rw [ex, ey]
  have hy := sum_le η (fun j => ((BytesToBits (bv B hB))[2 * i * η + η + j.val]'(by omega)).toNat)
    (fun j => Bool.toNat_le _)
  generalize (sum η fun j => ((BytesToBits (bv B hB))[2 * i * η + j.val]'(by omega)).toNat) = x at *
  generalize (sum η fun j => ((BytesToBits (bv B hB))[2 * i * η + η + j.val]'(by omega)).toNat) = y at *
  apply Fin.ext
  rw [Fin.val_ofNat, val_mod]
  simp only [KemSpec.MLKEM.q, q]
  omega

/-! ## Vectors of polynomials -/

/-- A vector of `k` of our polynomials as the note's, modulo `m`. -/
def pvm (m : Nat) [NeZero m] (k : Nat) (u : Array (Array Nat)) : Vector (Vector (Z m) 256) k :=
  .ofFn fun j => pm m u[j.val]!

theorem pv_eq (k : Nat) (u : Array (Array Nat)) : pv k u = pvm q k u := rfl

theorem bl_foldl_append (g : Array Nat → ByteArray) (L : List (Array Nat)) (acc : ByteArray) :
    bl (L.foldl (fun acc f => acc ++ g f) acc) = bl acc ++ (L.map fun f => bl (g f)).flatten := by
  induction L generalizing acc with
  | nil => simp
  | cons a L ih => rw [List.foldl_cons, ih, bl_append, List.map_cons, List.flatten_cons, List.append_assoc]

theorem bl_encodeVec (d : Nat) (v : Array (Array Nat)) :
    bl (encodeVec d v) = (v.toList.map fun f => bl (byteEncode d f)).flatten := by
  unfold encodeVec
  rw [← Array.foldl_toList, bl_foldl_append]
  simp [bl]

theorem toList_ByteEncode_vec {d m k : Nat} [Modulus d m] (F : Vector (Vector (Z m) 256) k) :
    (ByteEncode.vec d F).toList = (F.toList.map fun G => (ByteEncode d G).toList).flatten := by
  unfold ByteEncode.vec Vector.flatMap
  rw [Vector.toList_cast]
  simp only [Vector.toList_mk, Array.toList_flatMap, List.flatMap_def]
  rfl

theorem bv_encodeVec {d m : Nat} [Modulus d m] [NeZero m] (k : Nat) (v : Array (Array Nat)) (hk : v.size = k)
    (hv : ∀ j < k, ∀ i < 256, v[j]![i]! < m) (h : (encodeVec d v).size = 32 * d * k) :
    bv (encodeVec d v) h = ByteEncode.vec d (pvm m k v) := by
  apply bv_eq_of_bl
  rw [bl_encodeVec, toList_ByteEncode_vec]
  congr 1
  apply List.ext_getElem (by simp [hk])
  intro j h1 h2
  simp only [List.getElem_map, Array.getElem_toList, pvm, Vector.toList_ofFn, List.getElem_ofFn]
  have hj : j < k := by simpa [hk] using h1
  rw [← toList_bv _ (byteEncode_spec d _).1, bv_byteEncode _ (fun i hi => by
    have := hv j hj i hi; rwa [getElem!_pos v j (by omega)] at this), getElem!_pos v j (by omega)]

theorem pvm_decodeVec {d m : Nat} [Modulus d m] [NeZero m] (hm : m = if d < 12 then 2 ^ d else q) (k : Nat)
    (B : ByteArray) (hB : B.size = 32 * d * k) :
    pvm m k (decodeVec d k B) = ByteDecode.vec d (bv B hB) := by
  ext1 j hj
  simp only [pvm, ByteDecode.vec, Vector.getElem_ofFn, decodeVec]
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_ofFn]
  have hs : (B.extract (32 * d * j) (32 * d * (j + 1))).size = 32 * d := by
    rw [ByteArray.size_extract, hB, Nat.min_eq_left (Nat.mul_le_mul_left _ hj), Nat.mul_succ,
      Nat.add_sub_cancel_left]
  rw [pm_byteDecode hm _ hs, bv_extract B hB _ _ ⟨(Nat.mul_succ _ _).symm, Nat.mul_le_mul_left _ hj⟩]

theorem pvm_map_compress (d k : Nat) (u : Array (Array Nat)) (hk : u.size = k) (hu : ∀ j < k, Canon u[j]!) :
    pvm (2 ^ d) k (u.map fun f => f.map (compress d)) = (pv k u).map (·.map (Compress d)) := by
  ext1 j hj
  simp only [pvm, pv, Vector.getElem_ofFn, Vector.getElem_map]
  rw [getElem!_pos _ j (by simpa [hk] using hj), Array.getElem_map, ← getElem!_pos u j (by omega),
    pm_map_compress _ _ (hu j hj)]

theorem pv_map_decompress (d k : Nat) (u : Array (Array Nat)) (hk : u.size = k)
    (hu : ∀ j < k, u[j]!.size = 256 ∧ ∀ i < 256, u[j]![i]! < 2 ^ d) :
    pv k (u.map fun f => f.map (decompress d)) = (pvm (2 ^ d) k u).map (·.map (Decompress d)) := by
  ext1 j hj
  simp only [pvm, pv, Vector.getElem_ofFn, Vector.getElem_map]
  rw [getElem!_pos _ j (by simpa [hk] using hj), Array.getElem_map, ← getElem!_pos u j (by omega),
    pq_map_decompress _ _ (hu j hj).1 (hu j hj).2]

end Fips203x
