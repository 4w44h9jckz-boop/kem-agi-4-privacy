import Standards.Fips203.Lemmas
import KemSpec.MLKEM

/-!
# Bytes, bits and indices on both sides

`KemSpec` holds bytes in a `ByteArray`; note 000014 in a `List` or a `Vector` of 8-bit vectors.
`bl b` is `b` as the note's list and `bv b h` as its vector of length `n`, given `h : b.size = n`.
-/

namespace Fips203x

/-- Our bytes as the note's list of bytes. -/
def bl (b : ByteArray) : Standards.Bytes := b.data.toList.map UInt8.toBitVec

/-- Our bytes as the note's vector of `n` bytes. -/
def bv (b : ByteArray) {n : Nat} (h : b.size = n) : Vector Standards.Byte n :=
  ⟨b.data.map UInt8.toBitVec, by rw [Array.size_map]; exact h⟩

theorem ite_yes {c : Prop} [Decidable c] (h : c) {α : Sort _} {t e : α} : (if c then t else e) = t :=
  ite_eq_left_iff.mpr (fun h' => absurd h h')

theorem ite_no {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} {t e : α} : (if c then t else e) = e :=
  ite_eq_right_iff.mpr (fun h' => absurd h' h)

theorem bsize (b : ByteArray) : b.size = b.data.size := rfl

theorem bget (b : ByteArray) (i : Nat) : b[i]! = b.data[i]! := by
  by_cases h : i < b.size
  · rw [getElem!_pos b i h, getElem!_pos b.data i h]; rfl
  · rw [getElem!_neg b i h, getElem!_neg b.data i h]

@[simp] theorem length_bl (b : ByteArray) : (bl b).length = b.size := by
  simp [bl]

theorem getElem_bl (b : ByteArray) (i : Nat) (h : i < (bl b).length) :
    (bl b)[i] = (b[i]!).toBitVec := by
  have h' : i < b.data.size := by simpa using h
  simp only [bl, List.getElem_map, Array.getElem_toList, bget, getElem!_pos b.data i h']

@[simp] theorem toList_bv (b : ByteArray) {n : Nat} (h : b.size = n) : (bv b h).toList = bl b := by
  simp [bv, bl]

theorem getElem_bv (b : ByteArray) {n : Nat} (h : b.size = n) (i : Nat) (hi : i < n) :
    (bv b h)[i] = (b[i]!).toBitVec := by
  have h' : i < b.data.size := by rw [← bsize, h]; exact hi
  simp only [bv, Vector.getElem_mk, Array.getElem_map, bget, getElem!_pos b.data i h']

theorem bl_append (a b : ByteArray) : bl (a ++ b) = bl a ++ bl b := by
  simp [bl, ByteArray.data_append]

theorem bl_push (b : ByteArray) (x : UInt8) : bl (b.push x) = bl b ++ [x.toBitVec] := by
  simp [bl, ByteArray.data_push]

theorem bl_extract (b : ByteArray) (i j : Nat) : bl (b.extract i j) = ((bl b).drop i).take (j - i) := by
  simp [bl, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.map_take,
    List.map_drop]

theorem bv_eq_of_bl {n : Nat} (b : ByteArray) (h : b.size = n) (v : Vector Standards.Byte n)
    (e : bl b = v.toList) : bv b h = v := by
  apply Vector.toList_inj.mp; rw [toList_bv]; exact e

/-- A byte equals an 8-bit vector when their bits do. -/
theorem byte_ext {u : UInt8} {x : Standards.Byte} (h : ∀ j (hj : j < 8), u.toNat.testBit j = x[j]) :
    u.toBitVec = x := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [← h j hj, BitVec.getElem_eq_testBit_toNat]
  rfl

theorem getElem_toBitVec (u : UInt8) (j : Nat) (hj : j < 8) : u.toBitVec[j] = u.toNat.testBit j := by
  rw [BitVec.getElem_eq_testBit_toNat]; rfl

end Fips203x
