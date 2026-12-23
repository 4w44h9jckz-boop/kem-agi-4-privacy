import Fips203x.Sample
import KemImpl.Correct.PolyDot

/-!
# Arithmetic on polynomials

`pq a` reads our array of naturals as the note's array of integers modulo `q`, entry `i` being
`a[i] mod q`. Here our sum, difference, `MultiplyNTTs` and `dot` are the note's under `pq`.
-/

namespace Fips203x
open Standards Standards.Fips203
open KemSpec.MLKEM (polyAdd polySub multiplyNTTs zetaPow bitRev7)

section
variable {n : Nat} [NeZero n]

theorem ofNat_add (a b : Nat) : Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := by
  ext; simp [Fin.val_add, Nat.add_mod]

theorem ofNat_mul (a b : Nat) : Fin.ofNat n (a * b) = Fin.ofNat n a * Fin.ofNat n b := by
  ext; simp [Fin.val_mul, Nat.mul_mod]

theorem ofNat_mod (a : Nat) : Fin.ofNat n (a % n) = Fin.ofNat n a := by
  ext; simp

theorem ofNat_sub (a b : Nat) (h : b ≤ n) : Fin.ofNat n (a + n - b) = Fin.ofNat n a - Fin.ofNat n b := by
  ext
  simp only [Fin.val_ofNat, Fin.sub_def]
  by_cases hb : b = n
  · subst hb; simp
  · rw [Nat.mod_eq_of_lt (show b < n by omega), Nat.add_mod_mod, show a + n - b = n - b + a by omega]

theorem ofNat_val (x : Fin n) : Fin.ofNat n x.val = x := by ext; simp

theorem ofNat_eq_of_lt (a : Nat) (h : a < n) : Fin.ofNat n a = ⟨a, h⟩ := by ext; simp [Nat.mod_eq_of_lt h]

theorem ofNat_list_sum {α : Type} (L : List α) (f : α → Nat) :
    Fin.ofNat n (L.map f).sum = (L.map fun x => Fin.ofNat n (f x)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ofNat_add, ih]

end

theorem getElem_list_sum {m : Nat} (L : List (Vector (Z q) m)) (c : Nat) (hc : c < m) :
    L.sum[c] = (L.map fun v => v[c]).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.sum_cons, Vector.getElem_add, ih, List.map_cons]

theorem size_pq_eq (a : Array Nat) (i : Nat) (h : i < 256) : (pq a)[i] = Fin.ofNat q a[i]! := getElem_pm q a i h

theorem pq_polyAdd (f g : Array Nat) : pq (polyAdd f g) = pq f + pq g := by
  ext i hi : 1
  rw [Vector.getElem_add, getElem_pm, getElem_pm, getElem_pm,
    KemImpl.Correct.PolyProof.polyAdd_get _ _ _ hi, q_eq, ofNat_mod, ofNat_add]

theorem pq_polySub (f g : Array Nat) (hg : ∀ i < 256, g[i]! < q) : pq (polySub f g) = pq f - pq g := by
  ext i hi : 1
  rw [Vector.getElem_sub, getElem_pm, getElem_pm, getElem_pm,
    KemImpl.Correct.PolyProof.polySub_get _ _ _ hi, q_eq, ofNat_mod, ofNat_sub _ _ (Nat.le_of_lt (hg i hi))]

theorem bitRev7_eq : ∀ i : Fin 128, bitRev7 i = BitRev7 i := by decide +kernel

theorem zetaPow_gamma : ∀ i : Fin 128, Fin.ofNat q (zetaPow (2 * bitRev7 i + 1)) = gamma i := by
  decide +kernel

theorem zetaPow_zeta : ∀ i : Fin 128, Fin.ofNat q (zetaPow (bitRev7 i)) = zeta i := by
  decide +kernel

theorem pq_multiplyNTTs (f g : Array Nat) : pq (multiplyNTTs f g) = pq f ×T pq g := by
  ext c hc : 1
  obtain ⟨i, e⟩ : ∃ i, c = 2 * i ∨ c = 2 * i + 1 := ⟨c / 2, by omega⟩
  have hi : i < 128 := by omega
  have h := getElem_MultiplyNTTs (pq f) (pq g) ⟨i, hi⟩
  obtain ⟨h0, h1⟩ := KemImpl.Correct.PolyProof.multiplyNTTs_get f g i hi
  simp only [Prod.ext_iff, BaseCaseMultiply] at h
  rcases e with rfl | rfl
  · rw [getElem_pm, h.1, h0, q_eq, ofNat_mod]
    simp only [getElem_pm, ofNat_add, ofNat_mul, zetaPow_gamma ⟨i, hi⟩]
  · rw [getElem_pm, h.2, h1, q_eq, ofNat_mod]
    simp only [getElem_pm, ofNat_add, ofNat_mul]

theorem sumN_eq (m : Nat) (F : Nat → Nat) :
    KemImpl.Correct.PolyProof.sumN m F = ((List.range m).map F).sum := by
  induction m with
  | zero => rfl
  | succ m ih => simp [KemImpl.Correct.PolyProof.sumN, ih, List.range_succ, List.sum_append]

theorem finRange_map {α : Type} (m : Nat) (F : Nat → α) :
    (List.finRange m).map (fun j => F j.val) = (List.range m).map F :=
  List.ext_getElem (by simp) (by simp)

/-- A vector of our polynomials as the note's. -/
def pv (k : Nat) (u : Array (Array Nat)) : Vector Tq k := .ofFn fun j => pq u[j.val]!

theorem pq_dot (u v : Array (Array Nat)) (k : Nat) (hu : u.size = k) :
    pq (KemSpec.MLKEM.dot u v) = Fips203.dot (pv k u) (pv k v) := by
  ext c hc : 1
  rw [getElem_pm]
  unfold KemSpec.MLKEM.dot
  rw [KemImpl.Correct.PolyProof.dot_fold _ _ _ hc, q_eq, ofNat_mod, hu, sumN_eq, ofNat_list_sum]
  unfold Fips203.dot sum
  rw [getElem_list_sum _ _ hc, List.map_map]
  rw [← finRange_map k (fun j => Fin.ofNat q (multiplyNTTs u[j]! v[j]!)[c]!)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  simp only [pv, Fin.getElem_fin, Vector.getElem_ofFn]
  show _ = (pq u[j.val]! ×T pq v[j.val]!)[c]
  rw [← pq_multiplyNTTs, getElem_pm]

end Fips203x
