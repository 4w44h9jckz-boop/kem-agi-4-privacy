import KemImpl.Correct.Sponge
import KemImpl.Correct.Codec
import KemImpl.Correct.PolyCalls
import KemImpl.Correct.Refine

/-!
# Shared lemmas for the K-PKE and ML-KEM proofs

Byte strings read from cells, places with constant offsets, and the specification's
`Id.run do` loops in closed form.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base eval_addOff size_bytesOf
  bytesOf_get polyOf_get)

/-! ## Byte strings -/

theorem bytesOf_data (σ : State) (A : Arr) (o n : Nat) :
    (bytesOf σ A o n).data = Array.ofFn (n := n) fun i => (σ.cell A (o + i.val)).toUInt8 := rfl

theorem bytesOf_extract (σ : State) (A : Arr) (o n a b : Nat) (hab : a ≤ b) (hb : b ≤ n) :
    (bytesOf σ A o n).extract a b = bytesOf σ A (o + a) (b - a) := by
  apply ByteArray.ext
  rw [ByteArray.data_extract, bytesOf_data, bytesOf_data]
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp only [Array.getElem_extract, Array.getElem_ofFn, Nat.add_assoc]

theorem bytesOf_append (σ : State) (A : Arr) (o n m : Nat) :
    bytesOf σ A o (n + m) = bytesOf σ A o n ++ bytesOf σ A (o + n) m := by
  apply ByteArray.ext
  rw [ByteArray.data_append, bytesOf_data, bytesOf_data, bytesOf_data]
  apply Array.ext
  · simp
  · intro i h1 h2
    rw [Array.getElem_append h2]
    split
    · simp
    · rename_i h
      simp only [Array.getElem_ofFn, Array.size_ofFn] at h ⊢
      congr 2; omega

theorem bytesOf_push (σ : State) (A : Arr) (o n : Nat) :
    bytesOf σ A o (n + 1) = (bytesOf σ A o n).push (σ.cell A (o + n)).toUInt8 := by
  apply ByteArray.ext
  rw [ByteArray.data_push, bytesOf_data, bytesOf_data, Array.ofFn_succ]
  simp

theorem bytesOf_zero (σ : State) (A : Arr) (o : Nat) : bytesOf σ A o 0 = ByteArray.empty := by
  apply ByteArray.ext
  rw [bytesOf_data]
  rfl

/-- `encodeVec` of polynomials whose encodings sit side by side. -/
theorem bytesOf_encodeVec (σ : State) (A : Arr) (o d : Nat) (g : Nat → Poly) :
    ∀ k, (∀ j < k, bytesOf σ A (o + 32 * d * j) (32 * d) = byteEncode d (g j)) →
      bytesOf σ A o (32 * d * k) = encodeVec d (Array.ofFn (n := k) fun j => g j.val) := by
  intro k
  induction k with
  | zero => intro _; rw [Nat.mul_zero, bytesOf_zero]; rfl
  | succ k ih =>
    intro h
    rw [Array.ofFn_succ, encodeVec, Array.foldl_push, ← encodeVec,
      show 32 * d * (k + 1) = 32 * d * k + 32 * d by rw [Nat.mul_succ], bytesOf_append,
      ih (fun j hj => h j (by omega)), h k (by omega)]
    rfl

/-! ## Words and cells -/

theorem cell_of_arr {σ τ : State} {A : Arr} (h : τ.arr A = σ.arr A) (j : Nat) :
    τ.cell A j = σ.cell A j := by
  unfold State.cell; rw [h]

theorem bytesOf_of_arr {σ τ : State} {A : Arr} (h : τ.arr A = σ.arr A) (o n : Nat) :
    bytesOf τ A o n = bytesOf σ A o n := by
  unfold bytesOf; simp only [cell_of_arr h]

theorem polyOf_of_arr {σ τ : State} {A : Arr} (h : τ.arr A = σ.arr A) (o : Nat) :
    polyOf τ A o = polyOf σ A o := by
  unfold polyOf; simp only [cell_of_arr h]

theorem isBytes_of_arr {σ τ : State} {A : Arr} (h : τ.arr A = σ.arr A) {o n : Nat}
    (hb : IsBytes σ A o n) : IsBytes τ A o n := by
  intro i hi; rw [cell_of_arr h]; exact hb i hi

theorem isCoeffs_of_arr {σ τ : State} {A : Arr} (h : τ.arr A = σ.arr A) {o : Nat}
    (hb : IsCoeffs σ A o) : IsCoeffs τ A o := by
  intro i hi; rw [cell_of_arr h]; exact hb i hi

theorem bytesOf_congr' {σ τ : State} {A B : Arr} {o p n : Nat}
    (h : ∀ i < n, τ.cell B (p + i) = σ.cell A (o + i)) : bytesOf τ B p n = bytesOf σ A o n :=
  KemImpl.Correct.bytesOf_congr σ τ A B o p n h

theorem polyOf_congr_cells {σ τ : State} {A : Arr} {o : Nat}
    (h : ∀ j, o ≤ j → j < o + 256 → τ.cell A j = σ.cell A j) : polyOf τ A o = polyOf σ A o :=
  KemImpl.Correct.polyOf_congr σ τ A A o o (fun i hi => h _ (by omega) (by omega))

theorem isCoeffs_congr_cells {σ τ : State} {A : Arr} {o : Nat}
    (h : ∀ j, o ≤ j → j < o + 256 → τ.cell A j = σ.cell A j) (hc : IsCoeffs σ A o) :
    IsCoeffs τ A o := by
  intro i hi; rw [h _ (by omega) (by omega)]; exact hc i hi

theorem w_toNat (a : Nat) (h : a < 2 ^ 64) : a.toUInt64.toNat = a := UInt64.toNat_ofNat_of_lt' h

theorem w_add (a b : Nat) : a.toUInt64 + b.toUInt64 = (a + b).toUInt64 := by
  rw [Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.ofNat_add]

theorem w_mul (a b : Nat) : a.toUInt64 * b.toUInt64 = (a * b).toUInt64 := by
  rw [Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.ofNat_mul]

theorem toUInt8_toUInt64 (n : Nat) : n.toUInt64.toUInt8 = n.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8]
  simp only [Nat.toUInt64_eq, Nat.toUInt8_eq, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  rw [Nat.mod_mod_of_dvd _ (by decide)]

/-! ## Places with constant offsets -/

@[simp] theorem loc_plus_arr (l : Loc) (e : Exp) : (l.plus e).arr = l.arr := rfl
@[simp] theorem loc_plusN_arr (l : Loc) (n : Nat) : (l.plusN n).arr = l.arr := rfl
@[simp] theorem polyAt_arr (A : Arr) (e : Exp) : (polyAt A e).arr = A := rfl
@[simp] theorem loc_mk_arr (A : Arr) (e : Exp) : ({ arr := A, off := e } : Loc).arr = A := rfl

/-- The offset of a place that reads no variable has the same value in every state. -/
theorem base_const (l : Loc) (h : l.off.vars = []) (σ τ : State) :
    Loc.base τ l = Loc.base σ l := by
  unfold Loc.base
  rw [eval_congr σ τ l.off (by intro x hx; rw [h] at hx; cases hx)]

theorem base_plus (τ : State) (l : Loc) (e : Exp) (n : Nat) (he : eval τ e = n.toUInt64)
    (hb : Loc.base τ l + n < 2 ^ 64) : Loc.base τ (l.plus e) = Loc.base τ l + n := by
  unfold Loc.base at *
  show (eval τ (addOff l.off e)).toNat = _
  rw [KemImpl.Correct.toNat_eval_addOff, he, w_toNat _ (by omega)]
  rw [he, w_toNat _ (by omega)]; exact hb

theorem base_plusN (τ : State) (l : Loc) (n : Nat) (hb : Loc.base τ l + n < 2 ^ 64) :
    Loc.base τ (l.plusN n) = Loc.base τ l + n :=
  base_plus τ l (cst n) n rfl hb

theorem eval_mulc (τ : State) (i : Var) (m : Nat) (e : Exp) (w : Nat)
    (hW : eval τ e = w.toUInt64) (h : τ.get i = m.toUInt64) :
    eval τ (v i * e) = (m * w).toUInt64 := by
  show τ.get i * eval τ e = _
  rw [h, hW, w_mul]

theorem base_plus_mul (τ : State) (l : Loc) (i : Var) (m : Nat) (e : Exp) (w : Nat)
    (hW : eval τ e = w.toUInt64) (h : τ.get i = m.toUInt64) (hb : Loc.base τ l + m * w < 2 ^ 64) :
    Loc.base τ (l.plus (v i * e)) = Loc.base τ l + m * w :=
  base_plus τ l _ _ (eval_mulc τ i m e w hW h) hb

theorem eval_shl8 (τ : State) (e : Exp) (m : Nat) (h : eval τ e = m.toUInt64) (hm : m < 2 ^ 56) :
    eval τ (e <<< 8) = (256 * m).toUInt64 := by
  show eval τ e <<< (8 : Word) = _
  rw [h, show (8 : Word) = (8 : Nat).toUInt64 from rfl, w_shl _ _ (by decide) (by omega)]
  congr 1; omega

theorem base_polyAt (τ : State) (A : Arr) (e : Exp) (m : Nat) (h : eval τ e = m.toUInt64)
    (hm : m < 2 ^ 56) : Loc.base τ (polyAt A e) = 256 * m := by
  unfold Loc.base polyAt
  rw [eval_shl8 τ e m h hm, w_toNat _ (by omega)]

theorem base_dst_shl (τ : State) (l : Loc) (i : Var) (m : Nat) (h : τ.get i = m.toUInt64)
    (hm : m < 2 ^ 56) (hb : Loc.base τ l + 256 * m < 2 ^ 64) :
    Loc.base τ (l.plus (v i <<< 8)) = Loc.base τ l + 256 * m :=
  base_plus τ l _ _ (eval_shl8 τ (v i) m h hm) hb

/-! ## The specification's loops -/

theorem foldl_push_counter {α : Type} (F : Nat → α) (s N0 : Nat) (acc : Array α) : ∀ n,
    List.foldl (fun (b : Nat × Array α) (_ : Nat) => (b.fst + 1, b.snd.push (F b.fst))) (N0, acc)
      (List.range' s n) = (N0 + n, acc ++ Array.ofFn (n := n) fun j => F (N0 + j.val)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Array.ofFn_succ, Array.append_push]
    congr 1

end KemImpl.Correct.KPKE
