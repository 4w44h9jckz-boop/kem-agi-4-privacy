import KemImpl.MLKEM
import KemImpl.Correct.Views

/-!
# ML-KEM's encoding and sampling builders compute FIPS 203's functions

The programs `copyS`, `encodeS`, `decodeS` and `cbdS` of `KemImpl/MLKEM/Poly.lean`, run on a
state, write what FIPS 203's ByteEncode_d (Algorithm 5), ByteDecode_d (Algorithm 6) and
SamplePolyCBD_η (Algorithm 8) compute from the bytes or coefficients they read:

- `run_copyS`: `copyS` copies `n` cells;
- `run_encodeS` (`1 ≤ d ≤ 12`, coefficients below `2^d`) and `run_encodeS_12` (coefficients
  below `q`);
- `run_decodeS` (`1 ≤ d ≤ 12`, outputs below `2^d`, or `q` for `d = 12`) and `run_decodeS_12`;
- `run_cbdS` (`η ≤ 3`).

Each theorem assumes a name condition (`CopyNames`, `EncodeNames`, `DecodeNames`, `CbdNames`): a
structure of decidable fields that `names_ok` proves at concrete names (the examples at the end
check every kind of call site). The places' offsets must not wrap around.

The proof works bit by bit. On the spec side, `bitsToBytes_spec`, `bytesToBits_spec`,
`byteEncode_spec`, `byteDecode_spec` and `samplePolyCBD_spec` read the spec's loops as folds and
give each output bit (or coefficient) in closed form. On the program side, each byte (or
coefficient) is an OR of shifted words (`testBit_orAll`, `testBit_shiftL`), and of the shifted
words only one meets a given bit (`any_window`). The loop over groups is `run_groups`.
-/

set_option linter.unusedSimpArgs false

namespace KemImpl.Correct.Codec
open KemSpec KemSpec.MLKEM

/-! ## Arrays and byte arrays -/

theorem getElem!_set! {α : Type} [Inhabited α] (xs : Array α) (i j : Nat) (w : α) :
    (xs.set! i w)[j]! = if i = j ∧ i < xs.size then w else xs[j]! := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; by_cases h2 : i < xs.size <;> simp [h2]
  · simp [h]

theorem getElem!_replicate {α : Type} [Inhabited α] (n : Nat) (w : α) (j : Nat) (h : j < n) :
    (Array.replicate n w)[j]! = w := by
  rw [getElem!_pos _ j (by simpa using h)]; simp

theorem ba_getElem! (C : ByteArray) (i : Nat) : C[i]! = C.data[i]! := by
  by_cases h : i < C.size
  · rw [getElem!_pos C i h, getElem!_pos C.data i h]; rfl
  · rw [getElem!_neg C i h, getElem!_neg C.data i h]

theorem ba_set!_data (C : ByteArray) (i : Nat) (w : UInt8) : (ByteArray.set! C i w).data = C.data.set! i w := by
  cases C; rfl

theorem ba_size (C : ByteArray) : C.size = C.data.size := by cases C; rfl

/-! ## Bits to a number -/

/-- `Σ_{j<n} f(base + j)·2^j`. -/
def bitsVal (f : Nat → Bool) (base n : Nat) : Nat :=
  (List.range n).foldl (fun s j => s + if f (base + j) = true then 2 ^ j else 0) 0

theorem bitsVal_succ (f : Nat → Bool) (base n : Nat) :
    bitsVal f base (n + 1) = bitsVal f base n + (if f (base + n) = true then 2 ^ n else 0) := by
  simp [bitsVal, List.range_succ, List.foldl_append]

theorem bitsVal_lt (f : Nat → Bool) (base n : Nat) : bitsVal f base n < 2 ^ n := by
  induction n with
  | zero => simp [bitsVal]
  | succ n ih => rw [bitsVal_succ, Nat.pow_succ]; split <;> omega

theorem testBit_bitsVal (f : Nat → Bool) (base n i : Nat) :
    (bitsVal f base n).testBit i = (decide (i < n) && f (base + i)) := by
  induction n with
  | zero => simp [bitsVal]
  | succ n ih =>
    rw [bitsVal_succ]
    have hlt := bitsVal_lt f base n
    rcases Nat.lt_trichotomy i n with h | h | h
    · split
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h, ih]
        simp [h, Nat.lt_succ_of_lt h]
      · rw [Nat.add_zero, ih]; simp [h, Nat.lt_succ_of_lt h]
    · subst h
      split
      · rename_i hf
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; simp [hf]
      · rename_i hf
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]; simp [hf]
    · have h2 : bitsVal f base n + (if f (base + n) = true then 2 ^ n else 0) < 2 ^ i := by
        have : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h
        rw [Nat.pow_succ] at this
        split <;> omega
      rw [Nat.testBit_lt_two_pow h2]
      simp; omega

/-! ## Algorithm 3, BitsToBytes -/

def b2bStep (b : Array Bool) (B : Array UInt8) (a : Nat) : Array UInt8 :=
  B.set! (a / 8) (B[a / 8]! + if b[a]! = true then 1 <<< (a % 8).toUInt8 else 0)

theorem bitsToBytes_eq (b : Array Bool) :
    bitsToBytes b = ⟨(List.range (8 * (b.size / 8))).foldl (b2bStep b) (Array.replicate (b.size / 8) 0)⟩ := by
  unfold bitsToBytes
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Id.run_pure, Std.Legacy.Range.size, List.range_eq_range'.symm, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, Id.run_bind, pure_bind, Id.run_map]
  rfl

theorem toNat_one_shl (k : Nat) (hk : k < 8) : ((1 : UInt8) <<< k.toUInt8).toNat = 2 ^ k := by
  rw [UInt8.toNat_shiftLeft]
  have : (k.toUInt8).toNat = k := by
    simp; omega
  rw [this, Nat.mod_eq_of_lt hk, show (1 : UInt8).toNat = 1 from rfl, Nat.one_shiftLeft]
  apply Nat.mod_eq_of_lt
  have : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  have : (2 : Nat) ^ 7 = 128 := rfl
  omega

theorem bitsToBytes_inv (b : Array Bool) (l : Nat) :
    ∀ m ≤ 8 * l, ((List.range m).foldl (b2bStep b) (Array.replicate l 0)).size = l ∧
      ∀ j < l, (((List.range m).foldl (b2bStep b) (Array.replicate l 0))[j]!).toNat =
        bitsVal (fun k => b[k]!) (8 * j) (min 8 (m - 8 * j)) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [List.range_zero, List.foldl_nil]
    rw [getElem!_replicate _ _ _ hj]
    simp [bitsVal]
  | succ m ih =>
    intro hm
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (b2bStep b) (Array.replicate l 0) = B at ih1 ih2
    unfold b2bStep
    refine ⟨by rw [Array.size_set!, ih1], fun j hj => ?_⟩
    rw [getElem!_set!, ih1]
    by_cases hj0 : m / 8 = j
    · subst hj0
      rw [ite_eq_left ⟨rfl, hj⟩, UInt8.toNat_add, ih2 _ hj]
      have e1 : min 8 (m - 8 * (m / 8)) = m % 8 := by omega
      have e2 : min 8 (m + 1 - 8 * (m / 8)) = m % 8 + 1 := by omega
      rw [e1, e2, bitsVal_succ]
      have e3 : 8 * (m / 8) + m % 8 = m := by omega
      rw [e3]
      have hlt := bitsVal_lt (fun k => b[k]!) (8 * (m / 8)) (m % 8)
      have h8 : 2 ^ (m % 8 + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at h8
      split
      · rw [toNat_one_shl _ (Nat.mod_lt _ (by decide))]
        apply Nat.mod_eq_of_lt; simp at h8 ⊢; omega
      · simp; omega
    · rw [ite_eq_right (fun h => hj0 h.1), ih2 j hj]
      congr 1
      omega

theorem bitsToBytes_spec (b : Array Bool) (l : Nat) (hb : b.size = 8 * l) :
    (bitsToBytes b).size = l ∧
      ∀ j < l, ((bitsToBytes b)[j]!).toNat = bitsVal (fun k => b[k]!) (8 * j) 8 := by
  have hl : b.size / 8 = l := by omega
  rw [bitsToBytes_eq, hl]
  obtain ⟨h1, h2⟩ := bitsToBytes_inv b l (8 * l) (Nat.le_refl _)
  refine ⟨by rw [ba_size]; exact h1, fun j hj => ?_⟩
  rw [ba_getElem!, h2 j hj]
  congr 1; omega

/-! ## Algorithm 4, BytesToBits -/

def b2bInner (a : Nat) (s : ByteArray × Array Bool) (j : Nat) : ByteArray × Array Bool :=
  (ByteArray.set! s.1 a (s.1[a]! / 2), s.2.set! (8 * a + j) (decide (s.1[a]! % 2 = 1)))

def b2bOuter (s : ByteArray × Array Bool) (a : Nat) : ByteArray × Array Bool :=
  (List.range 8).foldl (b2bInner a) s

theorem bytesToBits_eq (B : Bytes) :
    bytesToBits B = ((List.range B.size).foldl b2bOuter (B, Array.replicate (8 * B.size) false)).2 := by
  unfold bytesToBits b2bOuter b2bInner
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Id.run_pure, Std.Legacy.Range.size, List.range_eq_range'.symm, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, Id.run_bind, pure_bind, Id.run_map, Prod.eta]

theorem u8_mod2_eq_one (x : UInt8) : (x % 2 = 1) ↔ x.toNat % 2 = 1 := by
  rw [← UInt8.toNat_inj, UInt8.toNat_mod]; rfl

theorem b2bInner_inv (a S : Nat) (C : ByteArray) (bb : Array Bool) (ha : a < S)
    (hC : C.data.size = S) (hb : bb.size = 8 * S) :
    ∀ n ≤ 8, ((List.range n).foldl (b2bInner a) (C, bb)).1.data.size = S ∧
      (((List.range n).foldl (b2bInner a) (C, bb)).1.data[a]!).toNat = C.data[a]!.toNat / 2 ^ n ∧
      (∀ i, i ≠ a → ((List.range n).foldl (b2bInner a) (C, bb)).1.data[i]! = C.data[i]!) ∧
      ((List.range n).foldl (b2bInner a) (C, bb)).2.size = 8 * S ∧
      ∀ k, ((List.range n).foldl (b2bInner a) (C, bb)).2[k]! =
        if 8 * a ≤ k ∧ k < 8 * a + n then C.data[a]!.toNat.testBit (k - 8 * a) else bb[k]! := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [List.range_zero, List.foldl_nil]
    refine ⟨hC, by simp, fun _ _ => rfl, hb, fun k => ?_⟩
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro hn
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (b2bInner a) (C, bb) = r at i1 i2 i3 i4 i5
    obtain ⟨r1, r2⟩ := r
    simp only at i1 i2 i3 i4 i5
    unfold b2bInner
    simp only [ba_set!_data, ba_getElem!]
    refine ⟨by rw [Array.size_set!, i1], ?_, fun i hi => ?_, by rw [Array.size_set!, i4], fun k => ?_⟩
    · rw [getElem!_set!, ite_eq_left ⟨rfl, by omega⟩, UInt8.toNat_div, i2]
      show C.data[a]!.toNat / 2 ^ n / 2 = _
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    · rw [getElem!_set!, ite_eq_right (fun h => hi h.1.symm), i3 i hi]
    · rw [getElem!_set!, i5, i4]
      by_cases hk : 8 * a + n = k
      · subst hk
        rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, Nat.testBit_eq_decide_div_mod_eq,
          Nat.add_sub_cancel_left, ← i2]
        simp only [decide_eq_decide]
        exact u8_mod2_eq_one _
      · rw [ite_eq_right (fun h => hk h.1)]
        by_cases h1 : 8 * a ≤ k ∧ k < 8 * a + n
        · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem b2bOuter_inv (B : Bytes) :
    ∀ m ≤ B.size, ((List.range m).foldl b2bOuter (B, Array.replicate (8 * B.size) false)).1.data.size = B.size ∧
      (∀ i, m ≤ i → ((List.range m).foldl b2bOuter (B, Array.replicate (8 * B.size) false)).1.data[i]! = B.data[i]!) ∧
      ((List.range m).foldl b2bOuter (B, Array.replicate (8 * B.size) false)).2.size = 8 * B.size ∧
      ∀ k < 8 * m, ((List.range m).foldl b2bOuter (B, Array.replicate (8 * B.size) false)).2[k]! =
        B.data[k / 8]!.toNat.testBit (k % 8) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [List.range_zero, List.foldl_nil]
    exact ⟨(ba_size B).symm, fun _ _ => rfl, by simp, fun k hk => absurd hk (by omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨o1, o2, o3, o4⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl b2bOuter (B, Array.replicate (8 * B.size) false) = r at o1 o2 o3 o4
    obtain ⟨r1, r2⟩ := r
    simp only at o1 o2 o3 o4
    unfold b2bOuter
    obtain ⟨i1, -, i3, i4, i5⟩ := b2bInner_inv m B.size r1 r2 (by omega) o1 o3 8 (Nat.le_refl _)
    refine ⟨i1, fun i hi => ?_, i4, fun k hk => ?_⟩
    · rw [i3 i (by omega), o2 i (by omega)]
    · rw [i5]
      by_cases h1 : 8 * m ≤ k ∧ k < 8 * m + 8
      · rw [ite_eq_left h1, o2 m (Nat.le_refl _)]
        have e1 : k / 8 = m := by omega
        have e2 : k - 8 * m = k % 8 := by omega
        rw [e1, e2]
      · rw [ite_eq_right h1, o4 k (by omega)]

/-- BytesToBits: bit `k` is bit `k mod 8` of byte `⌊k/8⌋`. -/
theorem bytesToBits_spec (B : Bytes) :
    (bytesToBits B).size = 8 * B.size ∧
      ∀ k < 8 * B.size, (bytesToBits B)[k]! = (B[k / 8]!).toNat.testBit (k % 8) := by
  rw [bytesToBits_eq]
  obtain ⟨-, -, h3, h4⟩ := b2bOuter_inv B B.size (Nat.le_refl _)
  exact ⟨h3, fun k hk => by rw [h4 k hk, ba_getElem!]⟩

/-! ## Filling an array index by index -/

theorem foldl_set!_inv {α : Type} [Inhabited α] (g : Nat → α) (n : Nat) (init : Array α)
    (h : init.size = n) : ∀ m ≤ n,
    ((List.range m).foldl (fun F a => F.set! a (g a)) init).size = n ∧
      ∀ i < m, ((List.range m).foldl (fun F a => F.set! a (g a)) init)[i]! = g i := by
  intro m
  induction m with
  | zero => intro _; exact ⟨h, fun i hi => absurd hi (by omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (fun F a => F.set! a (g a)) init = F at h1 h2
    refine ⟨by rw [Array.size_set!, h1], fun i hi => ?_⟩
    rw [getElem!_set!]
    by_cases him : m = i
    · rw [ite_eq_left ⟨him, by omega⟩, him]
    · rw [ite_eq_right (fun h => him h.1), h2 i (by omega)]

theorem foldl_set!_spec {α : Type} [Inhabited α] (g : Nat → α) (n : Nat) (init : Array α)
    (h : init.size = n) :
    ((List.range n).foldl (fun F a => F.set! a (g a)) init).size = n ∧
      ∀ i < n, ((List.range n).foldl (fun F a => F.set! a (g a)) init)[i]! = g i :=
  foldl_set!_inv g n init h n (Nat.le_refl n)

/-! ## Algorithm 5, ByteEncode -/

def encInner (d a : Nat) (s : Array Bool × Nat) (j : Nat) : Array Bool × Nat :=
  (s.1.set! (a * d + j) (decide (s.2 % 2 = 1)), (s.2 - s.2 % 2) / 2)

def encOuter (F : Poly) (d : Nat) (b : Array Bool) (a : Nat) : Array Bool :=
  ((List.range d).foldl (encInner d a) (b, F[a]!)).1

/-- The bit string ByteEncode_d builds before BitsToBytes. -/
def encBits (d : Nat) (F : Poly) : Array Bool :=
  (List.range 256).foldl (encOuter F d) (Array.replicate (256 * d) false)

theorem byteEncode_eq (d : Nat) (F : Poly) : byteEncode d F = bitsToBytes (encBits d F) := by
  unfold byteEncode encBits encOuter encInner
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Id.run_pure, Std.Legacy.Range.size, List.range_eq_range'.symm, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, Id.run_bind, pure_bind, Id.run_map, Prod.eta]

theorem encInner_inv (d a : Nat) (bb : Array Bool) (x : Nat) (hb : a * d + d ≤ bb.size) :
    ∀ n ≤ d, ((List.range n).foldl (encInner d a) (bb, x)).1.size = bb.size ∧
      ((List.range n).foldl (encInner d a) (bb, x)).2 = x / 2 ^ n ∧
      ∀ k, ((List.range n).foldl (encInner d a) (bb, x)).1[k]! =
        if a * d ≤ k ∧ k < a * d + n then x.testBit (k - a * d) else bb[k]! := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [List.range_zero, List.foldl_nil]
    exact ⟨rfl, by simp, fun k => by rw [ite_eq_right (by omega)]⟩
  | succ n ih =>
    intro hn
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (encInner d a) (bb, x) = r at i1 i2 i3
    obtain ⟨r1, r2⟩ := r
    simp only at i1 i2 i3
    unfold encInner
    simp only
    refine ⟨by rw [Array.size_set!, i1], ?_, fun k => ?_⟩
    · rw [i2, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
    · rw [getElem!_set!, i1]
      by_cases hk : a * d + n = k
      · subst hk
        rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
          Nat.testBit_eq_decide_div_mod_eq, i2]
      · rw [ite_eq_right (fun h => hk h.1), i3]
        by_cases h1 : a * d ≤ k ∧ k < a * d + n
        · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem encBits_inv (d : Nat) (F : Poly) : ∀ m ≤ 256,
    ((List.range m).foldl (encOuter F d) (Array.replicate (256 * d) false)).size = 256 * d ∧
      ∀ k < m * d, ((List.range m).foldl (encOuter F d) (Array.replicate (256 * d) false))[k]! =
        F[k / d]!.testBit (k % d) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨by simp, fun k hk => absurd hk (by simp)⟩
  | succ m ih =>
    intro hm
    obtain ⟨o1, o2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (encOuter F d) (Array.replicate (256 * d) false) = b at o1 o2
    unfold encOuter
    have hle : m * d + d ≤ 256 * d := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨i1, -, i3⟩ := encInner_inv d m b F[m]! (by omega) d (Nat.le_refl _)
    refine ⟨by rw [i1, o1], fun k hk => ?_⟩
    rw [Nat.succ_mul] at hk
    rw [i3]
    by_cases h1 : m * d ≤ k ∧ k < m * d + d
    · rw [ite_eq_left h1]
      have e1 : k / d = m := Nat.div_eq_of_lt_le h1.1 (by rw [Nat.succ_mul]; exact h1.2)
      have e2 : k % d = k - m * d := by
        have := Nat.div_add_mod k d
        rw [e1, Nat.mul_comm] at this; omega
      rw [e1, e2]
    · rw [ite_eq_right h1, o2 k (by omega)]

theorem encBits_spec (d : Nat) (F : Poly) :
    (encBits d F).size = 256 * d ∧ ∀ k < 256 * d, (encBits d F)[k]! = F[k / d]!.testBit (k % d) :=
  encBits_inv d F 256 (Nat.le_refl _)

/-- ByteEncode_d, bit by bit: bit `i` of byte `J` is bit `(8J + i) mod d` of `F[⌊(8J + i)/d⌋]`. -/
theorem byteEncode_spec (d : Nat) (F : Poly) :
    (byteEncode d F).size = 32 * d ∧ ∀ J < 32 * d, ∀ i,
      ((byteEncode d F)[J]!).toNat.testBit i =
        (decide (i < 8) && F[(8 * J + i) / d]!.testBit ((8 * J + i) % d)) := by
  obtain ⟨s1, s2⟩ := encBits_spec d F
  obtain ⟨b1, b2⟩ := bitsToBytes_spec (encBits d F) (32 * d) (by rw [s1]; omega)
  rw [byteEncode_eq]
  refine ⟨b1, fun J hJ i => ?_⟩
  rw [b2 J hJ, testBit_bitsVal]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    exact s2 _ (by omega)
  · simp [hi]

/-! ## Algorithm 6, ByteDecode -/

/-- ByteDecode_d: coefficient `i` is the number with bits `i·d … i·d + d − 1` of the input,
modulo `m`. -/
theorem byteDecode_spec (d : Nat) (B : Bytes) :
    (byteDecode d B).size = 256 ∧ ∀ i < 256, (byteDecode d B)[i]! =
      bitsVal (fun k => (bytesToBits B)[k]!) (i * d) d % (if d < 12 then 2 ^ d else q) := by
  have e : byteDecode d B = (List.range 256).foldl (fun F a => F.set! a
      (bitsVal (fun k => (bytesToBits B)[k]!) (a * d) d % (if d < 12 then 2 ^ d else q)))
      (Array.replicate 256 0) := by
    unfold byteDecode bitsVal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, bind_pure_comp,
      map_pure, Id.run_pure, Std.Legacy.Range.size, List.range_eq_range'.symm, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one, Id.run_bind, pure_bind, Id.run_map, Prod.eta]
  rw [e]
  exact foldl_set!_spec _ 256 _ (by simp)

/-! ## Algorithm 8, SamplePolyCBD -/

/-- SamplePolyCBD_η: coefficient `i` is `x − y mod q`, `x` and `y` the sums of bits
`2iη … 2iη + η − 1` and `2iη + η … 2iη + 2η − 1`. -/
theorem samplePolyCBD_spec (η : Nat) (B : Bytes) :
    (samplePolyCBD η B).size = 256 ∧ ∀ i < 256, (samplePolyCBD η B)[i]! =
      (((List.range η).map fun j => if (bytesToBits B)[2 * i * η + j]! = true then 1 else 0).sum + q -
        ((List.range η).map fun j => if (bytesToBits B)[2 * i * η + η + j]! = true then 1 else 0).sum) % q := by
  have e : samplePolyCBD η B = (List.range 256).foldl (fun F a => F.set! a
      ((((List.range η).map fun j => if (bytesToBits B)[2 * a * η + j]! = true then 1 else 0).sum + q -
        ((List.range η).map fun j => if (bytesToBits B)[2 * a * η + η + j]! = true then 1 else 0).sum) % q))
      (Array.replicate 256 0) := by
    unfold samplePolyCBD
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, bind_pure_comp,
      map_pure, Id.run_pure, Std.Legacy.Range.size, List.range_eq_range'.symm, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one, Id.run_bind, pure_bind, Id.run_map, Prod.eta]
  rw [e]
  exact foldl_set!_spec _ 256 _ (by simp)

end KemImpl.Correct.Codec

namespace KemImpl.Correct.Codec
open CT KemImpl.MLKEM

theorem toNat_toUInt64 (n : Nat) (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp; omega

theorem testBit_eval_foldl_or (σ : State) (es : List Exp) (acc : Exp) (i : Nat) :
    (eval σ (es.foldl (· ||| ·) acc)).toNat.testBit i =
      ((eval σ acc).toNat.testBit i || es.any (fun e => (eval σ e).toNat.testBit i)) := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    simp [eval, BinOp.apply, UInt64.toNat_or, Nat.testBit_or, Bool.or_assoc]

theorem testBit_orAll (σ : State) (es : List Exp) (i : Nat) :
    (eval σ (orAll es)).toNat.testBit i = es.any (fun e => (eval σ e).toNat.testBit i) := by
  cases es with
  | nil => simp [orAll, eval]
  | cons e es => simp only [orAll]; rw [testBit_eval_foldl_or]; simp

theorem testBit_shiftL (σ : State) (e : Exp) (a b i : Nat) (h1 : a - b < 64) (h2 : b - a < 64)
    (hi : i < 64) :
    (eval σ (shiftL e a b)).toNat.testBit i =
      (decide (a ≤ b + i) && (eval σ e).toNat.testBit (b + i - a)) := by
  unfold shiftL
  by_cases hab : a ≥ b
  · rw [ite_eq_left hab]
    by_cases he : a = b
    · subst he; rw [ite_eq_left rfl]; simp
    · rw [ite_eq_right he]
      simp only [cst, Exp.shl_def, eval, BinOp.apply, UInt64.toNat_shiftLeft]
      rw [toNat_toUInt64 _ (by omega), Nat.mod_eq_of_lt (show a - b < 64 by omega),
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      by_cases h : a ≤ b + i
      · simp only [hi, decide_true, Bool.true_and, h, show i ≥ a - b by omega]
        congr 1; omega
      · simp [h, show ¬ i ≥ a - b by omega]
  · rw [ite_eq_right hab]
    simp only [cst, Exp.shr_def, eval, BinOp.apply, UInt64.toNat_shiftRight]
    rw [toNat_toUInt64 _ (by omega), Nat.mod_eq_of_lt (show b - a < 64 by omega), Nat.testBit_shiftRight]
    simp only [show a ≤ b + i by omega, decide_true, Bool.true_and]
    congr 1; omega

/-- Of the windows `[t·a, t·a + a)` for `t ∈ l`, only `t = ⌊n/a⌋` holds position `n`. -/
theorem any_window (l : List Nat) (a n : Nat) (x : Nat → Nat)
    (hx : ∀ t ∈ l, x t < 2 ^ a) (hmem : n / a ∈ l) :
    l.any (fun t => decide (t * a ≤ n) && (x t).testBit (n - t * a)) = (x (n / a)).testBit (n % a) := by
  have hmod : n % a = n - n / a * a := by
    have := Nat.div_add_mod n a; rw [Nat.mul_comm] at this; omega
  apply Bool.eq_iff_iff.2
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt : n - t * a < a := by
      apply Classical.byContradiction
      intro hc
      have : x t < 2 ^ (n - t * a) :=
        Nat.lt_of_lt_of_le (hx t ht) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow this] at h
      exact absurd h.2 (by simp)
    have e : n / a = t := Nat.div_eq_of_lt_le h.1 (by rw [Nat.succ_mul]; omega)
    rw [hmod, e]; exact h.2
  · intro h
    refine ⟨n / a, hmem, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.div_mul_le_self n a, by rw [← hmod]; exact h⟩

theorem any_congr_mem {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a (List.mem_cons_self), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem toNat_and_const (σ : State) (e : Exp) (w : Word) :
    (eval σ (.bin .and e (.const w))).toNat = (eval σ e).toNat &&& w.toNat := by
  simp [eval, BinOp.apply, UInt64.toNat_and]

/-- `x &&& (2^d − 1)` as a word mask. -/
theorem toNat_mask (d : Nat) (hd : d < 64) : ((2 ^ d - 1 : Nat).toUInt64).toNat = 2 ^ d - 1 := by
  apply toNat_toUInt64
  have : 2 ^ d ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  omega

/-- The bit `k` of a word, as `(x >>> k) &&& 1`. -/
theorem toNat_bit (x : Word) (k : Nat) (hk : k < 64) :
    ((x >>> k.toUInt64) &&& 1).toNat = if x.toNat.testBit k then 1 else 0 := by
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, toNat_toUInt64 _ (by omega), Nat.mod_eq_of_lt hk]
  show x.toNat >>> k &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  split <;> simp_all <;> omega

/-- A sum of words that does not wrap. -/
theorem toNat_eval_foldl_add (σ : State) (es : List Exp) (acc : Exp)
    (h : (eval σ acc).toNat + (es.map fun e => (eval σ e).toNat).sum < 2 ^ 64) :
    (eval σ (es.foldl (· + ·) acc)).toNat = (eval σ acc).toNat + (es.map fun e => (eval σ e).toNat).sum := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    rw [List.foldl_cons, ih]
    · simp only [Exp.add_def, eval, BinOp.apply, UInt64.toNat_add]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [Exp.add_def, eval, BinOp.apply, UInt64.toNat_add]
      rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem toNat_sumAll (σ : State) (es : List Exp)
    (h : (es.map fun e => (eval σ e).toNat).sum < 2 ^ 64) :
    (eval σ (sumAll es)).toNat = (es.map fun e => (eval σ e).toNat).sum := by
  cases es with
  | nil => simp [sumAll, eval]
  | cons e es =>
    simp only [sumAll]
    simp only [List.map_cons, List.sum_cons] at h ⊢
    exact toNat_eval_foldl_add σ es e h

end KemImpl.Correct.Codec

namespace KemImpl.Correct.Codec
open CT KemImpl.MLKEM KemSpec
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base eval_addOff toNat_eval_addOff
  bytesOf_get polyOf_get size_bytesOf)

/-! ## Readings -/

theorem bytesOf_eq_of (τ : State) (A : Arr) (o n : Nat) (Bs : Bytes) (hs : Bs.size = n)
    (h : ∀ i < n, (τ.cell A (o + i)).toUInt8 = Bs[i]!) : bytesOf τ A o n = Bs := by
  apply ByteArray.ext
  apply Array.ext
  · simp [bytesOf, hs]
  · intro i h1 h2
    have hi : i < n := by simpa [bytesOf] using h1
    have := h i hi
    rw [ba_getElem!, getElem!_pos _ i h2] at this
    simp [bytesOf, this]

theorem polyOf_eq_of (τ : State) (A : Arr) (o : Nat) (P : KemSpec.MLKEM.Poly) (hs : P.size = 256)
    (h : ∀ i < 256, (τ.cell A (o + i)).toNat = P[i]!) : polyOf τ A o = P := by
  apply Array.ext
  · simp [polyOf, hs]
  · intro i h1 h2
    have hi : i < 256 := by simpa [polyOf] using h1
    have := h i hi
    rw [getElem!_pos _ i h2] at this
    simp [polyOf, this]

/-! ## Loops over groups -/

/-- What a builder keeps: every array but `A`, and the variables `xs` (those its places'
offsets read). -/
def Keeps (σ : State) (A : Arr) (xs : List Var) (τ : State) : Prop :=
  (∀ a, a ≠ A → τ.arr a = σ.arr a) ∧ ∀ y ∈ xs, τ.get y = σ.get y

/-- A `for g in [lo, hi)` loop (`N` iterations from 0) whose iteration `m` writes cells
`o + m·w + j` (`j < w`) of `A` with fixed values, changes no other cell of `A`, and keeps
`Good`. -/
theorem run_groups (g : Var) (lo hi : Exp) (body : Stmt) (σ : State) (N w o : Nat) (A : Arr)
    (val : Nat → Word) (Good : State → Prop)
    (hlo : eval σ lo = 0) (hN : iters (eval σ lo) (eval σ hi) = N) (h0 : Good σ)
    (hstep : ∀ m < N, ∀ τ, Good τ →
      Good (run body (τ.set g m.toUInt64)) ∧
      (∀ j < w, (run body (τ.set g m.toUInt64)).cell A (o + m * w + j) = val (m * w + j)) ∧
      (∀ k, (k < o + m * w ∨ o + m * w + w ≤ k) →
        (run body (τ.set g m.toUInt64)).cell A k = τ.cell A k)) :
    Good (run (forR g lo hi body) σ) ∧
    (∀ k < N * w, (run (forR g lo hi body) σ).cell A (o + k) = val k) ∧
    (∀ k, (k < o ∨ o + N * w ≤ k) → (run (forR g lo hi body) σ).cell A k = σ.cell A k) := by
  simp only [forR, run_loop]
  rw [hN, hlo]
  refine runLoop_inv0 (run body) g 0
    (fun m τ => Good τ ∧ (∀ k < m * w, τ.cell A (o + k) = val k) ∧
      (∀ k, (k < o ∨ o + m * w ≤ k) → τ.cell A k = σ.cell A k)) N σ
    ⟨h0, fun k hk => absurd hk (by simp), fun _ _ => rfl⟩ ?_
  intro m hm τ ⟨g1, g2, g3⟩
  rw [UInt64.zero_add]
  obtain ⟨s1, s2, s3⟩ := hstep m hm τ g1
  refine ⟨s1, fun k hk => ?_, fun k hk => ?_⟩
  · rw [Nat.succ_mul] at hk
    by_cases hkm : k < m * w
    · rw [s3 _ (Or.inl (by omega)), g2 k hkm]
    · have := s2 (k - m * w) (by omega)
      rw [show o + m * w + (k - m * w) = o + k by omega,
        show m * w + (k - m * w) = k by omega] at this
      exact this
  · rw [Nat.succ_mul] at hk
    rw [s3 _ (by omega), g3 k (by omega)]

/-! ## Places -/

theorem eval_keep (σ τ : State) (e : Exp) (xs : List Var) (hsub : ∀ y ∈ e.vars, y ∈ xs)
    (h : ∀ y ∈ xs, τ.get y = σ.get y) : eval τ e = eval σ e :=
  eval_congr σ τ e (fun y hy => h y (hsub y hy))

/-! ## copyS -/

/-- The names `copyS pfx dst src` needs apart. -/
structure CopyNames (pfx : String) (dst src : Loc) : Prop where
  arrs : dst.arr ≠ src.arr
  is : pfx ++ "i" ∉ src.off.vars
  id : pfx ++ "i" ∉ dst.off.vars
  xs : pfx ++ "x" ∉ src.off.vars
  xd : pfx ++ "x" ∉ dst.off.vars

theorem pfx_ne (pfx a b : String) (h : a ≠ b) : pfx ++ a ≠ pfx ++ b := by
  simpa only [ne_eq, String.append_right_inj] using h

/-- `copyS` copies `n` cells from `src` to `dst` and changes nothing else in memory. -/
theorem run_copyS (pfx : String) (dst src : Loc) (n : Nat) (hn : CopyNames pfx dst src)
    (σ : State) (hs : Loc.base σ src + n < 2 ^ 64) (hd : Loc.base σ dst + n < 2 ^ 64) :
    (∀ k < n, (run (copyS pfx dst src n) σ).cell dst.arr (Loc.base σ dst + k) =
      σ.cell src.arr (Loc.base σ src + k)) ∧
    bytesOf (run (copyS pfx dst src n) σ) dst.arr (Loc.base σ dst) n =
      bytesOf σ src.arr (Loc.base σ src) n ∧
    (∀ k, (k < Loc.base σ dst ∨ Loc.base σ dst + n ≤ k) →
      (run (copyS pfx dst src n) σ).cell dst.arr k = σ.cell dst.arr k) ∧
    (∀ a, a ≠ dst.arr → (run (copyS pfx dst src n) σ).arr a = σ.arr a) := by
  have e : copyS pfx dst src n = forR (pfx ++ "i") 0 (cst n)
      (block [ld (pfx ++ "x") src.arr (src.at (v (pfx ++ "i"))),
        st dst.arr (dst.at (v (pfx ++ "i"))) (v (pfx ++ "x"))]) := rfl
  rw [e]
  obtain ⟨nA, nis, nid, nxs, nxd⟩ := hn
  have nix : pfx ++ "i" ≠ pfx ++ "x" := pfx_ne _ _ _ (by decide)
  let xs := src.off.vars ++ dst.off.vars
  have key := run_groups (pfx ++ "i") 0 (cst n)
    (block [ld (pfx ++ "x") src.arr (src.at (v (pfx ++ "i"))),
      st dst.arr (dst.at (v (pfx ++ "i"))) (v (pfx ++ "x"))]) σ n 1 (Loc.base σ dst) dst.arr
    (fun k => σ.cell src.arr (Loc.base σ src + k)) (Keeps σ dst.arr xs) rfl
    (by simp only [eval, cst]; exact iters_const n (by omega)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (by
      intro m hm τ ⟨ka, kv⟩
      have hsrc : eval (τ.set (pfx ++ "i") m.toUInt64) src.off = eval σ src.off := by
        rw [eval_set_of_not_mem _ _ _ _ nis]
        exact eval_keep σ τ _ xs (fun y hy => List.mem_append_left _ hy) kv
      generalize hτ1 : τ.set (pfx ++ "i") m.toUInt64 = τ1 at hsrc
      have hi1 : τ1.get (pfx ++ "i") = m.toUInt64 := by rw [← hτ1, State.get_set_self]
      simp only [Loc.at, run_block_cons, ld, st, run, block]
      generalize hτ2 : τ1.set (pfx ++ "x") (τ1.load src.arr (eval τ1 (addOff src.off (v (pfx ++ "i"))))) = τ2
      have hdst : eval τ2 dst.off = eval σ dst.off := by
        rw [← hτ2, eval_set_of_not_mem _ _ _ _ nxd, ← hτ1, eval_set_of_not_mem _ _ _ _ nid]
        exact eval_keep σ τ _ xs (fun y hy => List.mem_append_right _ hy) kv
      have hi2 : τ2.get (pfx ++ "i") = m.toUInt64 := by
        rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm nix), hi1]
      have hidx : (eval τ2 (addOff dst.off (v (pfx ++ "i")))).toNat = Loc.base σ dst + m := by
        rw [eval_addOff, hdst]
        simp only [v_def, eval, hi2]
        rw [UInt64.toNat_add, toNat_toUInt64 _ (by omega)]
        unfold Loc.base at hd ⊢
        omega
      have hx : τ2.get (pfx ++ "x") = σ.cell src.arr (Loc.base σ src + m) := by
        rw [← hτ2, State.get_set_self, State.load_eq_cell, eval_addOff, hsrc]
        simp only [v_def, eval, hi1]
        have : (eval σ src.off + m.toUInt64).toNat = Loc.base σ src + m := by
          rw [UInt64.toNat_add, toNat_toUInt64 _ (by omega)]
          unfold Loc.base at hs ⊢
          omega
        rw [this]
        unfold State.cell
        rw [← hτ1, State.arr_set, ka _ (Ne.symm nA)]
      refine ⟨⟨fun a ha => ?_, fun y hy => ?_⟩, fun j hj => ?_, fun k hk => ?_⟩
      · rw [State.arr_store, ite_eq_right (Ne.symm ha), ← hτ2, State.arr_set, ← hτ1, State.arr_set,
          ka a ha]
      · rw [State.get_store, ← hτ2, State.get_set_ne, ← hτ1, State.get_set_ne, kv y hy]
        · intro h; subst h
          rcases List.mem_append.1 hy with h | h
          · exact nis h
          · exact nid h
        · intro h; subst h
          rcases List.mem_append.1 hy with h | h
          · exact nxs h
          · exact nxd h
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [State.cell_store_self, hidx, ite_eq_left (by omega)]
        simp only [v_def, eval, hx, Nat.mul_one, Nat.add_zero]
      · rw [State.cell_store_self, hidx, ite_eq_right (by omega)]
        unfold State.cell
        rw [← hτ2, State.arr_set, ← hτ1, State.arr_set])
  obtain ⟨⟨k1, -⟩, k2, k3⟩ := key
  simp only [Nat.mul_one] at k2 k3
  refine ⟨k2, ?_, k3, k1⟩
  apply bytesOf_eq_of _ _ _ _ _ (size_bytesOf _ _ _ _)
  intro i hi
  rw [k2 i hi, bytesOf_get _ _ _ _ _ hi]

/-! ## encodeS -/

def encC (pfx : String) (t : Nat) : Var := pfx ++ "c" ++ toString t

/-- The coefficients of a group that meet byte `j`. -/
def encTerms (d j : Nat) : List Nat :=
  (List.range 8).filter (fun t => t * d < 8 * j + 8 ∧ 8 * j < t * d + d)

def encByte (pfx : String) (d j : Nat) : Exp :=
  orAll ((encTerms d j).map fun t => shiftL (v (encC pfx t)) (t * d) (8 * j)) &&& 0xFF

def encIdxS (pfx : String) (src : Loc) (t : Nat) : Exp := src.at ((v (pfx ++ "g") <<< 3) + cst t)

def encIdxD (pfx : String) (d : Nat) (dst : Loc) (j : Nat) : Exp :=
  dst.at (v (pfx ++ "g") * cst d + cst j)

theorem encodeS_eq (pfx : String) (d : Nat) (src dst : Loc) :
    encodeS pfx d src dst = forR (pfx ++ "g") 0 32 (block (
      (List.range 8).map (fun t => ld (encC pfx t) src.arr (encIdxS pfx src t)) ++
      (List.range d).map (fun j => st dst.arr (encIdxD pfx d dst j) (encByte pfx d j)))) := rfl

theorem testBit_255 (i : Nat) : (255 : Nat).testBit i = decide (i < 8) :=
  Nat.testBit_two_pow_sub_one 8 i

/-- Byte `j` of a group, bit by bit. -/
theorem encByte_testBit (pfx : String) (d j : Nat) (hd : d ≤ 12) (hj : j < d) (τ : State)
    (hx : ∀ t < 8, (τ.get (encC pfx t)).toNat < 2 ^ d) (i : Nat) :
    (eval τ (encByte pfx d j)).toNat.testBit i =
      (decide (i < 8) && (τ.get (encC pfx ((8 * j + i) / d))).toNat.testBit ((8 * j + i) % d)) := by
  unfold encByte
  simp only [Exp.and_def, Exp.ofNat_def, eval, BinOp.apply, UInt64.toNat_and, Nat.testBit_and]
  have h255 : (OfNat.ofNat 255 : Word).toNat.testBit i = decide (i < 8) := testBit_255 i
  rw [h255]
  by_cases hi : i < 8
  · have hd0 : 0 < d := by omega
    have hmemT : ∀ t ∈ encTerms d j, t < 8 ∧ t * d < 8 * j + 8 ∧ 8 * j < t * d + d := by
      intro t ht
      simp only [encTerms, List.mem_filter, List.mem_range, decide_eq_true_eq] at ht
      exact ⟨ht.1, ht.2⟩
    rw [testBit_orAll, List.any_map]
    rw [any_congr_mem _ _ (fun t => decide (t * d ≤ 8 * j + i) &&
      (τ.get (encC pfx t)).toNat.testBit (8 * j + i - t * d)) (fun t ht => by
        have := hmemT t ht
        simp only [Function.comp]
        rw [testBit_shiftL _ _ _ _ _ (by omega) (by omega) (by omega)]
        rfl)]
    have hdiv : (8 * j + i) / d < 8 := by
      rw [Nat.div_lt_iff_lt_mul hd0]; omega
    have hmul := Nat.div_mul_le_self (8 * j + i) d
    have hlt : 8 * j + i < (8 * j + i) / d * d + d := by
      have h1 := Nat.div_add_mod (8 * j + i) d
      have h2 := Nat.mod_lt (8 * j + i) hd0
      have h3 : d * ((8 * j + i) / d) = (8 * j + i) / d * d := Nat.mul_comm _ _
      omega
    rw [any_window _ d (8 * j + i) (fun t => (τ.get (encC pfx t)).toNat)
      (fun t ht => hx t (hmemT t ht).1) (by
        simp only [encTerms, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hdiv, by omega, by omega⟩)]
    simp [hi]
  · simp [hi]

/-- The names `encodeS pfx d src dst` needs apart. -/
structure EncodeNames (pfx : String) (src dst : Loc) : Prop where
  arrs : src.arr ≠ dst.arr
  loads : LoadsOK (encC pfx) (encIdxS pfx src) 8
  gs : pfx ++ "g" ∉ src.off.vars
  gd : pfx ++ "g" ∉ dst.off.vars
  cs : ∀ t < 8, encC pfx t ∉ src.off.vars
  cd : ∀ t < 8, encC pfx t ∉ dst.off.vars
  cg : ∀ t < 8, encC pfx t ≠ pfx ++ "g"

theorem toNat_add_lt (a b : Word) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_mul_lt (a b : Word) (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_shl3 (m : Nat) (hm : m < 2 ^ 60) : (m.toUInt64 <<< (3 : Word)).toNat = 8 * m := by
  rw [UInt64.toNat_shiftLeft, toNat_toUInt64 _ (by omega)]
  show m <<< 3 % 2 ^ 64 = 8 * m
  rw [Nat.shiftLeft_eq]; omega

theorem toNat_shl2 (m : Nat) (hm : m < 2 ^ 60) : (m.toUInt64 <<< (2 : Word)).toNat = 4 * m := by
  rw [UInt64.toNat_shiftLeft, toNat_toUInt64 _ (by omega)]
  show m <<< 2 % 2 ^ 64 = 4 * m
  rw [Nat.shiftLeft_eq]; omega

theorem mul_le_12 (m d : Nat) (hm : m < 64) (hd : d ≤ 12) : m * d ≤ 63 * 12 :=
  Nat.mul_le_mul (by omega) hd

/-- ByteEncode_d in the language: the `32d` cells at `dst` hold ByteEncode_d of the polynomial
at `src` (coefficients below `2^d`), one byte per cell; no other cell or array changes. -/
theorem run_encodeS (pfx : String) (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 12) (src dst : Loc)
    (hn : EncodeNames pfx src dst) (σ : State)
    (hs : Loc.base σ src + 256 < 2 ^ 64) (hdst : Loc.base σ dst + 32 * d < 2 ^ 64)
    (hF : ∀ i < 256, (σ.cell src.arr (Loc.base σ src + i)).toNat < 2 ^ d) :
    bytesOf (run (encodeS pfx d src dst) σ) dst.arr (Loc.base σ dst) (32 * d) =
      KemSpec.MLKEM.byteEncode d (polyOf σ src.arr (Loc.base σ src)) ∧
    IsBytes (run (encodeS pfx d src dst) σ) dst.arr (Loc.base σ dst) (32 * d) ∧
    (∀ k, (k < Loc.base σ dst ∨ Loc.base σ dst + 32 * d ≤ k) →
      (run (encodeS pfx d src dst) σ).cell dst.arr k = σ.cell dst.arr k) ∧
    (∀ a, a ≠ dst.arr → (run (encodeS pfx d src dst) σ).arr a = σ.arr a) := by
  obtain ⟨nA, nL, ngs, ngd, ncs, ncd, ncg⟩ := hn
  rw [encodeS_eq]
  let F := polyOf σ src.arr (Loc.base σ src)
  let os := Loc.base σ src
  let od := Loc.base σ dst
  obtain ⟨E1, E2⟩ := byteEncode_spec d F
  let xs := src.off.vars ++ dst.off.vars
  have key := run_groups (pfx ++ "g") 0 32 (block (
      (List.range 8).map (fun t => ld (encC pfx t) src.arr (encIdxS pfx src t)) ++
      (List.range d).map (fun j => st dst.arr (encIdxD pfx d dst j) (encByte pfx d j)))) σ 32 d od dst.arr
    (fun k => ((KemSpec.MLKEM.byteEncode d F)[k]!).toUInt64) (Keeps σ dst.arr xs) rfl rfl
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (by
      intro m hm τ ⟨ka, kv⟩
      have hmd := mul_le_12 m d (by omega) hd2
      generalize hτ1 : τ.set (pfx ++ "g") m.toUInt64 = τ1
      have hsrc : eval τ1 src.off = eval σ src.off := by
        rw [← hτ1, eval_set_of_not_mem _ _ _ _ ngs]
        exact eval_keep σ τ _ xs (fun y hy => List.mem_append_left _ hy) kv
      have hdst1 : eval τ1 dst.off = eval σ dst.off := by
        rw [← hτ1, eval_set_of_not_mem _ _ _ _ ngd]
        exact eval_keep σ τ _ xs (fun y hy => List.mem_append_right _ hy) kv
      have hg1 : τ1.get (pfx ++ "g") = m.toUInt64 := by rw [← hτ1, State.get_set_self]
      rw [run_block_append]
      generalize hτ2 : run (block ((List.range 8).map
        (fun t => ld (encC pfx t) src.arr (encIdxS pfx src t)))) τ1 = τ2
      obtain ⟨l1, l2, l3⟩ := hτ2 ▸ run_loads (encC pfx) src.arr (encIdxS pfx src) 8 nL τ1
      have hg2 : τ2.get (pfx ++ "g") = m.toUInt64 := by
        rw [l2 _ (fun t ht => ncg t ht), hg1]
      have hdst2 : eval τ2 dst.off = eval σ dst.off := by
        rw [← hdst1]
        exact eval_congr _ _ _ (fun y hy => l2 y (fun t ht h => ncd t ht (h ▸ hy)))
      -- the coefficients loaded
      have hc : ∀ t < 8, τ2.get (encC pfx t) = σ.cell src.arr (os + (8 * m + t)) := by
        intro t ht
        rw [l1 t ht]
        unfold encIdxS Loc.at
        rw [eval_addOff, hsrc]
        simp only [Exp.add_def, Exp.shl_def, Exp.ofNat_def, v_def, eval, BinOp.apply, cst, hg1]
        have : (eval σ src.off + (m.toUInt64 <<< 3 + t.toUInt64)).toNat = os + (8 * m + t) := by
          rw [toNat_add_lt, toNat_add_lt, toNat_shl3 _ (by omega), toNat_toUInt64 _ (by omega)]
          · rfl
          · rw [toNat_shl3 _ (by omega), toNat_toUInt64 _ (by omega)]; omega
          · rw [toNat_add_lt, toNat_shl3 _ (by omega), toNat_toUInt64 _ (by omega)]
            · show os + _ < _; omega
            · rw [toNat_shl3 _ (by omega), toNat_toUInt64 _ (by omega)]; omega
        rw [this]
        unfold State.cell
        rw [← hτ1, State.arr_set, ka _ nA]
      have hcF : ∀ t < 8, (τ2.get (encC pfx t)).toNat = F[8 * m + t]! := by
        intro t ht
        rw [hc t ht, polyOf_get _ _ _ _ (by omega)]
      -- the stores
      have hidx : ∀ j < d, (eval τ2 (encIdxD pfx d dst j)).toNat = od + (m * d + j) := by
        intro j hj
        unfold encIdxD Loc.at
        rw [eval_addOff, hdst2]
        simp only [Exp.add_def, Exp.mul_def, v_def, eval, BinOp.apply, cst, hg2]
        have h1 : (m.toUInt64 * d.toUInt64).toNat = m * d := by
          rw [toNat_mul_lt, toNat_toUInt64 _ (by omega), toNat_toUInt64 _ (by omega)]
          rw [toNat_toUInt64 _ (by omega), toNat_toUInt64 _ (by omega)]; omega
        rw [toNat_add_lt, toNat_add_lt, h1, toNat_toUInt64 _ (by omega)]
        · rfl
        · rw [h1, toNat_toUInt64 _ (by omega)]; omega
        · rw [toNat_add_lt, h1, toNat_toUInt64 _ (by omega)]
          · show od + _ < _
            have : m * d + j < 32 * d := by
              have : (m + 1) * d ≤ 32 * d := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at this; omega
            omega
          · rw [h1, toNat_toUInt64 _ (by omega)]; omega
      obtain ⟨s1, s2, s3, s4⟩ := run_stores dst.arr (encIdxD pfx d dst) (encByte pfx d) d τ2
        (fun i hi j hj hij => by rw [hidx i hi, hidx j hj]; omega)
      refine ⟨⟨fun a ha => ?_, fun y hy => ?_⟩, fun j hj => ?_, fun k hk => ?_⟩
      · show (run (stores dst.arr (encIdxD pfx d dst) (encByte pfx d) d) τ2).arr a = _
        rw [s3 a ha, l3, ← hτ1, State.arr_set, ka a ha]
      · show (run (stores dst.arr (encIdxD pfx d dst) (encByte pfx d) d) τ2).get y = _
        rw [s4, l2, ← hτ1, State.get_set_ne, kv y hy]
        · intro h; subst h
          rcases List.mem_append.1 hy with h | h
          · exact ngs h
          · exact ngd h
        · intro t ht h; subst h
          rcases List.mem_append.1 hy with h | h
          · exact ncs t ht h
          · exact ncd t ht h
      · show (run (stores dst.arr (encIdxD pfx d dst) (encByte pfx d) d) τ2).cell dst.arr _ = _
        have := s1 j hj
        rw [hidx j hj] at this
        rw [show od + m * d + j = od + (m * d + j) by omega, this]
        -- the byte's value
        have hJ : m * d + j < 32 * d := by
          have : (m + 1) * d ≤ 32 * d := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        apply UInt64.toNat_inj.1
        rw [UInt8.toNat_toUInt64]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [encByte_testBit pfx d j hd2 hj τ2 (fun t ht => by rw [hc t ht]; exact hF _ (by omega)) i,
          E2 _ hJ i]
        by_cases hi : i < 8
        · have hd0 : 0 < d := by omega
          have e1 : 8 * (m * d + j) + i = (8 * j + i) + (8 * m) * d := by
            rw [Nat.mul_add, ← Nat.mul_assoc]; omega
          have ht : (8 * j + i) / d < 8 := by rw [Nat.div_lt_iff_lt_mul hd0]; omega
          rw [e1, Nat.add_mul_div_right _ _ hd0, Nat.add_mul_mod_self_right, hcF _ ht,
            Nat.add_comm ((8 * j + i) / d)]
        · simp [hi]
      · show (run (stores dst.arr (encIdxD pfx d dst) (encByte pfx d) d) τ2).cell dst.arr k = _
        rw [s2 k (fun j hj h => by rw [hidx j hj] at h; omega)]
        unfold State.cell
        rw [l3, ← hτ1, State.arr_set])
  obtain ⟨⟨k1, -⟩, k2, k3⟩ := key
  refine ⟨?_, fun i hi => ?_, k3, k1⟩
  · apply bytesOf_eq_of _ _ _ _ _ E1
    intro i hi
    rw [k2 i hi, UInt8.toUInt8_toUInt64]
  · rw [k2 i hi, UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _

/-! ## Variables read by the generated expressions -/

theorem vars_addOff (o i : Exp) (y : Var) (h : y ∈ (addOff o i).vars) : y ∈ o.vars ∨ y ∈ i.vars := by
  unfold addOff at h
  split at h
  · exact Or.inr h
  · simp only [Exp.add_def, Exp.vars, List.mem_append] at h; exact h

theorem vars_foldl_or (es : List Exp) (acc : Exp) (y : Var) (h : y ∈ (es.foldl (· ||| ·) acc).vars) :
    y ∈ acc.vars ∨ ∃ e ∈ es, y ∈ e.vars := by
  induction es generalizing acc with
  | nil => exact Or.inl h
  | cons e es ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with h1 | ⟨e', he', h2⟩
    · simp only [Exp.or_def, Exp.vars, List.mem_append] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨e, List.mem_cons_self, h1⟩
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h2⟩

theorem vars_orAll (es : List Exp) (y : Var) (h : y ∈ (orAll es).vars) : ∃ e ∈ es, y ∈ e.vars := by
  cases es with
  | nil => simp [orAll, Exp.vars] at h
  | cons e es =>
    rcases vars_foldl_or es e y h with h1 | ⟨e', he', h2⟩
    · exact ⟨e, List.mem_cons_self, h1⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', h2⟩

theorem vars_foldl_add (es : List Exp) (acc : Exp) (y : Var) (h : y ∈ (es.foldl (· + ·) acc).vars) :
    y ∈ acc.vars ∨ ∃ e ∈ es, y ∈ e.vars := by
  induction es generalizing acc with
  | nil => exact Or.inl h
  | cons e es ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with h1 | ⟨e', he', h2⟩
    · simp only [Exp.add_def, Exp.vars, List.mem_append] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨e, List.mem_cons_self, h1⟩
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h2⟩

theorem vars_sumAll (es : List Exp) (y : Var) (h : y ∈ (sumAll es).vars) : ∃ e ∈ es, y ∈ e.vars := by
  cases es with
  | nil => simp [sumAll, Exp.vars] at h
  | cons e es =>
    rcases vars_foldl_add es e y h with h1 | ⟨e', he', h2⟩
    · exact ⟨e, List.mem_cons_self, h1⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', h2⟩

theorem vars_shiftL (e : Exp) (a b : Nat) (y : Var) (h : y ∈ (shiftL e a b).vars) : y ∈ e.vars := by
  unfold shiftL at h
  split at h
  · split at h
    · exact h
    · simp only [Exp.shl_def, cst, Exp.vars, List.mem_append] at h; simpa using h
  · simp only [Exp.shr_def, cst, Exp.vars, List.mem_append] at h; simpa using h

/-! ## Blocks of `x := E k; A[I k] := csubq(x)` -/

def stores2 (A : Arr) (x : Var) (I E : Nat → Exp) (n : Nat) : Stmt :=
  block ((List.range n).map fun k => block [x ::= E k, st A (I k) (csubqE (v x))])

theorem run_stores2 (A : Arr) (x : Var) (I E : Nat → Exp) (n : Nat) (σ : State)
    (hx : ∀ k < n, x ∉ (I k).vars ∧ x ∉ (E k).vars)
    (hI : ∀ i < n, ∀ j < n, i ≠ j → (eval σ (I i)).toNat ≠ (eval σ (I j)).toNat) :
    (∀ k < n, (run (stores2 A x I E n) σ).cell A (eval σ (I k)).toNat = csubqW (eval σ (E k))) ∧
    (∀ j, (∀ k < n, (eval σ (I k)).toNat ≠ j) → (run (stores2 A x I E n) σ).cell A j = σ.cell A j) ∧
    (∀ b, b ≠ A → (run (stores2 A x I E n) σ).arr b = σ.arr b) ∧
    (∀ y, y ≠ x → (run (stores2 A x I E n) σ).get y = σ.get y) := by
  have key : ∀ m ≤ n,
      (∀ k < m, (run (stores2 A x I E m) σ).cell A (eval σ (I k)).toNat = csubqW (eval σ (E k))) ∧
      (∀ j, (∀ k < m, (eval σ (I k)).toNat ≠ j) → (run (stores2 A x I E m) σ).cell A j = σ.cell A j) ∧
      (∀ b, b ≠ A → (run (stores2 A x I E m) σ).arr b = σ.arr b) ∧
      (∀ y, y ≠ x → (run (stores2 A x I E m) σ).get y = σ.get y) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun k hk => absurd hk (by omega), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (by omega)
      have hrun : run (stores2 A x I E (m + 1)) σ =
          run (block [x ::= E m, st A (I m) (csubqE (v x))]) (run (stores2 A x I E m) σ) :=
        run_block_map_succ (fun k => block [x ::= E k, st A (I k) (csubqE (v x))]) m σ
      rw [hrun]
      generalize run (stores2 A x I E m) σ = τ at ih1 ih2 ih3 ih4
      have hE : eval τ (E m) = eval σ (E m) :=
        eval_congr _ _ _ (fun y hy => ih4 y (fun h => (hx m (by omega)).2 (h ▸ hy)))
      have hIm : eval (τ.set x (eval τ (E m))) (I m) = eval σ (I m) := by
        rw [eval_set_of_not_mem _ _ _ _ (hx m (by omega)).1]
        exact eval_congr _ _ _ (fun y hy => ih4 y (fun h => (hx m (by omega)).1 (h ▸ hy)))
      simp only [run_block_cons, run_block_nil, run, st, block]
      rw [hIm, eval_csubqE]
      simp only [v_def, eval, State.get_set_self, hE]
      refine ⟨fun k hk => ?_, fun j hj => ?_, fun b hb => ?_, fun y hy => ?_⟩
      · rw [State.cell_store_self]
        by_cases hkm : k = m
        · subst hkm; simp
        · rw [ite_eq_right (hI k (by omega) m (by omega) hkm), State.cell_set]
          exact ih1 k (by omega)
      · rw [State.cell_store_self, ite_eq_right (fun h => hj m (by omega) h.symm), State.cell_set]
        exact ih2 j (fun k hk => hj k (by omega))
      · rw [State.arr_store, ite_eq_right (Ne.symm hb), State.arr_set]; exact ih3 b hb
      · rw [State.get_store, State.get_set_ne _ _ _ _ (Ne.symm hy)]; exact ih4 y hy
  exact key n (Nat.le_refl n)

/-! ## decodeS -/

def decB (pfx : String) (j : Nat) : Var := pfx ++ "b" ++ toString j

/-- The bytes of a group that meet coefficient `t`. -/
def decBytes (d t : Nat) : List Nat :=
  (List.range d).filter (fun j => t * d < 8 * j + 8 ∧ 8 * j < t * d + d)

def decCoef (pfx : String) (d t : Nat) : Exp :=
  orAll ((decBytes d t).map fun j => shiftL (v (decB pfx j)) (8 * j) (t * d)) &&& cst (2 ^ d - 1)

def decIdxS (pfx : String) (d : Nat) (src : Loc) (j : Nat) : Exp :=
  src.at (v (pfx ++ "g") * cst d + cst j)

def decIdxD (pfx : String) (dst : Loc) (t : Nat) : Exp := dst.at ((v (pfx ++ "g") <<< 3) + cst t)

def decStore (pfx : String) (d : Nat) (dst : Loc) (t : Nat) : Stmt :=
  if d = 12 then
    block [pfx ++ "x" ::= decCoef pfx d t, st dst.arr (decIdxD pfx dst t) (csubqE (v (pfx ++ "x")))]
  else st dst.arr (decIdxD pfx dst t) (decCoef pfx d t)

theorem decodeS_eq (pfx : String) (d : Nat) (src dst : Loc) :
    decodeS pfx d src dst = forR (pfx ++ "g") 0 32 (block (
      (List.range d).map (fun j => ld (decB pfx j) src.arr (decIdxS pfx d src j)) ++
      (List.range 8).map (decStore pfx d dst))) := rfl

/-- Coefficient `t` of a group, bit by bit. -/
theorem decCoef_testBit (pfx : String) (d t : Nat) (hd1 : 1 ≤ d) (hd : d ≤ 12) (ht : t < 8)
    (τ : State) (hx : ∀ j < d, (τ.get (decB pfx j)).toNat < 256) (i : Nat) :
    (eval τ (decCoef pfx d t)).toNat.testBit i =
      (decide (i < d) && (τ.get (decB pfx ((t * d + i) / 8))).toNat.testBit ((t * d + i) % 8)) := by
  unfold decCoef
  simp only [Exp.and_def, cst, eval, BinOp.apply, UInt64.toNat_and, Nat.testBit_and]
  rw [toNat_mask d (by omega), Nat.testBit_two_pow_sub_one]
  by_cases hi : i < d
  · have hmemB : ∀ j ∈ decBytes d t, j < d ∧ t * d < 8 * j + 8 ∧ 8 * j < t * d + d := by
      intro j hj
      simp only [decBytes, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
      exact ⟨hj.1, hj.2⟩
    rw [testBit_orAll, List.any_map]
    rw [any_congr_mem _ _ (fun j => decide (j * 8 ≤ t * d + i) &&
      (τ.get (decB pfx j)).toNat.testBit (t * d + i - j * 8)) (fun j hj => by
        have := hmemB j hj
        simp only [Function.comp]
        rw [testBit_shiftL _ _ _ _ _ (by omega) (by omega) (by omega), Nat.mul_comm 8 j]
        rfl)]
    have htd : t * d ≤ 7 * d := Nat.mul_le_mul_right _ (by omega)
    rw [any_window _ 8 (t * d + i) (fun j => (τ.get (decB pfx j)).toNat)
      (fun j hj => hx j (hmemB j hj).1) (by
        simp only [decBytes, List.mem_filter, List.mem_range, decide_eq_true_eq]
        refine ⟨by omega, by omega, by omega⟩)]
    simp [hi]
  · simp [hi]

/-- The names `decodeS pfx d src dst` needs apart. -/
structure DecodeNames (pfx : String) (d : Nat) (src dst : Loc) : Prop where
  arrs : src.arr ≠ dst.arr
  loads : LoadsOK (decB pfx) (decIdxS pfx d src) d
  gs : pfx ++ "g" ∉ src.off.vars
  gd : pfx ++ "g" ∉ dst.off.vars
  bs : ∀ j < d, decB pfx j ∉ src.off.vars
  bd : ∀ j < d, decB pfx j ∉ dst.off.vars
  bg : ∀ j < d, decB pfx j ≠ pfx ++ "g"
  xs : pfx ++ "x" ∉ src.off.vars
  xd : pfx ++ "x" ∉ dst.off.vars
  xg : pfx ++ "x" ≠ pfx ++ "g"
  xb : ∀ j < d, decB pfx j ≠ pfx ++ "x"

theorem decode_mod_pos (d : Nat) : 0 < (if d < 12 then 2 ^ d else KemSpec.MLKEM.q) := by
  split
  · exact Nat.two_pow_pos _
  · decide

theorem decode_mod_le (d : Nat) (hd : d ≤ 12) : (if d < 12 then 2 ^ d else KemSpec.MLKEM.q) ≤ 4096 := by
  split
  · have : 2 ^ d ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) hd
    simpa using this
  · decide

/-- ByteDecode_d in the language: the polynomial at `dst` is ByteDecode_d of the `32d` bytes at
`src`, with coefficients below `2^d` (`d < 12`) or `q` (`d = 12`); no other cell or array
changes. -/
theorem run_decodeS (pfx : String) (d : Nat) (hd1 : 1 ≤ d) (hd2 : d ≤ 12) (src dst : Loc)
    (hn : DecodeNames pfx d src dst) (σ : State)
    (hs : Loc.base σ src + 32 * d < 2 ^ 64) (hdst : Loc.base σ dst + 256 < 2 ^ 64)
    (hB : IsBytes σ src.arr (Loc.base σ src) (32 * d)) :
    polyOf (run (decodeS pfx d src dst) σ) dst.arr (Loc.base σ dst) =
      KemSpec.MLKEM.byteDecode d (bytesOf σ src.arr (Loc.base σ src) (32 * d)) ∧
    (∀ i < 256, ((run (decodeS pfx d src dst) σ).cell dst.arr (Loc.base σ dst + i)).toNat <
      (if d < 12 then 2 ^ d else KemSpec.MLKEM.q)) ∧
    (∀ k, (k < Loc.base σ dst ∨ Loc.base σ dst + 256 ≤ k) →
      (run (decodeS pfx d src dst) σ).cell dst.arr k = σ.cell dst.arr k) ∧
    (∀ a, a ≠ dst.arr → (run (decodeS pfx d src dst) σ).arr a = σ.arr a) := by
  obtain ⟨nA, nL, ngs, ngd, nbs, nbd, nbg, nxs, nxd, nxg, nxb⟩ := hn
  rw [decodeS_eq]
  let os := Loc.base σ src
  let od := Loc.base σ dst
  let B := bytesOf σ src.arr os (32 * d)
  have hBs : B.size = 32 * d := size_bytesOf _ _ _ _
  obtain ⟨D1, D2⟩ := KemImpl.Correct.Codec.byteDecode_spec d B
  obtain ⟨-, T2⟩ := bytesToBits_spec B
  let xs := src.off.vars ++ dst.off.vars
  have hpos := decode_mod_pos d
  have hle := decode_mod_le d hd2
  have hDlt : ∀ i < 256, (KemSpec.MLKEM.byteDecode d B)[i]! < (if d < 12 then 2 ^ d else KemSpec.MLKEM.q) := by
    intro i hi; rw [D2 i hi]; exact Nat.mod_lt _ hpos
  have key := run_groups (pfx ++ "g") 0 32 (block (
      (List.range d).map (fun j => ld (decB pfx j) src.arr (decIdxS pfx d src j)) ++
      (List.range 8).map (decStore pfx d dst))) σ 32 8 od dst.arr
    (fun k => ((KemSpec.MLKEM.byteDecode d B)[k]!).toUInt64) (Keeps σ dst.arr xs) rfl rfl
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (by
      intro m hm τ ⟨ka, kv⟩
      have hmd : m * d ≤ 31 * d := Nat.mul_le_mul_right _ (by omega)
      generalize hτ1 : τ.set (pfx ++ "g") m.toUInt64 = τ1
      have hsrc : eval τ1 src.off = eval σ src.off := by
        rw [← hτ1, eval_set_of_not_mem _ _ _ _ ngs]
        exact eval_keep σ τ _ xs (fun y hy => List.mem_append_left _ hy) kv
      have hdst1 : eval τ1 dst.off = eval σ dst.off := by
        rw [← hτ1, eval_set_of_not_mem _ _ _ _ ngd]
        exact eval_keep σ τ _ xs (fun y hy => List.mem_append_right _ hy) kv
      have hg1 : τ1.get (pfx ++ "g") = m.toUInt64 := by rw [← hτ1, State.get_set_self]
      rw [run_block_append]
      generalize hτ2 : run (block ((List.range d).map
        (fun j => ld (decB pfx j) src.arr (decIdxS pfx d src j)))) τ1 = τ2
      obtain ⟨l1, l2, l3⟩ := hτ2 ▸ run_loads (decB pfx) src.arr (decIdxS pfx d src) d nL τ1
      have hg2 : τ2.get (pfx ++ "g") = m.toUInt64 := by
        rw [l2 _ (fun j hj => nbg j hj), hg1]
      have hdst2 : eval τ2 dst.off = eval σ dst.off := by
        rw [← hdst1]
        exact eval_congr _ _ _ (fun y hy => l2 y (fun j hj h => nbd j hj (h ▸ hy)))
      -- the bytes loaded
      have hb : ∀ j < d, τ2.get (decB pfx j) = σ.cell src.arr (os + (m * d + j)) := by
        intro j hj
        rw [l1 j hj]
        unfold decIdxS Loc.at
        rw [eval_addOff, hsrc]
        simp only [Exp.add_def, Exp.mul_def, v_def, eval, BinOp.apply, cst, hg1]
        have h1 : (m.toUInt64 * d.toUInt64).toNat = m * d := by
          rw [toNat_mul_lt, toNat_toUInt64 _ (by omega), toNat_toUInt64 _ (by omega)]
          rw [toNat_toUInt64 _ (by omega), toNat_toUInt64 _ (by omega)]; omega
        have : (eval σ src.off + (m.toUInt64 * d.toUInt64 + j.toUInt64)).toNat = os + (m * d + j) := by
          rw [toNat_add_lt, toNat_add_lt, h1, toNat_toUInt64 _ (by omega)]
          · rfl
          · rw [h1, toNat_toUInt64 _ (by omega)]; omega
          · rw [toNat_add_lt, h1, toNat_toUInt64 _ (by omega)]
            · show os + _ < _; omega
            · rw [h1, toNat_toUInt64 _ (by omega)]; omega
        rw [this]
        unfold State.cell
        rw [← hτ1, State.arr_set, ka _ nA]
      have hb256 : ∀ j < d, (τ2.get (decB pfx j)).toNat < 256 := by
        intro j hj; rw [hb j hj]; exact hB _ (by omega)
      have hbB : ∀ j < d, (τ2.get (decB pfx j)).toNat = (B[m * d + j]!).toNat := by
        intro j hj
        rw [bytesOf_get _ _ _ _ _ (by omega), UInt64.toNat_toUInt8, hb j hj]
        exact (Nat.mod_eq_of_lt (hB _ (by omega))).symm
      -- the coefficients
      have hval : ∀ t < 8, (eval τ2 (decCoef pfx d t)).toNat =
          bitsVal (fun k => (KemSpec.MLKEM.bytesToBits B)[k]!) ((8 * m + t) * d) d := by
        intro t ht
        apply Nat.eq_of_testBit_eq
        intro i
        rw [decCoef_testBit pfx d t hd1 hd2 ht τ2 hb256 i, testBit_bitsVal]
        by_cases hi : i < d
        · have htd : t * d ≤ 7 * d := Nat.mul_le_mul_right _ (by omega)
          have e1 : (8 * m + t) * d = 8 * (m * d) + t * d := by rw [Nat.add_mul, Nat.mul_assoc]
          rw [T2 _ (by rw [hBs, e1]; omega), e1, hbB _ (by omega)]
          simp only [hi, decide_true, Bool.true_and]
          have e2 : (8 * (m * d) + t * d + i) / 8 = m * d + (t * d + i) / 8 := by omega
          have e3 : (8 * (m * d) + t * d + i) % 8 = (t * d + i) % 8 := by omega
          rw [e2, e3]
        · simp [hi]
      have hidx : ∀ t < 8, (eval τ2 (decIdxD pfx dst t)).toNat = od + (8 * m + t) := by
        intro t ht
        unfold decIdxD Loc.at
        rw [eval_addOff, hdst2]
        simp only [Exp.add_def, Exp.shl_def, Exp.ofNat_def, v_def, eval, BinOp.apply, cst, hg2]
        rw [toNat_add_lt, toNat_add_lt, toNat_shl3 _ (by omega), toNat_toUInt64 _ (by omega)]
        · rfl
        · rw [toNat_shl3 _ (by omega), toNat_toUInt64 _ (by omega)]; omega
        · rw [toNat_add_lt, toNat_shl3 _ (by omega), toNat_toUInt64 _ (by omega)]
          · show od + _ < _; omega
          · rw [toNat_shl3 _ (by omega), toNat_toUInt64 _ (by omega)]; omega
      have hdist : ∀ i < 8, ∀ j < 8, i ≠ j →
          (eval τ2 (decIdxD pfx dst i)).toNat ≠ (eval τ2 (decIdxD pfx dst j)).toNat := by
        intro i hi j hj hij; rw [hidx i hi, hidx j hj]; omega
      -- what the stores leave
      have finish : ∀ τ3 : State,
          (∀ t < 8, (τ3.cell dst.arr (od + (8 * m + t))).toNat =
            (KemSpec.MLKEM.byteDecode d B)[8 * m + t]!) →
          (∀ k, (∀ t < 8, od + (8 * m + t) ≠ k) → τ3.cell dst.arr k = τ2.cell dst.arr k) →
          (∀ a, a ≠ dst.arr → τ3.arr a = τ2.arr a) →
          (∀ y, y ≠ pfx ++ "x" → τ3.get y = τ2.get y) →
          Keeps σ dst.arr xs τ3 ∧
          (∀ j < 8, τ3.cell dst.arr (od + m * 8 + j) =
            ((KemSpec.MLKEM.byteDecode d B)[m * 8 + j]!).toUInt64) ∧
          (∀ k, (k < od + m * 8 ∨ od + m * 8 + 8 ≤ k) → τ3.cell dst.arr k = τ.cell dst.arr k) := by
        intro τ3 c1 c2 c3 c4
        refine ⟨⟨fun a ha => ?_, fun y hy => ?_⟩, fun j hj => ?_, fun k hk => ?_⟩
        · rw [c3 a ha, l3, ← hτ1, State.arr_set, ka a ha]
        · have hyx : y ≠ pfx ++ "x" := by
            intro h; subst h
            rcases List.mem_append.1 hy with h | h
            · exact nxs h
            · exact nxd h
          rw [c4 y hyx, l2, ← hτ1, State.get_set_ne, kv y hy]
          · intro h; subst h
            rcases List.mem_append.1 hy with h | h
            · exact ngs h
            · exact ngd h
          · intro j hj h; subst h
            rcases List.mem_append.1 hy with h | h
            · exact nbs j hj h
            · exact nbd j hj h
        · apply UInt64.toNat_inj.1
          rw [show od + m * 8 + j = od + (8 * m + j) by omega, c1 j hj,
            show m * 8 + j = 8 * m + j by omega,
            toNat_toUInt64 _ (by have := hDlt (8 * m + j) (by omega); omega)]
        · rw [c2 k (fun t ht h => by omega)]
          unfold State.cell
          rw [l3, ← hτ1, State.arr_set]
      by_cases h12 : d = 12
      · have e : (List.range 8).map (decStore pfx d dst) = (List.range 8).map (fun t =>
            block [pfx ++ "x" ::= decCoef pfx d t,
              st dst.arr (decIdxD pfx dst t) (csubqE (v (pfx ++ "x")))]) :=
          congrArg (List.map · (List.range 8)) (funext fun t => ite_eq_left h12)
        rw [e]
        obtain ⟨s1, s2, s3, s4⟩ := run_stores2 dst.arr (pfx ++ "x") (decIdxD pfx dst) (decCoef pfx d) 8 τ2
          (fun t ht => ⟨fun h => by
              rcases vars_addOff _ _ _ h with h | h
              · exact nxd h
              · simp [Exp.vars, cst] at h <;> exact nxg h,
            fun h => by
              simp only [decCoef, Exp.and_def, cst, Exp.vars, List.append_nil] at h
              obtain ⟨e, he, hy⟩ := vars_orAll _ _ h
              obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
              have hjd : j < d := by
                simp only [decBytes, List.mem_filter, List.mem_range] at hj; exact hj.1
              have := vars_shiftL _ _ _ _ hy
              simp only [v_def, Exp.vars, List.mem_singleton] at this
              exact nxb j hjd this.symm⟩) hdist
        apply finish _ (fun t ht => ?_) (fun k hk => s2 k (fun t ht h => hk t ht (by rw [← h, hidx t ht])))
          s3 s4
        have := s1 t ht
        rw [hidx t ht] at this
        rw [this, csubqW_spec _ (by
          rw [hval t ht]
          have := bitsVal_lt (fun k => (KemSpec.MLKEM.bytesToBits B)[k]!) ((8 * m + t) * d) d
          rw [h12] at this ⊢; simp at this; simp [q]; omega), hval t ht, D2 _ (by omega)]
        simp [h12, KemSpec.MLKEM.q, q]
      · have e : (List.range 8).map (decStore pfx d dst) = (List.range 8).map (fun t =>
            st dst.arr (decIdxD pfx dst t) (decCoef pfx d t)) :=
          congrArg (List.map · (List.range 8)) (funext fun t => ite_eq_right h12)
        rw [e]
        obtain ⟨s1, s2, s3, s4⟩ := run_stores dst.arr (decIdxD pfx dst) (decCoef pfx d) 8 τ2 hdist
        apply finish _ (fun t ht => ?_) (fun k hk => s2 k (fun t ht h => hk t ht (by rw [← h, hidx t ht])))
          s3 (fun y _ => s4 y)
        have := s1 t ht
        rw [hidx t ht] at this
        rw [this, hval t ht, D2 _ (by omega), ite_eq_left (show d < 12 by omega)]
        exact (Nat.mod_eq_of_lt (bitsVal_lt _ _ _)).symm)
  obtain ⟨⟨k1, -⟩, k2, k3⟩ := key
  generalize run (forR (pfx ++ "g") 0 32 (block (
      (List.range d).map (fun j => ld (decB pfx j) src.arr (decIdxS pfx d src j)) ++
      (List.range 8).map (decStore pfx d dst)))) σ = R at k1 k2 k3 ⊢
  have hcell : ∀ i < 256, (R.cell dst.arr (od + i)).toNat = (KemSpec.MLKEM.byteDecode d B)[i]! := by
    intro i hi
    rw [k2 i hi, toNat_toUInt64 _ (by have := hDlt i hi; omega)]
  refine ⟨polyOf_eq_of _ _ _ _ D1 hcell, fun i hi => ?_, k3, k1⟩
  rw [hcell i hi]; exact hDlt i hi

/-! ## cbdS -/

/-- The `η` bytes of a group as one word. -/
def cbdW (pfx : String) (η : Nat) : Exp :=
  orAll ((List.range η).map fun j => shiftL (v (decB pfx j)) (8 * j) 0)

def cbdBit (pfx : String) (i : Nat) : Exp := (v (pfx ++ "w") >>> cst i) &&& 1

def cbdSum (pfx : String) (η lo : Nat) : Exp := sumAll ((List.range η).map fun j => cbdBit pfx (lo + j))

def cbdU (pfx : String) (η t : Nat) : Exp := cbdSum pfx η (2 * η * t) + qE - cbdSum pfx η (2 * η * t + η)

def cbdIdxD (pfx : String) (dst : Loc) (t : Nat) : Exp := dst.at ((v (pfx ++ "g") <<< 2) + cst t)

theorem cbdS_eq (pfx : String) (η : Nat) (src dst : Loc) :
    cbdS pfx η src dst = forR (pfx ++ "g") 0 64 (block (
      (List.range η).map (fun j => ld (decB pfx j) src.arr (decIdxS pfx η src j)) ++
      [pfx ++ "w" ::= cbdW pfx η] ++
      (List.range 4).map (fun t => block [pfx ++ "u" ::= cbdU pfx η t,
        st dst.arr (cbdIdxD pfx dst t) (csubqE (v (pfx ++ "u")))]))) := rfl

theorem cbdW_testBit (pfx : String) (η : Nat) (hη : η ≤ 3) (τ : State)
    (hx : ∀ j < η, (τ.get (decB pfx j)).toNat < 256) (i : Nat) (hi : i < 8 * η) :
    (eval τ (cbdW pfx η)).toNat.testBit i = (τ.get (decB pfx (i / 8))).toNat.testBit (i % 8) := by
  unfold cbdW
  rw [testBit_orAll, List.any_map]
  rw [any_congr_mem _ _ (fun j => decide (j * 8 ≤ i) &&
    (τ.get (decB pfx j)).toNat.testBit (i - j * 8)) (fun j hj => by
      have := List.mem_range.1 hj
      simp only [Function.comp]
      rw [testBit_shiftL _ _ _ _ _ (by omega) (by omega) (by omega), Nat.mul_comm 8 j, Nat.zero_add]
      rfl)]
  exact any_window _ 8 i (fun j => (τ.get (decB pfx j)).toNat)
    (fun j hj => hx j (List.mem_range.1 hj)) (List.mem_range.2 (by omega))

theorem cbdBit_val (pfx : String) (τ : State) (k : Nat) (hk : k < 64) :
    (eval τ (cbdBit pfx k)).toNat = if (τ.get (pfx ++ "w")).toNat.testBit k then 1 else 0 := by
  unfold cbdBit
  simp only [Exp.and_def, Exp.shr_def, Exp.ofNat_def, cst, v_def, eval, BinOp.apply]
  exact toNat_bit _ k hk

theorem sum_map_le (l : List Nat) (f : Nat → Nat) (h : ∀ a ∈ l, f a ≤ 1) : (l.map f).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a List.mem_cons_self
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

theorem cbdSum_val (pfx : String) (η lo : Nat) (_hη : η ≤ 3) (hlo : lo + η ≤ 64) (τ : State) :
    (eval τ (cbdSum pfx η lo)).toNat =
      ((List.range η).map fun j => if (τ.get (pfx ++ "w")).toNat.testBit (lo + j) then 1 else 0).sum := by
  have e : ((List.range η).map fun j => cbdBit pfx (lo + j)).map (fun e => (eval τ e).toNat) =
      (List.range η).map fun j => if (τ.get (pfx ++ "w")).toNat.testBit (lo + j) then 1 else 0 := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    have := List.mem_range.1 hj
    exact cbdBit_val pfx τ _ (by omega)
  have hle : ((List.range η).map fun j => if (τ.get (pfx ++ "w")).toNat.testBit (lo + j) then 1 else 0).sum ≤ η := by
    have := sum_map_le (List.range η) (fun j => if (τ.get (pfx ++ "w")).toNat.testBit (lo + j) then 1 else 0)
      (fun a _ => by split <;> omega)
    simpa using this
  unfold cbdSum
  rw [toNat_sumAll _ _ (by rw [e]; omega), e]

theorem cbdSum_le (pfx : String) (η lo : Nat) (hη : η ≤ 3) (hlo : lo + η ≤ 64) (τ : State) :
    (eval τ (cbdSum pfx η lo)).toNat ≤ η := by
  rw [cbdSum_val pfx η lo hη hlo τ]
  have := sum_map_le (List.range η) (fun j => if (τ.get (pfx ++ "w")).toNat.testBit (lo + j) then 1 else 0)
    (fun a _ => by split <;> omega)
  simpa using this

theorem cbdU_val (pfx : String) (η t : Nat) (hη : η ≤ 3) (ht : t < 4) (τ : State) :
    (eval τ (cbdU pfx η t)).toNat =
      (eval τ (cbdSum pfx η (2 * η * t))).toNat + 3329 - (eval τ (cbdSum pfx η (2 * η * t + η))).toNat := by
  have h2t : 2 * η * t ≤ 18 := by
    have : η * t ≤ 3 * 3 := Nat.mul_le_mul hη (by omega)
    rw [Nat.mul_assoc]; omega
  have hx := cbdSum_le pfx η (2 * η * t) hη (by omega) τ
  have hy := cbdSum_le pfx η (2 * η * t + η) hη (by omega) τ
  unfold cbdU
  simp only [Exp.add_def, Exp.sub_def, qE, eval, BinOp.apply]
  rw [UInt64.toNat_sub_of_le, toNat_add_lt]
  · rfl
  · show _ + 3329 < _; omega
  · rw [UInt64.le_iff_toNat_le, toNat_add_lt]
    · show _ ≤ _ + 3329; omega
    · show _ + 3329 < _; omega

/-- The names `cbdS pfx η src dst` needs apart. -/
structure CbdNames (pfx : String) (η : Nat) (src dst : Loc) : Prop where
  arrs : src.arr ≠ dst.arr
  loads : LoadsOK (decB pfx) (decIdxS pfx η src) η
  gs : pfx ++ "g" ∉ src.off.vars
  gd : pfx ++ "g" ∉ dst.off.vars
  bs : ∀ j < η, decB pfx j ∉ src.off.vars
  bd : ∀ j < η, decB pfx j ∉ dst.off.vars
  bg : ∀ j < η, decB pfx j ≠ pfx ++ "g"
  bw : ∀ j < η, decB pfx j ≠ pfx ++ "w"
  ws : pfx ++ "w" ∉ src.off.vars
  wd : pfx ++ "w" ∉ dst.off.vars
  us : pfx ++ "u" ∉ src.off.vars
  ud : pfx ++ "u" ∉ dst.off.vars

/-- SamplePolyCBD_η in the language (`η ≤ 3`, so η = 2 and η = 3): the polynomial at `dst` is
SamplePolyCBD_η of the `64η` bytes at `src`, with coefficients below `q`; no other cell or array
changes. -/
theorem run_cbdS (pfx : String) (η : Nat) (hη : η ≤ 3) (src dst : Loc)
    (hn : CbdNames pfx η src dst) (σ : State)
    (hs : Loc.base σ src + 64 * η < 2 ^ 64) (hdst : Loc.base σ dst + 256 < 2 ^ 64)
    (hB : IsBytes σ src.arr (Loc.base σ src) (64 * η)) :
    polyOf (run (cbdS pfx η src dst) σ) dst.arr (Loc.base σ dst) =
      KemSpec.MLKEM.samplePolyCBD η (bytesOf σ src.arr (Loc.base σ src) (64 * η)) ∧
    IsCoeffs (run (cbdS pfx η src dst) σ) dst.arr (Loc.base σ dst) ∧
    (∀ k, (k < Loc.base σ dst ∨ Loc.base σ dst + 256 ≤ k) →
      (run (cbdS pfx η src dst) σ).cell dst.arr k = σ.cell dst.arr k) ∧
    (∀ a, a ≠ dst.arr → (run (cbdS pfx η src dst) σ).arr a = σ.arr a) := by
  obtain ⟨nA, nL, ngs, ngd, nbs, nbd, nbg, nbw, nws, nwd, nus, nud⟩ := hn
  have nwg : pfx ++ "w" ≠ pfx ++ "g" := pfx_ne _ _ _ (by decide)
  have nug : pfx ++ "u" ≠ pfx ++ "g" := pfx_ne _ _ _ (by decide)
  have nuw : pfx ++ "u" ≠ pfx ++ "w" := pfx_ne _ _ _ (by decide)
  rw [cbdS_eq]
  let os := Loc.base σ src
  let od := Loc.base σ dst
  let B := bytesOf σ src.arr os (64 * η)
  have hBs : B.size = 64 * η := size_bytesOf _ _ _ _
  obtain ⟨C1, C2⟩ := samplePolyCBD_spec η B
  obtain ⟨-, T2⟩ := bytesToBits_spec B
  let xs := src.off.vars ++ dst.off.vars
  have hClt : ∀ i < 256, (KemSpec.MLKEM.samplePolyCBD η B)[i]! < KemSpec.MLKEM.q := by
    intro i hi; rw [C2 i hi]; exact Nat.mod_lt _ (by decide)
  have key := run_groups (pfx ++ "g") 0 64 (block (
      (List.range η).map (fun j => ld (decB pfx j) src.arr (decIdxS pfx η src j)) ++
      [pfx ++ "w" ::= cbdW pfx η] ++
      (List.range 4).map (fun t => block [pfx ++ "u" ::= cbdU pfx η t,
        st dst.arr (cbdIdxD pfx dst t) (csubqE (v (pfx ++ "u")))]))) σ 64 4 od dst.arr
    (fun k => ((KemSpec.MLKEM.samplePolyCBD η B)[k]!).toUInt64) (Keeps σ dst.arr xs) rfl rfl
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (by
      intro m hm τ ⟨ka, kv⟩
      have hmη : m * η ≤ 63 * η := Nat.mul_le_mul_right _ (by omega)
      generalize hτ1 : τ.set (pfx ++ "g") m.toUInt64 = τ1
      have hsrc : eval τ1 src.off = eval σ src.off := by
        rw [← hτ1, eval_set_of_not_mem _ _ _ _ ngs]
        exact eval_keep σ τ _ xs (fun y hy => List.mem_append_left _ hy) kv
      have hdst1 : eval τ1 dst.off = eval σ dst.off := by
        rw [← hτ1, eval_set_of_not_mem _ _ _ _ ngd]
        exact eval_keep σ τ _ xs (fun y hy => List.mem_append_right _ hy) kv
      have hg1 : τ1.get (pfx ++ "g") = m.toUInt64 := by rw [← hτ1, State.get_set_self]
      rw [run_block_append, run_block_append]
      generalize hτ2 : run (block ((List.range η).map
        (fun j => ld (decB pfx j) src.arr (decIdxS pfx η src j)))) τ1 = τ2
      obtain ⟨l1, l2, l3⟩ := hτ2 ▸ run_loads (decB pfx) src.arr (decIdxS pfx η src) η nL τ1
      -- the bytes loaded
      have hb : ∀ j < η, τ2.get (decB pfx j) = σ.cell src.arr (os + (m * η + j)) := by
        intro j hj
        rw [l1 j hj]
        unfold decIdxS Loc.at
        rw [eval_addOff, hsrc]
        simp only [Exp.add_def, Exp.mul_def, v_def, eval, BinOp.apply, cst, hg1]
        have h1 : (m.toUInt64 * η.toUInt64).toNat = m * η := by
          rw [toNat_mul_lt, toNat_toUInt64 _ (by omega), toNat_toUInt64 _ (by omega)]
          rw [toNat_toUInt64 _ (by omega), toNat_toUInt64 _ (by omega)]; omega
        have : (eval σ src.off + (m.toUInt64 * η.toUInt64 + j.toUInt64)).toNat = os + (m * η + j) := by
          rw [toNat_add_lt, toNat_add_lt, h1, toNat_toUInt64 _ (by omega)]
          · rfl
          · rw [h1, toNat_toUInt64 _ (by omega)]; omega
          · rw [toNat_add_lt, h1, toNat_toUInt64 _ (by omega)]
            · show os + _ < _; omega
            · rw [h1, toNat_toUInt64 _ (by omega)]; omega
        rw [this]
        unfold State.cell
        rw [← hτ1, State.arr_set, ka _ nA]
      have hb256 : ∀ j < η, (τ2.get (decB pfx j)).toNat < 256 := by
        intro j hj; rw [hb j hj]; exact hB _ (by omega)
      have hbB : ∀ j < η, (τ2.get (decB pfx j)).toNat = (B[m * η + j]!).toNat := by
        intro j hj
        rw [bytesOf_get _ _ _ _ _ (by omega), UInt64.toNat_toUInt8, hb j hj]
        exact (Nat.mod_eq_of_lt (hB _ (by omega))).symm
      -- the word of the group's bytes
      simp only [block, run]
      generalize hτ3 : τ2.set (pfx ++ "w") (eval τ2 (cbdW pfx η)) = τ3
      have hw : ∀ i < 8 * η, (τ3.get (pfx ++ "w")).toNat.testBit i = (B[m * η + i / 8]!).toNat.testBit (i % 8) := by
        intro i hi
        rw [← hτ3, State.get_set_self, cbdW_testBit pfx η hη τ2 hb256 i hi, hbB _ (by omega)]
      have hg3 : τ3.get (pfx ++ "g") = m.toUInt64 := by
        rw [← hτ3, State.get_set_ne _ _ _ _ nwg, l2 _ (fun j hj => nbg j hj), hg1]
      have hdst3 : eval τ3 dst.off = eval σ dst.off := by
        rw [← hτ3, eval_set_of_not_mem _ _ _ _ nwd, ← hdst1]
        exact eval_congr _ _ _ (fun y hy => l2 y (fun j hj h => nbd j hj (h ▸ hy)))
      -- the coefficients
      have hidx : ∀ t < 4, (eval τ3 (cbdIdxD pfx dst t)).toNat = od + (4 * m + t) := by
        intro t ht
        unfold cbdIdxD Loc.at
        rw [eval_addOff, hdst3]
        simp only [Exp.add_def, Exp.shl_def, Exp.ofNat_def, v_def, eval, BinOp.apply, cst, hg3]
        rw [toNat_add_lt, toNat_add_lt, toNat_shl2 _ (by omega), toNat_toUInt64 _ (by omega)]
        · rfl
        · rw [toNat_shl2 _ (by omega), toNat_toUInt64 _ (by omega)]; omega
        · rw [toNat_add_lt, toNat_shl2 _ (by omega), toNat_toUInt64 _ (by omega)]
          · show od + _ < _; omega
          · rw [toNat_shl2 _ (by omega), toNat_toUInt64 _ (by omega)]; omega
      have hsum : ∀ t < 4, ∀ c ≤ η,
          (eval τ3 (cbdSum pfx η (2 * η * t + c))).toNat =
            ((List.range η).map fun j =>
              if (KemSpec.MLKEM.bytesToBits B)[2 * (4 * m + t) * η + c + j]! = true then 1 else 0).sum := by
        intro t ht c hc
        have htη : t * η ≤ 3 * η := Nat.mul_le_mul_right _ (by omega)
        have e1 : 2 * η * t = 2 * (t * η) := by rw [Nat.mul_assoc, Nat.mul_comm η t]
        have e2 : 2 * (4 * m + t) * η = 8 * (m * η) + 2 * (t * η) := by
          rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc 4]; omega
        rw [cbdSum_val pfx η _ hη (by omega) τ3]
        congr 1
        apply List.map_congr_left
        intro j hj
        have hj := List.mem_range.1 hj
        rw [hw _ (by omega), T2 _ (by rw [hBs]; omega), e1, e2]
        have e3 : (8 * (m * η) + 2 * (t * η) + c + j) / 8 = m * η + (2 * (t * η) + c + j) / 8 := by omega
        have e4 : (8 * (m * η) + 2 * (t * η) + c + j) % 8 = (2 * (t * η) + c + j) % 8 := by omega
        rw [e3, e4]
      have hu : ∀ t < 4, (csubqW (eval τ3 (cbdU pfx η t))).toNat =
          (KemSpec.MLKEM.samplePolyCBD η B)[4 * m + t]! := by
        intro t ht
        have hx := cbdSum_le pfx η (2 * η * t) hη (by
          have : η * t ≤ 3 * 3 := Nat.mul_le_mul hη (by omega)
          rw [Nat.mul_assoc]; omega) τ3
        rw [csubqW_spec _ (by rw [cbdU_val pfx η t hη ht]; simp [q]; omega), cbdU_val pfx η t hη ht,
          C2 _ (by omega)]
        have h0 := hsum t ht 0 (Nat.zero_le _)
        have h1 := hsum t ht η (Nat.le_refl _)
        simp only [Nat.add_zero] at h0
        rw [h0, h1]
        rfl
      obtain ⟨s1, s2, s3, s4⟩ := run_stores2 dst.arr (pfx ++ "u") (cbdIdxD pfx dst) (cbdU pfx η) 4 τ3
        (fun t ht => ⟨fun h => by
            rcases vars_addOff _ _ _ h with h | h
            · exact nud h
            · simp [Exp.vars, cst] at h <;> exact nug h,
          fun h => by
            simp only [cbdU, Exp.add_def, Exp.sub_def, qE, Exp.vars, List.append_nil,
              List.mem_append] at h
            have hsub : ∀ lo, pfx ++ "u" ∉ (cbdSum pfx η lo).vars := by
              intro lo hm
              obtain ⟨e, he, hy⟩ := vars_sumAll _ _ hm
              obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
              simp [cbdBit, Exp.vars, cst] at hy <;> exact nuw hy
            rcases h with h | h
            · exact hsub _ h
            · exact hsub _ h⟩)
        (fun i hi j hj hij => by rw [hidx i hi, hidx j hj]; omega)
      refine ⟨⟨fun a ha => ?_, fun y hy => ?_⟩, fun j hj => ?_, fun k hk => ?_⟩
      · show (run (stores2 dst.arr (pfx ++ "u") (cbdIdxD pfx dst) (cbdU pfx η) 4) τ3).arr a = _
        rw [s3 a ha, ← hτ3, State.arr_set, l3, ← hτ1, State.arr_set, ka a ha]
      · show (run (stores2 dst.arr (pfx ++ "u") (cbdIdxD pfx dst) (cbdU pfx η) 4) τ3).get y = _
        have hy' : ∀ z, z ∉ src.off.vars → z ∉ dst.off.vars → y ≠ z := by
          intro z h1 h2 h; subst h
          rcases List.mem_append.1 hy with h | h
          · exact h1 h
          · exact h2 h
        rw [s4 y (hy' _ nus nud), ← hτ3, State.get_set_ne _ _ _ _ (hy' _ nws nwd).symm,
          l2 y (fun j hj => (hy' _ (nbs j hj) (nbd j hj)).symm), ← hτ1,
          State.get_set_ne _ _ _ _ (hy' _ ngs ngd).symm, kv y hy]
      · show (run (stores2 dst.arr (pfx ++ "u") (cbdIdxD pfx dst) (cbdU pfx η) 4) τ3).cell dst.arr _ = _
        have := s1 j hj
        rw [hidx j hj] at this
        rw [show od + m * 4 + j = od + (4 * m + j) by omega, this]
        apply UInt64.toNat_inj.1
        rw [hu j hj, show m * 4 + j = 4 * m + j by omega,
          toNat_toUInt64 _ (by have := hClt (4 * m + j) (by omega); simp [KemSpec.MLKEM.q] at this; omega)]
      · show (run (stores2 dst.arr (pfx ++ "u") (cbdIdxD pfx dst) (cbdU pfx η) 4) τ3).cell dst.arr k = _
        rw [s2 k (fun t ht h => by rw [hidx t ht] at h; omega)]
        unfold State.cell
        rw [← hτ3, State.arr_set, l3, ← hτ1, State.arr_set])
  obtain ⟨⟨k1, -⟩, k2, k3⟩ := key
  generalize run (forR (pfx ++ "g") 0 64 (block (
      (List.range η).map (fun j => ld (decB pfx j) src.arr (decIdxS pfx η src j)) ++
      [pfx ++ "w" ::= cbdW pfx η] ++
      (List.range 4).map (fun t => block [pfx ++ "u" ::= cbdU pfx η t,
        st dst.arr (cbdIdxD pfx dst t) (csubqE (v (pfx ++ "u")))])))) σ = R at k1 k2 k3 ⊢
  have hcell : ∀ i < 256, (R.cell dst.arr (od + i)).toNat = (KemSpec.MLKEM.samplePolyCBD η B)[i]! := by
    intro i hi
    rw [k2 i hi, toNat_toUInt64 _ (by have := hClt i hi; simp [KemSpec.MLKEM.q] at this; omega)]
  refine ⟨polyOf_eq_of _ _ _ _ C1 hcell, fun i hi => ?_, k3, k1⟩
  rw [hcell i hi]; exact hClt i hi

/-! ## ByteEncode_12 and ByteDecode_12 on canonical coefficients -/

/-- `encodeS` with `d = 12` on a polynomial with coefficients below `q`. -/
theorem run_encodeS_12 (pfx : String) (src dst : Loc) (hn : EncodeNames pfx src dst) (σ : State)
    (hs : Loc.base σ src + 256 < 2 ^ 64) (hdst : Loc.base σ dst + 384 < 2 ^ 64)
    (hF : IsCoeffs σ src.arr (Loc.base σ src)) :
    bytesOf (run (encodeS pfx 12 src dst) σ) dst.arr (Loc.base σ dst) 384 =
      KemSpec.MLKEM.byteEncode 12 (polyOf σ src.arr (Loc.base σ src)) ∧
    IsBytes (run (encodeS pfx 12 src dst) σ) dst.arr (Loc.base σ dst) 384 ∧
    (∀ k, (k < Loc.base σ dst ∨ Loc.base σ dst + 384 ≤ k) →
      (run (encodeS pfx 12 src dst) σ).cell dst.arr k = σ.cell dst.arr k) ∧
    (∀ a, a ≠ dst.arr → (run (encodeS pfx 12 src dst) σ).arr a = σ.arr a) :=
  run_encodeS pfx 12 (by decide) (by decide) src dst hn σ hs hdst
    (fun i hi => Nat.lt_trans (hF i hi) (by decide))

/-- `decodeS` with `d = 12`: the output's coefficients are below `q`. -/
theorem run_decodeS_12 (pfx : String) (src dst : Loc) (hn : DecodeNames pfx 12 src dst) (σ : State)
    (hs : Loc.base σ src + 384 < 2 ^ 64) (hdst : Loc.base σ dst + 256 < 2 ^ 64)
    (hB : IsBytes σ src.arr (Loc.base σ src) 384) :
    polyOf (run (decodeS pfx 12 src dst) σ) dst.arr (Loc.base σ dst) =
      KemSpec.MLKEM.byteDecode 12 (bytesOf σ src.arr (Loc.base σ src) 384) ∧
    IsCoeffs (run (decodeS pfx 12 src dst) σ) dst.arr (Loc.base σ dst) ∧
    (∀ k, (k < Loc.base σ dst ∨ Loc.base σ dst + 256 ≤ k) →
      (run (decodeS pfx 12 src dst) σ).cell dst.arr k = σ.cell dst.arr k) ∧
    (∀ a, a ≠ dst.arr → (run (decodeS pfx 12 src dst) σ).arr a = σ.arr a) := by
  obtain ⟨h1, h2, h3, h4⟩ := run_decodeS pfx 12 (by decide) (by decide) src dst hn σ hs hdst hB
  exact ⟨h1, fun i hi => (by simpa using h2 i hi : _ < KemSpec.MLKEM.q), h3, h4⟩

/-! ## The variables each builder writes -/

theorem mem_wv_copyS (pfx : String) (dst src : Loc) (n : Nat) (y : Var)
    (h : y ∈ (copyS pfx dst src n).wv) : y = pfx ++ "i" ∨ y = pfx ++ "x" := by
  simpa [copyS, forR, Stmt.wv, ld, st, block] using h

theorem mem_wv_encodeS (pfx : String) (d : Nat) (src dst : Loc) (y : Var)
    (h : y ∈ (encodeS pfx d src dst).wv) : y = pfx ++ "g" ∨ ∃ t < 8, y = encC pfx t := by
  rw [encodeS_eq] at h
  simp only [forR, Stmt.wv, Stmt.wv_block, List.flatMap_append, List.mem_cons, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with h | ⟨a, ⟨t, ht, rfl⟩, h⟩ | ⟨a, ⟨j, hj, rfl⟩, h⟩
  · exact Or.inl h
  · simp only [ld, Stmt.wv, List.mem_singleton] at h; exact Or.inr ⟨t, ht, h⟩
  · simp [st, Stmt.wv] at h

theorem mem_wv_decodeS (pfx : String) (d : Nat) (src dst : Loc) (y : Var)
    (h : y ∈ (decodeS pfx d src dst).wv) :
    y = pfx ++ "g" ∨ y = pfx ++ "x" ∨ ∃ j < d, y = decB pfx j := by
  rw [decodeS_eq] at h
  simp only [forR, Stmt.wv, Stmt.wv_block, List.flatMap_append, List.mem_cons, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with h | ⟨a, ⟨j, hj, rfl⟩, h⟩ | ⟨a, ⟨t, ht, rfl⟩, h⟩
  · exact Or.inl h
  · simp only [ld, Stmt.wv, List.mem_singleton] at h; exact Or.inr (Or.inr ⟨j, hj, h⟩)
  · unfold decStore at h
    split at h
    · simp [block, st, Stmt.wv] at h; exact Or.inr (Or.inl h)
    · simp [st, Stmt.wv] at h

theorem mem_wv_cbdS (pfx : String) (η : Nat) (src dst : Loc) (y : Var)
    (h : y ∈ (cbdS pfx η src dst).wv) :
    y = pfx ++ "g" ∨ y = pfx ++ "w" ∨ y = pfx ++ "u" ∨ ∃ j < η, y = decB pfx j := by
  rw [cbdS_eq] at h
  simp only [forR, Stmt.wv, Stmt.wv_block, List.flatMap_append, List.mem_cons, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_range, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at h
  rcases h with h | (⟨a, ⟨j, hj, rfl⟩, h⟩ | h | h) | ⟨a, ⟨t, ht, rfl⟩, h⟩
  · exact Or.inl h
  · simp only [ld, Stmt.wv, List.mem_singleton] at h; exact Or.inr (Or.inr (Or.inr ⟨j, hj, h⟩))
  · exact Or.inr (Or.inl h)
  · simp at h
  · simp [block, st, Stmt.wv] at h; exact Or.inr (Or.inr (Or.inl h))

end KemImpl.Correct.Codec

/-! ## The name conditions at the call sites

Each `example` below is the condition at one call of `copyS`, `encodeS`, `decodeS` or `cbdS` in
`KemImpl/MLKEM/KPKE.lean`, `Sample.lean` and `MLKEM.lean`, with the prefixes the top-level
programs give (`keyGenProg`, `encapsProg`, `decapsProg`, `ekCheckProg` use `"M"`; K-PKE.KeyGen
runs with `"MK"`, K-PKE.Encrypt with `"ME"`, K-PKE.Decrypt with `"MD"`). -/

open CT KemImpl.MLKEM KemSpec.MLKEM KemImpl.Correct KemImpl.Correct.Codec

/-! ### encodeS -/

-- K-PKE.KeyGen step 19: `encodeS (pfx ++ "e") 12 (polyAt T (v i)) (ekT.plus (v i * 384))`
example : EncodeNames ("MK" ++ "e") (polyAt ("MK" ++ "T") (v ("MK" ++ "i")))
    ((⟨"ek", 0⟩ : Loc).plus (v ("MK" ++ "i") * 384)) := by names_ok

-- K-PKE.KeyGen step 20: `encodeS (pfx ++ "e") 12 (polyAt SE (v i)) (dkPke.plus (v i * 384))`
example : EncodeNames ("MK" ++ "e") (polyAt ("MK" ++ "V") (v ("MK" ++ "i")))
    ((⟨"dk", 0⟩ : Loc).plus (v ("MK" ++ "i") * 384)) := by names_ok

-- K-PKE.Encrypt step 22: `encodeS (pfx ++ "e") p.du (polyAt U (v i)) (ct.plus (v i * cst (32 * p.du)))`
example : EncodeNames ("ME" ++ "e") (polyAt ("ME" ++ "U") (v ("ME" ++ "i")))
    ((⟨"ct", 0⟩ : Loc).plus (v ("ME" ++ "i") * cst (32 * mlkem1024.du))) := by names_ok

-- K-PKE.Encrypt step 23: `encodeS (pfx ++ "e") p.dv ⟨V, 0⟩ (ct.plusN (32 * p.du * k))`
example : EncodeNames ("ME" ++ "e") ⟨"ME" ++ "W", 0⟩ ((⟨"ct", 0⟩ : Loc).plusN (32 * 10 * 3)) := by
  names_ok

-- K-PKE.Decrypt step 7, in decapsulation: `encodeS (pfx ++ "e") 1 ⟨W, 0⟩ m` with `m = ⟨Gi, 0⟩`
example : EncodeNames ("MD" ++ "e") ⟨"MD" ++ "X", 0⟩ ⟨"M" ++ "gi", 0⟩ := by names_ok

-- §7.2 check: `encodeS (pfx ++ "e") 12 (polyAt T (v i)) ⟨B, v i * 384⟩`
example : EncodeNames ("M" ++ "e") (polyAt ("M" ++ "T") (v ("M" ++ "i")))
    ⟨"M" ++ "B", v ("M" ++ "i") * 384⟩ := by names_ok

/-! ### decodeS -/

-- K-PKE.Encrypt step 2: `decodeS (pfx ++ "d") 12 (ek.plus (v i * 384)) (polyAt T (v i))`
example : DecodeNames ("ME" ++ "d") 12 ((⟨"ek", 0⟩ : Loc).plus (v ("ME" ++ "i") * 384))
    (polyAt ("ME" ++ "T") (v ("ME" ++ "i"))) := by names_ok

-- K-PKE.Encrypt step 20: `decodeS (pfx ++ "d") 1 m ⟨Mu, 0⟩` with `m = ⟨Gi, 0⟩`
example : DecodeNames ("ME" ++ "d") 1 ⟨"M" ++ "gi", 0⟩ ⟨"ME" ++ "M", 0⟩ := by names_ok

-- K-PKE.Decrypt steps 1, 3: `decodeS (pfx ++ "d") p.du (c.plus (v i * cst (32 * p.du))) (polyAt U (v i))`
example : DecodeNames ("MD" ++ "d") mlkem768.du
    ((⟨"ct", 0⟩ : Loc).plus (v ("MD" ++ "i") * cst (32 * mlkem768.du)))
    (polyAt ("MD" ++ "U") (v ("MD" ++ "i"))) := by names_ok

-- K-PKE.Decrypt step 5: `decodeS (pfx ++ "d") 12 (dkPke.plus (v i * 384)) (polyAt S (v i))`
example : DecodeNames ("MD" ++ "d") 12 ((⟨"dk", 0⟩ : Loc).plus (v ("MD" ++ "i") * 384))
    (polyAt ("MD" ++ "S") (v ("MD" ++ "i"))) := by names_ok

-- §7.2 check: `decodeS (pfx ++ "d") 12 ⟨ek, v i * 384⟩ (polyAt T (v i))`
example : DecodeNames ("M" ++ "d") 12 ⟨"ek", v ("M" ++ "i") * 384⟩
    (polyAt ("M" ++ "T") (v ("M" ++ "i"))) := by names_ok

/-! ### cbdS (in `prfCbdS`) -/

-- K-PKE.KeyGen steps 8–15 (`prfCbdS (pfx ++ "r") … p.η₁ sigma 0 (2 * k) ⟨SE, 0⟩`), ML-KEM-512:
-- `cbdS (pfx ++ "c") η ⟨O, 0⟩ (dst.plus (v i <<< 8))`
example : CbdNames ("MKr" ++ "c") mlkem512.η₁ ⟨"MKr" ++ "O", 0⟩
    ((⟨"MK" ++ "V", 0⟩ : Loc).plus (v ("MKr" ++ "i") <<< 8)) := by names_ok

-- K-PKE.Encrypt steps 13–17 (`prfCbdS (pfx ++ "q") … p.η₂ r k (k + 1) ⟨E, 0⟩`)
example : CbdNames ("MEq" ++ "c") mlkem768.η₂ ⟨"MEq" ++ "O", 0⟩
    ((⟨"ME" ++ "E", 0⟩ : Loc).plus (v ("MEq" ++ "i") <<< 8)) := by names_ok

/-! ### copyS -/

-- ML-KEM.KeyGen: `copyS (pfx ++ "c") ⟨Gi, 0⟩ d 32`
example : CopyNames ("M" ++ "c") ⟨"M" ++ "gi", 0⟩ ⟨"d", 0⟩ := by names_ok

-- ML-KEM.KeyGen: `copyS (pfx ++ "c") (dk.plusN (384 * k)) ek (384 * k + 32)`
example : CopyNames ("M" ++ "c") ((⟨"dk", 0⟩ : Loc).plusN (384 * 3)) ⟨"ek", 0⟩ := by names_ok

-- prfCbdS: `copyS (pfx ++ "p") ⟨P, 0⟩ s 32` with `s = ⟨Go, 32⟩`
example : CopyNames ("MKr" ++ "p") ⟨"MKr" ++ "P", 0⟩ ⟨"M" ++ "go", 32⟩ := by names_ok

-- ML-KEM.Decaps: `copyS (pfx ++ "c") ⟨Ji, 32⟩ ⟨ct, 0⟩ p.ctLen`
example : CopyNames ("M" ++ "c") ⟨"M" ++ "ji", 32⟩ ⟨"ct", 0⟩ := by names_ok

/-! ### A theorem at a call site -/

/-- K-PKE.KeyGen step 19 for polynomial `i` (the value of variable `MKi`): the bytes written are
ByteEncode_12 of `t̂[i]`. -/
example (σ : State) (hi : (σ.get "MKi").toNat < 4)
    (hF : IsCoeffs σ "MKT" ((σ.get "MKi").toNat * 256)) :
    bytesOf (run (encodeS ("MK" ++ "e") 12 (polyAt ("MK" ++ "T") (v ("MK" ++ "i")))
        ((⟨"ek", 0⟩ : Loc).plus (v ("MK" ++ "i") * 384))) σ) "ek" ((σ.get "MKi").toNat * 384) 384 =
      byteEncode 12 (polyOf σ "MKT" ((σ.get "MKi").toNat * 256)) := by
  have hsrc : Loc.base σ (polyAt ("MK" ++ "T") (v ("MK" ++ "i"))) = (σ.get "MKi").toNat * 256 := by
    simp only [Loc.base, polyAt, Exp.shl_def, Exp.ofNat_def, v_def, eval, BinOp.apply,
      UInt64.toNat_shiftLeft]
    show (σ.get "MKi").toNat <<< (8 % 64) % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, show 2 ^ (8 % 64) = 256 from rfl]; omega
  have hdst : Loc.base σ ((⟨"ek", 0⟩ : Loc).plus (v ("MK" ++ "i") * 384)) =
      (σ.get "MKi").toNat * 384 := by
    simp only [Loc.base, Loc.plus, eval_addOff, Exp.mul_def, Exp.ofNat_def, v_def, eval,
      BinOp.apply]
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    show ((0 : Nat) + (σ.get "MKi").toNat * 384 % 2 ^ 64) % 2 ^ 64 = _
    omega
  have := (run_encodeS_12 ("MK" ++ "e") (polyAt ("MK" ++ "T") (v ("MK" ++ "i")))
    ((⟨"ek", 0⟩ : Loc).plus (v ("MK" ++ "i") * 384)) (by names_ok) σ
    (by rw [hsrc]; omega) (by rw [hdst]; omega) (by rw [hsrc]; exact hF)).1
  rw [hsrc, hdst] at this
  exact this

