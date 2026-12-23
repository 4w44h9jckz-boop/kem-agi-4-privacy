import X64.Proof.Basic

/-!
# Memory: reads after writes, in the model's byte list

`X86.Mem` is an association list of bytes read most-recent-write-first over a zero background;
an 8-byte access is eight byte accesses at `a`, `a + 1`, ..., little-endian (`Mem.readN`,
`Mem.writeN`). `read_writeN` says which byte a write of `n` bytes leaves at each address, and
`readN_bits` reads `n` bytes back as a value. Byte ranges are compared with wrapping
subtraction: the 8 bytes at `a` and the 8 bytes at `b` are apart (`Apart`) when `b - a` and
`a - b`, as 64-bit words, are both at least 8.
-/

namespace X64.Proof

open X86 CT

theorem add_one_add_ofNat (a : BitVec 64) (j : Nat) :
    a + (1 : BitVec 64) + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

/-- The byte a write of `n` bytes leaves at `c`. -/
theorem read_writeN (n : Nat) (hn : n < 2 ^ 64) (m : Mem) (a : BitVec 64) (v : Val)
    (c : BitVec 64) :
    (m.writeN a v n).read c =
      if (c - a).toNat < n then (v >>> (8 * (c - a).toNat)).setWidth 8 else m.read c := by
  induction n generalizing m a v with
  | zero => simp [Mem.writeN]
  | succ n ih =>
    simp only [Mem.writeN]
    rw [ih (by omega)]
    by_cases hc : c = a
    · subst hc
      have : ¬ (c - (c + 1)).toNat < n := by bv_omega
      rw [ite_eq_right this, Mem.read_write_same]
      simp
    · have h1 : (c - (a + 1)).toNat + 1 = (c - a).toNat := by
        have : c.toNat ≠ a.toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
        bv_omega
      rw [Mem.read_write_ne _ _ _ _ hc]
      by_cases h2 : (c - (a + 1)).toNat < n
      · rw [ite_eq_left h2, ite_eq_left (by omega), ← BitVec.shiftRight_add]
        congr 2
        omega
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- Reading `n ≤ 8` bytes gives the low `8 n` bits of a value whose bytes they are. -/
theorem readN_bits (n : Nat) (hn : n ≤ 8) (m : Mem) (a : BitVec 64) (v : Val)
    (h : ∀ i, i < n → m.read (a + BitVec.ofNat 64 i) = (v >>> (8 * i)).setWidth 8) (j : Nat) :
    (m.readN a n).getLsbD j = (decide (j < 8 * n) && v.getLsbD j) := by
  induction n generalizing a v j with
  | zero => simp [Mem.readN]
  | succ n ih =>
    have h0 : m.read a = v.setWidth 8 := by simpa using h 0 (by omega)
    have ih' : ∀ j, (m.readN (a + 1) n).getLsbD j = (decide (j < 8 * n) && (v >>> 8).getLsbD j) :=
      ih (by omega) (a + 1) (v >>> 8) (fun i hi => by
        rw [add_one_add_ofNat, h (i + 1) (by omega), ← BitVec.shiftRight_add]
        congr 2; omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD j = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h0,
      BitVec.getLsbD_setWidth]
    by_cases hj : j < 8
    · simp only [hj, decide_true, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_or,
        Bool.true_and]
      have : j < 8 * (n + 1) := by omega
      simp [this, show j < 64 by omega]
    · rw [ih', BitVec.getLsbD_ushiftRight]
      have e : 8 + (j - 8) = j := by omega
      rw [e]
      simp only [hj, decide_false, Bool.not_false, Bool.and_true]
      by_cases hj' : j < 64
      · by_cases h3 : j < 8 * (n + 1)
        · simp [hj', h3, show j - 8 < 8 * n by omega]
        · simp [h3, show ¬ j - 8 < 8 * n by omega]
      · have := BitVec.getLsbD_of_ge v j (by omega)
        simp [hj', this]

/-- Eight bytes read back as the value whose bytes they are. -/
theorem rd64_of_bytes (m : Mem) (a : BitVec 64) (v : Val)
    (h : ∀ i, i < 8 → m.read (a + BitVec.ofNat 64 i) = (v >>> (8 * i)).setWidth 8) :
    rd64 m a = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  show (m.readN a 8).getLsbD j = _
  rw [readN_bits 8 (by omega) m a v h j]
  simp [hj]

theorem read_write64 (m : Mem) (a v c : BitVec 64) :
    (m.writeSize .q a v).read c =
      if (c - a).toNat < 8 then (v >>> (8 * (c - a).toNat)).setWidth 8 else m.read c :=
  read_writeN 8 (by decide) m a v c

theorem rd64_write64_same (m : Mem) (a v : BitVec 64) : rd64 (m.writeSize .q a v) a = v := by
  apply rd64_of_bytes
  intro i hi
  rw [read_write64]
  have : (a + BitVec.ofNat 64 i - a).toNat = i := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    omega
  simp [this, hi]

/-- Eight bytes read the same in two memories that agree on them. -/
theorem rd64_congr {m m' : Mem} {a : BitVec 64}
    (h : ∀ i, i < 8 → m'.read (a + BitVec.ofNat 64 i) = m.read (a + BitVec.ofNat 64 i)) :
    rd64 m' a = rd64 m a :=
  Mem.readN_congr m' m a 8 h

/-- The 8 bytes at `a` and at `b` do not overlap. -/
def Apart (a b : BitVec 64) : Prop := 8 ≤ (b - a).toNat ∧ 8 ≤ (a - b).toNat

theorem Apart.symm {a b : BitVec 64} (h : Apart a b) : Apart b a := ⟨h.2, h.1⟩

theorem read_write64_out (m : Mem) (a v c : BitVec 64) (h : 8 ≤ (c - a).toNat) :
    (m.writeSize .q a v).read c = m.read c := by
  rw [read_write64, ite_eq_right (by omega)]

theorem rd64_write64_apart (m : Mem) {a b : BitVec 64} (h : Apart a b) (v : BitVec 64) :
    rd64 (m.writeSize .q a v) b = rd64 m b := by
  apply rd64_congr
  intro i hi
  apply read_write64_out
  have h1 := h.1; have h2 := h.2
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 ⊢
  have := a.isLt; have := b.isLt
  omega

/-- Two 8-byte ranges at offsets `x` and `y` from the same base, both below `2 ^ 64`, are apart
when the offsets are 8 apart. -/
theorem apart_of {bb : BitVec 64} {x y : Nat} (hx : x + 8 ≤ 2 ^ 64) (hy : y + 8 ≤ 2 ^ 64)
    (h : x + 8 ≤ y ∨ y + 8 ≤ x) : Apart (bb + BitVec.ofNat 64 x) (bb + BitVec.ofNat 64 y) := by
  unfold Apart
  constructor <;> bv_omega

end X64.Proof
