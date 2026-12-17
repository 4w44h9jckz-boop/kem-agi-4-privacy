import KemSpec.FrodoRefine
import KemImpl.Correct.Views
import KemImpl.Frodo

/-!
# FrodoKEM's bit strings, bit by bit

The specification packs, unpacks, encodes and decodes matrices through arrays of bits
(draft-longa-cfrg-frodokem-04, Sections 6.1 to 6.4); the programs shift and mask 64-bit words.
Both are compared here through `Nat.testBit`:

- `MsbRel D C Y N` says that the first `N` bits of the byte string `Y`, most significant bit of
  each byte first, are the `D`-bit entries `C`, most significant bit first (Pack and Unpack);
- `LsbRel B V Y N` is the same with least significant bits first and `B`-bit values (Encode and
  Decode).

Each relation determines the bytes from the entries and the entries from the bytes
(`msb_bytes_eq`, `msb_entries_eq`, `lsb_bytes_eq`, `lsb_vals_eq`). The specification's
functions satisfy them (`pack_testBit`, `unpack_testBit`, `encode_eq`, `decode_getD`); the
programs' lemmas in `KemImpl.Correct.FrodoCodec` prove the same relations for what the programs
write, and the uniqueness lemmas then equate the two.
-/

namespace KemImpl.Correct.FrodoProof
open KemSpec KemSpec.Frodo

/-! ## The specification's loops -/

theorem w_toNat' (a : Nat) (h : a < 2 ^ 64) : a.toUInt64.toNat = a := UInt64.toNat_ofNat_of_lt' h

theorem w_add' (a b : Nat) : a.toUInt64 + b.toUInt64 = (a + b).toUInt64 := by
  rw [Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.ofNat_add]

theorem w_mul' (a b : Nat) : a.toUInt64 * b.toUInt64 = (a * b).toUInt64 := by
  rw [Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.ofNat_mul]

theorem ite_pure_yield {β : Type} (c : Prop) [Decidable c] (a b : β) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep β)) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

/-- Bits ORed into a byte at positions `g k`. -/
theorem testBit_orBits (f : Nat → Bool) (g : Nat → Nat) (m b : Nat) (hg : ∀ k < m, g k < 8) :
    ((List.range m).foldl (fun x k => if f k = true then x ||| ((1 : UInt8) <<< (g k).toUInt8)
      else x) 0).toNat.testBit b = decide (∃ k < m, g k = b ∧ f k = true) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := ih (fun k hk => hg k (by omega))
    generalize (List.range m).foldl _ 0 = x at ih ⊢
    have hgm : ((1 : UInt8) <<< (g m).toUInt8).toNat = 2 ^ g m := by
      rw [UInt8.toNat_shiftLeft]
      have h1 : ((g m).toUInt8).toNat % 8 = g m := by
        rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
        have := hg m (by omega)
        rw [Nat.mod_eq_of_lt (by omega : g m < 2 ^ 8), Nat.mod_eq_of_lt this]
      rw [h1, UInt8.toNat_one, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (hg m (by omega))) (by decide)
    split
    · rename_i hf
      rw [UInt8.toNat_or, Nat.testBit_or, ih, hgm, Nat.testBit_two_pow]
      by_cases hb : g m = b
      · simp only [hb, decide_true, Bool.or_true]
        exact (decide_eq_true ⟨m, by omega, hb, hf⟩).symm
      · simp only [hb, decide_false, Bool.or_false]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, by omega, h1, h2⟩
        · rintro ⟨k, hk, h1, h2⟩
          refine ⟨k, ?_, h1, h2⟩
          by_cases hkm : k = m
          · subst hkm; exact absurd h1 hb
          · omega
    · rename_i hf
      rw [ih]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, by omega, h1, h2⟩
      · rintro ⟨k, hk, h1, h2⟩
        refine ⟨k, ?_, h1, h2⟩
        by_cases hkm : k = m
        · subst hkm; exact absurd h2 hf
        · omega

theorem testBit_bit (β : Bool) (j : Nat) :
    (if β = true then 1 else 0 : Nat).testBit j = (decide (j = 0) && β) := by
  cases β
  · simp
  · cases j with
    | zero => simp
    | succ j => simp [Nat.testBit_succ]

/-- A sum of powers of two, least significant first. -/
theorem testBit_sumLsb (f : Nat → Bool) (m : Nat) :
    (∀ i, ((List.range m).foldl (fun c k => if f k = true then c + 2 ^ k else c) 0).testBit i =
      (decide (i < m) && f i)) ∧
    (List.range m).foldl (fun c k => if f k = true then c + 2 ^ k else c) 0 < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl _ 0 = c at ih ⊢
    obtain ⟨ih1, hc⟩ := ih
    have e : (if f m = true then c + 2 ^ m else c) = 2 ^ m * (if f m = true then 1 else 0) + c := by
      split <;> omega
    rw [e]
    refine ⟨fun i => ?_, ?_⟩
    · rw [Nat.testBit_two_pow_mul_add _ hc, testBit_bit]
      by_cases him : i < m
      · simp only [him, ↓reduceIte]; rw [ih1 i]; simp [him, show i < m + 1 by omega]
      · simp only [him, ↓reduceIte]
        by_cases hie : i = m
        · subst hie; simp
        · simp [show i - m ≠ 0 by omega, show ¬ i < m + 1 by omega]
    · rw [Nat.pow_succ]; split <;> omega

/-- A sum of powers of two, most significant first: `Σ_{k < m} [f k] 2^(D - 1 - k)`. -/
theorem sumMsb_eq (f : Nat → Bool) (D : Nat) : ∀ m, m ≤ D →
    ∃ a, (List.range m).foldl (fun c k => if f k = true then c + 2 ^ (D - 1 - k) else c) 0 =
      2 ^ (D - m) * a ∧ a < 2 ^ m ∧ ∀ i, a.testBit i = (decide (i < m) && f (m - 1 - i)) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, by simp, by simp, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨a, h1, h2, h3⟩ := ih (by omega)
    refine ⟨2 ^ 1 * a + (if f m = true then 1 else 0), ?_, ?_, ?_⟩
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, h1]
      have e : 2 ^ (D - m) = 2 ^ (D - (m + 1)) * 2 ^ 1 := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [e, show D - 1 - m = D - (m + 1) by omega]
      split <;> simp [Nat.mul_add, Nat.mul_assoc]
    · rw [Nat.pow_succ]; split <;> omega
    · intro i
      rw [Nat.testBit_two_pow_mul_add _ (by split <;> decide), testBit_bit]
      by_cases hi : i < 1
      · simp only [hi, ↓reduceIte]
        have : i = 0 := by omega
        subst this
        simp
      · simp only [hi, ↓reduceIte]; rw [h3]
        rw [show m - 1 - (i - 1) = m + 1 - 1 - i by omega]
        by_cases him : i - 1 < m
        · simp [him, show i < m + 1 by omega]
        · simp [him, show ¬ i < m + 1 by omega]

theorem testBit_sumMsb (f : Nat → Bool) (D : Nat) :
    (∀ i, ((List.range D).foldl (fun c k => if f k = true then c + 2 ^ (D - 1 - k) else c) 0).testBit i =
      (decide (i < D) && f (D - 1 - i))) ∧
    (List.range D).foldl (fun c k => if f k = true then c + 2 ^ (D - 1 - k) else c) 0 < 2 ^ D := by
  obtain ⟨a, h1, h2, h3⟩ := sumMsb_eq f D D (Nat.le_refl D)
  rw [h1, Nat.sub_self, Nat.pow_zero, Nat.one_mul]
  exact ⟨h3, h2⟩

/-! ## Bits of the specification's byte strings -/

theorem getD_ofFn {α : Type} (n : Nat) (f : Fin n → α) (d : α) (t : Nat) :
    (Array.ofFn f).getD t d = if h : t < n then f ⟨t, h⟩ else d := by
  rw [Array.getD_eq_getD_getElem?]
  split
  · rename_i h; simp [h]
  · rename_i h; rw [Array.getElem?_eq_none (by simp; omega)]; rfl

theorem testBit_u8 (x : UInt8) (m : Nat) (hm : m < 8) :
    decide ((x >>> m.toUInt8) &&& 1 = 1) = x.toNat.testBit m := by
  have h1 : ((x >>> m.toUInt8) &&& 1).toNat = x.toNat / 2 ^ m % 2 := by
    rw [UInt8.toNat_and, UInt8.toNat_shiftRight, UInt8.toNat_one, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
    congr
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : m < 2 ^ 8),
      Nat.mod_eq_of_lt hm]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_decide.mpr
  rw [← h1]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UInt8.toNat_inj.mp (by rw [h]; rfl)

theorem getElem!_bytes (a : Array UInt8) (j : Nat) : (⟨a⟩ : Bytes)[j]! = a[j]! := by
  by_cases h : j < a.size
  · rw [getElem!_pos (⟨a⟩ : Bytes) j (by simp [ByteArray.size]; exact h), getElem!_pos a j h]
    simp [ByteArray.getElem_eq_getElem_data]
  · rw [getElem!_neg (⟨a⟩ : Bytes) j (by simp [ByteArray.size]; omega), getElem!_neg a j (by omega)]

theorem bitsMSB_getD (o : Bytes) (t : Nat) :
    (bitsMSB o).getD t false = (decide (t < 8 * o.size) && o[t / 8]!.toNat.testBit (7 - t % 8)) := by
  unfold bitsMSB
  rw [getD_ofFn]
  split
  · rename_i h; simp only [h, decide_true, Bool.true_and]
    exact testBit_u8 _ _ (by omega)
  · rename_i h; simp [h]

theorem bitsLE_getD (o : Bytes) (t : Nat) :
    (bitsLE o).getD t false = (decide (t < 8 * o.size) && o[t / 8]!.toNat.testBit (t % 8)) := by
  unfold bitsLE
  rw [getD_ofFn]
  split
  · rename_i h; simp only [h, decide_true, Bool.true_and]
    exact testBit_u8 _ _ (Nat.mod_lt _ (by decide))
  · rename_i h; simp [h]

theorem size_bitsLE (o : Bytes) : (bitsLE o).size = 8 * o.size := by simp [bitsLE]

theorem size_bytesOfBitsMSB (bs : Array Bool) : (bytesOfBitsMSB bs).size = bs.size / 8 := by
  simp [bytesOfBitsMSB, ByteArray.size]

theorem size_bytesOfBitsLE (bs : Array Bool) : (bytesOfBitsLE bs).size = (bs.size + 7) / 8 := by
  simp [bytesOfBitsLE, ByteArray.size]

theorem bytesOfBitsMSB_get (bs : Array Bool) (j : Nat) (hj : j < bs.size / 8) (b : Nat) :
    (bytesOfBitsMSB bs)[j]!.toNat.testBit b = (decide (b < 8) && bs.getD (8 * j + (7 - b)) false) := by
  unfold bytesOfBitsMSB
  rw [getElem!_bytes, getElem!_pos _ _ (by simp; exact hj), Array.getElem_ofFn]
  simp [Std.Legacy.Range.forIn_eq_forIn_range', ite_pure_yield, List.forIn_pure_yield_eq_foldl]
  have key := testBit_orBits (fun k => bs.getD (8 * j + k) false) (fun k => 7 - k) 8 b
    (fun k _ => by omega)
  simp only [Array.getD_eq_getD_getElem?, Nat.toUInt8_eq, List.range_eq_range'] at key
  rw [key]
  by_cases hb : b < 8
  · simp only [hb, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, h1, h2⟩; rw [show 7 - b = k by omega]; exact h2
    · intro h; exact ⟨7 - b, by omega, by omega, h⟩
  · simp only [hb, decide_false, Bool.false_and]
    apply decide_eq_false
    rintro ⟨k, hk, h1, h2⟩; omega

theorem bytesOfBitsLE_get (bs : Array Bool) (j : Nat) (hj : j < (bs.size + 7) / 8) (b : Nat) :
    (bytesOfBitsLE bs)[j]!.toNat.testBit b = (decide (b < 8) && bs.getD (8 * j + b) false) := by
  unfold bytesOfBitsLE
  rw [getElem!_bytes, getElem!_pos _ _ (by simp; exact hj), Array.getElem_ofFn]
  simp [Std.Legacy.Range.forIn_eq_forIn_range', ite_pure_yield, List.forIn_pure_yield_eq_foldl]
  have key := testBit_orBits (fun k => bs.getD (8 * j + k) false) (fun k => k) 8 b
    (fun k hk => hk)
  simp only [Array.getD_eq_getD_getElem?, Nat.toUInt8_eq, List.range_eq_range'] at key
  rw [key]
  by_cases hb : b < 8
  · simp only [hb, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, h1, h2⟩; rw [← h1]; exact h2
    · intro h; exact ⟨b, hb, rfl, h⟩
  · simp only [hb, decide_false, Bool.false_and]
    apply decide_eq_false
    rintro ⟨k, hk, h1, h2⟩; omega

theorem unpack_get (p : Params) (o : Bytes) (count ij : Nat) (h : ij < count) :
    (∀ i, (unpack p o count)[ij]!.testBit i =
      (decide (i < p.D) && (bitsMSB o).getD (ij * p.D + (p.D - 1 - i)) false)) ∧
    (unpack p o count)[ij]! < 2 ^ p.D := by
  have key := testBit_sumMsb (fun k => (bitsMSB o).getD (ij * p.D + k) false) p.D
  unfold unpack
  rw [getElem!_pos _ ij (by simp; exact h), Array.getElem_ofFn]
  simp [Std.Legacy.Range.forIn_eq_forIn_range', ite_pure_yield, List.forIn_pure_yield_eq_foldl]
  simp [List.range_eq_range'] at key
  exact key

theorem encode_get (p : Params) (b : Array Bool) (ij : Nat) (h : ij < p.nbar * p.nbar) :
    ∃ v, (encode p b)[ij]! = ec p v ∧ v < 2 ^ p.B ∧
      ∀ i, v.testBit i = (decide (i < p.B) && b.getD (ij * p.B + i) false) := by
  have key := testBit_sumLsb (fun k => b.getD (ij * p.B + k) false) p.B
  unfold encode
  rw [getElem!_pos _ ij (by simp; exact h), Array.getElem_ofFn]
  simp [Std.Legacy.Range.forIn_eq_forIn_range', ite_pure_yield, List.forIn_pure_yield_eq_foldl]
  simp [List.range_eq_range'] at key
  exact ⟨_, rfl, key.2, key.1⟩

theorem size_encode (p : Params) (b : Array Bool) : (encode p b).size = p.nbar * p.nbar := by
  simp [encode]

theorem decode_getD (p : Params) (C : Array Nat) (t : Nat) :
    (decode p C).getD t false =
      (decide (t < p.B * p.nbar * p.nbar) && (dc p C[t / p.B]!).testBit (t % p.B)) := by
  unfold decode
  rw [getD_ofFn]
  split
  · rename_i h
    simp [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  · rename_i h
    simp [h]

theorem size_decode (p : Params) (C : Array Nat) : (decode p C).size = p.B * p.nbar * p.nbar := by
  simp [decode]

theorem size_pack (p : Params) (C : Array Nat) : (pack p C).size = p.D * C.size / 8 := by
  simp [pack, size_bytesOfBitsMSB]

theorem pack_get (p : Params) (C : Array Nat) (j : Nat) (hj : j < p.D * C.size / 8) (b : Nat) :
    (pack p C)[j]!.toNat.testBit b = (decide (b < 8) &&
      C[(8 * j + (7 - b)) / p.D]!.testBit (p.D - 1 - (8 * j + (7 - b)) % p.D)) := by
  unfold pack
  rw [bytesOfBitsMSB_get _ _ (by simpa using hj), getD_ofFn]
  by_cases hb : b < 8
  · have : 8 * j + (7 - b) < p.D * C.size := by
      have := Nat.lt_of_lt_of_le hj (Nat.div_le_div_right (c := 8) (Nat.le_refl _))
      have h8 := Nat.div_mul_le_self (p.D * C.size) 8
      omega
    simp only [this, ↓reduceDIte, hb, decide_true, Bool.true_and]
    simp [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  · simp [hb]

/-! ## The programs' expressions, bit by bit -/

section Prog
open CT KemImpl.Frodo

theorem eval_cN (σ : State) (n : Nat) : eval σ (cN n) = n.toUInt64 := rfl
theorem eval_and (σ : State) (a b : Exp) : eval σ (a &&& b) = eval σ a &&& eval σ b := rfl
theorem eval_or (σ : State) (a b : Exp) : eval σ (a ||| b) = eval σ a ||| eval σ b := rfl
theorem eval_xor (σ : State) (a b : Exp) : eval σ (a ^^^ b) = eval σ a ^^^ eval σ b := rfl
theorem eval_add (σ : State) (a b : Exp) : eval σ (a + b) = eval σ a + eval σ b := rfl
theorem eval_sub (σ : State) (a b : Exp) : eval σ (a - b) = eval σ a - eval σ b := rfl
theorem eval_mul (σ : State) (a b : Exp) : eval σ (a * b) = eval σ a * eval σ b := rfl
theorem eval_shl (σ : State) (a b : Exp) : eval σ (a <<< b) = eval σ a <<< eval σ b := rfl
theorem eval_shr (σ : State) (a b : Exp) : eval σ (a >>> b) = eval σ a >>> eval σ b := rfl
theorem eval_var (σ : State) (x : Var) : eval σ (v x) = σ.get x := rfl
theorem eval_ofNat (σ : State) (n : Nat) : eval σ (OfNat.ofNat n : Exp) = (OfNat.ofNat n : UInt64) := rfl

theorem testBit_orAll (σ : State) (es : List Exp) (b : Nat) :
    (eval σ (orAll es)).toNat.testBit b = es.any (fun e => (eval σ e).toNat.testBit b) := by
  induction es with
  | nil => simp [orAll, eval]
  | cons e es ih =>
    cases es with
    | nil => simp [orAll]
    | cons e' es' =>
      show (eval σ (.bin .or e (orAll (e' :: es')))).toNat.testBit b = _
      simp only [eval, BinOp.apply, UInt64.toNat_or, Nat.testBit_or, ih, List.any_cons]

theorem testBit_shiftBy (σ : State) (e : Exp) (s : Int) (hs1 : -64 < s) (hs2 : s < 64) (b : Nat)
    (hb : b < 64) :
    (eval σ (shiftBy e s)).toNat.testBit b =
      (decide (s ≤ b) && (eval σ e).toNat.testBit (b - s).toNat) := by
  unfold shiftBy
  split
  · rename_i h; subst h; simp
  · split
    · rename_i h0 h
      show ((eval σ e) <<< (s.toNat).toUInt64).toNat.testBit b = _
      rw [UInt64.toNat_shiftLeft, w_toNat' s.toNat (by omega), Nat.mod_eq_of_lt (by omega : s.toNat < 64),
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      have e1 : (b - s).toNat = b - s.toNat := by omega
      rw [e1]
      simp only [hb, decide_true, Bool.true_and]
      congr 1
      apply decide_eq_decide.mpr; omega
    · rename_i h0 h
      show ((eval σ e) >>> ((-s).toNat).toUInt64).toNat.testBit b = _
      rw [UInt64.toNat_shiftRight, w_toNat' (-s).toNat (by omega),
        Nat.mod_eq_of_lt (by omega : (-s).toNat < 64), Nat.testBit_shiftRight]
      have e1 : (b - s).toNat = (-s).toNat + b := by omega
      rw [e1]
      simp only [show s ≤ (b : Int) by omega, decide_true, Bool.true_and]

end Prog

end KemImpl.Correct.FrodoProof
