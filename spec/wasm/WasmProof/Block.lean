import WasmProof.Defs

/-!
# The context block: `Enc` and `Keep` after a write

A write of 8 bytes at a variable's slot, a hidden slot or an array word below its capacity
keeps `Enc` for the IR state with that variable set, unchanged, or with that word stored, and
keeps `Keep` when the slot is not a hidden slot of a lower depth. Slots and array words are 8
bytes apart from one another (`LayoutWF`), and the block lies inside the memory.
-/

namespace WasmProof

open Wasm WasmEmit CT

theorem size_setGrow (xs : Array Word) (i : Nat) (v : Word) :
    (State.setGrow xs i v).size = max xs.size (i + 1) := by
  unfold State.setGrow
  split <;> simp <;> omega

theorem getD_setGrow (xs : Array Word) (i j : Nat) (v : Word) :
    (State.setGrow xs i v).getD j 0 = if j = i then v else xs.getD j 0 := by
  unfold State.setGrow
  split
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · rename_i h
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.getElem?_append,
      Array.size_append, Array.size_replicate, Array.getElem?_replicate]
    by_cases hj : j = i
    · subst hj; simp [Nat.add_sub_of_le (Nat.le_of_not_lt h)]
    · by_cases h1 : j < xs.size
      · have : j ≠ xs.size + (i - xs.size) := by omega
        simp [h1, hj, this]
      · have : j ≠ xs.size + (i - xs.size) := by omega
        have h3 : xs[j]? = none := Array.getElem?_eq_none (by omega)
        simp only [h1, hj, this, h3, ↓reduceIte]
        split <;> simp

section
variable {L : Layout} {base : UInt32}

theorem LayoutWF.slot_lt_n (hL : LayoutWF L) {v : Var} {k : Nat} (hv : L.slots[v]? = some k) :
    k < L.nslots :=
  Nat.lt_of_lt_of_le (hL.slot_lt v k hv) hL.hidden_le

/-- An 8-byte read at `b` after an 8-byte write at `a`, 8 bytes apart. -/
theorem read_write_apart (m : Mem) {a b : Nat} (v : UInt64) (h : a + 8 ≤ b ∨ b + 8 ≤ a) :
    (m.write a 8 v).read b 8 = m.read b 8 :=
  Mem.read_write_of_disjoint m a 8 b 8 v h

/-- Writing a variable's slot. -/
theorem Enc.set (hL : LayoutWF L) {σ : CT.State} {m : Mem} (hE : Enc L base σ m)
    (hm : base.toNat + L.size ≤ m.size) {v : Var} {k : Nat} (hv : L.slots[v]? = some k)
    (w : Word) : Enc L base (σ.set v w) (m.write (base.toNat + 8 * k) 8 w) := by
  obtain ⟨hvs, has⟩ := hE
  have hk := hL.slot_lt_n hv
  have hs := hL.size_ge
  refine ⟨fun v' k' hv' => ?_, fun a o c ha => ?_⟩
  · rw [State.get_set]
    by_cases h : v = v'
    · subst h
      rw [hv, Option.some.injEq] at hv'
      subst hv'
      rw [ite_eq_left rfl, Mem.read_write_eight _ _ _ (by omega)]
    · have hk' := hL.slot_lt_n hv'
      have hne : k ≠ k' := fun e => h (hL.slot_inj v v' k hv (e ▸ hv'))
      rw [ite_eq_right h, read_write_apart _ _ (by omega)]
      exact hvs v' k' hv'
  · rw [State.arr_set]
    obtain ⟨hsz, hr⟩ := has a o c ha
    have ho := hL.arr_in a o c ha
    exact ⟨hsz, fun j hj => by
      rw [read_write_apart _ _ (by omega)]
      exact hr j hj⟩

/-- Writing a hidden slot leaves the encoded state alone. -/
theorem Enc.hidden (hL : LayoutWF L) {σ : CT.State} {m : Mem} (hE : Enc L base σ m)
    {k : Nat} (h1 : L.hidden ≤ k) (h2 : k < L.nslots) (w : UInt64) :
    Enc L base σ (m.write (base.toNat + 8 * k) 8 w) := by
  obtain ⟨hvs, has⟩ := hE
  refine ⟨fun v' k' hv' => ?_, fun a o c ha => ?_⟩
  · have hk' := hL.slot_lt v' k' hv'
    rw [read_write_apart _ _ (by omega)]
    exact hvs v' k' hv'
  · obtain ⟨hsz, hr⟩ := has a o c ha
    have ho := hL.arr_in a o c ha
    exact ⟨hsz, fun j hj => by
      rw [read_write_apart _ _ (by omega)]
      exact hr j hj⟩

/-- Writing an array word below the capacity. -/
theorem Enc.store (hL : LayoutWF L) {σ : CT.State} {m : Mem} (hE : Enc L base σ m)
    (hm : base.toNat + L.size ≤ m.size) {a : Arr} {o c : Nat}
    (ha : L.arrs[a]? = some (o, c)) {i : Word} (hi : i.toNat < c) (w : Word) :
    Enc L base (σ.store a i w) (m.write (base.toNat + o + 8 * i.toNat) 8 w) := by
  obtain ⟨hvs, has⟩ := hE
  have ho := hL.arr_in a o c ha
  refine ⟨fun v' k' hv' => ?_, fun b ob cb hb => ?_⟩
  · have hk' := hL.slot_lt_n hv'
    rw [read_write_apart _ _ (by omega), State.get_store]
    exact hvs v' k' hv'
  · rw [State.arr_store]
    by_cases hab : a = b
    · subst hab
      rw [ha, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨hs, hr⟩ := has a o c ha
      rw [ite_eq_left rfl]
      refine ⟨by rw [size_setGrow]; omega, fun j hj => ?_⟩
      rw [getD_setGrow]
      by_cases hji : j = i.toNat
      · subst hji
        rw [ite_eq_left rfl, Mem.read_write_eight _ _ _ (by omega)]
      · rw [ite_eq_right hji, read_write_apart _ _ (by omega)]
        exact hr j hj
    · rw [ite_eq_right hab]
      obtain ⟨hs, hr⟩ := has b ob cb hb
      have hob := hL.arr_in b ob cb hb
      have hd := hL.arr_disj a b o c ob cb ha hb hab
      exact ⟨hs, fun j hj => by
        rw [read_write_apart _ _ (by omega)]
        exact hr j hj⟩

/-- What the emitted load computes is the interpreter's load: past the capacity, both give 0. -/
theorem Enc.load {σ : CT.State} {m : Mem} (hE : Enc L base σ m) {a : Arr}
    {o c : Nat} (ha : L.arrs[a]? = some (o, c)) (i : Word) :
    (if i.toNat < c then m.read (base.toNat + o + 8 * i.toNat) 8 else 0) = σ.load a i := by
  obtain ⟨hs, hr⟩ := hE.2 a o c ha
  unfold State.load
  split
  · rename_i h
    exact hr _ h
  · rename_i h
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl

/-! ## `Keep` -/

theorem Keep.refl (depth : Nat) (m : Mem) : Keep L base depth m m :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Keep.trans {depth : Nat} {m₁ m₂ m₃ : Mem} (h₁ : Keep L base depth m₁ m₂)
    (h₂ : Keep L base depth m₂ m₃) : Keep L base depth m₁ m₃ :=
  ⟨h₂.1.trans h₁.1, fun j hj => (h₂.2.1 j hj).trans (h₁.2.1 j hj),
    fun k h1 h2 => (h₂.2.2 k h1 h2).trans (h₁.2.2 k h1 h2)⟩

theorem Keep.mono {depth depth' : Nat} {m m' : Mem} (h : Keep L base depth' m m')
    (hd : depth ≤ depth') : Keep L base depth m m' :=
  ⟨h.1, h.2.1, fun k h1 h2 => h.2.2 k h1 (by omega)⟩

/-- An 8-byte write inside the block that misses the hidden slots below `depth`. -/
theorem Keep.write {depth : Nat} {m : Mem} {off : Nat} (v : UInt64)
    (hin : off + 8 ≤ L.size)
    (hmiss : ∀ k, L.hidden ≤ k → k < L.hidden + 3 * depth → off + 8 ≤ 8 * k ∨ 8 * k + 8 ≤ off) :
    Keep L base depth m (m.write (base.toNat + off) 8 v) := by
  refine ⟨Mem.size_write .., fun j hj => ?_, fun k h1 h2 => ?_⟩
  · rcases hj with hj | hj
    · exact Mem.byte_write_of_lt _ _ _ _ _ (by omega)
    · exact Mem.byte_write_of_ge _ _ _ _ _ (by omega)
  · exact read_write_apart _ _ (by have := hmiss k h1 h2; omega)

/-- Writing a variable's slot. -/
theorem Keep.write_var (hL : LayoutWF L) {depth : Nat} {m : Mem} {v : Var} {k : Nat}
    (hv : L.slots[v]? = some k) (w : UInt64) :
    Keep L base depth m (m.write (base.toNat + 8 * k) 8 w) := by
  have := hL.slot_lt v k hv
  have := hL.size_ge
  have := hL.hidden_le
  exact Keep.write w (by omega) (fun k' h1 _ => by omega)

/-- Writing a hidden slot of depth `depth` or deeper. -/
theorem Keep.write_hidden (hL : LayoutWF L) {depth : Nat} {m : Mem} {k : Nat}
    (h1 : L.hidden + 3 * depth ≤ k) (h2 : k < L.nslots) (w : UInt64) :
    Keep L base depth m (m.write (base.toNat + 8 * k) 8 w) := by
  have := hL.size_ge
  exact Keep.write w (by omega) (fun k' _ h => by omega)

/-- Writing an array word below the capacity. -/
theorem Keep.write_elem (hL : LayoutWF L) {depth : Nat} {m : Mem} {a : Arr} {o c j : Nat}
    (hd : L.hidden + 3 * depth ≤ L.nslots) (ha : L.arrs[a]? = some (o, c)) (hj : j < c)
    (w : UInt64) :
    Keep L base depth m (m.write (base.toNat + o + 8 * j) 8 w) := by
  have := hL.arr_in a o c ha
  have := hL.hidden_le
  rw [Nat.add_assoc]
  exact Keep.write w (by omega) (fun k' _ h => by omega)

end

end WasmProof
