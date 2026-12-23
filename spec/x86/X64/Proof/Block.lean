import X64.Proof.Mem

/-!
# The context block: slots and array words do not overlap, and `Enc` after a write

Each lemma is about one 8-byte write to the block: a variable's slot (`Enc.set`), a hidden slot
(`Enc.hidden`), or an array word below the capacity (`Enc.store`); `Enc.load` reads an array
word, or 0 past the capacity, as the interpreter does. `Outside.write` and `Keep.write` say what
such a write leaves alone. (The same as `spec/a64/A64/Proof/Block.lean`, over this model's
memory.)
-/

namespace X64.Proof

open X86 CT

theorem slot_apart {F : Frame} (hF : F.WF) {k k' : Nat} (hk : k < F.L.nslots)
    (hk' : k' < F.L.nslots) (hne : k ≠ k') : Apart (F.slot k) (F.slot k') := by
  have h1 := hF.block_nowrap
  have h2 := hF.layout.size_ge
  exact apart_of (by omega) (by omega) (by omega)

theorem slot_elem_apart {F : Frame} (hF : F.WF) {k : Nat} (hk : k < F.L.nslots) {a : Arr}
    {o c j : Nat} (ha : F.L.arrs[a]? = some (o, c)) (hj : j < c) :
    Apart (F.slot k) (F.elem o j) := by
  have h1 := hF.block_nowrap
  have h2 := hF.layout.size_ge
  have h3 := hF.layout.arr_in a o c ha
  exact apart_of (by omega) (by omega) (by omega)

theorem elem_apart {F : Frame} (hF : F.WF) {a b : Arr} {oa ca ob cb ja jb : Nat}
    (ha : F.L.arrs[a]? = some (oa, ca)) (hb : F.L.arrs[b]? = some (ob, cb)) (hja : ja < ca)
    (hjb : jb < cb) (hne : a ≠ b ∨ ja ≠ jb) : Apart (F.elem oa ja) (F.elem ob jb) := by
  have h1 := hF.block_nowrap
  have ia := hF.layout.arr_in a oa ca ha
  have ib := hF.layout.arr_in b ob cb hb
  by_cases hab : a = b
  · subst hab
    rw [ha, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have : ja ≠ jb := hne.resolve_left (fun h => h rfl)
    exact apart_of (by omega) (by omega) (by omega)
  · have := hF.layout.arr_disj a b oa ca ob cb ha hb hab
    exact apart_of (by omega) (by omega) (by omega)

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

/-- Writing a variable's slot. -/
theorem Enc.set {F : Frame} (hF : F.WF) {σ : CT.State} {m : Mem} (hE : Enc F σ m)
    {v : Var} {k : Nat} (hv : F.L.slots[v]? = some k) (w : Word) :
    Enc F (σ.set v w) (m.writeSize .q (F.slot k) w.toBitVec) := by
  obtain ⟨hvs, has⟩ := hE
  have hk := hF.layout.slot_lt v k hv
  have hkn : k < F.L.nslots := Nat.lt_of_lt_of_le hk hF.layout.hidden_le
  refine ⟨fun v' k' hv' => ?_, fun a o c ha => ?_⟩
  · rw [State.get_set]
    by_cases h : v = v'
    · subst h
      rw [hv, Option.some.injEq] at hv'
      subst hv'
      rw [ite_eq_left rfl, rd64_write64_same]
    · have hk' := hF.layout.slot_lt v' k' hv'
      have hne : k ≠ k' := fun e => h (hF.layout.slot_inj v v' k hv (e ▸ hv'))
      rw [ite_eq_right h, rd64_write64_apart _
        (slot_apart hF hkn (Nat.lt_of_lt_of_le hk' hF.layout.hidden_le) hne)]
      exact hvs v' k' hv'
  · rw [State.arr_set]
    obtain ⟨hs, hr⟩ := has a o c ha
    exact ⟨hs, fun j hj => by
      rw [rd64_write64_apart _ (slot_elem_apart hF hkn ha hj)]
      exact hr j hj⟩

/-- Writing a hidden slot leaves the encoded state alone. -/
theorem Enc.hidden {F : Frame} (hF : F.WF) {σ : CT.State} {m : Mem}
    (hE : Enc F σ m) {k : Nat} (h1 : F.L.hidden ≤ k) (h2 : k < F.L.nslots) (w : BitVec 64) :
    Enc F σ (m.writeSize .q (F.slot k) w) := by
  obtain ⟨hvs, has⟩ := hE
  refine ⟨fun v' k' hv' => ?_, fun a o c ha => ?_⟩
  · have hk' := hF.layout.slot_lt v' k' hv'
    have := hF.layout.hidden_le
    rw [rd64_write64_apart _ (slot_apart hF h2 (by omega) (by omega))]
    exact hvs v' k' hv'
  · obtain ⟨hs, hr⟩ := has a o c ha
    exact ⟨hs, fun j hj => by
      rw [rd64_write64_apart _ (slot_elem_apart hF h2 ha hj)]
      exact hr j hj⟩

/-- Writing an array word below the capacity. -/
theorem Enc.store {F : Frame} (hF : F.WF) {σ : CT.State} {m : Mem}
    (hE : Enc F σ m) {a : Arr} {o c : Nat} (ha : F.L.arrs[a]? = some (o, c)) {i : Word}
    (hi : i.toNat < c) (w : Word) :
    Enc F (σ.store a i w) (m.writeSize .q (F.elem o i.toNat) w.toBitVec) := by
  obtain ⟨hvs, has⟩ := hE
  refine ⟨fun v' k' hv' => ?_, fun b ob cb hb => ?_⟩
  · have hk' := hF.layout.slot_lt v' k' hv'
    have hkn : k' < F.L.nslots := Nat.lt_of_lt_of_le hk' hF.layout.hidden_le
    rw [rd64_write64_apart _ (slot_elem_apart hF hkn ha hi).symm, State.get_store]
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
        rw [ite_eq_left rfl, rd64_write64_same]
      · rw [ite_eq_right hji, rd64_write64_apart _
          (elem_apart hF ha ha hi hj (Or.inr (fun e => hji e.symm)))]
        exact hr j hj
    · rw [ite_eq_right hab]
      obtain ⟨hs, hr⟩ := has b ob cb hb
      exact ⟨hs, fun j hj => by
        rw [rd64_write64_apart _ (elem_apart hF ha hb hi hj (Or.inl hab))]
        exact hr j hj⟩

/-- What the emitted load computes is the interpreter's load: past the capacity, both give 0. -/
theorem Enc.load {F : Frame} {σ : CT.State} {m : Mem} (hE : Enc F σ m) {a : Arr}
    {o c : Nat} (ha : F.L.arrs[a]? = some (o, c)) (i : Word) :
    (if i.toNat < c then rd64 m (F.elem o i.toNat) else 0) = (σ.load a i).toBitVec := by
  obtain ⟨hs, hr⟩ := hE.2 a o c ha
  unfold State.load
  split
  · rename_i h
    exact hr _ h
  · rename_i h
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl


/-! ## Writes inside the block -/

theorem slot_lt_nslots {F : Frame} (hF : F.WF) {v : Var} {k : Nat} (hv : F.L.slots[v]? = some k) :
    k < F.L.nslots :=
  Nat.lt_of_lt_of_le (hF.layout.slot_lt v k hv) hF.layout.hidden_le

/-- A write of 8 bytes inside the block leaves memory outside it alone. -/
theorem Outside.write {F : Frame} (hF : F.WF) {m : Mem} {x : Nat} (hx : x + 8 ≤ F.L.size)
    (v : BitVec 64) : Outside F m (m.writeSize .q (F.bb + BitVec.ofNat 64 x) v) := by
  intro c hc
  apply read_write64_out
  have h1 := hF.block_nowrap
  simp only [Frame.InBlock] at hc
  bv_omega

theorem Outside.write_slot {F : Frame} (hF : F.WF) {m : Mem} {k : Nat} (hk : k < F.L.nslots)
    (v : BitVec 64) : Outside F m (m.writeSize .q (F.slot k) v) :=
  Outside.write hF (by have := hF.layout.size_ge; omega) v

theorem Outside.write_elem {F : Frame} (hF : F.WF) {m : Mem} {a : Arr} {o c j : Nat}
    (ha : F.L.arrs[a]? = some (o, c)) (hj : j < c) (v : BitVec 64) :
    Outside F m (m.writeSize .q (F.elem o j) v) :=
  Outside.write hF (by have := hF.layout.arr_in a o c ha; omega) v

/-- A write to a slot outside the hidden slots of depth below `d` keeps them. -/
theorem Keep.write_slot {F : Frame} (hF : F.WF) {d : Nat} (hd : F.L.hidden + 3 * d ≤ F.L.nslots)
    {m : Mem} {k : Nat} (hk : k < F.L.nslots) (hk' : k < F.L.hidden ∨ F.L.hidden + 3 * d ≤ k)
    (v : BitVec 64) : Keep F d m (m.writeSize .q (F.slot k) v) := by
  intro k' h1 h2
  apply rd64_write64_apart
  exact slot_apart hF hk (by omega) (by omega)

theorem Keep.write_elem {F : Frame} (hF : F.WF) {d : Nat} (hd : F.L.hidden + 3 * d ≤ F.L.nslots)
    {m : Mem} {a : Arr} {o c j : Nat} (ha : F.L.arrs[a]? = some (o, c)) (hj : j < c)
    (v : BitVec 64) : Keep F d m (m.writeSize .q (F.elem o j) v) := by
  intro k' h1 h2
  apply rd64_write64_apart
  exact (slot_elem_apart hF (by omega) ha hj).symm

end X64.Proof
