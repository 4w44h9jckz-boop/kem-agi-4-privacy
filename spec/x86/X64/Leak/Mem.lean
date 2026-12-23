import X64.Leak.Basic

/-!
# The memory of note 000015's model, and the context block in it

The model's memory is a function from addresses to bytes. A `mov` of 64 bits reads the 8 bytes
at `a`, little-endian (`rd`, which is `Mem.word m a 8 0`), and writes them (`wr`, which is
`Mem.write m a 8 [v]`). `rd_wr_same` reads a write back, `rd_wr_apart` reads past it, and
`wr_out` reads a byte outside it.

`Enc`, `Outside` and `Keep` are those of `X64/Proof/Basic.lean` over this memory, and the
lemmas after them are `X64/Proof/Block.lean`'s, with the same proofs: what an 8-byte write to a
slot or an array word does to the IR state the block holds, to the memory outside the block,
and to the hidden slots of the loops around the code.
-/

namespace X64.Leak

open X86 CT
open X64.Proof (Frame Apart apart_of slot_apart slot_elem_apart elem_apart size_setGrow
  getD_setGrow slot_lt_nslots add_one_add_ofNat)

/-- The 8 bytes at `a`, little-endian. -/
def rd (m : Mem) (a : W) : W := Isa.Core.Mem.word m a 8 0

/-- Write `v` to the 8 bytes at `a`, little-endian. -/
def wr (m : Mem) (a v : W) : Mem := Isa.Core.Mem.write m a 8 [v]

theorem rd_def (m : Mem) (a : W) : rd m a = BitVec.ofNat 64 (Isa.Core.Mem.readNat m a 8) := by
  simp [rd, Isa.Core.Mem.word]

theorem readNat_congr {m m' : Mem} : ∀ {a : W} {n : Nat},
    (∀ i, i < n → m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) →
    Isa.Core.Mem.readNat m' a n = Isa.Core.Mem.readNat m a n
  | _, 0, _ => rfl
  | a, n + 1, h => by
    simp only [Isa.Core.Mem.readNat]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have h1 : ∀ i, i < n → m' (a + 1 + BitVec.ofNat 64 i) = m (a + 1 + BitVec.ofNat 64 i) :=
      fun i hi => by
        have := h (i + 1) (by omega)
        rwa [← add_one_add_ofNat] at this
    rw [h0, readNat_congr h1]

theorem readNat_bytes {m : Mem} : ∀ {a : W} {N : Nat} {n : Nat},
    (∀ i, i < n → (m (a + BitVec.ofNat 64 i)).toNat = N / 256 ^ i % 256) →
    Isa.Core.Mem.readNat m a n = N % 256 ^ n
  | _, _, 0, _ => by simp [Isa.Core.Mem.readNat, Nat.mod_one]
  | a, N, n + 1, h => by
    simp only [Isa.Core.Mem.readNat]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero, Nat.pow_zero, Nat.div_one] at h0
    have h1 : ∀ i, i < n → (m (a + 1 + BitVec.ofNat 64 i)).toNat = N / 256 / 256 ^ i % 256 :=
      fun i hi => by
        have := h (i + 1) (by omega)
        rwa [← add_one_add_ofNat, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at this
    rw [h0, readNat_bytes h1, Nat.pow_succ', Nat.mod_mul]

theorem wr_apply (m : Mem) (a v x : W) :
    wr m a v x = if (x - a).toNat < 8 then BitVec.ofNat 8 (v.toNat >>> (8 * (x - a).toNat))
      else m x := by
  simp only [wr, Isa.Core.Mem.write, Isa.Core.byteOf]
  split
  · rename_i h
    rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    rfl
  · rfl

theorem wr_out (m : Mem) (a v c : W) (h : 8 ≤ (c - a).toNat) : wr m a v c = m c := by
  rw [wr_apply, ite_eq_right (by omega)]

theorem rd_wr_same (m : Mem) (a v : W) : rd (wr m a v) a = v := by
  rw [rd_def, readNat_bytes (N := v.toNat) fun i hi => by
    have e : (a + BitVec.ofNat 64 i - a).toNat = i := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.isLt
      omega
    rw [wr_apply, e, ite_eq_left hi, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.pow_mul]]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (show v.toNat < 256 ^ 8 from v.isLt)]

/-- Eight bytes read the same in two memories that agree on them. -/
theorem rd_congr {m m' : Mem} {a : W}
    (h : ∀ i, i < 8 → m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) :
    rd m' a = rd m a := by
  rw [rd_def, rd_def, readNat_congr h]

theorem rd_wr_apart (m : Mem) {a b : W} (h : Apart a b) (v : W) : rd (wr m a v) b = rd m b := by
  apply rd_congr
  intro i hi
  apply wr_out
  have h1 := h.1; have h2 := h.2
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 ⊢
  have := a.isLt; have := b.isLt
  omega

/-- The block holds the IR state `σ`. -/
def Enc (F : Frame) (σ : CT.State) (m : Mem) : Prop :=
  (∀ (v : Var) (k : Nat), F.L.slots[v]? = some k → rd m (F.slot k) = (σ.get v).toBitVec) ∧
  (∀ (a : Arr) (o c : Nat), F.L.arrs[a]? = some (o, c) →
    (σ.arr a).size ≤ c ∧ ∀ j, j < c → rd m (F.elem o j) = ((σ.arr a).getD j 0).toBitVec)

/-- Memory outside the block is the same. -/
def Outside (F : Frame) (m m' : Mem) : Prop := ∀ a, ¬ F.InBlock a → m' a = m a

theorem Outside.refl (F : Frame) (m : Mem) : Outside F m m := fun _ _ => rfl

theorem Outside.trans {F : Frame} {m1 m2 m3 : Mem} (h1 : Outside F m1 m2)
    (h2 : Outside F m2 m3) : Outside F m1 m3 := fun a ha => (h2 a ha).trans (h1 a ha)

/-- The hidden slots of the loops around depth `d` are the same. -/
def Keep (F : Frame) (d : Nat) (m m' : Mem) : Prop :=
  ∀ k, F.L.hidden ≤ k → k < F.L.hidden + 3 * d → rd m' (F.slot k) = rd m (F.slot k)

theorem Keep.refl (F : Frame) (d : Nat) (m : Mem) : Keep F d m m := fun _ _ _ => rfl

theorem Keep.trans {F : Frame} {d : Nat} {m1 m2 m3 : Mem} (h1 : Keep F d m1 m2)
    (h2 : Keep F d m2 m3) : Keep F d m1 m3 := fun k a b => (h2 k a b).trans (h1 k a b)

theorem Keep.mono {F : Frame} {d d' : Nat} {m m' : Mem} (h : Keep F d' m m') (hd : d ≤ d') :
    Keep F d m m' := fun k a b => h k a (by omega)

/-- Writing a variable's slot. -/
theorem Enc.set {F : Frame} (hF : F.WF) {σ : CT.State} {m : Mem} (hE : Enc F σ m)
    {v : Var} {k : Nat} (hv : F.L.slots[v]? = some k) (w : Word) :
    Enc F (σ.set v w) (wr m (F.slot k) w.toBitVec) := by
  obtain ⟨hvs, has⟩ := hE
  have hk := hF.layout.slot_lt v k hv
  have hkn : k < F.L.nslots := Nat.lt_of_lt_of_le hk hF.layout.hidden_le
  refine ⟨fun v' k' hv' => ?_, fun a o c ha => ?_⟩
  · rw [State.get_set]
    by_cases h : v = v'
    · subst h
      rw [hv, Option.some.injEq] at hv'
      subst hv'
      rw [ite_eq_left rfl, rd_wr_same]
    · have hk' := hF.layout.slot_lt v' k' hv'
      have hne : k ≠ k' := fun e => h (hF.layout.slot_inj v v' k hv (e ▸ hv'))
      rw [ite_eq_right h, rd_wr_apart _
        (slot_apart hF hkn (Nat.lt_of_lt_of_le hk' hF.layout.hidden_le) hne)]
      exact hvs v' k' hv'
  · rw [State.arr_set]
    obtain ⟨hs, hr⟩ := has a o c ha
    exact ⟨hs, fun j hj => by
      rw [rd_wr_apart _ (slot_elem_apart hF hkn ha hj)]
      exact hr j hj⟩

/-- Writing a hidden slot leaves the encoded state alone. -/
theorem Enc.hidden {F : Frame} (hF : F.WF) {σ : CT.State} {m : Mem}
    (hE : Enc F σ m) {k : Nat} (h1 : F.L.hidden ≤ k) (h2 : k < F.L.nslots) (w : BitVec 64) :
    Enc F σ (wr m (F.slot k) w) := by
  obtain ⟨hvs, has⟩ := hE
  refine ⟨fun v' k' hv' => ?_, fun a o c ha => ?_⟩
  · have hk' := hF.layout.slot_lt v' k' hv'
    have := hF.layout.hidden_le
    rw [rd_wr_apart _ (slot_apart hF h2 (by omega) (by omega))]
    exact hvs v' k' hv'
  · obtain ⟨hs, hr⟩ := has a o c ha
    exact ⟨hs, fun j hj => by
      rw [rd_wr_apart _ (slot_elem_apart hF h2 ha hj)]
      exact hr j hj⟩

/-- Writing an array word below the capacity. -/
theorem Enc.store {F : Frame} (hF : F.WF) {σ : CT.State} {m : Mem}
    (hE : Enc F σ m) {a : Arr} {o c : Nat} (ha : F.L.arrs[a]? = some (o, c)) {i : Word}
    (hi : i.toNat < c) (w : Word) :
    Enc F (σ.store a i w) (wr m (F.elem o i.toNat) w.toBitVec) := by
  obtain ⟨hvs, has⟩ := hE
  refine ⟨fun v' k' hv' => ?_, fun b ob cb hb => ?_⟩
  · have hk' := hF.layout.slot_lt v' k' hv'
    have hkn : k' < F.L.nslots := Nat.lt_of_lt_of_le hk' hF.layout.hidden_le
    rw [rd_wr_apart _ (slot_elem_apart hF hkn ha hi).symm, State.get_store]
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
        rw [ite_eq_left rfl, rd_wr_same]
      · rw [ite_eq_right hji, rd_wr_apart _
          (elem_apart hF ha ha hi hj (Or.inr (fun e => hji e.symm)))]
        exact hr j hj
    · rw [ite_eq_right hab]
      obtain ⟨hs, hr⟩ := has b ob cb hb
      exact ⟨hs, fun j hj => by
        rw [rd_wr_apart _ (elem_apart hF ha hb hi hj (Or.inl hab))]
        exact hr j hj⟩

/-- What the emitted load computes is the interpreter's load: past the capacity, both give 0. -/
theorem Enc.load {F : Frame} {σ : CT.State} {m : Mem} (hE : Enc F σ m) {a : Arr}
    {o c : Nat} (ha : F.L.arrs[a]? = some (o, c)) (i : Word) :
    (if i.toNat < c then rd m (F.elem o i.toNat) else 0) = (σ.load a i).toBitVec := by
  obtain ⟨hs, hr⟩ := hE.2 a o c ha
  unfold State.load
  split
  · rename_i h
    exact hr _ h
  · rename_i h
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl


/-! ## Writes inside the block -/

/-- A write of 8 bytes inside the block leaves memory outside it alone. -/
theorem Outside.write {F : Frame} (hF : F.WF) {m : Mem} {x : Nat} (hx : x + 8 ≤ F.L.size)
    (v : BitVec 64) : Outside F m (wr m (F.bb + BitVec.ofNat 64 x) v) := by
  intro c hc
  apply wr_out
  have h1 := hF.block_nowrap
  simp only [Frame.InBlock] at hc
  bv_omega

theorem Outside.write_slot {F : Frame} (hF : F.WF) {m : Mem} {k : Nat} (hk : k < F.L.nslots)
    (v : BitVec 64) : Outside F m (wr m (F.slot k) v) :=
  Outside.write hF (by have := hF.layout.size_ge; omega) v

theorem Outside.write_elem {F : Frame} (hF : F.WF) {m : Mem} {a : Arr} {o c j : Nat}
    (ha : F.L.arrs[a]? = some (o, c)) (hj : j < c) (v : BitVec 64) :
    Outside F m (wr m (F.elem o j) v) :=
  Outside.write hF (by have := hF.layout.arr_in a o c ha; omega) v

/-- A write to a slot outside the hidden slots of depth below `d` keeps them. -/
theorem Keep.write_slot {F : Frame} (hF : F.WF) {d : Nat} (hd : F.L.hidden + 3 * d ≤ F.L.nslots)
    {m : Mem} {k : Nat} (hk : k < F.L.nslots) (hk' : k < F.L.hidden ∨ F.L.hidden + 3 * d ≤ k)
    (v : BitVec 64) : Keep F d m (wr m (F.slot k) v) := by
  intro k' h1 h2
  apply rd_wr_apart
  exact slot_apart hF hk (by omega) (by omega)

theorem Keep.write_elem {F : Frame} (hF : F.WF) {d : Nat} (hd : F.L.hidden + 3 * d ≤ F.L.nslots)
    {m : Mem} {a : Arr} {o c j : Nat} (ha : F.L.arrs[a]? = some (o, c)) (hj : j < c)
    (v : BitVec 64) : Keep F d m (wr m (F.elem o j) v) := by
  intro k' h1 h2
  apply rd_wr_apart
  exact (slot_elem_apart hF (by omega) ha hj).symm

end X64.Leak
