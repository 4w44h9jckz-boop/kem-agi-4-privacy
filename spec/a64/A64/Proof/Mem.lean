import A64.Proof.Basic

/-!
# Memory: reads after writes, the block, the code

Byte ranges are compared with wrapping subtraction: the 8 bytes at `a` and the 8 bytes at `b`
are apart when `b - a` and `a - b`, as 64-bit words, are both at least 8.
-/

namespace A64.Proof

open Arm64 AsmCore CT

/-! ## Bytes -/

section Bytes

variable {V : Type} [VmMeta V]

theorem read8_write8 (m : Mem V) (addr a : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).read8 a = if a = addr then val else m.read8 a := by
  unfold Mem.read8 Mem.write8
  by_cases h : a = addr <;> simp [h]

theorem perm_write8 (m : Mem V) (addr a : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).perm a = m.perm a := by
  unfold Mem.perm Mem.write8
  by_cases h : a = addr
  · subst h; rcases m.cells a with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> simp
  · simp [h]

/-- A store leaves a byte readable: it clears `lazyFree`. -/
theorem metaReadable_write8 (m : Mem LinuxVmMeta) (addr a : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).metaReadable a = if a = addr then true else m.metaReadable a := by
  unfold Mem.metaReadable Mem.write8
  by_cases h : a = addr
  · subst h
    rcases m.cells a with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> simp [VmMeta.readable, VmMeta.onWrite]
  · simp [h]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

theorem bytes32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

/-- A byte none of the 8 written bytes reads as before. -/
theorem read8_write64_ne (m : Mem V) (a v c : BitVec 64)
    (h : ∀ j, j < 8 → c ≠ a + BitVec.ofNat 64 j) : (m.write64 a v).read8 c = m.read8 c := by
  simp only [Mem.write64, read8_write8, ite_eq_right (h 0 (by decide)), ite_eq_right (h 1 (by decide)),
    ite_eq_right (h 2 (by decide)), ite_eq_right (h 3 (by decide)), ite_eq_right (h 4 (by decide)),
    ite_eq_right (h 5 (by decide)), ite_eq_right (h 6 (by decide)), ite_eq_right (h 7 (by decide))]

theorem metaReadable_write64 (m : Mem LinuxVmMeta) (a v c : BitVec 64)
    (h : m.metaReadable c = true) : (m.write64 a v).metaReadable c = true := by
  simp only [Mem.write64, metaReadable_write8, h]
  simp

theorem add_one_add_ofNat (a : BitVec 64) (j : Nat) :
    a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

omit [VmMeta V] in
theorem allPerm_iff (m : Mem V) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m.allPerm p a n = true ↔ ∀ j, j < n → p (m.perm (a + BitVec.ofNat 64 j)) = true := by
  induction n generalizing a with
  | zero => simp [Mem.allPerm]
  | succ n ih =>
    simp only [Mem.allPerm, Bool.and_eq_true, ih, add_one_add_ofNat]
    constructor
    · rintro ⟨h0, h⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j => exact h j (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun j hj => h (j + 1) (by omega)⟩

theorem allMetaReadable_iff (m : Mem V) (a : BitVec 64) (n : Nat) :
    m.allMetaReadable a n = true ↔ ∀ j, j < n → m.metaReadable (a + BitVec.ofNat 64 j) = true := by
  induction n generalizing a with
  | zero => simp [Mem.allMetaReadable]
  | succ n ih =>
    simp only [Mem.allMetaReadable, Bool.and_eq_true, ih, add_one_add_ofNat]
    constructor
    · rintro ⟨h0, h⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j => exact h j (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun j hj => h (j + 1) (by omega)⟩

omit [VmMeta V] in
theorem allPerm_congr {m m' : Mem V} (h : ∀ a, m.perm a = m'.perm a) (p : Option Perm → Bool)
    (a : BitVec 64) (n : Nat) : m.allPerm p a n = m'.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Mem.allPerm, h, ih]

end Bytes

/-- Two byte ranges of 8 apart share no byte. -/
theorem add_ne_of_apart {a b : BitVec 64} (h1 : 8 ≤ (b - a).toNat) (h2 : 8 ≤ (a - b).toNat)
    {i j : Nat} (hi : i < 8) (hj : j < 8) : b + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro h
  have := congrArg BitVec.toNat h
  simp [BitVec.toNat_add, BitVec.toNat_sub] at this h1 h2
  omega

theorem read64_write64_same (m : Mem LinuxVmMeta) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  simp only [Mem.read64, Mem.write64, read8_write8]
  simpa using bytes64 v

theorem read64_write64_disj (m : Mem LinuxVmMeta) (a b v : BitVec 64)
    (h1 : 8 ≤ (b - a).toNat) (h2 : 8 ≤ (a - b).toNat) :
    (m.write64 a v).read64 b = m.read64 b := by
  have h (i : Nat) (hi : i < 8) := read8_write64_ne m a v (b + BitVec.ofNat 64 i)
    (fun j hj => add_ne_of_apart h1 h2 hi hj)
  simp only [Mem.read64, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem perm_write64 (m : Mem LinuxVmMeta) (a v c : BitVec 64) :
    (m.write64 a v).perm c = m.perm c := by
  simp only [Mem.write64, perm_write8]

/-- A store of 8 bytes inside the block keeps `MemOK`. -/
theorem MemOK.write64 {F : Frame} {m : Mem LinuxVmMeta} (h : MemOK F m) {a : BitVec 64}
    (ha : ∀ j, j < 8 → F.InBlock (a + BitVec.ofNat 64 j)) (v : BitVec 64) :
    MemOK F (m.write64 a v) := by
  refine ⟨fun c => by rw [perm_write64, h.1], fun c hc => ?_, fun c hc => ?_⟩
  · rw [read8_write64_ne, h.2.1 c hc]
    intro j hj he
    exact hc (he ▸ ha j hj)
  · exact metaReadable_write64 m a v c (h.2.2 c hc)

theorem slot_in {F : Frame} (hF : F.WF) {k : Nat} (hk : k < F.L.nslots) :
    ∀ j, j < 8 → F.InBlock (F.slot k + BitVec.ofNat 64 j) := by
  intro j hj
  have h1 := hF.layout.size_ge
  have h2 := hF.block_nowrap
  simp only [Frame.InBlock, Frame.slot]
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem elem_in {F : Frame} (hF : F.WF) {o j : Nat} (h : o + 8 * j + 8 ≤ F.L.size) :
    ∀ t, t < 8 → F.InBlock (F.elem o j + BitVec.ofNat 64 t) := by
  intro t ht
  have h2 := hF.block_nowrap
  simp only [Frame.InBlock, Frame.elem]
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem canRead_block {F : Frame} (hF : F.WF) {m : Mem LinuxVmMeta} (h : MemOK F m)
    {a : BitVec 64} (ha : ∀ j, j < 8 → F.InBlock (a + BitVec.ofNat 64 j)) :
    m.canRead a 8 = true := by
  simp only [Mem.canRead, Bool.and_eq_true, allPerm_iff, allMetaReadable_iff]
  refine ⟨fun j hj => ?_, fun j hj => h.2.2 _ (ha j hj)⟩
  rw [h.1, hF.block_perm _ (ha j hj)]
  rfl

theorem canWrite_block {F : Frame} (hF : F.WF) {m : Mem LinuxVmMeta} (h : MemOK F m)
    {a : BitVec 64} (ha : ∀ j, j < 8 → F.InBlock (a + BitVec.ofNat 64 j)) :
    m.canWrite a 8 = true := by
  simp only [Mem.canWrite, allPerm_iff]
  intro j hj
  rw [h.1, hF.block_perm _ (ha j hj)]
  rfl

/-- The code fetches back from any memory that differs from the memory at the call only in
the block. -/
theorem fetch_MemOK {F : Frame} (hF : F.WF) (prog : Program) {m : Mem LinuxVmMeta}
    (h : MemOK F m) {k : Nat} (hk : k < F.C.size) :
    CpuProgram.fetchMem prog m (F.pcAt k) = some F.C[k] := by
  rw [← hF.fetch k hk]
  have hx : m.canExec (F.pcAt k) 4 = F.m0.canExec (F.pcAt k) 4 :=
    allPerm_congr h.1 _ _ _
  have hr : m.read32 (F.pcAt k) = F.m0.read32 (F.pcAt k) := by
    simp only [Mem.read32, h.2.1 _ (hF.code_out k hk 0 (by decide)),
      h.2.1 _ (hF.code_out k hk 1 (by decide)), h.2.1 _ (hF.code_out k hk 2 (by decide)),
      h.2.1 _ (hF.code_out k hk 3 (by decide))]
  unfold CpuProgram.fetchMem
  rw [hx, hr]

theorem fetch_ret {F : Frame} (hF : F.WF) (prog : Program) {m : Mem LinuxVmMeta}
    (h : MemOK F m) : CpuProgram.fetchMem prog m F.ret = none := by
  unfold CpuProgram.fetchMem
  rcases hF.ret_halts with h1 | h1
  · simp [h1]
  · have hx : m.canExec F.ret 4 = F.m0.canExec F.ret 4 := allPerm_congr h.1 _ _ _
    simp [hx, h1]

/-- Four bytes of a word at an aligned executable address fetch as the word's decoding. -/
theorem fetch_of_bytes (prog : Program) {m : Mem LinuxVmMeta} {pc : BitVec 64} {w : BitVec 32}
    {i : Instr} (halign : pc.toNat % 4 = 0)
    (hbytes : ∀ j, j < 4 → m.read8 (pc + BitVec.ofNat 64 j) = w.extractLsb' (8 * j) 8)
    (hperm : ∀ j, j < 4 → (m.perm (pc + BitVec.ofNat 64 j)).x = true)
    (hdec : decode w = some i) :
    CpuProgram.fetchMem prog m pc = some i := by
  have hx : m.canExec pc 4 = true := (allPerm_iff m _ pc 4).2 hperm
  have hr : m.read32 pc = w := by
    simp only [Mem.read32, hbytes 0 (by decide), hbytes 1 (by decide), hbytes 2 (by decide),
      hbytes 3 (by decide)]
    exact bytes32 w
  unfold CpuProgram.fetchMem
  simp [halign, hx, hr, hdec]

end A64.Proof
