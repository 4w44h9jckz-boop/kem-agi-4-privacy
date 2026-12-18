import A64.Proof.Basic

/-!
# Memory: reads after writes, the block, the code

Byte ranges are compared with wrapping subtraction: the 8 bytes at `a` and the 8 bytes at `b`
are apart when `b - a` and `a - b`, as 64-bit words, are both at least 8.
-/

namespace A64.Proof

open Arm64 AsmCore CT

theorem read64_write64_same (m : Mem LinuxVmMeta) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  sorry

theorem read64_write64_disj (m : Mem LinuxVmMeta) (a b v : BitVec 64)
    (h1 : 8 ≤ (b - a).toNat) (h2 : 8 ≤ (a - b).toNat) :
    (m.write64 a v).read64 b = m.read64 b := by
  sorry

theorem perm_write64 (m : Mem LinuxVmMeta) (a v c : BitVec 64) :
    (m.write64 a v).perm c = m.perm c := by
  sorry

/-- A store of 8 bytes inside the block keeps `MemOK`. -/
theorem MemOK.write64 {F : Frame} {m : Mem LinuxVmMeta} (h : MemOK F m) {a : BitVec 64}
    (ha : ∀ j, j < 8 → F.InBlock (a + BitVec.ofNat 64 j)) (v : BitVec 64) :
    MemOK F (m.write64 a v) := by
  sorry

theorem slot_in {F : Frame} (hF : F.WF) {k : Nat} (hk : k < F.L.nslots) :
    ∀ j, j < 8 → F.InBlock (F.slot k + BitVec.ofNat 64 j) := by
  sorry

theorem elem_in {F : Frame} (hF : F.WF) {o j : Nat} (h : o + 8 * j + 8 ≤ F.L.size) :
    ∀ t, t < 8 → F.InBlock (F.elem o j + BitVec.ofNat 64 t) := by
  sorry

theorem canRead_block {F : Frame} (hF : F.WF) {m : Mem LinuxVmMeta} (h : MemOK F m)
    {a : BitVec 64} (ha : ∀ j, j < 8 → F.InBlock (a + BitVec.ofNat 64 j)) :
    m.canRead a 8 = true := by
  sorry

theorem canWrite_block {F : Frame} (hF : F.WF) {m : Mem LinuxVmMeta} (h : MemOK F m)
    {a : BitVec 64} (ha : ∀ j, j < 8 → F.InBlock (a + BitVec.ofNat 64 j)) :
    m.canWrite a 8 = true := by
  sorry

/-- The code fetches back from any memory that differs from the memory at the call only in
the block. -/
theorem fetch_MemOK {F : Frame} (hF : F.WF) (prog : Program) {m : Mem LinuxVmMeta}
    (h : MemOK F m) {k : Nat} (hk : k < F.C.size) :
    CpuProgram.fetchMem prog m (F.pcAt k) = some F.C[k] := by
  sorry

theorem fetch_ret {F : Frame} (hF : F.WF) (prog : Program) {m : Mem LinuxVmMeta}
    (h : MemOK F m) : CpuProgram.fetchMem prog m F.ret = none := by
  sorry

/-- Four bytes of a word at an aligned executable address fetch as the word's decoding. -/
theorem fetch_of_bytes (prog : Program) {m : Mem LinuxVmMeta} {pc : BitVec 64} {w : BitVec 32}
    {i : Instr} (halign : pc.toNat % 4 = 0)
    (hbytes : ∀ j, j < 4 → m.read8 (pc + BitVec.ofNat 64 j) = w.extractLsb' (8 * j) 8)
    (hperm : ∀ j, j < 4 → (m.perm (pc + BitVec.ofNat 64 j)).x = true)
    (hdec : decode w = some i) :
    CpuProgram.fetchMem prog m pc = some i := by
  sorry

end A64.Proof
