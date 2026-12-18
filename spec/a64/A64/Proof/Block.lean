import A64.Proof.Mem

/-!
# The context block: slots and array words do not overlap, and `Enc` after a store

`Apart a b` says the 8 bytes at `a` and the 8 bytes at `b` do not overlap, counting addresses
mod 2^64.
-/

namespace A64.Proof

open Arm64 AsmCore CT

def Apart (a b : BitVec 64) : Prop := 8 ≤ (b - a).toNat ∧ 8 ≤ (a - b).toNat

theorem Apart.symm {a b : BitVec 64} (h : Apart a b) : Apart b a := ⟨h.2, h.1⟩

theorem read64_write64_apart (m : Mem LinuxVmMeta) {a b : BitVec 64} (h : Apart a b)
    (v : BitVec 64) : (m.write64 a v).read64 b = m.read64 b :=
  read64_write64_disj m a b v h.1 h.2

theorem slot_apart {F : Frame} (hF : F.WF) {k k' : Nat} (hk : k < F.L.nslots)
    (hk' : k' < F.L.nslots) (hne : k ≠ k') : Apart (F.slot k) (F.slot k') := by
  sorry

theorem slot_elem_apart {F : Frame} (hF : F.WF) {k : Nat} (hk : k < F.L.nslots) {a : Arr}
    {o c j : Nat} (ha : F.L.arrs[a]? = some (o, c)) (hj : j < c) :
    Apart (F.slot k) (F.elem o j) := by
  sorry

theorem elem_apart {F : Frame} (hF : F.WF) {a b : Arr} {oa ca ob cb ja jb : Nat}
    (ha : F.L.arrs[a]? = some (oa, ca)) (hb : F.L.arrs[b]? = some (ob, cb)) (hja : ja < ca)
    (hjb : jb < cb) (hne : a ≠ b ∨ ja ≠ jb) : Apart (F.elem oa ja) (F.elem ob jb) := by
  sorry

/-- Writing a variable's slot. -/
theorem Enc.set {F : Frame} (hF : F.WF) {σ : CT.State} {m : Mem LinuxVmMeta} (hE : Enc F σ m)
    {v : Var} {k : Nat} (hv : F.L.slots[v]? = some k) (w : Word) :
    Enc F (σ.set v w) (m.write64 (F.slot k) w.toBitVec) := by
  sorry

/-- Writing a hidden slot leaves the encoded state alone. -/
theorem Enc.hidden {F : Frame} (hF : F.WF) {σ : CT.State} {m : Mem LinuxVmMeta}
    (hE : Enc F σ m) {k : Nat} (h1 : F.L.hidden ≤ k) (h2 : k < F.L.nslots) (w : BitVec 64) :
    Enc F σ (m.write64 (F.slot k) w) := by
  sorry

/-- Writing an array word below the capacity. -/
theorem Enc.store {F : Frame} (hF : F.WF) {σ : CT.State} {m : Mem LinuxVmMeta}
    (hE : Enc F σ m) {a : Arr} {o c : Nat} (ha : F.L.arrs[a]? = some (o, c)) {i : Word}
    (hi : i.toNat < c) (w : Word) :
    Enc F (σ.store a i w) (m.write64 (F.elem o i.toNat) w.toBitVec) := by
  sorry

/-- What the emitted load computes is the interpreter's load: past the capacity, both give 0. -/
theorem Enc.load {F : Frame} {σ : CT.State} {m : Mem LinuxVmMeta} (hE : Enc F σ m) {a : Arr}
    {o c : Nat} (ha : F.L.arrs[a]? = some (o, c)) (i : Word) :
    (if i.toNat < c then m.read64 (F.elem o i.toNat) else 0) = (σ.load a i).toBitVec := by
  sorry

end A64.Proof
