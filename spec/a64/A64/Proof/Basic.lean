import A64.Emit
import Arm64.Trusted.Linux.Effects

/-!
# What the proof that the emitter is correct talks about (PLAN 13.3)

The machine is the model's Linux process state (`Arm64.State`); its traces are the model's
effect traces (`Arm64.StepsTrace`, `Arm64.Effect`). A `Frame` fixes where the code, the context
block and the return address are, and the memory before the call. `Frame.WF` collects what the
caller must provide: the code fetches back as `compile`'s instructions, the block is mapped
read-write and readable, the regions do not overlap or wrap, and returning halts the machine.

`Inv` is what holds between instructions: the machine runs, `PSTATE.DIT` is set, `x0` and
`x30` hold the block and the return address, and memory differs from the memory before the
call only inside the block. `Enc` says the block holds an IR state: each variable in its slot,
each array at its offset, with zeros between its size and its capacity.

`Run` is a run of the model in which each step is the only one possible, so that what is
proved about it holds for every run.

`Fits` says every store of a run lands below its array's capacity. When it fails, the emitted
code stops at `brk #1`; the interpreter grows the array instead.
-/

namespace A64.Proof

open Arm64 AsmCore CT

/-- Where the code and the block live, and the code itself. -/
structure Frame where
  /-- The function's instructions, as `compile` returns them. -/
  C : Array Instr
  L : Layout
  /-- Address of the first instruction. -/
  cb : BitVec 64
  /-- Address of the context block, passed in `x0`. -/
  bb : BitVec 64
  /-- Return address, passed in `x30`. -/
  ret : BitVec 64
  /-- Memory at the call. -/
  m0 : Mem LinuxVmMeta

namespace Frame

/-- Address of instruction `k`. -/
def pcAt (F : Frame) (k : Nat) : BitVec 64 := F.cb + BitVec.ofNat 64 (4 * k)

/-- `a` is a byte of the block. -/
def InBlock (F : Frame) (a : BitVec 64) : Prop := (a - F.bb).toNat < F.L.size

/-- Address of slot `k` of the block. -/
def slot (F : Frame) (k : Nat) : BitVec 64 := F.bb + BitVec.ofNat 64 (8 * k)

/-- Address of word `j` of the array at byte offset `o`. -/
def elem (F : Frame) (o j : Nat) : BitVec 64 := F.bb + BitVec.ofNat 64 (o + 8 * j)

end Frame

/-- What the layout must satisfy: variable slots are distinct and below the hidden slots, the
hidden slots fit, and each array sits after the slots, 8-aligned, inside the block, apart from
the others. `layout` satisfies it (`A64.Proof.layout_wf`). -/
structure _root_.A64.Layout.WF (L : Layout) : Prop where
  slot_lt : ∀ (v : Var) (k : Nat), L.slots[v]? = some k → k < L.hidden
  slot_inj : ∀ (v w : Var) (k : Nat), L.slots[v]? = some k → L.slots[w]? = some k → v = w
  hidden_le : L.hidden ≤ L.nslots
  size_ge : 8 * L.nslots ≤ L.size
  arr_in : ∀ (a : Arr) (o c : Nat), L.arrs[a]? = some (o, c) →
    8 * L.nslots ≤ o ∧ o % 8 = 0 ∧ 1 ≤ c ∧ o + 8 * c ≤ L.size
  arr_disj : ∀ (a b : Arr) (oa ca ob cb : Nat), L.arrs[a]? = some (oa, ca) →
    L.arrs[b]? = some (ob, cb) →
    a ≠ b → oa + 8 * ca ≤ ob ∨ ob + 8 * cb ≤ oa

/-- What the caller provides. -/
structure Frame.WF (F : Frame) : Prop where
  /-- Each instruction fetches back from the memory at the call. -/
  fetch : ∀ k (h : k < F.C.size),
    CpuProgram.fetchMem (default : Program) F.m0 (F.pcAt k) = some F.C[k]
  /-- The code does not wrap the address space. -/
  code_nowrap : F.cb.toNat + 4 * F.C.size ≤ 2 ^ 64
  /-- No byte of the code is in the block. -/
  code_out : ∀ k, k < F.C.size → ∀ j, j < 4 → ¬ F.InBlock (F.pcAt k + BitVec.ofNat 64 j)
  /-- The block does not wrap the address space. -/
  block_nowrap : F.bb.toNat + F.L.size ≤ 2 ^ 64
  block_perm : ∀ a, F.InBlock a → F.m0.perm a = some Perm.rw
  block_meta : ∀ a, F.InBlock a → F.m0.metaReadable a = true
  /-- Nothing executable sits at the return address. -/
  ret_halts : F.ret.toNat % 4 ≠ 0 ∨ F.m0.canExec F.ret 4 = false
  layout : F.L.WF

/-- Register `x n`. -/
def R (s : Arm64.State) (n : Nat) : BitVec 64 := s.readReg64 (x n)

/-- Memory differs from the memory at the call only inside the block, and the block stays
readable. Permissions never change. -/
def MemOK (F : Frame) (m : Mem LinuxVmMeta) : Prop :=
  (∀ a, m.perm a = F.m0.perm a) ∧
  (∀ a, ¬ F.InBlock a → m.read8 a = F.m0.read8 a) ∧
  (∀ a, F.InBlock a → m.metaReadable a = true)

/-- What holds between instructions. -/
def Inv (F : Frame) (s : Arm64.State) : Prop :=
  s.status = .Running ∧ s.dit = true ∧ R s 0 = F.bb ∧ R s 30 = F.ret ∧ MemOK F s.mem

/-- The block holds the IR state `σ`. -/
def Enc (F : Frame) (σ : CT.State) (m : Mem LinuxVmMeta) : Prop :=
  (∀ (v : Var) (k : Nat), F.L.slots[v]? = some k → m.read64 (F.slot k) = (σ.get v).toBitVec) ∧
  (∀ (a : Arr) (o c : Nat), F.L.arrs[a]? = some (o, c) →
    (σ.arr a).size ≤ c ∧ ∀ j, j < c → m.read64 (F.elem o j) = ((σ.arr a).getD j 0).toBitVec)

/-- `code` sits in the function at instruction `p`. -/
def Sub (C : Array Instr) (p : Nat) (code : Array Instr) : Prop :=
  ∀ k (h : k < code.size), C[p + k]? = some code[k]

/-- A run in which each step is the only step the model allows from its state. Every run of
the model from the same state that stops agrees with it (`Run.unique`). -/
inductive Run (prog : Program) : Arm64.State → Arm64.State → List Effect → Prop where
  | refl (s : Arm64.State) : Run prog s s []
  | step {s1 s2 s3 : Arm64.State} {tr : List Effect} (h : Step prog s1 s2)
      (huniq : ∀ s', Step prog s1 s' → s' = s2) (h2 : Run prog s2 s3 tr) :
      Run prog s1 s3 (stepEffects prog s1 s2 ++ tr)

/-- The trace has no effect whose timing the model does not know. -/
def NoVarTime (tr : List Effect) : Prop := ∀ e ∈ tr, e ≠ .varTime

/-! ## Stores within capacity -/

def loopAll (f : CT.State → Prop) (g : CT.State → CT.State) (i : Var) (lo : Word) :
    Nat → Nat → CT.State → Prop
  | 0, _, _ => True
  | n + 1, k, σ =>
    f (σ.set i (lo + k.toUInt64)) ∧ loopAll f g i lo n (k + 1) (g (σ.set i (lo + k.toUInt64)))

def whileAll (c : Exp) (f : CT.State → Prop) (g : CT.State → CT.State) :
    Nat → CT.State → Prop
  | 0, _ => True
  | n + 1, σ => eval σ c ≠ 0 → f σ ∧ whileAll c f g n (g σ)

/-- Every store of the run of `s` from `σ` lands below its array's capacity. -/
def Fits (L : Layout) : Stmt → CT.State → Prop
  | .store a i _, σ => ∀ o c : Nat, L.arrs[a]? = some (o, c) → (eval σ i).toNat < c
  | .seq s t, σ => Fits L s σ ∧ Fits L t (run s σ)
  | .ite c s t, σ => if eval σ c ≠ 0 then Fits L s σ else Fits L t σ
  | .loop i lo hi b, σ =>
    loopAll (Fits L b) (run b) i (eval σ lo) (iters (eval σ lo) (eval σ hi)) 0 σ
  | .whl c fuel b, σ => whileAll c (Fits L b) (run b) fuel σ
  | _, _ => True

end A64.Proof
