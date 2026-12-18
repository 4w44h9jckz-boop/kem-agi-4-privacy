import A64.Emit

/-!
# Running emitted code under the model

`step` is one step of the model's `Arm64.Step` relation, written as a function (`step_sound`):
fetch the word at `pc` from executable memory, decode it, and run `Arm64.execInstPure`; halt
when nothing executable is there. `start` lays out memory: the code at `codeBase` (`r-x`), the
context block at `blockBase` (`rw-`), nothing else mapped, `x0` pointing to the block and `x30`
holding `retAddr`, which is unmapped, so returning halts the machine with `pc = retAddr`.

The model keeps registers and memory as functions, and each write wraps the previous function,
so reads get slower as a run goes on. `compactRegs` rebuilds the register file from its 32
values, which gives an equal register file (`compactRegs_regs`); memory is left as it is. That
keeps runs short enough for small programs only; whole KEM programs run under `qemu-aarch64` in
PLAN 13.4.
-/

namespace A64

open Arm64 AsmCore CT

abbrev St := CpuState Unit Unit

def codeBase : Nat := 0x10000
def blockBase : Nat := 0x1000000
def retAddr : Nat := 0xdead0000

/-- One step of `Arm64.Step` for the default program, which has no supervisor calls: `none`
once the machine has stopped or at a supervisor call. -/
def step (s : St) : Option St :=
  match s.status with
  | .Running =>
    match (default : CpuProgram Unit Unit).fetchMem s.mem s.pc with
    | none => some { s with status := .Halted }
    | some inst => if inst = .system false 0#16 then none else some (execInstPure inst s)
  | _ => none

theorem step_sound (s s' : St) (h : step s = some s') :
    Step (default : CpuProgram Unit Unit) s s' := by
  unfold step at h
  split at h
  · rename_i hrun
    split at h
    · rename_i hf
      cases h
      exact Step.halt_unmapped hrun hf
    · rename_i inst hf
      split at h
      · cases h
      · rename_i hsvc
        cases h
        exact Step.exec hrun hf hsvc
  · cases h

/-- The register file rebuilt from its 32 values. -/
def compactRegs (s : St) : St :=
  let vals : Array (BitVec 64) := (Array.range 32).map fun i => s.regs.regs (BitVec.ofNat 5 i)
  { s with regs := ⟨fun j => vals[j.toNat]!⟩ }

theorem compactRegs_regs (s : St) : compactRegs s = s := by
  cases s with
  | mk regs vregs sp pc pstate mem tpidrEl0 fpsr dit exclFails sve status os =>
    simp only [compactRegs]
    congr 1
    cases regs with
    | mk f =>
      congr 1
      funext j
      have hj : j.toNat < 32 := j.isLt
      simp [hj]

/-- Memory with the code and the block mapped, and nothing else. -/
def startMem (code : Array (BitVec 32)) (block : Array Word) : Mem Unit :=
  let codeEnd := codeBase + 4 * code.size
  let blockEnd := blockBase + 8 * block.size
  let bytes (a : BitVec 64) : BitVec 8 :=
    let n := a.toNat
    if codeBase ≤ n ∧ n < codeEnd then
      (code[(n - codeBase) / 4]!).extractLsb' (8 * ((n - codeBase) % 4)) 8
    else if blockBase ≤ n ∧ n < blockEnd then
      BitVec.ofNat 8 ((block[(n - blockBase) / 8]!).toNat >>> (8 * ((n - blockBase) % 8)))
    else 0
  let perm (a : BitVec 64) : Option Perm :=
    let n := a.toNat
    if codeBase ≤ n ∧ n < codeEnd then some Perm.rx
    else if blockBase ≤ n ∧ n < blockEnd then some Perm.rw
    else none
  Mem.ofFn bytes perm

def start (code : Array (BitVec 32)) (block : Array Word) : St :=
  let s : St := { os := (), mem := startMem code block, pc := BitVec.ofNat 64 codeBase }
  (s.writeReg64 (.gpr 0) (BitVec.ofNat 64 blockBase)).writeReg64 (.gpr 30) (BitVec.ofNat 64 retAddr)

/-- Run at most `fuel` steps. Returns the last state and the number of steps. -/
def runSteps (fuel : Nat) (s0 : St) : St × Nat := Id.run do
  let mut s := s0
  let mut n := 0
  for _ in [0:fuel] do
    match step s with
    | none => break
    | some s' =>
      n := n + 1
      s := if n % 64 = 0 then compactRegs s' else s'
  return (s, n)

/-- The block's initial words: zero slots, then each array's input padded to its capacity. -/
def startBlock (L : Layout) (inputs : List (Arr × Array Word)) : Array Word :=
  L.arrList.foldl (fun blk (a, _, cap) =>
    let xs := ((inputs.find? (·.1 == a)).map (·.2)).getD #[]
    blk ++ (Array.range cap).map fun i => xs.getD i 0) (Array.replicate L.nslots 0)

def readWord (s : St) (byteOff : Nat) : Word :=
  UInt64.ofBitVec (s.mem.read64 (BitVec.ofNat 64 (blockBase + byteOff)))

/-- Compare the machine's final block with the interpreter's final state: every variable and
every array cell up to the capacity. Returns the first difference. -/
def compare (L : Layout) (σ : CT.State) (s : St) : Option String := Id.run do
  for (v, i) in L.slots.toList do
    let m := readWord s (8 * i)
    if m != σ.get v then return some s!"variable {v}: machine {m}, interpreter {σ.get v}"
  for (a, o, cap) in L.arrList do
    let xs := σ.take a cap
    for k in [0:cap] do
      let m := readWord s (o + 8 * k)
      if m != xs[k]! then return some s!"{a}[{k}]: machine {m}, interpreter {xs[k]!}"
  return none

end A64
