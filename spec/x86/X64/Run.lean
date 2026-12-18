import X64.Emit

/-!
# Running emitted code under the model

`place` puts the code in an `X86.Program` at `codeBase`, each instruction at the address after
the previous one's encoded length. `start` builds the machine state the System V call would
leave: `rip` at the code, `rdi` pointing to the context block at `blockBase`, `rsp` pointing to
the return address `retAddr`, which holds no instruction, and the callee-saved registers holding
values the code must give back. The model's memory is an association list read
most-recent-write-first over a zero background (`X86.Mem`); `start` lists only the nonzero bytes
of the block and of the return address.

`runCount` is the model's `runP` that also counts the steps taken before the machine stopped
(`runCount_fst`). Returning through `ret` stops the machine at the next step, with
`MsErr.outsideProgram` and `rip = retAddr`; `ud2` stops it with `MsErr.byDesign`.

Each store adds eight entries to the memory's list, and each load reads through it, so a run's
time grows with the square of its stores. That keeps runs to small programs; whole KEM programs
run natively (`native.py`).
-/

namespace X64

open X86 CT

def codeBase : Nat := 0x400000
def blockBase : Nat := 0x10000000
/-- `rsp` at the call: the address of the return address. -/
def stackTop : Nat := 0x7ff00000
def retAddr : Nat := 0xdead0000

/-- The code in a program, from `codeBase`. -/
def place (code : Array Instr) : Program := Id.run do
  let mut out : Array (BitVec 64 × Instr) := #[]
  let mut a := codeBase
  for i in code do
    out := out.push (BitVec.ofNat 64 a, i)
    a := a + i.len
  return { code := out.toList }

/-- The nonzero bytes of a word stored at `addr`. -/
def wordBytes (addr : Nat) (w : Word) : List (BitVec 64 × BitVec 8) :=
  (List.range 8).filterMap fun k =>
    let b := (w.toNat >>> (8 * k)) % 256
    if b = 0 then none else some (BitVec.ofNat 64 (addr + k), BitVec.ofNat 8 b)

/-- Values for the callee-saved registers at the call. -/
def calleeInit : List (GPR × Nat) :=
  [(.rbx, 0x1111111111111111), (.rbp, 0x2222222222222222), (.r12, 0x3333333333333333),
   (.r13, 0x4444444444444444), (.r14, 0x5555555555555555), (.r15, 0x6666666666666666)]

def start (block : Array Word) : Cpu :=
  let blockBytes := (block.toList.zip (List.range block.size)).flatMap fun (w, i) =>
    wordBytes (blockBase + 8 * i) w
  let regs : Regs := { (calleeInit.foldl (fun (r : Regs) (g, v) => r.set g (BitVec.ofNat 64 v)) {})
    with rdi := BitVec.ofNat 64 blockBase, rsp := BitVec.ofNat 64 stackTop }
  { regs, rip := BitVec.ofNat 64 codeBase,
    mem := { bytes := wordBytes stackTop retAddr.toUInt64 ++ blockBytes } }

/-- `runP` that stops early once the machine has stopped, and counts the steps it took. -/
def runCount (p : Program) : Nat → Cpu → Nat → Cpu × Nat
  | 0, s, k => (s, k)
  | n + 1, s, k => if s.stopped then (s, k) else runCount p n (stepP p s) (k + 1)

theorem runCount_fst (p : Program) (n : Nat) (s : Cpu) (k : Nat) :
    (runCount p n s k).1 = runP p n s := by
  induction n generalizing s k with
  | zero => rfl
  | succ n ih =>
    simp only [runCount]
    split
    · rename_i h
      exact (runP_stopped p (n + 1) s h).symm
    · rw [ih]; rfl

/-- The block's initial words: zero slots, then each array's input padded to its capacity. -/
def startBlock (L : Layout) (inputs : List (Arr × Array Word)) : Array Word :=
  L.arrList.foldl (fun blk (a, _, cap) =>
    let xs := ((inputs.find? (·.1 == a)).map (·.2)).getD #[]
    blk ++ (Array.range cap).map fun i => xs.getD i 0) (Array.replicate L.nslots 0)

def readWord (s : Cpu) (byteOff : Nat) : Word :=
  UInt64.ofBitVec (s.readMem .q (BitVec.ofNat 64 (blockBase + byteOff)))

/-- Compare the machine's final block with the interpreter's final state: every variable and
every array cell up to the capacity. Returns the first difference. -/
def compare (L : Layout) (σ : CT.State) (s : Cpu) : Option String := Id.run do
  for (v, i) in L.slots.toList do
    let m := readWord s (8 * i)
    if m != σ.get v then return some s!"variable {v}: machine {m}, interpreter {σ.get v}"
  for (a, o, cap) in L.arrList do
    let xs := σ.take a cap
    for k in [0:cap] do
      let m := readWord s (o + 8 * k)
      if m != xs[k]! then return some s!"{a}[{k}]: machine {m}, interpreter {xs[k]!}"
  return none

/-- What the System V ABI asks of the return: `rip` at the return address, `rsp` just above it,
and the callee-saved registers as they were. Returns the first difference. -/
def abiCheck (s : Cpu) : Option String := Id.run do
  if s.rip != BitVec.ofNat 64 retAddr then return some s!"returned to {s.rip.toHex}"
  if s.regs.get .rsp != BitVec.ofNat 64 (stackTop + 8) then
    return some s!"rsp is {(s.regs.get .rsp).toHex} after the return"
  for (g, v) in calleeInit do
    if s.regs.get g != BitVec.ofNat 64 v then return some s!"{regName g} not restored"
  return none

/-- How the machine stopped. -/
def stopText : Option MsErr → String
  | none => "running"
  | some (.outsideProgram _) => "returned"
  | some (.byDesign w) => s!"stopped by design: {w}"
  | some (.unimplemented w) => s!"stopped, unimplemented: {w}"
  | some (.illegalOperands w) => s!"stopped, illegal operands: {w}"

end X64
