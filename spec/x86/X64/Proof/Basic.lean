import X64.Emit

/-!
# What the proof that the x86-64 emitter is correct talks about (PLAN 13.7)

The machine is `x86lean`'s state (`X86.Cpu`), and a run is `X86.runP` of a program
(`X86.Program`: instructions at addresses). `Steps p s t` says some number of steps of `p` from
`s` gives `t`. The model is a function and a stopped state does not move, so a run that stops
has one final state. The model has no leakage trace, and nothing here is about time.

## The simulation relation

`CodeAt p a l` says the instructions `l` sit in `p` one after the other from address `a`, each
at the address after the previous one's encoded length, and that `a` and every address after an
instruction of `l` are canonical (a branch to a non-canonical address stops the model).

A `Frame` fixes the layout of the context block and its address `bb`, which the code finds in
`rdi`. `Frame.WF` asks that the layout be well formed (variable slots distinct and below the
hidden slots, arrays 8-aligned, inside the block and apart) and that the block not wrap the
address space. `Enc F σ m` relates the IR state `σ` to the memory `m`: each variable's value is
the 8 bytes at its slot, little-endian, and each array is at its offset, no longer than its
capacity, with zeros between its size and its capacity.

The code of an expression at depth `d` (`simE` in `Expr.lean`) runs from a state at its first
instruction with `rdi = bb` and `Enc F σ` to the address after its last instruction, leaves the
memory as it was, puts `eval σ e` in the register of depth `d`, and keeps every register outside
`Clob d`: `rax`, `rcx`, `rdx` and the expression registers of depth `d` and up (`RegsKeep d`).
`rdi` and `rsp` are never in `Clob d`.

The code of a statement at loop depth `depth` (`SimS` in `Stmt.lean`) runs from such a state
holding `σ` to a state `t` with the memory outside the block unchanged (`Outside`), and either

- every store of the IR run lands below its array's capacity (`Fits`), and `t` is at the address
  after the code, running, with `rdi` and `rsp` as they were, `Enc F (run st σ)` in its memory
  and the hidden slots of the loops around it unchanged (`Keep F depth`); or
- some store does not, and `t` is stopped at `ud2` (the interpreter grows the array instead).

The hidden slots of depth `depth` are where a loop at that depth keeps its bounds and counter,
or its fuel, between iterations; the body runs at depth `depth + 1`, so it keeps them.

`Fits` follows `spec/a64`'s: `loopAll` and `whileAll` say it of every iteration.
-/

namespace X64.Proof

open X86 CT

/-! ## Runs -/

/-- Some number of steps of `p` from `s` gives `t`. -/
def Steps (p : Program) (s t : Cpu) : Prop := ∃ n, runP p n s = t

theorem Steps.refl (p : Program) (s : Cpu) : Steps p s s := ⟨0, rfl⟩

theorem Steps.trans {p : Program} {s t u : Cpu} (h1 : Steps p s t) (h2 : Steps p t u) :
    Steps p s u := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  exact ⟨m + n, by rw [runP_add, hm, hn]⟩

theorem Steps.stepP (p : Program) (s : Cpu) : Steps p s (X86.stepP p s) := ⟨1, rfl⟩

/-! ## Code at an address -/

/-- The bytes of a list of instructions. -/
def lenL (l : List Instr) : Nat := (l.map Instr.len).sum

@[simp] theorem lenL_nil : lenL [] = 0 := rfl
@[simp] theorem lenL_cons (i : Instr) (l : List Instr) : lenL (i :: l) = i.len + lenL l := by
  simp [lenL]
@[simp] theorem lenL_append (l1 l2 : List Instr) : lenL (l1 ++ l2) = lenL l1 + lenL l2 := by
  simp [lenL]

theorem foldl_len (l : List Instr) (n : Nat) :
    l.foldl (fun acc i => acc + i.len) n = n + lenL l := by
  induction l generalizing n with
  | nil => simp
  | cons i l ih => simp [ih]; omega

theorem bytes_eq (c : Array Instr) : bytes c = lenL c.toList := by
  unfold bytes
  rw [← Array.foldl_toList, foldl_len]
  simp

/-- The instructions `l` sit in `p` from address `a` on. -/
def CodeAt (p : Program) : BitVec 64 → List Instr → Prop
  | a, [] => canonical a = true
  | a, i :: is => canonical a = true ∧ p.at? a = some i ∧
      CodeAt p (a + BitVec.ofNat 64 i.len) is

theorem CodeAt.canon {p : Program} {a : BitVec 64} {l : List Instr} (h : CodeAt p a l) :
    canonical a = true := by
  cases l with
  | nil => exact h
  | cons i is => exact h.1

theorem ofNat_add_assoc (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem CodeAt.append {p : Program} {a : BitVec 64} {l1 l2 : List Instr} :
    CodeAt p a (l1 ++ l2) ↔ CodeAt p a l1 ∧ CodeAt p (a + BitVec.ofNat 64 (lenL l1)) l2 := by
  induction l1 generalizing a with
  | nil =>
    simp only [List.nil_append, lenL_nil, BitVec.add_zero]
    exact ⟨fun h => ⟨h.canon, h⟩, fun h => h.2⟩
  | cons i l ih =>
    simp only [List.cons_append, CodeAt, lenL_cons]
    rw [ih, ← ofNat_add_assoc]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem CodeAt.left {p : Program} {a : BitVec 64} {l1 l2 : List Instr}
    (h : CodeAt p a (l1 ++ l2)) : CodeAt p a l1 := (CodeAt.append.1 h).1

theorem CodeAt.right {p : Program} {a : BitVec 64} {l1 l2 : List Instr}
    (h : CodeAt p a (l1 ++ l2)) : CodeAt p (a + BitVec.ofNat 64 (lenL l1)) l2 :=
  (CodeAt.append.1 h).2

/-- Run the instruction at `s.rip`. -/
theorem Steps.one {p : Program} {a : BitVec 64} {i : Instr} {is : List Instr}
    (hc : CodeAt p a (i :: is)) {s : Cpu} (hpc : s.rip = a) (hl : s.ms = none) :
    Steps p s (step i s) := by
  have h := Steps.stepP p s
  rwa [stepP_at (by simp [Cpu.stopped, hl]) (hpc ▸ hc.2.1)] at h

/-! ## The context block -/

/-- Where the context block is and how it is laid out. -/
structure Frame where
  L : Layout
  /-- Address of the block, passed in `rdi`. -/
  bb : BitVec 64

namespace Frame

/-- `a` is a byte of the block. -/
def InBlock (F : Frame) (a : BitVec 64) : Prop := (a - F.bb).toNat < F.L.size

/-- Address of slot `k`. -/
def slot (F : Frame) (k : Nat) : BitVec 64 := F.bb + BitVec.ofNat 64 (8 * k)

/-- Address of word `j` of the array at byte offset `o`. -/
def elem (F : Frame) (o j : Nat) : BitVec 64 := F.bb + BitVec.ofNat 64 (o + 8 * j)

end Frame

/-- What the layout must satisfy: variable slots are distinct and below the hidden slots, the
hidden slots fit, and each array sits after the slots, 8-aligned, inside the block, apart from
the others. `layout` satisfies it (`X64.Proof.layout_wf`). -/
structure _root_.X64.Layout.WF (L : Layout) : Prop where
  slot_lt : ∀ (v : Var) (k : Nat), L.slots[v]? = some k → k < L.hidden
  slot_inj : ∀ (v w : Var) (k : Nat), L.slots[v]? = some k → L.slots[w]? = some k → v = w
  hidden_le : L.hidden ≤ L.nslots
  size_ge : 8 * L.nslots ≤ L.size
  arr_in : ∀ (a : Arr) (o c : Nat), L.arrs[a]? = some (o, c) →
    8 * L.nslots ≤ o ∧ o % 8 = 0 ∧ 1 ≤ c ∧ o + 8 * c ≤ L.size
  arr_disj : ∀ (a b : Arr) (oa ca ob cb : Nat), L.arrs[a]? = some (oa, ca) →
    L.arrs[b]? = some (ob, cb) →
    a ≠ b → oa + 8 * ca ≤ ob ∨ ob + 8 * cb ≤ oa

/-- What the block must satisfy. -/
structure Frame.WF (F : Frame) : Prop where
  layout : F.L.WF
  /-- The block does not wrap the address space. -/
  block_nowrap : F.bb.toNat + F.L.size ≤ 2 ^ 64

/-- The 8 bytes at `a`, little-endian. -/
abbrev rd64 (m : Mem) (a : BitVec 64) : BitVec 64 := m.readSize .q a

/-- The block holds the IR state `σ`. -/
def Enc (F : Frame) (σ : CT.State) (m : Mem) : Prop :=
  (∀ (v : Var) (k : Nat), F.L.slots[v]? = some k → rd64 m (F.slot k) = (σ.get v).toBitVec) ∧
  (∀ (a : Arr) (o c : Nat), F.L.arrs[a]? = some (o, c) →
    (σ.arr a).size ≤ c ∧ ∀ j, j < c → rd64 m (F.elem o j) = ((σ.arr a).getD j 0).toBitVec)

/-- Memory outside the block is the same. -/
def Outside (F : Frame) (m m' : Mem) : Prop := ∀ a, ¬ F.InBlock a → m'.read a = m.read a

theorem Outside.refl (F : Frame) (m : Mem) : Outside F m m := fun _ _ => rfl

theorem Outside.trans {F : Frame} {m1 m2 m3 : Mem} (h1 : Outside F m1 m2)
    (h2 : Outside F m2 m3) : Outside F m1 m3 := fun a ha => (h2 a ha).trans (h1 a ha)

/-- The hidden slots of the loops around depth `d` are the same. -/
def Keep (F : Frame) (d : Nat) (m m' : Mem) : Prop :=
  ∀ k, F.L.hidden ≤ k → k < F.L.hidden + 3 * d → rd64 m' (F.slot k) = rd64 m (F.slot k)

theorem Keep.refl (F : Frame) (d : Nat) (m : Mem) : Keep F d m m := fun _ _ _ => rfl

theorem Keep.trans {F : Frame} {d : Nat} {m1 m2 m3 : Mem} (h1 : Keep F d m1 m2)
    (h2 : Keep F d m2 m3) : Keep F d m1 m3 := fun k a b => (h2 k a b).trans (h1 k a b)

theorem Keep.mono {F : Frame} {d d' : Nat} {m m' : Mem} (h : Keep F d' m m') (hd : d ≤ d') :
    Keep F d m m' := fun k a b => h k a (by omega)

/-! ## Registers -/

/-- The registers the code of an expression at depth `d` may write. -/
def Clob (d : Nat) (r : GPR) : Prop :=
  r = .rax ∨ r = .rcx ∨ r = .rdx ∨ ∃ j, d ≤ j ∧ stkRegs[j]? = some r

/-- Every register the code at depth `d` does not write is the same. -/
def RegsKeep (d : Nat) (s t : Cpu) : Prop := ∀ r, ¬ Clob d r → t.regs.get r = s.regs.get r

theorem RegsKeep.refl (d : Nat) (s : Cpu) : RegsKeep d s s := fun _ _ => rfl

theorem RegsKeep.trans {d : Nat} {s t u : Cpu} (h1 : RegsKeep d s t) (h2 : RegsKeep d t u) :
    RegsKeep d s u := fun r hr => (h2 r hr).trans (h1 r hr)

theorem Clob.mono {d d' : Nat} {r : GPR} (h : Clob d' r) (hd : d ≤ d') : Clob d r := by
  rcases h with h | h | h | ⟨j, hj, hr⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, hr⟩))

theorem RegsKeep.mono {d d' : Nat} {s t : Cpu} (h : RegsKeep d' s t) (hd : d ≤ d') :
    RegsKeep d s t := fun r hr => h r (fun hc => hr (hc.mono hd))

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

end X64.Proof
