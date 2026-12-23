import X64.Leak.Mem

/-!
# One step of each instruction the emitter uses, in note 000015's model

`Step1 env s e Q` says that one step from `s`, whatever unspecified values it takes, yields the
event `e` and a state with `Q`. Each `r_` lemma runs the instruction at the head of
`CodeAt env a (i :: rest)` from a state at `a` and says what the event is and what the state
after it holds: the address of the next instruction, the general registers (`R`), the memory
and, where a later instruction reads them, the flags.

The meaning of each instruction comes from the note's `sem`: `sem_sI` takes the micro-operation
`semS` gives and checks that the standard observer is shown nothing besides it. The observer is
shown nothing for every form here except two. `div` shows its dividend and divisor (the
division rule), and `pop` shows the word it loads (the reload rule: `pop` is a plain load).
The loads of slots and array words have an index register, so the reload rule does not apply
to them. The event of an instruction without an access to memory is `ev0 a`; an access adds its
address, size and direction.

The forms with unspecified flags (`shl`, `shr`, `sar` by `cl`, `imul`, `mul`, `div`) say nothing
of the flags after them, and no later instruction of the emitter reads a flag before setting it.
-/

namespace X64.Leak

open X86 CT
open Isa.Core (Micro E Src setAll Loc)
open Isa.X86 (semS)

/-- One step from `s`, whatever the unspecified values, yields `e` and a state with `Q`. -/
def Step1 (env : Env) (s : MState) (e : Ev) (Q : MState → Prop) : Prop :=
  ∀ u, ∃ t, Isa.Core.step env u s = some (t, e) ∧ Q t

theorem Both.one {env : Env} {s1 s2 : MState} {e : Ev} {Q1 Q2 : MState → Prop}
    (h1 : Step1 env s1 e Q1) (h2 : Step1 env s2 e Q2) :
    Both env s1 s2 fun t1 t2 => Q1 t1 ∧ Q2 t2 := Both.step h1 h2

/-- The event of a step that touches no memory and shows nothing. -/
def ev0 (a : W) : Ev := ⟨a, 0, 0, false, []⟩

/-! ## The meaning of an instruction -/

theorem shown_sI (m : Isa.X86.SMn) (ops : List Isa.Core.Operand) (μ : Micro) :
    Isa.Core.Instr.shown (sI m ops) μ = Isa.Core.Shows.reload (sI m ops) ++
      Isa.Core.Shows.bitMask (sI m ops) ++ Isa.Core.Shows.stringStore (sI m ops) ++
      Isa.Core.Shows.division (sI m ops) := by
  unfold Isa.Core.Instr.shown
  simp only [Isa.Core.LeakRule.all, sI, Isa.Core.Observer.standard, List.flatMap_cons,
    List.flatMap_nil]
  simp (config := {decide := true}) only [ite_true, ite_false, Isa.Core.LeakRule.shows]
  simp [Isa.Core.Shows.prefetch, Isa.Core.Shows.accessMask, Isa.Core.Shows.predicate,
    Isa.Core.Shows.vectorMul, Isa.Core.Instr.factors, Isa.Core.Shows.urshr, Isa.Core.Shows.dot]

theorem sem_sI {m : Isa.X86.SMn} {ops : List Isa.Core.Operand} {μ μ' : Micro} {sh : List E}
    (h : semS m ops = some μ) (hs : Isa.Core.Instr.shown (sI m ops) μ = sh)
    (h' : { μ with leaks := μ.leaks ++ sh } = μ') : Isa.Core.sem (sI m ops) = some μ' := by
  subst h'
  unfold Isa.Core.sem Isa.Core.Instr.effect
  simp only [sI] at h hs ⊢
  simp [h, hs]

/-- `sem_sI` for an instruction that shows nothing. -/
theorem sem_sI0 {m : Isa.X86.SMn} {ops : List Isa.Core.Operand} {μ : Micro}
    (h : semS m ops = some μ) (hs : Isa.Core.Instr.shown (sI m ops) μ = [])
    (hl : μ.leaks = []) : Isa.Core.sem (sI m ops) = some μ :=
  sem_sI h hs (by cases μ; simp_all)

theorem rnum_not_ge (r : GPR) : ¬ 16 ≤ rnum r := Nat.not_le.2 (rnum_lt r)

@[simp] theorem rnum_eq_iff {x d : GPR} : rnum x = rnum d ↔ x = d :=
  ⟨rnum_inj, fun h => h ▸ rfl⟩

@[simp] theorem rnum_eq_lit {n : Nat} (r : GPR) (h : 16 ≤ n) : (rnum r = n) = False :=
  eq_false fun e => absurd (e ▸ rnum_lt r) (Nat.not_lt.2 h)

@[simp] theorem lit_eq_rnum {n : Nat} (r : GPR) (h : 16 ≤ n) : (n = rnum r) = False :=
  eq_false fun e => absurd (e ▸ rnum_lt r) (Nat.not_lt.2 h)

@[simp] theorem rnum_rax : rnum .rax = 0 := rfl
@[simp] theorem rnum_rcx : rnum .rcx = 1 := rfl
@[simp] theorem rnum_rdx : rnum .rdx = 2 := rfl
@[simp] theorem rnum_rsp : rnum .rsp = 4 := rfl
@[simp] theorem rnum_rdi : rnum .rdi = 7 := rfl

theorem W_ext_06 (v : W) : (Isa.W.ext v 0 6).toNat = v.toNat % 64 := by
  simp only [Isa.W.ext, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

theorem W_ext_64 (v : W) : Isa.W.ext v 0 64 = v := by
  apply BitVec.eq_of_toNat_eq
  simp [Isa.W.ext, Nat.mod_eq_of_lt v.isLt]

theorem step_eq {env : Env} {s : MState} {i : Isa.Core.Instr} {nx : W} {μ : Micro} (u)
    (hc : env.code s.rip = some (i, nx)) (hs : Isa.Core.sem i = some μ) :
    Isa.Core.step env u s = Micro.step μ env.sym nx u s := by
  simp [Isa.Core.step, hc, hs]

/-! ## Micro-operations of the shapes the emitter's instructions have -/

section Shapes

/-- Sets `S`, leaves `U` unspecified. -/
abbrev mset (S : List (Loc × E)) (U : List Loc := []) : Micro := { sets := S, undef := U }

/-- Loads 8 bytes at `A`, sets `S`, shows `lk`. -/
abbrev mload (A : E) (S : List (Loc × E)) (lk : List E := []) : Micro :=
  { acc := some { addr := A, size := 8, load := true }, sets := S, leaks := lk }

/-- Stores `v` to the 8 bytes at `A`, sets `S`. -/
abbrev mstore (A v : E) (S : List (Loc × E) := []) : Micro :=
  { acc := some { addr := A, size := 8, store := [v] }, sets := S }

abbrev mbranch (c t : E) : Micro := { next := .branch c t }

abbrev mjump (t : E) : Micro := { next := .jump t }

/-- `ret`: loads 8 bytes at `A`, sets `S`, jumps to the loaded word. -/
abbrev mret (A : E) (S : List (Loc × E)) : Micro :=
  { acc := some { addr := A, size := 8, load := true }, sets := S, next := .jump (E.m 0) }

/-- `div`: sets `S`, leaves `U` unspecified, faults unless `rq` are nonzero, shows `lk`. -/
abbrev mdiv (S : List (Loc × E)) (U : List Loc) (rq lk : List E) : Micro :=
  { sets := S, undef := U, require := rq, leaks := lk }

variable (sym : Isa.Core.Sym → W) (nx : W) (u : Loc → W) (s : MState)

/-- The values of the assignments `S`, with no access to memory. -/
abbrev vals (S : List (Loc × E)) : List (Loc × W) :=
  S.map fun p => (p.1, E.eval sym nx s.reg (fun _ => 0) p.2)

theorem mstep_reg (S : List (Loc × E)) (U : List Loc) :
    Micro.step (mset S U) sym nx u s =
      some (⟨setAll s.reg (vals sym nx s S ++ U.map fun l => (l, u l)), s.mem, nx⟩,
        ev0 s.rip) := by
  simp [Micro.step, ev0, vals]

theorem mstep_jump (t : E) :
    Micro.step (mjump t) sym nx u s =
      some (⟨s.reg, s.mem, E.eval sym nx s.reg (fun _ => 0) t⟩, ev0 s.rip) := by
  simp [Micro.step, ev0, setAll]

theorem mstep_branch (c t : E) :
    Micro.step (mbranch c t) sym nx u s =
      some (⟨s.reg, s.mem, if E.eval sym nx s.reg (fun _ => 0) c = 0 then nx
        else E.eval sym nx s.reg (fun _ => 0) t⟩, ev0 s.rip) := by
  simp [Micro.step, ev0, setAll]

theorem mstep_load (A : E) (S : List (Loc × E)) (lk : List E) :
    Micro.step (mload A S lk) sym nx u s =
      let a := E.eval sym nx s.reg (fun _ => 0) A
      some (⟨setAll s.reg (S.map fun p => (p.1, E.eval sym nx s.reg
          (Isa.Core.Mem.word s.mem a 8) p.2)), s.mem, nx⟩,
        ⟨s.rip, a, 8, false, lk.map (E.eval sym nx s.reg (Isa.Core.Mem.word s.mem a 8))⟩) := by
  simp [Micro.step, Nat.mod_one]

theorem mstep_ret (A : E) (S : List (Loc × E)) :
    Micro.step (mret A S) sym nx u s =
      let a := E.eval sym nx s.reg (fun _ => 0) A
      some (⟨setAll s.reg (S.map fun p => (p.1, E.eval sym nx s.reg
          (Isa.Core.Mem.word s.mem a 8) p.2)), s.mem, rd s.mem a⟩, ⟨s.rip, a, 8, false, []⟩) := by
  simp [Micro.step, rd, E.m, Isa.Core.E.eval, Isa.Core.Src.eval, Nat.mod_one]

theorem mstep_div (S : List (Loc × E)) (U : List Loc) (rq lk : List E) :
    Micro.step (mdiv S U rq lk) sym nx u s =
      if (rq.map (E.eval sym nx s.reg fun _ => 0)).all (· != 0) then
        some (⟨setAll s.reg (vals sym nx s S ++ U.map fun l => (l, u l)), s.mem, nx⟩,
          ⟨s.rip, 0, 0, false, lk.map (E.eval sym nx s.reg fun _ => 0)⟩) else none := by
  simp [Micro.step, vals]

theorem mstep_store (A v : E) (S : List (Loc × E)) :
    Micro.step (mstore A v S) sym nx u s =
      let a := E.eval sym nx s.reg (fun _ => 0) A
      some (⟨setAll s.reg (vals sym nx s S), wr s.mem a (E.eval sym nx s.reg (fun _ => 0) v),
        nx⟩, ⟨s.rip, a, 8, true, []⟩) := by
  simp [Micro.step, wr, vals, Nat.mod_one]

end Shapes

macro "semS_tac" : tactic => `(tactic| (
  unfold semS; dsimp only [isaR]
  simp [Isa.Core.Operand.width, Isa.Core.Operand.read, rnum_lt, Isa.X86.okWidth,
    Isa.Core.E.trunc, Isa.X86.assign, Isa.X86.oneMem, Isa.Core.Operand.mem?, Isa.X86.setReg,
    Isa.X86.loadOf, rnum_not_ge, Isa.X86.binary, Isa.X86.flagsOnly, Isa.X86.unary,
    Isa.X86.imulTo, Isa.X86.shift, Isa.X86.shiftCl, Isa.X86.Shift.varValue, Isa.X86.countBits,
    Isa.Core.E.sext, Isa.X86.pushWord, Isa.Core.Operand.target, Isa.X86.jumpTarget, W_ext_64, isaMem, loadAt, blockAt,
    arrayAt, scaleNum, Isa.Core.MemOp.addr, rnum_rdi, isaShift, mset, mload, mstore, mbranch, mjump, mret,
    mdiv]))

macro "shown_tac" : tactic => `(tactic| (
  rw [shown_sI]
  simp [Isa.Core.Shows.reload, Isa.Core.Instr.plainLoad, sI, isaR, Isa.Core.Shows.bitMask,
    Isa.Core.Shows.stringStore, Isa.Core.Shows.division, Isa.Core.Operand.width,
    Isa.Core.Operand.read, rnum_lt, Isa.X86.okWidth, Isa.Core.E.trunc, Isa.X86.rdx,
    Isa.X86.rax, isaMem, loadAt, blockAt, arrayAt, isaShift]))


/-! ## Reading registers after a step -/

theorem R_mk (reg : Loc → W) (m : Mem) (rip : W) (r : GPR) :
    R ⟨reg, m, rip⟩ r = reg (rnum r) := rfl

attribute [local simp] R R_mk setAll vals E.reg E.add E.sub E.and E.or E.xor E.not E.op1 E.op2
  E.ext E.c E.nat E.m E.trunc E.sext Isa.Core.E.eval Isa.Core.Src.eval Isa.Op.eval
  Isa.Core.MemOp.addr Isa.X86.CC.holds Isa.X86.flagNot Loc.cf Loc.zf Loc.sf Loc.of
  Isa.X86.subFlags Isa.X86.addFlags Isa.X86.logicFlags Isa.X86.zs Isa.X86.rax Isa.X86.rcx
  Isa.X86.rdx Isa.X86.rsp ev0

/-- A shift by `n < 64` bit positions. -/
def shiftV : ShiftKind → W → Nat → W
  | .shl, x, n => x <<< n
  | .shr, x, n => x >>> n
  | .sar, x, n => x.sshiftRight n

/-! ## The instructions -/

section Instrs

variable {env : Env} {a : W} {len : Nat} {rest : List Instr} {s : MState}

theorem r_movRR {d r : GPR}
    (hc : CodeAt env a (⟨.mov .q (.reg d false) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then R s r else R s x) ∧ t.mem = s.mem ∧
      t.reg Loc.cf = s.reg Loc.cf := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset [(rnum d, E.reg (rnum r))])
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl, ?_⟩ <;> simp

theorem r_movRI {d : GPR} {v : W}
    (hc : CodeAt env a (⟨.mov .q (.reg d false) (.imm v), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then v else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset [(rnum d, E.c v)])
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩; simp

/-- A load from a slot, `[rdi*1 + off]`. -/
theorem r_load {d : GPR} {off : Nat}
    (hc : CodeAt env a (⟨.mov .q (.reg d false) (.mem (loadAt (blockAt off))), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s ⟨a, R s .rdi + BitVec.ofNat 64 off, 8, false, []⟩ fun t =>
      t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then rd s.mem (R s .rdi + BitVec.ofNat 64 off) else R s x) ∧
      t.mem = s.mem ∧ t.reg Loc.cf = s.reg Loc.cf := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mload (E.add (E.reg 7) (E.c (BitVec.ofNat 64 off)))
      [(rnum d, E.m 0)])
    (by semS_tac) (by shown_tac) rfl), mstep_load]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl, ?_⟩ <;> simp [rd]

/-- A load from an array word, `[rdi + 8 i + o]`. -/
theorem r_loadArr {d i : GPR} {o : Nat}
    (hc : CodeAt env a (⟨.mov .q (.reg d false) (.mem (arrayAt o i)), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s ⟨a, R s i * 8 + (R s .rdi + BitVec.ofNat 64 o), 8, false, []⟩ fun t =>
      t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then rd s.mem (R s i * 8 + (R s .rdi + BitVec.ofNat 64 o))
        else R s x) ∧ t.mem = s.mem ∧ t.reg Loc.cf = s.reg Loc.cf := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mload (E.add (E.op2 .mul (E.reg (rnum i)) (E.nat 8))
      (E.add (E.reg 7) (E.c (BitVec.ofNat 64 o)))) [(rnum d, E.m 0)])
    (by semS_tac) (by shown_tac) rfl), mstep_load]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl, ?_⟩ <;> simp [rd]

/-- A store to a slot, `[rdi + off]`. -/
theorem r_store {r : GPR} {off : Nat}
    (hc : CodeAt env a (⟨.mov .q (.mem (blockAt off)) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s ⟨a, R s .rdi + BitVec.ofNat 64 off, 8, true, []⟩ fun t =>
      t.rip = a + BitVec.ofNat 64 len ∧ (∀ x, R t x = R s x) ∧
      t.mem = wr s.mem (R s .rdi + BitVec.ofNat 64 off) (R s r) := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mstore (E.add (E.reg 7) (E.c (BitVec.ofNat 64 off)))
      (E.reg (rnum r)))
    (by semS_tac) (by shown_tac) rfl), mstep_store]
  refine ⟨_, rfl, rfl, fun x => ?_, ?_⟩ <;> simp

/-- A store to an array word, `[rdi + 8 i + o]`. -/
theorem r_storeArr {r i : GPR} {o : Nat}
    (hc : CodeAt env a (⟨.mov .q (.mem (arrayAt o i)) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s ⟨a, R s i * 8 + (R s .rdi + BitVec.ofNat 64 o), 8, true, []⟩ fun t =>
      t.rip = a + BitVec.ofNat 64 len ∧ (∀ x, R t x = R s x) ∧
      t.mem = wr s.mem (R s i * 8 + (R s .rdi + BitVec.ofNat 64 o)) (R s r) := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mstore (E.add (E.op2 .mul (E.reg (rnum i)) (E.nat 8))
      (E.add (E.reg 7) (E.c (BitVec.ofNat 64 o)))) (E.reg (rnum r)))
    (by semS_tac) (by shown_tac) rfl), mstep_store]
  refine ⟨_, rfl, rfl, fun x => ?_, ?_⟩ <;> simp

theorem r_add {d r : GPR}
    (hc : CodeAt env a (⟨.bin .add .q (.reg d false) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then R s d + R s r else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset ((rnum d, E.add (E.reg (rnum d)) (E.reg (rnum r)))
      :: Isa.X86.addFlags 64 (E.reg (rnum d)) (E.reg (rnum r)) (E.c 0)
        (E.add (E.reg (rnum d)) (E.reg (rnum r)))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩; simp

theorem r_sub {d r : GPR}
    (hc : CodeAt env a (⟨.bin .sub .q (.reg d false) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then R s d - R s r else R s x) ∧ t.mem = s.mem ∧
      t.reg Loc.cf = Isa.W.ofBool ((R s d).toNat < (R s r).toNat) := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset ((rnum d, E.sub (E.reg (rnum d)) (E.reg (rnum r)))
      :: Isa.X86.subFlags 64 (E.reg (rnum d)) (E.reg (rnum r)) (E.c 0)
        (E.sub (E.reg (rnum d)) (E.reg (rnum r)))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl, ?_⟩ <;> simp [Nat.mod_eq_of_lt (BitVec.isLt _)] <;> rfl

theorem r_and {d r : GPR}
    (hc : CodeAt env a (⟨.bin .and .q (.reg d false) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then R s d &&& R s r else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset ((rnum d, E.and (E.reg (rnum d)) (E.reg (rnum r)))
      :: Isa.X86.logicFlags 64 (E.and (E.reg (rnum d)) (E.reg (rnum r)))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩; simp

theorem r_or {d r : GPR}
    (hc : CodeAt env a (⟨.bin .or .q (.reg d false) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then R s d ||| R s r else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset ((rnum d, E.or (E.reg (rnum d)) (E.reg (rnum r)))
      :: Isa.X86.logicFlags 64 (E.or (E.reg (rnum d)) (E.reg (rnum r)))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩; simp

theorem r_xor {d r : GPR}
    (hc : CodeAt env a (⟨.bin .xor .q (.reg d false) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then R s d ^^^ R s r else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset ((rnum d, E.xor (E.reg (rnum d)) (E.reg (rnum r)))
      :: Isa.X86.logicFlags 64 (E.xor (E.reg (rnum d)) (E.reg (rnum r)))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩; simp

/-- `xor r, r` -/
theorem r_zero {r : GPR}
    (hc : CodeAt env a (⟨.bin .xor .q (.reg r false) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = r then 0 else R s x) ∧ t.mem = s.mem := by
  intro u
  obtain ⟨t, h, p, g, m⟩ := r_xor hc hpc u
  exact ⟨t, h, p, fun x => by rw [g]; simp, m⟩

theorem r_addI {d : GPR} {v : W}
    (hc : CodeAt env a (⟨.bin .add .q (.reg d false) (.imm v), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then R s d + v else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset ((rnum d, E.add (E.reg (rnum d)) (E.c v))
      :: Isa.X86.addFlags 64 (E.reg (rnum d)) (E.c v) (E.c 0) (E.add (E.reg (rnum d)) (E.c v))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩; simp

theorem r_subI {d : GPR} {v : W}
    (hc : CodeAt env a (⟨.bin .sub .q (.reg d false) (.imm v), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then R s d - v else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset ((rnum d, E.sub (E.reg (rnum d)) (E.c v))
      :: Isa.X86.subFlags 64 (E.reg (rnum d)) (E.c v) (E.c 0) (E.sub (E.reg (rnum d)) (E.c v))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩; simp

theorem r_cmpI {r : GPR} {v : W}
    (hc : CodeAt env a (⟨.bin .cmp .q (.reg r false) (.imm v), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧ (∀ x, R t x = R s x) ∧
      t.mem = s.mem ∧ t.reg Loc.cf = Isa.W.ofBool ((R s r).toNat < v.toNat) := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset (Isa.X86.subFlags 64 (E.reg (rnum r)) (E.c v)
      (E.c 0) (E.sub (E.reg (rnum r)) (E.c v))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl, ?_⟩ <;> simp [Nat.mod_eq_of_lt (BitVec.isLt _)] <;> rfl

theorem r_cmp {d r : GPR}
    (hc : CodeAt env a (⟨.bin .cmp .q (.reg d false) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧ (∀ x, R t x = R s x) ∧
      t.mem = s.mem ∧ t.reg Loc.cf = Isa.W.ofBool ((R s d).toNat < (R s r).toNat) := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset (Isa.X86.subFlags 64 (E.reg (rnum d))
      (E.reg (rnum r)) (E.c 0) (E.sub (E.reg (rnum d)) (E.reg (rnum r)))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl, ?_⟩ <;> simp [Nat.mod_eq_of_lt (BitVec.isLt _)] <;> rfl

theorem r_test {r : GPR}
    (hc : CodeAt env a (⟨.bin .test .q (.reg r false) (.reg r false), len⟩ :: rest))
    (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧ (∀ x, R t x = R s x) ∧
      t.mem = s.mem ∧ t.reg Loc.zf = Isa.W.ofBool (R s r = 0) := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset (Isa.X86.logicFlags 64
      (E.and (E.reg (rnum r)) (E.reg (rnum r)))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl, ?_⟩ <;> simp <;> rfl

theorem r_not {d : GPR}
    (hc : CodeAt env a (⟨.un .not .q (.reg d false), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then R s d ^^^ BitVec.allOnes 64 else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset [(rnum d, E.not (E.reg (rnum d)))])
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩
  simp

theorem r_neg {d : GPR}
    (hc : CodeAt env a (⟨.un .neg .q (.reg d false), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then 0 - R s d else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset ((rnum d, E.sub (E.c 0) (E.reg (rnum d)))
      :: Isa.X86.subFlags 64 (E.c 0) (E.reg (rnum d)) (E.c 0) (E.sub (E.c 0) (E.reg (rnum d)))))
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩; simp

theorem r_imul {d r : GPR}
    (hc : CodeAt env a (⟨.imulr .q d (.reg r false) none, len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then R s d * R s r else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset [(rnum d, E.op2 .mul (E.reg (rnum d))
      (E.reg (rnum r))), (Loc.cf, Isa.X86.imulOverflow 64 (E.reg (rnum d)) (E.reg (rnum r))),
      (Loc.of, Isa.X86.imulOverflow 64 (E.reg (rnum d)) (E.reg (rnum r)))] [Loc.zf, Loc.sf])
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩; simp

theorem r_mul {r : GPR}
    (hc : CodeAt env a (⟨.muldiv .mul .q (.reg r false), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = .rdx then BitVec.ofNat 64 (((R s .rax).toNat * (R s r).toNat) >>> 64)
        else if x = .rax then R s .rax * R s r else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset [(0, E.op2 .mul (E.reg 0) (E.reg (rnum r))),
      (2, E.op2 .umulh (E.reg 0) (E.reg (rnum r))),
      (Loc.cf, Isa.X86.flagNot (E.op1 .eqz (E.op2 .umulh (E.reg 0) (E.reg (rnum r))))),
      (Loc.of, Isa.X86.flagNot (E.op1 .eqz (E.op2 .umulh (E.reg 0) (E.reg (rnum r)))))]
      [Loc.zf, Loc.sf])
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩
  simp only [R_mk, R, setAll, vals, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  by_cases h2 : x = .rdx
  · subst h2; simp
  · by_cases h0 : x = .rax
    · subst h0; simp
    · have e2 : rnum x ≠ 2 := fun e => h2 (rnum_inj (e.trans rnum_rdx.symm))
      have e0 : rnum x ≠ 0 := fun e => h0 (rnum_inj (e.trans rnum_rax.symm))
      simp [h2, h0, e2, e0]

theorem r_shift {k : ShiftKind} {d : GPR}
    (hc : CodeAt env a (⟨.shift k .q (.reg d false) .cl, len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then shiftV k (R s d) ((R s .rcx).toNat % 64) else R s x) ∧
      t.mem = s.mem := by
  intro u; subst hpc
  cases k
  · rw [step_eq u hc.head (sem_sI0 (μ := mset [(rnum d, E.op2 .shl (E.reg (rnum d))
        ((E.reg 1).ext 0 6))] [Loc.cf, Loc.zf, Loc.sf, Loc.of])
      (by semS_tac) (by shown_tac) rfl), mstep_reg]
    refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩
    simp [shiftV, W_ext_06, Nat.mod_lt _ (show 0 < 64 by decide)]
  · rw [step_eq u hc.head (sem_sI0 (μ := mset [(rnum d, E.op2 .shr (E.reg (rnum d))
        ((E.reg 1).ext 0 6))] [Loc.cf, Loc.zf, Loc.sf, Loc.of])
      (by semS_tac) (by shown_tac) rfl), mstep_reg]
    refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩
    simp [shiftV, W_ext_06, Nat.mod_lt _ (show 0 < 64 by decide)]
  · rw [step_eq u hc.head (sem_sI0 (μ := mset [(rnum d, E.op2 .sar (E.reg (rnum d))
        ((E.reg 1).ext 0 6))] [Loc.cf, Loc.zf, Loc.sf, Loc.of])
      (by semS_tac) (by shown_tac) rfl), mstep_reg]
    refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩
    have : min ((s.reg 1).toNat % 64) 63 = (s.reg 1).toNat % 64 := by omega
    simp [shiftV, W_ext_06, this]

/-- `cmovae d, r`: `r` if CF is clear. -/
theorem r_cmovAE {d r : GPR}
    (hc : CodeAt env a (⟨.cmov .ae .q d (.reg r false), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then (if s.reg Loc.cf = 0 then R s r else R s d) else R s x) ∧
      t.mem = s.mem ∧ t.reg Loc.cf = s.reg Loc.cf := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset [(rnum d, E.mux (Isa.X86.CC.holds .ae)
      (E.reg (rnum r)) (E.reg (rnum d)))])
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl, ?_⟩
  · by_cases h : s.reg 16 = 0#64 <;> simp [E.mux, Isa.W.ofBool, h]
  · simp

/-- `cmovb d, r`: `r` if CF is set. -/
theorem r_cmovB {d r : GPR}
    (hc : CodeAt env a (⟨.cmov .b .q d (.reg r false), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = d then (if s.reg Loc.cf = 0 then R s d else R s r) else R s x) ∧
      t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mset [(rnum d, E.mux (Isa.X86.CC.holds .b)
      (E.reg (rnum r)) (E.reg (rnum d)))])
    (by semS_tac) (by shown_tac) rfl), mstep_reg]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩
  by_cases h : s.reg 16 = 0#64 <;> simp [E.mux, h]

theorem r_je {dv : W}
    (hc : CodeAt env a (⟨.jcc .e dv, len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = (if s.reg Loc.zf = 0 then a + BitVec.ofNat 64 len
      else a + BitVec.ofNat 64 len + dv) ∧ t.reg = s.reg ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mbranch (Isa.X86.CC.holds .e)
      (E.add .next (E.c dv))) (by semS_tac) (by shown_tac) rfl), mstep_branch]
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  by_cases h : s.reg 17 = 0#64 <;> simp [h]

theorem r_jae {dv : W}
    (hc : CodeAt env a (⟨.jcc .ae dv, len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = (if s.reg Loc.cf = 0 then a + BitVec.ofNat 64 len + dv
      else a + BitVec.ofNat 64 len) ∧ t.reg = s.reg ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mbranch (Isa.X86.CC.holds .ae)
      (E.add .next (E.c dv))) (by semS_tac) (by shown_tac) rfl), mstep_branch]
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  by_cases h : s.reg 16 = 0#64 <;> simp [h, Isa.W.ofBool]

theorem r_jb {dv : W}
    (hc : CodeAt env a (⟨.jcc .b dv, len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = (if s.reg Loc.cf = 0 then a + BitVec.ofNat 64 len
      else a + BitVec.ofNat 64 len + dv) ∧ t.reg = s.reg ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mbranch (Isa.X86.CC.holds .b)
      (E.add .next (E.c dv))) (by semS_tac) (by shown_tac) rfl), mstep_branch]
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  by_cases h : s.reg 16 = 0#64 <;> simp [h]

theorem r_jmp {dv : W}
    (hc : CodeAt env a (⟨.jmp (.rel dv), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s (ev0 a) fun t => t.rip = a + BitVec.ofNat 64 len + dv ∧ t.reg = s.reg ∧
      t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mjump (E.add .next (E.c dv)))
    (by semS_tac) (by shown_tac) rfl), mstep_jump]
  exact ⟨_, rfl, by simp, rfl, rfl⟩

theorem setAll_cons_apply (reg : Loc → W) (l : Loc) (v : W) (L : List (Loc × W)) (x : Loc) :
    setAll reg ((l, v) :: L) x = setAll (fun y => if y = l then v else reg y) L x := rfl

theorem setAll_other (reg : Loc → W) : ∀ (L : List (Loc × W)) (x : Loc),
    (∀ p ∈ L, p.1 ≠ x) → setAll reg L x = reg x
  | [], _, _ => rfl
  | (l, v) :: L, x, h => by
    rw [setAll_cons_apply, setAll_other _ L x (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    exact if_neg (Ne.symm (h (l, v) List.mem_cons_self))

theorem div2_zero (a b : W) : Isa.Op.eval .div2 0 a b = a / b := by
  apply BitVec.eq_of_toNat_eq
  simp only [Isa.Op.eval, BitVec.toNat_ofNat, BitVec.toNat_udiv]
  have := a.isLt
  have : a.toNat / b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
  simp; omega

theorem rem2_zero (a b : W) : Isa.Op.eval .rem2 0 a b = a % b := by
  apply BitVec.eq_of_toNat_eq
  simp only [Isa.Op.eval, BitVec.toNat_ofNat, BitVec.toNat_umod]
  have := a.isLt
  have : a.toNat % b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt
  simp; omega

/-- `div r` with `rdx = 0` and `r ≠ 0`; the division rule shows `rdx`, `rax` and `r`. -/
theorem r_div {r : GPR}
    (hc : CodeAt env a (⟨.muldiv .div .q (.reg r false), len⟩ :: rest)) (hpc : s.rip = a)
    (h2 : R s .rdx = 0) (hr : R s r ≠ 0) :
    Step1 env s ⟨a, 0, 0, false, [R s .rdx, R s .rax, R s r]⟩ fun t =>
      t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = .rdx then R s .rax % R s r
        else if x = .rax then R s .rax / R s r else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI (μ := mdiv [(0, E.op .div2 (E.reg 2) (E.reg 0)
      (E.reg (rnum r))), (2, E.op .rem2 (E.reg 2) (E.reg 0) (E.reg (rnum r)))]
      [Loc.cf, Loc.zf, Loc.sf, Loc.of] [E.op2 .ltu (E.reg 2) (E.reg (rnum r))] [])
    (μ' := mdiv [(0, E.op .div2 (E.reg 2) (E.reg 0)
      (E.reg (rnum r))), (2, E.op .rem2 (E.reg 2) (E.reg 0) (E.reg (rnum r)))]
      [Loc.cf, Loc.zf, Loc.sf, Loc.of] [E.op2 .ltu (E.reg 2) (E.reg (rnum r))]
      [E.reg 2, E.reg 0, E.reg (rnum r)])
    (by semS_tac) (by shown_tac) rfl), mstep_div]
  have h2' : s.reg 2 = 0 := h2
  have hr' : s.reg (rnum r) ≠ 0 := hr
  have hlt : 0 < (s.reg (rnum r)).toNat := by
    rcases Nat.eq_zero_or_pos (s.reg (rnum r)).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simp [h])) hr'
    · exact h
  rw [if_pos (by simp [h2', Isa.W.ofBool, hlt])]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩
  have hf : ∀ y : Loc, 16 ≤ y → ∀ p ∈ ([Loc.cf, Loc.zf, Loc.sf, Loc.of].map fun l => (l, u l)),
      p.1 ≠ y → True := fun _ _ _ _ _ => trivial
  clear hf
  simp only [R_mk, R, vals, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [setAll_cons_apply, setAll_cons_apply, setAll_other _ _ _ (by
    simp [Loc.cf, Loc.zf, Loc.sf, Loc.of, rnum_eq_lit])]
  by_cases e2 : x = .rdx
  · subst e2
    simp only [rnum_rdx, ite_true, if_pos]
    simp only [E.reg, E.op, Isa.Core.E.eval, Isa.Core.Src.eval, h2', rnum_rax]
    exact rem2_zero _ _
  · by_cases e0 : x = .rax
    · subst e0
      simp only [rnum_rax, if_neg e2, show ((0 : Nat) = 2) = False from by decide, ite_true,
        ite_false, if_neg (show ¬ GPR.rax = GPR.rdx by decide)]
      simp only [E.reg, Isa.Core.E.eval, Isa.Core.Src.eval, h2']
      exact div2_zero _ _
    · have n2 : rnum x ≠ 2 := fun e => e2 (rnum_inj (e.trans rnum_rdx.symm))
      have n0 : rnum x ≠ 0 := fun e => e0 (rnum_inj (e.trans rnum_rax.symm))
      simp only [if_neg e2, if_neg e0, if_neg n2, if_neg n0]

theorem r_push {r : GPR}
    (hc : CodeAt env a (⟨.push .q (.reg r false), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s ⟨a, R s .rsp - 8, 8, true, []⟩ fun t => t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = .rsp then R s .rsp - 8 else R s x) ∧
      t.mem = wr s.mem (R s .rsp - 8) (R s r) := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mstore (E.sub (E.reg 4) (E.c 8)) (E.reg (rnum r))
      [(4, E.sub (E.reg 4) (E.c 8))])
    (by cases r <;> rfl) (by shown_tac) rfl), mstep_store]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩
  simp only [R_mk, R, vals, List.map_cons, List.map_nil, setAll_cons_apply, setAll]
  by_cases e : x = .rsp
  · subst e; simp only [rnum_rsp, eq_self_iff_true, ite_true]; rfl
  · have n : rnum x ≠ 4 := fun h => e (rnum_inj (h.trans rnum_rsp.symm))
    rw [if_neg n, if_neg e]

/-- `pop r`, a plain load: the reload rule shows the word it loads. -/
theorem r_pop {r : GPR} (hr : r ≠ .rsp)
    (hc : CodeAt env a (⟨.pop .q (.reg r false), len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s ⟨a, R s .rsp, 8, false, [rd s.mem (R s .rsp)]⟩ fun t =>
      t.rip = a + BitVec.ofNat 64 len ∧
      (∀ x, R t x = if x = r then rd s.mem (R s .rsp)
        else if x = .rsp then R s .rsp + 8 else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  have hn : ¬ 16 ≤ rnum r := rnum_not_ge r
  rw [step_eq u hc.head (sem_sI (μ := mload (E.reg 4) [(4, E.add (E.reg 4) (E.c 8)), (rnum r, E.m 0)])
    (μ' := mload (E.reg 4) [(4, E.add (E.reg 4) (E.c 8)), (rnum r, E.m 0)] [E.m 0])
    (by cases r <;> first | rfl | exact absurd rfl hr) (by shown_tac) rfl), mstep_load]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩
  have n4 : rnum r ≠ 4 := fun h => hr (rnum_inj (h.trans rnum_rsp.symm))
  simp only [R_mk, R, List.map_cons, List.map_nil, setAll_cons_apply, setAll]
  by_cases e : x = r
  · subst e; simp only [rnum_rsp, eq_self_iff_true, ite_true]; rfl
  · have n : rnum x ≠ rnum r := fun h => e (rnum_inj h)
    rw [if_neg n, if_neg e]
    by_cases e4 : x = .rsp
    · subst e4; simp only [rnum_rsp, eq_self_iff_true, ite_true]; rfl
    · have n' : rnum x ≠ 4 := fun h => e4 (rnum_inj (h.trans rnum_rsp.symm))
      rw [if_neg n', if_neg e4]

theorem r_ret
    (hc : CodeAt env a (⟨.ret, len⟩ :: rest)) (hpc : s.rip = a) :
    Step1 env s ⟨a, R s .rsp, 8, false, []⟩ fun t => t.rip = rd s.mem (R s .rsp) ∧
      (∀ x, R t x = if x = .rsp then R s .rsp + 8 else R s x) ∧ t.mem = s.mem := by
  intro u; subst hpc
  rw [step_eq u hc.head (sem_sI0 (μ := mret (E.reg 4) [(4, E.add (E.reg 4) (E.c 8))])
    (by semS_tac) (by shown_tac) rfl), mstep_ret]
  refine ⟨_, rfl, rfl, fun x => ?_, rfl⟩
  simp only [R_mk, R, List.map_cons, List.map_nil, setAll_cons_apply, setAll]
  by_cases e : x = .rsp
  · subst e; simp only [rnum_rsp, eq_self_iff_true, ite_true]; rfl
  · have n : rnum x ≠ 4 := fun h => e (rnum_inj (h.trans rnum_rsp.symm))
    rw [if_neg n, if_neg e]

/-- The model has no step at `ud2`. -/
theorem stopped_ud2 (hc : CodeAt env a (⟨.ud2, len⟩ :: rest)) (hpc : s.rip = a) :
    Stopped env s := by
  intro u; subst hpc
  have : Isa.Core.sem (isaInstr .ud2) = none := by
    show Isa.Core.sem (sI .ud []) = none
    unfold Isa.Core.sem Isa.Core.Instr.effect; unfold semS; rfl
  simp [Isa.Core.step, hc.head, this]

end Instrs

end X64.Leak
