import X64.Isa
import X64.Proof.Block
import Isa.Run

/-!
# Runs of note 000015's model, two at a time (PLAN 13.8)

The machine is note 000015's (`Isa.Core.State`: a register file of words, a memory of bytes and
the address of the instruction). A step (`Isa.Core.step`) runs the instruction at the address,
yields an event (`Isa.Core.Event`: the instruction's address, the address, size and direction of
its access, and the words its observer's rules show) and takes the values the architecture
leaves unspecified from its argument `u`; `Isa.Core.run` takes `n` steps. A state where no step
is possible, whatever `u` is, has stopped (`Stopped`): the next address has no instruction, or
the instruction has no meaning (`ud2`) or faults.

`CodeAt env a l` says the instructions `l` sit in the environment from `a` on, each read through
`isaInstr`, each followed by the next at its encoded length.

`Both env s1 s2 P`: whatever unspecified values the two runs take, some number of steps from
`s1` and the same number from `s2` give the same list of events and states `t1`, `t2` with
`P t1 t2`. The simulation (`Expr.lean` to `Main.lean`) proves `Both` for the code of every
statement, from two states that hold two IR states with equal IR traces. `Both.trans` chains
two pieces of code, and `Both.step` runs one instruction in each run.

Then the memory: `rd m a` is the 8 bytes at `a`, little-endian, and `wr m a v` writes them, as a
`mov` of 64 bits reads and writes them, and `Enc`, `Outside`, `Keep` are `X64/Proof/Basic.lean`'s
over this memory.
-/

namespace X64.Leak

open X86 CT
open X64.Proof (Frame Apart apart_of slot_apart slot_elem_apart elem_apart size_setGrow
  getD_setGrow lenL lenL_nil lenL_cons lenL_append ofNat_add_assoc)

abbrev MState := Isa.Core.State
abbrev Env := Isa.Core.Env
abbrev Ev := Isa.Core.Event
abbrev Mem := Isa.Core.Mem
abbrev W := Isa.W

/-- The general register `r`. -/
def R (s : MState) (r : GPR) : W := s.reg (rnum r)

theorem rnum_lt (r : GPR) : rnum r < 16 := r.index.isLt

theorem rnum_inj {r r' : GPR} (h : rnum r = rnum r') : r = r' := by
  revert h; cases r <;> cases r' <;> decide

theorem rnum_ne {r r' : GPR} (h : r ≠ r') : rnum r ≠ rnum r' := fun e => h (rnum_inj e)

/-! ## Code in the environment -/

/-- The instructions `l` sit in `env` from address `a` on, read through `isaInstr`. -/
def CodeAt (env : Env) : W → List Instr → Prop
  | _, [] => True
  | a, i :: is => env.code a = some (isaInstr i.op, a + BitVec.ofNat 64 i.len) ∧
      CodeAt env (a + BitVec.ofNat 64 i.len) is

theorem CodeAt.append {env : Env} {a : W} {l1 l2 : List Instr} :
    CodeAt env a (l1 ++ l2) ↔ CodeAt env a l1 ∧ CodeAt env (a + BitVec.ofNat 64 (lenL l1)) l2 := by
  induction l1 generalizing a with
  | nil => simp [CodeAt]
  | cons i l ih =>
    simp only [List.cons_append, CodeAt, lenL_cons]
    rw [ih, ← ofNat_add_assoc]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem CodeAt.left {env : Env} {a : W} {l1 l2 : List Instr} (h : CodeAt env a (l1 ++ l2)) :
    CodeAt env a l1 := (CodeAt.append.1 h).1

theorem CodeAt.right {env : Env} {a : W} {l1 l2 : List Instr} (h : CodeAt env a (l1 ++ l2)) :
    CodeAt env (a + BitVec.ofNat 64 (lenL l1)) l2 := (CodeAt.append.1 h).2

theorem CodeAt.head {env : Env} {a : W} {i : Instr} {is : List Instr}
    (h : CodeAt env a (i :: is)) : env.code a = some (isaInstr i.op, a + BitVec.ofNat 64 i.len) :=
  h.1

theorem CodeAt.tail {env : Env} {a : W} {i : Instr} {is : List Instr}
    (h : CodeAt env a (i :: is)) : CodeAt env (a + BitVec.ofNat 64 i.len) is := h.2

/-! ## Runs -/

/-- No step is possible from `s`, whatever the unspecified values. -/
def Stopped (env : Env) (s : MState) : Prop := ∀ u, Isa.Core.step env u s = none

theorem run_zero (env : Env) (u : Nat → Isa.Core.Loc → W) (s : MState) :
    Isa.Core.run env 0 u s = some (s, []) := rfl

theorem run_succ (env : Env) (n : Nat) (u : Nat → Isa.Core.Loc → W) (s : MState) :
    Isa.Core.run env (n + 1) u s =
      match Isa.Core.step env (u 0) s with
      | none => none
      | some (s', e) =>
        match Isa.Core.run env n (fun t => u (t + 1)) s' with
        | none => none
        | some (s'', es) => some (s'', e :: es) := rfl

theorem run_add (env : Env) : ∀ (m n : Nat) (u : Nat → Isa.Core.Loc → W) (s : MState),
    Isa.Core.run env (m + n) u s = (Isa.Core.run env m u s).bind fun p =>
      (Isa.Core.run env n (fun i => u (i + m)) p.1).map fun q => (q.1, p.2 ++ q.2)
  | 0, n, u, s => by
    simp only [Nat.zero_add, run_zero, Option.bind_some, List.nil_append]
    cases Isa.Core.run env n (fun i => u (i + 0)) s <;> rfl
  | m + 1, n, u, s => by
    rw [Nat.add_right_comm, run_succ, run_succ]
    cases Isa.Core.step env (u 0) s with
    | none => rfl
    | some p =>
      obtain ⟨s', e⟩ := p
      simp only
      rw [run_add env m n (fun t => u (t + 1)) s']
      cases Isa.Core.run env m (fun t => u (t + 1)) s' with
      | none => rfl
      | some q =>
        obtain ⟨s'', es⟩ := q
        simp only [Option.bind_some]
        cases Isa.Core.run env n (fun i => u (i + m + 1)) s'' <;> rfl

/-- After a stopped state, no step. -/
theorem run_stopped_none {env : Env} {u : Nat → Isa.Core.Loc → W} {s t : MState} {es : List Ev}
    {n : Nat} (h : Isa.Core.run env n u s = some (t, es)) (ht : Stopped env t) (k : Nat) :
    Isa.Core.run env (n + (k + 1)) u s = none := by
  rw [run_add, h]
  simp [run_succ, ht _]

/-- With the same unspecified values, two runs from one state that both stop are the same run. -/
theorem run_unique {env : Env} {u : Nat → Isa.Core.Loc → W} {s t t' : MState} {es es' : List Ev}
    {n n' : Nat} (h : Isa.Core.run env n u s = some (t, es)) (ht : Stopped env t)
    (h' : Isa.Core.run env n' u s = some (t', es')) (ht' : Stopped env t') :
    t = t' ∧ es = es' := by
  rcases Nat.lt_trichotomy n n' with hl | rfl | hl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
    rw [Nat.add_assoc, run_stopped_none h ht] at h'
    cases h'
  · rw [h] at h'
    cases h'
    exact ⟨rfl, rfl⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
    rw [Nat.add_assoc, run_stopped_none h' ht'] at h
    cases h

/-! ## Two runs -/

/-- Whatever unspecified values the two runs take, some number of steps from `s1` and as many
from `s2` give one list of events and states with `P`. -/
def Both (env : Env) (s1 s2 : MState) (P : MState → MState → Prop) : Prop :=
  ∀ u1 u2 : Nat → Isa.Core.Loc → W, ∃ n t1 t2 es, Isa.Core.run env n u1 s1 = some (t1, es) ∧
    Isa.Core.run env n u2 s2 = some (t2, es) ∧ P t1 t2

theorem Both.refl {env : Env} {s1 s2 : MState} {P : MState → MState → Prop} (h : P s1 s2) :
    Both env s1 s2 P := fun _ _ => ⟨0, s1, s2, [], rfl, rfl, h⟩

theorem Both.trans {env : Env} {s1 s2 : MState} {P Q : MState → MState → Prop}
    (h : Both env s1 s2 P) (k : ∀ t1 t2, P t1 t2 → Both env t1 t2 Q) : Both env s1 s2 Q := by
  intro u1 u2
  obtain ⟨n, t1, t2, es, h1, h2, hp⟩ := h u1 u2
  obtain ⟨m, v1, v2, fs, g1, g2, hq⟩ := k t1 t2 hp (fun i => u1 (i + n)) (fun i => u2 (i + n))
  refine ⟨n + m, v1, v2, es ++ fs, ?_, ?_, hq⟩
  · rw [run_add, h1]; simp [g1]
  · rw [run_add, h2]; simp [g2]

/-- Runs that stop: whatever unspecified values each takes, two runs that stop have the events
of `Both`'s runs. -/
theorem Both.stopped {env : Env} {s1 s2 : MState} {P : MState → MState → Prop}
    (h : Both env s1 s2 fun t1 t2 => Stopped env t1 ∧ Stopped env t2 ∧ P t1 t2)
    {u1 u2 : Nat → Isa.Core.Loc → W} {n1 n2 : Nat} {t1 t2 : MState} {es1 es2 : List Ev}
    (h1 : Isa.Core.run env n1 u1 s1 = some (t1, es1)) (hs1 : Stopped env t1)
    (h2 : Isa.Core.run env n2 u2 s2 = some (t2, es2)) (hs2 : Stopped env t2) :
    es1 = es2 ∧ P t1 t2 := by
  obtain ⟨n, v1, v2, es, g1, g2, w1, w2, hp⟩ := h u1 u2
  obtain ⟨rfl, rfl⟩ := run_unique g1 w1 h1 hs1
  obtain ⟨rfl, rfl⟩ := run_unique g2 w2 h2 hs2
  exact ⟨rfl, hp⟩

theorem Both.mono {env : Env} {s1 s2 : MState} {P Q : MState → MState → Prop}
    (h : Both env s1 s2 P) (k : ∀ t1 t2, P t1 t2 → Q t1 t2) : Both env s1 s2 Q :=
  h.trans fun t1 t2 hp => Both.refl (k t1 t2 hp)

/-- One instruction in each run, with the same event. -/
theorem Both.step {env : Env} {s1 s2 : MState} {e : Ev} {Q1 Q2 : MState → Prop}
    (h1 : ∀ u, ∃ t, Isa.Core.step env u s1 = some (t, e) ∧ Q1 t)
    (h2 : ∀ u, ∃ t, Isa.Core.step env u s2 = some (t, e) ∧ Q2 t) :
    Both env s1 s2 fun t1 t2 => Q1 t1 ∧ Q2 t2 := by
  intro u1 u2
  obtain ⟨t1, g1, q1⟩ := h1 (u1 0)
  obtain ⟨t2, g2, q2⟩ := h2 (u2 0)
  exact ⟨1, t1, t2, [e], by simp [run_succ, g1, run_zero], by simp [run_succ, g2, run_zero],
    q1, q2⟩

end X64.Leak
