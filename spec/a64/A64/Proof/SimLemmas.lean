import A64.Proof.Machine
import A64.Proof.Block
import A64.Proof.IR

/-!
# Helpers for the two-run simulation

What `compileE` and `compileS` return, case by case; `Sub` on appended code; one lemma per
instruction form, with the trace written from the instruction's index and public values only,
so that two runs of it have one trace; `movImm`, `cmpImm`, `arrBase` and `binOp`; and the pieces
of straight-line code the statements use.

`Sim` says that two runs from two states have one trace and end as `simS` says: both at the end
of the code with the block holding the two IR states and the hidden slots below the depth kept
(`Keep`), or both at `brk #1`. `Sim.pre`, `Sim.seq` and `Sim.congr` put the pieces together.
`loop_iter` runs the iterations of a `for` loop, by induction on the iterations left.
-/

namespace A64.Proof

open Arm64 AsmCore CT

/-! ## What the compiler returns -/

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem throw_ok {ε α : Type} {e : ε} {b : α} : (throw e : Except ε α) = .ok b ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

/-- The address of slot `j`. -/
def slotA (j : Nat) : AddrMode := .Offset (x 0) (BitVec.ofNat 64 (8 * j))

theorem stk_ok {d : Nat} {r : Reg} : stk d = .ok r ↔ d < 15 ∧ r = x (d + 1) := by
  unfold stk; split <;> simp_all [eq_comm] <;> intro <;> omega

theorem slotAddr_ok {j : Nat} {a : AddrMode} : slotAddr j = .ok a ↔ j < 4096 ∧ a = slotA j := by
  unfold slotAddr; split <;> simp_all [eq_comm, slotA] <;> intro <;> omega

theorem varAddr_ok {L : Layout} {v : Var} {a : AddrMode} :
    varAddr L v = .ok a ↔ ∃ j, L.slots[v]? = some j ∧ j < 4096 ∧ a = slotA j := by
  unfold varAddr; split <;> simp_all [slotAddr_ok]

theorem hiddenAddr_ok {L : Layout} {d j : Nat} {a : AddrMode} :
    hiddenAddr L d j = .ok a ↔ L.hidden + 3 * d + j < 4096 ∧ a = slotA (L.hidden + 3 * d + j) :=
  slotAddr_ok

theorem off_ok {n : Int} {bits : Nat} {v : BitVec 64} :
    off n bits = .ok v → v = BitVec.ofInt 64 (4 * n) := by
  unfold off; split <;> simp_all [eq_comm]

theorem arrInfo_ok {L : Layout} {a : Arr} {oc : Nat × Nat} :
    arrInfo L a = .ok oc ↔ L.arrs[a]? = some oc := by
  unfold arrInfo; split <;> simp_all

theorem compileE_const {L : Layout} {d : Nat} {w : Word} {code : Array Instr}
    (h : compileE L d (.const w) = .ok code) : d < 15 ∧ code = movImm (x (d + 1)) w.toNat := by
  simp only [compileE, bind_ok, pure_ok, stk_ok] at h
  obtain ⟨_, ⟨hd, rfl⟩, rfl⟩ := h
  exact ⟨hd, rfl⟩

theorem compileE_var {L : Layout} {d : Nat} {v : Var} {code : Array Instr}
    (h : compileE L d (.var v) = .ok code) : d < 15 ∧ ∃ j, L.slots[v]? = some j ∧
      code = #[.ldr .W64 .X64 false (x (d + 1)) (slotA j)] := by
  simp only [compileE, bind_ok, pure_ok, stk_ok, varAddr_ok] at h
  obtain ⟨_, ⟨hd, rfl⟩, _, ⟨j, hj, _, rfl⟩, rfl⟩ := h
  exact ⟨hd, j, hj, rfl⟩

theorem compileE_bin {L : Layout} {d : Nat} {op : BinOp} {a b : Exp} {code : Array Instr}
    (h : compileE L d (.bin op a b) = .ok code) :
    ∃ ca cb, compileE L d a = .ok ca ∧ compileE L (d + 1) b = .ok cb ∧ d + 1 < 15 ∧
      code = ca ++ cb ++ binOp op (x (d + 1)) (x (d + 1)) (x (d + 2)) := by
  simp only [compileE, bind_ok, pure_ok, stk_ok] at h
  obtain ⟨ca, ha, cb, hb, _, ⟨hd, rfl⟩, _, ⟨_, rfl⟩, _, ⟨hd1, rfl⟩, rfl⟩ := h
  exact ⟨ca, cb, ha, hb, hd1, rfl⟩

theorem compileE_un {L : Layout} {d : Nat} {op : UnOp} {a : Exp} {code : Array Instr}
    (h : compileE L d (.un op a) = .ok code) :
    ∃ ca, compileE L d a = .ok ca ∧ d < 15 ∧ code = ca.push (unOp op (x (d + 1)) (x (d + 1))) := by
  simp only [compileE, bind_ok, pure_ok, stk_ok] at h
  obtain ⟨ca, ha, _, ⟨hd, rfl⟩, _, ⟨_, rfl⟩, rfl⟩ := h
  exact ⟨ca, ha, hd, rfl⟩

theorem compileS_skip {L : Layout} {depth : Nat} {code : Array Instr}
    (h : compileS L depth .skip = .ok code) : code = #[] := by
  simp only [compileS, pure_ok] at h
  exact h.symm

theorem compileS_assign {L : Layout} {depth : Nat} {v : Var} {e : Exp} {code : Array Instr}
    (h : compileS L depth (.assign v e) = .ok code) :
    ∃ ce j, compileE L 0 e = .ok ce ∧ L.slots[v]? = some j ∧
      code = ce.push (.str .X64 (x 1) (slotA j)) := by
  simp only [compileS, bind_ok, pure_ok, varAddr_ok] at h
  obtain ⟨ce, he, _, ⟨j, hj, _, rfl⟩, rfl⟩ := h
  exact ⟨ce, j, he, hj, rfl⟩

theorem compileS_declassify {L : Layout} {depth : Nat} {v : Var} {e : Exp} {code : Array Instr}
    (h : compileS L depth (.declassify v e) = .ok code) :
    ∃ ce j, compileE L 0 e = .ok ce ∧ L.slots[v]? = some j ∧
      code = ce.push (.str .X64 (x 1) (slotA j)) := by
  simp only [compileS, bind_ok, pure_ok, varAddr_ok] at h
  obtain ⟨ce, he, _, ⟨j, hj, _, rfl⟩, rfl⟩ := h
  exact ⟨ce, j, he, hj, rfl⟩

theorem compileS_load {L : Layout} {depth : Nat} {v : Var} {a : Arr} {i : Exp}
    {code : Array Instr} (h : compileS L depth (.load v a i) = .ok code) :
    ∃ o cap ci j, L.arrs[a]? = some (o, cap) ∧ compileE L 0 i = .ok ci ∧
      L.slots[v]? = some j ∧
      code = ci ++ cmpImm (x 1) cap ++ #[.condSelect .W64 .CSEL (x 2) (x 1) .xzr .CC] ++
        arrBase o ++
        #[.ldr .W64 .X64 false (x 2) (.RegOffset (x 16) (x 2) .UXTX 3),
          .condSelect .W64 .CSEL (x 1) (x 2) .xzr .CC, .str .X64 (x 1) (slotA j)] := by
  simp only [compileS, bind_ok, pure_ok, varAddr_ok, arrInfo_ok] at h
  obtain ⟨⟨o, cap⟩, ha, ci, hi, _, ⟨j, hj, _, rfl⟩, rfl⟩ := h
  exact ⟨o, cap, ci, j, ha, hi, hj, rfl⟩

theorem compileS_store {L : Layout} {depth : Nat} {a : Arr} {i e : Exp}
    {code : Array Instr} (h : compileS L depth (.store a i e) = .ok code) :
    ∃ o cap ci ce, L.arrs[a]? = some (o, cap) ∧ compileE L 0 i = .ok ci ∧
      compileE L 1 e = .ok ce ∧
      code = ci ++ ce ++ cmpImm (x 1) cap ++
        #[.bCond .CC (BitVec.ofInt 64 (4 * 2)), .system true 1#16] ++ arrBase o ++
        #[.str .X64 (x 2) (.RegOffset (x 16) (x 1) .UXTX 3)] := by
  simp only [compileS, bind_ok, pure_ok, arrInfo_ok] at h
  obtain ⟨⟨o, cap⟩, ha, ci, hi, ce, he, ob, hob, rfl⟩ := h
  rw [off_ok hob]
  exact ⟨o, cap, ci, ce, ha, hi, he, rfl⟩

theorem compileS_seq {L : Layout} {depth : Nat} {s t : Stmt} {code : Array Instr}
    (h : compileS L depth (.seq s t) = .ok code) :
    ∃ cs ct, compileS L depth s = .ok cs ∧ compileS L depth t = .ok ct ∧ code = cs ++ ct := by
  simp only [compileS, bind_ok, pure_ok] at h
  obtain ⟨cs, hs, ct, ht, rfl⟩ := h
  exact ⟨cs, ct, hs, ht, rfl⟩

theorem compileS_ite {L : Layout} {depth : Nat} {c : Exp} {s t : Stmt} {code : Array Instr}
    (h : compileS L depth (.ite c s t) = .ok code) :
    ∃ cc cs ct, compileE L 0 c = .ok cc ∧ compileS L depth s = .ok cs ∧
      compileS L depth t = .ok ct ∧
      code = cc ++ #[.cbz .W64 false (x 1) (BitVec.ofInt 64 (4 * ((cs.size : Int) + 2)))] ++ cs ++
        #[.b (BitVec.ofInt 64 (4 * ((ct.size : Int) + 1)))] ++ ct := by
  simp only [compileS, bind_ok, pure_ok] at h
  obtain ⟨cc, hc, cs, hs, ct, ht, o1, ho1, o2, ho2, rfl⟩ := h
  rw [off_ok ho1, off_ok ho2]
  exact ⟨cc, cs, ct, hc, hs, ht, rfl⟩

/-- The five instructions after the bounds of a `for`: the count and the hidden slots at `h`. -/
def loopInit (h : Nat) : Array Instr :=
  #[.addSubShift .W64 .SUBS (x 2) (x 2) (x 1) .LSL 0,
    .condSelect .W64 .CSEL (x 2) (x 2) .xzr .CS,
    .str .X64 (x 1) (slotA h), .str .X64 (x 2) (slotA (h + 1)), .str .X64 .xzr (slotA (h + 2))]

/-- The test at the top of a `for` and the setting of its variable (slot `si`). -/
def loopTop (h si nb : Nat) : Array Instr :=
  #[.ldr .W64 .X64 false (x 1) (slotA (h + 2)), .ldr .W64 .X64 false (x 2) (slotA (h + 1)),
    .addSubShift .W64 .SUBS .xzr (x 1) (x 2) .LSL 0,
    .bCond .CS (BitVec.ofInt 64 (4 * (4 + (nb : Int) + 4))),
    .ldr .W64 .X64 false (x 2) (slotA h), .addSubShift .W64 .ADD (x 2) (x 2) (x 1) .LSL 0,
    .str .X64 (x 2) (slotA si)]

/-- The step of a `for` and its back edge. -/
def loopNext (h nb : Nat) : Array Instr :=
  #[.ldr .W64 .X64 false (x 1) (slotA (h + 2)), .addSubImm .W64 .ADD (x 1) (x 1) 1#12 false,
    .str .X64 (x 1) (slotA (h + 2)), .b (BitVec.ofInt 64 (4 * (-(7 + (nb : Int) + 3))))]

theorem compileS_loop {L : Layout} {depth : Nat} {i : Var} {lo hi : Exp} {body : Stmt}
    {code : Array Instr} (h : compileS L depth (.loop i lo hi body) = .ok code) :
    ∃ clo chi cb si, compileE L 0 lo = .ok clo ∧ compileE L 1 hi = .ok chi ∧
      compileS L (depth + 1) body = .ok cb ∧ L.slots[i]? = some si ∧
      code = clo ++ chi ++ loopInit (L.hidden + 3 * depth) ++
        loopTop (L.hidden + 3 * depth) si cb.size ++ cb ++
        loopNext (L.hidden + 3 * depth) cb.size := by
  simp only [compileS, bind_ok, pure_ok, hiddenAddr_ok, varAddr_ok] at h
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, clo, hlo, chi, hhi, cb, hb, o1, ho1,
    _, ⟨si, hsi, _, rfl⟩, o2, ho2, rfl⟩ := h
  rw [off_ok ho1, off_ok ho2]
  refine ⟨clo, chi, cb, si, hlo, hhi, hb, hsi, ?_⟩
  simp only [loopInit, loopTop, loopNext, Nat.add_zero]

/-- The fuel of a `while` into its hidden slot `h`. -/
def whlInit (h fuel : Nat) : Array Instr := (movImm (x 1) fuel).push (.str .X64 (x 1) (slotA h))

/-- The fuel check at the top of a `while`. -/
def whlTop (h nc nb : Nat) : Array Instr :=
  #[.ldr .W64 .X64 false (x 1) (slotA h),
    .cbz .W64 false (x 1) (BitVec.ofInt 64 (4 * (3 + ((nc + 1 + nb + 1 : Nat) : Int)))),
    .addSubImm .W64 .SUB (x 1) (x 1) 1#12 false, .str .X64 (x 1) (slotA h)]

theorem compileS_whl {L : Layout} {depth : Nat} {c : Exp} {fuel : Nat} {body : Stmt}
    {code : Array Instr} (h : compileS L depth (.whl c fuel body) = .ok code) :
    fuel < 2 ^ 64 ∧ ∃ cc cb, compileE L 0 c = .ok cc ∧ compileS L (depth + 1) body = .ok cb ∧
      code = whlInit (L.hidden + 3 * depth) fuel ++ whlTop (L.hidden + 3 * depth) cc.size cb.size ++
        cc ++ #[.cbz .W64 false (x 1) (BitVec.ofInt 64 (4 * ((cb.size : Int) + 2)))] ++ cb ++
        #[.b (BitVec.ofInt 64 (4 * (-(4 + (cc.size : Int) + 1 + cb.size))))] := by
  simp only [compileS] at h
  split at h
  · simp [bind_ok, throw_ok] at h
  · simp only [bind_ok, pure_ok, hiddenAddr_ok] at h
    obtain ⟨_, ⟨_, rfl⟩, cc, hc, cb, hb, o1, ho1, o2, ho2, o3, ho3, rfl⟩ := h
    rw [off_ok ho1, off_ok ho2, off_ok ho3]
    refine ⟨by omega, cc, cb, hc, hb, ?_⟩
    simp only [whlInit, whlTop, Nat.add_zero]

/-! ## Code inside the function -/

theorem Sub.app_l {C : Array Instr} {p : Nat} {a b : Array Instr} (h : Sub C p (a ++ b)) :
    Sub C p a := by
  intro k hk
  have := h k (by simp; omega)
  rwa [Array.getElem_append_left hk] at this

theorem Sub.app_r {C : Array Instr} {p : Nat} {a b : Array Instr} (h : Sub C p (a ++ b)) :
    Sub C (p + a.size) b := by
  intro k hk
  have := h (a.size + k) (by simp; omega)
  rw [Array.getElem_append_right (by omega)] at this
  simpa [Nat.add_assoc] using this

theorem Sub.push_l {C : Array Instr} {p : Nat} {a : Array Instr} {i : Instr}
    (h : Sub C p (a.push i)) : Sub C p a := by
  rw [← Array.append_singleton] at h
  exact h.app_l

theorem Sub.push_r {C : Array Instr} {p : Nat} {a : Array Instr} {i : Instr}
    (h : Sub C p (a.push i)) : C[p + a.size]? = some i := by
  have := h a.size (by simp)
  simpa using this

theorem Sub.cons {C : Array Instr} {p : Nat} {i : Instr} {l : List Instr} :
    Sub C p (i :: l).toArray ↔ C[p]? = some i ∧ Sub C (p + 1) l.toArray := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun k hk => ?_⟩
    have := h (k + 1) (by simp at hk ⊢; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k =>
      have := h k (by simp at hk ⊢; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

theorem Sub.one {C : Array Instr} {p : Nat} {i : Instr} :
    Sub C p #[i] ↔ C[p]? = some i := by
  rw [show (#[i] : Array Instr) = (i :: []).toArray from rfl, Sub.cons]
  simp [Sub]

/-! ## Traces -/

/-- The trace of `m` instructions from index `k` that only fetch. -/
def pcs (F : Frame) (k : Nat) : Nat → List Effect
  | 0 => []
  | m + 1 => .pc (F.pcAt k) :: pcs F (k + 1) m

theorem pcs_add (F : Frame) (k a b : Nat) : pcs F k (a + b) = pcs F k a ++ pcs F (k + a) b := by
  induction a generalizing k with
  | zero => simp [pcs]
  | succ a ih =>
    rw [Nat.add_right_comm, pcs, ih, pcs]
    simp [Nat.add_assoc, Nat.add_comm 1 a]

theorem NoVarTime.nil : NoVarTime [] := by simp [NoVarTime]

theorem NoVarTime.append {a b : List Effect} (ha : NoVarTime a) (hb : NoVarTime b) :
    NoVarTime (a ++ b) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

theorem nvt_append {a b : List Effect} : NoVarTime (a ++ b) ↔ NoVarTime a ∧ NoVarTime b := by
  simp only [NoVarTime, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem nvt_cons {e : Effect} {l : List Effect} :
    NoVarTime (e :: l) ↔ e ≠ .varTime ∧ NoVarTime l := by
  simp [NoVarTime]

theorem NoVarTime.pcs (F : Frame) (k m : Nat) : NoVarTime (pcs F k m) := by
  induction m generalizing k with
  | zero => exact NoVarTime.nil
  | succ m ih =>
    intro e he
    simp only [A64.Proof.pcs, List.mem_cons] at he
    rcases he with rfl | he
    · nofun
    · exact ih (k + 1) e he

/-! ## One instruction, with the trace written from its index -/

section Wrappers

variable {F : Frame} (hF : F.WF) (prog : Program)
include hF

theorem w_alu {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k) {ins : Instr}
    (hC : F.C[k]? = some ins) {n : Nat} {v : BitVec 64} (halu : Alu s ins n v)
    (hnd : aluEff s ins = []) (hn1 : 1 ≤ n) (hn2 : n < 30) :
    ∃ s', Run prog s s' [.pc (F.pcAt k)] ∧ Inv F s' ∧ s'.pc = F.pcAt (k + 1) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ R s' n = v ∧
      ∀ j, j < 31 → j ≠ n → R s' j = R s j := by
  obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2⟩ := step_alu hF prog hI hk hpc halu hn1 hn2
  rw [hnd, hpc] at h1
  exact ⟨s', h1, h2⟩

theorem w_udiv {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k)
    {n : Nat} {rn rm : Reg} (hC : F.C[k]? = some (.dataProc2 .W64 .UDIV (x n) rn rm))
    (hn1 : 1 ≤ n) (hn2 : n < 30) :
    ∃ s', Run prog s s' [.pc (F.pcAt k), .divOp .W64 false (s.readReg64 rn) (s.readReg64 rm)] ∧
      Inv F s' ∧ s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      R s' n = (if s.readReg64 rm = 0 then 0 else s.readReg64 rn / s.readReg64 rm) ∧
      ∀ j, j < 31 → j ≠ n → R s' j = R s j := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  have halu : Alu s F.C[k] n _ := hCk ▸ Alu.udiv n rn rm
  obtain ⟨s', h1, h2⟩ := step_alu hF prog hI hk hpc halu hn1 hn2
  rw [hCk, hpc] at h1
  exact ⟨s', h1, h2⟩

theorem w_subs {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k)
    {rd rn rm : Reg} (hC : F.C[k]? = some (.addSubShift .W64 .SUBS rd rn rm .LSL 0))
    (hrd : rd = .xzr ∨ ∃ n, rd = x n ∧ 1 ≤ n ∧ n < 30) :
    ∃ s', Run prog s s' [.pc (F.pcAt k)] ∧ Inv F s' ∧ s'.pc = F.pcAt (k + 1) ∧
      s'.mem = s.mem ∧
      ConditionHolds .CS s'.pstate = decide ((s.readReg64 rm).toNat ≤ (s.readReg64 rn).toNat) ∧
      ConditionHolds .CC s'.pstate = decide ((s.readReg64 rn).toNat < (s.readReg64 rm).toNat) ∧
      ∀ j, j < 31 → R s' j = (if rd = x j then s.readReg64 rn - s.readReg64 rm else R s j) := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2⟩ := step_subs hF prog hI hk hpc hCk hrd
  rw [hpc] at h1
  exact ⟨s', h1, h2⟩

theorem w_cmpi {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k) {rn : Reg}
    {imm : BitVec 12} (hC : F.C[k]? = some (.addSubImm .W64 .SUBS .xzr rn imm false)) :
    ∃ s', Run prog s s' [.pc (F.pcAt k)] ∧ Inv F s' ∧ s'.pc = F.pcAt (k + 1) ∧
      s'.mem = s.mem ∧
      ConditionHolds .CC s'.pstate = decide ((s.readReg64 rn).toNat < imm.toNat) ∧
      ∀ j, j < 31 → R s' j = R s j := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2, h3, h4, -, h6, h7⟩ := step_cmp_imm hF prog hI hk hpc hCk
  rw [hpc] at h1
  exact ⟨s', h1, h2, h3, h4, h6, h7⟩

theorem w_ldr {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k) {n j : Nat}
    (hC : F.C[k]? = some (.ldr .W64 .X64 false (x n) (slotA j))) (hj : j < F.L.nslots)
    (hn1 : 1 ≤ n) (hn2 : n < 30) :
    ∃ s', Run prog s s' [.pc (F.pcAt k), .memRead (F.slot j) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      R s' n = s.mem.read64 (F.slot j) ∧ ∀ j', j' < 31 → j' ≠ n → R s' j' = R s j' := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2⟩ := step_ldr_slot hF prog hI hk hpc hCk hj hn1 hn2
  rw [hpc] at h1
  exact ⟨s', h1, h2⟩

theorem w_str {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k) {rt : Reg}
    {j : Nat} (hC : F.C[k]? = some (.str .X64 rt (slotA j))) (hj : j < F.L.nslots) :
    ∃ s', Run prog s s' [.pc (F.pcAt k), .memWrite (F.slot j) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem.write64 (F.slot j) (s.readReg64 rt) ∧
      s'.pstate = s.pstate ∧ ∀ j', j' < 31 → R s' j' = R s j' := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2⟩ := step_str_slot hF prog hI hk hpc hCk hj
  rw [hpc] at h1
  exact ⟨s', h1, h2⟩

theorem w_ldre {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k)
    {n m o j : Nat} (hC : F.C[k]? = some (.ldr .W64 .X64 false (x n) (.RegOffset (x 16) (x m) .UXTX 3)))
    (h16 : R s 16 = F.bb + BitVec.ofNat 64 o) (hm : R s m = BitVec.ofNat 64 j)
    (hin : o + 8 * j + 8 ≤ F.L.size) (hn1 : 1 ≤ n) (hn2 : n < 30) :
    ∃ s', Run prog s s' [.pc (F.pcAt k), .memRead (F.elem o j) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      R s' n = s.mem.read64 (F.elem o j) ∧ ∀ j', j' < 31 → j' ≠ n → R s' j' = R s j' := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2⟩ := step_ldr_elem hF prog hI hk hpc hCk h16 hm hin hn1 hn2
  rw [hpc] at h1
  exact ⟨s', h1, h2⟩

theorem w_stre {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k)
    {n m o j : Nat} (hC : F.C[k]? = some (.str .X64 (x n) (.RegOffset (x 16) (x m) .UXTX 3)))
    (h16 : R s 16 = F.bb + BitVec.ofNat 64 o) (hm : R s m = BitVec.ofNat 64 j)
    (hin : o + 8 * j + 8 ≤ F.L.size) :
    ∃ s', Run prog s s' [.pc (F.pcAt k), .memWrite (F.elem o j) 8] ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1) ∧ s'.mem = s.mem.write64 (F.elem o j) (R s n) ∧
      s'.pstate = s.pstate ∧ ∀ j', j' < 31 → R s' j' = R s j' := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2⟩ := step_str_elem hF prog hI hk hpc hCk h16 hm hin
  rw [hpc] at h1
  exact ⟨s', h1, h2⟩

theorem w_b {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k)
    {off : BitVec 64} {n : Int} {k' : Nat} (hC : F.C[k]? = some (.b off))
    (hoff : off = BitVec.ofInt 64 (4 * n)) (hk' : (k' : Int) = k + n) :
    ∃ s', Run prog s s' [.pc (F.pcAt k)] ∧ Inv F s' ∧ s'.pc = F.pcAt k' ∧ s'.mem = s.mem ∧
      s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2⟩ := step_b hF prog hI hk hpc hCk (k' := k')
    (by rw [hoff]; congr 2; omega)
  rw [hpc] at h1
  exact ⟨s', h1, h2⟩

theorem w_bcond {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k)
    {cond : CondCode} {off : BitVec 64} {n : Int} {k' : Nat} (hC : F.C[k]? = some (.bCond cond off))
    (hoff : off = BitVec.ofInt 64 (4 * n)) (hk' : (k' : Int) = k + n) {c : Bool}
    (hc : ConditionHolds cond s.pstate = c) :
    ∃ s', Run prog s s' [.pc (F.pcAt k), .branch c] ∧ Inv F s' ∧
      s'.pc = (if c then F.pcAt k' else F.pcAt (k + 1)) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2⟩ := step_bcond hF prog hI hk hpc hCk (k' := k')
    (by rw [hoff]; congr 2; omega)
  rw [hpc, hc] at h1
  rw [hc] at h2
  exact ⟨s', h1, h2⟩

theorem w_cbz {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k)
    {rt : Reg} {off : BitVec 64} {n : Int} {k' : Nat} (hC : F.C[k]? = some (.cbz .W64 false rt off))
    (hoff : off = BitVec.ofInt 64 (4 * n)) (hk' : (k' : Int) = k + n) {c : Bool}
    (hc : (s.readReg64 rt == 0#64) = c) :
    ∃ s', Run prog s s' [.pc (F.pcAt k), .branch c] ∧ Inv F s' ∧
      s'.pc = (if c then F.pcAt k' else F.pcAt (k + 1)) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ ∀ j, j < 31 → R s' j = R s j := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2, h3, h4⟩ := step_cbz hF prog hI hk hpc hCk (k' := k')
    (by rw [hoff]; congr 2; omega)
  rw [hpc, hc] at h1
  refine ⟨s', h1, h2, ?_, h4⟩
  rw [h3]; subst hc
  by_cases h0 : s.readReg64 rt = 0 <;> simp [h0]

theorem w_brk {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k)
    (hC : F.C[k]? = some (.system true 1#16)) :
    ∃ s', Run prog s s' [.pc (F.pcAt k), .varTime] ∧ s'.status = .Exited 101#64 := by
  obtain ⟨hk, hCk⟩ := Array.getElem?_eq_some_iff.mp hC
  obtain ⟨s', h1, h2⟩ := step_brk hF prog hI hk hpc hCk
  rw [hpc] at h1
  exact ⟨s', h1, h2⟩

end Wrappers

/-! ## `movImm` -/

/-- The register after `movk`s of the chunks `hs` of `w`, from `v`. -/
def movkVal (w : Nat) (v : BitVec 64) : List Nat → BitVec 64
  | [] => v
  | h :: hs => movkVal w ((v &&& ~~~(0xffff#64 <<< (16 * h))) |||
      ((BitVec.ofNat 16 (w >>> (16 * h) % 65536)).zeroExtend 64 <<< (16 * h))) hs

theorem chunk_bit (w h j : Nat) :
    (BitVec.ofNat 16 (w >>> (16 * h) % 65536)).getLsbD j =
      (decide (j < 16) && w.testBit (16 * h + j)) := by
  rw [show (65536 : Nat) = 2 ^ 16 from rfl, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  cases decide (j < 16) <;> simp

theorem ffff_bit (j : Nat) (hj : j < 64) : (65535#64)[j] = decide (j < 16) := by
  rw [← BitVec.getLsbD_eq_getElem,
    show (65535#64) = BitVec.ofNat 64 (2 ^ 16 - 1) from rfl, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  simp [hj]

theorem movk_bit (v : BitVec 64) (w h i : Nat) (hi : i < 64) :
    ((v &&& ~~~(0xffff#64 <<< (16 * h))) |||
      ((BitVec.ofNat 16 (w >>> (16 * h) % 65536)).zeroExtend 64 <<< (16 * h))).getLsbD i =
      if 16 * h ≤ i ∧ i < 16 * h + 16 then w.testBit i else v.getLsbD i := by
  simp [hi, chunk_bit]
  by_cases h1 : i < 16 * h
  · simp [h1]; omega
  · have e : 16 * h + (i - 16 * h) = i := by omega
    by_cases h2 : i < 16 * h + 16
    · have h3 : i - 16 * h < 16 := by omega
      simp [h1, h2, ffff_bit _ (by omega : i - 16 * h < 64), e, h3]
    · have h3 : ¬ i - 16 * h < 16 := by omega
      simp [h1, h2, ffff_bit _ (by omega : i - 16 * h < 64), h3]

theorem movkVal_bit (w : Nat) (hs : List Nat) (v : BitVec 64) (i : Nat) (hi : i < 64) :
    (movkVal w v hs).getLsbD i =
      if ∃ h ∈ hs, 16 * h ≤ i ∧ i < 16 * h + 16 then w.testBit i else v.getLsbD i := by
  induction hs generalizing v with
  | nil => simp [movkVal]
  | cons h hs ih =>
    rw [movkVal, ih, movk_bit _ _ _ _ hi]
    by_cases h1 : 16 * h ≤ i ∧ i < 16 * h + 16
    · simp only [h1, and_self, ite_true]
      split <;> simp_all
    · by_cases h2 : ∃ h ∈ hs, 16 * h ≤ i ∧ i < 16 * h + 16
      · simp [h2]
      · simp only [h2, ite_false, h1]
        split
        · rename_i h3
          obtain ⟨h', hm, hh⟩ := h3
          simp at hm
          rcases hm with rfl | hm
          · exact absurd hh h1
          · exact absurd ⟨h', hm, hh⟩ h2
        · rfl

theorem movImm_val (w : Nat) :
    movkVal w ((BitVec.ofNat 16 (w >>> (16 * 0) % 65536)).zeroExtend 64 <<< 0)
      (List.filter (fun h => decide (w >>> (16 * h) % 65536 ≠ 0))
        (List.map (fun h => h + 1) (List.range 3))) = BitVec.ofNat 64 w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [movkVal_bit _ _ _ _ hi]
  simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  split
  · rfl
  · rename_i hn
    have hz0 := chunk_bit w 0 i
    simp only [Nat.mul_zero, Nat.zero_add] at hz0
    simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, hz0]
    by_cases h16 : i < 16
    · simp [h16]
    · simp only [h16, decide_false, Bool.false_and]
      -- the chunk of `i` was left out, so it is zero
      have hc : 1 ≤ i / 16 ∧ i / 16 ≤ 3 := by omega
      have hz : w >>> (16 * (i / 16)) % 65536 = 0 := by
        refine Classical.byContradiction fun hne => ?_
        apply hn
        refine ⟨i / 16, ?_, by omega, by omega⟩
        simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
        exact ⟨⟨i / 16 - 1, by omega, by omega⟩, hne⟩
      have := chunk_bit w (i / 16) (i - 16 * (i / 16))
      rw [hz] at this
      simp only [BitVec.getLsbD_zero] at this
      rw [show 16 * (i / 16) + (i - 16 * (i / 16)) = i by omega] at this
      have h' : i - 16 * (i / 16) < 16 := by omega
      simp [h'] at this
      exact this.symm

section MovImm

variable {F : Frame} (hF : F.WF) (prog : Program)
include hF

theorem w_movks {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k) {n w : Nat}
    (hn1 : 1 ≤ n) (hn2 : n < 30) (hs : List Nat)
    (hsub : Sub F.C k (hs.map fun h => Instr.moveWide .W64 .MOVK (x n)
      (BitVec.ofNat 16 (w >>> (16 * h) % 65536)) (16 * h)).toArray) :
    ∃ s', Run prog s s' (pcs F k hs.length) ∧ Inv F s' ∧ s'.pc = F.pcAt (k + hs.length) ∧
      s'.mem = s.mem ∧ s'.pstate = s.pstate ∧ R s' n = movkVal w (R s n) hs ∧
      ∀ j, j < 31 → j ≠ n → R s' j = R s j := by
  induction hs generalizing k s with
  | nil => exact ⟨s, .refl s, hI, hpc, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | cons h hs ih =>
    rw [List.map_cons, Sub.cons] at hsub
    obtain ⟨s1, r1, I1, pc1, m1, ps1, v1, o1⟩ :=
      w_alu hF prog hI hpc hsub.1 (Alu.movk n _ _) rfl hn1 hn2
    obtain ⟨s2, r2, I2, pc2, m2, ps2, v2, o2⟩ := ih I1 pc1 hsub.2
    refine ⟨s2, r1.trans r2, I2, by rw [pc2]; simp [Nat.add_assoc, Nat.add_comm 1],
      m2.trans m1, ps2.trans ps1, by rw [v2, v1]; rfl, fun j hj hjn => by rw [o2 j hj hjn, o1 j hj hjn]⟩

/-- `movImm` puts `w` mod `2^64` in its register and changes nothing else. -/
theorem w_movImm {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k) {n w : Nat}
    (hn1 : 1 ≤ n) (hn2 : n < 30) (hsub : Sub F.C k (movImm (x n) w)) :
    ∃ s', Run prog s s' (pcs F k (movImm (x n) w).size) ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + (movImm (x n) w).size) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      R s' n = BitVec.ofNat 64 w ∧ ∀ j, j < 31 → j ≠ n → R s' j = R s j := by
  simp only [movImm] at hsub ⊢
  obtain ⟨s1, r1, I1, pc1, m1, ps1, v1, o1⟩ :=
    w_alu hF prog hI hpc (Sub.one.mp hsub.app_l) (Alu.movz n _ _) rfl hn1 hn2
  obtain ⟨s2, r2, I2, pc2, m2, ps2, v2, o2⟩ := w_movks hF prog I1 pc1 hn1 hn2 _ hsub.app_r
  refine ⟨s2, ?_, I2, ?_, m2.trans m1, ps2.trans ps1, ?_,
    fun j hj hjn => by rw [o2 j hj hjn, o1 j hj hjn]⟩
  · have := r1.trans r2
    simpa [Nat.add_comm 1, pcs] using this
  · rw [pc2]; simp [Nat.add_assoc, Nat.add_comm 1]
  · rw [v2, v1, movImm_val]

end MovImm

/-! ## Operators -/

theorem val_mulhi (a b : Word) :
    (BinOp.apply .mulhi a b).toBitVec =
      ((a.toBitVec.zeroExtend 128 * b.toBitVec.zeroExtend 128) >>> 64).truncate 64 := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
  have hab : a.toNat * b.toNat < 2 ^ 128 := by
    have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
    simpa using this
  have hb' : b.toNat % 2 ^ 128 = b.toNat := Nat.mod_eq_of_lt (by omega)
  simp [BinOp.apply, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hab, hb',
    Nat.shiftRight_eq_div_pow]

/-- `Alu.umulh`'s value is the IR's `mulhi`. -/
theorem umulh_val (a b : Word) :
    (((a.toBitVec.zeroExtend 128 * b.toBitVec.zeroExtend 128) >>> 64).truncate 64 : BitVec 64) =
      (BinOp.apply .mulhi a b).toBitVec :=
  (val_mulhi a b).symm

theorem val_div (a b : Word) :
    (BinOp.apply .div a b).toBitVec =
      (if b.toBitVec = 0 then 0 else a.toBitVec / b.toBitVec) := by
  by_cases hb : b.toBitVec = 0 <;> simp [BinOp.apply, hb]
  intro h; exact absurd h hb

theorem val_mod (a b : Word) :
    (BinOp.apply .mod a b).toBitVec =
      a.toBitVec - (if b.toBitVec = 0 then 0 else a.toBitVec / b.toBitVec) * b.toBitVec := by
  by_cases hb : b.toBitVec = 0
  · simp [BinOp.apply, hb]
  · simp only [BinOp.apply, hb, ite_false, UInt64.toBitVec_mod]
    apply BitVec.eq_of_toNat_eq
    have h1 := Nat.div_mul_le_self a.toNat b.toNat
    have h2 : a.toNat < 2 ^ 64 := a.toNat_lt_size
    have h3 := Nat.mod_add_div a.toNat b.toNat
    simp [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv]
    rw [Nat.mod_eq_of_lt (by omega : a.toNat / b.toNat * b.toNat < 2 ^ 64)]
    rw [Nat.mul_comm] at h3
    generalize a.toNat / b.toNat * b.toNat = X at *
    omega

/-- The trace of `binOp`: `udiv` shows its operands. -/
def binTr (F : Frame) (k : Nat) (op : BinOp) (a b : Word) : List Effect :=
  match op with
  | .div => [.pc (F.pcAt k), .divOp .W64 false a.toBitVec b.toBitVec]
  | .mod => [.pc (F.pcAt k), .divOp .W64 false a.toBitVec b.toBitVec, .pc (F.pcAt (k + 1))]
  | _ => [.pc (F.pcAt k)]

theorem binTr_eq {F : Frame} {k : Nat} {op : BinOp} {a1 b1 a2 b2 : Word}
    (h : LeakModel.std.leaks op = true → a1 = a2 ∧ b1 = b2) :
    binTr F k op a1 b1 = binTr F k op a2 b2 := by
  cases op <;> simp_all [binTr, LeakModel.std]

theorem NoVarTime.binTr (F : Frame) (k : Nat) (op : BinOp) (a b : Word) :
    NoVarTime (A64.Proof.binTr F k op a b) := by
  cases op <;> simp [NoVarTime, A64.Proof.binTr]

/-- `NoVarTime` of a trace written out. -/
macro "nvt" : tactic => `(tactic| simp only [nvt_append, nvt_cons, NoVarTime.pcs, NoVarTime.nil,
  NoVarTime.binTr, ne_eq, reduceCtorEq, not_false_eq_true, and_true, true_and, and_self])

section BinOp

variable {F : Frame} (hF : F.WF) (prog : Program)
include hF

theorem w_binOp {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k) {op : BinOp}
    {d : Nat} (hd : d + 1 < 15) (hsub : Sub F.C k (binOp op (x (d + 1)) (x (d + 1)) (x (d + 2))))
    {a b : Word} (ha : R s (d + 1) = a.toBitVec) (hb : R s (d + 2) = b.toBitVec) :
    ∃ s', Run prog s s' (binTr F k op a b) ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + (binOp op (x (d + 1)) (x (d + 1)) (x (d + 2))).size) ∧
      s'.mem = s.mem ∧ R s' (d + 1) = (op.apply a b).toBitVec ∧
      ∀ j, 1 ≤ j → j ≤ d → R s' j = R s j := by
  cases op
  case div =>
    obtain ⟨s', r, I, pc, m, -, v, o⟩ :=
      w_udiv hF prog hI hpc (Sub.one.mp hsub) (by omega) (by omega)
    simp only [readReg64_x, ha, hb] at r v
    exact ⟨s', r, I, pc, m, by rw [v, val_div], fun j h1 h2 => o j (by omega) (by omega)⟩
  case mod =>
    rw [binOp, Sub.cons, Sub.one] at hsub
    obtain ⟨s1, r1, I1, pc1, m1, -, v1, o1⟩ :=
      w_udiv hF prog hI hpc hsub.1 (by omega) (by omega)
    obtain ⟨s2, r2, I2, pc2, m2, -, v2, o2⟩ :=
      w_alu hF prog I1 pc1 hsub.2 (Alu.msub _ _ _ _) rfl (by omega) (by omega)
    simp only [readReg64_x, ha, hb] at r1 v1
    refine ⟨s2, r1.trans r2, I2, pc2, m2.trans m1, ?_, fun j h1 h2 => ?_⟩
    · rw [v2]; simp only [readReg64_x]
      rw [v1, o1 (d + 1) (by omega) (by omega), o1 (d + 2) (by omega) (by omega), ha, hb, val_mod]
    · rw [o2 j (by omega) (by omega), o1 j (by omega) (by omega)]
  case mulhi =>
    obtain ⟨s', r, I, pc, m, -, v, o⟩ :=
      w_alu hF prog hI hpc (Sub.one.mp hsub) (Alu.umulh _ _ _) rfl (by omega) (by omega)
    refine ⟨s', r, I, pc, m, ?_, fun j h1 h2 => o j (by omega) (by omega)⟩
    rw [v]
    simp only [readReg64_x, ha, hb]
    exact umulh_val a b
  all_goals
    obtain ⟨s', r, I, pc, m, -, v, o⟩ :=
      w_alu hF prog hI hpc (Sub.one.mp hsub) (by constructor) rfl (by omega) (by omega)
    refine ⟨s', r, I, pc, m, ?_, fun j h1 h2 => o j (by omega) (by omega)⟩
    rw [v]
    simp [ha, hb, BinOp.apply, sarW]

end BinOp

/-! ## Comparing with a capacity, an array's address -/

theorem ofNat_toNat_word (w : Word) : BitVec.ofNat 64 w.toNat = w.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem ofNat12 {o : Nat} (h : o < 4096) :
    (BitVec.ofNat 12 o).zeroExtend 64 = BitVec.ofNat 64 o := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64)]

theorem ofNat12_shift {o : Nat} (h1 : o % 4096 = 0) (h2 : o / 4096 < 4096) :
    (BitVec.ofNat 12 (o / 4096)).zeroExtend 64 <<< 12 = BitVec.ofNat 64 o := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h2, Nat.shiftLeft_eq]
  have : o / 4096 * 4096 = o := by omega
  rw [this, Nat.mod_eq_of_lt (by omega : o < 2 ^ 64)]

section Pieces

variable {F : Frame} (hF : F.WF) (prog : Program)
include hF

/-- `cmpImm x1 cap` sets `lo` to `x1 < cap` and writes only `x17`. -/
theorem w_cmpImm {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k)
    {cap : Nat} (hcap : cap < 2 ^ 64) (hsub : Sub F.C k (cmpImm (x 1) cap)) :
    ∃ s', Run prog s s' (pcs F k (cmpImm (x 1) cap).size) ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + (cmpImm (x 1) cap).size) ∧ s'.mem = s.mem ∧
      ConditionHolds .CC s'.pstate = decide ((R s 1).toNat < cap) ∧
      ∀ j, j < 31 → j ≠ 17 → R s' j = R s j := by
  unfold cmpImm at hsub ⊢
  by_cases hc : cap < 4096
  · simp only [hc, ↓reduceIte] at hsub ⊢
    obtain ⟨s', r1, I1, pc1, m1, c1, o1⟩ := w_cmpi hF prog hI hpc (Sub.one.mp hsub)
    refine ⟨s', by simpa [pcs] using r1, I1, by simpa using pc1, m1, ?_,
      fun j hj _ => o1 j hj⟩
    rw [c1]; simp [Nat.mod_eq_of_lt hc]
  · simp only [hc, ↓reduceIte] at hsub ⊢
    obtain ⟨s1, r1, I1, pc1, m1, -, v1, o1⟩ :=
      w_movImm hF prog hI hpc (by omega) (by omega) hsub.push_l
    obtain ⟨s2, r2, I2, pc2, m2, -, c2, o2⟩ :=
      w_subs hF prog I1 pc1 hsub.push_r (Or.inl rfl)
    refine ⟨s2, ?_, I2, by rw [pc2]; simp [Nat.add_assoc], m2.trans m1, ?_, fun j hj hj17 => ?_⟩
    · have := r1.trans r2
      rw [show [Arm64.Effect.pc (F.pcAt (k + (movImm (x 17) cap).size))] =
        pcs F (k + (movImm (x 17) cap).size) 1 from rfl, ← pcs_add] at this
      simpa using this
    · rw [c2]
      simp only [readReg64_x, v1, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hcap, o1 1 (by omega) (by omega)]
    · rw [o2 j hj, ite_eq_right_of_eq_false _ _ (by simp [x]), o1 j hj hj17]

/-- `arrBase o` puts the address of offset `o` in `x16`, and changes nothing else. -/
theorem w_arrBase {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k)
    {o : Nat} (hsub : Sub F.C k (arrBase o)) :
    ∃ s', Run prog s s' (pcs F k (arrBase o).size) ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + (arrBase o).size) ∧ s'.mem = s.mem ∧ s'.pstate = s.pstate ∧
      R s' 16 = F.bb + BitVec.ofNat 64 o ∧ ∀ j, j < 31 → j ≠ 16 → R s' j = R s j := by
  unfold arrBase at hsub ⊢
  by_cases h1 : o < 4096
  · simp only [h1, ↓reduceIte] at hsub ⊢
    obtain ⟨s', r1, I1, pc1, m1, p1, v1, o1⟩ :=
      w_alu hF prog hI hpc (Sub.one.mp hsub) (Alu.addImm _ _ _ _) rfl (by omega) (by omega)
    refine ⟨s', by simpa [pcs] using r1, I1, by simpa using pc1, m1, p1, ?_, o1⟩
    rw [v1]; simp only [readReg64_x, hI.2.2.1, Bool.false_eq_true, ite_false, ofNat12 h1]
  · simp only [h1, ↓reduceIte] at hsub ⊢
    by_cases h2 : o % 4096 = 0 ∧ o / 4096 < 4096
    · simp only [h2, and_self, ↓reduceIte] at hsub ⊢
      obtain ⟨s', r1, I1, pc1, m1, p1, v1, o1⟩ :=
        w_alu hF prog hI hpc (Sub.one.mp hsub) (Alu.addImm _ _ _ _) rfl (by omega) (by omega)
      refine ⟨s', by simpa [pcs] using r1, I1, by simpa using pc1, m1, p1, ?_, o1⟩
      rw [v1]; simp only [readReg64_x, hI.2.2.1, ite_true, ofNat12_shift h2.1 h2.2]
    · simp only [h2, ↓reduceIte] at hsub ⊢
      obtain ⟨s1, r1, I1, pc1, m1, p1, v1, o1⟩ :=
        w_movImm hF prog hI hpc (by omega) (by omega) hsub.push_l
      obtain ⟨s2, r2, I2, pc2, m2, p2, v2, o2⟩ :=
        w_alu hF prog I1 pc1 hsub.push_r (Alu.add _ _ _) rfl (by omega) (by omega)
      refine ⟨s2, ?_, I2, by rw [pc2]; simp [Nat.add_assoc], m2.trans m1, p2.trans p1, ?_,
        fun j hj hj16 => by rw [o2 j hj hj16, o1 j hj hj16]⟩
      · have := r1.trans r2
        rw [show [Arm64.Effect.pc (F.pcAt (k + (movImm (x 16) o).size))] =
          pcs F (k + (movImm (x 16) o).size) 1 from rfl, ← pcs_add] at this
        simpa using this
      · rw [v2]
        simp only [readReg64_x, v1, o1 0 (by omega) (by omega), hI.2.2.1]

end Pieces

/-! ## Two runs of a statement -/

/-- The hidden slots below depth `depth` hold in `m'` what they held in `m`. -/
def Keep (F : Frame) (depth : Nat) (m m' : Mem LinuxVmMeta) : Prop :=
  ∀ k, F.L.hidden ≤ k → k < F.L.hidden + 3 * depth → m'.read64 (F.slot k) = m.read64 (F.slot k)

theorem Keep.refl (F : Frame) (d : Nat) (m : Mem LinuxVmMeta) : Keep F d m m :=
  fun _ _ _ => rfl

theorem Keep.of_eq {F : Frame} {d : Nat} {m m' : Mem LinuxVmMeta} (h : m' = m) : Keep F d m m' :=
  h ▸ Keep.refl F d m

theorem Keep.trans {F : Frame} {d : Nat} {m1 m2 m3 : Mem LinuxVmMeta} (h1 : Keep F d m1 m2)
    (h2 : Keep F d m2 m3) : Keep F d m1 m3 :=
  fun k a b => (h2 k a b).trans (h1 k a b)

theorem Keep.mono {F : Frame} {d d' : Nat} {m m' : Mem LinuxVmMeta} (hd : d ≤ d')
    (h : Keep F d' m m') : Keep F d m m' :=
  fun k a b => h k a (by omega)

theorem Keep.write_slot {F : Frame} (hF : F.WF) {d k : Nat}
    (hd : F.L.hidden + 3 * d ≤ F.L.nslots) (hk : k < F.L.nslots)
    (hout : k < F.L.hidden ∨ F.L.hidden + 3 * d ≤ k) (m : Mem LinuxVmMeta) (v : BitVec 64) :
    Keep F d m (m.write64 (F.slot k) v) :=
  fun j h1 h2 => read64_write64_apart m (slot_apart hF hk (by omega) (by omega)) v

theorem Keep.write_elem {F : Frame} (hF : F.WF) {d : Nat} (hd : F.L.hidden + 3 * d ≤ F.L.nslots)
    {a : Arr} {o c j : Nat} (ha : F.L.arrs[a]? = some (o, c)) (hj : j < c)
    (m : Mem LinuxVmMeta) (v : BitVec 64) :
    Keep F d m (m.write64 (F.elem o j) v) :=
  fun k h1 h2 => read64_write64_apart m (slot_elem_apart hF (by omega) ha hj).symm v

/-- Where the two runs of a statement's code end: both at index `q` with the block holding
`τ1` and `τ2` and the hidden slots below `depth` kept, when `f1` and `f2` hold; both at
`brk #1` when neither does. -/
def Out (F : Frame) (depth q : Nat) (f1 f2 : Prop) (τ1 τ2 : CT.State)
    (s1 s2 s1' s2' : Arm64.State) (tr : List Effect) : Prop :=
  (f1 ∧ f2 ∧ NoVarTime tr ∧ Inv F s1' ∧ Inv F s2' ∧ s1'.pc = F.pcAt q ∧ s2'.pc = F.pcAt q ∧
    Enc F τ1 s1'.mem ∧ Enc F τ2 s2'.mem ∧ Keep F depth s1.mem s1'.mem ∧
    Keep F depth s2.mem s2'.mem) ∨
  (¬ f1 ∧ ¬ f2 ∧ s1'.status = .Exited 101#64 ∧ s2'.status = .Exited 101#64)

/-- Two runs with one trace that end as `Out` says. -/
def Sim (prog : Program) (F : Frame) (depth q : Nat) (f1 f2 : Prop) (τ1 τ2 : CT.State)
    (s1 s2 : Arm64.State) : Prop :=
  ∃ s1' s2' tr, Run prog s1 s1' tr ∧ Run prog s2 s2' tr ∧ Out F depth q f1 f2 τ1 τ2 s1 s2 s1' s2' tr

section SimLemmas

variable {prog : Program} {F : Frame} {depth q : Nat} {f1 f2 : Prop} {τ1 τ2 : CT.State}
  {s1 s2 : Arm64.State}

theorem Sim.done (hf1 : f1) (hf2 : f2) (hI1 : Inv F s1) (hI2 : Inv F s2)
    (hpc1 : s1.pc = F.pcAt q) (hpc2 : s2.pc = F.pcAt q) (hE1 : Enc F τ1 s1.mem)
    (hE2 : Enc F τ2 s2.mem) : Sim prog F depth q f1 f2 τ1 τ2 s1 s2 :=
  ⟨s1, s2, [], .refl _, .refl _, Or.inl ⟨hf1, hf2, NoVarTime.nil, hI1, hI2, hpc1, hpc2, hE1, hE2,
    Keep.refl _ _ _, Keep.refl _ _ _⟩⟩

theorem Sim.stop {t1 t2 : Arm64.State} {tr : List Effect} (r1 : Run prog s1 t1 tr)
    (r2 : Run prog s2 t2 tr) (hf1 : ¬ f1) (hf2 : ¬ f2) (h1 : t1.status = .Exited 101#64)
    (h2 : t2.status = .Exited 101#64) : Sim prog F depth q f1 f2 τ1 τ2 s1 s2 :=
  ⟨t1, t2, tr, r1, r2, Or.inr ⟨hf1, hf2, h1, h2⟩⟩

/-- Runs of straight-line code before. -/
theorem Sim.pre {t1 t2 : Arm64.State} {tr : List Effect} (r1 : Run prog s1 t1 tr)
    (r2 : Run prog s2 t2 tr) (nv : NoVarTime tr) (k1 : Keep F depth s1.mem t1.mem)
    (k2 : Keep F depth s2.mem t2.mem) (h : Sim prog F depth q f1 f2 τ1 τ2 t1 t2) :
    Sim prog F depth q f1 f2 τ1 τ2 s1 s2 := by
  obtain ⟨u1, u2, tr', q1, q2, h⟩ := h
  refine ⟨u1, u2, tr ++ tr', r1.trans q1, r2.trans q2, ?_⟩
  rcases h with ⟨a1, a2, nv', I1, I2, p1, p2, E1, E2, l1, l2⟩ | h
  · exact Or.inl ⟨a1, a2, nv.append nv', I1, I2, p1, p2, E1, E2, k1.trans l1, k2.trans l2⟩
  · exact Or.inr h

theorem Sim.congr {g1 g2 : Prop} {ρ1 ρ2 : CT.State} {q' : Nat} (h1 : f1 ↔ g1) (h2 : f2 ↔ g2)
    (e1 : τ1 = ρ1) (e2 : τ2 = ρ2) (eq : q = q') (h : Sim prog F depth q f1 f2 τ1 τ2 s1 s2) :
    Sim prog F depth q' g1 g2 ρ1 ρ2 s1 s2 := by
  subst e1 e2 eq
  obtain ⟨u1, u2, tr, q1, q2, h⟩ := h
  refine ⟨u1, u2, tr, q1, q2, ?_⟩
  rcases h with ⟨a1, a2, rest⟩ | ⟨a1, a2, rest⟩
  · exact Or.inl ⟨h1.mp a1, h2.mp a2, rest⟩
  · exact Or.inr ⟨mt h1.mpr a1, mt h2.mpr a2, rest⟩

/-- One statement's code, then another's from where the first ends. -/
theorem Sim.seq {dA r : Nat} {g1 g2 : Prop} {ρ1 ρ2 : CT.State} (hd : depth ≤ dA)
    (h : Sim prog F dA q f1 f2 τ1 τ2 s1 s2)
    (hk : ∀ t1 t2, Inv F t1 → Inv F t2 → t1.pc = F.pcAt q → t2.pc = F.pcAt q →
      Enc F τ1 t1.mem → Enc F τ2 t2.mem → Keep F dA s1.mem t1.mem → Keep F dA s2.mem t2.mem →
      Sim prog F depth r g1 g2 ρ1 ρ2 t1 t2) :
    Sim prog F depth r (f1 ∧ g1) (f2 ∧ g2) ρ1 ρ2 s1 s2 := by
  obtain ⟨t1, t2, tr, r1, r2, h⟩ := h
  rcases h with ⟨a1, a2, nv, I1, I2, p1, p2, E1, E2, k1, k2⟩ | ⟨a1, a2, st1, st2⟩
  · exact Sim.pre r1 r2 nv (k1.mono hd) (k2.mono hd)
      (Sim.congr (and_iff_right a1).symm (and_iff_right a2).symm rfl rfl rfl
        (hk t1 t2 I1 I2 p1 p2 E1 E2 k1 k2))
  · exact Sim.stop r1 r2 (fun h => a1 h.1) (fun h => a2 h.1) st1 st2

end SimLemmas

/-- What `simS` says of `code`, the code of `s` at depth `depth` and index `p`. -/
def SimS (prog : Program) (F : Frame) (s : Stmt) (depth p : Nat) (code : Array Instr) : Prop :=
  ∀ s1 s2 σ1 σ2, Inv F s1 → Inv F s2 → s1.pc = F.pcAt p → s2.pc = F.pcAt p →
    Enc F σ1 s1.mem → Enc F σ2 s2.mem → (exec .std s σ1).2 = (exec .std s σ2).2 →
    Sim prog F depth (p + code.size) (Fits F.L s σ1) (Fits F.L s σ2) (run s σ1) (run s σ2) s1 s2

theorem Sub.at_eq {C : Array Instr} {p q : Nat} {a : Array Instr} (h : Sub C p a) (hq : q = p) :
    Sub C q a := hq ▸ h

theorem slot_lt_n {F : Frame} (hF : F.WF) {v : Var} {j : Nat} (hj : F.L.slots[v]? = some j) :
    j < F.L.nslots :=
  Nat.lt_of_lt_of_le (hF.layout.slot_lt v j hj) hF.layout.hidden_le

theorem cap_lt {F : Frame} (hF : F.WF) {a : Arr} {o cap : Nat} (ha : F.L.arrs[a]? = some (o, cap)) :
    cap < 2 ^ 64 := by
  have h1 := (hF.layout.arr_in a o cap ha).2.2.2
  have h2 := hF.block_nowrap
  omega

section Tails

variable {F : Frame} (hF : F.WF) (prog : Program)
include hF

/-- The code of `x := a[i]` after `i`. -/
theorem tail_load {t1 t2 : Arm64.State} {σ1 σ2 : CT.State} {k o cap j depth : Nat} {v : Var}
    {a : Arr} {iv : Word} (ha : F.L.arrs[a]? = some (o, cap)) (hj : F.L.slots[v]? = some j)
    (hd : F.L.hidden + 3 * depth ≤ F.L.nslots)
    (hcmp : Sub F.C k (cmpImm (x 1) cap))
    (hcsel : F.C[k + (cmpImm (x 1) cap).size]? = some (.condSelect .W64 .CSEL (x 2) (x 1) .xzr .CC))
    (hab : Sub F.C (k + (cmpImm (x 1) cap).size + 1) (arrBase o))
    (hrest : Sub F.C (k + (cmpImm (x 1) cap).size + 1 + (arrBase o).size)
      #[.ldr .W64 .X64 false (x 2) (.RegOffset (x 16) (x 2) .UXTX 3),
        .condSelect .W64 .CSEL (x 1) (x 2) .xzr .CC, .str .X64 (x 1) (slotA j)])
    (I1 : Inv F t1) (I2 : Inv F t2) (pc1 : t1.pc = F.pcAt k) (pc2 : t2.pc = F.pcAt k)
    (E1 : Enc F σ1 t1.mem) (E2 : Enc F σ2 t2.mem) (v1 : R t1 1 = iv.toBitVec)
    (v2 : R t2 1 = iv.toBitVec) :
    Sim prog F depth (k + (cmpImm (x 1) cap).size + 1 + (arrBase o).size + 1 + 1 + 1) True True
      (σ1.set v (σ1.load a iv)) (σ2.set v (σ2.load a iv)) t1 t2 := by
  have hcap := cap_lt hF ha
  obtain ⟨hoa, -, hc1, hin⟩ := hF.layout.arr_in a o cap ha
  have hjn := slot_lt_n hF hj
  rw [Sub.cons, Sub.cons, Sub.one] at hrest
  obtain ⟨hC1, hC2, hC3⟩ := hrest
  -- the index, or 0 past the capacity
  let j' := if iv.toNat < cap then iv.toNat else 0
  have hj' : o + 8 * j' + 8 ≤ F.L.size := by
    simp only [j']; split <;> omega
  have hv2 : (if iv.toNat < cap then iv.toBitVec else 0) = BitVec.ofNat 64 j' := by
    simp only [j']; split
    · exact (ofNat_toNat_word iv).symm
    · rfl
  -- one run
  have one : ∀ (t : Arm64.State) (σ : CT.State), Inv F t → t.pc = F.pcAt k → Enc F σ t.mem →
      R t 1 = iv.toBitVec → ∃ u, Run prog t u
        (pcs F k (cmpImm (x 1) cap).size ++ [.pc (F.pcAt (k + (cmpImm (x 1) cap).size))] ++
          pcs F (k + (cmpImm (x 1) cap).size + 1) (arrBase o).size ++
          [.pc (F.pcAt (k + (cmpImm (x 1) cap).size + 1 + (arrBase o).size)),
            .memRead (F.elem o j') 8] ++
          [.pc (F.pcAt (k + (cmpImm (x 1) cap).size + 1 + (arrBase o).size + 1))] ++
          [.pc (F.pcAt (k + (cmpImm (x 1) cap).size + 1 + (arrBase o).size + 1 + 1)),
            .memWrite (F.slot j) 8]) ∧
        Inv F u ∧ u.pc = F.pcAt (k + (cmpImm (x 1) cap).size + 1 + (arrBase o).size + 1 + 1 + 1) ∧
        Enc F (σ.set v (σ.load a iv)) u.mem ∧ Keep F depth t.mem u.mem := by
    intro t σ I pc E hv
    obtain ⟨u1, r1, J1, pc1, m1, cc1, o1⟩ := w_cmpImm hF prog I pc hcap hcmp
    obtain ⟨u2, r2, J2, pc2, m2, ps2, val2, o2⟩ :=
      w_alu hF prog J1 pc1 hcsel (Alu.csel _ _ _ _) rfl (by omega) (by omega)
    obtain ⟨u3, r3, J3, pc3, m3, ps3, val3, o3⟩ := w_arrBase hF prog J2 pc2 hab
    have h2 : R u3 2 = BitVec.ofNat 64 j' := by
      rw [o3 2 (by omega) (by omega), val2, readReg64_x, readReg64_xzr, cc1,
        o1 1 (by omega) (by omega), hv, ← hv2]
      simp only [UInt64.toNat_toBitVec, decide_eq_true_eq]
    obtain ⟨u4, r4, J4, pc4, m4, ps4, val4, o4⟩ :=
      w_ldre hF prog J3 pc3 hC1 val3 h2 hj' (by omega) (by omega)
    obtain ⟨u5, r5, J5, pc5, m5, ps5, val5, o5⟩ :=
      w_alu hF prog J4 pc4 hC2 (Alu.csel _ _ _ _) rfl (by omega) (by omega)
    obtain ⟨u6, r6, J6, pc6, m6, -, -⟩ := w_str hF prog J5 pc5 hC3 hjn
    have hm : u5.mem = t.mem := by rw [m5, m4, m3, m2, m1]
    have hval : u5.readReg64 (x 1) = (σ.load a iv).toBitVec := by
      rw [readReg64_x, val5, readReg64_x, readReg64_xzr, val4, ps4, ps3, ps2, cc1, m3, m2, m1,
        hv, ← Enc.load E ha iv]
      simp only [UInt64.toNat_toBitVec, decide_eq_true_eq, j']
      split <;> simp_all
    refine ⟨u6, (((((r1.trans r2).trans r3).trans r4).trans r5).trans r6), J6, pc6, ?_, ?_⟩
    · rw [m6, hm, hval]
      exact Enc.set hF E hj _
    · rw [m6, hm]
      exact Keep.write_slot hF hd hjn (Or.inl (hF.layout.slot_lt v j hj)) _ _
  obtain ⟨u1, q1, J1, qc1, F1, K1⟩ := one t1 σ1 I1 pc1 E1 v1
  obtain ⟨u2, q2, J2, qc2, F2, K2⟩ := one t2 σ2 I2 pc2 E2 v2
  exact Sim.pre q1 q2 (by nvt) K1 K2
    (Sim.done trivial trivial J1 J2 qc1 qc2 F1 F2)

/-- The code of `a[i] := e` after `i` and `e`. -/
theorem tail_store {t1 t2 : Arm64.State} {σ1 σ2 : CT.State} {k o cap depth : Nat} {a : Arr}
    {iv ev1 ev2 : Word} (ha : F.L.arrs[a]? = some (o, cap))
    (hd : F.L.hidden + 3 * depth ≤ F.L.nslots)
    (hcmp : Sub F.C k (cmpImm (x 1) cap))
    (hbc : Sub F.C (k + (cmpImm (x 1) cap).size)
      #[.bCond .CC (BitVec.ofInt 64 (4 * 2)), .system true 1#16])
    (hab : Sub F.C (k + (cmpImm (x 1) cap).size + 1 + 1) (arrBase o))
    (hst : F.C[k + (cmpImm (x 1) cap).size + 1 + 1 + (arrBase o).size]? =
      some (.str .X64 (x 2) (.RegOffset (x 16) (x 1) .UXTX 3)))
    (I1 : Inv F t1) (I2 : Inv F t2) (pc1 : t1.pc = F.pcAt k) (pc2 : t2.pc = F.pcAt k)
    (E1 : Enc F σ1 t1.mem) (E2 : Enc F σ2 t2.mem) (v1 : R t1 1 = iv.toBitVec)
    (v2 : R t2 1 = iv.toBitVec) (w1 : R t1 2 = ev1.toBitVec) (w2 : R t2 2 = ev2.toBitVec) :
    Sim prog F depth (k + (cmpImm (x 1) cap).size + 1 + 1 + (arrBase o).size + 1)
      (iv.toNat < cap) (iv.toNat < cap) (σ1.store a iv ev1) (σ2.store a iv ev2) t1 t2 := by
  have hcap := cap_lt hF ha
  obtain ⟨-, -, hc1, hin⟩ := hF.layout.arr_in a o cap ha
  rw [Sub.cons, Sub.one] at hbc
  obtain ⟨hB, hK⟩ := hbc
  obtain ⟨u1, r1, J1, pc1', m1, cc1, o1⟩ := w_cmpImm hF prog I1 pc1 hcap hcmp
  obtain ⟨u2, r2, J2, pc2', m2, cc2, o2⟩ := w_cmpImm hF prog I2 pc2 hcap hcmp
  rw [v1, UInt64.toNat_toBitVec] at cc1
  rw [v2, UInt64.toNat_toBitVec] at cc2
  obtain ⟨z1, q1, K1, qc1, n1, ps1, p1⟩ := w_bcond hF prog J1 pc1' hB rfl
    (k' := k + (cmpImm (x 1) cap).size + 1 + 1) (by omega) cc1
  obtain ⟨z2, q2, K2, qc2, n2, ps2, p2⟩ := w_bcond hF prog J2 pc2' hB rfl
    (k' := k + (cmpImm (x 1) cap).size + 1 + 1) (by omega) cc2
  by_cases hlt : iv.toNat < cap
  · simp only [hlt, decide_true, ite_true] at qc1 qc2
    obtain ⟨y1, x1, L1, yc1, l1, -, g1, h1⟩ := w_arrBase hF prog K1 qc1 hab
    obtain ⟨y2, x2, L2, yc2, l2, -, g2, h2⟩ := w_arrBase hF prog K2 qc2 hab
    have hR1 : ∀ (t u z y : Arm64.State), (∀ j, j < 31 → j ≠ 17 → R u j = R t j) →
        (∀ j, j < 31 → R z j = R u j) → (∀ j, j < 31 → j ≠ 16 → R y j = R z j) →
        ∀ j, j < 3 → R y j = R t j := by
      intro t u z y h1 h2 h3 j hj
      rw [h3 j (by omega) (by omega), h2 j (by omega), h1 j (by omega) (by omega)]
    have hin' : o + 8 * iv.toNat + 8 ≤ F.L.size := by omega
    obtain ⟨e1, f1, M1, ec1, k1, -, -⟩ := w_stre hF prog L1 yc1 hst g1
      (by rw [hR1 _ _ _ _ o1 p1 h1 1 (by omega), v1, ofNat_toNat_word]) hin'
    obtain ⟨e2, f2, M2, ec2, k2, -, -⟩ := w_stre hF prog L2 yc2 hst g2
      (by rw [hR1 _ _ _ _ o2 p2 h2 1 (by omega), v2, ofNat_toNat_word]) hin'
    refine Sim.pre (((r1.trans q1).trans x1).trans f1) (((r2.trans q2).trans x2).trans f2)
      (by nvt) ?_ ?_ (Sim.done hlt hlt M1 M2 ec1 ec2 ?_ ?_)
    · rw [k1, l1, n1, m1]; exact Keep.write_elem hF hd ha hlt _ _
    · rw [k2, l2, n2, m2]; exact Keep.write_elem hF hd ha hlt _ _
    · rw [k1, l1, n1, m1, hR1 _ _ _ _ o1 p1 h1 2 (by omega), w1]
      exact Enc.store hF E1 ha hlt ev1
    · rw [k2, l2, n2, m2, hR1 _ _ _ _ o2 p2 h2 2 (by omega), w2]
      exact Enc.store hF E2 ha hlt ev2
  · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at qc1 qc2
    obtain ⟨y1, x1, st1⟩ := w_brk hF prog K1 qc1 hK
    obtain ⟨y2, x2, st2⟩ := w_brk hF prog K2 qc2 hK
    exact Sim.stop ((r1.trans q1).trans x1) ((r2.trans q2).trans x2) hlt hlt st1 st2

end Tails

/-! ## `for` loops -/

/-- The hidden slots of a loop at `h`: `lo`, the count `n` and the iteration number `k`. -/
def LoopSlots (F : Frame) (h : Nat) (lo : Word) (n k : Nat) (m : Mem LinuxVmMeta) : Prop :=
  m.read64 (F.slot h) = lo.toBitVec ∧ m.read64 (F.slot (h + 1)) = BitVec.ofNat 64 n ∧
    m.read64 (F.slot (h + 2)) = BitVec.ofNat 64 k

theorem val_add_k (lo : Word) (k : Nat) :
    lo.toBitVec + BitVec.ofNat 64 k = (lo + k.toUInt64).toBitVec := by
  simp; rfl

theorem val_iters (lo hi : Word) :
    (if lo.toNat ≤ hi.toNat then hi.toBitVec - lo.toBitVec else 0) =
      BitVec.ofNat 64 (iters lo hi) := by
  unfold iters
  have h1 : lo.toNat < 2 ^ 64 := lo.toNat_lt_size
  have h2 : hi.toNat < 2 ^ 64 := hi.toNat_lt_size
  split
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  · apply BitVec.eq_of_toNat_eq; simp; omega

theorem val_succ (k : Nat) : BitVec.ofNat 64 k + (1#12).zeroExtend 64 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem iters_lt (lo hi : Word) : iters lo hi < 2 ^ 64 := by
  have : hi.toNat < 2 ^ 64 := hi.toNat_lt_size
  unfold iters; omega

theorem LoopSlots.keep {F : Frame} {depth : Nat} {lo : Word} {n k : Nat}
    {m m' : Mem LinuxVmMeta} (hs : LoopSlots F (F.L.hidden + 3 * depth) lo n k m)
    (hk : Keep F (depth + 1) m m') : LoopSlots F (F.L.hidden + 3 * depth) lo n k m' := by
  obtain ⟨a, b, c⟩ := hs
  exact ⟨(hk _ (by omega) (by omega)).trans a, (hk _ (by omega) (by omega)).trans b,
    (hk _ (by omega) (by omega)).trans c⟩

section Loop

variable {F : Frame} (hF : F.WF) (prog : Program)
include hF

theorem LoopSlots.write {h j : Nat} (hh : h + 2 < F.L.nslots) (hj : j < F.L.nslots)
    (hne : j < h ∨ h + 2 < j) {lo : Word} {n k : Nat} {m : Mem LinuxVmMeta}
    (hs : LoopSlots F h lo n k m) (v : BitVec 64) :
    LoopSlots F h lo n k (m.write64 (F.slot j) v) := by
  obtain ⟨a, b, c⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [read64_write64_apart m (slot_apart hF hj (by omega) (by omega)) v, a]
  · rw [read64_write64_apart m (slot_apart hF hj (by omega) (by omega)) v, b]
  · rw [read64_write64_apart m (slot_apart hF hj (by omega) (by omega)) v, c]

theorem loop_init {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k) {h : Nat}
    (hh : h + 2 < F.L.nslots) (hsub : Sub F.C k (loopInit h)) {lo hi : Word}
    (h1 : R s 1 = lo.toBitVec) (h2 : R s 2 = hi.toBitVec) :
    ∃ s', Run prog s s' ([.pc (F.pcAt k)] ++ [.pc (F.pcAt (k + 1))] ++
      [.pc (F.pcAt (k + 1 + 1)), .memWrite (F.slot h) 8] ++
      [.pc (F.pcAt (k + 1 + 1 + 1)), .memWrite (F.slot (h + 1)) 8] ++
      [.pc (F.pcAt (k + 1 + 1 + 1 + 1)), .memWrite (F.slot (h + 2)) 8]) ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + 1 + 1 + 1 + 1 + 1) ∧
      s'.mem = ((s.mem.write64 (F.slot h) lo.toBitVec).write64 (F.slot (h + 1))
        (BitVec.ofNat 64 (iters lo hi))).write64 (F.slot (h + 2)) 0 := by
  rw [loopInit, Sub.cons, Sub.cons, Sub.cons, Sub.cons, Sub.one] at hsub
  obtain ⟨c1, c2, c3, c4, c5⟩ := hsub
  obtain ⟨s1, r1, I1, p1, m1, cs1, -, o1⟩ :=
    w_subs hF prog hI hpc c1 (Or.inr ⟨2, rfl, by omega, by omega⟩)
  obtain ⟨s2, r2, I2, p2, m2, -, v2, o2⟩ :=
    w_alu hF prog I1 p1 c2 (Alu.csel _ _ _ _) rfl (by omega) (by omega)
  obtain ⟨s3, r3, I3, p3, m3, -, o3⟩ := w_str hF prog I2 p2 c3 (by omega)
  obtain ⟨s4, r4, I4, p4, m4, -, o4⟩ := w_str hF prog I3 p3 c4 (by omega)
  obtain ⟨s5, r5, I5, p5, m5, -, -⟩ := w_str hF prog I4 p4 c5 (by omega)
  refine ⟨s5, (((r1.trans r2).trans r3).trans r4).trans r5, I5, p5, ?_⟩
  have hx21 : ¬ (x 2 = x 1) := by decide
  have e1 : R s2 1 = lo.toBitVec := by
    rw [o2 1 (by omega) (by omega), o1 1 (by omega)]; simp only [hx21, ite_false, h1]
  have e2 : R s2 2 = BitVec.ofNat 64 (iters lo hi) := by
    rw [v2, cs1, readReg64_xzr]
    simp only [readReg64_x]
    rw [o1 2 (by omega)]
    simp only [ite_true, readReg64_x, h1, h2, UInt64.toNat_toBitVec, decide_eq_true_eq]
    exact val_iters lo hi
  rw [m5, m4, m3, m2, m1, readReg64_xzr, readReg64_x, readReg64_x, o3 2 (by omega), e1, e2]

theorem loop_check {s : Arm64.State} (hI : Inv F s) {T : Nat} (hpc : s.pc = F.pcAt T)
    {h si nb : Nat} (hh : h + 2 < F.L.nslots) (hsub : Sub F.C T (loopTop h si nb)) {lo : Word}
    {n k : Nat} (hn : n < 2 ^ 64) (hk : k ≤ n) (hs : LoopSlots F h lo n k s.mem) :
    ∃ s', Run prog s s' ([.pc (F.pcAt T), .memRead (F.slot (h + 2)) 8] ++
      [.pc (F.pcAt (T + 1)), .memRead (F.slot (h + 1)) 8] ++ [.pc (F.pcAt (T + 1 + 1))] ++
      [.pc (F.pcAt (T + 1 + 1 + 1)), .branch (decide (n ≤ k))]) ∧ Inv F s' ∧
      s'.pc = (if n ≤ k then F.pcAt (T + 7 + nb + 4) else F.pcAt (T + 4)) ∧ s'.mem = s.mem ∧
      R s' 1 = BitVec.ofNat 64 k := by
  rw [loopTop, Sub.cons, Sub.cons, Sub.cons, Sub.cons, Sub.cons, Sub.cons, Sub.one] at hsub
  obtain ⟨c1, c2, c3, c4, -⟩ := hsub
  obtain ⟨s1, r1, I1, p1, m1, -, v1, o1⟩ := w_ldr hF prog hI hpc c1 (by omega) (by omega) (by omega)
  obtain ⟨s2, r2, I2, p2, m2, -, v2, o2⟩ := w_ldr hF prog I1 p1 c2 (by omega) (by omega) (by omega)
  obtain ⟨s3, r3, I3, p3, m3, cs3, -, o3⟩ := w_subs hF prog I2 p2 c3 (Or.inl rfl)
  have e1 : R s2 1 = BitVec.ofNat 64 k := by rw [o2 1 (by omega) (by omega), v1, hs.2.2]
  have e2 : R s2 2 = BitVec.ofNat 64 n := by rw [v2, m1, hs.2.1]
  have hc : ConditionHolds .CS s3.pstate = decide (n ≤ k) := by
    rw [cs3, readReg64_x, readReg64_x, e1, e2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  obtain ⟨s4, r4, I4, p4, m4, -, o4⟩ := w_bcond hF prog I3 p3 c4 rfl
    (k' := T + 7 + nb + 4) (by omega) hc
  refine ⟨s4, ((r1.trans r2).trans r3).trans r4, I4, ?_, by rw [m4, m3, m2, m1], ?_⟩
  · rw [p4]; simp only [decide_eq_true_eq]
  · rw [o4 1 (by omega), o3 1 (by omega), ite_eq_right_of_eq_false _ _ (by simp [x]), e1]

theorem loop_set {s : Arm64.State} (hI : Inv F s) {T : Nat} (hpc : s.pc = F.pcAt (T + 4))
    {h si nb : Nat} (hh : h + 2 < F.L.nslots) (hsi : si < F.L.nslots)
    (hsub : Sub F.C T (loopTop h si nb)) {lo : Word} {n k : Nat} (hs : LoopSlots F h lo n k s.mem)
    (h1 : R s 1 = BitVec.ofNat 64 k) :
    ∃ s', Run prog s s' ([.pc (F.pcAt (T + 4)), .memRead (F.slot h) 8] ++
      [.pc (F.pcAt (T + 4 + 1))] ++ [.pc (F.pcAt (T + 4 + 1 + 1)), .memWrite (F.slot si) 8]) ∧
      Inv F s' ∧ s'.pc = F.pcAt (T + 7) ∧
      s'.mem = s.mem.write64 (F.slot si) (lo + k.toUInt64).toBitVec := by
  rw [loopTop, Sub.cons, Sub.cons, Sub.cons, Sub.cons, Sub.cons, Sub.cons, Sub.one] at hsub
  obtain ⟨-, -, -, -, c5, c6, c7⟩ := hsub
  obtain ⟨s1, r1, I1, p1, m1, -, v1, o1⟩ := w_ldr hF prog hI hpc c5 (by omega) (by omega) (by omega)
  obtain ⟨s2, r2, I2, p2, m2, -, v2, o2⟩ :=
    w_alu hF prog I1 p1 c6 (Alu.add _ _ _) rfl (by omega) (by omega)
  obtain ⟨s3, r3, I3, p3, m3, -, -⟩ := w_str hF prog I2 p2 c7 hsi
  refine ⟨s3, (r1.trans r2).trans r3, I3, p3, ?_⟩
  rw [m3, m2, m1, readReg64_x, v2, readReg64_x, readReg64_x, v1, o1 1 (by omega) (by omega), h1,
    hs.1, val_add_k]

theorem loop_next {s : Arm64.State} (hI : Inv F s) {N T : Nat} (hpc : s.pc = F.pcAt N)
    {h nb : Nat} (hN : N = T + 7 + nb) (hh : h + 2 < F.L.nslots) (hsub : Sub F.C N (loopNext h nb))
    {k : Nat} (hk : s.mem.read64 (F.slot (h + 2)) = BitVec.ofNat 64 k) :
    ∃ s', Run prog s s' ([.pc (F.pcAt N), .memRead (F.slot (h + 2)) 8] ++
      [.pc (F.pcAt (N + 1))] ++ [.pc (F.pcAt (N + 1 + 1)), .memWrite (F.slot (h + 2)) 8] ++
      [.pc (F.pcAt (N + 1 + 1 + 1))]) ∧ Inv F s' ∧ s'.pc = F.pcAt T ∧
      s'.mem = s.mem.write64 (F.slot (h + 2)) (BitVec.ofNat 64 (k + 1)) := by
  rw [loopNext, Sub.cons, Sub.cons, Sub.cons, Sub.one] at hsub
  obtain ⟨c1, c2, c3, c4⟩ := hsub
  obtain ⟨s1, r1, I1, p1, m1, -, v1, o1⟩ := w_ldr hF prog hI hpc c1 (by omega) (by omega) (by omega)
  obtain ⟨s2, r2, I2, p2, m2, -, v2, o2⟩ :=
    w_alu hF prog I1 p1 c2 (Alu.addImm _ _ _ _) rfl (by omega) (by omega)
  obtain ⟨s3, r3, I3, p3, m3, -, -⟩ := w_str hF prog I2 p2 c3 (by omega)
  obtain ⟨s4, r4, I4, p4, m4, -, -⟩ := w_b hF prog I3 p3 c4 rfl (k' := T) (by omega)
  refine ⟨s4, ((r1.trans r2).trans r3).trans r4, I4, p4, ?_⟩
  rw [m4, m3, m2, m1, readReg64_x, v2, readReg64_x, v1, hk]
  simp only [Bool.false_eq_true, ite_false, val_succ]

/-- The iterations of a `for` loop from the top of its loop, `m` iterations left of `n`. -/
theorem loop_iter {i : Var} {body : Stmt} {depth T si : Nat} {cb : Array Instr} {lo : Word}
    {n : Nat} (hsi : F.L.slots[i]? = some si) (hd : F.L.hidden + 3 * (depth + 1) ≤ F.L.nslots)
    (htop : Sub F.C T (loopTop (F.L.hidden + 3 * depth) si cb.size))
    (hnext : Sub F.C (T + 7 + cb.size) (loopNext (F.L.hidden + 3 * depth) cb.size))
    (hbody : SimS prog F body (depth + 1) (T + 7) cb) (hn : n < 2 ^ 64) :
    ∀ m k (t1 t2 : Arm64.State) (σ1 σ2 : CT.State), k + m = n → Inv F t1 → Inv F t2 →
      t1.pc = F.pcAt T → t2.pc = F.pcAt T → Enc F σ1 t1.mem → Enc F σ2 t2.mem →
      LoopSlots F (F.L.hidden + 3 * depth) lo n k t1.mem →
      LoopSlots F (F.L.hidden + 3 * depth) lo n k t2.mem →
      (execLoop (exec .std body) i lo m k σ1).2 = (execLoop (exec .std body) i lo m k σ2).2 →
      Sim prog F depth (T + 7 + cb.size + 4) (loopAll (Fits F.L body) (run body) i lo m k σ1)
        (loopAll (Fits F.L body) (run body) i lo m k σ2)
        (runLoop (run body) i lo m k σ1) (runLoop (run body) i lo m k σ2) t1 t2 := by
  have hh : F.L.hidden + 3 * depth + 2 < F.L.nslots := by omega
  have hd0 : F.L.hidden + 3 * depth ≤ F.L.nslots := by omega
  have hsin := slot_lt_n hF hsi
  have hsih := hF.layout.slot_lt i si hsi
  intro m
  induction m with
  | zero =>
    intro k t1 t2 σ1 σ2 hkm I1 I2 pc1 pc2 E1 E2 S1 S2 _
    obtain ⟨u1, r1, J1, qc1, m1, -⟩ := loop_check hF prog I1 pc1 hh htop hn (by omega) S1
    obtain ⟨u2, r2, J2, qc2, m2, -⟩ := loop_check hF prog I2 pc2 hh htop hn (by omega) S2
    have hnk : n ≤ k := by omega
    simp only [hnk, ite_true] at qc1 qc2
    exact Sim.pre r1 r2 (by nvt) (Keep.of_eq m1) (Keep.of_eq m2)
      (Sim.done trivial trivial J1 J2 qc1 qc2 (m1 ▸ E1) (m2 ▸ E2))
  | succ m ih =>
    intro k t1 t2 σ1 σ2 hkm I1 I2 pc1 pc2 E1 E2 S1 S2 hobs
    obtain ⟨hob, hrest⟩ := execLoop_obs_succ hobs
    have hnk : ¬ n ≤ k := by omega
    obtain ⟨u1, r1, J1, qc1, m1, R1⟩ := loop_check hF prog I1 pc1 hh htop hn (by omega) S1
    obtain ⟨u2, r2, J2, qc2, m2, R2⟩ := loop_check hF prog I2 pc2 hh htop hn (by omega) S2
    simp only [hnk, ite_false] at qc1 qc2
    obtain ⟨v1, q1, K1, vc1, n1⟩ := loop_set hF prog J1 qc1 hh hsin htop (m1 ▸ S1) R1
    obtain ⟨v2, q2, K2, vc2, n2⟩ := loop_set hF prog J2 qc2 hh hsin htop (m2 ▸ S2) R2
    have EV1 : Enc F (σ1.set i (lo + k.toUInt64)) v1.mem := by
      rw [n1, m1]; exact Enc.set hF E1 hsi _
    have EV2 : Enc F (σ2.set i (lo + k.toUInt64)) v2.mem := by
      rw [n2, m2]; exact Enc.set hF E2 hsi _
    have SV1 : LoopSlots F (F.L.hidden + 3 * depth) lo n k v1.mem := by
      rw [n1, m1]; exact S1.write hF hh hsin (Or.inl (by omega)) _
    have SV2 : LoopSlots F (F.L.hidden + 3 * depth) lo n k v2.mem := by
      rw [n2, m2]; exact S2.write hF hh hsin (Or.inl (by omega)) _
    refine Sim.pre (r1.trans q1) (r2.trans q2) (by nvt)
      (by rw [n1, m1]; exact Keep.write_slot hF hd0 hsin (Or.inl hsih) _ _)
      (by rw [n2, m2]; exact Keep.write_slot hF hd0 hsin (Or.inl hsih) _ _) ?_
    refine Sim.seq (Nat.le_succ depth) (hbody v1 v2 _ _ K1 K2 vc1 vc2 EV1 EV2 hob) ?_
    intro w1 w2 W1 W2 wp1 wp2 WE1 WE2 WK1 WK2
    have SW1 := SV1.keep WK1
    have SW2 := SV2.keep WK2
    obtain ⟨y1, x1, L1, yc1, l1⟩ := loop_next hF prog W1 wp1 rfl hh hnext SW1.2.2
    obtain ⟨y2, x2, L2, yc2, l2⟩ := loop_next hF prog W2 wp2 rfl hh hnext SW2.2.2
    have SY : ∀ (w : Mem LinuxVmMeta), LoopSlots F (F.L.hidden + 3 * depth) lo n k w →
        LoopSlots F (F.L.hidden + 3 * depth) lo n (k + 1)
          (w.write64 (F.slot (F.L.hidden + 3 * depth + 2)) (BitVec.ofNat 64 (k + 1))) := by
      intro w hw
      obtain ⟨a, b, -⟩ := hw
      refine ⟨?_, ?_, read64_write64_same _ _ _⟩
      · rw [read64_write64_apart w (slot_apart hF hh (by omega) (by omega)), a]
      · rw [read64_write64_apart w (slot_apart hF hh (by omega) (by omega)), b]
    refine Sim.pre x1 x2 (by nvt)
      (by rw [l1]; exact Keep.write_slot hF hd0 hh (Or.inr (by omega)) _ _)
      (by rw [l2]; exact Keep.write_slot hF hd0 hh (Or.inr (by omega)) _ _)
      (ih (k + 1) y1 y2 _ _ (by omega) L1 L2 yc1 yc2
        (by rw [l1]; exact Enc.hidden hF WE1 (by omega) hh _)
        (by rw [l2]; exact Enc.hidden hF WE2 (by omega) hh _)
        (by rw [l1]; exact SY _ SW1) (by rw [l2]; exact SY _ SW2) hrest)

end Loop

/-! ## `while` loops -/

section Whl

variable {F : Frame} (hF : F.WF) (prog : Program)
include hF

theorem whl_init {s : Arm64.State} (hI : Inv F s) {k : Nat} (hpc : s.pc = F.pcAt k) {h fuel : Nat}
    (hh : h < F.L.nslots) (hsub : Sub F.C k (whlInit h fuel)) :
    ∃ s', Run prog s s' (pcs F k (movImm (x 1) fuel).size ++
      [.pc (F.pcAt (k + (movImm (x 1) fuel).size)), .memWrite (F.slot h) 8]) ∧ Inv F s' ∧
      s'.pc = F.pcAt (k + (movImm (x 1) fuel).size + 1) ∧
      s'.mem = s.mem.write64 (F.slot h) (BitVec.ofNat 64 fuel) := by
  unfold whlInit at hsub
  obtain ⟨s1, r1, I1, p1, m1, -, v1, -⟩ := w_movImm hF prog hI hpc (by omega) (by omega) hsub.push_l
  obtain ⟨s2, r2, I2, p2, m2, -, -⟩ := w_str hF prog I1 p1 hsub.push_r hh
  exact ⟨s2, r1.trans r2, I2, p2, by rw [m2, m1, readReg64_x, v1]⟩

theorem whl_check {s : Arm64.State} (hI : Inv F s) {T : Nat} (hpc : s.pc = F.pcAt T)
    {h nc nb : Nat} (hh : h < F.L.nslots) (hsub : Sub F.C T (whlTop h nc nb)) {f : Nat}
    (hf : f < 2 ^ 64) (hs : s.mem.read64 (F.slot h) = BitVec.ofNat 64 f) :
    ∃ s', Run prog s s' ([.pc (F.pcAt T), .memRead (F.slot h) 8] ++
      [.pc (F.pcAt (T + 1)), .branch (decide (f = 0))]) ∧ Inv F s' ∧
      s'.pc = (if f = 0 then F.pcAt (T + 4 + nc + 1 + nb + 1) else F.pcAt (T + 1 + 1)) ∧
      s'.mem = s.mem ∧ R s' 1 = BitVec.ofNat 64 f := by
  rw [whlTop, Sub.cons, Sub.cons, Sub.cons, Sub.one] at hsub
  obtain ⟨c1, c2, -, -⟩ := hsub
  obtain ⟨s1, r1, I1, p1, m1, -, v1, -⟩ := w_ldr hF prog hI hpc c1 hh (by omega) (by omega)
  have hz : (s1.readReg64 (x 1) == 0#64) = decide (f = 0) := by
    rw [readReg64_x, v1, hs]
    by_cases h0 : f = 0
    · simp [h0]
    · have : BitVec.ofNat 64 f ≠ 0#64 := by
        intro he; have := congrArg BitVec.toNat he; simp [Nat.mod_eq_of_lt hf] at this; omega
      simp [h0, this]
  obtain ⟨s2, r2, I2, p2, m2, -, o2⟩ := w_cbz hF prog I1 p1 c2 rfl
    (k' := T + 4 + nc + 1 + nb + 1) (by omega) hz
  refine ⟨s2, r1.trans r2, I2, by rw [p2]; simp only [decide_eq_true_eq], by rw [m2, m1], ?_⟩
  rw [o2 1 (by omega), v1, hs]

theorem whl_dec {s : Arm64.State} (hI : Inv F s) {T : Nat} (hpc : s.pc = F.pcAt (T + 1 + 1))
    {h nc nb : Nat} (hh : h < F.L.nslots) (hsub : Sub F.C T (whlTop h nc nb)) {f : Nat}
    (h1 : R s 1 = BitVec.ofNat 64 (f + 1)) :
    ∃ s', Run prog s s' ([.pc (F.pcAt (T + 1 + 1))] ++
      [.pc (F.pcAt (T + 1 + 1 + 1)), .memWrite (F.slot h) 8]) ∧ Inv F s' ∧
      s'.pc = F.pcAt (T + 4) ∧ s'.mem = s.mem.write64 (F.slot h) (BitVec.ofNat 64 f) := by
  rw [whlTop, Sub.cons, Sub.cons, Sub.cons, Sub.one] at hsub
  obtain ⟨-, -, c3, c4⟩ := hsub
  obtain ⟨s1, r1, I1, p1, m1, -, v1, -⟩ :=
    w_alu hF prog hI hpc c3 (Alu.subImm _ _ _) rfl (by omega) (by omega)
  obtain ⟨s2, r2, I2, p2, m2, -, -⟩ := w_str hF prog I1 p1 c4 hh
  refine ⟨s2, r1.trans r2, I2, p2, ?_⟩
  rw [m2, m1, readReg64_x, v1, readReg64_x, h1]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

end Whl

end A64.Proof
