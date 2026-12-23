import X64.Leak.Loop
import X64.Proof.Main
import CT.Check

/-!
# The emitted function leaks what the IR trace records (PLAN 13.8)

`simS_all`: the code `compileS` gives any statement does what `SimS` says, two runs at a time,
by induction on the statement.

`emit_trace`: the code `compile F.L s` returned, at address `a` of an environment `env`, run
from two states at `a` whose blocks hold IR states `σ1`, `σ2` with equal IR traces under
`LeakModel.std`. Both states have `rdi` at the block, `rsp = sp` and the return address `ret`
at `sp`. Then whatever unspecified values the two runs take, they stop after the same number of
steps with the same events. Either both return to `ret` (the stores fit, and each block holds
the IR state after the run) or both stop at `ud2` (a store does not fit). The caller provides
that the 56 bytes from `sp - 48` are outside the block and that `env` has no instruction at
`ret`. The other registers and the rest of memory may differ between the two states.

The prologue pushes the callee-saved registers the body names, and its events are the pushes'
addresses. The epilogue copies `rsp` to `rax` and loads the registers back from `[rax*1 + 8 k]`.
A load with an index register is not a plain load, so the reload rule does not apply to these
loads, nor to the body's loads of slots and array words, and their events are addresses too.

`emit_trace_stopped` says the same of any two runs that stop. `emit_ct` says it of a program
with a `ConstantTime .std` theorem, for two IR states that agree on what its policy makes
public.
-/

namespace X64.Leak

open X86 CT
open X64.Proof (Frame Fits not_clob_rsp not_clob_rdi lenL lenL_cons lenL_nil lenL_append
  ofNat_add_assoc compile_ok savedRegs_len savedRegs_ne inBlock_off
  slot_lt_nslots addr_eq)

variable {F : Frame} {env : Env}

theorem simS_all (hF : F.WF) : ∀ st : Stmt, Correct F env st
  | .skip => simS_skip
  | .assign _ _ => simS_assign hF
  | .declassify _ _ => simS_declassify hF
  | .load _ _ _ => simS_load hF
  | .store _ _ _ => simS_store hF
  | .seq s t => simS_seq (simS_all hF s) (simS_all hF t)
  | .ite _ s t => simS_ite (simS_all hF s) (simS_all hF t)
  | .loop _ _ _ b => simS_loop hF (simS_all hF b)
  | .whl _ _ b => simS_whl hF (simS_all hF b)

/-- `Enc` reads the block only. -/
theorem Enc.congr (hF : F.WF) {σ : CT.State} {m m' : Mem} (hE : Enc F σ m)
    (h : ∀ c, F.InBlock c → m' c = m c) : Enc F σ m' := by
  have hs : F.L.size ≤ 2 ^ 64 := by have := hF.block_nowrap; omega
  obtain ⟨hv, ha⟩ := hE
  refine ⟨fun v k hk => ?_, fun a o c hoc => ?_⟩
  · have hkn := slot_lt_nslots hF hk
    have := hF.layout.size_ge
    rw [← hv v k hk]
    apply rd_congr
    intro i hi
    apply h
    unfold Frame.slot
    rw [ofNat_add_assoc]
    exact inBlock_off (by omega) hs
  · obtain ⟨hsz, hr⟩ := ha a o c hoc
    have := hF.layout.arr_in a o c hoc
    refine ⟨hsz, fun j hj => ?_⟩
    rw [← hr j hj]
    apply rd_congr
    intro i hi
    apply h
    unfold Frame.elem
    rw [ofNat_add_assoc]
    exact inBlock_off (by omega) hs

/-- No step where the environment has no instruction. -/
theorem stopped_none {s : MState} (h : env.code s.rip = none) : Stopped env s := by
  intro u
  simp [Isa.Core.step, h]

/-! ## The prologue and the epilogue

The addresses of the stack: the pushes write the `8 * n` bytes below `sp`, with `n ≤ 6`, and the
caller provides that the 56 bytes from `sp - 48` are outside the block. -/

theorem stk_sub (sp : W) (j : Nat) :
    sp - BitVec.ofNat 64 (8 * j) - 8 = sp - BitVec.ofNat 64 (8 * (j + 1)) := by bv_omega

theorem stk_out {sp c : W} {j n : Nat} (hj : j + (n + 1) ≤ 6)
    (h : 8 * (n + 1) ≤ (c - (sp - BitVec.ofNat 64 (8 * (j + (n + 1))))).toNat) :
    8 ≤ (c - (sp - BitVec.ofNat 64 (8 * j) - 8)).toNat := by bv_omega

theorem stk_blk {sp c : W} {n : Nat} (hn : n ≤ 6) (h : 56 ≤ (c - (sp - 48)).toNat) :
    8 * n ≤ (c - (sp - BitVec.ofNat 64 (8 * (0 + n)))).toNat := by bv_omega

theorem stk_byte {sp x : W} {i : Nat} (hi : i < 8) (h : (x - (sp - 48)).toNat + 8 ≤ 56) :
    (x + BitVec.ofNat 64 i - (sp - 48)).toNat < 56 := by bv_omega

theorem stk_top (sp : W) : (sp - (sp - 48)).toNat + 8 ≤ 56 := by bv_omega

theorem stk_ret (sp : W) {n i : Nat} (hn : n ≤ 6) (hi : i < 8) :
    8 * n ≤ (sp + BitVec.ofNat 64 i - (sp - BitVec.ofNat 64 (8 * (0 + n)))).toNat := by bv_omega

/-- The pushes, from `rsp = sp - 8 j`: the events are the pushes' addresses, and memory outside
the `8 * rs.length` bytes below `sp - 8 j` is kept. -/
theorem run_pushes (sp : W) (rs : List GPR) : ∀ (ls : List Nat) (j : Nat) (a : W)
    {rest : List Instr}, ls.length = rs.length → j + rs.length ≤ 6 →
    CodeAt env a (List.zipWith (fun r l => (⟨.push .q (.reg r), l⟩ : Instr)) rs ls ++ rest) →
    ∃ evs, ∀ s : MState, s.rip = a → R s .rsp = sp - BitVec.ofNat 64 (8 * j) →
      Run1 env s evs fun t =>
        t.rip = a + BitVec.ofNat 64 (lenL (List.zipWith
          (fun r l => (⟨.push .q (.reg r), l⟩ : Instr)) rs ls)) ∧
        R t .rsp = sp - BitVec.ofNat 64 (8 * (j + rs.length)) ∧
        (∀ r, r ≠ .rsp → R t r = R s r) ∧
        (∀ c, 8 * rs.length ≤ (c - (sp - BitVec.ofNat 64 (8 * (j + rs.length)))).toNat →
          t.mem c = s.mem c) := by
  induction rs with
  | nil =>
    intro ls j a rest _ _ _
    refine ⟨[], fun s hpc hsp => Run1.nil ⟨by rw [hpc]; simp, by simpa using hsp,
      fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | cons r rs ih =>
    intro ls j a rest hlen hj hc
    obtain _ | ⟨l, ls⟩ := ls
    · simp at hlen
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zipWith_cons_cons, List.cons_append] at hc
    simp only [List.length_cons] at hj
    obtain ⟨evs, h⟩ := ih ls (j + 1) (a + BitVec.ofNat 64 l) hlen (by omega) hc.tail
    refine ⟨⟨a, sp - BitVec.ofNat 64 (8 * j) - 8, 8, true, []⟩ :: evs, fun s hpc hsp => ?_⟩
    refine Run1.cons (Step1.ev (r_push hc hpc) (by rw [hsp])) fun s' ⟨p1, g1, m1⟩ => ?_
    have hsp' : R s' .rsp = sp - BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [g1, if_pos rfl, hsp, stk_sub]
    have ej : j + 1 + rs.length = j + (rs.length + 1) := by omega
    refine (h s' p1 hsp').mono fun t ⟨pt, rt, kt, ot⟩ => ⟨?_, ?_, ?_, ?_⟩
    · rw [pt]; addr
    · rw [rt, List.length_cons, ej]
    · intro x hx
      rw [kt x hx, g1, if_neg hx]
    · intro c hc'
      simp only [List.length_cons] at hc'
      rw [ot c (by rw [ej]; omega), m1, hsp]
      exact wr_out _ _ _ _ (stk_out hj hc')

/-- The loads of the saved registers from `[rax*1 + 8 k]`, with `rax = rsp = sp - 8 n`, then
`rsp += 8 n`: the events are the loads' addresses. -/
theorem run_restore (sp : W) (n : Nat) (rs : List GPR) : ∀ (ls : List Nat) (k : Nat) (a : W)
    {rest : List Instr}, (∀ r ∈ rs, r ≠ .rsp ∧ r ≠ .rax) →
    ls.length = (restoreOps n k rs).length →
    CodeAt env a (List.zipWith Instr.mk (restoreOps n k rs) ls ++ rest) →
    ∃ evs, ∀ s : MState, s.rip = a → R s .rax = sp - BitVec.ofNat 64 (8 * n) →
      R s .rsp = sp - BitVec.ofNat 64 (8 * n) →
      Run1 env s evs fun t =>
        t.rip = a + BitVec.ofNat 64 (lenL (List.zipWith Instr.mk (restoreOps n k rs) ls)) ∧
        R t .rsp = sp ∧ t.mem = s.mem := by
  induction rs with
  | nil =>
    intro ls k a rest _ hlen hc
    obtain _ | ⟨l, _ | ⟨l', ls⟩⟩ := ls
    · simp [restoreOps] at hlen
    · simp only [restoreOps, reg, List.zipWith_cons_cons, List.zipWith_nil_right,
        List.cons_append, List.nil_append] at hc ⊢
      refine ⟨[ev0 a], fun s hpc _ hsp => Run1.cons (r_addI hc hpc) fun t ⟨pt, gt, mt⟩ =>
        Run1.nil ⟨by rw [pt]; simp, ?_, mt⟩⟩
      rw [gt, if_pos rfl, hsp, BitVec.sub_add_cancel]
    · simp [restoreOps] at hlen
  | cons r rs ih =>
    intro ls k a rest hrs hlen hc
    obtain _ | ⟨l, ls⟩ := ls
    · simp [restoreOps] at hlen
    simp only [restoreOps, List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [restoreOps, reg, List.zipWith_cons_cons, List.cons_append] at hc ⊢
    obtain ⟨hr1, hr2⟩ := hrs r List.mem_cons_self
    obtain ⟨evs, h⟩ := ih ls (k + 1) (a + BitVec.ofNat 64 l)
      (fun r' h' => hrs r' (List.mem_cons_of_mem _ h')) hlen hc.tail
    refine ⟨⟨a, sp - BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 (8 * k), 8, false, []⟩ :: evs,
      fun s hpc hax hsp => ?_⟩
    refine Run1.cons (Step1.ev (r_loadSaved hc hpc) (by rw [hax])) fun s' ⟨p1, g1, m1⟩ => ?_
    refine (h s' p1 (by rw [g1, if_neg (Ne.symm hr2), hax])
      (by rw [g1, if_neg (Ne.symm hr1), hsp])).mono fun t ⟨pt, rt, mt⟩ => ⟨?_, rt, by rw [mt, m1]⟩
    rw [pt]; addr

/-- The epilogue, from `rsp = sp - 8 n` after `n` pushes: the events are addresses, and it ends
with `rsp = sp`. -/
theorem run_epilogue (sp : W) (rs : List GPR) (ls : List Nat) (a : W) {rest : List Instr}
    (hrs : ∀ r ∈ rs, r ≠ .rsp ∧ r ≠ .rax) (hlen : ls.length = (epilogue rs).length)
    (hc : CodeAt env a (List.zipWith Instr.mk (epilogue rs) ls ++ rest)) :
    ∃ evs, ∀ s : MState, s.rip = a → R s .rsp = sp - BitVec.ofNat 64 (8 * rs.length) →
      Run1 env s evs fun t =>
        t.rip = a + BitVec.ofNat 64 (lenL (List.zipWith Instr.mk (epilogue rs) ls)) ∧
        R t .rsp = sp ∧ t.mem = s.mem := by
  cases rs with
  | nil =>
    exact ⟨[], fun s hpc hsp => Run1.nil ⟨by rw [hpc]; simp [epilogue], by simpa using hsp, rfl⟩⟩
  | cons r rs =>
    obtain _ | ⟨l, ls⟩ := ls
    · simp [epilogue] at hlen
    simp only [epilogue, List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [epilogue, reg, List.length_cons, List.zipWith_cons_cons, List.cons_append] at hc ⊢
    obtain ⟨evs, h⟩ := run_restore sp (rs.length + 1) (r :: rs).reverse ls 0
      (a + BitVec.ofNat 64 l) (fun r' h' => hrs r' (List.mem_reverse.1 h')) hlen hc.tail
    refine ⟨ev0 a :: evs, fun s hpc hsp => Run1.cons (r_movRR hc hpc) fun s' ⟨p1, g1, m1, _⟩ => ?_⟩
    have hax : R s' .rax = sp - BitVec.ofNat 64 (8 * (rs.length + 1)) := by
      rw [g1, if_pos rfl, hsp]
    have hsp' : R s' .rsp = sp - BitVec.ofNat 64 (8 * (rs.length + 1)) := by
      rw [g1, if_neg (by decide), hsp]
    exact (h s' p1 hax hsp').mono fun t ⟨pt, rt, mt⟩ => ⟨by rw [pt]; addr, rt, by rw [mt, m1]⟩

/-! ## The function -/

/-- What `emit_trace` says of the two runs when they stop. -/
def Ends (F : Frame) (env : Env) (s : Stmt) (σ1 σ2 : CT.State) (ret : W) (t1 t2 : MState) :
    Prop :=
  Stopped env t1 ∧ Stopped env t2 ∧
    ((Fits F.L s σ1 ∧ Fits F.L s σ2 ∧ t1.rip = ret ∧ t2.rip = ret ∧
        Enc F (CT.run s σ1) t1.mem ∧ Enc F (CT.run s σ2) t2.mem) ∨
      (¬ Fits F.L s σ1 ∧ ¬ Fits F.L s σ2))

theorem emit_trace (hF : F.WF) {s : Stmt} {code : Array Instr}
    (hc : compile F.L s = .ok code) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {a : W} (hcode : CodeAt env a code.toList) {sp ret : W} (hret : env.code ret = none)
    (hstack : ∀ c, (c - (sp - 48)).toNat < 56 → ¬ F.InBlock c)
    {σ1 σ2 : CT.State} (hobs : (exec .std s σ1).2 = (exec .std s σ2).2)
    {s1 s2 : MState} (hpc1 : s1.rip = a) (hpc2 : s2.rip = a)
    (hdi1 : R s1 .rdi = F.bb) (hdi2 : R s2 .rdi = F.bb)
    (hsp1 : R s1 .rsp = sp) (hsp2 : R s2 .rsp = sp)
    (hra1 : rd s1.mem sp = ret) (hra2 : rd s2.mem sp = ret)
    (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem) :
    Both env s1 s2 (Ends F env s σ1 σ2 ret) := by
  obtain ⟨body, lp, le, lr, hb, hlp, hle, hcl⟩ := compile_ok hc
  have hn6 := savedRegs_len body
  rw [hcl] at hcode
  simp only [List.append_assoc] at hcode
  have hstk : ∀ c, F.InBlock c →
      8 * (savedRegs body).length ≤
        (c - (sp - BitVec.ofNat 64 (8 * (0 + (savedRegs body).length)))).toNat :=
    fun c hc' => stk_blk hn6 (Nat.le_of_not_lt fun h' => hstack c h' hc')
  -- the prologue
  obtain ⟨evp, hpro⟩ := run_pushes sp (savedRegs body) lp 0 a hlp (by omega) hcode
  have hc2 := CodeAt.right hcode
  have hc3 := CodeAt.right (CodeAt.right hcode)
  -- the epilogue
  obtain ⟨eve, hepi⟩ := run_epilogue sp (savedRegs body) le _
    (fun r h => ⟨(savedRegs_ne h).1, (savedRegs_ne h).2.2⟩) hle hc3
  have hc4 := CodeAt.right hc3
  -- what each run does after the body
  have epi : ∀ (s0 t v : MState), rd s0.mem sp = ret →
      R t .rsp = sp - BitVec.ofNat 64 (8 * (0 + (savedRegs body).length)) →
      (∀ c, 8 * (savedRegs body).length ≤
        (c - (sp - BitVec.ofNat 64 (8 * (0 + (savedRegs body).length)))).toNat →
          t.mem c = s0.mem c) →
      Outside F t.mem v.mem → v.rip = a + BitVec.ofNat 64 (lenL (List.zipWith
          (fun r l => (⟨.push .q (.reg r), l⟩ : Instr)) (savedRegs body) lp)) +
        BitVec.ofNat 64 (lenL body.toList) → RegsKeep 0 t v →
      Run1 env v (eve ++ [⟨a + BitVec.ofNat 64 (lenL (List.zipWith
          (fun r l => (⟨.push .q (.reg r), l⟩ : Instr)) (savedRegs body) lp)) +
        BitVec.ofNat 64 (lenL body.toList) + BitVec.ofNat 64 (lenL (List.zipWith Instr.mk
          (epilogue (savedRegs body)) le)), sp, 8, false, []⟩])
        fun w => w.rip = ret ∧ w.mem = v.mem := by
    intro s0 t v hra0 rt ot ov pv kv
    have hsv : R v .rsp = sp - BitVec.ofNat 64 (8 * (savedRegs body).length) := by
      rw [kv _ not_clob_rsp, rt, Nat.zero_add]
    refine Run1.append (hepi v pv hsv) fun w ⟨pw, hsw, mw⟩ => ?_
    refine Run1.cons (Step1.ev (r_ret hc4 pw) (by rw [hsw])) fun x ⟨px, _, mx⟩ =>
      Run1.nil ⟨?_, by rw [mx, mw]⟩
    -- the return address is outside the block and above the pushes
    rw [px, hsw, mw, ← hra0]
    exact (rd_congr fun i hi => ov _ (hstack _ (stk_byte hi (stk_top sp)))).trans
      (rd_congr fun i hi => ot _ (stk_ret sp hn6 hi))
  -- the two runs
  have pro : ∀ s0 : MState, s0.rip = a → R s0 .rsp = sp → Run1 env s0 evp _ :=
    fun s0 hpc hsp => hpro s0 hpc (by rw [hsp]; simp)
  refine (Run1.both (pro s1 hpc1 hsp1) (pro s2 hpc2 hsp2)).trans
    fun t1 t2 ⟨⟨p1, r1, k1, o1⟩, ⟨p2, r2, k2, o2⟩⟩ => ?_
  have hbody := simS_all (env := env) hF s hb hc2 (by simpa using hd) σ1 σ2 t1 t2 hobs p1 p2
    (by rw [k1 _ (by decide), hdi1]) (by rw [k2 _ (by decide), hdi2])
    (Enc.congr hF hE1 fun c h => o1 c (hstk c h)) (Enc.congr hF hE2 fun c h => o2 c (hstk c h))
  refine hbody.trans fun v1 v2 ⟨ov1, ov2, hr⟩ => ?_
  rcases hr with ⟨⟨f1, q1, kk1, en1, -⟩, ⟨f2, q2, kk2, en2, -⟩⟩ | ⟨⟨n1, st1⟩, ⟨n2, st2⟩⟩
  · refine (Run1.both
      (epi s1 t1 v1 hra1 r1 o1 ov1 q1 kk1)
      (epi s2 t2 v2 hra2 r2 o2 ov2 q2 kk2)).trans
      fun w1 w2 ⟨⟨pw1, mw1⟩, ⟨pw2, mw2⟩⟩ => Both.refl ?_
    refine ⟨stopped_none (by rw [pw1]; exact hret), stopped_none (by rw [pw2]; exact hret),
      Or.inl ⟨f1, f2, pw1, pw2, by rw [mw1]; exact en1, by rw [mw2]; exact en2⟩⟩
  · exact Both.refl ⟨st1, st2, Or.inr ⟨n1, n2⟩⟩

/-- Two runs that stop, whatever unspecified values each takes, have the same events. -/
theorem emit_trace_stopped (hF : F.WF) {s : Stmt} {code : Array Instr}
    (hc : compile F.L s = .ok code) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {a : W} (hcode : CodeAt env a code.toList) {sp ret : W} (hret : env.code ret = none)
    (hstack : ∀ c, (c - (sp - 48)).toNat < 56 → ¬ F.InBlock c)
    {σ1 σ2 : CT.State} (hobs : (exec .std s σ1).2 = (exec .std s σ2).2)
    {s1 s2 : MState} (hpc1 : s1.rip = a) (hpc2 : s2.rip = a)
    (hdi1 : R s1 .rdi = F.bb) (hdi2 : R s2 .rdi = F.bb)
    (hsp1 : R s1 .rsp = sp) (hsp2 : R s2 .rsp = sp)
    (hra1 : rd s1.mem sp = ret) (hra2 : rd s2.mem sp = ret)
    (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem)
    {u1 u2 : Nat → Isa.Core.Loc → W} {n1 n2 : Nat} {t1 t2 : MState} {es1 es2 : List Ev}
    (h1 : Isa.Core.run env n1 u1 s1 = some (t1, es1)) (hs1 : Stopped env t1)
    (h2 : Isa.Core.run env n2 u2 s2 = some (t2, es2)) (hs2 : Stopped env t2) :
    es1 = es2 := by
  have h := emit_trace hF hc hd hcode hret hstack hobs hpc1 hpc2 hdi1 hdi2 hsp1 hsp2 hra1 hra2
    hE1 hE2
  exact (Both.stopped (h.mono fun _ _ ⟨a1, a2, p⟩ => ⟨a1, a2, p⟩) h1 hs1 h2 hs2).1

/-- For a program that is constant-time under `LeakModel.std` with policy `P`, two IR states
that agree on what `P` makes public give runs that stop with the same events. -/
theorem emit_ct (hF : F.WF) {s : Stmt} {P : Policy} (hct : ConstantTime .std P s)
    {code : Array Instr}
    (hc : compile F.L s = .ok code) (hd : F.L.hidden + 3 * loopDepth s ≤ F.L.nslots)
    {a : W} (hcode : CodeAt env a code.toList) {sp ret : W} (hret : env.code ret = none)
    (hstack : ∀ c, (c - (sp - 48)).toNat < 56 → ¬ F.InBlock c)
    {σ1 σ2 : CT.State} (hlow : LowEq P σ1 σ2)
    {s1 s2 : MState} (hpc1 : s1.rip = a) (hpc2 : s2.rip = a)
    (hdi1 : R s1 .rdi = F.bb) (hdi2 : R s2 .rdi = F.bb)
    (hsp1 : R s1 .rsp = sp) (hsp2 : R s2 .rsp = sp)
    (hra1 : rd s1.mem sp = ret) (hra2 : rd s2.mem sp = ret)
    (hE1 : Enc F σ1 s1.mem) (hE2 : Enc F σ2 s2.mem)
    {u1 u2 : Nat → Isa.Core.Loc → W} {n1 n2 : Nat} {t1 t2 : MState} {es1 es2 : List Ev}
    (h1 : Isa.Core.run env n1 u1 s1 = some (t1, es1)) (hs1 : Stopped env t1)
    (h2 : Isa.Core.run env n2 u2 s2 = some (t2, es2)) (hs2 : Stopped env t2) :
    es1 = es2 :=
  emit_trace_stopped hF hc hd hcode hret hstack (hct σ1 σ2 hlow) hpc1 hpc2 hdi1 hdi2 hsp1 hsp2
    hra1 hra2 hE1 hE2 h1 hs1 h2 hs2

end X64.Leak
