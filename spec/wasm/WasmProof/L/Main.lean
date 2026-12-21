import WasmProof.L.Loop
import WasmProof.L.Trace
import WasmProof.Main

/-!
# The second emitter's theorems (PLAN 14.8)

For a program `s` that `compileL L s` turns into the module `M`, and a memory `mem` whose block
at `base` holds the IR state `σ` (`Enc`), with the block inside the memory and the memory within
the 32-bit address space, the same statements as for the first emitter (`WasmProof/Main.lean`):

- `emitL_correct`: with enough fuel, and any call depth of at least 1, invoking `run(base)`
  either returns with no values, the block holding `run s σ` and the memory outside the block
  unchanged, when every store of the IR's run lands below its array's capacity
  (`fits L s σ`), or traps at `unreachable`. Either way the trace is `STL L base s σ`: the
  prologue's reads of the variable slots, the events of the body (`STb`), and the epilogue's
  writes when the body ends.
- `emitL_trace`: two such runs whose IR traces (`exec .std`) are equal give the same result and
  the same trace.
- `emitL_ct`: for a program with a `ConstantTime .std` theorem, two inputs that agree on the
  public part give the same result and the same trace.

The `_layout` forms drop the hypotheses on the layout for the layout `layout` builds. The
prologue (`run_prologue`) leaves the locals holding `σ`'s variables (`VarsL`), the body runs as
`simSL` says, and the epilogue (`run_epilogue`) writes the variables back (`enc_storeAll`).
-/

namespace WasmProof

open Wasm WasmEmit CT

/-! ## The prologue -/

/-- The slot locals after loading slots `0` to `n - 1` of the block at `base` in `m`. -/
def loadAll (m : Mem) (base : UInt32) (lv : Array Val) : Nat → Array Val
  | 0 => lv
  | n + 1 => (loadAll m base lv n).set! n (.i64 (m.read (base.toNat + 8 * n) 8))

theorem loadAll_size (m : Mem) (base : UInt32) (lv : Array Val) :
    ∀ n, (loadAll m base lv n).size = lv.size
  | 0 => rfl
  | n + 1 => by simp [loadAll, loadAll_size m base lv n]

theorem loadAll_get (m : Mem) (base : UInt32) (lv : Array Val) :
    ∀ n, n ≤ lv.size → ∀ k, (loadAll m base lv n)[k]? =
      if k < n then some (.i64 (m.read (base.toNat + 8 * k) 8)) else lv[k]?
  | 0, _, k => by simp [loadAll]
  | n + 1, hn, k => by
    rw [loadAll, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, loadAll_size,
      loadAll_get m base lv n (by omega) k]
    by_cases hk : n = k
    · subst hk; simp; omega
    · rw [ite_eq_right hk]
      by_cases h1 : k < n
      · simp [h1, show k < n + 1 by omega]
      · simp [h1, show ¬ k < n + 1 by omega]

theorem slotsE_succ (base : UInt32) (n : Nat) :
    slotsE base (n + 1) = slotsE base n ++ [slotE base (8 * n)] := by
  simp [slotsE, List.range_succ]

section
variable {I : Inst} {d : Nat}

theorem run_prologue {base : UInt32} {ls lv : Array Val} {m : Mem} {stk : List Val}
    {t : List Event} (hl : LocOK base ls) :
    ∀ n, n ≤ lv.size → base.toNat + 8 * n ≤ m.size →
    Runs I d ((List.range n).flatMap loadSlot) ⟨stk, ls ++ lv, m, t⟩
      ⟨stk, ls ++ loadAll m base lv n, m, t ++ slotsE base n⟩ .normal
  | 0, _, _ => Runs.trace_eq (Runs.nil _) (by simp [slotsE])
  | n + 1, hn, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have r := run_prologue (lv := lv) (m := m) (stk := stk) (t := t) hl n
      (by omega) (by omega)
    refine Runs.trace_eq (r.append (Runs.local_get (k := 0)
      (by rw [get_ls (by rw [hl.1]; omega)]; exact hl.get0) (Runs.i64_load (by simp [word]; omega)
        (Runs.set_lv hl.1 (by rw [loadAll_size]; omega) (Runs.nil _))))) ?_
    simp [slotsE_succ, slotE, word]

/-! ## The epilogue -/

/-- The memory after storing the slot locals `0` to `n - 1` into the block at `base`. -/
def storeAll (base : UInt32) (lv : Array Val) : Nat → Mem → Mem
  | 0, m => m
  | n + 1, m => (storeAll base lv n m).write (base.toNat + 8 * n) 8 (lw lv n)

theorem size_storeAll (base : UInt32) (lv : Array Val) :
    ∀ n m, (storeAll base lv n m).size = m.size
  | 0, _ => rfl
  | n + 1, m => by simp [storeAll, size_storeAll base lv n m]

theorem read_storeAll_in (base : UInt32) (lv : Array Val) :
    ∀ n (m : Mem), base.toNat + 8 * n ≤ m.size → ∀ k, k < n →
      (storeAll base lv n m).read (base.toNat + 8 * k) 8 = lw lv k
  | 0, _, _, _, hk => absurd hk (by omega)
  | n + 1, m, hm, k, hk => by
    simp only [storeAll]
    by_cases h : k = n
    · subst h
      exact Mem.read_write_eight _ _ _ (by rw [size_storeAll]; omega)
    · rw [read_write_apart _ _ (by omega)]
      exact read_storeAll_in base lv n m (by omega) k (by omega)

theorem read_storeAll_out (base : UInt32) (lv : Array Val) :
    ∀ n (m : Mem) (a : Nat), base.toNat + 8 * n ≤ a →
      (storeAll base lv n m).read a 8 = m.read a 8
  | 0, _, _, _ => rfl
  | n + 1, m, a, ha => by
    simp only [storeAll]
    rw [read_write_apart _ _ (by omega)]
    exact read_storeAll_out base lv n m a (by omega)

theorem byte_storeAll_out (base : UInt32) (lv : Array Val) :
    ∀ n (m : Mem) (j : Nat), j < base.toNat ∨ base.toNat + 8 * n ≤ j →
      (storeAll base lv n m).byte j = m.byte j
  | 0, _, _, _ => rfl
  | n + 1, m, j, hj => by
    simp only [storeAll]
    rcases hj with hj | hj
    · rw [Mem.byte_write_of_lt _ _ _ _ _ (by omega)]
      exact byte_storeAll_out base lv n m j (Or.inl hj)
    · rw [Mem.byte_write_of_ge _ _ _ _ _ (by omega)]
      exact byte_storeAll_out base lv n m j (Or.inr (by omega))

theorem run_epilogue {base : UInt32} {ls lv : Array Val} {m : Mem} {stk : List Val}
    {t : List Event} (hl : LocOK base ls) :
    ∀ n, (∀ k, k < n → lv[k]? = some (.i64 (lw lv k))) → base.toNat + 8 * n ≤ m.size →
    Runs I d ((List.range n).flatMap storeSlot) ⟨stk, ls ++ lv, m, t⟩
      ⟨stk, ls ++ lv, storeAll base lv n m, t ++ slotsE base n⟩ .normal
  | 0, _, _ => Runs.trace_eq (Runs.nil _) (by simp [slotsE])
  | n + 1, hw, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have r := run_epilogue (lv := lv) (m := m) (stk := stk) (t := t) hl n
      (fun k hk => hw k (by omega)) (by omega)
    refine Runs.trace_eq (r.append (Runs.local_get (k := 0)
      (by rw [get_ls (by rw [hl.1]; omega)]; exact hl.get0) (Runs.get_lv hl.1 (hw n (by omega))
        (Runs.i64_store (by simp [word, size_storeAll]; omega) (Runs.nil _))))) ?_
    simp [slotsE_succ, slotE, word]

end

theorem lw_of {lv : Array Val} {k : Nat} {w : UInt64} (h : lv[k]? = some (.i64 w)) :
    lw lv k = w := by
  simp [lw, h]

/-- After the epilogue, the block holds the state the locals and the arrays hold. -/
theorem enc_storeAll {L : Layout} (hL : LayoutWF L) {base : UInt32} {σ : CT.State}
    {lv : Array Val} {m : Mem} (hE : Enc (arrsOnly L) base σ m) (hv : VarsL L σ lv)
    (hm : base.toNat + L.size ≤ m.size) :
    Enc L base σ (storeAll base lv L.hidden m) := by
  have hs := hL.size_ge
  have hh := hL.hidden_le
  refine ⟨fun v k hk => ?_, fun a o c ha => ?_⟩
  · have := hL.slot_lt v k hk
    rw [read_storeAll_in base lv L.hidden m (by omega) k this]
    exact lw_of (hv.2.2 v k hk)
  · obtain ⟨hsz, hr⟩ := hE.2 a o c ha
    have ho := hL.arr_in a o c ha
    exact ⟨hsz, fun j hj => by
      rw [read_storeAll_out base lv L.hidden m _ (by omega)]
      exact hr j hj⟩

/-! ## `run(base)` -/

theorem locals_modOfL (L : Layout) (base : UInt32) :
    (Val.i32 base :: List.map ValType.default (localsL L)).toArray =
      runLocals base ++ Array.replicate L.nslots (.i64 0) := by
  apply Array.toList_inj.mp
  simp only [localsL]
  rw [show 4 + L.nslots = L.nslots + 1 + 1 + 1 + 1 by omega]
  simp [runLocals, List.replicate_succ, ValType.default]

theorem invokeL_normal {L : Layout} {body : List Instr} {fuel d : Nat} {base : UInt32}
    {mem : Mem} {t : List Event} {s' : List Val} {l' : Array Val} {m' : Mem} {t' : List Event}
    (h : Wasm.exec (modOfL L body).inst Trace.snoc fuel d (prologue L ++ body ++ epilogue L)
      ⟨[], runLocals base ++ Array.replicate L.nslots (.i64 0), mem, t⟩ =
      (⟨s', l', m', t'⟩, .normal)) :
    invoke (modOfL L body).inst Trace.snoc fuel (d + 1) 0 [.i32 base] mem t =
      (.values [], m', t') := by
  have e : Wasm.exec (Inst.mk #[{ type := ⟨[.i32], []⟩, locals := localsL L,
                                  body := prologue L ++ body ++ epilogue L }] 65536) Trace.snoc fuel d
      (prologue L ++ body ++ epilogue L)
      ⟨[], (Val.i32 base :: List.map ValType.default (localsL L)).toArray, mem, t⟩ =
      (⟨s', l', m', t'⟩, .normal) := by rw [locals_modOfL]; exact h
  simp only [List.append_assoc] at e
  simp only [invoke, Module.inst, modOfL, runType]
  simp [Wasm.exec, e, Val.type]

theorem invokeL_trap {L : Layout} {body : List Instr} {fuel d : Nat} {base : UInt32}
    {mem : Mem} {t : List Event} {s' : List Val} {l' : Array Val} {m' : Mem} {t' : List Event}
    {tr : Trap}
    (h : Wasm.exec (modOfL L body).inst Trace.snoc fuel d (prologue L ++ body ++ epilogue L)
      ⟨[], runLocals base ++ Array.replicate L.nslots (.i64 0), mem, t⟩ =
      (⟨s', l', m', t'⟩, .trap tr)) :
    invoke (modOfL L body).inst Trace.snoc fuel (d + 1) 0 [.i32 base] mem t =
      (.trap tr, m', t') := by
  have e : Wasm.exec (Inst.mk #[{ type := ⟨[.i32], []⟩, locals := localsL L,
                                  body := prologue L ++ body ++ epilogue L }] 65536) Trace.snoc fuel d
      (prologue L ++ body ++ epilogue L)
      ⟨[], (Val.i32 base :: List.map ValType.default (localsL L)).toArray, mem, t⟩ =
      (⟨s', l', m', t'⟩, .trap tr) := by rw [locals_modOfL]; exact h
  simp only [List.append_assoc] at e
  simp only [invoke, Module.inst, modOfL, runType]
  simp [Wasm.exec, e, Val.type]

/-- The prologue's locals hold `σ`'s variables. -/
theorem varsL_prologue {L : Layout} (hL : LayoutWF L) {base : UInt32} {σ : CT.State}
    {mem : Mem} (hE : Enc L base σ mem) :
    VarsL L σ (loadAll mem base (Array.replicate L.nslots (.i64 0)) L.hidden) := by
  have hh := hL.hidden_le
  refine ⟨by simp [loadAll_size], fun k hk => ?_, fun v k hk => ?_⟩
  · rw [loadAll_get _ _ _ _ (by simp; omega)]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨0, by simp [hk]⟩
  · rw [loadAll_get _ _ _ _ (by simp; omega), ite_eq_left (hL.slot_lt v k hk), hE.1 v k hk]

/-- **The second emitter is correct.** With fuel `F` or more, `run(base)` returns `runResult`
of `fits L s σ`, with the trace `t ++ STL L base s σ` and a memory `mem'` of the same size,
equal to `mem` outside the block, whose block holds `run s σ` when the stores fit. -/
theorem emitL_correct {L : Layout} {s : Stmt} {M : Module} (hL : LayoutWF L)
    (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compileL L s = .ok M)
    {σ : CT.State} {base : UInt32} {mem : Mem} (hE : Enc L base σ mem)
    (hm : base.toNat + L.size ≤ mem.size) (h32 : mem.size ≤ 2 ^ 32) (t : List Event)
    (depth : Nat) :
    ∃ F mem', mem'.size = mem.size ∧ (∀ j, Outside L base j → mem'.byte j = mem.byte j) ∧
      (fits L s σ = true → Enc L base (run s σ) mem') ∧
      ∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits L s σ), mem', t ++ STL L base s σ) := by
  obtain ⟨-, -, body, hbody, rfl⟩ := compileL_ok hc
  have hs := hL.size_ge
  have hh := hL.hidden_le
  have rP := run_prologue (I := (modOfL L body).inst) (d := depth) (stk := []) (t := t)
    (m := mem) (lv := Array.replicate L.nslots (.i64 0)) (locOK_run base) L.hidden
    (by simp; omega) (by omega)
  have hsim := simSL (I := (modOfL L body).inst) (d := depth) (base := base) hL (by omega) s 0
    body hbody (by simpa using hd)
  obtain ⟨m', hk, hn, ht⟩ := hsim σ [] (runLocals base) _ mem (t ++ slotsE base L.hidden)
    (locOK_run base) (varsL_prologue hL hE) hE.arrs hm
  have hm' : base.toNat + L.size ≤ m'.size := by rw [hk.1]; exact hm
  by_cases hf : fits L s σ = true
  · obtain ⟨hE', ls', lv', hl', hv', -, r⟩ := hn hf
    have rE := run_epilogue (I := (modOfL L body).inst) (d := depth) (stk := [])
      (t := t ++ slotsE base L.hidden ++ STb L base s σ) (m := m') hl' L.hidden
      (fun k hk => by
        obtain ⟨w, hw⟩ := hv'.2.1 k (by omega)
        rw [hw, lw_of hw]) (by omega)
    have R : Runs (modOfL L body).inst depth (prologue L ++ body ++ epilogue L)
        ⟨[], runLocals base ++ Array.replicate L.nslots (.i64 0), mem, t⟩
        ⟨[], ls' ++ lv', storeAll base lv' L.hidden m', t ++ STL L base s σ⟩ .normal :=
      Runs.trace_eq ((rP.append r).append rE) (by simp [STL, hf])
    obtain ⟨F, hF⟩ := R.fuel
    refine ⟨F, storeAll base lv' L.hidden m', by rw [size_storeAll, hk.1],
      fun j hj => ?_, fun _ => enc_storeAll hL hE' hv' hm', fun fuel hfu => ?_⟩
    · rw [byte_storeAll_out base lv' L.hidden m' j (by unfold Outside at hj; omega)]
      exact hk.2.1 j hj
    · rw [invokeL_normal (hF fuel hfu), runResult, ite_eq_left hf]
  · simp only [Bool.not_eq_true] at hf
    obtain ⟨stk', l', r⟩ := ht hf
    have R : Runs (modOfL L body).inst depth (prologue L ++ body ++ epilogue L)
        ⟨[], runLocals base ++ Array.replicate L.nslots (.i64 0), mem, t⟩
        ⟨stk', l', m', t ++ STL L base s σ⟩ (.trap .unreachable) :=
      Runs.trace_eq ((rP.append r).append_abrupt (epilogue L) nofun) (by simp [STL, hf])
    obtain ⟨F, hF⟩ := R.fuel
    refine ⟨F, m', hk.1, hk.2.1, fun h => by simp [hf] at h, fun fuel hfu => ?_⟩
    rw [invokeL_trap (hF fuel hfu), runResult, hf]
    rfl

/-- **Equal IR traces give equal Wasm traces**, for the second emitter. -/
theorem emitL_trace {L : Layout} {s : Stmt} {M : Module} (hL : LayoutWF L)
    (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compileL L s = .ok M)
    {σ₁ σ₂ : CT.State} {base : UInt32} {mem₁ mem₂ : Mem}
    (hE₁ : Enc L base σ₁ mem₁) (hm₁ : base.toNat + L.size ≤ mem₁.size) (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc L base σ₂ mem₂) (hm₂ : base.toNat + L.size ≤ mem₂.size) (h32₂ : mem₂.size ≤ 2 ^ 32)
    (hobs : (CT.exec .std s σ₁).2 = (CT.exec .std s σ₂).2) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 := by
  obtain ⟨F₁, m₁, -, -, -, h₁⟩ := emitL_correct hL hd hc hE₁ hm₁ h32₁ t depth
  obtain ⟨F₂, m₂, -, -, -, h₂⟩ := emitL_correct hL hd hc hE₂ hm₂ h32₂ t depth
  obtain ⟨hf, hs⟩ := STL_congr (L := L) (base := base) s σ₁ σ₂ hobs
  refine ⟨max F₁ F₂, fun fuel hfu => ?_⟩
  rw [h₁ fuel (by omega), h₂ fuel (by omega), hf, hs]
  exact ⟨rfl, rfl⟩

/-- **Constant time carries over**, for the second emitter. -/
theorem emitL_ct {L : Layout} {s : Stmt} {M : Module} {P : Policy} (hct : ConstantTime .std P s)
    (hL : LayoutWF L) (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compileL L s = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq P σ₁ σ₂) {base : UInt32} {mem₁ mem₂ : Mem}
    (hE₁ : Enc L base σ₁ mem₁) (hm₁ : base.toNat + L.size ≤ mem₁.size) (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc L base σ₂ mem₂) (hm₂ : base.toNat + L.size ≤ mem₂.size) (h32₂ : mem₂.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_trace hL hd hc hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ (hct σ₁ σ₂ hlow) t depth

/-! ## With the layout `emit-wasm` uses -/

theorem emitL_correct_layout {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout s caps) s = .ok M)
    {σ : CT.State} {base : UInt32} {mem : Mem} (hE : Enc (layout s caps) base σ mem)
    (hm : base.toNat + (layout s caps).size ≤ mem.size) (h32 : mem.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F mem', mem'.size = mem.size ∧
      (∀ j, Outside (layout s caps) base j → mem'.byte j = mem.byte j) ∧
      (fits (layout s caps) s σ = true → Enc (layout s caps) base (run s σ) mem') ∧
      ∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout s caps) s σ), mem', t ++ STL (layout s caps) base s σ) :=
  emitL_correct (layout_wf s caps) (layout_hd s caps) hc hE hm h32 t depth

theorem emitL_trace_layout {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout s caps) s = .ok M)
    {σ₁ σ₂ : CT.State} {base : UInt32} {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout s caps) base σ₁ mem₁) (hm₁ : base.toNat + (layout s caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout s caps) base σ₂ mem₂) (hm₂ : base.toNat + (layout s caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32)
    (hobs : (CT.exec .std s σ₁).2 = (CT.exec .std s σ₂).2) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_trace (layout_wf s caps) (layout_hd s caps) hc hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ hobs t depth

theorem emitL_ct_layout {s : Stmt} {caps : List (Arr × Nat)} {M : Module} {P : Policy}
    (hct : ConstantTime .std P s) (hc : compileL (layout s caps) s = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq P σ₁ σ₂) {base : UInt32} {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout s caps) base σ₁ mem₁) (hm₁ : base.toNat + (layout s caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout s caps) base σ₂ mem₂) (hm₂ : base.toNat + (layout s caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_ct hct (layout_wf s caps) (layout_hd s caps) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof
