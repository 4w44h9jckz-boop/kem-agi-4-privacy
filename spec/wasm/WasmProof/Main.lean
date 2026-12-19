import WasmProof.Loop
import WasmProof.Trace
import WasmProof.Layout
import CT.Check

/-!
# The emitter's theorems

For a program `s` that `compile L s` turns into the module `M`, and a memory `mem` whose block
at `base` holds the IR state `σ` (`Enc`), with the block inside the memory and the memory within
the 32-bit address space:

- `emit_correct`: with enough fuel, and any call depth of at least 1, invoking `run(base)` either
  returns with no values, the block holding `run s σ` and the memory outside the block
  unchanged, when every store of the IR's run lands below its array's capacity
  (`fits L s σ`), or traps at `unreachable`. Either way the trace is `ST L base 0 s σ`.
- `emit_trace`: two such runs whose IR traces (`exec .std`) are equal give the same result and
  the same trace.
- `emit_ct`: for a program with a `ConstantTime .std` theorem, two inputs that agree on the
  public part give the same result and the same trace.

`fits_of_within` says when the stores fit: when the IR's final state leaves each array within
its capacity. The `_layout` forms drop the hypotheses on the layout for the layout `layout`
builds, which is the one `emit-wasm` uses.
-/

namespace WasmProof

open Wasm WasmEmit CT

/-- The module `compile` builds around the code `body`. -/
def modOf (L : Layout) (body : List Instr) : Module :=
  { types := [runType], funcs := [⟨0, scratchLocals, body⟩], mems := [⟨pagesFor L.size, none⟩],
    exports := [⟨"run", .func 0⟩, ⟨"memory", .mem 0⟩] }

theorem compile_ok {L : Layout} {s : Stmt} {M : Module} (h : compile L s = .ok M) :
    L.size < 2 ^ 32 ∧ ∃ body, compileS L 0 s = .ok body ∧ M = modOf L body := by
  unfold compile at h
  by_cases hs : L.size ≥ 2 ^ 32
  · simp [hs, throw, throwThe, MonadExceptOf.throw] at h
    cases h
  · simp only [hs, ite_false, bind_ok, pure_ok] at h
    obtain ⟨body, h1, rfl⟩ := h
    exact ⟨by omega, body, h1, rfl⟩

/-- The locals `run(base)` starts with. -/
def runLocals (base : UInt32) : Array Val := #[.i32 base, .i64 0, .i64 0, .i64 0, .i64 0]

theorem locOK_run (base : UInt32) : LocOK base (runLocals base) := by
  refine ⟨rfl, rfl, fun k h1 h2 => ?_⟩
  match k, h1, h2 with
  | 1, _, _ => exact ⟨0, rfl⟩
  | 2, _, _ => exact ⟨0, rfl⟩
  | 3, _, _ => exact ⟨0, rfl⟩
  | 4, _, _ => exact ⟨0, rfl⟩

theorem invoke_normal {L : Layout} {body : List Instr} {fuel d : Nat} {base : UInt32}
    {mem : Mem} {t : List Event} {s' : List Val} {l' : Array Val} {m' : Mem} {t' : List Event}
    (h : Wasm.exec (modOf L body).inst Trace.snoc fuel d body ⟨[], runLocals base, mem, t⟩ =
      (⟨s', l', m', t'⟩, .normal)) :
    invoke (modOf L body).inst Trace.snoc fuel (d + 1) 0 [.i32 base] mem t =
      (.values [], m', t') := by
  have e : Wasm.exec (Inst.mk #[{ type := ⟨[.i32], []⟩, locals := scratchLocals, body := body }]
      65536) Trace.snoc fuel d body
      ⟨[], (Val.i32 base :: List.map ValType.default scratchLocals).toArray, mem, t⟩ =
      (⟨s', l', m', t'⟩, .normal) := h
  simp only [invoke, Module.inst, modOf, runType]
  simp [Wasm.exec, e, Val.type]

theorem invoke_trap {L : Layout} {body : List Instr} {fuel d : Nat} {base : UInt32}
    {mem : Mem} {t : List Event} {s' : List Val} {l' : Array Val} {m' : Mem} {t' : List Event}
    {tr : Trap}
    (h : Wasm.exec (modOf L body).inst Trace.snoc fuel d body ⟨[], runLocals base, mem, t⟩ =
      (⟨s', l', m', t'⟩, .trap tr)) :
    invoke (modOf L body).inst Trace.snoc fuel (d + 1) 0 [.i32 base] mem t =
      (.trap tr, m', t') := by
  have e : Wasm.exec (Inst.mk #[{ type := ⟨[.i32], []⟩, locals := scratchLocals, body := body }]
      65536) Trace.snoc fuel d body
      ⟨[], (Val.i32 base :: List.map ValType.default scratchLocals).toArray, mem, t⟩ =
      (⟨s', l', m', t'⟩, .trap tr) := h
  simp only [invoke, Module.inst, modOf, runType]
  simp [Wasm.exec, e, Val.type]

/-- The result of `run(base)`: no values when the stores fit, else the trap of
`unreachable`. -/
def runResult (ok : Bool) : Result := if ok then .values [] else .trap .unreachable

/-- **The emitter is correct.** With fuel `F` or more, `run(base)` returns `runResult` of
`fits L s σ`, with the trace `t ++ ST L base 0 s σ` and a memory `mem'` of the same size, equal
to `mem` outside the block, whose block holds `run s σ` when the stores fit. -/
theorem emit_correct {L : Layout} {s : Stmt} {M : Module} (hL : LayoutWF L)
    (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compile L s = .ok M)
    {σ : CT.State} {base : UInt32} {mem : Mem} (hE : Enc L base σ mem)
    (hm : base.toNat + L.size ≤ mem.size) (h32 : mem.size ≤ 2 ^ 32) (t : List Event)
    (depth : Nat) :
    ∃ F mem', mem'.size = mem.size ∧ (∀ j, Outside L base j → mem'.byte j = mem.byte j) ∧
      (fits L s σ = true → Enc L base (run s σ) mem') ∧
      ∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits L s σ), mem', t ++ ST L base 0 s σ) := by
  obtain ⟨-, body, hbody, rfl⟩ := compile_ok hc
  have hsim := simS (I := (modOf L body).inst) (d := depth) (base := base) hL (by omega) s 0 body hbody
    (by simpa using hd)
  obtain ⟨l', m', -, hk, hn, ht⟩ := hsim σ [] (runLocals base) mem t (locOK_run base) hE hm
  by_cases hf : fits L s σ = true
  · obtain ⟨hE', r⟩ := hn hf
    obtain ⟨F, hF⟩ := r.fuel
    refine ⟨F, m', hk.1, hk.2.1, fun _ => hE', fun fuel hfu => ?_⟩
    rw [invoke_normal (hF fuel hfu), runResult, ite_eq_left hf]
  · simp only [Bool.not_eq_true] at hf
    obtain ⟨stk', r⟩ := ht hf
    obtain ⟨F, hF⟩ := r.fuel
    refine ⟨F, m', hk.1, hk.2.1, fun h => by simp [hf] at h, fun fuel hfu => ?_⟩
    rw [invoke_trap (hF fuel hfu), runResult, hf]
    rfl

/-- **Equal IR traces give equal Wasm traces.** Two runs of `run(base)` on blocks holding `σ₁`
and `σ₂`, whose IR traces are equal, give the same result and the same trace. -/
theorem emit_trace {L : Layout} {s : Stmt} {M : Module} (hL : LayoutWF L)
    (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compile L s = .ok M)
    {σ₁ σ₂ : CT.State} {base : UInt32} {mem₁ mem₂ : Mem}
    (hE₁ : Enc L base σ₁ mem₁) (hm₁ : base.toNat + L.size ≤ mem₁.size) (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc L base σ₂ mem₂) (hm₂ : base.toNat + L.size ≤ mem₂.size) (h32₂ : mem₂.size ≤ 2 ^ 32)
    (hobs : (CT.exec .std s σ₁).2 = (CT.exec .std s σ₂).2) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 := by
  obtain ⟨F₁, m₁, -, -, -, h₁⟩ := emit_correct hL hd hc hE₁ hm₁ h32₁ t depth
  obtain ⟨F₂, m₂, -, -, -, h₂⟩ := emit_correct hL hd hc hE₂ hm₂ h32₂ t depth
  obtain ⟨hf, hs⟩ := ST_congr (L := L) (base := base) s 0 σ₁ σ₂ hobs
  refine ⟨max F₁ F₂, fun fuel hfu => ?_⟩
  rw [h₁ fuel (by omega), h₂ fuel (by omega), hf, hs]
  exact ⟨rfl, rfl⟩

/-- **Constant time carries over.** For a program that is constant time in the IR under the
policy `P`, two runs on blocks holding inputs that agree on `P`'s public part give the same
result and the same trace. -/
theorem emit_ct {L : Layout} {s : Stmt} {M : Module} {P : Policy} (hct : ConstantTime .std P s)
    (hL : LayoutWF L) (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compile L s = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq P σ₁ σ₂) {base : UInt32} {mem₁ mem₂ : Mem}
    (hE₁ : Enc L base σ₁ mem₁) (hm₁ : base.toNat + L.size ≤ mem₁.size) (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc L base σ₂ mem₂) (hm₂ : base.toNat + L.size ≤ mem₂.size) (h32₂ : mem₂.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_trace hL hd hc hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ (hct σ₁ σ₂ hlow) t depth

/-! ## When the stores fit -/

/-- Each array of `σ` within its capacity in `L`. -/
def Within (L : Layout) (σ : CT.State) : Prop :=
  ∀ a o c, L.arrs[a]? = some (o, c) → (σ.arr a).size ≤ c

theorem size_le_runLoop {f : CT.State → CT.State}
    (hf : ∀ σ a, (σ.arr a).size ≤ ((f σ).arr a).size) (i : Var) (lo : Word) (a : Arr) :
    ∀ n k σ, (σ.arr a).size ≤ ((runLoop f i lo n k σ).arr a).size := by
  intro n
  induction n with
  | zero => intro k σ; exact Nat.le_refl _
  | succ n ih => intro k σ; exact Nat.le_trans (hf (σ.set i (lo + k.toUInt64)) a) (ih (k + 1) _)

theorem size_le_runWhile {f : CT.State → CT.State}
    (hf : ∀ σ a, (σ.arr a).size ≤ ((f σ).arr a).size) (c : Exp) (a : Arr) :
    ∀ n σ, (σ.arr a).size ≤ ((runWhile c f n σ).arr a).size := by
  intro n
  induction n with
  | zero => intro σ; exact Nat.le_refl _
  | succ n ih =>
    intro σ
    simp only [runWhile]
    split
    · exact Nat.le_trans (hf σ a) (ih _)
    · exact Nat.le_refl _

/-- Runs never shrink an array. -/
theorem size_le_run : ∀ (s : Stmt) (σ : CT.State) (a : Arr),
    (σ.arr a).size ≤ ((run s σ).arr a).size
  | .skip, _, _ => Nat.le_refl _
  | .assign _ _, _, _ => Nat.le_refl _
  | .declassify _ _, _, _ => Nat.le_refl _
  | .load _ _ _, _, _ => Nat.le_refl _
  | .store b _ _, σ, a => by
    simp only [run, State.arr_store]
    split
    · subst_vars; rw [size_setGrow]; exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  | .seq s t, σ, a => Nat.le_trans (size_le_run s σ a) (size_le_run t _ a)
  | .ite _ s t, σ, a => by
    simp only [run]; split
    · exact size_le_run s σ a
    · exact size_le_run t σ a
  | .loop _ _ _ b, σ, a => size_le_runLoop (fun σ a => size_le_run b σ a) _ _ a _ _ σ
  | .whl c _ b, σ, a => size_le_runWhile (fun σ a => size_le_run b σ a) c a _ σ

theorem Within.mono {L : Layout} {σ σ' : CT.State}
    (h : ∀ a, (σ.arr a).size ≤ (σ'.arr a).size) (hw : Within L σ') : Within L σ :=
  fun a o c ha => Nat.le_trans (h a) (hw a o c ha)

theorem loopFits_of {L : Layout} {b : Stmt}
    (hb : ∀ σ, Within L (run b σ) → fits L b σ = true) (i : Var) (lo : Word) :
    ∀ n k σ, Within L (runLoop (run b) i lo n k σ) → loopFits (fits L b) (run b) i lo n k σ = true := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro k σ h
    simp only [loopFits, Bool.and_eq_true]
    exact ⟨hb _ (Within.mono (fun a => size_le_runLoop (fun σ a => size_le_run b σ a) i lo a n
      (k + 1) _) h), ih _ _ h⟩

theorem whileFits_of {L : Layout} {b : Stmt} (c : Exp)
    (hb : ∀ σ, Within L (run b σ) → fits L b σ = true) :
    ∀ n σ, Within L (runWhile c (run b) n σ) → whileFits c (fits L b) (run b) n σ = true := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro σ h
    simp only [runWhile] at h
    simp only [whileFits]
    split
    · next hc =>
      rw [ite_eq_left hc] at h
      simp only [Bool.and_eq_true]
      exact ⟨hb _ (Within.mono (fun a => size_le_runWhile (fun σ a => size_le_run b σ a) c a n _)
        h), ih _ h⟩
    · rfl

/-- The stores of the run of `s` from `σ` fit when the final state leaves each array within its
capacity: arrays only grow, and a store past the capacity would leave the array longer than
it. -/
theorem fits_of_within {L : Layout} : ∀ (s : Stmt) (σ : CT.State),
    Within L (run s σ) → fits L s σ = true
  | .skip, _, _ => rfl
  | .assign _ _, _, _ => rfl
  | .declassify _ _, _, _ => rfl
  | .load _ _ _, _, _ => rfl
  | .store a i e, σ, h => by
    simp only [fits]
    split
    · next o c ha =>
      have := h a o c ha
      simp only [run, State.arr_store, ite_true, size_setGrow] at this
      simp only [decide_eq_true_eq]
      omega
    · rfl
  | .seq s t, σ, h => by
    simp only [fits, Bool.and_eq_true]
    exact ⟨fits_of_within s σ (Within.mono (fun a => size_le_run t _ a) h),
      fits_of_within t _ h⟩
  | .ite c s t, σ, h => by
    simp only [fits]
    simp only [run] at h
    split
    · next hc => rw [ite_eq_left hc] at h; exact fits_of_within s σ h
    · next hc => rw [ite_eq_right hc] at h; exact fits_of_within t σ h
  | .loop _ _ _ b, σ, h => loopFits_of (fun σ h => fits_of_within b σ h) _ _ _ _ σ h
  | .whl c _ b, σ, h => whileFits_of c (fun σ h => fits_of_within b σ h) _ σ h

/-- When the stores fit, the final state is within the capacities: the block holds it. -/
theorem within_of_enc {L : Layout} {base : UInt32} {σ : CT.State} {mem : Mem}
    (hE : Enc L base σ mem) : Within L σ :=
  fun a o c ha => (hE.2 a o c ha).1

/-! ## With the layout `emit-wasm` uses -/

theorem layout_hd (s : Stmt) (caps : List (Arr × Nat)) :
    (layout s caps).hidden + 3 * loopDepth s ≤ (layout s caps).nslots := by
  rw [layout_nslots]; exact Nat.le_refl _

theorem emit_correct_layout {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout s caps) s = .ok M)
    {σ : CT.State} {base : UInt32} {mem : Mem} (hE : Enc (layout s caps) base σ mem)
    (hm : base.toNat + (layout s caps).size ≤ mem.size) (h32 : mem.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F mem', mem'.size = mem.size ∧
      (∀ j, Outside (layout s caps) base j → mem'.byte j = mem.byte j) ∧
      (fits (layout s caps) s σ = true → Enc (layout s caps) base (run s σ) mem') ∧
      ∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout s caps) s σ), mem', t ++ ST (layout s caps) base 0 s σ) :=
  emit_correct (layout_wf s caps) (layout_hd s caps) hc hE hm h32 t depth

theorem emit_trace_layout {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout s caps) s = .ok M)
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
  emit_trace (layout_wf s caps) (layout_hd s caps) hc hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ hobs t depth

theorem emit_ct_layout {s : Stmt} {caps : List (Arr × Nat)} {M : Module} {P : Policy}
    (hct : ConstantTime .std P s) (hc : compile (layout s caps) s = .ok M)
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
  emit_ct hct (layout_wf s caps) (layout_hd s caps) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof
