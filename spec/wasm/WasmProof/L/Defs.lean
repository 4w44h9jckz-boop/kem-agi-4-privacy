import WasmProof.Compile
import WasmProof.L.Frame
import WasmEmit.EmitL

/-!
# What the proof of the second emitter talks about (PLAN 14.8)

The module `compileL L s` returns has one function, `run(base)`, whose body is the prologue,
`compileSL L 0 s` and the epilogue (`WasmEmit/EmitL.lean`). Its locals are the five of the
first emitter (`LocOK`), then one `i64` per slot of the layout. These definitions say what the
locals and the block hold while the body runs, and what the run leaves on the trace.

- `arrsOnly L`: `L` without its variable slots. While the body runs, the block holds the
  arrays of the IR state and the variables live in locals, so the memory satisfies
  `Enc (arrsOnly L)`, which says what `Enc L` says of the arrays and nothing of the slots.
- `VarsL L σ lv`: the slot locals `lv` (local `5 + k` is `lv[k]`) hold an `i64` each, and the
  local of each variable's slot holds the variable's value in `σ`.
- `HidKeep L depth lv lv'`: `lv'` has the hidden locals of the nesting depths below `depth`
  of `lv`.
- `ETL`, `STb` and `STL`: the events the code of an expression, of a statement and of the
  whole function add to the trace. Reading or writing a variable adds none; the prologue and
  the epilogue add one 8-byte access per variable slot (`slotsE`).
- `compileEL_*`, `compileSL_*`, `compileL_ok`: what the emitter returns, case by case.
-/

namespace WasmProof

open Wasm WasmEmit CT

/-- `L` without its variable slots. -/
def arrsOnly (L : Layout) : Layout := { L with slots := {} }

theorem arrsOnly_wf {L : Layout} (hL : LayoutWF L) : LayoutWF (arrsOnly L) where
  slot_lt := fun v k h => by simp [arrsOnly] at h
  slot_inj := fun v w k h => by simp [arrsOnly] at h
  hidden_le := hL.hidden_le
  size_ge := hL.size_ge
  arr_in := hL.arr_in
  arr_disj := hL.arr_disj

/-- The slot locals hold `i64` values, and the local of each variable's slot its value in
`σ`. -/
def VarsL (L : Layout) (σ : CT.State) (lv : Array Val) : Prop :=
  lv.size = L.nslots ∧ (∀ k, k < L.nslots → ∃ w, lv[k]? = some (.i64 w)) ∧
    ∀ (v : Var) (k : Nat), L.slots[v]? = some k → lv[k]? = some (.i64 (σ.get v))

/-- The index in the slot locals of hidden slot `j` of loop nesting depth `depth`. -/
def hidK (L : Layout) (depth j : Nat) : Nat := L.hidden + 3 * depth + j

/-- `lv'` has the hidden locals of the nesting depths below `depth` of `lv`. -/
def HidKeep (L : Layout) (depth : Nat) (lv lv' : Array Val) : Prop :=
  ∀ k, L.hidden ≤ k → k < L.hidden + 3 * depth → lv'[k]? = lv[k]?

/-- The value of an `i64` local (0 for anything else). -/
def lw (lv : Array Val) (k : Nat) : UInt64 :=
  match lv[k]? with
  | some (.i64 w) => w
  | _ => 0

/-! ## The trace -/

/-- The events of the code of `e`: those of `/` and `%`. -/
def ETL (σ : CT.State) : Exp → List Event
  | .const _ => []
  | .var _ => []
  | .bin op a b => ETL σ a ++ ETL σ b ++ opE op (eval σ a) (eval σ b)
  | .un _ a => ETL σ a

/-- The events of the iterations of a `for` loop from iteration `k`, `n` of them left: each
branches on the count and runs the body (`f`); the last branches out. -/
def loopTrL (f : CT.State → List Event) (fit : CT.State → Bool) (g : CT.State → CT.State)
    (i : Var) (lo : Word) : Nat → Nat → CT.State → List Event
  | 0, _, _ => [.branch true]
  | n + 1, k, σ =>
    .branch false :: f (σ.set i (lo + k.toUInt64)) ++
      (if fit (σ.set i (lo + k.toUInt64)) then
        loopTrL f fit g i lo n (k + 1) (g (σ.set i (lo + k.toUInt64)))
      else [])

/-- The events of the rounds of a `while` loop with `n` rounds of fuel left. -/
def whileTrL (c : Exp) (f : CT.State → List Event) (fit : CT.State → Bool)
    (g : CT.State → CT.State) : Nat → CT.State → List Event
  | 0, _ => [.branch true]
  | n + 1, σ =>
    .branch false :: ETL σ c ++ [.branch (decide (eval σ c = 0))] ++
      (if eval σ c ≠ 0 then f σ ++ (if fit σ then whileTrL c f fit g n (g σ) else []) else [])

/-- The events of the code of `s`, up to its end or up to the `unreachable` of a store past
its capacity. -/
def STb (L : Layout) (base : UInt32) : Stmt → CT.State → List Event
  | .skip, _ => []
  | .assign _ e, σ => ETL σ e
  | .declassify _ e, σ => ETL σ e
  | .load _ a i, σ =>
    let iv := (eval σ i).toNat
    ETL σ i ++ [slotE base ((arrD L a).1 + 8 * (if iv < (arrD L a).2 then iv else 0))]
  | .store a i e, σ =>
    let iv := (eval σ i).toNat
    ETL σ i ++ ETL σ e ++ [.branch (decide ((arrD L a).2 ≤ iv))] ++
      (if iv < (arrD L a).2 then [slotE base ((arrD L a).1 + 8 * iv)] else [])
  | .seq s t, σ => STb L base s σ ++ (if fits L s σ then STb L base t (run s σ) else [])
  | .ite c s t, σ =>
    ETL σ c ++ [.branch (decide (eval σ c ≠ 0))] ++
      (if eval σ c ≠ 0 then STb L base s σ else STb L base t σ)
  | .loop i lo hi b, σ =>
    ETL σ lo ++ ETL σ hi ++
      loopTrL (STb L base b) (fits L b) (run b) i (eval σ lo) (iters (eval σ lo) (eval σ hi)) 0 σ
  | .whl c fuel b, σ => whileTrL c (STb L base b) (fits L b) (run b) fuel σ

/-- The accesses of the prologue or the epilogue: slots `0` to `n - 1`, in order. -/
def slotsE (base : UInt32) (n : Nat) : List Event := (List.range n).map fun k => slotE base (8 * k)

/-- The events of `run(base)`: the prologue, the body, and the epilogue when the body ends. -/
def STL (L : Layout) (base : UInt32) (s : Stmt) (σ : CT.State) : List Event :=
  slotsE base L.hidden ++ STb L base s σ ++ (if fits L s σ then slotsE base L.hidden else [])

/-! ## What the emitter returns -/

theorem varLocal_ok {L : Layout} {x : Var} {n : Nat} (h : varLocal L x = .ok n) :
    ∃ k, L.slots[x]? = some k ∧ n = slotLocal k := by
  unfold varLocal at h
  split at h
  · rename_i k hk
    cases h
    exact ⟨k, hk, rfl⟩
  · cases h

section
variable {L : Layout} {code : List Instr}

theorem compileEL_const {w : Word} (h : compileEL L (.const w) = .ok code) :
    code = [.i64_const w] := by
  simp only [compileEL, pure_ok] at h
  exact h.symm

theorem compileEL_var {x : Var} (h : compileEL L (.var x) = .ok code) :
    ∃ n, varLocal L x = .ok n ∧ code = [.local_get n] := by
  simp only [compileEL, bind_ok, pure_ok] at h
  obtain ⟨n, h1, rfl⟩ := h
  exact ⟨n, h1, rfl⟩

theorem compileEL_bin {op : BinOp} {a b : Exp} (h : compileEL L (.bin op a b) = .ok code) :
    ∃ ca cb, compileEL L a = .ok ca ∧ compileEL L b = .ok cb ∧ code = ca ++ cb ++ binOp op := by
  simp only [compileEL, bind_ok, pure_ok] at h
  obtain ⟨ca, h1, cb, h2, rfl⟩ := h
  exact ⟨ca, cb, h1, h2, rfl⟩

theorem compileEL_not {a : Exp} (h : compileEL L (.un .not a) = .ok code) :
    ∃ ca, compileEL L a = .ok ca ∧
      code = ca ++ [.i64_const 0xffffffffffffffff, i64op .xor] := by
  simp only [compileEL, bind_ok, pure_ok] at h
  obtain ⟨ca, h1, rfl⟩ := h
  exact ⟨ca, h1, rfl⟩

theorem compileEL_neg {a : Exp} (h : compileEL L (.un .neg a) = .ok code) :
    ∃ ca, compileEL L a = .ok ca ∧ code = .i64_const 0 :: ca ++ [i64op .sub] := by
  simp only [compileEL, bind_ok, pure_ok] at h
  obtain ⟨ca, h1, rfl⟩ := h
  exact ⟨ca, h1, rfl⟩

variable {depth : Nat}

theorem compileSL_skip (h : compileSL L depth .skip = .ok code) : code = [] := by
  simp only [compileSL, pure_ok] at h
  exact h.symm

theorem compileSL_assign {x : Var} {e : Exp} (h : compileSL L depth (.assign x e) = .ok code) :
    ∃ ce n, compileEL L e = .ok ce ∧ varLocal L x = .ok n ∧ code = ce ++ [.local_set n] := by
  simp only [compileSL, bind_ok, pure_ok] at h
  obtain ⟨ce, h1, n, h2, rfl⟩ := h
  exact ⟨ce, n, h1, h2, rfl⟩

theorem compileSL_declassify {x : Var} {e : Exp}
    (h : compileSL L depth (.declassify x e) = .ok code) :
    ∃ ce n, compileEL L e = .ok ce ∧ varLocal L x = .ok n ∧ code = ce ++ [.local_set n] := by
  simp only [compileSL, bind_ok, pure_ok] at h
  obtain ⟨ce, h1, n, h2, rfl⟩ := h
  exact ⟨ce, n, h1, h2, rfl⟩

theorem compileSL_load {x : Var} {a : Arr} {i : Exp}
    (h : compileSL L depth (.load x a i) = .ok code) :
    ∃ o cap ci n, arrInfo L a = .ok (o, cap) ∧ compileEL L i = .ok ci ∧
      varLocal L x = .ok n ∧
      code = ci ++ [.local_set idx] ++ loadAt o cap ++ [.local_set n] := by
  simp only [compileSL, bind_ok, pure_ok] at h
  obtain ⟨⟨o, cap⟩, h1, ci, h2, n, h3, rfl⟩ := h
  exact ⟨o, cap, ci, n, h1, h2, h3, rfl⟩

theorem compileSL_store {a : Arr} {i e : Exp}
    (h : compileSL L depth (.store a i e) = .ok code) :
    ∃ o cap ci ce, arrInfo L a = .ok (o, cap) ∧ compileEL L i = .ok ci ∧
      compileEL L e = .ok ce ∧
      code = ci ++ [.local_set idx] ++ elemAddr [.local_get idx] ++ ce ++
        [.local_get idx, .i64_const cap.toUInt64, .irel .i64 .ge_u,
         .if_ .none [.unreachable] [], .i64_store (word o)] := by
  simp only [compileSL, bind_ok, pure_ok] at h
  obtain ⟨⟨o, cap⟩, h1, ci, h2, ce, h3, rfl⟩ := h
  exact ⟨o, cap, ci, ce, h1, h2, h3, rfl⟩

theorem compileSL_seq {s t : Stmt} (h : compileSL L depth (.seq s t) = .ok code) :
    ∃ cs ct, compileSL L depth s = .ok cs ∧ compileSL L depth t = .ok ct ∧ code = cs ++ ct := by
  simp only [compileSL, bind_ok, pure_ok] at h
  obtain ⟨cs, h1, ct, h2, rfl⟩ := h
  exact ⟨cs, ct, h1, h2, rfl⟩

theorem compileSL_ite {c : Exp} {s t : Stmt} (h : compileSL L depth (.ite c s t) = .ok code) :
    ∃ cc cs ct, compileEL L c = .ok cc ∧ compileSL L depth s = .ok cs ∧
      compileSL L depth t = .ok ct ∧
      code = cc ++ [.i64_const 0, .irel .i64 .ne, .if_ .none cs ct] := by
  simp only [compileSL, bind_ok, pure_ok] at h
  obtain ⟨cc, h1, cs, h2, ct, h3, rfl⟩ := h
  exact ⟨cc, cs, ct, h1, h2, h3, rfl⟩

theorem compileSL_loop {i : Var} {lo hi : Exp} {b : Stmt}
    (h : compileSL L depth (.loop i lo hi b) = .ok code) :
    ∃ xi clo chi cb, varLocal L i = .ok xi ∧ compileEL L lo = .ok clo ∧
      compileEL L hi = .ok chi ∧ compileSL L (depth + 1) b = .ok cb ∧
      code = loopInitL (hiddenLocal L depth 0) (hiddenLocal L depth 1) (hiddenLocal L depth 2)
          clo chi ++
        [.block .none [.loop .none (loopTopL (hiddenLocal L depth 0) (hiddenLocal L depth 1)
          (hiddenLocal L depth 2) xi ++ cb ++ loopNextL (hiddenLocal L depth 2))]] := by
  simp only [compileSL, bind_ok, pure_ok] at h
  obtain ⟨xi, h1, clo, h2, chi, h3, cb, h4, rfl⟩ := h
  exact ⟨xi, clo, chi, cb, h1, h2, h3, h4, rfl⟩

theorem compileSL_whl {c : Exp} {fuel : Nat} {b : Stmt}
    (h : compileSL L depth (.whl c fuel b) = .ok code) :
    fuel < 2 ^ 64 ∧ ∃ cc cb, compileEL L c = .ok cc ∧ compileSL L (depth + 1) b = .ok cb ∧
      code = [.i64_const fuel.toUInt64, .local_set (hiddenLocal L depth 0),
        .block .none [.loop .none (whlTopL (hiddenLocal L depth 0) cc ++ cb ++ [.br 0])]] := by
  unfold compileSL at h
  by_cases hf : fuel ≥ 2 ^ 64
  · simp [hf, throw, throwThe, MonadExceptOf.throw] at h
    cases h
  · simp only [hf, ite_false, bind_ok, pure_ok] at h
    obtain ⟨cc, h1, cb, h2, rfl⟩ := h
    exact ⟨by omega, cc, cb, h1, h2, rfl⟩

end

/-- The module `compileL` builds around the code `body`. -/
def modOfL (L : Layout) (body : List Instr) : Module :=
  { types := [runType], funcs := [⟨0, localsL L, prologue L ++ body ++ epilogue L⟩],
    mems := [⟨pagesFor L.size, none⟩], exports := [⟨"run", .func 0⟩, ⟨"memory", .mem 0⟩] }

theorem compileL_ok {L : Layout} {s : Stmt} {M : Module} (h : compileL L s = .ok M) :
    L.size < 2 ^ 32 ∧ 4 + L.nslots ≤ maxLocals ∧
      ∃ body, compileSL L 0 s = .ok body ∧ M = modOfL L body := by
  unfold compileL at h
  by_cases hs : L.size ≥ 2 ^ 32
  · simp [hs, throw, throwThe, MonadExceptOf.throw] at h
    cases h
  · by_cases hn : 4 + L.nslots > maxLocals
    · simp [hs, hn, throw, throwThe, MonadExceptOf.throw] at h
      cases h
    · simp only [hs, hn, ite_false, bind_ok, pure_ok] at h
      obtain ⟨body, h1, rfl⟩ := h
      exact ⟨by omega, by omega, body, h1, rfl⟩

end WasmProof
