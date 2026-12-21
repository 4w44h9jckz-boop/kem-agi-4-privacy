import WasmProof.L.Defs
import WasmProof.Stmt

/-!
# The second emitter: expressions and statements without loops

The function's locals are `ls ++ lv`: `ls` the five locals of the first emitter (`LocOK`), `lv`
the slot locals (local `5 + k` is `lv[k]`). The first proof's pieces that use only `ls` (the
operators with the `/` and `%` guard and `mulhi`, an array word's address, the load that gives
0 past the capacity) carry over through `Runs.lift`, an instance of `Runs.ext`.

- `simEL`: the code of an expression, run from locals whose slot part holds `σ`'s variables
  (`VarsL`), pushes the expression's value and adds `ETL` to the trace.
- `SimSL`: what the simulation proves of a statement's code: from a state whose locals hold
  `σ`'s variables and whose block holds `σ`'s arrays (`Enc (arrsOnly L)`), the code either ends
  normally with the locals and the block holding `run s σ`, when every store fits its array
  (`fits`), or ends at `unreachable`; either way it adds `STb` to the trace and keeps the
  memory's size and its bytes outside the block (`Keep`). On a normal end it also keeps the
  hidden locals of the enclosing loops (`HidKeep`).
- One lemma per construct: `simSL_assign` to `simSL_ite` here, the loops in `L/Loop.lean`.
-/

namespace WasmProof

open Wasm WasmEmit CT

/-! ## The locals `ls ++ lv` -/

theorem get_lv {ls lv : Array Val} (hs : ls.size = 5) (k : Nat) :
    (ls ++ lv)[slotLocal k]? = lv[k]? := by
  rw [Array.getElem?_append_right (by simp [slotLocal, hs])]
  simp [slotLocal, hs]

theorem set_lv {ls lv : Array Val} (hs : ls.size = 5) (k : Nat) (v : Val) :
    (ls ++ lv).set! (slotLocal k) v = ls ++ lv.set! k v := by
  rw [Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds,
    Array.setIfInBounds_append_right (by simp [slotLocal, hs])]
  simp [slotLocal, hs]

theorem set_ls {ls lv : Array Val} {k : Nat} (hk : k < ls.size) (v : Val) :
    (ls ++ lv).set! k v = ls.set! k v ++ lv := by
  rw [Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds,
    Array.setIfInBounds_append_left hk]

theorem get_ls {ls lv : Array Val} {k : Nat} (hk : k < ls.size) : (ls ++ lv)[k]? = ls[k]? :=
  Array.getElem?_append_left hk

theorem locL_binOp (op : BinOp) : locL 5 (binOp op) = true := by
  cases op <;> rfl

theorem locL_loadAt (o cap : Nat) : locL 5 (loadAt o cap) = true := by
  simp [loadAt, elemAddr, inCap, locL, locI, idx, base]

theorem locL_elemAddr_idx : locL 5 (elemAddr [.local_get idx]) = true := by
  simp [elemAddr, locL, locI, idx, base]

section
variable {I : Inst} {d : Nat} {L : Layout} {base : UInt32}

theorem Runs.get_lv {k : Nat} {v : Val} {is : List Instr} {s : List Val} {ls lv : Array Val}
    {m : Mem} {t : List Event} {st' : WState} {o : Outcome} (hs : ls.size = 5)
    (hk : lv[k]? = some v) (h : Runs I d is ⟨v :: s, ls ++ lv, m, t⟩ st' o) :
    Runs I d (.local_get (slotLocal k) :: is) ⟨s, ls ++ lv, m, t⟩ st' o :=
  Runs.local_get (by rw [WasmProof.get_lv hs]; exact hk) h

theorem Runs.set_lv {k : Nat} {v : Val} {is : List Instr} {s : List Val} {ls lv : Array Val}
    {m : Mem} {t : List Event} {st' : WState} {o : Outcome} (hs : ls.size = 5)
    (hk : k < lv.size) (h : Runs I d is ⟨s, ls ++ lv.set! k v, m, t⟩ st' o) :
    Runs I d (.local_set (slotLocal k) :: is) ⟨v :: s, ls ++ lv, m, t⟩ st' o :=
  Runs.local_set (by simp [slotLocal, hs]; omega) (by rw [WasmProof.set_lv hs]; exact h)

theorem Runs.set_ls {k : Nat} {v : Val} {is : List Instr} {s : List Val} {ls lv : Array Val}
    {m : Mem} {t : List Event} {st' : WState} {o : Outcome} (hk : k < ls.size)
    (h : Runs I d is ⟨s, ls.set! k v ++ lv, m, t⟩ st' o) :
    Runs I d (.local_set k :: is) ⟨v :: s, ls ++ lv, m, t⟩ st' o :=
  Runs.local_set (by simp; omega) (by rw [WasmProof.set_ls hk]; exact h)

/-- A piece of the first emitter's code, which names locals 0 to 4 only, run with the slot
locals after them. -/
theorem Runs.lift (lv : Array Val) {code : List Instr} {s s' : List Val} {ls ls' : Array Val}
    {m m' : Mem} {t t' : List Event} (h : Runs I d code ⟨s, ls, m, t⟩ ⟨s', ls', m', t'⟩ .normal)
    (hl : LocOK base ls) (hc : locL 5 code = true) :
    Runs I d code ⟨s, ls ++ lv, m, t⟩ ⟨s', ls' ++ lv, m', t'⟩ .normal :=
  Runs.ext lv h rfl (by rw [hl.1]; exact hc)

/-! ## `VarsL`, `HidKeep` and `Enc (arrsOnly L)` -/

theorem VarsL.set_var (hL : LayoutWF L) {σ : CT.State} {lv : Array Val} (h : VarsL L σ lv)
    {x : Var} {k : Nat} (hx : L.slots[x]? = some k) (w : Word) :
    VarsL L (σ.set x w) (lv.set! k (.i64 w)) := by
  obtain ⟨hs, hi, hv⟩ := h
  have hk := hL.slot_lt_n hx
  refine ⟨by simp [hs], fun j hj => ?_, fun v j hvj => ?_⟩
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    split
    · exact ⟨w, by simp [hs, hk]⟩
    · exact hi j hj
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, State.get_set]
    by_cases hxv : x = v
    · subst hxv
      rw [hx, Option.some.injEq] at hvj
      subst hvj
      simp [hs, hk]
    · have hne : k ≠ j := fun e => hxv (hL.slot_inj x v k hx (e ▸ hvj))
      rw [ite_eq_right hne, ite_eq_right hxv]
      exact hv v j hvj

theorem VarsL.set_hid (hL : LayoutWF L) {σ : CT.State} {lv : Array Val} (h : VarsL L σ lv)
    {k : Nat} (h1 : L.hidden ≤ k) (h2 : k < L.nslots) (w : UInt64) :
    VarsL L σ (lv.set! k (.i64 w)) := by
  obtain ⟨hs, hi, hv⟩ := h
  refine ⟨by simp [hs], fun j hj => ?_, fun v j hvj => ?_⟩
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    split
    · exact ⟨w, by simp [hs, h2]⟩
    · exact hi j hj
  · have := hL.slot_lt v j hvj
    rw [getElem?_set!_ne _ (by omega)]
    exact hv v j hvj

theorem VarsL.store {σ : CT.State} {lv : Array Val} (h : VarsL L σ lv) (a : Arr) (i w : Word) :
    VarsL L (σ.store a i w) lv :=
  ⟨h.1, h.2.1, fun v k hk => by rw [State.get_store]; exact h.2.2 v k hk⟩

theorem VarsL.lt (hL : LayoutWF L) {σ : CT.State} {lv : Array Val} (h : VarsL L σ lv) {x : Var}
    {k : Nat} (hx : L.slots[x]? = some k) : k < lv.size := by
  rw [h.1]; exact hL.slot_lt_n hx

theorem HidKeep.refl (depth : Nat) (lv : Array Val) : HidKeep L depth lv lv := fun _ _ _ => rfl

theorem HidKeep.trans {depth : Nat} {lv₁ lv₂ lv₃ : Array Val} (h₁ : HidKeep L depth lv₁ lv₂)
    (h₂ : HidKeep L depth lv₂ lv₃) : HidKeep L depth lv₁ lv₃ :=
  fun k a b => (h₂ k a b).trans (h₁ k a b)

theorem HidKeep.mono {depth depth' : Nat} {lv lv' : Array Val} (h : HidKeep L depth' lv lv')
    (hd : depth ≤ depth') : HidKeep L depth lv lv' :=
  fun k a b => h k a (by omega)

theorem HidKeep.set_var (hL : LayoutWF L) {depth : Nat} {lv : Array Val} {x : Var} {k : Nat}
    (hx : L.slots[x]? = some k) (v : Val) : HidKeep L depth lv (lv.set! k v) :=
  fun j a _ => getElem?_set!_ne _ (by have := hL.slot_lt x k hx; omega)

theorem HidKeep.set_hid {depth : Nat} {lv : Array Val} {k : Nat} (h : L.hidden + 3 * depth ≤ k)
    (v : Val) : HidKeep L depth lv (lv.set! k v) :=
  fun j _ b => getElem?_set!_ne _ (by omega)

theorem Enc.arrs {σ : CT.State} {m : Mem} (h : Enc L base σ m) : Enc (arrsOnly L) base σ m :=
  ⟨fun v k hv => by simp [arrsOnly] at hv, h.2⟩

theorem Enc.set_var {σ : CT.State} {m : Mem} (h : Enc (arrsOnly L) base σ m) (x : Var)
    (w : Word) : Enc (arrsOnly L) base (σ.set x w) m :=
  ⟨fun v k hv => by simp [arrsOnly] at hv, fun a o c ha => h.2 a o c ha⟩

/-! ## Expressions -/

theorem simEL {e : Exp} {code : List Instr} (hc : compileEL L e = .ok code) {σ : CT.State}
    {ls lv : Array Val} {m : Mem} (hl : LocOK base ls) (hv : VarsL L σ lv) (stk : List Val)
    (t : List Event) :
    ∃ ls', LocOK base ls' ∧ ls'[1]? = ls[1]? ∧
      Runs I d code ⟨stk, ls ++ lv, m, t⟩ ⟨.i64 (eval σ e) :: stk, ls' ++ lv, m, t ++ ETL σ e⟩
        .normal := by
  induction e generalizing code ls stk t with
  | const w =>
    rw [compileEL_const hc]
    exact ⟨ls, hl, rfl, Runs.i64_const (Runs.trace_eq (Runs.nil _) (by simp [ETL]))⟩
  | var x =>
    obtain ⟨n, hn, rfl⟩ := compileEL_var hc
    obtain ⟨k, hk, rfl⟩ := varLocal_ok hn
    exact ⟨ls, hl, rfl, Runs.get_lv hl.1 (hv.2.2 x k hk)
      (Runs.trace_eq (Runs.nil _) (by simp [ETL]))⟩
  | bin op a b iha ihb =>
    obtain ⟨ca, cb, hca, hcb, rfl⟩ := compileEL_bin hc
    obtain ⟨l₁, hl₁, h₁, r₁⟩ := iha hca hl stk t
    obtain ⟨l₂, hl₂, h₂, r₂⟩ := ihb hcb hl₁ (.i64 (eval σ a) :: stk) (t ++ ETL σ a)
    obtain ⟨l₃, hl₃, h₃, r₃⟩ := run_binOp (I := I) (d := d) op (a := eval σ a) (b := eval σ b)
      (stk := stk) (m := m) (t := t ++ ETL σ a ++ ETL σ b) hl₂
    refine ⟨l₃, hl₃, by rw [h₃, h₂, h₁], ?_⟩
    exact Runs.trace_eq ((r₁.append r₂).append (r₃.lift lv hl₂ (locL_binOp op)))
      (by simp [ETL, List.append_assoc])
  | un op a ih =>
    cases op with
    | not =>
      obtain ⟨ca, hca, rfl⟩ := compileEL_not hc
      obtain ⟨l₁, hl₁, h₁, r₁⟩ := ih hca hl stk t
      refine ⟨l₁, hl₁, h₁, r₁.append (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_xor _ _) ?_))⟩
      rw [xor_ones]
      exact Runs.trace_eq (Runs.nil _) (by simp [ETL])
    | neg =>
      obtain ⟨ca, hca, rfl⟩ := compileEL_neg hc
      obtain ⟨l₁, hl₁, h₁, r₁⟩ := ih hca hl (.i64 0 :: stk) t
      exact ⟨l₁, hl₁, h₁, Runs.i64_const (r₁.append (Runs.ibin64 rfl (Num.I64.binop_sub _ _)
        (Runs.trace_eq (Runs.nil _) (by simp [ETL]))))⟩

/-- `run_loadAt`, from any operand stack. -/
theorem run_loadAt' (hL : LayoutWF L) {σ : CT.State} {a : Arr} {o cap : Nat}
    (ha : L.arrs[a]? = some (o, cap)) {iv : UInt64} {stk : List Val} {l : Array Val} {m : Mem}
    {t : List Event} (hl : LocOK base l) (hidx : l[1]? = some (.i64 iv)) (hE : Enc L base σ m)
    (hm : base.toNat + L.size ≤ m.size) (h32 : base.toNat + L.size ≤ 2 ^ 32) :
    Runs I d (loadAt o cap) ⟨stk, l, m, t⟩
      ⟨.i64 (σ.load a iv) :: stk, l, m,
        t ++ [slotE base (o + 8 * (if iv.toNat < cap then iv.toNat else 0))]⟩ .normal := by
  have ho := hL.arr_in a o cap ha
  have hc : cap < 2 ^ 64 := by omega
  rw [← hE.load ha iv]
  by_cases hi : iv.toNat < cap
  · simp only [hi, ite_true]
    obtain ⟨ad, had, r⟩ := run_elemAddr (I := I) (d := d) (j := iv) (stk := stk)
      (jc := .local_get idx :: .i64_const 0 :: inCap cap ++ [.select])
      (m := m) (t := t) hl (Runs.local_get hidx (Runs.i64_const ((run_inCap hidx hc).append
        (Runs.select' (v := .i64 iv) (by simp [hi]) (Runs.nil _)))))
    replace had := had (by omega)
    have hea : ad.toNat + (word o).offset = base.toNat + o + 8 * iv.toNat := by
      simp only [word]; omega
    refine r.append (Runs.i64_load (by rw [hea]; omega) ?_)
    rw [hea]
    refine Runs.i64_const ((run_inCap hidx hc).append
      (Runs.select' (v := .i64 (m.read (base.toNat + o + 8 * iv.toNat) 8)) (by simp [hi]) ?_))
    exact Runs.trace_eq (Runs.nil _) (by simp [slotE, Nat.add_assoc])
  · simp only [hi, ite_false]
    obtain ⟨ad, had, r⟩ := run_elemAddr (I := I) (d := d) (j := 0) (stk := stk)
      (jc := .local_get idx :: .i64_const 0 :: inCap cap ++ [.select])
      (m := m) (t := t) hl (Runs.local_get hidx (Runs.i64_const ((run_inCap hidx hc).append
        (Runs.select' (v := .i64 0) (by simp [hi]) (Runs.nil _)))))
    replace had := had (by simp; omega)
    have hea : ad.toNat + (word o).offset = base.toNat + (o + 8 * 0) := by
      simp only [word]; simp at had; omega
    refine r.append (Runs.i64_load (by rw [hea]; omega) ?_)
    rw [hea]
    refine Runs.i64_const ((run_inCap hidx hc).append
      (Runs.select' (v := .i64 0) (by simp [hi]) ?_))
    exact Runs.nil _

end

/-! ## Statements -/

/-- What the simulation proves of `code`, the code of `s` at loop nesting depth `depth`. -/
def SimSL (I : Inst) (d : Nat) (L : Layout) (base : UInt32) (depth : Nat) (s : Stmt)
    (code : List Instr) : Prop :=
  ∀ (σ : CT.State) (stk : List Val) (ls lv : Array Val) (m : Mem) (t : List Event),
    LocOK base ls → VarsL L σ lv → Enc (arrsOnly L) base σ m → base.toNat + L.size ≤ m.size →
    ∃ m', Keep L base 0 m m' ∧
      (fits L s σ = true → Enc (arrsOnly L) base (run s σ) m' ∧
        ∃ ls' lv', LocOK base ls' ∧ VarsL L (run s σ) lv' ∧ HidKeep L depth lv lv' ∧
          Runs I d code ⟨stk, ls ++ lv, m, t⟩ ⟨stk, ls' ++ lv', m', t ++ STb L base s σ⟩ .normal) ∧
      (fits L s σ = false → ∃ stk' l',
        Runs I d code ⟨stk, ls ++ lv, m, t⟩ ⟨stk', l', m', t ++ STb L base s σ⟩
          (.trap .unreachable))

section
variable {I : Inst} {d : Nat} {L : Layout} {base : UInt32}
  (hL : LayoutWF L) (h32 : base.toNat + L.size ≤ 2 ^ 32)
include hL

theorem simSL_assign {x : Var} {e : Exp} {depth : Nat} {code : List Instr}
    (hc : compileSL L depth (.assign x e) = .ok code) :
    SimSL I d L base depth (.assign x e) code := by
  intro σ stk ls lv m t hl hv hE hm
  obtain ⟨ce, n, hce, hn, rfl⟩ := compileSL_assign hc
  obtain ⟨k, hk, rfl⟩ := varLocal_ok hn
  obtain ⟨l₁, hl₁, -, r₁⟩ := simEL (I := I) (d := d) (m := m) hce hl hv stk t
  refine ⟨m, Keep.refl _ _, fun _ => ⟨hE.set_var x _, l₁, _, hl₁, hv.set_var hL hk _,
    HidKeep.set_var hL hk _, ?_⟩, fun h => by simp [fits] at h⟩
  exact Runs.trace_eq (r₁.append (Runs.set_lv hl₁.1 (hv.lt hL hk) (Runs.nil _))) (by simp [STb])

theorem simSL_declassify {x : Var} {e : Exp} {depth : Nat} {code : List Instr}
    (hc : compileSL L depth (.declassify x e) = .ok code) :
    SimSL I d L base depth (.declassify x e) code := by
  intro σ stk ls lv m t hl hv hE hm
  obtain ⟨ce, n, hce, hn, rfl⟩ := compileSL_declassify hc
  obtain ⟨k, hk, rfl⟩ := varLocal_ok hn
  obtain ⟨l₁, hl₁, -, r₁⟩ := simEL (I := I) (d := d) (m := m) hce hl hv stk t
  refine ⟨m, Keep.refl _ _, fun _ => ⟨hE.set_var x _, l₁, _, hl₁, hv.set_var hL hk _,
    HidKeep.set_var hL hk _, ?_⟩, fun h => by simp [fits] at h⟩
  exact Runs.trace_eq (r₁.append (Runs.set_lv hl₁.1 (hv.lt hL hk) (Runs.nil _))) (by simp [STb])

include h32 in
theorem simSL_load {x : Var} {a : Arr} {i : Exp} {depth : Nat} {code : List Instr}
    (hc : compileSL L depth (.load x a i) = .ok code) :
    SimSL I d L base depth (.load x a i) code := by
  intro σ stk ls lv m t hl hv hE hm
  obtain ⟨o, cap, ci, n, ha, hci, hn, rfl⟩ := compileSL_load hc
  obtain ⟨ha, had⟩ := arrInfo_ok' ha
  obtain ⟨k, hk, rfl⟩ := varLocal_ok hn
  obtain ⟨l₁, hl₁, -, r₁⟩ := simEL (I := I) (d := d) (m := m) hci hl hv stk t
  have hl₂ := hl₁.set (k := 1) (by omega) (by omega) (eval σ i)
  have hidx : (l₁.set! 1 (.i64 (eval σ i)))[1]? = some (.i64 (eval σ i)) :=
    getElem?_set!_self _ (hl₁.lt (by omega))
  have r₂ := run_loadAt' (I := I) (d := d) (L := arrsOnly L) (stk := stk) (t := t ++ ETL σ i)
    (arrsOnly_wf hL) ha hl₂ hidx hE hm h32
  refine ⟨m, Keep.refl _ _, fun _ => ⟨hE.set_var x _, _, _, hl₂, hv.set_var hL hk _,
    HidKeep.set_var hL hk _, ?_⟩, fun h => by simp [fits] at h⟩
  exact Runs.trace_eq (((r₁.append (Runs.set_ls (hl₁.lt (k := 1) (by omega)) (Runs.nil _))).append
    (r₂.lift lv hl₂ (locL_loadAt o cap))).append
    (Runs.set_lv hl₂.1 (hv.lt hL hk) (Runs.nil _))) (by simp [STb, had])

include h32 in
theorem simSL_store {a : Arr} {i e : Exp} {depth : Nat} {code : List Instr}
    (hc : compileSL L depth (.store a i e) = .ok code) :
    SimSL I d L base depth (.store a i e) code := by
  intro σ stk ls lv m t hl hv hE hm
  obtain ⟨o, cap, ci, ce, ha, hci, hce, rfl⟩ := compileSL_store hc
  obtain ⟨ha, had⟩ := arrInfo_ok' ha
  have ho := hL.arr_in a o cap ha
  have hh := hL.hidden_le
  have hcap : cap < 2 ^ 64 := by omega
  obtain ⟨l₁, hl₁, -, r₁⟩ := simEL (I := I) (d := d) (m := m) hci hl hv stk t
  have hl₂ := hl₁.set (k := 1) (by omega) (by omega) (eval σ i)
  have hidx : (l₁.set! 1 (.i64 (eval σ i)))[1]? = some (.i64 (eval σ i)) :=
    getElem?_set!_self _ (hl₁.lt (by omega))
  obtain ⟨ad, had', r₂⟩ := run_elemAddr (I := I) (d := d) (jc := [.local_get idx])
    (j := eval σ i) (stk := stk) (m := m) (t := t ++ ETL σ i) hl₂
    (Runs.local_get hidx (Runs.nil _))
  obtain ⟨l₃, hl₃, h₃, r₃⟩ := simEL (I := I) (d := d) (m := m) hce hl₂ hv (.i32 ad :: stk)
    (t ++ ETL σ i)
  rw [hidx] at h₃
  have h₃' : (l₃ ++ lv)[1]? = some (.i64 (eval σ i)) := by
    rw [get_ls (hl₃.lt (by omega))]; exact h₃
  have hfit : fits L (.store a i e) σ = decide ((eval σ i).toNat < cap) := by simp [fits, ha]
  have pre : Runs I d (ci ++ [.local_set idx] ++ elemAddr [.local_get idx] ++ ce)
      ⟨stk, ls ++ lv, m, t⟩ ⟨.i64 (eval σ e) :: .i32 ad :: stk, l₃ ++ lv, m,
        t ++ ETL σ i ++ ETL σ e⟩ .normal :=
    ((r₁.append (Runs.set_ls (hl₁.lt (k := 1) (by omega)) (Runs.nil _))).append
      (r₂.lift lv hl₂ locL_elemAddr_idx)).append r₃
  have hrel := relop_ge_u_cap (iv := eval σ i) hcap
  have hST : STb L base (.store a i e) σ = ETL σ i ++ ETL σ e ++
      [.branch (decide (cap ≤ (eval σ i).toNat))] ++
      (if (eval σ i).toNat < cap then [slotE base (o + 8 * (eval σ i).toNat)] else []) := by
    simp [STb, had]
  by_cases hi : (eval σ i).toNat < cap
  · have hea : ad.toNat + (word o).offset = base.toNat + o + 8 * (eval σ i).toNat := by
      simp only [word]; rw [had' (by omega)]; omega
    have hb : ¬ cap ≤ (eval σ i).toNat := by omega
    rw [ite_eq_right hb] at hrel
    have tail : Runs I d [.local_get idx, .i64_const cap.toUInt64, .irel .i64 .ge_u,
        .if_ .none [.unreachable] [], .i64_store (word o)]
        ⟨.i64 (eval σ e) :: .i32 ad :: stk, l₃ ++ lv, m, t ++ ETL σ i ++ ETL σ e⟩
        ⟨stk, l₃ ++ lv, m.write (ad.toNat + (word o).offset) 8 (eval σ e),
          t ++ ETL σ i ++ ETL σ e ++ [.branch false] ++
            [.mem (ad.toNat + (word o).offset) 8]⟩ .normal :=
      Runs.local_get h₃' (Runs.i64_const (Runs.irel64 (Runs.if_false hrel
        (Runs.block (Or.inl rfl) (Runs.nil _)
          (Runs.i64_store (by rw [hea]; omega) (Runs.nil _))))))
    rw [hea] at tail
    refine ⟨_, Keep.write_elem hL (depth := 0) (by omega) ha hi _,
      fun _ => ⟨Enc.store (arrsOnly_wf hL) hE hm ha hi _, l₃, lv, hl₃, hv.store _ _ _,
        HidKeep.refl _ _, ?_⟩, fun h => by simp [hfit, hi] at h⟩
    refine Runs.trace_eq (pre.append tail) ?_
    rw [hST]
    simp only [hi, hb, decide_false, ite_true, slotE, List.append_assoc, List.cons_append,
      List.nil_append, Nat.add_assoc]
  · have hb : cap ≤ (eval σ i).toNat := by omega
    rw [ite_eq_left hb] at hrel
    have tail : Runs I d [.local_get idx, .i64_const cap.toUInt64, .irel .i64 .ge_u,
        .if_ .none [.unreachable] [], .i64_store (word o)]
        ⟨.i64 (eval σ e) :: .i32 ad :: stk, l₃ ++ lv, m, t ++ ETL σ i ++ ETL σ e⟩
        ⟨[], l₃ ++ lv, m, t ++ ETL σ i ++ ETL σ e ++ [.branch true]⟩
          (.trap .unreachable) :=
      Runs.local_get h₃' (Runs.i64_const (Runs.irel64 (Runs.if_true (by rw [hrel]; decide)
        (Runs.block_trap Runs.unreachable))))
    refine ⟨m, Keep.refl _ _, fun h => by simp [hfit, hi] at h, fun _ => ⟨[], l₃ ++ lv, ?_⟩⟩
    refine Runs.trace_eq (pre.append tail) ?_
    rw [hST]
    simp only [hi, hb, decide_true, ite_false, List.append_nil, List.append_assoc]

omit hL in
theorem simSL_seq {s t : Stmt} {depth : Nat} {cs ct : List Instr}
    (hs : SimSL I d L base depth s cs) (ht : SimSL I d L base depth t ct) :
    SimSL I d L base depth (.seq s t) (cs ++ ct) := by
  intro σ stk ls lv m tr hl hv hE hm
  obtain ⟨m₁, hk₁, hn₁, ht₁⟩ := hs σ stk ls lv m tr hl hv hE hm
  by_cases hf : fits L s σ = true
  · obtain ⟨hE₁, l₁, lv₁, hl₁, hv₁, hh₁, r₁⟩ := hn₁ hf
    obtain ⟨m₂, hk₂, hn₂, ht₂⟩ := ht (run s σ) stk l₁ lv₁ m₁ (tr ++ STb L base s σ) hl₁ hv₁ hE₁
      (by rw [hk₁.1]; exact hm)
    refine ⟨m₂, hk₁.trans hk₂, fun h => ?_, fun h => ?_⟩
    · simp only [fits, hf, Bool.true_and] at h
      obtain ⟨hE₂, l₂, lv₂, hl₂, hv₂, hh₂, r₂⟩ := hn₂ h
      exact ⟨hE₂, l₂, lv₂, hl₂, hv₂, hh₁.trans hh₂,
        Runs.trace_eq (r₁.append r₂) (by simp [STb, hf])⟩
    · simp only [fits, hf, Bool.true_and] at h
      obtain ⟨stk', l', r₂⟩ := ht₂ h
      exact ⟨stk', l', Runs.trace_eq (r₁.append r₂) (by simp [STb, hf])⟩
  · simp only [Bool.not_eq_true] at hf
    obtain ⟨stk', l', r₁⟩ := ht₁ hf
    refine ⟨m₁, hk₁, fun h => by simp [fits, hf] at h, fun _ => ⟨stk', l', ?_⟩⟩
    exact Runs.trace_eq (Runs.append_abrupt ct r₁ nofun) (by simp [STb, hf])

omit hL in
theorem simSL_ite {c : Exp} {s t : Stmt} {depth : Nat} {code : List Instr}
    (hc : compileSL L depth (.ite c s t) = .ok code)
    (hs : ∀ cs, compileSL L depth s = .ok cs → SimSL I d L base depth s cs)
    (ht : ∀ ct, compileSL L depth t = .ok ct → SimSL I d L base depth t ct) :
    SimSL I d L base depth (.ite c s t) code := by
  intro σ stk ls lv m tr hl hv hE hm
  obtain ⟨cc, cs, ct, hcc, hcs, hct, rfl⟩ := compileSL_ite hc
  obtain ⟨l₁, hl₁, -, r₁⟩ := simEL (I := I) (d := d) (m := m) hcc hl hv stk tr
  have hrel := Num.I64.relop_ne (eval σ c) 0
  by_cases hc0 : eval σ c ≠ 0
  · rw [ite_eq_right hc0] at hrel
    obtain ⟨m₂, hk₂, hn₂, ht₂⟩ :=
      hs cs hcs σ [] l₁ lv m (tr ++ ETL σ c ++ [.branch true]) hl₁ hv hE hm
    refine ⟨m₂, hk₂, fun h => ?_, fun h => ?_⟩
    · simp only [fits, hc0, ne_eq, not_false_eq_true, ite_true] at h
      obtain ⟨hE₂, l₂, lv₂, hl₂, hv₂, hh₂, r₂⟩ := hn₂ h
      refine ⟨by simp only [run, hc0, ne_eq, not_false_eq_true, ite_true]; exact hE₂, l₂, lv₂,
        hl₂, by simp only [run, hc0, ne_eq, not_false_eq_true, ite_true]; exact hv₂, hh₂, ?_⟩
      exact Runs.trace_eq (r₁.append (Runs.i64_const (Runs.irel64 (Runs.if_true
        (by rw [hrel]; decide) (Runs.block (Or.inl rfl) r₂ (Runs.nil _)))))) (by simp [STb, hc0])
    · simp only [fits, hc0, ne_eq, not_false_eq_true, ite_true] at h
      obtain ⟨stk', l', r₂⟩ := ht₂ h
      exact ⟨stk', l', Runs.trace_eq (r₁.append (Runs.i64_const (Runs.irel64 (Runs.if_true
        (by rw [hrel]; decide) (Runs.block_trap r₂))))) (by simp [STb, hc0])⟩
  · rw [ite_eq_left (Classical.not_not.mp hc0)] at hrel
    obtain ⟨m₂, hk₂, hn₂, ht₂⟩ :=
      ht ct hct σ [] l₁ lv m (tr ++ ETL σ c ++ [.branch false]) hl₁ hv hE hm
    refine ⟨m₂, hk₂, fun h => ?_, fun h => ?_⟩
    · simp only [fits, hc0, ite_false] at h
      obtain ⟨hE₂, l₂, lv₂, hl₂, hv₂, hh₂, r₂⟩ := hn₂ h
      refine ⟨by simp only [run, hc0, ite_false]; exact hE₂, l₂, lv₂, hl₂,
        by simp only [run, hc0, ite_false]; exact hv₂, hh₂, ?_⟩
      exact Runs.trace_eq (r₁.append (Runs.i64_const (Runs.irel64 (Runs.if_false hrel
        (Runs.block (Or.inl rfl) r₂ (Runs.nil _)))))) (by simp [STb, hc0])
    · simp only [fits, hc0, ite_false] at h
      obtain ⟨stk', l', r₂⟩ := ht₂ h
      exact ⟨stk', l', Runs.trace_eq (r₁.append (Runs.i64_const (Runs.irel64 (Runs.if_false hrel
        (Runs.block_trap r₂))))) (by simp [STb, hc0])⟩

end

end WasmProof
