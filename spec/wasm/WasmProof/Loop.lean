import WasmProof.Stmt

/-!
# Loops, and the simulation for every statement

A loop at nesting depth `depth` keeps its state in the three hidden slots of that depth: the
lower bound, the count and the counter of a `for` loop, or the fuel left of a `while` loop.
The body, compiled at the next depth, keeps them (`Keep`). `loop_iter` and `whl_iter` follow
the iterations by induction on how many are left; `simS_loop` and `simS_whl` add the code
before the loop. `simS` puts all the cases together by induction on the statement.
-/

namespace WasmProof

open Wasm WasmEmit CT

theorem succ_toUInt64 (k : Nat) : k.toUInt64 + 1 = (k + 1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [Nat.toUInt64_eq, UInt64.toNat_add]

theorem pred_toUInt64 (n : Nat) : (n + 1).toUInt64 - 1 = n.toUInt64 := by
  rw [← succ_toUInt64]; simp

theorem toNat_toUInt64 {k : Nat} (h : k < 2 ^ 64) : k.toUInt64.toNat = k := by
  simp [Nat.toUInt64_eq, Nat.mod_eq_of_lt h]

theorem count_toNat (lo hi : UInt64) :
    (if lo ≤ hi then hi - lo else 0).toNat = hi.toNat - lo.toNat := by
  by_cases h : lo ≤ hi
  · simp only [h, ite_true]; rw [UInt64.toNat_sub_of_le _ _ h]
  · simp only [h, ite_false]; rw [UInt64.le_iff_toNat_le] at h; simp; omega

section
variable {I : Inst} {d : Nat} {L : Layout} {base : UInt32}

/-- `getSlot`, with the value read named. -/
theorem run_getSlot' {off : Nat} {stk : List Val} {l : Array Val} {m : Mem} {t : List Event}
    {w : UInt64} (hl : LocOK base l) (hb : base.toNat + off + 8 ≤ m.size)
    (hw : m.read (base.toNat + off) 8 = w) :
    Runs I d (getSlot off) ⟨stk, l, m, t⟩ ⟨.i64 w :: stk, l, m, t ++ [slotE base off]⟩ .normal :=
  hw ▸ run_getSlot hl hb

/-- The body of a loop at depth `depth` keeps the loop's hidden slots. -/
theorem Keep.hid {depth j : Nat} {m m' : Mem} (h : Keep L base (depth + 1) m m') (hj : j < 3) :
    m'.read (base.toNat + hiddenOff L depth j) 8 = m.read (base.toNat + hiddenOff L depth j) 8 :=
  h.2.2 _ (by omega) (by omega)

variable (hL : LayoutWF L) (h32 : base.toNat + L.size ≤ 2 ^ 32)
include hL

theorem hidden_in {m : Mem} (hm : base.toNat + L.size ≤ m.size) {depth j : Nat}
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) (hj : j < 3) :
    base.toNat + hiddenOff L depth j + 8 ≤ m.size := by
  have := hL.size_ge; simp only [hiddenOff]; omega

/-- A hidden slot after a write to a variable's slot. -/
theorem read_hidden_var {m : Mem} {v : Var} {k depth j : Nat} (hv : L.slots[v]? = some k)
    (w : UInt64) :
    (m.write (base.toNat + 8 * k) 8 w).read (base.toNat + hiddenOff L depth j) 8 =
      m.read (base.toNat + hiddenOff L depth j) 8 := by
  have := hL.slot_lt v k hv
  exact read_write_apart _ _ (by simp only [hiddenOff]; omega)

omit hL in
/-- A hidden slot after a write to another hidden slot. -/
theorem read_hidden_hidden {m : Mem} {depth j j' : Nat} (hj : j ≠ j') (w : UInt64) :
    (m.write (base.toNat + hiddenOff L depth j') 8 w).read (base.toNat + hiddenOff L depth j) 8 =
      m.read (base.toNat + hiddenOff L depth j) 8 :=
  read_write_apart _ _ (by simp only [hiddenOff]; omega)

theorem enc_hidden {σ : CT.State} {m : Mem} (hE : Enc L base σ m) {depth j : Nat}
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) (hj : j < 3) (w : UInt64) :
    Enc L base σ (m.write (base.toNat + hiddenOff L depth j) 8 w) :=
  Enc.hidden (k := L.hidden + 3 * depth + j) hL hE (by omega) (by omega) w

theorem keep_hidden {m : Mem} {depth j : Nat} (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots)
    (hj : j < 3) (w : UInt64) :
    Keep L base depth m (m.write (base.toNat + hiddenOff L depth j) 8 w) :=
  Keep.write_hidden (k := L.hidden + 3 * depth + j) hL (by omega) (by omega) w

/-! ## `for` loops -/

/-- The iterations of a `for` loop, `n` of them left from iteration `k`. -/
theorem loop_iter {depth : Nat} {i : Var} {ki : Nat} (hki : L.slots[i]? = some ki)
    {b : Stmt} {cb : List Instr} (hb : SimS I d L base (depth + 1) b cb)
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) (lo N : UInt64) :
    ∀ (n k : Nat) (σ : CT.State) (l : Array Val) (m : Mem) (t : List Event),
    k + n = N.toNat → LocOK base l → Enc L base σ m → base.toNat + L.size ≤ m.size →
    m.read (base.toNat + hiddenOff L depth 0) 8 = lo →
    m.read (base.toNat + hiddenOff L depth 1) 8 = N →
    m.read (base.toNat + hiddenOff L depth 2) 8 = k.toUInt64 →
    ∃ l' m', LocOK base l' ∧ Keep L base depth m m' ∧
      (loopFits (fits L b) (run b) i lo n k σ = true →
        Enc L base (runLoop (run b) i lo n k σ) m' ∧
        Runs I d [.loop .none (loopTop (hiddenOff L depth 0) (hiddenOff L depth 1)
            (hiddenOff L depth 2) (8 * ki) ++ cb ++ loopNext (hiddenOff L depth 2))]
          ⟨[], l, m, t⟩
          ⟨[], l', m', t ++ loopTr base (hiddenOff L depth 0) (hiddenOff L depth 1)
            (hiddenOff L depth 2) (8 * ki) (ST L base (depth + 1) b) (fits L b) (run b) i lo
            n k σ⟩ (.br 0)) ∧
      (loopFits (fits L b) (run b) i lo n k σ = false → ∃ stk',
        Runs I d [.loop .none (loopTop (hiddenOff L depth 0) (hiddenOff L depth 1)
            (hiddenOff L depth 2) (8 * ki) ++ cb ++ loopNext (hiddenOff L depth 2))]
          ⟨[], l, m, t⟩
          ⟨stk', l', m', t ++ loopTr base (hiddenOff L depth 0) (hiddenOff L depth 1)
            (hiddenOff L depth 2) (8 * ki) (ST L base (depth + 1) b) (fits L b) (run b) i lo
            n k σ⟩ (.trap .unreachable)) := by
  have hN := N.toNat_lt
  intro n
  induction n with
  | zero =>
    intro k σ l m t hkn hl hE hm h0 h1 h2
    have hkN : N ≤ k.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, toNat_toUInt64 (by omega)]; omega
    refine ⟨l, m, hl, Keep.refl _ _, fun _ => ⟨hE, ?_⟩, fun h => by simp [loopFits] at h⟩
    refine Runs.loop_br ?_
    have r := ((run_getSlot' (I := I) (d := d) (stk := []) (t := t) hl
      (hidden_in hL hm hd (j := 2) (by omega)) h2).append
      (run_getSlot' hl (hidden_in hL hm hd (j := 1) (by omega)) h1)).append
      (Runs.irel64 (op := .ge_u) (Runs.br_if_taken (n := 1) (is := [])
        (by rw [Num.I64.relop_ge_u, ite_eq_left hkN]; decide)))
    exact Runs.trace_eq ((r.append_abrupt _ nofun).append_abrupt _ nofun) (by simp [loopTr])
  | succ n ih =>
    intro k σ l m t hkn hl hE hm h0 h1 h2
    have hk64 : k < 2 ^ 64 := by omega
    have hkN : ¬ N ≤ k.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, toNat_toUInt64 hk64]; omega
    have hvar : base.toNat + 8 * ki + 8 ≤ m.size := slot_in hL hm (hL.slot_lt_n hki)
    have hE₁ := Enc.set hL hE hm hki (lo + k.toUInt64)
    have hm₁ : base.toNat + L.size ≤ (m.write (base.toNat + 8 * ki) 8 (lo + k.toUInt64)).size := by
      simpa using hm
    have rtop : Runs I d (loopTop (hiddenOff L depth 0) (hiddenOff L depth 1)
        (hiddenOff L depth 2) (8 * ki)) ⟨[], l, m, t⟩
        ⟨[], l, m.write (base.toNat + 8 * ki) 8 (lo + k.toUInt64),
          t ++ [slotE base (hiddenOff L depth 2), slotE base (hiddenOff L depth 1), .branch false,
            slotE base (hiddenOff L depth 0), slotE base (hiddenOff L depth 2),
            slotE base (8 * ki)]⟩ .normal := by
      have r := (((run_getSlot' (I := I) (d := d) (stk := []) (t := t) hl
        (hidden_in hL hm hd (j := 2) (by omega)) h2).append
        (run_getSlot' hl (hidden_in hL hm hd (j := 1) (by omega)) h1)).append
        (Runs.irel64 (op := .ge_u) (Runs.br_if_not' (n := 1)
          (by rw [Num.I64.relop_ge_u, ite_eq_right hkN]) (Runs.nil _)))).append
        (run_setSlot hl ((run_getSlot' hl (hidden_in hL hm hd (j := 0) (by omega)) h0).append
          ((run_getSlot' hl (hidden_in hL hm hd (j := 2) (by omega)) h2).append
            (Runs.ibin64 rfl (Num.I64.binop_add _ _) (Runs.nil _)))) hvar)
      exact Runs.trace_eq r (by simp)
    obtain ⟨l₂, m₂, hl₂, hk₂, hn₂, ht₂⟩ := hb (σ.set i (lo + k.toUInt64)) [] l
      (m.write (base.toNat + 8 * ki) 8 (lo + k.toUInt64))
      (t ++ [slotE base (hiddenOff L depth 2), slotE base (hiddenOff L depth 1), .branch false,
            slotE base (hiddenOff L depth 0), slotE base (hiddenOff L depth 2),
            slotE base (8 * ki)]) hl hE₁ hm₁
    have hkm₂ : Keep L base depth m m₂ := (Keep.write_var hL hki _).trans (hk₂.mono (by omega))
    have hm₂ : base.toNat + L.size ≤ m₂.size := by rw [hkm₂.1]; exact hm
    have hr : ∀ j, j < 3 → m₂.read (base.toNat + hiddenOff L depth j) 8 =
        m.read (base.toNat + hiddenOff L depth j) 8 := fun j hj =>
      (Keep.hid hk₂ hj).trans (read_hidden_var hL hki _)
    by_cases hf : fits L b (σ.set i (lo + k.toUInt64)) = true
    · obtain ⟨hE₂, r₂⟩ := hn₂ hf
      have rnext : Runs I d (loopNext (hiddenOff L depth 2))
          ⟨[], l₂, m₂, t ++ [slotE base (hiddenOff L depth 2), slotE base (hiddenOff L depth 1),
            .branch false, slotE base (hiddenOff L depth 0), slotE base (hiddenOff L depth 2),
            slotE base (8 * ki)] ++ ST L base (depth + 1) b (σ.set i (lo + k.toUInt64))⟩
          ⟨[], l₂, m₂.write (base.toNat + hiddenOff L depth 2) 8 (k + 1).toUInt64,
            t ++ [slotE base (hiddenOff L depth 2), slotE base (hiddenOff L depth 1),
            .branch false, slotE base (hiddenOff L depth 0), slotE base (hiddenOff L depth 2),
            slotE base (8 * ki)] ++ ST L base (depth + 1) b (σ.set i (lo + k.toUInt64)) ++
            [slotE base (hiddenOff L depth 2), slotE base (hiddenOff L depth 2)]⟩ (.br 0) := by
        have r := (run_setSlot hl₂ ((run_getSlot' (stk := [.i32 base])
          (t := t ++ [slotE base (hiddenOff L depth 2), slotE base (hiddenOff L depth 1),
            .branch false, slotE base (hiddenOff L depth 0), slotE base (hiddenOff L depth 2),
            slotE base (8 * ki)] ++ ST L base (depth + 1) b (σ.set i (lo + k.toUInt64)))
          hl₂ (hidden_in hL hm₂ hd (j := 2) (by omega))
          ((hr 2 (by omega)).trans h2)).append (Runs.i64_const (c := 1) (Runs.ibin64 rfl
            (Num.I64.binop_add _ _) (Runs.nil _)))) (hidden_in hL hm₂ hd (j := 2) (by omega))).append
          (Runs.br (I := I) (d := d) (n := 0) (is := []))
        rw [succ_toUInt64] at r
        exact Runs.trace_eq r (by simp)
      have hm₃ : base.toNat + L.size ≤
          (m₂.write (base.toNat + hiddenOff L depth 2) 8 (k + 1).toUInt64).size := by
        simpa using hm₂
      obtain ⟨l', m', hl', hk', hn', ht'⟩ := ih (k + 1) (run b (σ.set i (lo + k.toUInt64))) l₂
        (m₂.write (base.toNat + hiddenOff L depth 2) 8 (k + 1).toUInt64) _ (by omega) hl₂
        (enc_hidden hL hE₂ hd (by omega) _) hm₃
        (by rw [read_hidden_hidden (by omega), hr 0 (by omega)]; exact h0)
        (by rw [read_hidden_hidden (by omega), hr 1 (by omega)]; exact h1)
        (Mem.read_write_eight _ _ _ (hidden_in hL hm₂ hd (j := 2) (by omega)))
      have hbody := rtop.append (r₂.append rnext)
      refine ⟨l', m', hl', hkm₂.trans ((keep_hidden hL hd (by omega) _).trans hk'),
        fun h => ?_, fun h => ?_⟩
      · simp only [loopFits, hf, Bool.true_and] at h
        obtain ⟨hE', r'⟩ := hn' h
        exact ⟨hE', Runs.trace_eq (Runs.loop_again hbody r') (by simp [loopTr, hf])⟩
      · simp only [loopFits, hf, Bool.true_and] at h
        obtain ⟨stk', r'⟩ := ht' h
        exact ⟨stk', Runs.trace_eq (Runs.loop_again hbody r') (by simp [loopTr, hf])⟩
    · simp only [Bool.not_eq_true] at hf
      obtain ⟨stk', r₂⟩ := ht₂ hf
      refine ⟨l₂, m₂, hl₂, hkm₂, fun h => by simp [loopFits, hf] at h, fun _ => ⟨stk', ?_⟩⟩
      exact Runs.trace_eq (Runs.loop_trap (rtop.append (r₂.append_abrupt _ nofun)))
        (by simp [loopTr, hf])

theorem simS_loop {i : Var} {lo hi : Exp} {b : Stmt} {depth : Nat} {code : List Instr}
    (hc : compileS L depth (.loop i lo hi b) = .ok code)
    (hb : ∀ cb, compileS L (depth + 1) b = .ok cb → SimS I d L base (depth + 1) b cb)
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) :
    SimS I d L base depth (.loop i lo hi b) code := by
  intro σ stk l m t hl hE hm
  obtain ⟨offI, clo, chi, cb, hoff, hclo, hchi, hcb, rfl⟩ := compileS_loop hc
  obtain ⟨ki, hki, rfl, hdI⟩ := varOff_ok' hoff
  have hin : ∀ (m' : Mem) j, m'.size = m.size → j < 3 →
      base.toNat + hiddenOff L depth j + 8 ≤ m'.size := fun m' j he hj =>
    hidden_in hL (by rw [he]; exact hm) hd hj
  -- the lower bound
  obtain ⟨l₁, hl₁, -, r₁⟩ := simE (I := I) (d := d) hL hclo hl hE hm (.i32 base :: stk) t
  have hs₁ := run_setSlot hl r₁ (hin m 0 rfl (by omega))
  have hE₁ := enc_hidden hL hE hd (j := 0) (by omega) (eval σ lo)
  -- the upper bound
  obtain ⟨l₂, hl₂, -, r₂⟩ := simE (I := I) (d := d) hL hchi hl₁ hE₁ (by simpa using hm)
    (.i32 base :: stk) (t ++ ET L base σ lo ++ [slotE base (hiddenOff L depth 0)])
  have hs₂ := run_setSlot hl₁ r₂ (hin _ 1 (by simp) (by omega))
  have hE₂ := enc_hidden hL hE₁ hd (j := 1) (by omega) (eval σ hi)
  -- the count
  have hlo₂ : ((m.write (base.toNat + hiddenOff L depth 0) 8 (eval σ lo)).write
      (base.toNat + hiddenOff L depth 1) 8 (eval σ hi)).read
      (base.toNat + hiddenOff L depth 0) 8 = eval σ lo := by
    rw [read_hidden_hidden (by omega), Mem.read_write_eight _ _ _ (hin m 0 rfl (by omega))]
  have hhi₂ : ((m.write (base.toNat + hiddenOff L depth 0) 8 (eval σ lo)).write
      (base.toNat + hiddenOff L depth 1) 8 (eval σ hi)).read
      (base.toNat + hiddenOff L depth 1) 8 = eval σ hi :=
    Mem.read_write_eight _ _ _ (hin _ 1 (by simp) (by omega))
  have hsel : (if Num.I64.relop .ge_u (eval σ hi) (eval σ lo) != 0
      then Val.i64 (eval σ hi - eval σ lo) else Val.i64 0) =
      .i64 (if eval σ lo ≤ eval σ hi then eval σ hi - eval σ lo else 0) := by
    rw [Num.I64.relop_ge_u]; by_cases h : eval σ lo ≤ eval σ hi <;> simp [h]
  have hs₃ := run_setSlot (I := I) (d := d) hl₂ ((((((run_getSlot' (stk := .i32 base :: stk)
    (t := t ++ ET L base σ lo ++ [slotE base (hiddenOff L depth 0)] ++ ET L base σ hi ++
      [slotE base (hiddenOff L depth 1)]) hl₂
    (hin _ 1 (by simp) (by omega)) hhi₂).append (run_getSlot' hl₂ (hin _ 0 (by simp) (by omega))
      hlo₂)).append (Runs.ibin64 rfl (Num.I64.binop_sub _ _) (Runs.i64_const (Runs.nil _)))).append
    (run_getSlot' hl₂ (hin _ 1 (by simp) (by omega)) hhi₂)).append
    (run_getSlot' hl₂ (hin _ 0 (by simp) (by omega)) hlo₂)).append
      (Runs.irel64 (Runs.select' hsel (Runs.nil _)))) (hin _ 1 (by simp) (by omega))
  have hE₃ := enc_hidden hL hE₂ hd (j := 1) (by omega)
    (if eval σ lo ≤ eval σ hi then eval σ hi - eval σ lo else 0)
  -- the counter
  have hs₄ := run_setSlot (I := I) (d := d) (stk := stk) hl₂
    (Runs.i64_const (c := 0) (Runs.nil (I := I) (d := d) ⟨.i64 0 :: .i32 base :: stk, l₂,
      (((m.write (base.toNat + hiddenOff L depth 0) 8 (eval σ lo)).write
        (base.toNat + hiddenOff L depth 1) 8 (eval σ hi)).write (base.toNat + hiddenOff L depth 1) 8
        (if eval σ lo ≤ eval σ hi then eval σ hi - eval σ lo else 0)),
      t ++ ET L base σ lo ++ [slotE base (hiddenOff L depth 0)] ++ ET L base σ hi ++
      [slotE base (hiddenOff L depth 1)] ++ [slotE base (hiddenOff L depth 1)] ++
      [slotE base (hiddenOff L depth 0)] ++ [slotE base (hiddenOff L depth 1)] ++
      [slotE base (hiddenOff L depth 0)] ++ [slotE base (hiddenOff L depth 1)]⟩))
    (hin _ 2 (by simp) (by omega))
  have hE₄ := enc_hidden hL hE₃ hd (j := 2) (by omega) 0
  have rinit := ((hs₁.append hs₂).append hs₃).append hs₄
  have hkeep := (((keep_hidden (base := base) (depth := depth) (m := m) hL hd (j := 0) (by omega) (eval σ lo)).trans
    (keep_hidden hL hd (j := 1) (by omega) (eval σ hi))).trans
    (keep_hidden hL hd (j := 1) (by omega)
      (if eval σ lo ≤ eval σ hi then eval σ hi - eval σ lo else 0))).trans
    (keep_hidden hL hd (j := 2) (by omega) 0)
  obtain ⟨l', m', hl', hk', hn', ht'⟩ := loop_iter hL hki (hb cb hcb) hd (eval σ lo)
    (if eval σ lo ≤ eval σ hi then eval σ hi - eval σ lo else 0) (iters (eval σ lo) (eval σ hi))
    0 σ l₂ _ _ (by rw [count_toNat]; simp [iters]) hl₂ hE₄ (by rw [hkeep.1]; exact hm)
    (by rw [read_hidden_hidden (by omega), read_hidden_hidden (by omega), hlo₂])
    (by rw [read_hidden_hidden (by omega), Mem.read_write_eight _ _ _ (hin _ 1 (by simp)
      (by omega))])
    (Mem.read_write_eight _ _ _ (hin _ 2 (by simp) (by omega)))
  refine ⟨l', m', hl', hkeep.trans hk', fun h => ?_, fun h => ?_⟩
  · simp only [fits] at h
    obtain ⟨hE', r'⟩ := hn' h
    exact ⟨hE', Runs.trace_eq (rinit.append (Runs.block (Or.inr rfl) r' (Runs.nil _)))
      (by simp [ST, hdI])⟩
  · simp only [fits] at h
    obtain ⟨stk', r'⟩ := ht' h
    exact ⟨stk', Runs.trace_eq (rinit.append (Runs.block_trap r'))
      (by simp [ST, hdI])⟩

/-! ## `while` loops -/

/-- The rounds of a `while` loop, with `n` rounds of fuel left. -/
theorem whl_iter {depth : Nat} {c : Exp} {cc : List Instr} (hcc : compileE L c = .ok cc)
    {b : Stmt} {cb : List Instr} (hb : SimS I d L base (depth + 1) b cb)
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) :
    ∀ (n : Nat) (σ : CT.State) (l : Array Val) (m : Mem) (t : List Event),
    n < 2 ^ 64 → LocOK base l → Enc L base σ m → base.toNat + L.size ≤ m.size →
    m.read (base.toNat + hiddenOff L depth 0) 8 = n.toUInt64 →
    ∃ l' m', LocOK base l' ∧ Keep L base depth m m' ∧
      (whileFits c (fits L b) (run b) n σ = true →
        Enc L base (runWhile c (run b) n σ) m' ∧
        Runs I d [.loop .none (whlTop (hiddenOff L depth 0) cc ++ cb ++ [.br 0])] ⟨[], l, m, t⟩
          ⟨[], l', m', t ++ whileTr L base (hiddenOff L depth 0) c (ST L base (depth + 1) b)
            (fits L b) (run b) n σ⟩ (.br 0)) ∧
      (whileFits c (fits L b) (run b) n σ = false → ∃ stk',
        Runs I d [.loop .none (whlTop (hiddenOff L depth 0) cc ++ cb ++ [.br 0])] ⟨[], l, m, t⟩
          ⟨stk', l', m', t ++ whileTr L base (hiddenOff L depth 0) c (ST L base (depth + 1) b)
            (fits L b) (run b) n σ⟩ (.trap .unreachable)) := by
  intro n
  induction n with
  | zero =>
    intro σ l m t _ hl hE hm h0
    refine ⟨l, m, hl, Keep.refl _ _, fun _ => ⟨hE, ?_⟩, fun h => by simp [whileFits] at h⟩
    refine Runs.loop_br ?_
    have r := (run_getSlot' (I := I) (d := d) (stk := []) (t := t) hl
      (hidden_in hL hm hd (j := 0) (by omega)) h0).append
      (Runs.ieqz64 (Runs.br_if_taken (n := 1) (is := []) (by rw [Num.I64.eqz_eq]; decide)))
    exact Runs.trace_eq ((((((r.append_abrupt _ nofun).append_abrupt _ nofun).append_abrupt _
      nofun).append_abrupt _ nofun).append_abrupt cb nofun).append_abrupt [.br 0] nofun)
      (by simp [whileTr])
  | succ n ih =>
    intro σ l m t hn hl hE hm h0
    have hz : (n + 1).toUInt64 ≠ 0 := by
      intro h
      have := congrArg UInt64.toNat h
      rw [toNat_toUInt64 hn] at this
      simp at this
    have hin := hidden_in (j := 0) hL hm hd (by omega)
    have hE₁ := enc_hidden hL hE hd (j := 0) (by omega) n.toUInt64
    have hm₁ : base.toNat + L.size ≤
        (m.write (base.toNat + hiddenOff L depth 0) 8 n.toUInt64).size := by simpa using hm
    have P : Runs I d (getSlot (hiddenOff L depth 0) ++ [.ieqz .i64, .br_if 1] ++
        setSlot (hiddenOff L depth 0) (getSlot (hiddenOff L depth 0) ++ [.i64_const 1, i64op .sub]))
        ⟨[], l, m, t⟩ ⟨[], l, m.write (base.toNat + hiddenOff L depth 0) 8 n.toUInt64,
          t ++ [slotE base (hiddenOff L depth 0), .branch false, slotE base (hiddenOff L depth 0),
            slotE base (hiddenOff L depth 0)]⟩ .normal := by
      have r := ((run_getSlot' (I := I) (d := d) (stk := []) (t := t) hl hin h0).append
        (Runs.ieqz64 (Runs.br_if_not' (n := 1) (by rw [Num.I64.eqz_eq, ite_eq_right hz])
          (Runs.nil _)))).append
        (run_setSlot hl ((run_getSlot' hl hin h0).append (Runs.i64_const (c := 1)
          (Runs.ibin64 rfl (Num.I64.binop_sub _ _) (Runs.nil _)))) hin)
      rw [pred_toUInt64] at r
      exact Runs.trace_eq r (by simp)
    obtain ⟨l₁, hl₁, -, rc⟩ := simE (I := I) (d := d) hL hcc hl hE₁ hm₁ []
      (t ++ [slotE base (hiddenOff L depth 0), .branch false, slotE base (hiddenOff L depth 0),
        slotE base (hiddenOff L depth 0)])
    have PC := P.append rc
    by_cases hv : eval σ c = 0
    · have hD : Num.I64.eqz (eval σ c) ≠ 0 := by rw [Num.I64.eqz_eq, hv]; decide
      refine ⟨l₁, _, hl₁, keep_hidden hL hd (j := 0) (by omega) _,
        fun _ => ⟨by simpa [runWhile, hv] using hE₁, ?_⟩, fun h => by simp [whileFits, hv] at h⟩
      refine Runs.loop_br ?_
      exact Runs.trace_eq (((PC.append (Runs.ieqz64 (Runs.br_if_taken (n := 1) (is := []) hD))).append_abrupt
        cb nofun).append_abrupt [.br 0] nofun) (by simp [whileTr, hv])
    · have hD : Num.I64.eqz (eval σ c) = 0 := by rw [Num.I64.eqz_eq, ite_eq_right hv]
      have PCD := PC.append (Runs.ieqz64 (Runs.br_if_not' (n := 1) (is := []) hD (Runs.nil _)))
      obtain ⟨l₂, m₂, hl₂, hk₂, hn₂, ht₂⟩ := hb σ [] l₁
        (m.write (base.toNat + hiddenOff L depth 0) 8 n.toUInt64)
        (t ++ [slotE base (hiddenOff L depth 0), .branch false, slotE base (hiddenOff L depth 0),
          slotE base (hiddenOff L depth 0)] ++ ET L base σ c ++ [.branch false]) hl₁ hE₁ hm₁
      have hkm₂ : Keep L base depth m m₂ :=
        (keep_hidden hL hd (j := 0) (by omega) _).trans (hk₂.mono (by omega))
      have hm₂ : base.toNat + L.size ≤ m₂.size := by rw [hkm₂.1]; exact hm
      by_cases hf : fits L b σ = true
      · obtain ⟨hE₂, r₂⟩ := hn₂ hf
        obtain ⟨l', m', hl', hk', hn', ht'⟩ := ih (run b σ) l₂ m₂ _ (by omega) hl₂ hE₂ hm₂
          (by rw [Keep.hid hk₂ (j := 0) (by omega)]; exact Mem.read_write_eight _ _ _ hin)
        have hbody := (PCD.append r₂).append (Runs.br (n := 0) (is := []))
        refine ⟨l', m', hl', hkm₂.trans hk', fun h => ?_, fun h => ?_⟩
        · simp only [whileFits, hv, hf, ne_eq, not_false_eq_true, ite_true, Bool.true_and] at h
          obtain ⟨hE', r'⟩ := hn' h
          exact ⟨by simpa [runWhile, hv] using hE',
            Runs.trace_eq (Runs.loop_again hbody r') (by simp [whileTr, hv, hf])⟩
        · simp only [whileFits, hv, hf, ne_eq, not_false_eq_true, ite_true, Bool.true_and] at h
          obtain ⟨stk', r'⟩ := ht' h
          exact ⟨stk', Runs.trace_eq (Runs.loop_again hbody r') (by simp [whileTr, hv, hf])⟩
      · simp only [Bool.not_eq_true] at hf
        obtain ⟨stk', r₂⟩ := ht₂ hf
        refine ⟨l₂, m₂, hl₂, hkm₂, fun h => by simp [whileFits, hv, hf] at h, fun _ => ⟨stk', ?_⟩⟩
        exact Runs.trace_eq (Runs.loop_trap ((PCD.append r₂).append_abrupt _ nofun))
          (by simp [whileTr, hv, hf])

theorem simS_whl {c : Exp} {fuel : Nat} {b : Stmt} {depth : Nat} {code : List Instr}
    (hc : compileS L depth (.whl c fuel b) = .ok code)
    (hb : ∀ cb, compileS L (depth + 1) b = .ok cb → SimS I d L base (depth + 1) b cb)
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) :
    SimS I d L base depth (.whl c fuel b) code := by
  intro σ stk l m t hl hE hm
  obtain ⟨hf, cc, cb, hcc, hcb, rfl⟩ := compileS_whl hc
  have hin := hidden_in (j := 0) hL hm hd (by omega)
  have hs := run_setSlot (I := I) (d := d) (stk := stk) hl (Runs.i64_const (c := fuel.toUInt64)
    (Runs.nil (I := I) (d := d) ⟨.i64 fuel.toUInt64 :: .i32 base :: stk, l, m, t⟩)) hin
  obtain ⟨l', m', hl', hk', hn', ht'⟩ := whl_iter hL hcc (hb cb hcb) hd fuel σ l _
    (t ++ [slotE base (hiddenOff L depth 0)]) hf hl (enc_hidden hL hE hd (j := 0) (by omega) _)
    (by simpa using hm) (Mem.read_write_eight _ _ _ hin)
  refine ⟨l', m', hl', (keep_hidden hL hd (j := 0) (by omega) _).trans hk', fun h => ?_,
    fun h => ?_⟩
  · simp only [fits] at h
    obtain ⟨hE', r'⟩ := hn' h
    exact ⟨hE', Runs.trace_eq (hs.append (Runs.block (Or.inr rfl) r' (Runs.nil _)))
      (by simp [ST])⟩
  · simp only [fits] at h
    obtain ⟨stk', r'⟩ := ht' h
    exact ⟨stk', Runs.trace_eq (hs.append (Runs.block_trap r')) (by simp [ST])⟩

/-! ## Every statement -/

omit hL in
theorem simS_skip {depth : Nat} {code : List Instr} (hc : compileS L depth .skip = .ok code) :
    SimS I d L base depth .skip code := by
  intro σ stk l m t hl hE _
  rw [compileS_skip hc]
  exact ⟨l, m, hl, Keep.refl _ _, fun _ => ⟨hE, Runs.trace_eq (Runs.nil _) (by simp [ST])⟩,
    fun h => by simp [fits] at h⟩

include h32 in
/-- The simulation: the code of every statement does what `SimS` says, when the hidden slots
of its loops fit in the layout. -/
theorem simS : ∀ (s : Stmt) (depth : Nat) (code : List Instr),
    compileS L depth s = .ok code → L.hidden + 3 * (depth + loopDepth s) ≤ L.nslots →
    SimS I d L base depth s code
  | .skip, _, _, hc, _ => simS_skip hc
  | .assign _ _, _, _, hc, _ => simS_assign hL hc
  | .declassify _ _, _, _, hc, _ => simS_declassify hL hc
  | .load _ _ _, _, _, hc, _ => simS_load hL h32 hc
  | .store _ _ _, _, _, hc, hd => simS_store hL h32 hc (by simp [loopDepth] at hd; omega)
  | .seq s t, depth, _, hc, hd => by
    obtain ⟨cs, ct, hcs, hct, rfl⟩ := compileS_seq hc
    simp only [loopDepth] at hd
    exact simS_seq (simS s depth cs hcs (by omega)) (simS t depth ct hct (by omega))
  | .ite _ s t, depth, _, hc, hd => by
    simp only [loopDepth] at hd
    exact simS_ite hL hc (fun cs hcs => simS s depth cs hcs (by omega))
      (fun ct hct => simS t depth ct hct (by omega))
  | .loop _ _ _ b, depth, _, hc, hd => by
    simp only [loopDepth] at hd
    exact simS_loop hL hc (fun cb hcb => simS b (depth + 1) cb hcb (by omega)) (by omega)
  | .whl _ _ b, depth, _, hc, hd => by
    simp only [loopDepth] at hd
    exact simS_whl hL hc (fun cb hcb => simS b (depth + 1) cb hcb (by omega)) (by omega)

end

end WasmProof
