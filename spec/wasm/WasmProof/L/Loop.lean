import WasmProof.L.Sim
import WasmProof.Loop

/-!
# The second emitter: loops, and the simulation for every statement

A loop at nesting depth `depth` keeps its state in the three hidden locals of that depth
(`hidK L depth j`): the lower bound, the count and the counter of a `for` loop, or the fuel
left of a `while` loop. The body, compiled at the next depth, keeps them (`HidKeep`).
`loop_iterL` and `whl_iterL` follow the iterations by induction on how many are left;
`simSL_loop` and `simSL_whl` add the code before the loop. `simSL` puts all the cases together
by induction on the statement.
-/

namespace WasmProof

open Wasm WasmEmit CT

/-- The slot locals after the code of a `for` loop before its `block`. -/
def initLv (L : Layout) (depth : Nat) (lv : Array Val) (lo hi : UInt64) : Array Val :=
  (((lv.set! (hidK L depth 0) (.i64 lo)).set! (hidK L depth 1) (.i64 hi)).set! (hidK L depth 1)
    (.i64 (if lo ≤ hi then hi - lo else 0))).set! (hidK L depth 2) (.i64 0)

section
variable {I : Inst} {d : Nat} {L : Layout} {base : UInt32}
  (hL : LayoutWF L) (h32 : base.toNat + L.size ≤ 2 ^ 32)
include hL

omit hL in
theorem hidK_lt {σ : CT.State} {lv : Array Val} (hv : VarsL L σ lv) {depth j : Nat}
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) (hj : j < 3) : hidK L depth j < lv.size := by
  rw [hv.1]; simp only [hidK]; omega

/-- A variable's local is not a hidden local. -/
theorem slot_ne_hidK {x : Var} {k : Nat} (hx : L.slots[x]? = some k) (depth j : Nat) :
    k ≠ hidK L depth j := by
  have := hL.slot_lt x k hx; simp only [hidK]; omega

/-! ## `for` loops -/

omit hL in
/-- The slot locals after the code of a `for` loop before its `block`: the lower bound, the
count and the counter 0 in the loop's hidden locals. -/
theorem initLv_def (depth : Nat) (lv : Array Val) (lo hi : UInt64) :
    initLv L depth lv lo hi = (((lv.set! (hidK L depth 0) (.i64 lo)).set! (hidK L depth 1)
      (.i64 hi)).set! (hidK L depth 1) (.i64 (if lo ≤ hi then hi - lo else 0))).set!
      (hidK L depth 2) (.i64 0) := rfl

/-- The iterations of a `for` loop, `n` of them left from iteration `k`. -/
theorem loop_iterL {depth : Nat} {i : Var} {ki : Nat} (hki : L.slots[i]? = some ki)
    {b : Stmt} {cb : List Instr} (hb : SimSL I d L base (depth + 1) b cb)
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) (lo N : UInt64) :
    ∀ (n k : Nat) (σ : CT.State) (ls lv : Array Val) (m : Mem) (t : List Event),
    k + n = N.toNat → LocOK base ls → VarsL L σ lv → Enc (arrsOnly L) base σ m →
    base.toNat + L.size ≤ m.size →
    lv[hidK L depth 0]? = some (.i64 lo) → lv[hidK L depth 1]? = some (.i64 N) →
    lv[hidK L depth 2]? = some (.i64 k.toUInt64) →
    ∃ m', Keep L base 0 m m' ∧
      (loopFits (fits L b) (run b) i lo n k σ = true →
        Enc (arrsOnly L) base (runLoop (run b) i lo n k σ) m' ∧
        ∃ ls' lv', LocOK base ls' ∧ VarsL L (runLoop (run b) i lo n k σ) lv' ∧
          HidKeep L depth lv lv' ∧
          Runs I d [.loop .none (loopTopL (hiddenLocal L depth 0) (hiddenLocal L depth 1)
              (hiddenLocal L depth 2) (slotLocal ki) ++ cb ++ loopNextL (hiddenLocal L depth 2))]
            ⟨[], ls ++ lv, m, t⟩
            ⟨[], ls' ++ lv', m', t ++ loopTrL (STb L base b) (fits L b) (run b) i lo n k σ⟩
            (.br 0)) ∧
      (loopFits (fits L b) (run b) i lo n k σ = false → ∃ stk' l',
        Runs I d [.loop .none (loopTopL (hiddenLocal L depth 0) (hiddenLocal L depth 1)
            (hiddenLocal L depth 2) (slotLocal ki) ++ cb ++ loopNextL (hiddenLocal L depth 2))]
          ⟨[], ls ++ lv, m, t⟩
          ⟨stk', l', m', t ++ loopTrL (STb L base b) (fits L b) (run b) i lo n k σ⟩
          (.trap .unreachable)) := by
  have hN := N.toNat_lt
  intro n
  induction n with
  | zero =>
    intro k σ ls lv m t hkn hl hv hE hm h0 h1 h2
    have hkN : N ≤ k.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, toNat_toUInt64 (by omega)]; omega
    refine ⟨m, Keep.refl _ _, fun _ => ⟨hE, ls, lv, hl, hv, HidKeep.refl _ _, ?_⟩,
      fun h => by simp [loopFits] at h⟩
    refine Runs.loop_br ?_
    have r := Runs.get_lv (I := I) (d := d) (s := []) (m := m) (t := t) hl.1 h2
      (Runs.get_lv hl.1 h1 (Runs.irel64 (op := .ge_u) (Runs.br_if_taken (n := 1) (is := [])
        (by rw [Num.I64.relop_ge_u, ite_eq_left hkN]; decide))))
    exact Runs.trace_eq (((r.append_abrupt [.local_get (hiddenLocal L depth 0),
      .local_get (hiddenLocal L depth 2), i64op .add, .local_set (slotLocal ki)] nofun).append_abrupt
      cb nofun).append_abrupt (loopNextL (hiddenLocal L depth 2)) nofun) (by simp [loopTrL])
  | succ n ih =>
    intro k σ ls lv m t hkn hl hv hE hm h0 h1 h2
    have hk64 : k < 2 ^ 64 := by omega
    have hkN : ¬ N ≤ k.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, toNat_toUInt64 hk64]; omega
    have hv₁ := hv.set_var hL hki (lo + k.toUInt64)
    have rtop : Runs I d (loopTopL (hiddenLocal L depth 0) (hiddenLocal L depth 1)
        (hiddenLocal L depth 2) (slotLocal ki)) ⟨[], ls ++ lv, m, t⟩
        ⟨[], ls ++ lv.set! ki (.i64 (lo + k.toUInt64)), m, t ++ [.branch false]⟩ .normal :=
      Runs.get_lv hl.1 h2 (Runs.get_lv hl.1 h1 (Runs.irel64 (op := .ge_u) (Runs.br_if_not' (n := 1)
        (by rw [Num.I64.relop_ge_u, ite_eq_right hkN]) (Runs.get_lv hl.1 h0 (Runs.get_lv hl.1 h2
          (Runs.ibin64 rfl (Num.I64.binop_add _ _) (Runs.set_lv hl.1 (hv.lt hL hki)
            (Runs.nil _))))))))
    obtain ⟨m₂, hk₂, hn₂, ht₂⟩ := hb (σ.set i (lo + k.toUInt64)) [] ls
      (lv.set! ki (.i64 (lo + k.toUInt64))) m (t ++ [.branch false]) hl hv₁ (hE.set_var i _) hm
    have hm₂ : base.toNat + L.size ≤ m₂.size := by rw [hk₂.1]; exact hm
    by_cases hf : fits L b (σ.set i (lo + k.toUInt64)) = true
    · obtain ⟨hE₂, l₂, lv₂, hl₂, hv₂, hh₂, r₂⟩ := hn₂ hf
      have hr : ∀ j, j < 3 → lv₂[hidK L depth j]? = lv[hidK L depth j]? := fun j hj => by
        rw [hh₂ (hidK L depth j) (by simp only [hidK]; omega) (by simp only [hidK]; omega),
          getElem?_set!_ne _ (slot_ne_hidK hL hki depth j)]
      have rnext : Runs I d (loopNextL (hiddenLocal L depth 2))
          ⟨[], l₂ ++ lv₂, m₂, t ++ [.branch false] ++ STb L base b (σ.set i (lo + k.toUInt64))⟩
          ⟨[], l₂ ++ lv₂.set! (hidK L depth 2) (.i64 (k + 1).toUInt64), m₂,
            t ++ [.branch false] ++ STb L base b (σ.set i (lo + k.toUInt64))⟩ (.br 0) := by
        have r := Runs.get_lv (I := I) (d := d) (s := []) (m := m₂)
          (t := t ++ [.branch false] ++ STb L base b (σ.set i (lo + k.toUInt64))) hl₂.1
          ((hr 2 (by omega)).trans h2)
          (Runs.i64_const (c := 1) (Runs.ibin64 rfl (Num.I64.binop_add _ _)
            (Runs.set_lv (k := hidK L depth 2) hl₂.1 (hidK_lt hv₂ hd (j := 2) (by omega))
              (Runs.br (I := I) (d := d) (n := 0) (is := [])))))
        rw [succ_toUInt64] at r
        exact r
      have hv₃ := hv₂.set_hid hL (k := hidK L depth 2) (by simp only [hidK]; omega)
        (by simp only [hidK]; omega) (k + 1).toUInt64
      obtain ⟨m', hk', hn', ht'⟩ := ih (k + 1) (run b (σ.set i (lo + k.toUInt64))) l₂
        (lv₂.set! (hidK L depth 2) (.i64 (k + 1).toUInt64)) m₂ _ (by omega) hl₂ hv₃ hE₂ hm₂
        (by rw [getElem?_set!_ne _ (by simp only [hidK]; omega), hr 0 (by omega)]; exact h0)
        (by rw [getElem?_set!_ne _ (by simp only [hidK]; omega), hr 1 (by omega)]; exact h1)
        (getElem?_set!_self _ (hidK_lt hv₂ hd (j := 2) (by omega)))
      have hbody := rtop.append (r₂.append rnext)
      have hh : HidKeep L depth lv (lv₂.set! (hidK L depth 2) (.i64 (k + 1).toUInt64)) :=
        ((HidKeep.set_var hL hki _).trans (hh₂.mono (by omega))).trans
          (HidKeep.set_hid (by simp only [hidK]; omega) _)
      refine ⟨m', hk₂.trans hk', fun h => ?_, fun h => ?_⟩
      · simp only [loopFits, hf, Bool.true_and] at h
        obtain ⟨hE', l', lv', hl', hv', hh', r'⟩ := hn' h
        exact ⟨hE', l', lv', hl', hv', hh.trans hh',
          Runs.trace_eq (Runs.loop_again hbody r') (by simp [loopTrL, hf])⟩
      · simp only [loopFits, hf, Bool.true_and] at h
        obtain ⟨stk', l', r'⟩ := ht' h
        exact ⟨stk', l', Runs.trace_eq (Runs.loop_again hbody r') (by simp [loopTrL, hf])⟩
    · simp only [Bool.not_eq_true] at hf
      obtain ⟨stk', l', r₂⟩ := ht₂ hf
      refine ⟨m₂, hk₂, fun h => by simp [loopFits, hf] at h, fun _ => ⟨stk', l', ?_⟩⟩
      exact Runs.trace_eq (Runs.loop_trap (rtop.append (r₂.append_abrupt _ nofun)))
        (by simp [loopTrL, hf])

theorem simSL_loop {i : Var} {lo hi : Exp} {b : Stmt} {depth : Nat} {code : List Instr}
    (hc : compileSL L depth (.loop i lo hi b) = .ok code)
    (hb : ∀ cb, compileSL L (depth + 1) b = .ok cb → SimSL I d L base (depth + 1) b cb)
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) :
    SimSL I d L base depth (.loop i lo hi b) code := by
  intro σ stk ls lv m t hl hv hE hm
  obtain ⟨xi, clo, chi, cb, hxi, hclo, hchi, hcb, rfl⟩ := compileSL_loop hc
  obtain ⟨ki, hki, rfl⟩ := varLocal_ok hxi
  have hlt : ∀ j, j < 3 → hidK L depth j < lv.size := fun j hj => hidK_lt hv hd hj
  have hge : ∀ j, L.hidden ≤ hidK L depth j := fun j => by simp only [hidK]; omega
  have hn : ∀ j, j < 3 → hidK L depth j < L.nslots := fun j hj => by simp only [hidK]; omega
  have hne : ∀ j j', j ≠ j' → hidK L depth j ≠ hidK L depth j' := fun j j' h => by
    simp only [hidK]; omega
  -- the lower bound
  obtain ⟨l₁, hl₁, -, r₁⟩ := simEL (I := I) (d := d) (m := m) hclo hl hv stk t
  have hv₁ := hv.set_hid hL (hge 0) (hn 0 (by omega)) (eval σ lo)
  -- the upper bound
  obtain ⟨l₂, hl₂, -, r₂⟩ := simEL (I := I) (d := d) (m := m) hchi hl₁ hv₁ stk (t ++ ETL σ lo)
  have hs₁ : (lv.set! (hidK L depth 0) (.i64 (eval σ lo))).size = lv.size := by simp
  have hv₂ := hv₁.set_hid hL (hge 1) (hn 1 (by omega)) (eval σ hi)
  have hs₂ : ((lv.set! (hidK L depth 0) (.i64 (eval σ lo))).set! (hidK L depth 1)
      (.i64 (eval σ hi))).size = lv.size := by simp
  have g0 : ((lv.set! (hidK L depth 0) (.i64 (eval σ lo))).set! (hidK L depth 1)
      (.i64 (eval σ hi)))[hidK L depth 0]? = some (.i64 (eval σ lo)) := by
    rw [getElem?_set!_ne _ (hne 1 0 (by omega)), getElem?_set!_self _ (hlt 0 (by omega))]
  have g1 : ((lv.set! (hidK L depth 0) (.i64 (eval σ lo))).set! (hidK L depth 1)
      (.i64 (eval σ hi)))[hidK L depth 1]? = some (.i64 (eval σ hi)) :=
    getElem?_set!_self _ (by rw [hs₁]; exact hlt 1 (by omega))
  -- the count
  have hsel : (if Num.I64.relop .ge_u (eval σ hi) (eval σ lo) != 0
      then Val.i64 (eval σ hi - eval σ lo) else Val.i64 0) =
      .i64 (if eval σ lo ≤ eval σ hi then eval σ hi - eval σ lo else 0) := by
    rw [Num.I64.relop_ge_u]; by_cases h : eval σ lo ≤ eval σ hi <;> simp [h]
  have rinit : Runs I d (loopInitL (hiddenLocal L depth 0) (hiddenLocal L depth 1)
      (hiddenLocal L depth 2) clo chi) ⟨stk, ls ++ lv, m, t⟩
      ⟨stk, l₂ ++ initLv L depth lv (eval σ lo) (eval σ hi), m, t ++ ETL σ lo ++ ETL σ hi⟩
      .normal := by
    have r := (((r₁.append (Runs.set_lv (k := hidK L depth 0) hl₁.1 (hlt 0 (by omega))
      (Runs.nil _))).append r₂).append
      (Runs.set_lv (k := hidK L depth 1) hl₂.1 (by rw [hs₁]; exact hlt 1 (by omega))
        (Runs.nil _))).append
      (Runs.get_lv hl₂.1 g1 (Runs.get_lv hl₂.1 g0 (Runs.ibin64 rfl (Num.I64.binop_sub _ _)
        (Runs.i64_const (c := 0) (Runs.get_lv hl₂.1 g1 (Runs.get_lv hl₂.1 g0 (Runs.irel64
          (Runs.select' hsel (Runs.set_lv (k := hidK L depth 1) hl₂.1
            (by rw [hs₂]; exact hlt 1 (by omega))
            (Runs.i64_const (c := 0) (Runs.set_lv (k := hidK L depth 2) hl₂.1
              (by simp only [Array.size_set!, hs₂]; exact hlt 2 (by omega))
              (Runs.nil _))))))))))))
    exact r
  have hv₄ : VarsL L σ (initLv L depth lv (eval σ lo) (eval σ hi)) :=
    (hv₂.set_hid hL (hge 1) (hn 1 (by omega)) _).set_hid hL (hge 2) (hn 2 (by omega)) 0
  obtain ⟨m', hk', hn', ht'⟩ := loop_iterL hL hki (hb cb hcb) hd (eval σ lo)
    (if eval σ lo ≤ eval σ hi then eval σ hi - eval σ lo else 0)
    (iters (eval σ lo) (eval σ hi)) 0 σ l₂ _ m _ (by rw [count_toNat]; simp [iters]) hl₂
    hv₄ hE hm
    (by simp only [initLv]
        rw [getElem?_set!_ne _ (hne 2 0 (by omega)), getElem?_set!_ne _ (hne 1 0 (by omega))]
        exact g0)
    (by simp only [initLv]
        rw [getElem?_set!_ne _ (hne 2 1 (by omega)),
          getElem?_set!_self _ (by rw [hs₂]; exact hlt 1 (by omega))])
    (by simp only [initLv]
        rw [getElem?_set!_self _ (by simp only [Array.size_set!, hs₂]; exact hlt 2 (by omega))]
        rfl)
  have hh : HidKeep L depth lv (initLv L depth lv (eval σ lo) (eval σ hi)) :=
    (((HidKeep.set_hid (by simp only [hidK]; omega) _).trans
      (HidKeep.set_hid (by simp only [hidK]; omega) _)).trans
      (HidKeep.set_hid (by simp only [hidK]; omega) _)).trans
      (HidKeep.set_hid (by simp only [hidK]; omega) _)
  refine ⟨m', hk', fun h => ?_, fun h => ?_⟩
  · simp only [fits] at h
    obtain ⟨hE', l', lv', hl', hv', hh', r'⟩ := hn' h
    exact ⟨hE', l', lv', hl', hv', hh.trans hh',
      Runs.trace_eq (rinit.append (Runs.block (Or.inr rfl) r' (Runs.nil _))) (by simp [STb])⟩
  · simp only [fits] at h
    obtain ⟨stk', l', r'⟩ := ht' h
    exact ⟨stk', l', Runs.trace_eq (rinit.append (Runs.block_trap r')) (by simp [STb])⟩

/-! ## `while` loops -/

/-- The rounds of a `while` loop, with `n` rounds of fuel left. -/
theorem whl_iterL {depth : Nat} {c : Exp} {cc : List Instr} (hcc : compileEL L c = .ok cc)
    {b : Stmt} {cb : List Instr} (hb : SimSL I d L base (depth + 1) b cb)
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) :
    ∀ (n : Nat) (σ : CT.State) (ls lv : Array Val) (m : Mem) (t : List Event),
    n < 2 ^ 64 → LocOK base ls → VarsL L σ lv → Enc (arrsOnly L) base σ m →
    base.toNat + L.size ≤ m.size → lv[hidK L depth 0]? = some (.i64 n.toUInt64) →
    ∃ m', Keep L base 0 m m' ∧
      (whileFits c (fits L b) (run b) n σ = true →
        Enc (arrsOnly L) base (runWhile c (run b) n σ) m' ∧
        ∃ ls' lv', LocOK base ls' ∧ VarsL L (runWhile c (run b) n σ) lv' ∧
          HidKeep L depth lv lv' ∧
          Runs I d [.loop .none (whlTopL (hiddenLocal L depth 0) cc ++ cb ++ [.br 0])]
            ⟨[], ls ++ lv, m, t⟩
            ⟨[], ls' ++ lv', m', t ++ whileTrL c (STb L base b) (fits L b) (run b) n σ⟩
            (.br 0)) ∧
      (whileFits c (fits L b) (run b) n σ = false → ∃ stk' l',
        Runs I d [.loop .none (whlTopL (hiddenLocal L depth 0) cc ++ cb ++ [.br 0])]
          ⟨[], ls ++ lv, m, t⟩
          ⟨stk', l', m', t ++ whileTrL c (STb L base b) (fits L b) (run b) n σ⟩
          (.trap .unreachable)) := by
  intro n
  induction n with
  | zero =>
    intro σ ls lv m t _ hl hv hE hm h0
    refine ⟨m, Keep.refl _ _, fun _ => ⟨hE, ls, lv, hl, hv, HidKeep.refl _ _, ?_⟩,
      fun h => by simp [whileFits] at h⟩
    refine Runs.loop_br ?_
    have r := Runs.get_lv (I := I) (d := d) (s := []) (m := m) (t := t) hl.1 h0
      (Runs.ieqz64 (Runs.br_if_taken (n := 1) (is := []) (by rw [Num.I64.eqz_eq]; decide)))
    exact Runs.trace_eq (((((r.append_abrupt [.local_get (hiddenLocal L depth 0), .i64_const 1,
      i64op .sub, .local_set (hiddenLocal L depth 0)] nofun).append_abrupt cc nofun).append_abrupt
      [.ieqz .i64, .br_if 1] nofun).append_abrupt cb nofun).append_abrupt [.br 0] nofun)
      (by simp [whileTrL])
  | succ n ih =>
    intro σ ls lv m t hn hl hv hE hm h0
    have hz : (n + 1).toUInt64 ≠ 0 := by
      intro h
      have := congrArg UInt64.toNat h
      rw [toNat_toUInt64 hn] at this
      simp at this
    have hlt := hidK_lt hv hd (j := 0) (by omega)
    have hv₁ := hv.set_hid hL (k := hidK L depth 0) (by simp only [hidK]; omega)
      (by simp only [hidK]; omega) n.toUInt64
    have P : Runs I d [.local_get (hiddenLocal L depth 0), .ieqz .i64, .br_if 1,
        .local_get (hiddenLocal L depth 0), .i64_const 1, i64op .sub,
        .local_set (hiddenLocal L depth 0)]
        ⟨[], ls ++ lv, m, t⟩
        ⟨[], ls ++ lv.set! (hidK L depth 0) (.i64 n.toUInt64), m, t ++ [.branch false]⟩
        .normal := by
      have r := Runs.get_lv (I := I) (d := d) (s := []) (m := m) (t := t) hl.1 h0
        (Runs.ieqz64 (Runs.br_if_not' (n := 1) (by rw [Num.I64.eqz_eq, ite_eq_right hz])
          (Runs.get_lv hl.1 h0 (Runs.i64_const (c := 1) (Runs.ibin64 rfl (Num.I64.binop_sub _ _)
            (Runs.set_lv hl.1 hlt (Runs.nil _)))))))
      rw [pred_toUInt64] at r
      exact r
    obtain ⟨l₁, hl₁, -, rc⟩ := simEL (I := I) (d := d) (m := m) hcc hl hv₁ []
      (t ++ [.branch false])
    have PC := P.append rc
    by_cases hc0 : eval σ c = 0
    · have hD : Num.I64.eqz (eval σ c) ≠ 0 := by rw [Num.I64.eqz_eq, hc0]; decide
      refine ⟨m, Keep.refl _ _, fun _ => ⟨by simpa [runWhile, hc0] using hE, l₁, _, hl₁,
        by simpa [runWhile, hc0] using hv₁, HidKeep.set_hid (by simp only [hidK]; omega) _, ?_⟩,
        fun h => by simp [whileFits, hc0] at h⟩
      refine Runs.loop_br ?_
      exact Runs.trace_eq (((PC.append (Runs.ieqz64 (Runs.br_if_taken (n := 1) (is := []) hD))).append_abrupt
        cb nofun).append_abrupt [.br 0] nofun) (by simp [whileTrL, hc0])
    · have hD : Num.I64.eqz (eval σ c) = 0 := by rw [Num.I64.eqz_eq, ite_eq_right hc0]
      have PCD := PC.append (Runs.ieqz64 (Runs.br_if_not' (n := 1) (is := []) hD (Runs.nil _)))
      obtain ⟨m₂, hk₂, hn₂, ht₂⟩ := hb σ [] l₁ (lv.set! (hidK L depth 0) (.i64 n.toUInt64)) m
        (t ++ [.branch false] ++ ETL σ c ++ [.branch false]) hl₁ hv₁ hE hm
      have hm₂ : base.toNat + L.size ≤ m₂.size := by rw [hk₂.1]; exact hm
      by_cases hf : fits L b σ = true
      · obtain ⟨hE₂, l₂, lv₂, hl₂, hv₂, hh₂, r₂⟩ := hn₂ hf
        obtain ⟨m', hk', hn', ht'⟩ := ih (run b σ) l₂ lv₂ m₂ _ (by omega) hl₂ hv₂ hE₂ hm₂
          (by rw [hh₂ _ (by simp only [hidK]; omega) (by simp only [hidK]; omega)]
              exact getElem?_set!_self _ hlt)
        have hbody := (PCD.append r₂).append (Runs.br (n := 0) (is := []))
        have hh : HidKeep L depth lv lv₂ :=
          (HidKeep.set_hid (by simp only [hidK]; omega) _).trans (hh₂.mono (by omega))
        refine ⟨m', hk₂.trans hk', fun h => ?_, fun h => ?_⟩
        · simp only [whileFits, hc0, hf, ne_eq, not_false_eq_true, ite_true, Bool.true_and] at h
          obtain ⟨hE', l', lv', hl', hv', hh', r'⟩ := hn' h
          exact ⟨by simpa [runWhile, hc0] using hE', l', lv', hl',
            by simpa [runWhile, hc0] using hv', hh.trans hh',
            Runs.trace_eq (Runs.loop_again hbody r') (by simp [whileTrL, hc0, hf])⟩
        · simp only [whileFits, hc0, hf, ne_eq, not_false_eq_true, ite_true, Bool.true_and] at h
          obtain ⟨stk', l', r'⟩ := ht' h
          exact ⟨stk', l', Runs.trace_eq (Runs.loop_again hbody r') (by simp [whileTrL, hc0, hf])⟩
      · simp only [Bool.not_eq_true] at hf
        obtain ⟨stk', l', r₂⟩ := ht₂ hf
        refine ⟨m₂, hk₂, fun h => by simp [whileFits, hc0, hf] at h, fun _ => ⟨stk', l', ?_⟩⟩
        exact Runs.trace_eq (Runs.loop_trap ((PCD.append r₂).append_abrupt _ nofun))
          (by simp [whileTrL, hc0, hf])

theorem simSL_whl {c : Exp} {fuel : Nat} {b : Stmt} {depth : Nat} {code : List Instr}
    (hc : compileSL L depth (.whl c fuel b) = .ok code)
    (hb : ∀ cb, compileSL L (depth + 1) b = .ok cb → SimSL I d L base (depth + 1) b cb)
    (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) :
    SimSL I d L base depth (.whl c fuel b) code := by
  intro σ stk ls lv m t hl hv hE hm
  obtain ⟨hf, cc, cb, hcc, hcb, rfl⟩ := compileSL_whl hc
  have hlt := hidK_lt hv hd (j := 0) (by omega)
  have hv₁ := hv.set_hid hL (k := hidK L depth 0) (by simp only [hidK]; omega)
    (by simp only [hidK]; omega) fuel.toUInt64
  obtain ⟨m', hk', hn', ht'⟩ := whl_iterL hL hcc (hb cb hcb) hd fuel σ ls
    (lv.set! (hidK L depth 0) (.i64 fuel.toUInt64)) m t hf hl hv₁ hE hm
    (getElem?_set!_self _ hlt)
  refine ⟨m', hk', fun h => ?_, fun h => ?_⟩
  · simp only [fits] at h
    obtain ⟨hE', l', lv', hl', hv', hh', r'⟩ := hn' h
    exact ⟨hE', l', lv', hl', hv', (HidKeep.set_hid (by simp only [hidK]; omega) _).trans hh',
      Runs.trace_eq (Runs.i64_const (Runs.set_lv hl.1 hlt (Runs.block (Or.inr rfl) r'
        (Runs.nil _)))) (by simp [STb])⟩
  · simp only [fits] at h
    obtain ⟨stk', l', r'⟩ := ht' h
    exact ⟨stk', l', Runs.trace_eq (Runs.i64_const (Runs.set_lv hl.1 hlt (Runs.block_trap r')))
      (by simp [STb])⟩

/-! ## Every statement -/

omit hL in
theorem simSL_skip {depth : Nat} {code : List Instr} (hc : compileSL L depth .skip = .ok code) :
    SimSL I d L base depth .skip code := by
  intro σ stk ls lv m t hl hv hE _
  rw [compileSL_skip hc]
  exact ⟨m, Keep.refl _ _, fun _ => ⟨hE, ls, lv, hl, hv, HidKeep.refl _ _,
    Runs.trace_eq (Runs.nil _) (by simp [STb])⟩, fun h => by simp [fits] at h⟩

include h32 in
/-- The simulation: the code of every statement does what `SimSL` says, when the hidden
locals of its loops fit in the layout. -/
theorem simSL : ∀ (s : Stmt) (depth : Nat) (code : List Instr),
    compileSL L depth s = .ok code → L.hidden + 3 * (depth + loopDepth s) ≤ L.nslots →
    SimSL I d L base depth s code
  | .skip, _, _, hc, _ => simSL_skip hc
  | .assign _ _, _, _, hc, _ => simSL_assign hL hc
  | .declassify _ _, _, _, hc, _ => simSL_declassify hL hc
  | .load _ _ _, _, _, hc, _ => simSL_load hL h32 hc
  | .store _ _ _, _, _, hc, _ => simSL_store hL h32 hc
  | .seq s t, depth, _, hc, hd => by
    obtain ⟨cs, ct, hcs, hct, rfl⟩ := compileSL_seq hc
    simp only [loopDepth] at hd
    exact simSL_seq (simSL s depth cs hcs (by omega)) (simSL t depth ct hct (by omega))
  | .ite _ s t, depth, _, hc, hd => by
    simp only [loopDepth] at hd
    exact simSL_ite hc (fun cs hcs => simSL s depth cs hcs (by omega))
      (fun ct hct => simSL t depth ct hct (by omega))
  | .loop _ _ _ b, depth, _, hc, hd => by
    simp only [loopDepth] at hd
    exact simSL_loop hL hc (fun cb hcb => simSL b (depth + 1) cb hcb (by omega)) (by omega)
  | .whl _ _ b, depth, _, hc, hd => by
    simp only [loopDepth] at hd
    exact simSL_whl hL hc (fun cb hcb => simSL b (depth + 1) cb hcb (by omega)) (by omega)

end

end WasmProof
