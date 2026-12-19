import WasmProof.Mulhi

/-!
# Expressions

`simE`: the code of an expression, run from a state whose block holds `σ`, pushes the
expression's value, adds `ET` to the trace, keeps local 0 (the block's address) and local 1
(`idx`), and leaves the memory alone. By induction on the expression, over `run_binOp`.

Also the address of an array word (`run_elemAddr`) and the load that gives 0 past the
capacity (`run_loadAt`).
-/

namespace WasmProof

open Wasm WasmEmit CT

theorem xor_ones (a : UInt64) : a ^^^ 0xffffffffffffffff = ~~~a := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_not]
  exact BitVec.xor_allOnes

section
variable {I : Inst} {d : Nat} {L : Layout} {base : UInt32}

theorem run_binOp (op : BinOp) {a b : UInt64} {stk : List Val} {l : Array Val} {m : Mem}
    {t : List Event} (hl : LocOK base l) :
    ∃ l', LocOK base l' ∧ l'[1]? = l[1]? ∧
      Runs I d (binOp op) ⟨.i64 b :: .i64 a :: stk, l, m, t⟩
        ⟨.i64 (op.apply a b) :: stk, l', m, t ++ opE op a b⟩ .normal := by
  cases op
  case mulhi =>
    obtain ⟨l', h1, h2, h3⟩ := run_mulhi (I := I) (d := d) (a := a) (b := b) (stk := stk)
      (m := m) (t := t) hl
    exact ⟨l', h1, h2, Runs.trace_eq h3 (by simp [opE])⟩
  case div =>
    exact run_divGuard (zero := [.i64_const 0]) hl rfl
      (fun hb => by rw [Num.I64.binop_div_u, ite_eq_right hb]; rfl)
      (fun hb _ _ _ => by
        subst hb; simp only [BinOp.apply, UInt64.div_zero]; exact Runs.i64_const (Runs.nil _))
  case mod =>
    exact run_divGuard (zero := [.local_get opA]) hl rfl
      (fun hb => by rw [Num.I64.binop_rem_u, ite_eq_right hb]; rfl)
      (fun hb _ h _ => by
        subst hb; simp only [BinOp.apply, UInt64.mod_zero]; exact Runs.local_get h (Runs.nil _))
  case add => exact ⟨l, hl, rfl, Runs.ibin64 rfl (Num.I64.binop_add a b) (Runs.trace_eq (Runs.nil _) (by simp [opE]))⟩
  case sub => exact ⟨l, hl, rfl, Runs.ibin64 rfl (Num.I64.binop_sub a b) (Runs.trace_eq (Runs.nil _) (by simp [opE]))⟩
  case mul => exact ⟨l, hl, rfl, Runs.ibin64 rfl (Num.I64.binop_mul a b) (Runs.trace_eq (Runs.nil _) (by simp [opE]))⟩
  case and => exact ⟨l, hl, rfl, Runs.ibin64 rfl (Num.I64.binop_and a b) (Runs.trace_eq (Runs.nil _) (by simp [opE]))⟩
  case or => exact ⟨l, hl, rfl, Runs.ibin64 rfl (Num.I64.binop_or a b) (Runs.trace_eq (Runs.nil _) (by simp [opE]))⟩
  case xor => exact ⟨l, hl, rfl, Runs.ibin64 rfl (Num.I64.binop_xor a b) (Runs.trace_eq (Runs.nil _) (by simp [opE]))⟩
  case shl => exact ⟨l, hl, rfl, Runs.ibin64 rfl (Num.I64.binop_shl a b) (Runs.trace_eq (Runs.nil _) (by simp [opE]))⟩
  case shr => exact ⟨l, hl, rfl, Runs.ibin64 rfl (Num.I64.binop_shr_u a b) (Runs.trace_eq (Runs.nil _) (by simp [opE]))⟩
  case sar => exact ⟨l, hl, rfl, Runs.ibin64 rfl (Num.I64.binop_shr_s a b) (Runs.trace_eq (Runs.nil _) (by simp [opE]))⟩

theorem simE (hL : LayoutWF L) {e : Exp} {code : List Instr} (hc : compileE L e = .ok code)
    {σ : CT.State} {l : Array Val} {m : Mem} (hl : LocOK base l) (hE : Enc L base σ m)
    (hm : base.toNat + L.size ≤ m.size) (stk : List Val) (t : List Event) :
    ∃ l', LocOK base l' ∧ l'[1]? = l[1]? ∧
      Runs I d code ⟨stk, l, m, t⟩ ⟨.i64 (eval σ e) :: stk, l', m, t ++ ET L base σ e⟩ .normal := by
  induction e generalizing code l stk t with
  | const w =>
    rw [compileE_const hc]
    exact ⟨l, hl, rfl, Runs.i64_const (Runs.trace_eq (Runs.nil _) (by simp [ET]))⟩
  | var x =>
    obtain ⟨off, hoff, rfl⟩ := compileE_var hc
    obtain ⟨k, hk, rfl, hd⟩ := varOff_ok' hoff
    have hkn := hL.slot_lt_n hk
    have := hL.size_ge
    refine ⟨l, hl, rfl, ?_⟩
    have h := run_getSlot (I := I) (d := d) (stk := stk) (m := m) (t := t) (off := 8 * k) hl
      (by omega)
    rw [hE.1 x k hk] at h
    simpa [ET, hd, eval] using h
  | bin op a b iha ihb =>
    obtain ⟨ca, cb, hca, hcb, rfl⟩ := compileE_bin hc
    obtain ⟨l₁, hl₁, h₁, r₁⟩ := iha hca hl stk t
    obtain ⟨l₂, hl₂, h₂, r₂⟩ := ihb hcb hl₁ (.i64 (eval σ a) :: stk) (t ++ ET L base σ a)
    obtain ⟨l₃, hl₃, h₃, r₃⟩ := run_binOp (I := I) (d := d) op (a := eval σ a) (b := eval σ b)
      (stk := stk) (m := m) (t := t ++ ET L base σ a ++ ET L base σ b) hl₂
    refine ⟨l₃, hl₃, by rw [h₃, h₂, h₁], ?_⟩
    exact Runs.trace_eq ((r₁.append r₂).append r₃) (by simp [ET, List.append_assoc])
  | un op a ih =>
    cases op with
    | not =>
      obtain ⟨ca, hca, rfl⟩ := compileE_not hc
      obtain ⟨l₁, hl₁, h₁, r₁⟩ := ih hca hl stk t
      refine ⟨l₁, hl₁, h₁, r₁.append (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_xor _ _) ?_))⟩
      rw [xor_ones]
      exact Runs.trace_eq (Runs.nil _) (by simp [ET])
    | neg =>
      obtain ⟨ca, hca, rfl⟩ := compileE_neg hc
      obtain ⟨l₁, hl₁, h₁, r₁⟩ := ih hca hl (.i64 0 :: stk) t
      exact ⟨l₁, hl₁, h₁, Runs.i64_const (r₁.append (Runs.ibin64 rfl (Num.I64.binop_sub _ _)
        (Runs.trace_eq (Runs.nil _) (by simp [ET]))))⟩

/-! ## Array words -/

/-- The address `base + 8 j` that `elemAddr` computes, when it does not wrap. -/
theorem elem_addr (base : UInt32) (j : UInt64) (h : base.toNat + 8 * j.toNat < 2 ^ 32) :
    (base + Num.I64.wrap j <<< 3).toNat = base.toNat + 8 * j.toNat := by
  rw [Num.I64.wrap_eq]
  have hj : j.toNat < 2 ^ 32 := by omega
  have h1 : j.toUInt32.toNat = j.toNat := by
    rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt hj
  have h2 : (j.toUInt32 <<< 3).toNat = 8 * j.toNat := by
    rw [UInt32.toNat_shiftLeft, h1]
    simp only [Nat.shiftLeft_eq, show (3 : UInt32).toNat % 32 = 3 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [UInt32.toNat_add, h2]
  exact Nat.mod_eq_of_lt (by omega)

theorem run_elemAddr {jc : List Instr} {j : UInt64} {stk : List Val} {l l' : Array Val}
    {m : Mem} {t t' : List Event} (hl : LocOK base l)
    (hj : Runs I d jc ⟨.i32 base :: stk, l, m, t⟩ ⟨.i64 j :: .i32 base :: stk, l', m, t'⟩ .normal) :
    ∃ a : UInt32, (base.toNat + 8 * j.toNat < 2 ^ 32 → a.toNat = base.toNat + 8 * j.toNat) ∧
      Runs I d (elemAddr jc) ⟨stk, l, m, t⟩ ⟨.i32 a :: stk, l', m, t'⟩ .normal :=
  ⟨_, elem_addr base j, Runs.local_get hl.get0 (hj.append (Runs.wrap (Runs.i32_const
    (Runs.ibin32 rfl (Num.I32.binop_shl _ _) (Runs.ibin32 rfl (Num.I32.binop_add _ _)
      (Runs.nil _))))))⟩

theorem toUInt64_lt {iv : UInt64} {cap : Nat} (hc : cap < 2 ^ 64) :
    iv < cap.toUInt64 ↔ iv.toNat < cap := by
  rw [UInt64.lt_iff_toNat_lt, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc]

theorem run_inCap {cap : Nat} {iv : UInt64} {stk : List Val} {l : Array Val} {m : Mem}
    {t : List Event} (hidx : l[1]? = some (.i64 iv)) (hc : cap < 2 ^ 64) :
    Runs I d (inCap cap) ⟨stk, l, m, t⟩
      ⟨.i32 (if iv.toNat < cap then 1 else 0) :: stk, l, m, t⟩ .normal := by
  refine Runs.local_get hidx (Runs.i64_const (Runs.irel64 ?_))
  have e : Num.I64.relop .lt_u iv cap.toUInt64 = if iv.toNat < cap then 1 else 0 := by
    rw [Num.I64.relop_lt_u]
    by_cases h : iv.toNat < cap <;> simp [h, toUInt64_lt hc]
  rw [e]
  exact Runs.nil _

/-- The emitted load: the word at the index, or 0 past the capacity, as `State.load` gives. -/
theorem run_loadAt (hL : LayoutWF L) {σ : CT.State} {a : Arr} {o cap : Nat}
    (ha : L.arrs[a]? = some (o, cap)) {iv : UInt64} {stk : List Val} {l : Array Val} {m : Mem}
    {t : List Event} (hl : LocOK base l) (hidx : l[1]? = some (.i64 iv)) (hE : Enc L base σ m)
    (hm : base.toNat + L.size ≤ m.size) (h32 : base.toNat + L.size ≤ 2 ^ 32) :
    Runs I d (loadAt o cap) ⟨.i32 base :: stk, l, m, t⟩
      ⟨.i64 (σ.load a iv) :: .i32 base :: stk, l, m,
        t ++ [slotE base (o + 8 * (if iv.toNat < cap then iv.toNat else 0))]⟩ .normal := by
  have ho := hL.arr_in a o cap ha
  have hc : cap < 2 ^ 64 := by omega
  rw [← hE.load ha iv]
  by_cases hi : iv.toNat < cap
  · simp only [hi, ite_true]
    obtain ⟨ad, had, r⟩ := run_elemAddr (I := I) (d := d) (j := iv) (stk := .i32 base :: stk)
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
    obtain ⟨ad, had, r⟩ := run_elemAddr (I := I) (d := d) (j := 0) (stk := .i32 base :: stk)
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

end WasmProof
