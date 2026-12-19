import WasmProof.Expr

/-!
# Statements without loops

`SimS` is what the simulation proves of a statement's code: from a state whose block holds
`σ`, the code either ends normally with the block holding `run s σ`, when every store fits
its array (`fits`), or ends at `unreachable`; either way it adds `ST` to the trace, keeps the
memory's size, the bytes outside the block and the hidden slots of the enclosing loops
(`Keep`), and keeps the locals in shape (`LocOK`). One lemma per construct: `simS_assign` to
`simS_ite` here, the loops in `Loop.lean`.
-/

namespace WasmProof

open Wasm WasmEmit CT

/-- What the simulation proves of `code`, the code of `s` at loop nesting depth `depth`. -/
def SimS (I : Inst) (d : Nat) (L : Layout) (base : UInt32) (depth : Nat) (s : Stmt)
    (code : List Instr) : Prop :=
  ∀ (σ : CT.State) (stk : List Val) (l : Array Val) (m : Mem) (t : List Event),
    LocOK base l → Enc L base σ m → base.toNat + L.size ≤ m.size →
    ∃ l' m', LocOK base l' ∧ Keep L base depth m m' ∧
      (fits L s σ = true → Enc L base (run s σ) m' ∧
        Runs I d code ⟨stk, l, m, t⟩ ⟨stk, l', m', t ++ ST L base depth s σ⟩ .normal) ∧
      (fits L s σ = false → ∃ stk',
        Runs I d code ⟨stk, l, m, t⟩ ⟨stk', l', m', t ++ ST L base depth s σ⟩
          (.trap .unreachable))

theorem relop_ne_zero (a : UInt64) : (Num.I64.relop .ne a 0 != 0) = decide (a ≠ 0) := by
  rw [Num.I64.relop_ne]
  by_cases h : a = 0 <;> simp [h]

theorem relop_ge_u_cap {iv : UInt64} {cap : Nat} (hc : cap < 2 ^ 64) :
    Num.I64.relop .ge_u iv cap.toUInt64 = if cap ≤ iv.toNat then 1 else 0 := by
  rw [Num.I64.relop_ge_u]
  have : cap.toUInt64 ≤ iv ↔ cap ≤ iv.toNat := by
    rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hc]
  by_cases h : cap ≤ iv.toNat <;> simp [h, this]

section
variable {I : Inst} {d : Nat} {L : Layout} {base : UInt32}
  (hL : LayoutWF L) (h32 : base.toNat + L.size ≤ 2 ^ 32)
include hL

theorem slot_in {m : Mem} (hm : base.toNat + L.size ≤ m.size) {k : Nat} (hk : k < L.nslots) :
    base.toNat + 8 * k + 8 ≤ m.size := by
  have := hL.size_ge; omega

theorem simS_assign {x : Var} {e : Exp} {depth : Nat} {code : List Instr}
    (hc : compileS L depth (.assign x e) = .ok code) :
    SimS I d L base depth (.assign x e) code := by
  intro σ stk l m t hl hE hm
  obtain ⟨off, ce, hoff, hce, rfl⟩ := compileS_assign hc
  obtain ⟨k, hk, rfl, hd⟩ := varOff_ok' hoff
  obtain ⟨l₁, hl₁, -, r₁⟩ := simE (I := I) (d := d) hL hce hl hE hm (.i32 base :: stk) t
  refine ⟨l₁, _, hl₁, Keep.write_var hL hk _, fun _ => ⟨Enc.set hL hE hm hk _,
    Runs.trace_eq (run_setSlot hl r₁ (slot_in hL hm (hL.slot_lt_n hk)))
      (by simp [ST, hd])⟩, fun h => by simp [fits] at h⟩

theorem simS_declassify {x : Var} {e : Exp} {depth : Nat} {code : List Instr}
    (hc : compileS L depth (.declassify x e) = .ok code) :
    SimS I d L base depth (.declassify x e) code := by
  intro σ stk l m t hl hE hm
  obtain ⟨off, ce, hoff, hce, rfl⟩ := compileS_declassify hc
  obtain ⟨k, hk, rfl, hd⟩ := varOff_ok' hoff
  obtain ⟨l₁, hl₁, -, r₁⟩ := simE (I := I) (d := d) hL hce hl hE hm (.i32 base :: stk) t
  refine ⟨l₁, _, hl₁, Keep.write_var hL hk _, fun _ => ⟨Enc.set hL hE hm hk _,
    Runs.trace_eq (run_setSlot hl r₁ (slot_in hL hm (hL.slot_lt_n hk)))
      (by simp [ST, hd])⟩, fun h => by simp [fits] at h⟩

include h32 in
theorem simS_load {x : Var} {a : Arr} {i : Exp} {depth : Nat} {code : List Instr}
    (hc : compileS L depth (.load x a i) = .ok code) :
    SimS I d L base depth (.load x a i) code := by
  intro σ stk l m t hl hE hm
  obtain ⟨o, cap, ci, off, ha, hci, hoff, rfl⟩ := compileS_load hc
  obtain ⟨ha, had⟩ := arrInfo_ok' ha
  obtain ⟨k, hk, rfl, hd⟩ := varOff_ok' hoff
  obtain ⟨l₁, hl₁, -, r₁⟩ := simE (I := I) (d := d) hL hci hl hE hm stk t
  have hl₂ := hl₁.set (k := 1) (by omega) (by omega) (eval σ i)
  have hidx : (l₁.set! 1 (.i64 (eval σ i)))[1]? = some (.i64 (eval σ i)) :=
    getElem?_set!_self _ (hl₁.lt (by omega))
  have r₂ := run_loadAt (I := I) (d := d) (stk := stk) (t := t ++ ET L base σ i) hL ha hl₂ hidx
    hE hm h32
  refine ⟨_, _, hl₂, Keep.write_var hL hk _, fun _ => ⟨Enc.set hL hE hm hk _, ?_⟩,
    fun h => by simp [fits] at h⟩
  exact Runs.trace_eq ((r₁.append (Runs.local_set (hl₁.lt (k := 1) (by omega)) (Runs.nil _))).append
    (run_setSlot hl₂ r₂ (slot_in hL hm (hL.slot_lt_n hk)))) (by simp [ST, hd, had])

include h32 in
theorem simS_store {a : Arr} {i e : Exp} {depth : Nat} {code : List Instr}
    (hc : compileS L depth (.store a i e) = .ok code) (hd : L.hidden + 3 * depth ≤ L.nslots) :
    SimS I d L base depth (.store a i e) code := by
  intro σ stk l m t hl hE hm
  obtain ⟨o, cap, ci, ce, ha, hci, hce, rfl⟩ := compileS_store hc
  obtain ⟨ha, had⟩ := arrInfo_ok' ha
  have ho := hL.arr_in a o cap ha
  have hcap : cap < 2 ^ 64 := by omega
  obtain ⟨l₁, hl₁, -, r₁⟩ := simE (I := I) (d := d) hL hci hl hE hm stk t
  have hl₂ := hl₁.set (k := 1) (by omega) (by omega) (eval σ i)
  have hidx : (l₁.set! 1 (.i64 (eval σ i)))[1]? = some (.i64 (eval σ i)) :=
    getElem?_set!_self _ (hl₁.lt (by omega))
  obtain ⟨ad, had', r₂⟩ := run_elemAddr (I := I) (d := d) (jc := [.local_get idx])
    (j := eval σ i) (stk := stk) (m := m) (t := t ++ ET L base σ i) hl₂
    (Runs.local_get hidx (Runs.nil _))
  obtain ⟨l₃, hl₃, h₃, r₃⟩ := simE (I := I) (d := d) hL hce hl₂ hE hm (.i32 ad :: stk)
    (t ++ ET L base σ i)
  rw [hidx] at h₃
  have hfit : fits L (.store a i e) σ = decide ((eval σ i).toNat < cap) := by simp [fits, ha]
  have pre : Runs I d (ci ++ [.local_set idx] ++ elemAddr [.local_get idx] ++ ce)
      ⟨stk, l, m, t⟩ ⟨.i64 (eval σ e) :: .i32 ad :: stk, l₃, m,
        t ++ ET L base σ i ++ ET L base σ e⟩ .normal :=
    ((r₁.append (Runs.local_set (hl₁.lt (k := 1) (by omega)) (Runs.nil _))).append r₂).append r₃
  have hrel := relop_ge_u_cap (iv := eval σ i) hcap
  have hST : ST L base depth (.store a i e) σ = ET L base σ i ++ ET L base σ e ++
      [.branch (decide (cap ≤ (eval σ i).toNat))] ++
      (if (eval σ i).toNat < cap then [slotE base (o + 8 * (eval σ i).toNat)] else []) := by
    simp [ST, had]
  by_cases hi : (eval σ i).toNat < cap
  · have hea : ad.toNat + (word o).offset = base.toNat + o + 8 * (eval σ i).toNat := by
      simp only [word]; rw [had' (by omega)]; omega
    have hb : ¬ cap ≤ (eval σ i).toNat := by omega
    rw [ite_eq_right hb] at hrel
    have tail : Runs I d [.local_get idx, .i64_const cap.toUInt64, .irel .i64 .ge_u,
        .if_ .none [.unreachable] [], .i64_store (word o)]
        ⟨.i64 (eval σ e) :: .i32 ad :: stk, l₃, m, t ++ ET L base σ i ++ ET L base σ e⟩
        ⟨stk, l₃, m.write (ad.toNat + (word o).offset) 8 (eval σ e),
          t ++ ET L base σ i ++ ET L base σ e ++ [.branch false] ++
            [.mem (ad.toNat + (word o).offset) 8]⟩ .normal :=
      Runs.local_get h₃ (Runs.i64_const (Runs.irel64 (Runs.if_false hrel
        (Runs.block (Or.inl rfl) (Runs.nil _)
          (Runs.i64_store (by rw [hea]; omega) (Runs.nil _))))))
    rw [hea] at tail
    refine ⟨l₃, _, hl₃, Keep.write_elem hL hd ha hi _, fun _ => ⟨Enc.store hL hE hm ha hi _, ?_⟩,
      fun h => by simp [hfit, hi] at h⟩
    refine Runs.trace_eq (pre.append tail) ?_
    rw [hST]
    simp only [hi, hb, decide_false, ite_true, slotE, List.append_assoc, List.cons_append,
      List.nil_append, Nat.add_assoc]
  · have hb : cap ≤ (eval σ i).toNat := by omega
    rw [ite_eq_left hb] at hrel
    have tail : Runs I d [.local_get idx, .i64_const cap.toUInt64, .irel .i64 .ge_u,
        .if_ .none [.unreachable] [], .i64_store (word o)]
        ⟨.i64 (eval σ e) :: .i32 ad :: stk, l₃, m, t ++ ET L base σ i ++ ET L base σ e⟩
        ⟨[], l₃, m, t ++ ET L base σ i ++ ET L base σ e ++ [.branch true]⟩
          (.trap .unreachable) :=
      Runs.local_get h₃ (Runs.i64_const (Runs.irel64 (Runs.if_true (by rw [hrel]; decide)
        (Runs.block_trap Runs.unreachable))))
    refine ⟨l₃, m, hl₃, Keep.refl _ _, fun h => by simp [hfit, hi] at h, fun _ => ⟨[], ?_⟩⟩
    refine Runs.trace_eq (pre.append tail) ?_
    rw [hST]
    simp only [hi, hb, decide_true, ite_false, List.append_nil, List.append_assoc]

omit hL in
theorem simS_seq {s t : Stmt} {depth : Nat} {cs ct : List Instr}
    (hs : SimS I d L base depth s cs) (ht : SimS I d L base depth t ct) :
    SimS I d L base depth (.seq s t) (cs ++ ct) := by
  intro σ stk l m tr hl hE hm
  obtain ⟨l₁, m₁, hl₁, hk₁, hn₁, ht₁⟩ := hs σ stk l m tr hl hE hm
  by_cases hf : fits L s σ = true
  · obtain ⟨hE₁, r₁⟩ := hn₁ hf
    obtain ⟨l₂, m₂, hl₂, hk₂, hn₂, ht₂⟩ :=
      ht (run s σ) stk l₁ m₁ (tr ++ ST L base depth s σ) hl₁ hE₁ (by rw [hk₁.1]; exact hm)
    refine ⟨l₂, m₂, hl₂, hk₁.trans hk₂, fun h => ?_, fun h => ?_⟩
    · simp only [fits, hf, Bool.true_and] at h
      obtain ⟨hE₂, r₂⟩ := hn₂ h
      exact ⟨hE₂, Runs.trace_eq (r₁.append r₂) (by simp [ST, hf])⟩
    · simp only [fits, hf, Bool.true_and] at h
      obtain ⟨stk', r₂⟩ := ht₂ h
      exact ⟨stk', Runs.trace_eq (r₁.append r₂) (by simp [ST, hf])⟩
  · simp only [Bool.not_eq_true] at hf
    obtain ⟨stk', r₁⟩ := ht₁ hf
    refine ⟨l₁, m₁, hl₁, hk₁, fun h => by simp [fits, hf] at h, fun _ => ⟨stk', ?_⟩⟩
    exact Runs.trace_eq (Runs.append_abrupt ct r₁ nofun) (by simp [ST, hf])

theorem simS_ite {c : Exp} {s t : Stmt} {depth : Nat} {code : List Instr}
    (hc : compileS L depth (.ite c s t) = .ok code)
    (hs : ∀ cs, compileS L depth s = .ok cs → SimS I d L base depth s cs)
    (ht : ∀ ct, compileS L depth t = .ok ct → SimS I d L base depth t ct) :
    SimS I d L base depth (.ite c s t) code := by
  intro σ stk l m tr hl hE hm
  obtain ⟨cc, cs, ct, hcc, hcs, hct, rfl⟩ := compileS_ite hc
  obtain ⟨l₁, hl₁, -, r₁⟩ := simE (I := I) (d := d) hL hcc hl hE hm stk tr
  have hrel := Num.I64.relop_ne (eval σ c) 0
  by_cases hv : eval σ c ≠ 0
  · rw [ite_eq_right hv] at hrel
    obtain ⟨l₂, m₂, hl₂, hk₂, hn₂, ht₂⟩ :=
      hs cs hcs σ [] l₁ m (tr ++ ET L base σ c ++ [.branch true]) hl₁ hE hm
    refine ⟨l₂, m₂, hl₂, hk₂, fun h => ?_, fun h => ?_⟩
    · simp only [fits, hv, ne_eq, not_false_eq_true, ite_true] at h
      obtain ⟨hE₂, r₂⟩ := hn₂ h
      refine ⟨by simp only [run, hv, ne_eq, not_false_eq_true, ite_true]; exact hE₂, ?_⟩
      exact Runs.trace_eq (r₁.append (Runs.i64_const (Runs.irel64 (Runs.if_true
        (by rw [hrel]; decide) (Runs.block (Or.inl rfl) r₂ (Runs.nil _)))))) (by simp [ST, hv])
    · simp only [fits, hv, ne_eq, not_false_eq_true, ite_true] at h
      obtain ⟨stk', r₂⟩ := ht₂ h
      exact ⟨stk', Runs.trace_eq (r₁.append (Runs.i64_const (Runs.irel64 (Runs.if_true
        (by rw [hrel]; decide) (Runs.block_trap r₂))))) (by simp [ST, hv])⟩
  · rw [ite_eq_left (Classical.not_not.mp hv)] at hrel
    obtain ⟨l₂, m₂, hl₂, hk₂, hn₂, ht₂⟩ :=
      ht ct hct σ [] l₁ m (tr ++ ET L base σ c ++ [.branch false]) hl₁ hE hm
    refine ⟨l₂, m₂, hl₂, hk₂, fun h => ?_, fun h => ?_⟩
    · simp only [fits, hv, ite_false] at h
      obtain ⟨hE₂, r₂⟩ := hn₂ h
      refine ⟨by simp only [run, hv, ite_false]; exact hE₂, ?_⟩
      exact Runs.trace_eq (r₁.append (Runs.i64_const (Runs.irel64 (Runs.if_false hrel
        (Runs.block (Or.inl rfl) r₂ (Runs.nil _)))))) (by simp [ST, hv])
    · simp only [fits, hv, ite_false] at h
      obtain ⟨stk', r₂⟩ := ht₂ h
      exact ⟨stk', Runs.trace_eq (r₁.append (Runs.i64_const (Runs.irel64 (Runs.if_false hrel
        (Runs.block_trap r₂))))) (by simp [ST, hv])⟩

end

end WasmProof
