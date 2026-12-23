import X64.Proof.Block

/-!
# What the compiler returns

`ins o` succeeds with the instruction `⟨o, len⟩` for some length, and `inss os` with one such
instruction per operation, in order (`inss_ok`); a relative `jmp` is 5 bytes long, whatever its
displacement (`ins_jmp_len`), which is what lets `compileS` know the back branch's length before
its displacement. Then, case by case, what `compileE` and `compileS` return, and facts about the
expression registers: they are distinct, and none is `rax`, `rcx`, `rdx`, `rdi` or `rsp`.
-/

namespace X64.Proof

open X86 CT

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem throw_ok {ε α : Type} {e : ε} {b : α} : (throw e : Except ε α) = .ok b ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

/-! ## Instructions -/

theorem ins_ok {o : Op} {i : Instr} (h : ins o = .ok i) : i = ⟨o, i.len⟩ := by
  unfold ins instr at h
  split at h
  · rename_i j hj
    cases h
    cases he : enc o <;> simp [he] at hj
    rw [← hj]
  · cases h

theorem enc_jmp (dv : Val) :
    enc (.jmp (.rel dv)) = if fitsS32 dv then some (#[0xE9] ++ leBytes 4 dv.toInt) else none :=
  rfl

theorem ins_jmp_len {dv : Val} {i : Instr} (h : ins (.jmp (.rel dv)) = .ok i) : i.len = 5 := by
  have hi : instr (.jmp (.rel dv)) = some i := by
    unfold ins at h
    split at h
    · rename_i j hj; cases h; exact hj
    · cases h
  unfold instr at hi
  rw [enc_jmp] at hi
  split at hi
  · simp only [Option.map_some, Option.some.injEq] at hi
    rw [← hi]
    simp [leBytes]
  · simp at hi

theorem mapM_ins_ok : ∀ {os : List Op} {l : List Instr}, os.mapM ins = .ok l →
    ∃ ls : List Nat, ls.length = os.length ∧ l = List.zipWith Instr.mk os ls
  | [], l, h => by
    simp only [List.mapM_nil, pure_ok] at h
    exact ⟨[], rfl, by simp [← h]⟩
  | o :: os, l, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨i, hi, l', hl', rfl⟩ := h
    obtain ⟨ls, hlen, rfl⟩ := mapM_ins_ok hl'
    exact ⟨i.len :: ls, by simp [hlen], by rw [ins_ok hi]; simp⟩

theorem inss_ok {os : List Op} {c : Array Instr} (h : inss os = .ok c) :
    ∃ ls : List Nat, ls.length = os.length ∧ c.toList = List.zipWith Instr.mk os ls := by
  unfold inss at h
  rw [List.mapM_toArray] at h
  cases hm : os.mapM ins with
  | error e => rw [hm] at h; cases h
  | ok l =>
    rw [hm] at h
    simp only [Functor.map, Except.map, Except.ok.injEq] at h
    obtain ⟨ls, hlen, rfl⟩ := mapM_ins_ok hm
    exact ⟨ls, hlen, by rw [← h]⟩

theorem inss1 {o1 : Op} {c : Array Instr} (h : inss [o1] = .ok c) :
    ∃ l1, c.toList = [⟨o1, l1⟩] := by
  obtain ⟨ls, hlen, hc⟩ := inss_ok h
  match ls, hlen with
  | [l1], _ => exact ⟨l1, by simpa using hc⟩

theorem inss2 {o1 o2 : Op} {c : Array Instr} (h : inss [o1, o2] = .ok c) :
    ∃ l1 l2, c.toList = [⟨o1, l1⟩, ⟨o2, l2⟩] := by
  obtain ⟨ls, hlen, hc⟩ := inss_ok h
  match ls, hlen with
  | [l1, l2], _ => exact ⟨l1, l2, by simpa using hc⟩

theorem inss3 {o1 o2 o3 : Op} {c : Array Instr} (h : inss [o1, o2, o3] = .ok c) :
    ∃ l1 l2 l3, c.toList = [⟨o1, l1⟩, ⟨o2, l2⟩, ⟨o3, l3⟩] := by
  obtain ⟨ls, hlen, hc⟩ := inss_ok h
  match ls, hlen with
  | [l1, l2, l3], _ => exact ⟨l1, l2, l3, by simpa using hc⟩

theorem inss4 {o1 o2 o3 o4 : Op} {c : Array Instr} (h : inss [o1, o2, o3, o4] = .ok c) :
    ∃ l1 l2 l3 l4, c.toList = [⟨o1, l1⟩, ⟨o2, l2⟩, ⟨o3, l3⟩, ⟨o4, l4⟩] := by
  obtain ⟨ls, hlen, hc⟩ := inss_ok h
  match ls, hlen with
  | [l1, l2, l3, l4], _ => exact ⟨l1, l2, l3, l4, by simpa using hc⟩

theorem inss6 {o1 o2 o3 o4 o5 o6 : Op} {c : Array Instr}
    (h : inss [o1, o2, o3, o4, o5, o6] = .ok c) :
    ∃ l1 l2 l3 l4 l5 l6,
      c.toList = [⟨o1, l1⟩, ⟨o2, l2⟩, ⟨o3, l3⟩, ⟨o4, l4⟩, ⟨o5, l5⟩, ⟨o6, l6⟩] := by
  obtain ⟨ls, hlen, hc⟩ := inss_ok h
  match ls, hlen with
  | [l1, l2, l3, l4, l5, l6], _ => exact ⟨l1, l2, l3, l4, l5, l6, by simpa using hc⟩

theorem ins1 {o : Op} {i : Instr} (h : ins o = .ok i) : ∃ l, i = ⟨o, l⟩ := ⟨i.len, ins_ok h⟩

/-! ## The expression registers -/

theorem stk_ok {d : Nat} {r : GPR} : stk d = .ok r ↔ stkRegs[d]? = some r := by
  unfold stk; split <;> simp_all

theorem stkRegs_get {d : Nat} {r : GPR} (h : stkRegs[d]? = some r) :
    ∃ i : Fin 11, i.val = d ∧ stkRegs[i]'(by simp [stkRegs]) = r := by
  have hd : d < 11 := by
    have := (Array.getElem?_eq_some_iff.1 h).1
    simpa [stkRegs] using this
  refine ⟨⟨d, hd⟩, rfl, ?_⟩
  have := (Array.getElem?_eq_some_iff.1 h).2
  simpa using this

theorem stkRegs_facts : ∀ i : Fin 11,
    let r := stkRegs[i]'(by simp [stkRegs])
    r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rdi ∧ r ≠ .rsp := by
  decide

theorem stkRegs_inj : ∀ i j : Fin 11,
    stkRegs[i]'(by simp [stkRegs]) = stkRegs[j]'(by simp [stkRegs]) → i = j := by
  decide

theorem stk_ne {d : Nat} {r : GPR} (h : stkRegs[d]? = some r) :
    r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rdi ∧ r ≠ .rsp := by
  obtain ⟨i, -, rfl⟩ := stkRegs_get h
  exact stkRegs_facts i

theorem stk_inj {d d' : Nat} {r : GPR} (h : stkRegs[d]? = some r) (h' : stkRegs[d']? = some r) :
    d = d' := by
  obtain ⟨i, rfl, hi⟩ := stkRegs_get h
  obtain ⟨j, rfl, hj⟩ := stkRegs_get h'
  exact congrArg Fin.val (stkRegs_inj i j (hi.trans hj.symm))

theorem stk0 : stkRegs[0]? = some .rsi := rfl
theorem stk1 : stkRegs[1]? = some .r8 := rfl

theorem stk_succ {d : Nat} {r : GPR} (h : stkRegs[d + 1]? = some r) : ∃ r', stkRegs[d]? = some r' := by
  have : d < 11 := by
    have := (Array.getElem?_eq_some_iff.1 h).1
    simp [stkRegs] at this; omega
  exact ⟨stkRegs[d]'(by simp [stkRegs]; omega), by simp [this, stkRegs]⟩

theorem clob_stk {d j : Nat} {r : GPR} (h : stkRegs[j]? = some r) (hj : d ≤ j) : Clob d r :=
  Or.inr (Or.inr (Or.inr ⟨j, hj, h⟩))

theorem not_clob_stk {d j : Nat} {r : GPR} (h : stkRegs[j]? = some r) (hj : j < d) :
    ¬ Clob d r := by
  obtain ⟨h1, h2, h3, -, -⟩ := stk_ne h
  rintro (h' | h' | h' | ⟨j', hj', h''⟩)
  · exact h1 h'
  · exact h2 h'
  · exact h3 h'
  · have := stk_inj h h''
    omega

theorem not_clob_rdi {d : Nat} : ¬ Clob d .rdi := by
  rintro (h | h | h | ⟨j, -, h⟩)
  · cases h
  · cases h
  · cases h
  · exact (stk_ne h).2.2.2.1 rfl

theorem not_clob_rsp {d : Nat} : ¬ Clob d .rsp := by
  rintro (h | h | h | ⟨j, -, h⟩)
  · cases h
  · cases h
  · cases h
  · exact (stk_ne h).2.2.2.2 rfl

theorem clob_rax {d : Nat} : Clob d .rax := Or.inl rfl
theorem clob_rcx {d : Nat} : Clob d .rcx := Or.inr (Or.inl rfl)
theorem clob_rdx {d : Nat} : Clob d .rdx := Or.inr (Or.inr (Or.inl rfl))

/-! ## Addresses -/

theorem varAddr_ok {L : Layout} {v : Var} {ea : Ea} :
    varAddr L v = .ok ea ↔ ∃ k, L.slots[v]? = some k ∧ ea = blockAt (8 * k) := by
  unfold varAddr
  split
  · rename_i k hk
    simp only [Except.ok.injEq]
    constructor
    · rintro rfl; exact ⟨k, hk, rfl⟩
    · rintro ⟨k', hk', rfl⟩
      rw [hk] at hk'; cases hk'; rfl
  · rename_i hk
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro k hk'; rw [hk] at hk'; cases hk'

theorem hiddenAddr_ok {L : Layout} {d k : Nat} {ea : Ea} :
    hiddenAddr L d k = .ok ea ↔ ea = blockAt (8 * (L.hidden + 3 * d + k)) := by
  simp [hiddenAddr, eq_comm]

theorem arrInfo_ok {L : Layout} {a : Arr} {oc : Nat × Nat} :
    arrInfo L a = .ok oc ↔ L.arrs[a]? = some oc := by
  unfold arrInfo; split <;> simp_all

theorem cmpCap_ok {r : GPR} {cap : Nat} {i : Instr} (h : cmpCap r cap = .ok i) :
    cap < 2 ^ 31 ∧ ∃ l, i = ⟨.bin .cmp .q (.reg r) (.imm (BitVec.ofNat 64 cap)), l⟩ := by
  unfold cmpCap at h
  split at h
  · exact ⟨by assumption, ins1 h⟩
  · cases h

/-! ## Expressions -/

theorem compileE_const {L : Layout} {d : Nat} {w : Word} {code : Array Instr}
    (h : compileE L d (.const w) = .ok code) : ∃ r l, stkRegs[d]? = some r ∧
      code.toList = [⟨.mov .q (.reg r) (.imm (BitVec.ofNat 64 w.toNat)), l⟩] := by
  simp only [compileE, bind_ok, pure_ok, stk_ok] at h
  obtain ⟨r, hr, i, hi, rfl⟩ := h
  obtain ⟨l, rfl⟩ := ins1 hi
  exact ⟨r, l, hr, rfl⟩

theorem compileE_var {L : Layout} {d : Nat} {v : Var} {code : Array Instr}
    (h : compileE L d (.var v) = .ok code) : ∃ r k l, stkRegs[d]? = some r ∧
      L.slots[v]? = some k ∧
      code.toList = [⟨.mov .q (.reg r) (.mem (loadAt (blockAt (8 * k)))), l⟩] := by
  simp only [compileE, bind_ok, pure_ok, stk_ok, varAddr_ok] at h
  obtain ⟨r, hr, ea, ⟨k, hk, rfl⟩, i, hi, rfl⟩ := h
  obtain ⟨l, rfl⟩ := ins1 hi
  exact ⟨r, k, l, hr, hk, rfl⟩

theorem compileE_bin {L : Layout} {d : Nat} {op : BinOp} {a b : Exp} {code : Array Instr}
    (h : compileE L d (.bin op a b) = .ok code) :
    ∃ ca cb rd rm cop, compileE L d a = .ok ca ∧ compileE L (d + 1) b = .ok cb ∧
      stkRegs[d]? = some rd ∧ stkRegs[d + 1]? = some rm ∧ binOp op rd rm = .ok cop ∧
      code.toList = ca.toList ++ cb.toList ++ cop.toList := by
  simp only [compileE, bind_ok, pure_ok, stk_ok] at h
  obtain ⟨ca, ha, cb, hb, rd, hd, rm, hm, cop, hop, rfl⟩ := h
  exact ⟨ca, cb, rd, rm, cop, ha, hb, hd, hm, hop, by simp⟩

theorem compileE_un {L : Layout} {d : Nat} {op : UnOp} {a : Exp} {code : Array Instr}
    (h : compileE L d (.un op a) = .ok code) :
    ∃ ca rd i, compileE L d a = .ok ca ∧ stkRegs[d]? = some rd ∧ unOp op rd = .ok i ∧
      code.toList = ca.toList ++ [i] := by
  simp only [compileE, bind_ok, pure_ok, stk_ok] at h
  obtain ⟨ca, ha, rd, hd, i, hi, rfl⟩ := h
  exact ⟨ca, rd, i, ha, hd, hi, by simp⟩

end X64.Proof
