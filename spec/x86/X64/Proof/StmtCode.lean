import X64.Proof.Expr

/-!
# What `compileS` returns

One lemma per statement form: the pieces `compileS` builds the code from and the instructions
between them, with their lengths. The displacements of the branches are written as the byte
counts they skip, which is how the emitter computes them. Then the two condition codes the code
tests after a `cmp`, unsigned below and above-or-equal, in terms of `toNat`.
-/

namespace X64.Proof

open X86 CT

theorem cc_b_q (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Value.uval, Value.trunc_q]

theorem cc_ae_q (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp [Value.uval, Value.trunc_q]

theorem compileS_skip {L : Layout} {depth : Nat} {code : Array Instr}
    (h : compileS L depth .skip = .ok code) : code.toList = [] := by
  simp only [compileS, pure_ok] at h; rw [← h]

theorem compileS_assign {L : Layout} {depth : Nat} {v : Var} {e : Exp} {code : Array Instr}
    (h : compileS L depth (.assign v e) = .ok code) : ∃ ce k l, compileE L 0 e = .ok ce ∧
      L.slots[v]? = some k ∧
      code.toList = ce.toList ++ [⟨.mov .q (.mem (blockAt (8 * k))) (.reg .rsi), l⟩] := by
  simp only [compileS, bind_ok, pure_ok, varAddr_ok, stk_ok, stk0, Option.some.injEq] at h
  obtain ⟨ce, hce, ea, ⟨k, hk, rfl⟩, r, rfl, i, hi, rfl⟩ := h
  obtain ⟨l, rfl⟩ := ins1 hi
  exact ⟨ce, k, l, hce, hk, by simp [reg]⟩

theorem compileS_declassify {L : Layout} {depth : Nat} {v : Var} {e : Exp} {code : Array Instr}
    (h : compileS L depth (.declassify v e) = .ok code) : ∃ ce k l, compileE L 0 e = .ok ce ∧
      L.slots[v]? = some k ∧
      code.toList = ce.toList ++ [⟨.mov .q (.mem (blockAt (8 * k))) (.reg .rsi), l⟩] := by
  simp only [compileS, bind_ok, pure_ok, varAddr_ok, stk_ok, stk0, Option.some.injEq] at h
  obtain ⟨ce, hce, ea, ⟨k, hk, rfl⟩, r, rfl, i, hi, rfl⟩ := h
  obtain ⟨l, rfl⟩ := ins1 hi
  exact ⟨ce, k, l, hce, hk, by simp [reg]⟩

theorem compileS_load {L : Layout} {depth : Nat} {v : Var} {ar : Arr} {i : Exp} {code : Array Instr}
    (h : compileS L depth (.load v ar i) = .ok code) : ∃ o cap ci k l1 l2 l3 l4 l5 l6,
      L.arrs[ar]? = some (o, cap) ∧ cap < 2 ^ 31 ∧ compileE L 0 i = .ok ci ∧ L.slots[v]? = some k ∧
      code.toList = ci.toList ++ [⟨.bin .xor .q (.reg .rax) (.reg .rax), l1⟩,
        ⟨.bin .cmp .q (.reg .rsi) (.imm (BitVec.ofNat 64 cap)), l2⟩,
        ⟨.cmov .ae .q .rsi (.reg .rax), l3⟩, ⟨.mov .q (.reg .rsi) (.mem (arrayAt o .rsi)), l4⟩,
        ⟨.cmov .ae .q .rsi (.reg .rax), l5⟩, ⟨.mov .q (.mem (blockAt (8 * k))) (.reg .rsi), l6⟩] := by
  simp only [compileS, bind_ok, pure_ok, varAddr_ok, stk_ok, stk0, Option.some.injEq,
    arrInfo_ok] at h
  obtain ⟨⟨o, cap⟩, hoc, r, rfl, ci, hci, i1, hi1, i2, hi2, ea, ⟨k, hk, rfl⟩, c3, hc3, rfl⟩ := h
  obtain ⟨l1, rfl⟩ := ins1 hi1
  obtain ⟨hcap, l2, rfl⟩ := cmpCap_ok hi2
  obtain ⟨l3, l4, l5, l6, h3⟩ := inss4 hc3
  exact ⟨o, cap, ci, k, l1, l2, l3, l4, l5, l6, hoc, hcap, hci, hk, by simp [h3, reg]⟩

theorem compileS_store {L : Layout} {depth : Nat} {ar : Arr} {i e : Exp} {code : Array Instr}
    (h : compileS L depth (.store ar i e) = .ok code) : ∃ o cap ci ce l1 l2 l3 l4,
      L.arrs[ar]? = some (o, cap) ∧ cap < 2 ^ 31 ∧ compileE L 0 i = .ok ci ∧
      compileE L 1 e = .ok ce ∧
      code.toList = ci.toList ++ ce.toList ++ [
        ⟨.bin .cmp .q (.reg .rsi) (.imm (BitVec.ofNat 64 cap)), l1⟩,
        ⟨.jcc .b (BitVec.ofNat 64 l3), l2⟩, ⟨.ud2, l3⟩,
        ⟨.mov .q (.mem (arrayAt o .rsi)) (.reg .r8), l4⟩] := by
  simp only [compileS, bind_ok, pure_ok, stk_ok, stk0, stk1, Option.some.injEq,
    arrInfo_ok] at h
  obtain ⟨⟨o, cap⟩, hoc, ci, hci, ce, hce, tr, htr, r, rfl, i1, hi1, i2, hi2, r', rfl, r'', rfl,
    i3, hi3, rfl⟩ := h
  obtain ⟨hcap, l1, rfl⟩ := cmpCap_ok hi1
  obtain ⟨l2, rfl⟩ := ins1 hi2
  obtain ⟨l3, rfl⟩ := ins1 htr
  obtain ⟨l4, rfl⟩ := ins1 hi3
  exact ⟨o, cap, ci, ce, l1, l2, l3, l4, hoc, hcap, hci, hce, by simp [reg, rel_nat]⟩

theorem compileS_seq {L : Layout} {depth : Nat} {s t : Stmt} {code : Array Instr}
    (h : compileS L depth (.seq s t) = .ok code) : ∃ cs ct, compileS L depth s = .ok cs ∧
      compileS L depth t = .ok ct ∧ code.toList = cs.toList ++ ct.toList := by
  simp only [compileS, bind_ok, pure_ok] at h
  obtain ⟨cs, hcs, ct, hct, rfl⟩ := h
  exact ⟨cs, ct, hcs, hct, by simp⟩

theorem compileS_ite {L : Layout} {depth : Nat} {c : Exp} {s t : Stmt} {code : Array Instr}
    (h : compileS L depth (.ite c s t) = .ok code) : ∃ cc cs ct l1 l2 l3,
      compileE L 0 c = .ok cc ∧ compileS L depth s = .ok cs ∧ compileS L depth t = .ok ct ∧
      code.toList = cc.toList ++ [⟨.bin .test .q (.reg .rsi) (.reg .rsi), l1⟩,
        ⟨.jcc .e (BitVec.ofNat 64 (lenL cs.toList + l3)), l2⟩] ++ cs.toList ++
        [⟨.jmp (.rel (BitVec.ofNat 64 (lenL ct.toList))), l3⟩] ++ ct.toList := by
  simp only [compileS, bind_ok, pure_ok, stk_ok, stk0, Option.some.injEq] at h
  obtain ⟨cc, hcc, cs, hcs, ct, hct, sk, hsk, r, rfl, r', rfl, c2, hc2, rfl⟩ := h
  obtain ⟨l3, rfl⟩ := ins1 hsk
  obtain ⟨l1, l2, h2⟩ := inss2 hc2
  refine ⟨cc, cs, ct, l1, l2, l3, hcc, hcs, hct, ?_⟩
  simp only [Array.toList_append, h2, reg, rel_nat, bytes_eq]
  rfl

/-- The `j`-th hidden slot of depth `depth`. -/
abbrev hid (L : Layout) (depth j : Nat) : Ea := blockAt (8 * (L.hidden + 3 * depth + j))

/-- The same slot, as the code loads it. -/
abbrev hidL (L : Layout) (depth j : Nat) : Ea := loadAt (hid L depth j)

theorem compileS_loop {L : Layout} {depth : Nat} {i : Var} {lo hi : Exp} {b : Stmt}
    {code : Array Instr} (h : compileS L depth (.loop i lo hi b) = .ok code) :
    ∃ clo chi cb k, compileE L 0 lo = .ok clo ∧ compileE L 1 hi = .ok chi ∧
      compileS L (depth + 1) b = .ok cb ∧ L.slots[i]? = some k ∧
      ∃ l1 l2 l3 l4 l5 l6 m1 m2 m3 le n1 n2 n3 q1 q2 q3 lb : Nat, lb = 5 ∧
      code.toList = clo.toList ++ chi.toList ++
        [⟨.bin .xor .q (.reg .rax) (.reg .rax), l1⟩, ⟨.bin .sub .q (.reg .r8) (.reg .rsi), l2⟩,
          ⟨.cmov .b .q .r8 (.reg .rax), l3⟩, ⟨.mov .q (.mem (hid L depth 0)) (.reg .rsi), l4⟩,
          ⟨.mov .q (.mem (hid L depth 1)) (.reg .r8), l5⟩,
          ⟨.mov .q (.mem (hid L depth 2)) (.reg .rax), l6⟩] ++
        [⟨.mov .q (.reg .rsi) (.mem (hidL L depth 2)), m1⟩,
          ⟨.mov .q (.reg .r8) (.mem (hidL L depth 1)), m2⟩,
          ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), m3⟩] ++
        [⟨.jcc .ae (BitVec.ofNat 64 (n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 + lb)), le⟩] ++
        [⟨.mov .q (.reg .r8) (.mem (hidL L depth 0)), n1⟩,
          ⟨.bin .add .q (.reg .r8) (.reg .rsi), n2⟩,
          ⟨.mov .q (.mem (blockAt (8 * k))) (.reg .r8), n3⟩] ++ cb.toList ++
        [⟨.mov .q (.reg .rsi) (.mem (hidL L depth 2)), q1⟩,
          ⟨.bin .add .q (.reg .rsi) (.imm 1), q2⟩,
          ⟨.mov .q (.mem (hid L depth 2)) (.reg .rsi), q3⟩] ++
        [⟨.jmp (.rel (rel (-((m1 + m2 + m3 + le + n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 +
          lb : Nat) : Int)))), lb⟩] := by
  simp only [compileS, bind_ok, pure_ok, stk_ok, stk0, stk1, Option.some.injEq, hiddenAddr_ok,
    varAddr_ok] at h
  obtain ⟨aLo, rfl, aN, rfl, aK, rfl, r0, rfl, r1, rfl, clo, hclo, chi, hchi, cb, hcb, c1, hc1,
    t1, ht1, ea, ⟨k, hk, rfl⟩, t2, ht2, nx, hnx, bk, hbk, ex, hex, bc, hbc, rfl⟩ := h
  obtain ⟨l1, l2, l3, l4, l5, l6, e1⟩ := inss6 hc1
  obtain ⟨m1, m2, m3, e2⟩ := inss3 ht1
  obtain ⟨n1, n2, n3, e3⟩ := inss3 ht2
  obtain ⟨q1, q2, q3, e4⟩ := inss3 hnx
  have hlb := ins_jmp_len hbk
  obtain ⟨le, rfl⟩ := ins1 hex
  obtain ⟨lb', rfl⟩ := ins1 hbc
  have hlb' : lb' = 5 := ins_jmp_len hbc
  subst hlb'
  have hx : (bytes t2 : Int) + bytes cb + bytes nx + bk.len =
      ((n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 + 5 : Nat) : Int) := by
    simp [bytes_eq, e3, e4, hlb]; omega
  have hy : bytes t1 + le + bytes t2 + bytes cb + bytes nx + bk.len =
      m1 + m2 + m3 + le + n1 + n2 + n3 + lenL cb.toList + q1 + q2 + q3 + 5 := by
    simp [bytes_eq, e2, e3, e4, hlb]; omega
  simp only [hx, hy, rel_nat]
  refine ⟨clo, chi, cb, k, hclo, hchi, hcb, hk, l1, l2, l3, l4, l5, l6, m1, m2, m3, le, n1, n2,
    n3, q1, q2, q3, 5, rfl, ?_⟩
  simp only [Array.toList_append, e1, e2, e3, e4, reg, List.append_assoc, List.cons_append,
    List.nil_append]

theorem compileS_whl {L : Layout} {depth : Nat} {c : Exp} {fuel : Nat} {b : Stmt}
    {code : Array Instr} (h : compileS L depth (.whl c fuel b) = .ok code) :
    fuel < 2 ^ 64 ∧ ∃ cc cb, compileE L 0 c = .ok cc ∧ compileS L (depth + 1) b = .ok cb ∧
      ∃ l1 l2 m1 m2 le n1 n2 lt lc lb : Nat, lb = 5 ∧
      code.toList =
        [⟨.mov .q (.reg .rsi) (.imm (BitVec.ofNat 64 fuel)), l1⟩,
          ⟨.mov .q (.mem (hid L depth 0)) (.reg .rsi), l2⟩] ++
        [⟨.mov .q (.reg .rsi) (.mem (hidL L depth 0)), m1⟩,
          ⟨.bin .test .q (.reg .rsi) (.reg .rsi), m2⟩] ++
        [⟨.jcc .e (BitVec.ofNat 64 (n1 + n2 + lenL cc.toList + lt + lc + lenL cb.toList + lb)),
          le⟩] ++
        [⟨.bin .sub .q (.reg .rsi) (.imm 1), n1⟩, ⟨.mov .q (.mem (hid L depth 0)) (.reg .rsi), n2⟩] ++
        cc.toList ++
        [⟨.bin .test .q (.reg .rsi) (.reg .rsi), lt⟩,
          ⟨.jcc .e (BitVec.ofNat 64 (lenL cb.toList + lb)), lc⟩] ++ cb.toList ++
        [⟨.jmp (.rel (rel (-((m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc + lenL cb.toList +
          lb : Nat) : Int)))), lb⟩] := by
  simp only [compileS] at h
  split at h
  · simp only [bind_ok, throw_ok, false_and, exists_false] at h
  rename_i hf
  simp only [bind_ok, pure_ok, stk_ok, stk0, Option.some.injEq, hiddenAddr_ok] at h
  obtain ⟨aF, rfl, r0, rfl, cc, hcc, cb, hcb, c1, hc1, c2, hc2, c3, hc3, tc, htc, bk, hbk,
    xc, hxc, xf, hxf, bc, hbc, rfl⟩ := h
  obtain ⟨l1, l2, e1⟩ := inss2 hc1
  obtain ⟨m1, m2, e2⟩ := inss2 hc2
  obtain ⟨n1, n2, e3⟩ := inss2 hc3
  have hlb := ins_jmp_len hbk
  obtain ⟨lt, rfl⟩ := ins1 htc
  obtain ⟨lc, rfl⟩ := ins1 hxc
  obtain ⟨le, rfl⟩ := ins1 hxf
  obtain ⟨lb', rfl⟩ := ins1 hbc
  have hlb' : lb' = 5 := ins_jmp_len hbc
  subst hlb'
  have hx : (bytes cb : Int) + bk.len = ((lenL cb.toList + 5 : Nat) : Int) := by
    simp [bytes_eq, hlb]
  have hy : (bytes c3 : Int) + bytes cc + lt + lc + bytes cb + bk.len =
      ((n1 + n2 + lenL cc.toList + lt + lc + lenL cb.toList + 5 : Nat) : Int) := by
    simp [bytes_eq, e3, hlb]
  have hz : bytes c2 + le + bytes c3 + bytes cc + lt + lc + bytes cb + bk.len =
      m1 + m2 + le + n1 + n2 + lenL cc.toList + lt + lc + lenL cb.toList + 5 := by
    simp [bytes_eq, e2, e3, hlb]; omega
  simp only [hx, hy, hz, rel_nat]
  refine ⟨by omega, cc, cb, hcc, hcb, l1, l2, m1, m2, le, n1, n2, lt, lc, 5, rfl, ?_⟩
  simp only [Array.toList_append, e1, e2, e3, reg, movImm, List.append_assoc, List.cons_append,
    List.nil_append]

end X64.Proof
