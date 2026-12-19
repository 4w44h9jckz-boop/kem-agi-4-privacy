import WasmProof.Defs

/-!
# What `compileE` and `compileS` return, case by case
-/

namespace WasmProof

open Wasm WasmEmit CT

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem varOff_ok {L : Layout} {x : Var} {off : Nat} :
    varOff L x = .ok off ↔ ∃ k, L.slots[x]? = some k ∧ off = 8 * k := by
  unfold varOff
  cases hk : L.slots[x]? <;> simp [eq_comm]

theorem varOff_ok' {L : Layout} {x : Var} {off : Nat} (h : varOff L x = .ok off) :
    ∃ k, L.slots[x]? = some k ∧ off = 8 * k ∧ varOffD L x = off := by
  obtain ⟨k, hk, rfl⟩ := varOff_ok.1 h
  exact ⟨k, hk, rfl, by simp [varOffD, hk]⟩

theorem arrInfo_ok {L : Layout} {a : Arr} {oc : Nat × Nat} :
    arrInfo L a = .ok oc ↔ L.arrs[a]? = some oc := by
  unfold arrInfo; split <;> simp_all

theorem arrInfo_ok' {L : Layout} {a : Arr} {oc : Nat × Nat} (h : arrInfo L a = .ok oc) :
    L.arrs[a]? = some oc ∧ arrD L a = oc := by
  have h' := arrInfo_ok.1 h
  exact ⟨h', by simp [arrD, h']⟩

section
variable {L : Layout} {code : List Instr}

theorem compileE_const {w : Word} (h : compileE L (.const w) = .ok code) :
    code = [.i64_const w] := by
  simp only [compileE, pure_ok] at h
  exact h.symm

theorem compileE_var {x : Var} (h : compileE L (.var x) = .ok code) :
    ∃ off, varOff L x = .ok off ∧ code = getSlot off := by
  simp only [compileE, bind_ok, pure_ok] at h
  obtain ⟨off, h1, rfl⟩ := h
  exact ⟨off, h1, rfl⟩

theorem compileE_bin {op : BinOp} {a b : Exp} (h : compileE L (.bin op a b) = .ok code) :
    ∃ ca cb, compileE L a = .ok ca ∧ compileE L b = .ok cb ∧ code = ca ++ cb ++ binOp op := by
  simp only [compileE, bind_ok, pure_ok] at h
  obtain ⟨ca, h1, cb, h2, rfl⟩ := h
  exact ⟨ca, cb, h1, h2, rfl⟩

theorem compileE_not {a : Exp} (h : compileE L (.un .not a) = .ok code) :
    ∃ ca, compileE L a = .ok ca ∧
      code = ca ++ [.i64_const 0xffffffffffffffff, i64op .xor] := by
  simp only [compileE, bind_ok, pure_ok] at h
  obtain ⟨ca, h1, rfl⟩ := h
  exact ⟨ca, h1, rfl⟩

theorem compileE_neg {a : Exp} (h : compileE L (.un .neg a) = .ok code) :
    ∃ ca, compileE L a = .ok ca ∧ code = .i64_const 0 :: ca ++ [i64op .sub] := by
  simp only [compileE, bind_ok, pure_ok] at h
  obtain ⟨ca, h1, rfl⟩ := h
  exact ⟨ca, h1, rfl⟩

variable {depth : Nat}

theorem compileS_skip (h : compileS L depth .skip = .ok code) : code = [] := by
  simp only [compileS, pure_ok] at h
  exact h.symm

theorem compileS_assign {x : Var} {e : Exp} (h : compileS L depth (.assign x e) = .ok code) :
    ∃ off ce, varOff L x = .ok off ∧ compileE L e = .ok ce ∧ code = setSlot off ce := by
  simp only [compileS, bind_ok, pure_ok] at h
  obtain ⟨off, h1, ce, h2, rfl⟩ := h
  exact ⟨off, ce, h1, h2, rfl⟩

theorem compileS_declassify {x : Var} {e : Exp}
    (h : compileS L depth (.declassify x e) = .ok code) :
    ∃ off ce, varOff L x = .ok off ∧ compileE L e = .ok ce ∧ code = setSlot off ce := by
  simp only [compileS, bind_ok, pure_ok] at h
  obtain ⟨off, h1, ce, h2, rfl⟩ := h
  exact ⟨off, ce, h1, h2, rfl⟩

theorem compileS_load {x : Var} {a : Arr} {i : Exp}
    (h : compileS L depth (.load x a i) = .ok code) :
    ∃ o cap ci off, arrInfo L a = .ok (o, cap) ∧ compileE L i = .ok ci ∧
      varOff L x = .ok off ∧
      code = ci ++ [.local_set idx] ++ setSlot off (loadAt o cap) := by
  simp only [compileS, bind_ok, pure_ok] at h
  obtain ⟨⟨o, cap⟩, h1, ci, h2, off, h3, rfl⟩ := h
  exact ⟨o, cap, ci, off, h1, h2, h3, rfl⟩

theorem compileS_store {a : Arr} {i e : Exp}
    (h : compileS L depth (.store a i e) = .ok code) :
    ∃ o cap ci ce, arrInfo L a = .ok (o, cap) ∧ compileE L i = .ok ci ∧
      compileE L e = .ok ce ∧
      code = ci ++ [.local_set idx] ++ elemAddr [.local_get idx] ++ ce ++
        [.local_get idx, .i64_const cap.toUInt64, .irel .i64 .ge_u,
         .if_ .none [.unreachable] [], .i64_store (word o)] := by
  simp only [compileS, bind_ok, pure_ok] at h
  obtain ⟨⟨o, cap⟩, h1, ci, h2, ce, h3, rfl⟩ := h
  exact ⟨o, cap, ci, ce, h1, h2, h3, rfl⟩

theorem compileS_seq {s t : Stmt} (h : compileS L depth (.seq s t) = .ok code) :
    ∃ cs ct, compileS L depth s = .ok cs ∧ compileS L depth t = .ok ct ∧ code = cs ++ ct := by
  simp only [compileS, bind_ok, pure_ok] at h
  obtain ⟨cs, h1, ct, h2, rfl⟩ := h
  exact ⟨cs, ct, h1, h2, rfl⟩

theorem compileS_ite {c : Exp} {s t : Stmt} (h : compileS L depth (.ite c s t) = .ok code) :
    ∃ cc cs ct, compileE L c = .ok cc ∧ compileS L depth s = .ok cs ∧
      compileS L depth t = .ok ct ∧
      code = cc ++ [.i64_const 0, .irel .i64 .ne, .if_ .none cs ct] := by
  simp only [compileS, bind_ok, pure_ok] at h
  obtain ⟨cc, h1, cs, h2, ct, h3, rfl⟩ := h
  exact ⟨cc, cs, ct, h1, h2, h3, rfl⟩

/-- The code of a `for` loop before its `block`. -/
def loopInit (aLo aN aK : Nat) (clo chi : List Instr) : List Instr :=
  setSlot aLo clo ++ setSlot aN chi ++
    setSlot aN (getSlot aN ++ getSlot aLo ++ [i64op .sub, .i64_const 0] ++
      getSlot aN ++ getSlot aLo ++ [.irel .i64 .ge_u, .select]) ++
    setSlot aK [.i64_const 0]

/-- The start of each iteration: leave when `k ≥ count`, then `i := lo + k`. -/
def loopTop (aLo aN aK offI : Nat) : List Instr :=
  getSlot aK ++ getSlot aN ++ [.irel .i64 .ge_u, .br_if 1] ++
    setSlot offI (getSlot aLo ++ getSlot aK ++ [i64op .add])

/-- The end of each iteration: `k := k + 1`, and back to the start. -/
def loopNext (aK : Nat) : List Instr :=
  setSlot aK (getSlot aK ++ [.i64_const 1, i64op .add]) ++ [.br 0]

theorem compileS_loop {i : Var} {lo hi : Exp} {b : Stmt}
    (h : compileS L depth (.loop i lo hi b) = .ok code) :
    ∃ offI clo chi cb, varOff L i = .ok offI ∧ compileE L lo = .ok clo ∧
      compileE L hi = .ok chi ∧ compileS L (depth + 1) b = .ok cb ∧
      code = loopInit (hiddenOff L depth 0) (hiddenOff L depth 1) (hiddenOff L depth 2) clo chi ++
        [.block .none [.loop .none (loopTop (hiddenOff L depth 0) (hiddenOff L depth 1)
          (hiddenOff L depth 2) offI ++ cb ++ loopNext (hiddenOff L depth 2))]] := by
  simp only [compileS, bind_ok, pure_ok] at h
  obtain ⟨offI, h1, clo, h2, chi, h3, cb, h4, rfl⟩ := h
  exact ⟨offI, clo, chi, cb, h1, h2, h3, h4, rfl⟩

/-- The start of each round of a `while` loop: leave when the fuel is 0, take 1 from it, and
leave when the condition is 0. -/
def whlTop (aF : Nat) (cc : List Instr) : List Instr :=
  getSlot aF ++ [.ieqz .i64, .br_if 1] ++
    setSlot aF (getSlot aF ++ [.i64_const 1, i64op .sub]) ++ cc ++ [.ieqz .i64, .br_if 1]

theorem compileS_whl {c : Exp} {fuel : Nat} {b : Stmt}
    (h : compileS L depth (.whl c fuel b) = .ok code) :
    fuel < 2 ^ 64 ∧ ∃ cc cb, compileE L c = .ok cc ∧ compileS L (depth + 1) b = .ok cb ∧
      code = setSlot (hiddenOff L depth 0) [.i64_const fuel.toUInt64] ++
        [.block .none [.loop .none (whlTop (hiddenOff L depth 0) cc ++ cb ++ [.br 0])]] := by
  unfold compileS at h
  by_cases hf : fuel ≥ 2 ^ 64
  · simp [hf, throw, throwThe, MonadExceptOf.throw] at h
    cases h
  · simp only [hf, ite_false, bind_ok, pure_ok] at h
    obtain ⟨cc, h1, cb, h2, rfl⟩ := h
    exact ⟨by omega, cc, cb, h1, h2, rfl⟩

end

end WasmProof
