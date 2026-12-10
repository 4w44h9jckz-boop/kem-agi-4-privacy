import KemImpl.NTRU.Common
import Std.Tactic.BVDecide

/-!
# What the reduction and compare-exchange builders compute

Proofs, against `CT.run`, that `modC` and `divmodC` reduce by a constant, that `freeze` returns
a representative of the right class, and that `cswap` (the comparator of the sorting network)
orders two cells. The Barrett bound is proved for every modulus `2 ≤ m < 2^31` in `Nat`; the
masked correction steps and the comparator are 64-bit facts proved by `bv_decide`, so the
theorems that use them depend on its axioms (one per proof, stating that the compiled certificate
checker accepted it).
-/

namespace KemImpl.NTRUCommon
open CT

/-! ## Variables an expression reads -/

def reads : Exp → List Var
  | .const _ => []
  | .var x => [x]
  | .bin _ a b => reads a ++ reads b
  | .un _ a => reads a

theorem eval_set_of_not_mem (σ : State) (x : Var) (w : Word) (e : Exp) (h : x ∉ reads e) :
    eval (σ.set x w) e = eval σ e := by
  induction e with
  | const => rfl
  | var y =>
    simp only [reads, List.mem_singleton] at h
    simp [eval, State.get_set, h]
  | bin op a b iha ihb =>
    simp only [reads, List.mem_append, not_or] at h
    simp [eval, iha h.1, ihb h.2]
  | un op a ih =>
    simp only [reads] at h
    simp [eval, ih h]

theorem eval_store (σ : State) (a : Arr) (i w : Word) (e : Exp) :
    eval (σ.store a i w) e = eval σ e := by
  induction e with
  | const => rfl
  | var y => rfl
  | bin op a b iha ihb => simp [eval, iha, ihb]
  | un op a ih => simp [eval, ih]

/-! ## Barrett reduction -/

/-- With `M = ⌊2^32/m⌋` and `x < 2^32`, the estimate `⌊x M / 2^32⌋` is `⌊x/m⌋` or one less. -/
theorem barrett_nat (X m : Nat) (hm : 0 < m) (hX : X < 2 ^ 32) :
    X * (2 ^ 32 / m) / 2 ^ 32 * m ≤ X ∧ X < (X * (2 ^ 32 / m) / 2 ^ 32 + 2) * m := by
  generalize hM : 2 ^ 32 / m = M
  generalize hq : X * M / 2 ^ 32 = q
  have h1 : q * 2 ^ 32 ≤ X * M := hq ▸ Nat.div_mul_le_self (X * M) (2 ^ 32)
  have h2 : M * m ≤ 2 ^ 32 := hM ▸ Nat.div_mul_le_self (2 ^ 32) m
  have h3 : X * M < 2 ^ 32 * (q + 1) := hq ▸ Nat.lt_mul_div_succ (X * M) (by decide)
  have h4 : 2 ^ 32 < m * (M + 1) := hM ▸ Nat.lt_mul_div_succ (2 ^ 32) hm
  constructor
  · apply Nat.le_of_mul_le_mul_right (c := 2 ^ 32) _ (by decide)
    calc q * m * 2 ^ 32 = q * 2 ^ 32 * m := by rw [Nat.mul_right_comm]
      _ ≤ X * M * m := Nat.mul_le_mul_right m h1
      _ = X * (M * m) := Nat.mul_assoc ..
      _ ≤ X * 2 ^ 32 := Nat.mul_le_mul_left X h2
  · have hK : 0 < 2 ^ 32 := by decide
    generalize 2 ^ 32 = K at *
    apply Nat.lt_of_mul_lt_mul_left (a := K)
    have h5 : X * K ≤ X * (m * (M + 1)) := Nat.mul_le_mul_left X (Nat.le_of_lt h4)
    have h6 : X * M * m < K * (q + 1) * m := Nat.mul_lt_mul_of_pos_right h3 hm
    have h7 : X * m < K * m := Nat.mul_lt_mul_of_pos_right hX hm
    have e1 : X * (m * (M + 1)) = X * M * m + X * m := by
      simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
    have e2 : K * ((q + 2) * m) = K * (q + 1) * m + K * m := by
      show K * ((q + 1 + 1) * m) = _
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; ac_rfl
    rw [Nat.mul_comm K X, e2]
    omega

/-- The masked correction: from `r ∈ [0, 2m)`, subtract `m` and add it back if that borrowed. -/
theorem barrett_fix (r m : UInt64) (hr : r < 2 * m) (hm : m < 0x80000000) :
    (r - m) + (m &&& sarW (r - m) 63) = (if r < m then r else r - m) ∧
      sarW (r - m) 63 = (if r < m then 0xFFFFFFFFFFFFFFFF else 0) := by
  simp only [sarW]
  split <;> constructor <;> bv_decide

theorem barrett_word (x m : UInt64) (hm2 : 2 ≤ m.toNat) (hm : m.toNat < 2 ^ 31)
    (hx : x.toNat < 2 ^ 32) :
    let t := (x * (barrettM m.toNat)) >>> 32
    let r := x - t * m - m
    r + (m &&& sarW r 63) = x % m ∧ t + 1 + sarW r 63 = x / m := by
  intro t r
  have hMle : 2 ^ 32 / m.toNat ≤ 2 ^ 31 :=
    Nat.le_trans (Nat.div_le_div_left hm2 (by decide)) (by decide)
  have hM : (barrettM m.toNat).toNat = 2 ^ 32 / m.toNat := by
    simp only [barrettM, Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hxM : x.toNat * (2 ^ 32 / m.toNat) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hx) hMle) (by decide)
  have ht : t.toNat = x.toNat * (2 ^ 32 / m.toNat) / 2 ^ 32 := by
    simp only [t, UInt64.toNat_shiftRight, UInt64.toNat_mul, hM, Nat.mod_eq_of_lt hxM,
      Nat.shiftRight_eq_div_pow]
    rfl
  obtain ⟨hlo, hhi⟩ := barrett_nat x.toNat m.toNat (by omega) hx
  rw [← ht] at hlo hhi
  generalize hq : t.toNat = q at hlo hhi
  generalize hqm : q * m.toNat = qm at hlo
  have hhi' : x.toNat < qm + 2 * m.toNat := by
    rw [← hqm]; rw [Nat.add_mul] at hhi; omega
  have htm : (t * m).toNat = qm := by
    rw [UInt64.toNat_mul, hq, hqm, Nat.mod_eq_of_lt (by omega)]
  have hle : t * m ≤ x := by rw [UInt64.le_iff_toNat_le, htm]; exact hlo
  have hR : (x - t * m).toNat = x.toNat - qm := by rw [UInt64.toNat_sub_of_le _ _ hle, htm]
  have h2m : (2 * m).toNat = 2 * m.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt] <;> simp <;> omega
  obtain ⟨hfix, hsar⟩ := barrett_fix (x - t * m) m
    (by rw [UInt64.lt_iff_toNat_lt, hR, h2m]; omega)
    (by rw [UInt64.lt_iff_toNat_lt]; simp; omega)
  have hxq : x.toNat = (x.toNat - qm) + q * m.toNat := by omega
  have hmod : x.toNat % m.toNat = (x.toNat - qm) % m.toNat := by
    conv => lhs; rw [hxq]
    exact Nat.add_mul_mod_self_right ..
  have hdiv : x.toNat / m.toNat = (x.toNat - qm) / m.toNat + q := by
    conv => lhs; rw [hxq]
    exact Nat.add_mul_div_right _ _ (by omega)
  refine ⟨?_, ?_⟩
  · show (x - t * m - m) + (m &&& sarW (x - t * m - m) 63) = x % m
    rw [hfix, ← UInt64.toNat_inj, UInt64.toNat_mod, hmod, ← hR]
    split
    · rename_i h
      rw [UInt64.lt_iff_toNat_lt] at h
      exact (Nat.mod_eq_of_lt h).symm
    · rename_i h
      rw [UInt64.lt_iff_toNat_lt] at h
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by rw [hR] at *; omega)]
  · show t + 1 + sarW (x - t * m - m) 63 = x / m
    rw [hsar, ← UInt64.toNat_inj, UInt64.toNat_div, hdiv, ← hR]
    split
    · rename_i h
      rw [UInt64.lt_iff_toNat_lt] at h
      rw [Nat.div_eq_of_lt h, ← hq]
      have : t + 1 + 0xFFFFFFFFFFFFFFFF = t := by bv_decide
      rw [this]; simp
    · rename_i h
      rw [UInt64.lt_iff_toNat_lt] at h
      have h1 : (x - t * m).toNat / m.toNat = 1 := by
        rw [hR] at *
        apply Nat.div_eq_of_lt_le <;> omega
      rw [h1, UInt64.add_zero, UInt64.toNat_add, ← hq]
      simp only [UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by rw [hq]; omega)]
      omega

/-! ## The builders -/

/-- `modC` computes `x mod m`. -/
theorem run_modC (σ : State) (pfx : String) (dst : Var) (m : Nat) (x : Exp)
    (hm2 : 2 ≤ m) (hm : m < 2 ^ 31) (hx : (eval σ x).toNat < 2 ^ 32) :
    (run (modC pfx dst m x) σ).get dst = eval σ x % m.toUInt64 := by
  have hmn : m.toUInt64.toNat = m := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have := (barrett_word (eval σ x) m.toUInt64 (by omega) (by omega) hx).1
  rw [hmn] at this
  simp only [modC, negMask, sar, block, run, eval, State.get_set, ↓reduceIte, Exp.sub_def,
    Exp.add_def, Exp.mul_def, Exp.and_def, Exp.shr_def, Exp.ofNat_def, v_def, BinOp.apply]
  exact this

/-- The temporaries of `divmodC` are distinct. -/
private theorem lits :
    (("t" : String) = "u") = False ∧ (("r" : String) = "u") = False ∧
    (("r" : String) = "t") = False ∧ (("k" : String) = "u") = False ∧
    (("k" : String) = "t") = False ∧ (("k" : String) = "r") = False ∧
    (("u" : String) = "t") = False ∧ (("u" : String) = "r") = False ∧
    (("t" : String) = "r") = False ∧ (("u" : String) = "k") = False ∧
    (("t" : String) = "k") = False ∧ (("r" : String) = "k") = False := by
  simp only [eq_iff_iff, iff_false]; decide

/-- `divmodC` computes the quotient and the remainder. -/
theorem run_divmodC (σ : State) (pfx : String) (qd rd : Var) (m : Nat) (x : Exp)
    (hm2 : 2 ≤ m) (hm : m < 2 ^ 31) (hx : (eval σ x).toNat < 2 ^ 32)
    (hqr : rd ≠ qd) (ht : rd ≠ pfx ++ "t") (hk : rd ≠ pfx ++ "k") :
    (run (divmodC pfx qd rd m x) σ).get qd = eval σ x / m.toUInt64 ∧
      (run (divmodC pfx qd rd m x) σ).get rd = eval σ x % m.toUInt64 := by
  have hmn : m.toUInt64.toNat = m := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have := barrett_word (eval σ x) m.toUInt64 (by omega) (by omega) hx
  rw [hmn] at this
  simp only [divmodC, negMask, sar, block, run, eval, State.get_set, ↓reduceIte, Exp.sub_def,
    Exp.add_def, Exp.mul_def, Exp.and_def, Exp.shr_def, Exp.ofNat_def, v_def, BinOp.apply,
    String.append_right_inj, Ne.symm hqr, ht, hk, lits]
  exact ⟨this.2, this.1⟩

/-- `freeze` returns the centred representative `((x + ⌊m/2⌋) mod m) - ⌊m/2⌋` of a signed `x`. -/
theorem run_freeze (σ : State) (pfx : String) (dst : Var) (m : Nat) (x : Exp)
    (hm2 : 2 ≤ m) (hm : m < 2 ^ 30)
    (hx : -2 ^ 26 < (eval σ x).toBitVec.toInt ∧ (eval σ x).toBitVec.toInt < 2 ^ 26) :
    ((run (freeze pfx dst m x) σ).get dst).toBitVec.toInt =
      ((eval σ x).toBitVec.toInt + (m / 2 : Nat)) % (m : Int) - (m / 2 : Nat) := by
  have hmn : m.toUInt64.toNat = m := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hcn : (m / 2).toUInt64.toNat = m / 2 := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  generalize hk : 2 ^ 26 / m + 1 = k
  have hk1 : m * k ≤ 2 ^ 26 + m := by
    rw [← hk, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (2 ^ 26) m
    omega
  have hk2 : 2 ^ 26 < m * k := hk ▸ Nat.lt_mul_div_succ (2 ^ 26) (by omega)
  have hBn : (m * k + m / 2).toUInt64.toNat = m * k + m / 2 := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (((eval σ x) + (m * k + m / 2).toUInt64).toNat : Int) =
      (eval σ x).toBitVec.toInt + ((m * k + m / 2 : Nat) : Int) := by
    have hc := BitVec.toInt_eq_toNat_cond (eval σ x).toBitVec
    have hlt := (eval σ x).toNat_lt
    rw [UInt64.toNat_add, hBn]
    simp only [UInt64.toNat_toBitVec] at hc
    split at hc <;> omega
  simp only [freeze, block, run, eval, State.get_set, ↓reduceIte, Exp.sub_def, v_def,
    BinOp.apply, hk]
  rw [run_modC σ pfx dst m _ hm2 (by omega) (by simp only [eval, BinOp.apply]; omega)]
  simp only [eval, BinOp.apply]
  generalize hR : (eval σ x + (m * k + m / 2).toUInt64) % m.toUInt64 = R
  have hRn : (R.toNat : Int) = ((eval σ x).toBitVec.toInt + (m / 2 : Nat)) % (m : Int) := by
    rw [← hR, UInt64.toNat_mod, hmn, Int.natCast_emod, hsum]
    have e : (eval σ x).toBitVec.toInt + ((m * k + m / 2 : Nat) : Int) =
        ((eval σ x).toBitVec.toInt + (m / 2 : Nat)) + (m : Int) * (k : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]; omega
    rw [e, Int.add_mul_emod_self_left]
  have hRm : R.toNat < m := by
    rw [← hR, UInt64.toNat_mod, hmn]; exact Nat.mod_lt _ (by omega)
  rw [← hRn]
  have hc := BitVec.toInt_eq_toNat_cond (R - (m / 2).toUInt64).toBitVec
  simp only [UInt64.toNat_toBitVec, UInt64.toNat_sub, hcn] at hc
  split at hc <;> omega

/-! ## Compare-exchange -/

/-- The comparator on two words below `2^63`: ascending for `dir = 0`, descending for
`dir = 2^64 - 1`. -/
theorem cswap_word (x y dir : UInt64) (hx : x < 0x8000000000000000)
    (hy : y < 0x8000000000000000) (hdir : dir = 0 ∨ dir = 0xFFFFFFFFFFFFFFFF) :
    let d := (x ^^^ y) &&& (sarW (y - x) 63 ^^^ dir)
    x ^^^ d = (if (dir = 0) = (x ≤ y) then x else y) ∧
      y ^^^ d = (if (dir = 0) = (x ≤ y) then y else x) := by
  intro d
  simp only [d, sarW]
  rcases hdir with h | h <;> subst h <;> by_cases hxy : x ≤ y <;> simp [hxy] <;> bv_decide

theorem load_set (σ : State) (x : Var) (w : Word) (a : Arr) (i : Word) :
    (σ.set x w).load a i = σ.load a i := rfl

theorem size_store (σ : State) (a : Arr) (i w : Word) (h : i.toNat < (σ.arr a).size) :
    ((σ.store a i w).arr a).size = (σ.arr a).size := by
  simp [State.arr_store, State.setGrow, h]

theorem load_store (σ : State) (a : Arr) (i j w : Word) (h : i.toNat < (σ.arr a).size) :
    (σ.store a i w).load a j = if i = j then w else σ.load a j := by
  simp only [State.load, State.arr_store, State.setGrow, h, ↓reduceIte, ↓reduceDIte]
  split
  · subst_vars; simp [h]
  · rename_i hij
    have : i.toNat ≠ j.toNat := fun e => hij (UInt64.toNat_inj.mp e)
    simp [this]

/-- `cswap` writes the smaller of the two cells first (`dir = 0`) or second
(`dir = 2^64 - 1`), and leaves every other cell alone. The index and direction expressions
must not read the comparator's temporaries. -/
theorem run_cswap (σ : State) (pfx : String) (a : Arr) (lo hi dir : Exp)
    (hr : ∀ e ∈ [lo, hi, dir],
      pfx ++ "x" ∉ reads e ∧ pfx ++ "y" ∉ reads e ∧ pfx ++ "d" ∉ reads e)
    (hlo : (eval σ lo).toNat < (σ.arr a).size) (hhi : (eval σ hi).toNat < (σ.arr a).size)
    (hne : eval σ lo ≠ eval σ hi)
    (hx : σ.load a (eval σ lo) < 0x8000000000000000)
    (hy : σ.load a (eval σ hi) < 0x8000000000000000)
    (hdir : eval σ dir = 0 ∨ eval σ dir = 0xFFFFFFFFFFFFFFFF) :
    let X := σ.load a (eval σ lo); let Y := σ.load a (eval σ hi)
    let σ' := run (cswap pfx a lo hi dir) σ
    σ'.load a (eval σ lo) = (if (eval σ dir = 0) = (X ≤ Y) then X else Y) ∧
      σ'.load a (eval σ hi) = (if (eval σ dir = 0) = (X ≤ Y) then Y else X) ∧
      ∀ j, j ≠ eval σ lo → j ≠ eval σ hi → σ'.load a j = σ.load a j := by
  intro X Y σ'
  obtain ⟨hl1, hl2, hl3⟩ := hr lo (by simp)
  obtain ⟨hh1, hh2, hh3⟩ := hr hi (by simp)
  obtain ⟨hd1, hd2, hd3⟩ := hr dir (by simp)
  obtain ⟨c1, c2⟩ := cswap_word X Y (eval σ dir) hx hy hdir
  generalize hD : (X ^^^ Y) &&& (sarW (Y - X) 63 ^^^ eval σ dir) = D at c1 c2
  have hxy : ("x" : String) ≠ "y" := by decide
  have hxd : ("x" : String) ≠ "d" := by decide
  have hyd : ("y" : String) ≠ "d" := by decide
  have hσ : σ' = ((((σ.set (pfx ++ "x") X).set (pfx ++ "y") Y).set (pfx ++ "d") D).store a
      (eval σ lo) (X ^^^ D)).store a (eval σ hi) (Y ^^^ D) := by
    simp only [σ', cswap, ld, st, negMask, sar, block, run, eval, Exp.xor_def, Exp.and_def,
      Exp.sub_def, Exp.ofNat_def, v_def, BinOp.apply, State.get_set, State.get_store,
      String.append_right_inj, eval_store, eval_set_of_not_mem, hl1, hl2, hl3, hh1, hh2, hh3,
      hd1, hd2, not_false_eq_true, hxy.symm, hxd.symm, hyd.symm,
      ↓reduceIte, load_set, X, Y, hD]
  have hs1 : (eval σ lo).toNat <
      ((((σ.set (pfx ++ "x") X).set (pfx ++ "y") Y).set (pfx ++ "d") D).arr a).size := hlo
  have hs2 : (eval σ hi).toNat < (((((σ.set (pfx ++ "x") X).set (pfx ++ "y") Y).set
      (pfx ++ "d") D).store a (eval σ lo) (X ^^^ D)).arr a).size := by
    rw [size_store _ _ _ _ hs1]; exact hhi
  rw [hσ]
  refine ⟨?_, ?_, ?_⟩
  · rw [load_store _ _ _ _ _ hs2, ite_eq_right (Ne.symm hne), load_store _ _ _ _ _ hs1, ite_eq_left rfl, c1]
  · rw [load_store _ _ _ _ _ hs2, ite_eq_left rfl, c2]
  · intro j hj1 hj2
    rw [load_store _ _ _ _ _ hs2, ite_eq_right (Ne.symm hj2), load_store _ _ _ _ _ hs1,
      ite_eq_right (Ne.symm hj1)]
    rfl

end KemImpl.NTRUCommon
