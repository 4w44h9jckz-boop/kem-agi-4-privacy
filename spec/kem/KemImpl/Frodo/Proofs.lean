import KemImpl.Frodo

/-!
# Arithmetic lemmas for the FrodoKEM implementation

The implementation computes on 64-bit words and reduces modulo `q = 2^D` (`D = 15` or `16`)
by masking with `q - 1`. The lemmas below connect these word operations to the natural-number
operations of the specification (`KemSpec.Frodo`):
- masking is reduction mod `2^D` (`eval_mask`);
- a multiply-accumulate that wraps modulo `2^64`, reduced mod `2^D`, is the exact dot product
  mod `2^D` (`dot_mod`), and a wrapping subtraction reduced mod `q` is `matSub`'s
  `(c + q - a mod q) mod q` (`sub_mod`); together they give one entry of `M = C - B' S`
  (`entry_sub_dot`);
- the comparison `(T - t) >> 63` of the CDF sampler is the bit `[t > T]` (`cmp_bit`);
- `ecE` and `dcE` compute `ec` and `dc` of one coefficient (`ecE_toNat`, `dcE_toNat` and their
  instances for each parameter set);
- `dc` inverts `ec` up to an error below `2^(D - B - 1)` in either direction (`dc_ec_*`).

All proofs are checked by the kernel; none uses `bv_decide` or `native_decide`.
-/

namespace KemImpl.Frodo.Proofs

open CT KemSpec.Frodo KemImpl.Frodo

/-! ## Constants and masks -/

theorem toNat_cN (σ : State) (n : Nat) (h : n < 2 ^ 64) : (eval σ (cN n)).toNat = n := by
  simp [cN, eval, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem pow_lt64 (k : Nat) (h : k ≤ 16) : 2 ^ k < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) (by omega)

/-- Masking with `2^D - 1` is reduction mod `2^D`. -/
theorem eval_mask (D : Nat) (hD : D ≤ 64) (σ : State) (e : Exp) :
    (eval σ (e &&& cN (2 ^ D - 1))).toNat = (eval σ e).toNat % 2 ^ D := by
  have h1 : 2 ^ D - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (by decide : 2 > 0) hD
    have := Nat.one_le_two_pow (n := D)
    omega
  simp only [Exp.and_def, eval, BinOp.apply, UInt64.toNat_and]
  rw [toNat_cN _ _ h1, Nat.and_two_pow_sub_one_eq_mod]

/-! ## Matrix entries modulo `q` -/

/-- A multiply-accumulate on 64-bit words, reduced mod `2^D` for `D ≤ 64`, is the exact dot
product mod `2^D` (the loop body `acc := acc + b * c` of the matrix products). -/
theorem dot_mod (D : Nat) (hD : D ≤ 64) (l : List (Word × Word)) (a0 : Word) :
    (l.foldl (fun acc bc => acc + bc.1 * bc.2) a0).toNat % 2 ^ D =
      (a0.toNat + (l.map fun bc => bc.1.toNat * bc.2.toNat).sum) % 2 ^ D := by
  have hmod : ∀ x, x % 2 ^ 64 % 2 ^ D = x % 2 ^ D := fun x =>
    Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hD)
  induction l generalizing a0 with
  | nil => simp
  | cons bc l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, UInt64.toNat_add, UInt64.toNat_mul]
    generalize a0.toNat = a
    generalize bc.1.toNat * bc.2.toNat = b
    generalize (l.map fun bc => bc.1.toNat * bc.2.toNat).sum = s
    rw [Nat.add_mod ((a + b % 2 ^ 64) % 2 ^ 64), hmod, ← Nat.add_mod, Nat.add_mod (a + b % 2 ^ 64),
      Nat.add_mod a (b % 2 ^ 64), hmod, ← Nat.add_mod a b, ← Nat.add_mod,
      Nat.add_assoc]

/-- A wrapping subtraction reduced mod `q = 2^D` is `matSub`'s `(c + q - a mod q) mod q`, for
`c < q`. -/
theorem sub_mod (D : Nat) (hD : D = 15 ∨ D = 16) (c a : Word) (hc : c.toNat < 2 ^ D) :
    (c - a).toNat % 2 ^ D = (c.toNat + 2 ^ D - a.toNat % 2 ^ D) % 2 ^ D := by
  have := UInt64.toNat_lt a
  rw [UInt64.toNat_sub]
  rcases hD with rfl | rfl <;> omega

/-- One entry of `M = C - B' S` in decapsulation: `(c - Σ b_k s_k) mod q` on words is
`(c + q - (Σ b_k s_k mod q)) mod q` on naturals, which is `matSub p C (matMul p B' S ..)`. -/
theorem entry_sub_dot (D : Nat) (hD : D = 15 ∨ D = 16) (c : Word) (l : List (Word × Word))
    (hc : c.toNat < 2 ^ D) :
    (c - l.foldl (fun acc bc => acc + bc.1 * bc.2) 0).toNat % 2 ^ D =
      (c.toNat + 2 ^ D - (l.map fun bc => bc.1.toNat * bc.2.toNat).sum % 2 ^ D) % 2 ^ D := by
  have hD64 : D ≤ 64 := by omega
  rw [sub_mod D hD _ _ hc, dot_mod D hD64]
  simp

/-! ## The CDF comparison -/

/-- `(T - t) >> 63 = [t > T]` for `t, T < 2^63` (the sampler has `t, T < 2^15`). -/
theorem cmp_bit (T t : Word) (hT : T.toNat < 2 ^ 63) (ht : t.toNat < 2 ^ 63) :
    ((T - t) >>> 63).toNat = if T.toNat < t.toNat then 1 else 0 := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_sub]
  simp only [show (63 : UInt64).toNat % 64 = 63 from rfl, Nat.shiftRight_eq_div_pow]
  split <;> omega

/-! ## Encoding and decoding one coefficient -/

/-- `ecE` on a `B`-bit value is `ec`. -/
theorem ecE_toNat (p : Params) (hD : p.D ≤ 16) (hB : p.B ≤ p.D) (σ : State) (x : Exp) :
    (eval σ (ecE p (x &&& cN (2 ^ p.B - 1)))).toNat = ec p ((eval σ x).toNat % 2 ^ p.B) := by
  simp only [ecE, Exp.and_def, Exp.shl_def, eval, BinOp.apply, UInt64.toNat_and,
    UInt64.toNat_shiftLeft]
  rw [toNat_cN _ _ (by have := pow_lt64 p.B (by omega); omega), toNat_cN _ _ (by omega),
    Nat.mod_eq_of_lt (a := p.D - p.B) (by omega), Nat.shiftLeft_eq,
    Nat.and_two_pow_sub_one_eq_mod]
  have hv := Nat.mod_lt (eval σ x).toNat (Nat.two_pow_pos p.B)
  generalize (eval σ x).toNat % 2 ^ p.B = val at *
  have hq : p.q = 2 ^ (p.D - p.B) * 2 ^ p.B := by
    rw [Params.q, ← Nat.pow_add]; congr 1; omega
  have hlt : val * 2 ^ (p.D - p.B) < 2 ^ 64 := by
    have := pow_lt64 p.D hD
    calc val * 2 ^ (p.D - p.B) < 2 ^ p.B * 2 ^ (p.D - p.B) :=
          Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
      _ = 2 ^ p.D := by rw [← Nat.pow_add]; congr 1; omega
      _ < 2 ^ 64 := this
  rw [Nat.mod_eq_of_lt hlt, ec, hq, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- `dcE` as natural-number arithmetic. -/
theorem dcE_toNat (p : Params) (hD : p.D ≤ 16) (hB : p.B < p.D) (σ : State) (x : Exp) :
    (eval σ (dcE p x)).toNat =
      ((eval σ x).toNat + 2 ^ (p.D - p.B - 1)) % 2 ^ 64 / 2 ^ (p.D - p.B) % 2 ^ p.B := by
  simp only [dcE, Exp.and_def, Exp.add_def, Exp.shr_def, eval, BinOp.apply, UInt64.toNat_and,
    UInt64.toNat_shiftRight, UInt64.toNat_add]
  rw [toNat_cN _ _ (by have := pow_lt64 (p.D - p.B - 1) (by omega); omega),
    toNat_cN _ _ (by omega), toNat_cN _ _ (by have := pow_lt64 p.B (by omega); omega),
    Nat.mod_eq_of_lt (a := p.D - p.B) (by omega), Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod]

theorem ecE_frodo640 (e : Bool) (prg : PRG) (σ : State) (x : Exp) :
    (eval σ (ecE (frodo640 e prg) (x &&& cN (2 ^ (frodo640 e prg).B - 1)))).toNat =
      ec (frodo640 e prg) ((eval σ x).toNat % 2 ^ (frodo640 e prg).B) :=
  ecE_toNat _ (by simp [frodo640, mk]) (by simp [frodo640, mk]) σ x

theorem ecE_frodo976 (e : Bool) (prg : PRG) (σ : State) (x : Exp) :
    (eval σ (ecE (frodo976 e prg) (x &&& cN (2 ^ (frodo976 e prg).B - 1)))).toNat =
      ec (frodo976 e prg) ((eval σ x).toNat % 2 ^ (frodo976 e prg).B) :=
  ecE_toNat _ (by simp [frodo976, mk]) (by simp [frodo976, mk]) σ x

theorem ecE_frodo1344 (e : Bool) (prg : PRG) (σ : State) (x : Exp) :
    (eval σ (ecE (frodo1344 e prg) (x &&& cN (2 ^ (frodo1344 e prg).B - 1)))).toNat =
      ec (frodo1344 e prg) ((eval σ x).toNat % 2 ^ (frodo1344 e prg).B) :=
  ecE_toNat _ (by simp [frodo1344, mk]) (by simp [frodo1344, mk]) σ x

/-- `dcE = dc` on entries below `q = 2^15` (FrodoKEM-640, `B = 2`). -/
theorem dcE_frodo640 (e : Bool) (prg : PRG) (σ : State) (x : Exp)
    (h : (eval σ x).toNat < 2 ^ 15) :
    (eval σ (dcE (frodo640 e prg) x)).toNat = dc (frodo640 e prg) (eval σ x).toNat := by
  rw [dcE_toNat _ (by simp [frodo640, mk]) (by simp [frodo640, mk])]
  simp only [dc, Params.q, frodo640, mk]
  omega

/-- `dcE = dc` on entries below `q = 2^16` (FrodoKEM-976, `B = 3`). -/
theorem dcE_frodo976 (e : Bool) (prg : PRG) (σ : State) (x : Exp)
    (h : (eval σ x).toNat < 2 ^ 16) :
    (eval σ (dcE (frodo976 e prg) x)).toNat = dc (frodo976 e prg) (eval σ x).toNat := by
  rw [dcE_toNat _ (by simp [frodo976, mk]) (by simp [frodo976, mk])]
  simp only [dc, Params.q, frodo976, mk]
  omega

/-- `dcE = dc` on entries below `q = 2^16` (FrodoKEM-1344, `B = 4`). -/
theorem dcE_frodo1344 (e : Bool) (prg : PRG) (σ : State) (x : Exp)
    (h : (eval σ x).toNat < 2 ^ 16) :
    (eval σ (dcE (frodo1344 e prg) x)).toNat = dc (frodo1344 e prg) (eval σ x).toNat := by
  rw [dcE_toNat _ (by simp [frodo1344, mk]) (by simp [frodo1344, mk])]
  simp only [dc, Params.q, frodo1344, mk]
  omega

/-! ## Decoding inverts encoding up to the error bound

`dc(ec(v) + err mod q) = v` for `-2^(D-B-1) ≤ err < 2^(D-B-1)`; a negative error `-e` is
written `q - e`. -/

theorem dc_ec_frodo640 (e : Bool) (prg : PRG) (v err : Nat) (hv : v < 2 ^ 2) :
    (err < 2 ^ 12 → dc (frodo640 e prg) ((ec (frodo640 e prg) v + err) % 2 ^ 15) = v) ∧
    (err ≤ 2 ^ 12 →
      dc (frodo640 e prg) ((ec (frodo640 e prg) v + 2 ^ 15 - err) % 2 ^ 15) = v) := by
  simp only [dc, ec, Params.q, frodo640, mk]
  constructor <;> intro _ <;> omega

theorem dc_ec_frodo976 (e : Bool) (prg : PRG) (v err : Nat) (hv : v < 2 ^ 3) :
    (err < 2 ^ 12 → dc (frodo976 e prg) ((ec (frodo976 e prg) v + err) % 2 ^ 16) = v) ∧
    (err ≤ 2 ^ 12 →
      dc (frodo976 e prg) ((ec (frodo976 e prg) v + 2 ^ 16 - err) % 2 ^ 16) = v) := by
  simp only [dc, ec, Params.q, frodo976, mk]
  constructor <;> intro _ <;> omega

theorem dc_ec_frodo1344 (e : Bool) (prg : PRG) (v err : Nat) (hv : v < 2 ^ 4) :
    (err < 2 ^ 11 → dc (frodo1344 e prg) ((ec (frodo1344 e prg) v + err) % 2 ^ 16) = v) ∧
    (err ≤ 2 ^ 11 →
      dc (frodo1344 e prg) ((ec (frodo1344 e prg) v + 2 ^ 16 - err) % 2 ^ 16) = v) := by
  simp only [dc, ec, Params.q, frodo1344, mk]
  constructor <;> intro _ <;> omega

end KemImpl.Frodo.Proofs
