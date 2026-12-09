import KemImpl.Kopis

/-!
# Kopis kernels: the implementation's per-coefficient formulas equal the specification's

For every 64-bit input (or every input in the stated range), the expression a program uses
for one coefficient computes what the specification computes for that coefficient:

* `compress10_correct`, `compressToR10_coeff`: `CompressToR10`;
* `decodeE_correct`, `decodeMsg_coeff`: `DecodeMsg(v − (cm << (10 − t)))` in decryption;
* `cmE_correct`, `compressToRt_coeff`: `CompressToRt(v' − (m << 9))` in encryption;
* `secretCoeff_correct`: one `GenSecret` coefficient from its `μ` bits, as the difference of
  the Hamming weights of the two `μ/2`-bit slices, mod `2¹³` (checked on every `μ`-bit value).

The `…_coeff` lemmas read the coefficient off the specification's array functions; the
`…_correct` lemmas evaluate the implementation's expression. The implementation reduces its
accumulators only here, so the inputs `x` are arbitrary 64-bit words and the specification sees
`x mod 2¹⁰` or `x mod 2¹³`.

The proofs use `simp`, `omega` and `decide`; no `bv_decide`.
-/

namespace KemImpl.Kopis.Proofs
open CT KemImpl.Kopis KemImpl.Kopis.Poly KemSpec.Kopis

theorem and_mask13 (x : Nat) : x &&& 8191 = x % 8192 := Nat.and_two_pow_sub_one_eq_mod x 13
theorem and_mask10 (x : Nat) : x &&& 1023 = x % 1024 := Nat.and_two_pow_sub_one_eq_mod x 10
theorem toNat_toUInt64' (n : Nat) : n.toUInt64.toNat = n % 2 ^ 64 := UInt64.toNat_ofNat

/-- Turn a statement about `UInt64` arithmetic into one about `Nat` and close it with `omega`. -/
macro "coeff_tac" : tactic => `(tactic| (
  simp only [UInt64.toNat_shiftRight, UInt64.toNat_and, UInt64.toNat_add, UInt64.toNat_sub,
    UInt64.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, UInt64.reduceToNat,
    toNat_toUInt64'] at *
  simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul,
    and_mask13, and_mask10] at *
  omega))

def IsKopis (P : Params) : Prop := P = kopis512 ∨ P = kopis768 ∨ P = kopis1024

/-! ## CompressToR10 -/

/-- Coefficient of `CompressToR10(v)` for a coefficient `a` of `v`: `(((a + 4) mod 2¹³) >> 3)
as R10`. -/
def specCompress10 (a : Nat) : Nat := (((a + 4) % 2 ^ 13) >>> 3) % 2 ^ 10

theorem compressToR10_coeff (vv : PolyVec) (j i : Nat) (hj : j < vv.size) (hi : i < 256) :
    ((compressToR10 vv)[j]!)[i]! = specCompress10 (vv[j]!)[i]! := by
  simp only [compressToR10, Poly.asRn, Poly.shiftRight, Poly.add, Poly.const, specCompress10]
  rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj]
  simp [hi]

theorem compress10_correct (σ : State) (e : Exp) :
    (eval σ (compress10 e)).toNat = specCompress10 ((eval σ e).toNat % 2 ^ 13) := by
  simp only [compress10, Exp.add_def, Exp.and_def, Exp.shr_def, Exp.ofNat_def, eval, BinOp.apply,
    specCompress10]
  generalize eval σ e = w
  coeff_tac

/-! ## DecodeMsg in decryption -/

/-- Coefficient of `DecodeMsg(v − ((cm as R10) << (10 − t)))` for coefficients `v` and `cm`. -/
def specDecode (t v cm : Nat) : Nat :=
  let cm10 := ((cm % 2 ^ 10) <<< (10 - t)) % 2 ^ 10
  let d := (v + 2 ^ 10 - cm10 % 2 ^ 10) % 2 ^ 10
  let h2 := 2 ^ 8 - 2 ^ (10 - t - 1) + 4
  (((d + h2) % 2 ^ 10) >>> 9) % 2 ^ 1

theorem decodeMsg_coeff (P : Params) (vv cm : Poly) (i : Nat) (hi : i < 256) (hc : i < cm.size) :
    (decodeMsg P (Poly.sub 10 vv (Poly.shiftLeft 10 (Poly.asRn 10 cm) (10 - P.t))))[i]! =
      specDecode P.t vv[i]! cm[i]! := by
  simp [decodeMsg, Poly.asRn, Poly.shiftRight, Poly.add, Poly.sub, Poly.shiftLeft, Poly.const,
    specDecode, hi, getElem!_pos, hc]

theorem decodeE_correct (P : Params) (hP : IsKopis P) (σ : State) (x w : Exp) :
    (eval σ (decodeE P x w)).toNat = specDecode P.t ((eval σ x).toNat % 2 ^ 10) (eval σ w).toNat := by
  rcases hP with rfl | rfl | rfl <;>
  · simp only [decodeE, Poly.c, Exp.add_def, Exp.sub_def, Exp.shl_def, Exp.and_def, Exp.shr_def,
      Exp.ofNat_def, eval, BinOp.apply, specDecode, kopis512, kopis768, kopis1024]
    generalize eval σ x = a
    generalize eval σ w = b
    coeff_tac

/-! ## CompressToRt in encryption -/

/-- Coefficient of `CompressToRt(v' − ((m as R10) << 9))` for coefficients `v'` and `m`. -/
def specCm (t v m : Nat) : Nat :=
  let m9 := ((m % 2 ^ 10) <<< 9) % 2 ^ 10
  let d := (v + 2 ^ 10 - m9 % 2 ^ 10) % 2 ^ 10
  (((d + 4) % 2 ^ 10) >>> (10 - t)) % 2 ^ t

theorem compressToRt_coeff (P : Params) (vv m : Poly) (i : Nat) (hi : i < 256) (hm : i < m.size) :
    (compressToRt P (Poly.sub 10 vv (Poly.shiftLeft 10 (Poly.asRn 10 m) 9)))[i]! =
      specCm P.t vv[i]! m[i]! := by
  simp [compressToRt, Poly.asRn, Poly.shiftRight, Poly.add, Poly.sub, Poly.shiftLeft, Poly.const,
    specCm, hi, getElem!_pos, hm]

theorem cmE_correct (P : Params) (hP : IsKopis P) (σ : State) (x w : Exp) :
    (eval σ (cmE P x w)).toNat = specCm P.t ((eval σ x).toNat % 2 ^ 10) (eval σ w).toNat := by
  rcases hP with rfl | rfl | rfl <;>
  · simp only [cmE, Poly.c, Exp.add_def, Exp.sub_def, Exp.shl_def, Exp.and_def, Exp.shr_def,
      Exp.ofNat_def, eval, BinOp.apply, specCm, kopis512, kopis768, kopis1024]
    generalize eval σ x = a
    generalize eval σ w = b
    coeff_tac

/-! ## GenSecret -/

/-- The specification's coefficient for a `μ`-bit window `n`: the first `μ/2` bits are
`vals[2k]`, the next `μ/2` are `vals[2k+1]` (`bit_slices`), and the coefficient is
`hamming(vals[2k]) − hamming(vals[2k+1])` mod `2¹³`. -/
def specSecret (P : Params) (n : Nat) : Nat :=
  let bits := toBitsLe P.mu n
  (hamming (bits.take (P.mu / 2)) + 2 ^ 13 - hamming (bits.drop (P.mu / 2))) % 2 ^ 13

/-- The implementation's coefficient as a function of the window. -/
def implSecret (P : Params) (w : UInt64) : UInt64 := eval {} (secretCoeff P (.const w))

theorem secretCoeff_eval (P : Params) (hP : IsKopis P) (σ : State) (x : Exp) :
    eval σ (secretCoeff P x) = implSecret P (eval σ x) := by
  rcases hP with rfl | rfl | rfl <;> rfl

theorem secretCoeff_table (P : Params) (hP : IsKopis P) :
    ∀ n, n < 2 ^ P.mu → (implSecret P n.toUInt64).toNat = specSecret P n := by
  rcases hP with rfl | rfl | rfl <;> decide +kernel

theorem secretCoeff_correct (P : Params) (hP : IsKopis P) (σ : State) (x : Exp)
    (hx : (eval σ x).toNat < 2 ^ P.mu) :
    (eval σ (secretCoeff P x)).toNat = specSecret P (eval σ x).toNat := by
  rw [secretCoeff_eval P hP]
  have h := secretCoeff_table P hP _ hx
  -- `n.toUInt64` with `n = w.toNat` is `w`
  rwa [Nat.toUInt64, UInt64.ofNat_toNat] at h

end KemImpl.Kopis.Proofs
