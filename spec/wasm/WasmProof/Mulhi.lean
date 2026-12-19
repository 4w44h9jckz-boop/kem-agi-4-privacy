import WasmProof.Pieces

/-!
# `mulhi` from 32-bit halves

`mulhiCode` computes the high word of the 128-bit product of two words from their 32-bit
halves (`WasmEmit.mulhiCode`). `mulhi_nat` is the arithmetic: no partial sum overflows 64
bits, and the result is `⌊a b / 2^64⌋`. `run_mulhi` runs the code.
-/

namespace WasmProof

open Wasm WasmEmit CT

theorem expand4 (ah al bh bl : Nat) :
    (2 ^ 32 * ah + al) * (2 ^ 32 * bh + bl) =
      2 ^ 64 * (ah * bh) + 2 ^ 32 * (ah * bl) + 2 ^ 32 * (al * bh) + al * bl := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm ah (2 ^ 32),
    Nat.mul_left_comm al (2 ^ 32)]
  omega

theorem mulhi_nat (A B : Nat) (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) :
    let ah := A / 2 ^ 32; let al := A % 2 ^ 32; let bh := B / 2 ^ 32; let bl := B % 2 ^ 32
    let tmp := ah * bl + al * bl / 2 ^ 32
    let u := al * bh + tmp % 2 ^ 32
    tmp < 2 ^ 64 ∧ u < 2 ^ 64 ∧ ah * bh + tmp / 2 ^ 32 < 2 ^ 64 ∧
      ah * bh + tmp / 2 ^ 32 + u / 2 ^ 32 = A * B / 2 ^ 64 := by
  intro ah al bh bl tmp u
  have eA : A = 2 ^ 32 * ah + al := (Nat.div_add_mod A (2 ^ 32)).symm
  have eB : B = 2 ^ 32 * bh + bl := (Nat.div_add_mod B (2 ^ 32)).symm
  have ha : ah < 2 ^ 32 := by omega
  have hal : al < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb : bh < 2 ^ 32 := by omega
  have hbl : bl < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hAB : A * B = 2 ^ 64 * (ah * bh) + 2 ^ 32 * (ah * bl) + 2 ^ 32 * (al * bh) + al * bl := by
    rw [eA, eB]; exact expand4 ah al bh bl
  have p1 : ah * bh ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have p2 : ah * bl ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have p3 : al * bh ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have p4 : al * bl ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hlt : A * B < 2 ^ 128 := by
    have := Nat.mul_lt_mul_of_lt_of_le hA (Nat.le_of_lt hB) (by omega)
    simpa using this
  have htmp : tmp = ah * bl + al * bl / 2 ^ 32 := rfl
  have hu : u = al * bh + tmp % 2 ^ 32 := rfl
  clear_value ah al bh bl tmp u
  omega

theorem and_mask (n : Nat) : n &&& 4294967295 = n % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod n 32

theorem mulhi_word (a b : UInt64) :
    let M : UInt64 := 0xffffffff
    let h32 : UInt64 := 32
    let tmp := (a >>> h32) * (b &&& M) + ((a &&& M) * (b &&& M)) >>> h32
    (a >>> h32) * (b >>> h32) + tmp >>> h32 + ((a &&& M) * (b >>> h32) + (tmp &&& M)) >>> h32 =
      ((a.toNat * b.toNat) / 2 ^ 64).toUInt64 := by
  dsimp only
  apply UInt64.toNat_inj.mp
  have hA : a.toNat < 2 ^ 64 := a.toNat_lt
  have hB : b.toNat < 2 ^ 64 := b.toNat_lt
  have H := mulhi_nat a.toNat b.toNat hA hB
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_shiftRight, UInt64.toNat_and,
    UInt64.toNat_ofNat, Nat.toUInt64_eq, UInt64.toNat_ofNat'] at H ⊢
  simp only [Nat.shiftRight_eq_div_pow, and_mask, Nat.reduceMod, Nat.reducePow] at H ⊢
  generalize a.toNat = A at *
  generalize b.toNat = B at *
  have p1 : A / 4294967296 * (B / 4294967296) ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) (by omega)
  have p2 : A / 4294967296 * (B % 4294967296) ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) (by omega)
  have p3 : A % 4294967296 * (B / 4294967296) ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) (by omega)
  have p4 : A % 4294967296 * (B % 4294967296) ≤ 4294967295 * 4294967295 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlt : A * B / 2 ^ 64 < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_lt_of_le hA (Nat.le_of_lt hB) (by omega)
    omega
  omega

section
variable {I : Inst} {d : Nat} {base : UInt32}

theorem run_mulhi {a b : UInt64} {stk : List Val} {l : Array Val} {m : Mem} {t : List Event}
    (hl : LocOK base l) :
    ∃ l', LocOK base l' ∧ l'[1]? = l[1]? ∧
      Runs I d mulhiCode ⟨.i64 b :: .i64 a :: stk, l, m, t⟩
        ⟨.i64 (BinOp.apply .mulhi a b) :: stk, l', m, t⟩ .normal := by
  have hl3 := hl.set (k := 3) (by omega) (by omega) b
  have hl2 := hl3.set (k := 2) (by omega) (by omega) a
  have g3 : ((l.set! 3 (.i64 b)).set! 2 (.i64 a))[3]? = some (.i64 b) := by
    rw [getElem?_set!_ne _ (by omega), getElem?_set!_self _ (hl.lt (by omega))]
  have g2 : ((l.set! 3 (.i64 b)).set! 2 (.i64 a))[2]? = some (.i64 a) :=
    getElem?_set!_self _ (hl3.lt (by omega))
  let M : UInt64 := 0xffffffff
  let tmp := (a >>> 32) * (b &&& M) + ((a &&& M) * (b &&& M)) >>> 32
  have hl4 := hl2.set (k := 4) (by omega) (by omega) tmp
  have f2 : (((l.set! 3 (.i64 b)).set! 2 (.i64 a)).set! 4 (.i64 tmp))[2]? = some (.i64 a) := by
    rw [getElem?_set!_ne _ (by omega), g2]
  have f3 : (((l.set! 3 (.i64 b)).set! 2 (.i64 a)).set! 4 (.i64 tmp))[3]? = some (.i64 b) := by
    rw [getElem?_set!_ne _ (by omega), g3]
  have f4 : (((l.set! 3 (.i64 b)).set! 2 (.i64 a)).set! 4 (.i64 tmp))[4]? = some (.i64 tmp) :=
    getElem?_set!_self _ (hl2.lt (by omega))
  refine ⟨_, hl4, by simp only [getElem?_set!_ne _ (show (4 : Nat) ≠ 1 by omega),
    getElem?_set!_ne _ (show (2 : Nat) ≠ 1 by omega),
    getElem?_set!_ne _ (show (3 : Nat) ≠ 1 by omega)], ?_⟩
  show Runs I d [.local_set 3, .local_set 2,
    .local_get 2, .i64_const 32, i64op .shr_u, .local_get 3, .i64_const 0xffffffff, i64op .and,
    i64op .mul,
    .local_get 2, .i64_const 0xffffffff, i64op .and, .local_get 3, .i64_const 0xffffffff,
    i64op .and, i64op .mul, .i64_const 32, i64op .shr_u, i64op .add, .local_set 4,
    .local_get 2, .i64_const 32, i64op .shr_u, .local_get 3, .i64_const 32, i64op .shr_u,
    i64op .mul,
    .local_get 4, .i64_const 32, i64op .shr_u, i64op .add,
    .local_get 2, .i64_const 0xffffffff, i64op .and, .local_get 3, .i64_const 32, i64op .shr_u,
    i64op .mul,
    .local_get 4, .i64_const 0xffffffff, i64op .and, i64op .add, .i64_const 32, i64op .shr_u,
    i64op .add] _ _ _
  have e := mulhi_word a b
  simp only at e
  show Runs I d _ _ ⟨.i64 ((a.toNat * b.toNat) / 2 ^ 64).toUInt64 :: stk, _, m, t⟩ _
  rw [← e]
  refine Runs.local_set (hl.lt (by omega)) (Runs.local_set (hl3.lt (by omega)) ?_)
  refine Runs.local_get g2 (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_shr_u _ _) ?_))
  refine Runs.local_get g3 (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_and _ _) ?_))
  refine Runs.ibin64 rfl (Num.I64.binop_mul _ _) ?_
  refine Runs.local_get g2 (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_and _ _) ?_))
  refine Runs.local_get g3 (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_and _ _) ?_))
  refine Runs.ibin64 rfl (Num.I64.binop_mul _ _) ?_
  refine Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_shr_u _ _) ?_)
  refine Runs.ibin64 rfl (Num.I64.binop_add _ _) ?_
  refine Runs.local_set (hl2.lt (by omega)) ?_
  refine Runs.local_get f2 (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_shr_u _ _) ?_))
  refine Runs.local_get f3 (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_shr_u _ _) ?_))
  refine Runs.ibin64 rfl (Num.I64.binop_mul _ _) ?_
  refine Runs.local_get f4 (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_shr_u _ _) ?_))
  refine Runs.ibin64 rfl (Num.I64.binop_add _ _) ?_
  refine Runs.local_get f2 (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_and _ _) ?_))
  refine Runs.local_get f3 (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_shr_u _ _) ?_))
  refine Runs.ibin64 rfl (Num.I64.binop_mul _ _) ?_
  refine Runs.local_get f4 (Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_and _ _) ?_))
  refine Runs.ibin64 rfl (Num.I64.binop_add _ _) ?_
  refine Runs.i64_const (Runs.ibin64 rfl (Num.I64.binop_shr_u _ _) ?_)
  refine Runs.ibin64 rfl (Num.I64.binop_add _ _) ?_
  exact Runs.nil _

end

end WasmProof
