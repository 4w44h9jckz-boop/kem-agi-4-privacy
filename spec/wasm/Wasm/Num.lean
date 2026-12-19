import Wasm.Syntax

/-!
# Integer operations (Section 4.3.2)

The integer operations of the specification's numerics (Section 4.3.2, "Integer Operations"),
written as the specification writes them: on natural numbers below `2 ^ N`, with `signed_N` and
its inverse (Section 4.3.1, "Representations") for the signed variants. Section numbers are
those of the WebAssembly 2.0 Recommendation; the living standard (3.0) has the same definitions
in its Section 4.3.2.

`I32` and `I64` lift them to `UInt32` and `UInt64`, the values of `Val`. Those are what
`Wasm/Exec.lean` runs. For the operations a compiled program uses most (`add`, `sub`, `mul`,
the bitwise operations, the shifts, the unsigned division and remainder, the comparisons,
`wrap` and `extend_u`) each lifted operation is proved equal to Lean's `UInt32`/`UInt64`
operation (`I64.binop_add : I64.binop .add a b = some (a + b)`, ...), and a `@[csimp]` lemma
makes the compiled code use the `UInt64` operation; the definitions stay the specification's.
The other operations (signed division and remainder, rotations, `clz`, `ctz`, `popcnt`, signed
comparisons and sign extension) run as written, on `Nat` and `Int`.
-/

namespace Wasm.Num

/-! ## The operations of Section 4.3.2, on `Nat` -/

/-- `signed_N(i)` (Section 4.3.1): `i` if `i < 2 ^ (N - 1)`, and `i - 2 ^ N` otherwise. -/
def signed (N : Nat) (i : Nat) : Int :=
  if i < 2 ^ (N - 1) then (i : Int) else (i : Int) - 2 ^ N

/-- `signed_N⁻¹(z)` (Section 4.3.1): `z` if `0 ≤ z`, and `z + 2 ^ N` if `z < 0`. This is `z`
modulo `2 ^ N`, which is how it is written here; the two agree on the specification's domain
`-2 ^ (N - 1) ≤ z < 2 ^ (N - 1)` (`signedInv_of_nonneg`, `signedInv_of_neg`). -/
def signedInv (N : Nat) (z : Int) : Nat := (z % (2 ^ N : Int)).toNat

/-- `bool(C)`: 1 if `C` holds, else 0 (Section 4.3.1). -/
def bool (c : Bool) : Nat := if c then 1 else 0

/-- `iadd_N(i₁, i₂) = (i₁ + i₂) mod 2^N`. -/
def iadd (N i₁ i₂ : Nat) : Nat := (i₁ + i₂) % 2 ^ N
/-- `isub_N(i₁, i₂) = (2^N + i₁ - i₂) mod 2^N`. -/
def isub (N i₁ i₂ : Nat) : Nat := (2 ^ N + i₁ - i₂) % 2 ^ N
/-- `imul_N(i₁, i₂) = (i₁ · i₂) mod 2^N`. -/
def imul (N i₁ i₂ : Nat) : Nat := (i₁ * i₂) % 2 ^ N

/-- `idiv_u_N`: undefined (a trap) if `i₂ = 0`, else `trunc(i₁ / i₂)`. -/
def idiv_u (_N i₁ i₂ : Nat) : Option Nat := if i₂ = 0 then none else some (i₁ / i₂)

/-- `idiv_s_N`: undefined if `j₂ = 0` or if `j₁ / j₂ = 2^(N-1)` (overflow), else
`signed⁻¹(trunc(j₁ / j₂))`, with `j = signed_N(i)`. `Int.tdiv` rounds toward zero. -/
def idiv_s (N i₁ i₂ : Nat) : Option Nat :=
  let j₁ := signed N i₁
  let j₂ := signed N i₂
  if j₂ = 0 then none
  else if j₁.tdiv j₂ = 2 ^ (N - 1) then none
  else some (signedInv N (j₁.tdiv j₂))

/-- `irem_u_N`: undefined if `i₂ = 0`, else `i₁ - i₂ · trunc(i₁ / i₂)`. -/
def irem_u (_N i₁ i₂ : Nat) : Option Nat := if i₂ = 0 then none else some (i₁ - i₂ * (i₁ / i₂))

/-- `irem_s_N`: undefined if `j₂ = 0`, else `signed⁻¹(j₁ - j₂ · trunc(j₁ / j₂))`. -/
def irem_s (N i₁ i₂ : Nat) : Option Nat :=
  let j₁ := signed N i₁
  let j₂ := signed N i₂
  if j₂ = 0 then none else some (signedInv N (j₁ - j₂ * j₁.tdiv j₂))

/-- `iand_N`: bitwise conjunction. -/
def iand (_N i₁ i₂ : Nat) : Nat := i₁ &&& i₂
/-- `ior_N`: bitwise disjunction. -/
def ior (_N i₁ i₂ : Nat) : Nat := i₁ ||| i₂
/-- `ixor_N`: bitwise exclusive disjunction. -/
def ixor (_N i₁ i₂ : Nat) : Nat := i₁ ^^^ i₂

/-- `ishl_N`: shift `i₁` left by `k = i₂ mod N` bits, modulo `2^N`. -/
def ishl (N i₁ i₂ : Nat) : Nat := (i₁ * 2 ^ (i₂ % N)) % 2 ^ N
/-- `ishr_u_N`: shift `i₁` right by `k = i₂ mod N` bits, extended with 0 bits. -/
def ishr_u (N i₁ i₂ : Nat) : Nat := i₁ / 2 ^ (i₂ % N)
/-- `ishr_s_N`: shift `i₁` right by `k = i₂ mod N` bits, extended with the most significant
bit: `signed⁻¹(⌊signed(i₁) / 2^k⌋)`. Lean's `Int` division `/` rounds toward minus infinity
for a positive divisor. -/
def ishr_s (N i₁ i₂ : Nat) : Nat := signedInv N (signed N i₁ / 2 ^ (i₂ % N))
/-- `irotl_N`: rotate `i₁` left by `k = i₂ mod N` bits. -/
def irotl (N i₁ i₂ : Nat) : Nat :=
  let k := i₂ % N
  (i₁ * 2 ^ k) % 2 ^ N + i₁ / 2 ^ (N - k)
/-- `irotr_N`: rotate `i₁` right by `k = i₂ mod N` bits. -/
def irotr (N i₁ i₂ : Nat) : Nat :=
  let k := i₂ % N
  i₁ / 2 ^ k + (i₁ * 2 ^ (N - k)) % 2 ^ N

/-- `bits_N(i)`: the `N` bits of `i`, most significant first (Section 4.3.1). -/
def bits (N i : Nat) : List Bool := (List.range N).reverse.map i.testBit

/-- `iclz_N`: the number of leading zero bits (all `N` if `i = 0`). -/
def iclz (N i : Nat) : Nat := ((bits N i).takeWhile (· == false)).length
/-- `ictz_N`: the number of trailing zero bits (all `N` if `i = 0`). -/
def ictz (N i : Nat) : Nat := ((bits N i).reverse.takeWhile (· == false)).length
/-- `ipopcnt_N`: the number of one bits. -/
def ipopcnt (N i : Nat) : Nat := (bits N i).count true

/-- `ieqz_N(i) = bool(i = 0)`. -/
def ieqz (_N i : Nat) : Nat := bool (i == 0)
def ieq (_N i₁ i₂ : Nat) : Nat := bool (i₁ == i₂)
def ine (_N i₁ i₂ : Nat) : Nat := bool (i₁ != i₂)
def ilt_u (_N i₁ i₂ : Nat) : Nat := bool (decide (i₁ < i₂))
def ilt_s (N i₁ i₂ : Nat) : Nat := bool (decide (signed N i₁ < signed N i₂))
def igt_u (_N i₁ i₂ : Nat) : Nat := bool (decide (i₁ > i₂))
def igt_s (N i₁ i₂ : Nat) : Nat := bool (decide (signed N i₁ > signed N i₂))
def ile_u (_N i₁ i₂ : Nat) : Nat := bool (decide (i₁ ≤ i₂))
def ile_s (N i₁ i₂ : Nat) : Nat := bool (decide (signed N i₁ ≤ signed N i₂))
def ige_u (_N i₁ i₂ : Nat) : Nat := bool (decide (i₁ ≥ i₂))
def ige_s (N i₁ i₂ : Nat) : Nat := bool (decide (signed N i₁ ≥ signed N i₂))

/-- `iextendM_s_N(i) = signed⁻¹_N(signed_M(i mod 2^M))`: sign-extend the low `M` bits. -/
def iextend_s (N M i : Nat) : Nat := signedInv N (signed M (i % 2 ^ M))

/-- `wrap_{M,N}(i) = i mod 2^N` (Section 4.3.4, "Conversions"). -/
def wrap (N i : Nat) : Nat := i % 2 ^ N
/-- `extend^u_{M,N}(i) = i`. -/
def extend_u (i : Nat) : Nat := i
/-- `extend^s_{M,N}(i) = signed⁻¹_N(signed_M(i))`. -/
def extend_s (M N i : Nat) : Nat := signedInv N (signed M i)

/-- The binary operators, by name. `none` is a trap. -/
def ibinop (N : Nat) : IBinOp → Nat → Nat → Option Nat
  | .add, a, b => some (iadd N a b)
  | .sub, a, b => some (isub N a b)
  | .mul, a, b => some (imul N a b)
  | .div_u, a, b => idiv_u N a b
  | .div_s, a, b => idiv_s N a b
  | .rem_u, a, b => irem_u N a b
  | .rem_s, a, b => irem_s N a b
  | .and, a, b => some (iand N a b)
  | .or, a, b => some (ior N a b)
  | .xor, a, b => some (ixor N a b)
  | .shl, a, b => some (ishl N a b)
  | .shr_u, a, b => some (ishr_u N a b)
  | .shr_s, a, b => some (ishr_s N a b)
  | .rotl, a, b => some (irotl N a b)
  | .rotr, a, b => some (irotr N a b)

/-- The unary operators, by name. -/
def iunop (N : Nat) : IUnOp → Nat → Nat
  | .clz, a => iclz N a
  | .ctz, a => ictz N a
  | .popcnt, a => ipopcnt N a

/-- The comparisons, by name; the result is 0 or 1. -/
def irelop (N : Nat) : IRelOp → Nat → Nat → Nat
  | .eq, a, b => ieq N a b
  | .ne, a, b => ine N a b
  | .lt_u, a, b => ilt_u N a b
  | .lt_s, a, b => ilt_s N a b
  | .gt_u, a, b => igt_u N a b
  | .gt_s, a, b => igt_s N a b
  | .le_u, a, b => ile_u N a b
  | .le_s, a, b => ile_s N a b
  | .ge_u, a, b => ige_u N a b
  | .ge_s, a, b => ige_s N a b

/-! ## `signed` and `signedInv` -/

theorem signedInv_of_nonneg (N : Nat) (z : Int) (h0 : 0 ≤ z) (h1 : z < 2 ^ N) :
    signedInv N z = z.toNat := by
  unfold signedInv
  rw [Int.emod_eq_of_lt h0 h1]

theorem signedInv_of_neg (N : Nat) (z : Int) (h0 : -(2 ^ N) ≤ z) (h1 : z < 0) :
    signedInv N z = (z + 2 ^ N).toNat := by
  unfold signedInv
  have : z % (2 ^ N : Int) = z + 2 ^ N := by
    rw [← Int.add_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]

theorem signedInv_lt (N : Nat) (z : Int) : signedInv N z < 2 ^ N := by
  unfold signedInv
  have hp : (0 : Int) < 2 ^ N := Int.pow_pos (by decide)
  have h1 := Int.emod_lt_of_pos z hp
  have h2 := Int.emod_nonneg z (Int.ne_of_gt hp)
  have hc : ((2 ^ N : Nat) : Int) = (2 : Int) ^ N := by simp
  rw [Int.toNat_lt h2, hc]
  exact h1

/-- `signed` on a 64-bit value is `BitVec.toInt`. -/
theorem signed_toNat64 (a : UInt64) : signed 64 a.toNat = a.toBitVec.toInt := by
  rw [BitVec.toInt_eq_toNat_cond]
  unfold signed
  simp only [UInt64.toNat_toBitVec]
  split <;> split <;> omega

/-- `signed` on a 32-bit value is `BitVec.toInt`. -/
theorem signed_toNat32 (a : UInt32) : signed 32 a.toNat = a.toBitVec.toInt := by
  rw [BitVec.toInt_eq_toNat_cond]
  unfold signed
  simp only [UInt32.toNat_toBitVec]
  split <;> split <;> omega

/-- `signedInv` is `BitVec.ofInt`, as a natural number. -/
theorem signedInv_eq_ofInt (N : Nat) (z : Int) : signedInv N z = (BitVec.ofInt N z).toNat := by
  rw [BitVec.toNat_ofInt]
  unfold signedInv
  simp

/-! ## 64-bit operations -/

namespace I64

/-- A natural number as a 64-bit value (the operations' results are below `2 ^ 64`). -/
abbrev ofNat (n : Nat) : UInt64 := UInt64.ofNat n

/-- `i64.binop`: the operation of Section 4.3.2 at `N = 64`. -/
def binop (op : IBinOp) (a b : UInt64) : Option UInt64 :=
  (ibinop 64 op a.toNat b.toNat).map ofNat

def unop (op : IUnOp) (a : UInt64) : UInt64 := ofNat (iunop 64 op a.toNat)

def relop (op : IRelOp) (a b : UInt64) : UInt32 := UInt32.ofNat (irelop 64 op a.toNat b.toNat)

def eqz (a : UInt64) : UInt32 := UInt32.ofNat (ieqz 64 a.toNat)

/-- `i64.extendM_s`, for `M` = 8, 16, 32. -/
def extendS (M : Nat) (a : UInt64) : UInt64 := ofNat (iextend_s 64 M a.toNat)

/-- `i32.wrap_i64`. -/
def wrap (a : UInt64) : UInt32 := UInt32.ofNat (Num.wrap 32 a.toNat)

private theorem eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b := UInt64.toNat_inj.mp h

private theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (ofNat n).toNat = n := by
  simp [ofNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem binop_add (a b : UInt64) : binop .add a b = some (a + b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat; simp [iadd, ofNat]

theorem binop_sub (a b : UInt64) : binop .sub a b = some (a - b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  simp only [ofNat, UInt64.toNat_ofNat', UInt64.toNat_sub, isub, Nat.mod_mod]
  have := a.toNat_lt_size; have := b.toNat_lt_size
  simp only [UInt64.size] at *
  congr 1; omega

theorem binop_mul (a b : UInt64) : binop .mul a b = some (a * b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat; simp [imul, ofNat]

theorem binop_and (a b : UInt64) : binop .and a b = some (a &&& b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  rw [toNat_ofNat_lt]
  · simp [iand]
  · simp only [iand]; exact Nat.lt_of_le_of_lt Nat.and_le_left a.toNat_lt_size

theorem binop_or (a b : UInt64) : binop .or a b = some (a ||| b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  rw [toNat_ofNat_lt]
  · simp [ior]
  · simp only [ior]; exact Nat.or_lt_two_pow a.toNat_lt_size b.toNat_lt_size

theorem binop_xor (a b : UInt64) : binop .xor a b = some (a ^^^ b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  rw [toNat_ofNat_lt]
  · simp [ixor]
  · simp only [ixor]; exact Nat.xor_lt_two_pow a.toNat_lt_size b.toNat_lt_size

/-- `ishl` is `<<<`, whose count is taken mod 64. -/
theorem binop_shl (a b : UInt64) : binop .shl a b = some (a <<< b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  simp [ishl, ofNat, Nat.shiftLeft_eq]

theorem binop_shr_u (a b : UInt64) : binop .shr_u a b = some (a >>> b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  rw [toNat_ofNat_lt]
  · simp [ishr_u, Nat.shiftRight_eq_div_pow]
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt_size

/-- `ishr_s` is the arithmetic shift of `BitVec`, by the count mod 64. -/
theorem binop_shr_s (a b : UInt64) :
    binop .shr_s a b = some (UInt64.ofBitVec (a.toBitVec.sshiftRight (b.toNat % 64))) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  rw [ishr_s, toNat_ofNat_lt (signedInv_lt _ _), signed_toNat64, signedInv_eq_ofInt]
  have hc : ((2 : Int) ^ (b.toNat % 64)) = ((2 ^ (b.toNat % 64) : Nat) : Int) := by simp
  rw [hc, ← Int.shiftRight_eq_div_pow, ← BitVec.toInt_sshiftRight, BitVec.ofInt_toInt]
  rfl

/-- `idiv_u a b = a / b` when `b ≠ 0`; a trap when `b = 0`. -/
theorem binop_div_u (a b : UInt64) : binop .div_u a b = if b = 0 then none else some (a / b) := by
  simp only [binop, ibinop, idiv_u]
  by_cases h : b = 0
  · subst h; simp
  · have hb : b.toNat ≠ 0 := fun h' => h (eq_of_toNat (by simpa using h'))
    simp only [hb, h, ite_false, Option.map_some]
    congr 1; apply eq_of_toNat
    rw [toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt_size)]
    simp

/-- `irem_u a b = a % b` when `b ≠ 0`; a trap when `b = 0`. -/
theorem binop_rem_u (a b : UInt64) : binop .rem_u a b = if b = 0 then none else some (a % b) := by
  simp only [binop, ibinop, irem_u]
  by_cases h : b = 0
  · subst h; simp
  · have hb : b.toNat ≠ 0 := fun h' => h (eq_of_toNat (by simpa using h'))
    simp only [hb, h, ite_false, Option.map_some]
    congr 1; apply eq_of_toNat
    rw [← Nat.mod_eq_sub_mul_div]
    rw [toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.toNat_lt_size)]
    simp

theorem relop_eq (a b : UInt64) : relop .eq a b = if a = b then 1 else 0 := by
  simp only [relop, irelop, ieq, bool]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun h' => h (eq_of_toNat h')
    simp [h, this]

theorem relop_ne (a b : UInt64) : relop .ne a b = if a = b then 0 else 1 := by
  simp only [relop, irelop, ine, bool]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun h' => h (eq_of_toNat h')
    simp [h, this]

theorem relop_lt_u (a b : UInt64) : relop .lt_u a b = if a < b then 1 else 0 := by
  simp only [relop, irelop, ilt_u, bool, UInt64.lt_iff_toNat_lt]
  split <;> simp_all

theorem relop_gt_u (a b : UInt64) : relop .gt_u a b = if b < a then 1 else 0 := by
  simp only [relop, irelop, igt_u, bool, UInt64.lt_iff_toNat_lt, gt_iff_lt]
  split <;> simp_all

theorem relop_le_u (a b : UInt64) : relop .le_u a b = if a ≤ b then 1 else 0 := by
  simp only [relop, irelop, ile_u, bool, UInt64.le_iff_toNat_le]
  split <;> simp_all

theorem relop_ge_u (a b : UInt64) : relop .ge_u a b = if b ≤ a then 1 else 0 := by
  simp only [relop, irelop, ige_u, bool, UInt64.le_iff_toNat_le, ge_iff_le]
  split <;> simp_all

theorem eqz_eq (a : UInt64) : eqz a = if a = 0 then 1 else 0 := by
  simp only [eqz, ieqz, bool]
  by_cases h : a = 0
  · subst h; simp
  · have : a.toNat ≠ 0 := fun h' => h (eq_of_toNat (by simpa using h'))
    simp [h, this]

theorem wrap_eq (a : UInt64) : wrap a = a.toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp [wrap, Num.wrap]

/-- The same operations, written with `UInt64`'s; the compiled code runs these. -/
def binopFast : IBinOp → UInt64 → UInt64 → Option UInt64
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div_u, a, b => if b = 0 then none else some (a / b)
  | .rem_u, a, b => if b = 0 then none else some (a % b)
  | .and, a, b => some (a &&& b)
  | .or, a, b => some (a ||| b)
  | .xor, a, b => some (a ^^^ b)
  | .shl, a, b => some (a <<< b)
  | .shr_u, a, b => some (a >>> b)
  | .shr_s, a, b => some (UInt64.ofBitVec (a.toBitVec.sshiftRight (b.toNat % 64)))
  | op, a, b => (ibinop 64 op a.toNat b.toNat).map ofNat

@[csimp] theorem binop_eq_binopFast : @binop = @binopFast := by
  funext op a b
  cases op <;> first
    | rfl
    | simp only [binopFast, binop_add, binop_sub, binop_mul, binop_div_u, binop_rem_u, binop_and,
        binop_or, binop_xor, binop_shl, binop_shr_u, binop_shr_s]

def relopFast : IRelOp → UInt64 → UInt64 → UInt32
  | .eq, a, b => if a = b then 1 else 0
  | .ne, a, b => if a = b then 0 else 1
  | .lt_u, a, b => if a < b then 1 else 0
  | .gt_u, a, b => if b < a then 1 else 0
  | .le_u, a, b => if a ≤ b then 1 else 0
  | .ge_u, a, b => if b ≤ a then 1 else 0
  | op, a, b => UInt32.ofNat (irelop 64 op a.toNat b.toNat)

@[csimp] theorem relop_eq_relopFast : @relop = @relopFast := by
  funext op a b
  cases op <;> first
    | rfl
    | simp only [relopFast, relop_eq, relop_ne, relop_lt_u, relop_gt_u, relop_le_u, relop_ge_u]

def eqzFast (a : UInt64) : UInt32 := if a = 0 then 1 else 0

@[csimp] theorem eqz_eq_eqzFast : @eqz = @eqzFast := by
  funext a; exact eqz_eq a

def wrapFast (a : UInt64) : UInt32 := a.toUInt32

@[csimp] theorem wrap_eq_wrapFast : @wrap = @wrapFast := by
  funext a; exact wrap_eq a

end I64

/-! ## 32-bit operations -/

namespace I32

abbrev ofNat (n : Nat) : UInt32 := UInt32.ofNat n

/-- `i32.binop`: the operation of Section 4.3.2 at `N = 32`. -/
def binop (op : IBinOp) (a b : UInt32) : Option UInt32 :=
  (ibinop 32 op a.toNat b.toNat).map ofNat

def unop (op : IUnOp) (a : UInt32) : UInt32 := ofNat (iunop 32 op a.toNat)

def relop (op : IRelOp) (a b : UInt32) : UInt32 := ofNat (irelop 32 op a.toNat b.toNat)

def eqz (a : UInt32) : UInt32 := ofNat (ieqz 32 a.toNat)

/-- `i32.extendM_s`, for `M` = 8, 16. -/
def extendS (M : Nat) (a : UInt32) : UInt32 := ofNat (iextend_s 32 M a.toNat)

/-- `i64.extend_i32_u`. -/
def extendU (a : UInt32) : UInt64 := UInt64.ofNat (Num.extend_u a.toNat)

/-- `i64.extend_i32_s`. -/
def extendS64 (a : UInt32) : UInt64 := UInt64.ofNat (Num.extend_s 32 64 a.toNat)

private theorem eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b := UInt32.toNat_inj.mp h

private theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 32) : (ofNat n).toNat = n := by
  simp [ofNat, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem binop_add (a b : UInt32) : binop .add a b = some (a + b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat; simp [iadd, ofNat]

theorem binop_sub (a b : UInt32) : binop .sub a b = some (a - b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  simp only [ofNat, UInt32.toNat_ofNat', UInt32.toNat_sub, isub, Nat.mod_mod]
  have := a.toNat_lt_size; have := b.toNat_lt_size
  simp only [UInt32.size] at *
  congr 1; omega

theorem binop_mul (a b : UInt32) : binop .mul a b = some (a * b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat; simp [imul, ofNat]

theorem binop_and (a b : UInt32) : binop .and a b = some (a &&& b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  rw [toNat_ofNat_lt]
  · simp [iand]
  · simp only [iand]; exact Nat.lt_of_le_of_lt Nat.and_le_left a.toNat_lt_size

theorem binop_or (a b : UInt32) : binop .or a b = some (a ||| b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  rw [toNat_ofNat_lt]
  · simp [ior]
  · simp only [ior]; exact Nat.or_lt_two_pow a.toNat_lt_size b.toNat_lt_size

theorem binop_xor (a b : UInt32) : binop .xor a b = some (a ^^^ b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  rw [toNat_ofNat_lt]
  · simp [ixor]
  · simp only [ixor]; exact Nat.xor_lt_two_pow a.toNat_lt_size b.toNat_lt_size

theorem binop_shl (a b : UInt32) : binop .shl a b = some (a <<< b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  simp [ishl, ofNat, Nat.shiftLeft_eq]

theorem binop_shr_u (a b : UInt32) : binop .shr_u a b = some (a >>> b) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  rw [toNat_ofNat_lt]
  · simp [ishr_u, Nat.shiftRight_eq_div_pow]
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt_size

theorem binop_shr_s (a b : UInt32) :
    binop .shr_s a b = some (UInt32.ofBitVec (a.toBitVec.sshiftRight (b.toNat % 32))) := by
  simp only [binop, ibinop, Option.map_some]
  congr 1; apply eq_of_toNat
  rw [ishr_s, toNat_ofNat_lt (signedInv_lt _ _), signed_toNat32, signedInv_eq_ofInt]
  have hc : ((2 : Int) ^ (b.toNat % 32)) = ((2 ^ (b.toNat % 32) : Nat) : Int) := by simp
  rw [hc, ← Int.shiftRight_eq_div_pow, ← BitVec.toInt_sshiftRight, BitVec.ofInt_toInt]
  rfl

theorem binop_div_u (a b : UInt32) : binop .div_u a b = if b = 0 then none else some (a / b) := by
  simp only [binop, ibinop, idiv_u]
  by_cases h : b = 0
  · subst h; simp
  · have hb : b.toNat ≠ 0 := fun h' => h (eq_of_toNat (by simpa using h'))
    simp only [hb, h, ite_false, Option.map_some]
    congr 1; apply eq_of_toNat
    rw [toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt_size)]
    simp

theorem binop_rem_u (a b : UInt32) : binop .rem_u a b = if b = 0 then none else some (a % b) := by
  simp only [binop, ibinop, irem_u]
  by_cases h : b = 0
  · subst h; simp
  · have hb : b.toNat ≠ 0 := fun h' => h (eq_of_toNat (by simpa using h'))
    simp only [hb, h, ite_false, Option.map_some]
    congr 1; apply eq_of_toNat
    rw [← Nat.mod_eq_sub_mul_div]
    rw [toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.toNat_lt_size)]
    simp

theorem relop_eq (a b : UInt32) : relop .eq a b = if a = b then 1 else 0 := by
  simp only [relop, irelop, ieq, bool]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun h' => h (eq_of_toNat h')
    simp [h, this]

theorem relop_ne (a b : UInt32) : relop .ne a b = if a = b then 0 else 1 := by
  simp only [relop, irelop, ine, bool]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun h' => h (eq_of_toNat h')
    simp [h, this]

theorem relop_lt_u (a b : UInt32) : relop .lt_u a b = if a < b then 1 else 0 := by
  simp only [relop, irelop, ilt_u, bool, UInt32.lt_iff_toNat_lt]
  split <;> simp_all

theorem relop_gt_u (a b : UInt32) : relop .gt_u a b = if b < a then 1 else 0 := by
  simp only [relop, irelop, igt_u, bool, UInt32.lt_iff_toNat_lt, gt_iff_lt]
  split <;> simp_all

theorem relop_le_u (a b : UInt32) : relop .le_u a b = if a ≤ b then 1 else 0 := by
  simp only [relop, irelop, ile_u, bool, UInt32.le_iff_toNat_le]
  split <;> simp_all

theorem relop_ge_u (a b : UInt32) : relop .ge_u a b = if b ≤ a then 1 else 0 := by
  simp only [relop, irelop, ige_u, bool, UInt32.le_iff_toNat_le, ge_iff_le]
  split <;> simp_all

theorem eqz_eq (a : UInt32) : eqz a = if a = 0 then 1 else 0 := by
  simp only [eqz, ieqz, bool]
  by_cases h : a = 0
  · subst h; simp
  · have : a.toNat ≠ 0 := fun h' => h (eq_of_toNat (by simpa using h'))
    simp [h, this]

theorem extendU_eq (a : UInt32) : extendU a = a.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have := a.toNat_lt_size
  simp only [extendU, Num.extend_u, UInt64.toNat_ofNat', UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt (by simp [UInt32.size] at this; omega)

def binopFast : IBinOp → UInt32 → UInt32 → Option UInt32
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div_u, a, b => if b = 0 then none else some (a / b)
  | .rem_u, a, b => if b = 0 then none else some (a % b)
  | .and, a, b => some (a &&& b)
  | .or, a, b => some (a ||| b)
  | .xor, a, b => some (a ^^^ b)
  | .shl, a, b => some (a <<< b)
  | .shr_u, a, b => some (a >>> b)
  | .shr_s, a, b => some (UInt32.ofBitVec (a.toBitVec.sshiftRight (b.toNat % 32)))
  | op, a, b => (ibinop 32 op a.toNat b.toNat).map ofNat

@[csimp] theorem binop_eq_binopFast : @binop = @binopFast := by
  funext op a b
  cases op <;> first
    | rfl
    | simp only [binopFast, binop_add, binop_sub, binop_mul, binop_div_u, binop_rem_u, binop_and,
        binop_or, binop_xor, binop_shl, binop_shr_u, binop_shr_s]

def relopFast : IRelOp → UInt32 → UInt32 → UInt32
  | .eq, a, b => if a = b then 1 else 0
  | .ne, a, b => if a = b then 0 else 1
  | .lt_u, a, b => if a < b then 1 else 0
  | .gt_u, a, b => if b < a then 1 else 0
  | .le_u, a, b => if a ≤ b then 1 else 0
  | .ge_u, a, b => if b ≤ a then 1 else 0
  | op, a, b => ofNat (irelop 32 op a.toNat b.toNat)

@[csimp] theorem relop_eq_relopFast : @relop = @relopFast := by
  funext op a b
  cases op <;> first
    | rfl
    | simp only [relopFast, relop_eq, relop_ne, relop_lt_u, relop_gt_u, relop_le_u, relop_ge_u]

def eqzFast (a : UInt32) : UInt32 := if a = 0 then 1 else 0

@[csimp] theorem eqz_eq_eqzFast : @eqz = @eqzFast := by
  funext a; exact eqz_eq a

def extendUFast (a : UInt32) : UInt64 := a.toUInt64

@[csimp] theorem extendU_eq_extendUFast : @extendU = @extendUFast := by
  funext a; exact extendU_eq a

end I32

end Wasm.Num
