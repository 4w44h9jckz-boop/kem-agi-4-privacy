import KemImpl.X25519.Field
import KemSpec.X25519
import CT.Logic
import Std.Data.String.ToNat

/-!
# What the field fragments compute

Proofs about the program fragments of `KemImpl.X25519.Field`, run with `CT.run`. A limb is read
as the number its word stands for (`lv`), and an element as `fval = Σ f_i 2^(51 i)`, which
stands for `fval mod p`.

- Names: limbs of digit-free element names are distinct from each other and from digit-free
  scalar names (`L_ne`, `L_ne_V`).
- `cswap_correct`: the masked conditional swap exchanges the limbs of the two elements when the
  mask is all ones and leaves them when it is zero.
- `carry_correct`: a carry pass on limbs below `2^63` subtracts `c p` from the value, for some
  `c ≤ 2^12`, and leaves limbs 1–4 below `2^51` and limb 0 below `2^51 + 19 c`.
- `prodCarry_correct`: the product limbs and their carry pass, for operand pairs whose word
  products are multiples of `2^13` and whose sums `S_k` are in the ranges the bounds argument
  of `KemImpl.X25519.Field` gives: `Σ S_k 2^(51 k)` is the value of `t` plus a multiple of `p`,
  and the limbs of `t` are reduced.

The word facts come from the `UInt64` and `Nat` libraries and `omega` does the arithmetic, so
every theorem here rests on Lean's three standard axioms only.
-/

namespace KemImpl.X25519.Proofs
open CT KemImpl.X25519

/-! ## Running statements -/

@[simp] theorem run_assign (x : Var) (e : Exp) (σ : State) : run (x ::= e) σ = σ.set x (eval σ e) := rfl

theorem run_block_single (s : Stmt) (σ : State) : run (block [s]) σ = run s σ := rfl

theorem eval_v (σ : State) (x : Var) : eval σ (v x) = σ.get x := rfl

/-! ## Variable names

Element names and scalar names are digit-free, so limb names `pfx ++ f ++ toString i` never
collide across elements nor with scalars, and limbs of one element differ by their index. -/

theorem L_eq_L (pfx f g : String) (i j : Nat) :
    L pfx f i = L pfx g j ↔ f ++ toString i = g ++ toString j := by
  simp [L, String.append_assoc]

theorem L_eq_V (pfx f x : String) (i : Nat) : L pfx f i = V pfx x ↔ f ++ toString i = x := by
  simp [L, V, String.append_assoc]

theorem V_eq_V (pfx x y : String) : V pfx x = V pfx y ↔ x = y := by
  simp [V]

/-- `s` contains no decimal digit. -/
def ND (s : String) : Prop := ∀ c ∈ s.toList, c.isDigit = false

instance (s : String) : Decidable (ND s) :=
  inferInstanceAs (Decidable (∀ c ∈ s.toList, c.isDigit = false))

theorem toList_toString (i : Nat) : (toString i).toList = Nat.toDigits 10 i := by
  simp [toString, Nat.repr]

theorem digit_of_toString {i : Nat} {c : Char} (h : c ∈ (toString i).toList) : c.isDigit = true := by
  rw [toList_toString] at h
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem nd_append_eq : ∀ {l1 l2 d1 d2 : List Char}, (∀ c ∈ l1, c.isDigit = false) →
    (∀ c ∈ l2, c.isDigit = false) → (∀ c ∈ d1, c.isDigit = true) →
    (∀ c ∈ d2, c.isDigit = true) → l1 ++ d1 = l2 ++ d2 → l1 = l2
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], c :: l2, d1, d2, _, h2, e1, _, h => by
    exfalso
    have hc : c ∈ d1 := by rw [List.nil_append] at h; rw [h]; exact List.mem_cons_self ..
    have a1 := e1 c hc
    have a2 := h2 c (List.mem_cons_self ..)
    rw [a1] at a2; exact absurd a2 (by decide)
  | c :: l1, [], d1, d2, h1, _, _, e2, h => by
    exfalso
    have hc : c ∈ d2 := by rw [List.nil_append] at h; rw [← h]; exact List.mem_cons_self ..
    have a1 := e2 c hc
    have a2 := h1 c (List.mem_cons_self ..)
    rw [a1] at a2; exact absurd a2 (by decide)
  | c :: l1, c' :: l2, d1, d2, h1, h2, e1, e2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [nd_append_eq (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) e1 e2 h]

/-- Limbs of one element with different indices have different names. -/
@[simp] theorem L_inj (pfx f : String) (i j : Nat) : L pfx f i = L pfx f j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [L_eq_L] at h
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  have e := List.append_cancel_left h'
  exact Nat.repr_injective (String.toList_inj.1 e)

/-- Limbs of distinct digit-free elements have distinct names. -/
theorem L_ne_L {f g : String} (hf : ND f) (hg : ND g) (hfg : f ≠ g) (pfx : String) (i j : Nat) :
    L pfx f i ≠ L pfx g j := by
  intro h
  rw [L_eq_L] at h
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  exact hfg (String.toList_inj.1 (nd_append_eq hf hg (fun c hc => digit_of_toString hc)
    (fun c hc => digit_of_toString hc) h'))

theorem L_ne {f g : String} (hf : ND f) (hg : ND g) (pfx : String) {i j : Nat}
    (h : f ≠ g ∨ i ≠ j) : L pfx f i ≠ L pfx g j := by
  by_cases hfg : f = g
  · subst hfg
    rcases h with h | h
    · exact absurd rfl h
    · exact fun e => h ((L_inj ..).1 e)
  · exact L_ne_L hf hg hfg pfx i j

/-- A limb name is never a digit-free scalar name. -/
theorem L_ne_V {x : String} (hx : ND x) (pfx f : String) (i : Nat) : L pfx f i ≠ V pfx x := by
  intro h
  rw [L_eq_V] at h
  have h' := congrArg String.toList h
  rw [String.toList_append] at h'
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil (toString i).toList
    (by rw [toList_toString]; exact Nat.toDigits_ne_nil)
  have a1 := digit_of_toString hc
  have a2 := hx c (by rw [← h']; exact List.mem_append_right _ hc)
  rw [a1] at a2; exact absurd a2 (by decide)

theorem V_ne_V {x y : String} (h : x ≠ y) (pfx : String) : V pfx x ≠ V pfx y :=
  fun e => h ((V_eq_V ..).1 e)

/-! ## The conditional swap -/

/-- The word-level identity behind `cswap`. -/
theorem cswap_word (m a b : Word) (hm : m = 0 ∨ m = 0xFFFFFFFFFFFFFFFF) :
    a ^^^ (m &&& (a ^^^ b)) = (if m = 0 then a else b) ∧
    b ^^^ (m &&& (a ^^^ b)) = (if m = 0 then b else a) := by
  rcases hm with rfl | rfl
  · simp
  · have h : (0xFFFFFFFFFFFFFFFF : Word) &&& (a ^^^ b) = a ^^^ b := by
      apply UInt64.toBitVec_inj.1
      simp only [UInt64.toBitVec_and]
      have e : (0xFFFFFFFFFFFFFFFF : Word).toBitVec = BitVec.allOnes 64 := by decide
      rw [e, BitVec.allOnes_and]
    rw [h, ite_eq_right (by decide), ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor,
      UInt64.xor_comm a b, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
    exact ⟨rfl, rfl⟩

/-- The names `cswap pfx m a b` needs: digit-free, two distinct elements, and a mask other
than the temporary `c`. Every field is decidable. -/
structure CswapNames (a b m : String) : Prop where
  na : ND a
  nb : ND b
  nm : ND m
  ab : a ≠ b
  mc : m ≠ "c"

theorem nd_c : ND "c" := by decide

/-- One limb of `cswap`. -/
theorem cswap_limb (pfx m a b : String) (hn : CswapNames a b m) (i : Nat) (σ : State) :
    run (block (cswapLimb pfx m a b i)) σ =
      let X := σ.get (V pfx m) &&& (σ.get (L pfx a i) ^^^ σ.get (L pfx b i))
      ((σ.set (V pfx "c") X).set (L pfx a i) (σ.get (L pfx a i) ^^^ X)).set (L pfx b i)
        (σ.get (L pfx b i) ^^^ X) := by
  have hac : V pfx "c" ≠ L pfx a i := fun h => L_ne_V nd_c pfx a i h.symm
  have hbc : V pfx "c" ≠ L pfx b i := fun h => L_ne_V nd_c pfx b i h.symm
  have hab : L pfx a i ≠ L pfx b i := L_ne_L hn.na hn.nb hn.ab pfx i i
  simp [cswapLimb, CT.run_block_cons, CT.run_block_nil, run, eval, BinOp.apply, State.get_set,
    hac, hbc, hab, hac.symm]

/-- The state after the first `k` limbs of `cswap`. -/
def cswapUpTo (pfx m a b : String) (k : Nat) (σ : State) : State :=
  run (block ((List.range k).flatMap (cswapLimb pfx m a b))) σ

theorem run_flatMap_succ (f : Nat → List Stmt) (k : Nat) (σ : State) :
    run (block ((List.range (k + 1)).flatMap f)) σ =
      run (block (f k)) (run (block ((List.range k).flatMap f)) σ) := by
  rw [List.range_succ, List.flatMap_append, CT.run_block_append]
  simp

/-- Invariant: after `k` limbs, the limbs below `k` are swapped (or kept), the others and the
mask are untouched. -/
theorem cswapUpTo_spec (pfx m a b : String) (hn : CswapNames a b m) (σ : State)
    (hm : σ.get (V pfx m) = 0 ∨ σ.get (V pfx m) = 0xFFFFFFFFFFFFFFFF) :
    ∀ k, (cswapUpTo pfx m a b k σ).get (V pfx m) = σ.get (V pfx m) ∧
      ∀ j,
        (cswapUpTo pfx m a b k σ).get (L pfx a j) = (if j < k then
          (if σ.get (V pfx m) = 0 then σ.get (L pfx a j) else σ.get (L pfx b j))
          else σ.get (L pfx a j)) ∧
        (cswapUpTo pfx m a b k σ).get (L pfx b j) = (if j < k then
          (if σ.get (V pfx m) = 0 then σ.get (L pfx b j) else σ.get (L pfx a j))
          else σ.get (L pfx b j)) := by
  intro k
  induction k with
  | zero => exact ⟨rfl, fun j => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    obtain ⟨ihm, ihl⟩ := ih
    obtain ⟨ihak, ihbk⟩ := ihl k
    rw [ite_eq_right (Nat.lt_irrefl k)] at ihak ihbk
    have hstep : cswapUpTo pfx m a b (k + 1) σ =
        run (block (cswapLimb pfx m a b k)) (cswapUpTo pfx m a b k σ) := run_flatMap_succ ..
    rw [hstep, cswap_limb pfx m a b hn k]
    simp only []
    have hmc : V pfx m ≠ V pfx "c" := V_ne_V hn.mc pfx
    have hma : V pfx m ≠ L pfx a k := fun h => L_ne_V hn.nm pfx a k h.symm
    have hmb : V pfx m ≠ L pfx b k := fun h => L_ne_V hn.nm pfx b k h.symm
    have hw := cswap_word (σ.get (V pfx m)) (σ.get (L pfx a k)) (σ.get (L pfx b k)) hm
    refine ⟨?_, fun j => ⟨?_, ?_⟩⟩
    · simp only [State.get_set, hmc.symm, hma.symm, hmb.symm, ite_false, ihm]
    · by_cases hjk : j = k
      · subst hjk
        have hab : L pfx b j ≠ L pfx a j := L_ne_L hn.nb hn.na (Ne.symm hn.ab) pfx j j
        simp only [State.get_set, hab, ite_false, ite_true, ihm, ihak, ihbk,
          ite_eq_left (Nat.lt_succ_self j)]
        exact hw.1
      · have h1 : L pfx b k ≠ L pfx a j := L_ne_L hn.nb hn.na (Ne.symm hn.ab) pfx k j
        have h2 : L pfx a k ≠ L pfx a j := fun h => hjk ((L_inj ..).1 h).symm
        have h3 : V pfx "c" ≠ L pfx a j := fun h => L_ne_V nd_c pfx a j h.symm
        simp only [State.get_set, h1, h2, h3, ite_false, (ihl j).1]
        by_cases hlt : j < k
        · rw [ite_eq_left hlt, ite_eq_left (show j < k + 1 by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (show ¬ j < k + 1 by omega)]
    · by_cases hjk : j = k
      · subst hjk
        simp only [State.get_set, ite_true, ihm, ihak, ihbk, ite_eq_left (Nat.lt_succ_self j)]
        exact hw.2
      · have h1 : L pfx b k ≠ L pfx b j := fun h => hjk ((L_inj ..).1 h).symm
        have h2 : L pfx a k ≠ L pfx b j := L_ne_L hn.na hn.nb hn.ab pfx k j
        have h3 : V pfx "c" ≠ L pfx b j := fun h => L_ne_V nd_c pfx b j h.symm
        simp only [State.get_set, h1, h2, h3, ite_false, (ihl j).2]
        by_cases hlt : j < k
        · rw [ite_eq_left hlt, ite_eq_left (show j < k + 1 by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (show ¬ j < k + 1 by omega)]

/-- `cswap pfx m a b` swaps the limbs of `a` and `b` when the mask variable `m` is all ones
and leaves them when it is zero. -/
theorem cswap_correct (pfx m a b : String) (hn : CswapNames a b m) (σ : State)
    (hm : σ.get (V pfx m) = 0 ∨ σ.get (V pfx m) = 0xFFFFFFFFFFFFFFFF) (i : Nat) (hi : i < 5) :
    (run (cswap pfx m a b) σ).get (L pfx a i) =
        (if σ.get (V pfx m) = 0 then σ.get (L pfx a i) else σ.get (L pfx b i)) ∧
    (run (cswap pfx m a b) σ).get (L pfx b i) =
        (if σ.get (V pfx m) = 0 then σ.get (L pfx b i) else σ.get (L pfx a i)) := by
  have h := (cswapUpTo_spec pfx m a b hn σ hm 5).2 i
  rw [ite_eq_left hi, ite_eq_left hi] at h
  exact h

/-- The two swaps the ladder makes satisfy the name conditions. -/
theorem cswapNames_x : CswapNames "xb" "xc" "m" := ⟨by decide, by decide, by decide, by decide,
  by decide⟩
theorem cswapNames_z : CswapNames "zb" "zc" "m" := ⟨by decide, by decide, by decide, by decide,
  by decide⟩

/-- The ladder's mask `0 - sw` is all ones or zero when the swap bit `sw` is 1 or 0. -/
theorem mask_of_bit (s : Word) (h : s = 0 ∨ s = 1) :
    (0 : Word) - s = 0 ∨ (0 : Word) - s = 0xFFFFFFFFFFFFFFFF := by
  rcases h with rfl | rfl <;> decide

/-! ## Words as numbers -/

theorem toNat_add_of_lt (a b : Word) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_sub_of_le' (a b : Word) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.2 h)

theorem toNat_mul_of_lt (a b : Word) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_shr (a k : Word) (hk : k.toNat < 64) : (a >>> k).toNat = a.toNat / 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

theorem toNat_shl (a k : Word) (hk : k.toNat < 64) (h : a.toNat * 2 ^ k.toNat < 2 ^ 64) :
    (a <<< k).toNat = a.toNat * 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem toNat_and_mask (a : Word) : (a &&& mask).toNat = a.toNat % 2 ^ 51 := by
  rw [UInt64.toNat_and, show mask.toNat = 2 ^ 51 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_lt (a : Word) : a.toNat < 2 ^ 64 := a.toNat_lt_size

/-! ## Values -/

/-- Limb `i` of element `f`, as a number. -/
def lv (σ : State) (pfx f : String) (i : Nat) : Nat := (σ.get (L pfx f i)).toNat

/-- The number the limbs of element `f` stand for: `Σ_{i<5} f_i · 2^(51 i)`. -/
def fval (σ : State) (pfx f : String) : Nat :=
  lv σ pfx f 0 + 2 ^ 51 * lv σ pfx f 1 + 2 ^ 102 * lv σ pfx f 2 + 2 ^ 153 * lv σ pfx f 3 +
    2 ^ 204 * lv σ pfx f 4

theorem fval_congr (σ σ' : State) (pfx f g : String)
    (h : ∀ j < 5, σ'.get (L pfx g j) = σ.get (L pfx f j)) : fval σ' pfx g = fval σ pfx f := by
  unfold fval lv
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)]

theorem p_eq : KemSpec.X25519.p = 2 ^ 255 - 19 := rfl

/-! ## Carrying -/

theorem carryStep_eq (pfx f : String) (i : Nat) (σ : State) :
    run (block (carryStep pfx f i)) σ =
      (σ.set (L pfx f (i + 1)) (σ.get (L pfx f (i + 1)) + (σ.get (L pfx f i) >>> 51))).set
        (L pfx f i) (σ.get (L pfx f i) &&& mask) := by
  have hne : L pfx f (i + 1) ≠ L pfx f i := fun h => by
    have := (L_inj ..).1 h; omega
  simp only [carryStep, CT.run_block_cons, run_assign, CT.run_block_nil]
  show (σ.set _ (σ.get (L pfx f (i + 1)) + (σ.get (L pfx f i) >>> 51))).set (L pfx f i)
      ((σ.set (L pfx f (i + 1)) _).get (L pfx f i) &&& mask) = _
  rw [State.get_set_ne _ _ _ _ hne]

/-- One step of the carry chain, on numbers. -/
theorem carryStep_lv (pfx f : String) (i i' : Nat) (hi : i' = i + 1) (σ : State)
    (h : lv σ pfx f i' + lv σ pfx f i / 2 ^ 51 < 2 ^ 64) :
    lv (run (block (carryStep pfx f i)) σ) pfx f i = lv σ pfx f i % 2 ^ 51 ∧
    lv (run (block (carryStep pfx f i)) σ) pfx f i' = lv σ pfx f i' + lv σ pfx f i / 2 ^ 51 ∧
    ∀ j, j ≠ i → j ≠ i' → lv (run (block (carryStep pfx f i)) σ) pfx f j = lv σ pfx f j := by
  subst hi
  rw [carryStep_eq]
  unfold lv at *
  have h51 : (51 : Word).toNat = 51 := rfl
  refine ⟨?_, ?_, fun j h1 h2 => ?_⟩
  · rw [State.get_set_self, toNat_and_mask]
  · rw [State.get_set_ne _ _ _ _ (fun e => by have := (L_inj ..).1 e; omega), State.get_set_self,
      toNat_add_of_lt _ _ (by rw [toNat_shr _ _ (by decide), h51]; exact h),
      toNat_shr _ _ (by decide), h51]
  · rw [State.get_set_ne _ _ _ _ (fun e => h1 ((L_inj ..).1 e).symm),
      State.get_set_ne _ _ _ _ (fun e => h2 ((L_inj ..).1 e).symm)]

theorem carryChain_split (pfx f : String) (σ : State) :
    run (carryChain pfx f) σ = run (block (carryStep pfx f 3)) (run (block (carryStep pfx f 2))
      (run (block (carryStep pfx f 1)) (run (block (carryStep pfx f 0)) σ))) := by
  show run (block (carryStep pfx f 0 ++ carryStep pfx f 1 ++ carryStep pfx f 2 ++
    carryStep pfx f 3)) σ = _
  rw [CT.run_block_append, CT.run_block_append, CT.run_block_append]

/-- The carry chain from limb 0 to limb 4, on numbers. -/
theorem carryChain_lv (pfx f : String) (σ : State) (h : ∀ j < 5, lv σ pfx f j < 2 ^ 63) :
    let x := lv σ pfx f
    let y1 := x 1 + x 0 / 2 ^ 51
    let y2 := x 2 + y1 / 2 ^ 51
    let y3 := x 3 + y2 / 2 ^ 51
    let y4 := x 4 + y3 / 2 ^ 51
    lv (run (carryChain pfx f) σ) pfx f 0 = x 0 % 2 ^ 51 ∧
    lv (run (carryChain pfx f) σ) pfx f 1 = y1 % 2 ^ 51 ∧
    lv (run (carryChain pfx f) σ) pfx f 2 = y2 % 2 ^ 51 ∧
    lv (run (carryChain pfx f) σ) pfx f 3 = y3 % 2 ^ 51 ∧
    lv (run (carryChain pfx f) σ) pfx f 4 = y4 := by
  intro x y1 y2 y3 y4
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega)
  rw [carryChain_split]
  obtain ⟨a0, a1, a2⟩ := carryStep_lv pfx f 0 1 rfl σ (by omega)
  generalize run (block (carryStep pfx f 0)) σ = σ1 at a0 a1 a2
  obtain ⟨b1, b2, b3⟩ := carryStep_lv pfx f 1 2 rfl σ1 (by
    rw [a1, a2 2 (by omega) (by omega)]; omega)
  generalize run (block (carryStep pfx f 1)) σ1 = σ2 at b1 b2 b3
  obtain ⟨c2, c3, c4⟩ := carryStep_lv pfx f 2 3 rfl σ2 (by
    rw [b2, b3 3 (by omega) (by omega), a1, a2 2 (by omega) (by omega), a2 3 (by omega) (by omega)]
    omega)
  generalize run (block (carryStep pfx f 2)) σ2 = σ3 at c2 c3 c4
  obtain ⟨d3, d4, d5⟩ := carryStep_lv pfx f 3 4 rfl σ3 (by
    rw [c3, c4 4 (by omega) (by omega), b2, b3 3 (by omega) (by omega), b3 4 (by omega) (by omega),
      a1, a2 2 (by omega) (by omega), a2 3 (by omega) (by omega), a2 4 (by omega) (by omega)]
    omega)
  generalize run (block (carryStep pfx f 3)) σ3 = σ4 at d3 d4 d5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [d5 0 (by omega) (by omega), c4 0 (by omega) (by omega), b3 0 (by omega) (by omega), a0]
  · rw [d5 1 (by omega) (by omega), c4 1 (by omega) (by omega), b1, a1]
  · rw [d5 2 (by omega) (by omega), c2, b2, a2 2 (by omega) (by omega), a1]
  · rw [d3, c3, b3 3 (by omega) (by omega), b2, a2 3 (by omega) (by omega),
      a2 2 (by omega) (by omega), a1]
  · rw [d4, c4 4 (by omega) (by omega), c3, b3 4 (by omega) (by omega), b3 3 (by omega) (by omega),
      b2, a2 4 (by omega) (by omega), a2 3 (by omega) (by omega), a2 2 (by omega) (by omega), a1]

theorem carryTop_lv (pfx f : String) (σ : State)
    (h : lv σ pfx f 0 + 19 * (lv σ pfx f 4 / 2 ^ 51) < 2 ^ 64) :
    lv (run (carryTop pfx f) σ) pfx f 0 = lv σ pfx f 0 + 19 * (lv σ pfx f 4 / 2 ^ 51) ∧
    lv (run (carryTop pfx f) σ) pfx f 4 = lv σ pfx f 4 % 2 ^ 51 ∧
    ∀ j, j ≠ 0 → j ≠ 4 → lv (run (carryTop pfx f) σ) pfx f j = lv σ pfx f j := by
  have hne : L pfx f 0 ≠ L pfx f 4 := fun e => absurd ((L_inj ..).1 e) (by decide)
  simp only [carryTop, CT.run_block_cons, run_assign, CT.run_block_nil]
  unfold lv at *
  have h51 : (51 : Word).toNat = 51 := rfl
  have h19 : (19 : Word).toNat = 19 := rfl
  have hq := toNat_lt (σ.get (L pfx f 4))
  have hm : ((19 : Word) * (σ.get (L pfx f 4) >>> 51)).toNat =
      19 * ((σ.get (L pfx f 4)).toNat / 2 ^ 51) := by
    rw [toNat_mul_of_lt _ _ (by rw [toNat_shr _ _ (by decide), h51, h19]; omega),
      toNat_shr _ _ (by decide), h51, h19]
  refine ⟨?_, ?_, fun j h1 h2 => ?_⟩
  · rw [State.get_set_ne _ _ _ _ (Ne.symm hne), State.get_set_self]
    show ((σ.get (L pfx f 0)) + (19 : Word) * (σ.get (L pfx f 4) >>> 51)).toNat = _
    rw [toNat_add_of_lt _ _ (by rw [hm]; exact h), hm]
  · rw [State.get_set_self]
    show (((σ.set (L pfx f 0) _).get (L pfx f 4)) &&& mask).toNat = _
    rw [State.get_set_ne _ _ _ _ hne, toNat_and_mask]
  · rw [State.get_set_ne _ _ _ _ (fun e => h2 ((L_inj ..).1 e).symm),
      State.get_set_ne _ _ _ _ (fun e => h1 ((L_inj ..).1 e).symm)]

/-- A carry pass on limbs below `2^63`: the value drops by `c p` for a carry `c ≤ 2^12` out of
limb 4, limbs 1–4 end below `2^51` and limb 0 below `2^51 + 19 c`. -/
theorem carry_correct (pfx f : String) (σ : State) (h : ∀ j < 5, lv σ pfx f j < 2 ^ 63) :
    ∃ c, c ≤ 2 ^ 12 ∧
      fval (run (carry pfx f) σ) pfx f + KemSpec.X25519.p * c = fval σ pfx f ∧
      (∀ j, 1 ≤ j → j < 5 → lv (run (carry pfx f) σ) pfx f j < 2 ^ 51) ∧
      lv (run (carry pfx f) σ) pfx f 0 < 2 ^ 51 + 19 * c := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega)
  obtain ⟨c0, c1, c2, c3, c4⟩ := carryChain_lv pfx f σ h
  have hrun : run (carry pfx f) σ = run (carryTop pfx f) (run (carryChain pfx f) σ) := by
    rw [carry, CT.run_block_cons, run_block_single]
  rw [hrun]
  generalize run (carryChain pfx f) σ = σ1 at c0 c1 c2 c3 c4
  obtain ⟨t0, t4, t5⟩ := carryTop_lv pfx f σ1 (by rw [c0, c4]; omega)
  refine ⟨lv σ1 pfx f 4 / 2 ^ 51, by rw [c4]; omega, ?_, fun j hj1 hj2 => ?_, ?_⟩
  · unfold fval
    rw [t0, t4, t5 1 (by omega) (by omega), t5 2 (by omega) (by omega), t5 3 (by omega) (by omega),
      c0, c1, c2, c3, c4, p_eq]
    omega
  · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl
    · rw [t5 1 (by omega) (by omega), c1]; omega
    · rw [t5 2 (by omega) (by omega), c2]; omega
    · rw [t5 3 (by omega) (by omega), c3]; omega
    · rw [t4]; omega
  · rw [t0, c0]; omega

/-! ## Products -/

theorem toNat_toUInt64 (n : Nat) (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by simp; omega

/-- The number an operand pair `(x, y)` with `x = X · 2^7` and `y = Y · 2^6` stands for:
`X Y = x y / 2^13`. -/
def pr (σ : State) (t : Exp × Exp) : Nat := (eval σ t.1).toNat * (eval σ t.2).toNat / 2 ^ 13

/-- `S_k`, the sum of the products of the pairs `P k`. -/
def SN (σ : State) (P : Nat → List (Exp × Exp)) (k : Nat) : Nat := ((P k).map (pr σ)).sum

/-- The sum of the `lo` halves of a list of pairs. -/
def LO (σ : State) (l : List (Exp × Exp)) : Nat := (l.map fun t => pr σ t % 2 ^ 51).sum

/-- The sum of the `hi` halves of a list of pairs. -/
def HI (σ : State) (l : List (Exp × Exp)) : Nat := (l.map fun t => pr σ t / 2 ^ 51).sum

theorem eval_lo (σ : State) (x y : Exp) (h : 2 ^ 13 ∣ (eval σ x).toNat * (eval σ y).toNat) :
    (eval σ (lo x y)).toNat = pr σ (x, y) % 2 ^ 51 := by
  obtain ⟨N, hN⟩ := h
  show ((eval σ x * eval σ y) >>> (13 : Word)).toNat = _
  have h13 : (13 : Word).toNat = 13 := rfl
  rw [toNat_shr _ _ (by decide), UInt64.toNat_mul, hN, h13]
  unfold pr
  simp only []
  rw [hN]
  omega

theorem eval_hi (σ : State) (x y : Exp) (h : 2 ^ 13 ∣ (eval σ x).toNat * (eval σ y).toNat) :
    (eval σ (hi x y)).toNat = pr σ (x, y) / 2 ^ 51 := by
  obtain ⟨N, hN⟩ := h
  show (((eval σ x).toNat * (eval σ y).toNat) / 2 ^ 64).toUInt64.toNat = _
  have hx := toNat_lt (eval σ x)
  have hy := toNat_lt (eval σ y)
  have hxy : (eval σ x).toNat * (eval σ y).toNat < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul'' hx hy
  rw [toNat_toUInt64 _ (by omega)]
  unfold pr
  simp only []
  rw [hN]
  omega

theorem toNat_foldl (σ : State) : ∀ (es : List Exp) (acc : Exp),
    (eval σ acc).toNat + (es.map fun e => (eval σ e).toNat).sum < 2 ^ 64 →
    (eval σ (es.foldl (· + ·) acc)).toNat = (eval σ acc).toNat + (es.map fun e => (eval σ e).toNat).sum
  | [], acc, _ => by simp
  | e :: es, acc, h => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons] at h ⊢
    have h1 : (eval σ (acc + e)).toNat = (eval σ acc).toNat + (eval σ e).toNat :=
      toNat_add_of_lt _ _ (by omega)
    rw [toNat_foldl σ es (acc + e) (by rw [h1]; omega), h1]
    omega

theorem toNat_sumE (σ : State) (es : List Exp) (h : (es.map fun e => (eval σ e).toNat).sum < 2 ^ 64) :
    (eval σ (sumE es)).toNat = (es.map fun e => (eval σ e).toNat).sum := by
  cases es with
  | nil => rfl
  | cons e es =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    exact toNat_foldl σ es e (by omega)

theorem vars_foldl (y : Var) : ∀ (es : List Exp) (acc : Exp), y ∈ (es.foldl (· + ·) acc).vars →
    y ∈ acc.vars ∨ ∃ e ∈ es, y ∈ e.vars
  | [], acc, h => Or.inl h
  | e :: es, acc, h => by
    rcases vars_foldl y es (acc + e) h with h | ⟨e', he', h⟩
    · simp only [Exp.vars, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨e, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h⟩

theorem vars_sumE (y : Var) (es : List Exp) (h : y ∈ (sumE es).vars) : ∃ e ∈ es, y ∈ e.vars := by
  cases es with
  | nil => simp [sumE, Exp.vars] at h
  | cons e es =>
    rcases vars_foldl y es e h with h | ⟨e', he', h⟩
    · exact ⟨e, List.mem_cons_self .., h⟩
    · exact ⟨e', List.mem_cons_of_mem _ he', h⟩

theorem vars_prodLimb (P : Nat → List (Exp × Exp)) (k : Nat) (hk : k < 5) (y : Var)
    (h : y ∈ (prodLimb P k).vars) : ∃ k' < 5, ∃ t ∈ P k', y ∈ t.1.vars ++ t.2.vars := by
  have hl : ∀ k' < 5, ∀ (f : Exp × Exp → Exp), (∀ t, ∀ y, y ∈ (f t).vars → y ∈ t.1.vars ++ t.2.vars) →
      y ∈ (sumE ((P k').map f)).vars → ∃ k' < 5, ∃ t ∈ P k', y ∈ t.1.vars ++ t.2.vars := by
    intro k' hk' f hf hy
    obtain ⟨e, he, hy⟩ := vars_sumE y _ hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact ⟨k', hk', t, ht, hf t y hy⟩
  have hlo : ∀ t : Exp × Exp, ∀ y, y ∈ (lo t.1 t.2).vars → y ∈ t.1.vars ++ t.2.vars := by
    intro t y hy; simpa [lo, Exp.vars] using hy
  have hhi : ∀ t : Exp × Exp, ∀ y, y ∈ (hi t.1 t.2).vars → y ∈ t.1.vars ++ t.2.vars := by
    intro t y hy; simpa [hi, mulhi, Exp.vars] using hy
  unfold prodLimb at h
  split at h
  · simp only [Exp.vars, List.nil_append, List.mem_append] at h
    rcases h with h | h
    · exact hl 0 (by omega) _ hlo h
    · exact hl 4 (by omega) _ hhi h
  · obtain ⟨e, he, hy⟩ := vars_sumE y _ h
    rcases List.mem_append.1 he with he | he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      exact ⟨k, hk, t, ht, hlo t y hy⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      exact ⟨k - 1, by omega, t, ht, hhi t y hy⟩

theorem lo_hi_sum (σ : State) : ∀ l : List (Exp × Exp), (l.map (pr σ)).sum = LO σ l + 2 ^ 51 * HI σ l
  | [] => rfl
  | t :: l => by
    have := lo_hi_sum σ l
    simp only [LO, HI, List.map_cons, List.sum_cons] at this ⊢
    omega

theorem LO_le (σ : State) : ∀ l : List (Exp × Exp), LO σ l ≤ l.length * (2 ^ 51 - 1)
  | [] => by simp [LO]
  | t :: l => by
    have := LO_le σ l
    have : pr σ t % 2 ^ 51 < 2 ^ 51 := Nat.mod_lt _ (by decide)
    simp only [LO, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [Nat.succ_mul]
    omega

/-- The conditions on the operand pairs `P` of `prodCarry` in state `σ`: at most five pairs per
sum, word products that are multiples of `2^13`, sums `S_k` below `2^113` and `S_4` below
`2^109`, and no pair reads a limb of `t`. -/
structure ProdOK (pfx : String) (σ : State) (P : Nat → List (Exp × Exp)) : Prop where
  len : ∀ k < 5, (P k).length ≤ 5
  dvd : ∀ k < 5, ∀ t ∈ P k, 2 ^ 13 ∣ (eval σ t.1).toNat * (eval σ t.2).toNat
  sum : ∀ k < 4, SN σ P k < 2 ^ 113
  sum4 : SN σ P 4 < 2 ^ 109
  reads : ∀ k < 5, ∀ t ∈ P k, ∀ y ∈ t.1.vars ++ t.2.vars, ∀ j, y ≠ L pfx "t" j

theorem toNat_sumE_lo (σ : State) (l : List (Exp × Exp))
    (hd : ∀ t ∈ l, 2 ^ 13 ∣ (eval σ t.1).toNat * (eval σ t.2).toNat) :
    ((l.map fun t => lo t.1 t.2).map fun e => (eval σ e).toNat).sum = LO σ l := by
  rw [List.map_map]
  unfold LO
  congr 1
  apply List.map_congr_left
  intro t ht
  exact eval_lo σ t.1 t.2 (hd t ht)

theorem toNat_sumE_hi (σ : State) (l : List (Exp × Exp))
    (hd : ∀ t ∈ l, 2 ^ 13 ∣ (eval σ t.1).toNat * (eval σ t.2).toNat) :
    ((l.map fun t => hi t.1 t.2).map fun e => (eval σ e).toNat).sum = HI σ l := by
  rw [List.map_map]
  unfold HI
  congr 1
  apply List.map_congr_left
  intro t ht
  exact eval_hi σ t.1 t.2 (hd t ht)

/-- The limbs of the product before carrying. -/
theorem eval_prodLimb (pfx : String) (σ : State) (P : Nat → List (Exp × Exp)) (h : ProdOK pfx σ P)
    (k : Nat) (hk : k < 5) :
    (eval σ (prodLimb P k)).toNat =
      if k = 0 then LO σ (P 0) + 19 * HI σ (P 4) else LO σ (P k) + HI σ (P (k - 1)) := by
  have hb : ∀ k < 5, LO σ (P k) < 5 * 2 ^ 51 ∧ HI σ (P k) < 2 ^ 62 := by
    intro k hk
    have h1 := LO_le σ (P k)
    have h2 := lo_hi_sum σ (P k)
    have h3 := h.len k hk
    have h4 : (P k).length * (2 ^ 51 - 1) ≤ 5 * (2 ^ 51 - 1) := Nat.mul_le_mul_right _ h3
    have h5 : SN σ P k < 2 ^ 113 := by
      by_cases hk4 : k < 4
      · exact h.sum k hk4
      · have := h.sum4; have e : k = 4 := by omega
        subst e; omega
    unfold SN at h5
    omega
  have h4 : HI σ (P 4) < 2 ^ 58 := by
    have h2 := lo_hi_sum σ (P 4)
    have := h.sum4
    unfold SN at this
    omega
  unfold prodLimb
  split
  · rename_i hk0
    subst hk0
    have l0 := toNat_sumE_lo σ (P 0) (h.dvd 0 (by omega))
    have h0 := toNat_sumE_hi σ (P 4) (h.dvd 4 (by omega))
    have b0 := hb 0 (by omega)
    show (eval σ (sumE _) + (19 : Word) * eval σ (sumE _)).toNat = _
    have e1 := toNat_sumE σ ((P 0).map fun t => lo t.1 t.2) (by rw [l0]; omega)
    have e2 := toNat_sumE σ ((P 4).map fun t => hi t.1 t.2) (by rw [h0]; omega)
    rw [l0] at e1
    rw [h0] at e2
    have e3 : ((19 : Word) * eval σ (sumE ((P 4).map fun t => hi t.1 t.2))).toNat =
        19 * HI σ (P 4) := by
      rw [toNat_mul_of_lt _ _ (by rw [e2]; show 19 * _ < _; omega), e2]; rfl
    rw [toNat_add_of_lt _ _ (by rw [e1, e3]; omega), e1, e3]
  · rename_i hk0
    have l0 := toNat_sumE_lo σ (P k) (h.dvd k hk)
    have h0 := toNat_sumE_hi σ (P (k - 1)) (h.dvd (k - 1) (by omega))
    have bk := hb k hk
    have bk1 := hb (k - 1) (by omega)
    rw [toNat_sumE σ _ (by rw [List.map_append, List.sum_append, l0, h0]; omega),
      List.map_append, List.sum_append, l0, h0]

theorem limbs_assigns (X : Nat → Var) (E : Nat → Exp) :
    block (limbs.map fun i => X i ::= E i) = assigns X E 5 := rfl

/-- The product limbs and their carry pass: `Σ S_k 2^(51 k)` is the value of `t` plus a multiple
of `p`, and the limbs of `t` are reduced. -/
theorem prodCarry_correct (pfx : String) (P : Nat → List (Exp × Exp)) (σ : State)
    (h : ProdOK pfx σ P) :
    ∃ Q, fval (run (prodCarry pfx P) σ) pfx "t" + KemSpec.X25519.p * Q =
      SN σ P 0 + 2 ^ 51 * SN σ P 1 + 2 ^ 102 * SN σ P 2 + 2 ^ 153 * SN σ P 3 + 2 ^ 204 * SN σ P 4 ∧
    (∀ j, 1 ≤ j → j < 5 → lv (run (prodCarry pfx P) σ) pfx "t" j < 2 ^ 51) ∧
    lv (run (prodCarry pfx P) σ) pfx "t" 0 < 2 ^ 51 + 2 ^ 17 := by
  have hrun : run (prodCarry pfx P) σ =
      run (carry pfx "t") (run (assigns (L pfx "t") (prodLimb P) 5) σ) := by
    rw [prodCarry, CT.run_block_cons, run_block_single, limbs_assigns]
  rw [hrun]
  have hok : AssignsOK (L pfx "t") (prodLimb P) 5 := by
    refine ⟨fun i _ j _ hij e => hij ((L_inj ..).1 e), fun k hk j _ hm => ?_⟩
    obtain ⟨k', hk', t, ht, hy⟩ := vars_prodLimb P k hk _ hm
    exact h.reads k' hk' t ht _ hy j rfl
  have ht := (run_assigns (L pfx "t") (prodLimb P) 5 hok σ).1
  generalize run (assigns (L pfx "t") (prodLimb P) 5) σ = σ1 at ht
  have hl : ∀ k < 5, lv σ1 pfx "t" k =
      if k = 0 then LO σ (P 0) + 19 * HI σ (P 4) else LO σ (P k) + HI σ (P (k - 1)) := by
    intro k hk
    unfold lv
    rw [ht k hk]
    exact eval_prodLimb pfx σ P h k hk
  have hs : ∀ k < 5, SN σ P k = LO σ (P k) + 2 ^ 51 * HI σ (P k) := fun k _ => lo_hi_sum σ (P k)
  have hlo : ∀ k < 5, LO σ (P k) ≤ 5 * (2 ^ 51 - 1) := fun k hk =>
    Nat.le_trans (LO_le σ (P k)) (Nat.mul_le_mul_right _ (h.len k hk))
  have l0 : lv σ1 pfx "t" 0 = LO σ (P 0) + 19 * HI σ (P 4) := by rw [hl 0 (by omega)]; rfl
  have l1 : lv σ1 pfx "t" 1 = LO σ (P 1) + HI σ (P 0) := by rw [hl 1 (by omega)]; rfl
  have l2 : lv σ1 pfx "t" 2 = LO σ (P 2) + HI σ (P 1) := by rw [hl 2 (by omega)]; rfl
  have l3 : lv σ1 pfx "t" 3 = LO σ (P 3) + HI σ (P 2) := by rw [hl 3 (by omega)]; rfl
  have l4 : lv σ1 pfx "t" 4 = LO σ (P 4) + HI σ (P 3) := by rw [hl 4 (by omega)]; rfl
  have s0 := hs 0 (by omega); have s1 := hs 1 (by omega); have s2 := hs 2 (by omega)
  have s3 := hs 3 (by omega); have s4 := hs 4 (by omega)
  have b0 := hlo 0 (by omega); have b1 := hlo 1 (by omega); have b2 := hlo 2 (by omega)
  have b3 := hlo 3 (by omega); have b4 := hlo 4 (by omega)
  have u0 := h.sum 0 (by omega); have u1 := h.sum 1 (by omega); have u2 := h.sum 2 (by omega)
  have u3 := h.sum 3 (by omega); have u4 := h.sum4
  obtain ⟨c, hc, hv, hr, hr0⟩ := carry_correct pfx "t" σ1 (by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
      omega)
  refine ⟨c + HI σ (P 4), ?_, hr, by omega⟩
  have hv1 : fval σ1 pfx "t" = (LO σ (P 0) + 19 * HI σ (P 4)) + 2 ^ 51 * (LO σ (P 1) + HI σ (P 0)) +
      2 ^ 102 * (LO σ (P 2) + HI σ (P 1)) + 2 ^ 153 * (LO σ (P 3) + HI σ (P 2)) +
      2 ^ 204 * (LO σ (P 4) + HI σ (P 3)) := by
    unfold fval; rw [l0, l1, l2, l3, l4]
  rw [p_eq] at hv ⊢
  omega

/-! ## Copies -/

theorem fcopy_get (pfx dst a : String) (hd : ND dst) (ha : ND a) (σ : State) :
    ∀ j < 5, (run (fcopy pfx dst a) σ).get (L pfx dst j) = σ.get (L pfx a j) := by
  have hok : AssignsOK (L pfx dst) (fun i => v (L pfx a i)) 5 := by
    refine ⟨fun i _ j _ hij e => hij ((L_inj ..).1 e), fun k _ j hj hm => ?_⟩
    simp only [v_def, Exp.vars, List.mem_singleton] at hm
    exact L_ne hd ha pfx (by by_cases e : dst = a; exact Or.inr (by omega); exact Or.inl e) hm
  exact (run_assigns (L pfx dst) (fun i => v (L pfx a i)) 5 hok σ).1

end KemImpl.X25519.Proofs
