import KemImpl.X25519.Field

/-!
# What the field fragments compute

Proofs about the program fragments of `KemImpl.X25519.Field`, run with `CT.run` on any state
whose inputs are in range:

- `cswap_correct`: the masked conditional swap exchanges the limbs of the two elements when
  the mask is all ones and leaves them when it is zero (`cswap_word` is the word identity,
  `mask_of_bit` the mask the ladder computes from its swap bit). `cswapNames_x` and
  `cswapNames_z` discharge its name conditions for the two swaps of the ladder.
- `carry_correct`: one carry pass on limbs below `2^62` in magnitude changes the value
  `Σ signed(f_j) 2^(16 j)` by a multiple of `2^256 - 38 = 2p` and leaves limbs 1–15 in
  `[0, 2^16)`.
- `carry2_correct`: the two passes `fmul`, `fsq` and `fmulSmall` end with keep the value
  modulo `p` and leave limb 0 in `[-38, 2^16 + 38)`, the bound the limb analysis in
  `KemImpl.X25519.Field` assumes.

The word facts (`cswap_word`, `sv_sar16`, `sv_and_ffff`, `sv_add`, `sv_mul38`) are proved
from the `BitVec` and `UInt64` libraries, without `bv_decide`, so every theorem here rests on
Lean's three standard axioms only.
-/

namespace KemImpl.X25519.Proofs
open CT KemImpl.X25519

/-! ## Running blocks -/

theorem run_block_cons (s : Stmt) (ss : List Stmt) (σ : State) :
    run (block (s :: ss)) σ = run (block ss) (run s σ) := by
  cases ss <;> rfl

theorem run_block_append (l₁ l₂ : List Stmt) (σ : State) :
    run (block (l₁ ++ l₂)) σ = run (block l₂) (run (block l₁) σ) := by
  induction l₁ generalizing σ with
  | nil => rfl
  | cons s ss ih => rw [List.cons_append, run_block_cons, run_block_cons, ih]

theorem run_flatMap_succ (f : Nat → List Stmt) (k : Nat) (σ : State) :
    run (block ((List.range (k + 1)).flatMap f)) σ =
      run (block (f k)) (run (block ((List.range k).flatMap f)) σ) := by
  rw [List.range_succ, List.flatMap_append, run_block_append]
  simp

@[simp] theorem run_assign (x : Var) (e : Exp) (σ : State) : run (x ::= e) σ = σ.set x (eval σ e) := rfl

@[simp] theorem run_block_nil (σ : State) : run (block []) σ = σ := rfl

/-! ## Variable names

The side conditions on names reduce to equations between `f ++ toString i` for concrete
element names `f` and limb indices below 16, which `decide` settles. -/

theorem L_eq_L (pfx f g : String) (i j : Nat) :
    L pfx f i = L pfx g j ↔ f ++ toString i = g ++ toString j := by
  simp [L, String.append_assoc]

theorem L_eq_V (pfx f x : String) (i : Nat) : L pfx f i = V pfx x ↔ f ++ toString i = x := by
  simp [L, V, String.append_assoc]

theorem V_eq_V (pfx x y : String) : V pfx x = V pfx y ↔ x = y := by
  simp [V]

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

/-- Names an element pair `a`, `b`, a mask `m` and the temporary `c` must satisfy: all limb
names distinct from each other and from `m` and `c`. -/
structure CswapNames (a b m : String) : Prop where
  ab : ∀ i < 16, ∀ j < 16, a ++ toString i ≠ b ++ toString j
  aa : ∀ i < 16, ∀ j < 16, i ≠ j → a ++ toString i ≠ a ++ toString j
  bb : ∀ i < 16, ∀ j < 16, i ≠ j → b ++ toString i ≠ b ++ toString j
  ac : ∀ i < 16, a ++ toString i ≠ "c"
  bc : ∀ i < 16, b ++ toString i ≠ "c"
  am : ∀ i < 16, a ++ toString i ≠ m
  bm : ∀ i < 16, b ++ toString i ≠ m
  mc : m ≠ "c"

/-- One limb of `cswap`. -/
theorem cswap_limb (pfx m a b : String) (hn : CswapNames a b m) (i : Nat) (hi : i < 16)
    (σ : State) :
    run (block (cswapLimb pfx m a b i)) σ =
      let X := σ.get (V pfx m) &&& (σ.get (L pfx a i) ^^^ σ.get (L pfx b i))
      ((σ.set (V pfx "c") X).set (L pfx a i) (σ.get (L pfx a i) ^^^ X)).set (L pfx b i)
        (σ.get (L pfx b i) ^^^ X) := by
  have hac : V pfx "c" ≠ L pfx a i := fun h => hn.ac i hi ((L_eq_V ..).1 h.symm)
  have hbc : V pfx "c" ≠ L pfx b i := fun h => hn.bc i hi ((L_eq_V ..).1 h.symm)
  have hab : L pfx a i ≠ L pfx b i := fun h => hn.ab i hi i hi ((L_eq_L ..).1 h)
  simp [cswapLimb, run_block_cons, run, eval, BinOp.apply, State.get_set, hac, hbc, hab,
    hac.symm]

/-- The state after the first `k` limbs of `cswap`. -/
def cswapUpTo (pfx m a b : String) (k : Nat) (σ : State) : State :=
  run (block ((List.range k).flatMap (cswapLimb pfx m a b))) σ

/-- Invariant: after `k` limbs, the limbs below `k` are swapped (or kept), the others and the
mask are untouched. -/
theorem cswapUpTo_spec (pfx m a b : String) (hn : CswapNames a b m) (σ : State)
    (hm : σ.get (V pfx m) = 0 ∨ σ.get (V pfx m) = 0xFFFFFFFFFFFFFFFF) :
    ∀ k ≤ 16, (cswapUpTo pfx m a b k σ).get (V pfx m) = σ.get (V pfx m) ∧
      ∀ j < 16,
        (cswapUpTo pfx m a b k σ).get (L pfx a j) = (if j < k then
          (if σ.get (V pfx m) = 0 then σ.get (L pfx a j) else σ.get (L pfx b j))
          else σ.get (L pfx a j)) ∧
        (cswapUpTo pfx m a b k σ).get (L pfx b j) = (if j < k then
          (if σ.get (V pfx m) = 0 then σ.get (L pfx b j) else σ.get (L pfx a j))
          else σ.get (L pfx b j)) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun j _ => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨ihm, ihl⟩ := ih (by omega)
    obtain ⟨ihak, ihbk⟩ := ihl k (by omega)
    rw [ite_eq_right (Nat.lt_irrefl k)] at ihak ihbk
    have hstep : cswapUpTo pfx m a b (k + 1) σ =
        run (block (cswapLimb pfx m a b k)) (cswapUpTo pfx m a b k σ) := run_flatMap_succ ..
    rw [hstep, cswap_limb pfx m a b hn k (by omega)]
    simp only []
    have hmc : V pfx m ≠ V pfx "c" := fun h => hn.mc ((V_eq_V ..).1 h)
    have hma : V pfx m ≠ L pfx a k := fun h => hn.am k (by omega) ((L_eq_V ..).1 h.symm)
    have hmb : V pfx m ≠ L pfx b k := fun h => hn.bm k (by omega) ((L_eq_V ..).1 h.symm)
    have hw := cswap_word (σ.get (V pfx m)) (σ.get (L pfx a k)) (σ.get (L pfx b k)) hm
    refine ⟨?_, fun j hj => ⟨?_, ?_⟩⟩
    · simp only [State.get_set, hmc.symm, hma.symm, hmb.symm, ite_false, ihm]
    · by_cases hjk : j = k
      · subst hjk
        have hab : L pfx b j ≠ L pfx a j := fun h => hn.ab j hj j hj ((L_eq_L ..).1 h.symm)
        simp only [State.get_set, hab, ite_false, ite_true, ihm, ihak, ihbk,
          ite_eq_left (Nat.lt_succ_self j)]
        exact hw.1
      · have h1 : L pfx b k ≠ L pfx a j := fun h => hn.ab j hj k (by omega) ((L_eq_L ..).1 h.symm)
        have h2 : L pfx a k ≠ L pfx a j :=
          fun h => hn.aa k (by omega) j hj (Ne.symm hjk) ((L_eq_L ..).1 h)
        have h3 : V pfx "c" ≠ L pfx a j := fun h => hn.ac j hj ((L_eq_V ..).1 h.symm)
        simp only [State.get_set, h1, h2, h3, ite_false, (ihl j hj).1]
        by_cases hlt : j < k
        · rw [ite_eq_left hlt, ite_eq_left (show j < k + 1 by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (show ¬ j < k + 1 by omega)]
    · by_cases hjk : j = k
      · subst hjk
        simp only [State.get_set, ite_true, ihm, ihak, ihbk, ite_eq_left (Nat.lt_succ_self j)]
        exact hw.2
      · have h1 : L pfx b k ≠ L pfx b j :=
          fun h => hn.bb k (by omega) j hj (Ne.symm hjk) ((L_eq_L ..).1 h)
        have h2 : L pfx a k ≠ L pfx b j := fun h => hn.ab k (by omega) j hj ((L_eq_L ..).1 h)
        have h3 : V pfx "c" ≠ L pfx b j := fun h => hn.bc j hj ((L_eq_V ..).1 h.symm)
        simp only [State.get_set, h1, h2, h3, ite_false, (ihl j hj).2]
        by_cases hlt : j < k
        · rw [ite_eq_left hlt, ite_eq_left (show j < k + 1 by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (show ¬ j < k + 1 by omega)]

/-- `cswap pfx m a b` swaps the limbs of `a` and `b` when the mask variable `m` is all ones
and leaves them when it is zero. -/
theorem cswap_correct (pfx m a b : String) (hn : CswapNames a b m) (σ : State)
    (hm : σ.get (V pfx m) = 0 ∨ σ.get (V pfx m) = 0xFFFFFFFFFFFFFFFF) (i : Nat) (hi : i < 16) :
    (run (cswap pfx m a b) σ).get (L pfx a i) =
        (if σ.get (V pfx m) = 0 then σ.get (L pfx a i) else σ.get (L pfx b i)) ∧
    (run (cswap pfx m a b) σ).get (L pfx b i) =
        (if σ.get (V pfx m) = 0 then σ.get (L pfx b i) else σ.get (L pfx a i)) := by
  have h := ((cswapUpTo_spec pfx m a b hn σ hm 16 (Nat.le_refl _)).2 i hi)
  rw [ite_eq_left hi, ite_eq_left hi] at h
  exact h

/-- The two swaps the ladder makes satisfy the name conditions. -/
theorem cswapNames_x : CswapNames "xb" "xc" "m" := ⟨by decide, by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩
theorem cswapNames_z : CswapNames "zb" "zc" "m" := ⟨by decide, by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩

/-- The ladder's mask `0 - sw` is all ones or zero when the swap bit `sw` is 1 or 0. -/
theorem mask_of_bit (s : Word) (h : s = 0 ∨ s = 1) :
    (0 : Word) - s = 0 ∨ (0 : Word) - s = 0xFFFFFFFFFFFFFFFF := by
  rcases h with rfl | rfl <;> decide

/-! ## Signed limbs -/

/-- A word read as a signed (two's complement) integer. -/
def sv (w : Word) : Int := w.toBitVec.toInt

/-- The carry: an arithmetic shift is a floor division. -/
theorem sv_sar16 (x : Word) : sv (sarW x 16) = sv x / 65536 := by
  simp only [sv, sarW, UInt64.toBitVec_ofBitVec]
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

/-- The kept limb: masking with `0xffff` is the non-negative remainder. -/
theorem sv_and_ffff (x : Word) : sv (x &&& 0xffff) = sv x % 65536 := by
  have hx : (x &&& 0xffff).toBitVec = x.toBitVec &&& 0xffff#64 := rfl
  simp only [sv, hx]
  rw [BitVec.toInt_and]
  have e : (0xffff#64).toNat = 65535 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod (n := 16) x.toBitVec.toNat]
  rw [BitVec.toInt_eq_toNat_bmod]
  have hn := x.toBitVec.isLt
  generalize x.toBitVec.toNat = n at *
  simp only [Int.bmod]
  split <;> split <;> omega

theorem sv_add (x y : Word) (h1 : -2^63 ≤ sv x + sv y) (h2 : sv x + sv y < 2^63) :
    sv (x + y) = sv x + sv y := by
  simp only [sv, UInt64.toBitVec_add]
  apply BitVec.toInt_add_of_not_saddOverflow
  simp [BitVec.saddOverflow, sv] at *
  omega

theorem sv_mul38 (x : Word) (h1 : -2^57 < sv x) (h2 : sv x < 2^57) :
    sv (38 * x) = 38 * sv x := by
  simp only [sv, UInt64.toBitVec_mul]
  rw [BitVec.toInt_mul_of_not_smulOverflow]
  · rfl
  · simp [BitVec.smulOverflow, sv] at *
    omega

/-! ## The value of an element -/

/-- `Σ_{j<n} g j · 2^(16 j)` -/
def wsum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => wsum g n + g n * 2 ^ (16 * n)

/-- The integer the limbs of element `f` stand for: `Σ_{j<16} signed(f_j) · 2^(16 j)`. -/
def fval (σ : State) (pfx f : String) : Int := wsum (fun j => sv (σ.get (L pfx f j))) 16

/-- Changing `g` at two places `a ≠ b` changes the sum by the two weighted differences. -/
theorem wsum_update2 (g h : Nat → Int) (a b : Nat) (hab : a ≠ b) :
    ∀ n, (∀ j < n, j ≠ a → j ≠ b → h j = g j) →
      wsum h n = wsum g n + (if a < n then (h a - g a) * 2 ^ (16 * a) else 0) +
        (if b < n then (h b - g b) * 2 ^ (16 * b) else 0) := by
  intro n
  induction n with
  | zero => intro _; simp [wsum]
  | succ n ih =>
    intro he
    have ih' := ih (fun j hj => he j (by omega))
    simp only [wsum, ih']
    by_cases hna : n = a
    · subst hna
      by_cases hb : b < n
      · simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, hb,
          show b < n + 1 by omega, Int.sub_mul]
        omega
      · simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, hb,
          show ¬ b < n + 1 by omega, Int.sub_mul]
        omega
    · by_cases hnb : n = b
      · subst hnb
        by_cases ha : a < n
        · simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, ha,
            show a < n + 1 by omega, Int.sub_mul]
          omega
        · simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, ha,
            show ¬ a < n + 1 by omega, Int.sub_mul]
          omega
      · rw [he n (Nat.lt_succ_self n) hna hnb]
        have e1 : (a < n + 1) = (a < n) := propext ⟨fun _ => by omega, fun _ => by omega⟩
        have e2 : (b < n + 1) = (b < n) := propext ⟨fun _ => by omega, fun _ => by omega⟩
        simp only [e1, e2]
        omega

/-- Limbs in `[0, 2^16)` stand for a value in `[0, 2^(16 n))`. -/
theorem wsum_range (g : Nat → Int) :
    ∀ n, (∀ j < n, 0 ≤ g j ∧ g j < 65536) → 0 ≤ wsum g n ∧ wsum g n < 2 ^ (16 * n) := by
  intro n
  induction n with
  | zero => intro _; simp [wsum]
  | succ n ih =>
    intro hg
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => hg j (by omega))
    obtain ⟨g1, g2⟩ := hg n (by omega)
    have hP : (0 : Int) < 2 ^ (16 * n) := Int.pow_pos (by decide)
    have hP' : (2 : Int) ^ (16 * (n + 1)) = 65536 * 2 ^ (16 * n) := by
      rw [Nat.mul_succ, Int.pow_add, Int.mul_comm]; rfl
    have m1 : 0 ≤ g n * 2 ^ (16 * n) := Int.mul_nonneg g1 (Int.le_of_lt hP)
    have m2 : g n * 2 ^ (16 * n) ≤ 65535 * 2 ^ (16 * n) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hP)
    simp only [wsum, hP']
    omega

/-! ## Names of limbs -/

theorem toString_ne16 : ∀ i < 16, ∀ j < 16, i ≠ j → toString i ≠ toString j := by decide

/-- Distinct limbs of one element have distinct names, for any prefix and element name. -/
theorem L_ne (pfx f : String) (i j : Nat) (hi : i < 16) (hj : j < 16) (hij : i ≠ j) :
    L pfx f i ≠ L pfx f j := by
  intro h
  rw [L_eq_L, String.append_right_inj] at h
  exact toString_ne16 i hi j hj hij h

/-! ## A carry pass -/

/-- The state after the first `k` steps of the in-place carry pass on `f`. -/
def carryUpTo (pfx f : String) (k : Nat) (σ : State) : State :=
  run (block ((List.range k).flatMap (carryStep pfx f f))) σ

theorem carryStep_lt (pfx f : String) (k : Nat) (hk : k < 15) (σ : State) :
    run (block (carryStep pfx f f k)) σ =
      (σ.set (L pfx f (k + 1)) (σ.get (L pfx f (k + 1)) + sarW (σ.get (L pfx f k)) 16)).set
        (L pfx f k) (σ.get (L pfx f k) &&& 0xffff) := by
  have hne : L pfx f (k + 1) ≠ L pfx f k := L_ne pfx f _ _ (by omega) (by omega) (by omega)
  simp [carryStep, nLimbs, show k + 1 < 16 by omega, run_block_cons, run, eval, BinOp.apply, sar,
    State.get_set, hne]

theorem carryStep_last (pfx f : String) (σ : State) :
    run (block (carryStep pfx f f 15)) σ =
      (σ.set (L pfx f 0) (σ.get (L pfx f 0) + 38 * sarW (σ.get (L pfx f 15)) 16)).set
        (L pfx f 15) (σ.get (L pfx f 15) &&& 0xffff) := by
  have hne : L pfx f 0 ≠ L pfx f 15 := L_ne pfx f _ _ (by omega) (by omega) (by omega)
  simp [carryStep, nLimbs, run_block_cons, run, eval, BinOp.apply, sar, State.get_set, hne]

/-- The invariant of the first 15 steps: the value is unchanged, limbs below `k` are in
`[0, 2^16)`, limbs above `k` are untouched, and limb `k` (which has received the carry) is
below `2^62 + 2^47` in magnitude. -/
theorem carryUpTo_spec (pfx f : String) (σ : State)
    (h : ∀ j < 16, -2^62 < sv (σ.get (L pfx f j)) ∧ sv (σ.get (L pfx f j)) < 2^62) :
    ∀ k ≤ 15,
      fval (carryUpTo pfx f k σ) pfx f = fval σ pfx f ∧
      (∀ j < k, 0 ≤ sv ((carryUpTo pfx f k σ).get (L pfx f j)) ∧
        sv ((carryUpTo pfx f k σ).get (L pfx f j)) < 65536) ∧
      (∀ j < 16, k < j → (carryUpTo pfx f k σ).get (L pfx f j) = σ.get (L pfx f j)) ∧
      -(2^62 + 2^47) < sv ((carryUpTo pfx f k σ).get (L pfx f k)) ∧
        sv ((carryUpTo pfx f k σ).get (L pfx f k)) < 2^62 + 2^47 := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 := h 0 (by omega)
    have e : carryUpTo pfx f 0 σ = σ := rfl
    rw [e]
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ _ => rfl, by omega, by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := ih (by omega)
    have hstep : carryUpTo pfx f (k + 1) σ =
        run (block (carryStep pfx f f k)) (carryUpTo pfx f k σ) := run_flatMap_succ ..
    generalize carryUpTo pfx f k σ = σk at ih1 ih2 ih3 ih4 ih5 hstep
    rw [hstep, carryStep_lt pfx f k (by omega)]
    have hy : σk.get (L pfx f (k + 1)) = σ.get (L pfx f (k + 1)) :=
      ih3 (k + 1) (by omega) (by omega)
    have hyb := h (k + 1) (by omega)
    rw [← hy] at hyb
    generalize hx : σk.get (L pfx f k) = x at ih4 ih5
    generalize hy' : σk.get (L pfx f (k + 1)) = y at hyb
    have hq := sv_sar16 x
    have hr := sv_and_ffff x
    have hsum : sv (y + sarW x 16) = sv y + sv x / 65536 := by
      rw [sv_add _ _ (by omega) (by omega), hq]
    -- the limbs after the step
    have get_new : ∀ j < 16,
        ((σk.set (L pfx f (k + 1)) (y + sarW x 16)).set (L pfx f k) (x &&& 0xffff)).get
          (L pfx f j) =
          if j = k then x &&& 0xffff else if j = k + 1 then y + sarW x 16
          else σk.get (L pfx f j) := by
      intro j hj
      simp only [State.get_set]
      by_cases hjk : j = k
      · subst hjk; simp
      · have n1 : L pfx f k ≠ L pfx f j := L_ne pfx f _ _ (by omega) hj (Ne.symm hjk)
        by_cases hjk1 : j = k + 1
        · subst hjk1; simp [n1]
        · have n2 : L pfx f (k + 1) ≠ L pfx f j := L_ne pfx f _ _ (by omega) hj (Ne.symm hjk1)
          simp [n1, n2, hjk, hjk1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- the value: the step moves `q · 2^16` out of limb `k` and `q` into limb `k + 1`
      rw [← ih1]
      unfold fval
      rw [wsum_update2 (fun j => sv (σk.get (L pfx f j))) _ k (k + 1) (by omega) 16 (by
        intro j hj h1 h2
        simp only [get_new j hj, h1, h2, ite_false])]
      simp only [show k < 16 by omega, show k + 1 < 16 by omega, ite_true,
        get_new k (by omega), get_new (k + 1) (by omega), show k + 1 ≠ k by omega, ite_false,
        hx, hy', hr, hsum]
      have hP : (2 : Int) ^ (16 * (k + 1)) = 65536 * 2 ^ (16 * k) := by
        rw [Nat.mul_succ, Int.pow_add, Int.mul_comm]; rfl
      rw [hP]
      have e1 : sv x % 65536 - sv x = -(65536 * (sv x / 65536)) := by omega
      have e2 : sv y + sv x / 65536 - sv y = sv x / 65536 := by omega
      rw [e1, e2, Int.neg_mul, Int.mul_assoc, ← Int.mul_assoc (sv x / 65536),
        Int.mul_comm (sv x / 65536) 65536, Int.mul_assoc]
      omega
    · intro j hj
      rw [get_new j (by omega)]
      by_cases hjk : j = k
      · simp only [hjk, ite_true, hr]; omega
      · simp only [hjk, show j ≠ k + 1 by omega, ite_false]
        exact ih2 j (by omega)
    · intro j hj hkj
      rw [get_new j hj, ite_eq_right (show j ≠ k by omega), ite_eq_right (show j ≠ k + 1 by omega)]
      exact ih3 j hj (by omega)
    · rw [get_new (k + 1) (by omega), ite_eq_right (show k + 1 ≠ k by omega), ite_eq_left rfl,
        hsum]
      omega
    · rw [get_new (k + 1) (by omega), ite_eq_right (show k + 1 ≠ k by omega), ite_eq_left rfl,
        hsum]
      omega

/-- **Carry propagation.** One in-place carry pass on element `f` whose limbs are below
`2^62` in magnitude. With `c = ⌊value / 2^256⌋` (the carry out of limb 15, below `2^47` in
magnitude), the value drops by `c · (2^256 - 38) = 2cp`, so it is unchanged modulo
`p = 2^255 - 19`; limbs 1–15 end in `[0, 2^16)` and limb 0 in `38c + [0, 2^16)`. -/
theorem carry_correct (pfx f : String) (σ : State)
    (h : ∀ j < 16, -2^62 < sv (σ.get (L pfx f j)) ∧ sv (σ.get (L pfx f j)) < 2^62) :
    fval (run (carry pfx f f) σ) pfx f =
        fval σ pfx f - fval σ pfx f / 2^256 * (2^256 - 38) ∧
    -2^47 < fval σ pfx f / 2^256 ∧ fval σ pfx f / 2^256 < 2^47 ∧
    (∀ j, 1 ≤ j → j < 16 → 0 ≤ sv ((run (carry pfx f f) σ).get (L pfx f j)) ∧
      sv ((run (carry pfx f f) σ).get (L pfx f j)) < 65536) ∧
    0 ≤ sv ((run (carry pfx f f) σ).get (L pfx f 0)) - 38 * (fval σ pfx f / 2^256) ∧
    sv ((run (carry pfx f f) σ).get (L pfx f 0)) - 38 * (fval σ pfx f / 2^256) < 65536 := by
  obtain ⟨i1, i2, _, i4, i5⟩ := carryUpTo_spec pfx f σ h 15 (Nat.le_refl _)
  have hrun : run (carry pfx f f) σ =
      run (block (carryStep pfx f f 15)) (carryUpTo pfx f 15 σ) := run_flatMap_succ ..
  rw [hrun, carryStep_last]
  generalize carryUpTo pfx f 15 σ = σk at i1 i2 i4 i5
  have hy := i2 0 (by omega)
  have hlow := wsum_range (fun j => sv (σk.get (L pfx f j))) 15 (fun j hj => i2 j hj)
  -- the value before the last step: limbs 0–14 in range, plus limb 15 times 2^240
  have hsplit : fval σk pfx f =
      wsum (fun j => sv (σk.get (L pfx f j))) 15 + sv (σk.get (L pfx f 15)) * 2 ^ 240 := rfl
  generalize hx : σk.get (L pfx f 15) = x at i4 i5 hsplit
  generalize hy' : σk.get (L pfx f 0) = y at hy
  have hq := sv_sar16 x
  have hr := sv_and_ffff x
  have h38 : sv (38 * sarW x 16) = 38 * (sv x / 65536) := by
    rw [sv_mul38 _ (by omega) (by omega), hq]
  have hsum : sv (y + 38 * sarW x 16) = sv y + 38 * (sv x / 65536) := by
    rw [sv_add _ _ (by omega) (by omega), h38]
  have get_new : ∀ j < 16,
      ((σk.set (L pfx f 0) (y + 38 * sarW x 16)).set (L pfx f 15) (x &&& 0xffff)).get
        (L pfx f j) =
        if j = 15 then x &&& 0xffff else if j = 0 then y + 38 * sarW x 16
        else σk.get (L pfx f j) := by
    intro j hj
    simp only [State.get_set]
    by_cases hj15 : j = 15
    · subst hj15; simp
    · have n1 : L pfx f 15 ≠ L pfx f j := L_ne pfx f _ _ (by omega) hj (Ne.symm hj15)
      by_cases hj0 : j = 0
      · subst hj0; simp [n1]
      · have n2 : L pfx f 0 ≠ L pfx f j := L_ne pfx f _ _ (by omega) hj (Ne.symm hj0)
        simp [n1, n2, hj15, hj0]
  have hc : fval σ pfx f / 2 ^ 256 = sv x / 65536 := by
    rw [← i1, hsplit]
    simp only [show (16 * 15 : Nat) = 240 by rfl] at hlow
    omega
  rw [hc]
  refine ⟨?_, by omega, by omega, ?_, ?_, ?_⟩
  · rw [← i1]
    unfold fval
    rw [wsum_update2 (fun j => sv (σk.get (L pfx f j))) _ 15 0 (by omega) 16 (by
      intro j hj h1 h2
      simp only [get_new j hj, h1, h2, ite_false])]
    simp only [show (15 : Nat) < 16 by omega, show (0 : Nat) < 16 by omega, ite_true,
      get_new 15 (by omega), get_new 0 (by omega), show (0 : Nat) ≠ 15 by omega, ite_false,
      hx, hy', hr, hsum]
    have e : sv x % 65536 - sv x = -(65536 * (sv x / 65536)) := by omega
    rw [e]
    simp only [show (16 * 15 : Nat) = 240 by rfl, show (16 * 0 : Nat) = 0 by rfl]
    omega
  · intro j hj1 hj
    rw [get_new j hj]
    by_cases hj15 : j = 15
    · simp only [hj15, ite_true, hr]; omega
    · simp only [hj15, show j ≠ 0 by omega, ite_false]
      exact i2 j (by omega)
  · rw [get_new 0 (by omega), ite_eq_right (show (0 : Nat) ≠ 15 by omega), ite_eq_left rfl, hsum]
    omega
  · rw [get_new 0 (by omega), ite_eq_right (show (0 : Nat) ≠ 15 by omega), ite_eq_left rfl, hsum]
    omega

/-- `p = 2^255 - 19` -/
def pInt : Int := 2 ^ 255 - 19

/-- **Two carry passes**, as `fmul`, `fsq` and `fmulSmall` make on `t`: from limbs below
`2^62` in magnitude, the value is unchanged modulo `p`, limbs 1–15 end in `[0, 2^16)` and
limb 0 in `[-38, 2^16 + 38)`, the bounds the next operation relies on. -/
theorem carry2_correct (pfx f : String) (σ : State)
    (h : ∀ j < 16, -2^62 < sv (σ.get (L pfx f j)) ∧ sv (σ.get (L pfx f j)) < 2^62) :
    (fval (run (carry pfx f f) (run (carry pfx f f) σ)) pfx f - fval σ pfx f) % pInt = 0 ∧
    (∀ j, 1 ≤ j → j < 16 →
      0 ≤ sv ((run (carry pfx f f) (run (carry pfx f f) σ)).get (L pfx f j)) ∧
      sv ((run (carry pfx f f) (run (carry pfx f f) σ)).get (L pfx f j)) < 65536) ∧
    -38 ≤ sv ((run (carry pfx f f) (run (carry pfx f f) σ)).get (L pfx f 0)) ∧
    sv ((run (carry pfx f f) (run (carry pfx f f) σ)).get (L pfx f 0)) < 65536 + 38 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := carry_correct pfx f σ h
  generalize run (carry pfx f f) σ = σ1 at a1 a4 a5 a6
  have h1 : ∀ j < 16, -2^62 < sv (σ1.get (L pfx f j)) ∧ sv (σ1.get (L pfx f j)) < 2^62 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; omega
    · have := a4 j (by omega) hj; omega
  obtain ⟨b1, _, _, b4, b5, b6⟩ := carry_correct pfx f σ1 h1
  generalize run (carry pfx f f) σ1 = σ2 at b1 b4 b5 b6
  -- the first pass leaves a value in [38 c₁, 2^256 + 38 c₁), so the second carry is -1, 0 or 1
  refine ⟨?_, b4, ?_, ?_⟩
  · rw [b1, a1]; simp only [pInt]; omega
  · rw [a1] at b5; omega
  · rw [a1] at b6; omega

end KemImpl.X25519.Proofs
