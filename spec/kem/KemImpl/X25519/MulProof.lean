import KemImpl.X25519.Proofs
import KemSpec.X25519

/-!
# Field multiplication against the specification

`fmul_correct`: run with `CT.run`, the fragment `fmul pfx dst a b` maps elements whose limbs
are below `2^18` in magnitude (every operand the ladder passes has limbs below `2^17 + 76`) to
an element whose value is the product of theirs modulo `p`, with limbs 1–15 in `[0, 2^16)`
and limb 0 in `[-38, 2^16 + 38)`. `fmul_spec` restates the value part with the specification's
`KemSpec.X25519.fmul`.

The proof has four parts: the sixteen product assignments set each limb of `t` to its
expression evaluated in the starting state (`run_assigns`); no partial sum overflows, so each
limb is the integer convolution `mulI` (`sv_mulLimb`); the folded convolution equals the
product minus a multiple of `2^256 - 38 = 2p` (`mul_identity`, a polynomial identity in the
32 limbs, checked by `grind`); the two carry passes and the copy keep the value modulo `p`
(`carry2_correct`).
-/

namespace KemImpl.X25519.Proofs
open CT KemImpl.X25519

/-! ## Assignments to distinct variables -/

theorem run_map_succ (f : Nat → Stmt) (n : Nat) (σ : State) :
    run (block ((List.range (n + 1)).map f)) σ = run (f n) (run (block ((List.range n).map f)) σ) := by
  rw [List.range_succ, List.map_append, run_block_append]
  rfl

/-- `X k := E k` for `k < 16`, with distinct targets and right-hand sides that read none of
them, sets every `X k` to `E k` evaluated in the starting state and changes nothing else. -/
theorem run_assigns (X : Nat → Var) (E : Nat → Exp) (σ : State)
    (hX : ∀ i < 16, ∀ j < 16, i ≠ j → X i ≠ X j)
    (hE : ∀ k < 16, ∀ σ' : State, (∀ x, (∀ j < 16, x ≠ X j) → σ'.get x = σ.get x) →
      eval σ' (E k) = eval σ (E k)) :
    ∀ n ≤ 16,
      (∀ x, (∀ j < 16, x ≠ X j) →
        (run (block ((List.range n).map fun k => X k ::= E k)) σ).get x = σ.get x) ∧
      (∀ j < n, (run (block ((List.range n).map fun k => X k ::= E k)) σ).get (X j) =
        eval σ (E j)) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun x _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [run_map_succ]
    generalize run (block ((List.range n).map fun k => X k ::= E k)) σ = σn at ih1 ih2
    rw [run_assign, hE n (by omega) σn ih1]
    refine ⟨fun x hx => ?_, fun j hj => ?_⟩
    · rw [State.get_set, ite_eq_right (fun h => hx n (by omega) h.symm)]
      exact ih1 x hx
    · rw [State.get_set]
      by_cases hjn : j = n
      · subst hjn; simp
      · rw [ite_eq_right (hX n (by omega) j (by omega) (Ne.symm hjn))]
        exact ih2 j (by omega)

/-! ## Sums of products -/

theorem eval_add (σ : State) (a b : Exp) : eval σ (a + b) = eval σ a + eval σ b := rfl
theorem eval_v (σ : State) (x : Var) : eval σ (v x) = σ.get x := rfl

theorem run_block_single (s : Stmt) (σ : State) : run (block [s]) σ = run s σ := rfl

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    rw [List.filterMap_cons, List.filterMap_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
theorem eval_mul (σ : State) (a b : Exp) : eval σ (a * b) = eval σ a * eval σ b := rfl

theorem eval_foldl_congr (σ σ' : State) (es : List Exp) (h : ∀ e ∈ es, eval σ' e = eval σ e) :
    ∀ acc, eval σ' acc = eval σ acc →
      eval σ' (es.foldl (· + ·) acc) = eval σ (es.foldl (· + ·) acc) := by
  induction es with
  | nil => intro acc hacc; exact hacc
  | cons e es ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih (fun e he => h e (List.mem_cons_of_mem _ he))
    rw [eval_add, eval_add, hacc, h e (List.mem_cons_self ..)]

theorem eval_sumE_congr (σ σ' : State) (es : List Exp) (h : ∀ e ∈ es, eval σ' e = eval σ e) :
    eval σ' (sumE es) = eval σ (sumE es) := by
  cases es with
  | nil => rfl
  | cons e es =>
    exact eval_foldl_congr σ σ' es (fun e' he => h e' (List.mem_cons_of_mem _ he)) e
      (h e (List.mem_cons_self ..))

theorem mem_prods (pfx a b : String) (k : Nat) (e : Exp) (h : e ∈ prods pfx a b k) :
    ∃ i < 16, ∃ j < 16, e = v (L pfx a i) * v (L pfx b j) ∧ i ≤ k ∧ j = k - i := by
  simp only [prods, List.mem_filterMap, limbs, List.mem_range] at h
  obtain ⟨i, hi, he⟩ := h
  by_cases hc : i ≤ k ∧ k - i < nLimbs
  · rw [ite_eq_left hc] at he
    exact ⟨i, hi, k - i, hc.2, (Option.some.inj he).symm, hc.1, rfl⟩
  · rw [ite_eq_right hc] at he
    exact absurd he (by simp)

theorem length_prods (pfx a b : String) (k : Nat) : (prods pfx a b k).length ≤ 16 := by
  have := List.length_filterMap_le (fun i => if i ≤ k ∧ k - i < nLimbs then
    some (v (L pfx a i) * v (L pfx b (k - i))) else none) limbs
  simp only [limbs, nLimbs, List.length_range] at this
  exact this

theorem mul_bound (x y : Int) (hx : -2^18 < x ∧ x < 2^18) (hy : -2^18 < y ∧ y < 2^18) :
    -2^36 < x * y ∧ x * y < 2^36 := by
  have h1 : x.natAbs < 2^18 := by omega
  have h2 : y.natAbs < 2^18 := by omega
  have h3 : (x * y).natAbs < 2^36 := by
    rw [Int.natAbs_mul]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h1 (Nat.le_of_lt h2) (by omega))
      (by decide)
  omega

theorem sv_mul18 (x y : Word) (hx : -2^18 < sv x ∧ sv x < 2^18) (hy : -2^18 < sv y ∧ sv y < 2^18) :
    sv (x * y) = sv x * sv y := by
  have hb := mul_bound _ _ hx hy
  simp only [sv, UInt64.toBitVec_mul] at *
  rw [BitVec.toInt_mul_of_not_smulOverflow]
  simp only [BitVec.smulOverflow]
  generalize x.toBitVec.toInt * y.toBitVec.toInt = P at *
  simp
  omega

/-- A left-to-right sum of terms below `2^36` in magnitude, at most 16 of them, does not
overflow. -/
theorem sv_foldl (σ : State) (es : List Exp)
    (h : ∀ e ∈ es, -2^36 < sv (eval σ e) ∧ sv (eval σ e) < 2^36) :
    ∀ (acc : Exp) (m : Nat), m + es.length ≤ 16 →
      -((m : Int) * 2^36) ≤ sv (eval σ acc) ∧ sv (eval σ acc) ≤ (m : Int) * 2^36 →
      sv (eval σ (es.foldl (· + ·) acc)) = sv (eval σ acc) + (es.map fun e => sv (eval σ e)).sum ∧
      -(((m + es.length : Nat) : Int) * 2^36) ≤ sv (eval σ (es.foldl (· + ·) acc)) ∧
      sv (eval σ (es.foldl (· + ·) acc)) ≤ ((m + es.length : Nat) : Int) * 2^36 := by
  induction es with
  | nil => intro acc m _ hacc; simp only [List.foldl_nil, List.map_nil, List.sum_nil,
      List.length_nil, Nat.add_zero]; omega
  | cons e es ih =>
    intro acc m hm hacc
    have he := h e (List.mem_cons_self ..)
    have hadd : sv (eval σ (acc + e)) = sv (eval σ acc) + sv (eval σ e) := by
      rw [eval_add, sv_add _ _ (by omega) (by omega)]
    obtain ⟨r1, r2, r3⟩ := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')) (acc + e) (m + 1)
      (by simp only [List.length_cons] at hm; omega) (by rw [hadd]; push_cast; omega)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨by rw [r1, hadd]; omega, ?_, ?_⟩ <;>
      (simp only [show m + 1 + es.length = m + (es.length + 1) by omega] at r2 r3; omega)

theorem sv_sumE (σ : State) (es : List Exp) (hlen : es.length ≤ 16)
    (h : ∀ e ∈ es, -2^36 < sv (eval σ e) ∧ sv (eval σ e) < 2^36) :
    sv (eval σ (sumE es)) = (es.map fun e => sv (eval σ e)).sum ∧
      -2^40 ≤ sv (eval σ (sumE es)) ∧ sv (eval σ (sumE es)) ≤ 2^40 := by
  cases es with
  | nil =>
    have h0 : sv (eval σ (sumE [])) = 0 := by show sv 0 = 0; decide
    refine ⟨by rw [h0]; rfl, by rw [h0]; decide, by rw [h0]; decide⟩
  | cons e es =>
    have he := h e (List.mem_cons_self ..)
    obtain ⟨r1, r2, r3⟩ := sv_foldl σ es (fun e' he' => h e' (List.mem_cons_of_mem _ he')) e 1
      (by simp only [List.length_cons] at hlen; omega) (by push_cast; omega)
    simp only [List.length_cons] at hlen
    refine ⟨?_, ?_, ?_⟩
    · show sv (eval σ (es.foldl (· + ·) e)) = _
      rw [r1, List.map_cons, List.sum_cons]
    · show -2^40 ≤ sv (eval σ (es.foldl (· + ·) e))
      have : ((1 + es.length : Nat) : Int) ≤ 16 := by omega
      omega
    · show sv (eval σ (es.foldl (· + ·) e)) ≤ 2^40
      have : ((1 + es.length : Nat) : Int) ≤ 16 := by omega
      omega

/-! ## The integer convolution -/

/-- `Σ_{i+j=k} A i · B j` over limbs below 16, in the order `prods` lists the products. -/
def conv (A B : Nat → Int) (k : Nat) : Int :=
  (limbs.filterMap fun i => if i ≤ k ∧ k - i < nLimbs then some (A i * B (k - i)) else none).sum

/-- Limb `k` of the folded product, as `mulLimb` computes it. -/
def mulI (A B : Nat → Int) (k : Nat) : Int :=
  if k + 1 < nLimbs then conv A B k + 38 * conv A B (k + nLimbs) else conv A B k

/-- The signed limbs of element `f`. -/
def limbsI (σ : State) (pfx f : String) (i : Nat) : Int := sv (σ.get (L pfx f i))

theorem sv_prods (σ : State) (pfx a b : String) (k : Nat)
    (ha : ∀ j < 16, -2^18 < limbsI σ pfx a j ∧ limbsI σ pfx a j < 2^18)
    (hb : ∀ j < 16, -2^18 < limbsI σ pfx b j ∧ limbsI σ pfx b j < 2^18) :
    sv (eval σ (sumE (prods pfx a b k))) = conv (limbsI σ pfx a) (limbsI σ pfx b) k ∧
      -2^40 ≤ sv (eval σ (sumE (prods pfx a b k))) ∧ sv (eval σ (sumE (prods pfx a b k))) ≤ 2^40 := by
  have hterm : ∀ e ∈ prods pfx a b k, -2^36 < sv (eval σ e) ∧ sv (eval σ e) < 2^36 := by
    intro e he
    obtain ⟨i, hi, j, hj, rfl, _, _⟩ := mem_prods pfx a b k e he
    rw [eval_mul, eval_v, eval_v, sv_mul18 _ _ (ha i hi) (hb j hj)]
    exact mul_bound _ _ (ha i hi) (hb j hj)
  obtain ⟨r1, r2, r3⟩ := sv_sumE σ _ (length_prods pfx a b k) hterm
  refine ⟨?_, r2, r3⟩
  rw [r1, conv, prods, List.map_filterMap]
  congr 1
  apply filterMap_congr'
  intro i hi
  simp only [limbs, nLimbs, List.mem_range] at hi
  split
  · rename_i hc
    have hc' : k - i < 16 := hc.2
    simp only [Option.map_some, eval_mul]
    show some (sv (σ.get (L pfx a i) * σ.get (L pfx b (k - i)))) = _
    rw [sv_mul18 _ _ (ha i hi) (hb (k - i) (by omega))]
    rfl
  · rfl

theorem sv_mulLimb (σ : State) (pfx a b : String) (k : Nat)
    (ha : ∀ j < 16, -2^18 < limbsI σ pfx a j ∧ limbsI σ pfx a j < 2^18)
    (hb : ∀ j < 16, -2^18 < limbsI σ pfx b j ∧ limbsI σ pfx b j < 2^18) :
    sv (eval σ (mulLimb pfx a b k)) = mulI (limbsI σ pfx a) (limbsI σ pfx b) k ∧
      -2^46 < sv (eval σ (mulLimb pfx a b k)) ∧ sv (eval σ (mulLimb pfx a b k)) < 2^46 := by
  obtain ⟨p1, p2, p3⟩ := sv_prods σ pfx a b k ha hb
  obtain ⟨q1, q2, q3⟩ := sv_prods σ pfx a b (k + nLimbs) ha hb
  unfold mulLimb mulI
  split
  · have h38 : sv (eval σ (38 * sumE (prods pfx a b (k + nLimbs)))) =
        38 * sv (eval σ (sumE (prods pfx a b (k + nLimbs)))) := by
      rw [eval_mul]; exact sv_mul38 _ (by omega) (by omega)
    rw [eval_add, sv_add _ _ (by omega) (by omega), h38, p1, q1]
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  · rw [p1]; exact ⟨rfl, by omega, by omega⟩

/-! ## The algebra -/

theorem range16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The folded convolution is the product minus a multiple of `2^256 - 38`. -/
theorem mul_identity (A B : Nat → Int) :
    wsum (mulI A B) 16 = wsum A 16 * wsum B 16 -
      (2 ^ 256 - 38) * wsum (fun k => conv A B (k + 16)) 15 := by
  simp [wsum, mulI, conv, limbs, nLimbs, range16]
  grind

theorem wsum_congr (g h : Nat → Int) : ∀ n, (∀ j < n, g j = h j) → wsum g n = wsum h n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih => intro he; simp only [wsum, ih (fun j hj => he j (by omega)), he n (by omega)]

/-! ## `fmul` -/

/-- The names `fmul pfx dst a b` needs apart: no limb of `t` is a limb of `a` or `b`, and no
limb of `dst` is a limb of `t`. -/
structure MulNames (dst a b : String) : Prop where
  ta : ∀ i < 16, ∀ j < 16, "t" ++ toString i ≠ a ++ toString j
  tb : ∀ i < 16, ∀ j < 16, "t" ++ toString i ≠ b ++ toString j
  dt : ∀ i < 16, ∀ j < 16, dst ++ toString i ≠ "t" ++ toString j

theorem fmul_correct (pfx dst a b : String) (hn : MulNames dst a b) (σ : State)
    (ha : ∀ j < 16, -2^18 < sv (σ.get (L pfx a j)) ∧ sv (σ.get (L pfx a j)) < 2^18)
    (hb : ∀ j < 16, -2^18 < sv (σ.get (L pfx b j)) ∧ sv (σ.get (L pfx b j)) < 2^18) :
    (fval (run (fmul pfx dst a b) σ) pfx dst - fval σ pfx a * fval σ pfx b) % pInt = 0 ∧
    (∀ j, 1 ≤ j → j < 16 → 0 ≤ sv ((run (fmul pfx dst a b) σ).get (L pfx dst j)) ∧
      sv ((run (fmul pfx dst a b) σ).get (L pfx dst j)) < 65536) ∧
    -38 ≤ sv ((run (fmul pfx dst a b) σ).get (L pfx dst 0)) ∧
    sv ((run (fmul pfx dst a b) σ).get (L pfx dst 0)) < 65536 + 38 := by
  -- the products
  have hprod := run_assigns (L pfx "t") (mulLimb pfx a b) σ
    (fun i hi j hj hij => L_ne pfx "t" i j hi hj hij)
    (by
      intro k _ σ' hσ'
      have hread : ∀ e ∈ prods pfx a b k ++ prods pfx a b (k + nLimbs), eval σ' e = eval σ e := by
        intro e he
        have hm : ∀ q, e ∈ prods pfx a b q → eval σ' e = eval σ e := by
          intro q hq
          obtain ⟨i, hi, j, hj, rfl, _, _⟩ := mem_prods pfx a b q e hq
          rw [eval_mul, eval_mul]
          show σ'.get (L pfx a i) * σ'.get (L pfx b j) = σ.get (L pfx a i) * σ.get (L pfx b j)
          rw [hσ' (L pfx a i) (fun j' hj' h => hn.ta j' hj' i hi ((L_eq_L ..).1 h.symm)),
            hσ' (L pfx b j) (fun j' hj' h => hn.tb j' hj' j hj ((L_eq_L ..).1 h.symm))]
        rcases List.mem_append.1 he with he | he
        · exact hm k he
        · exact hm (k + nLimbs) he
      unfold mulLimb
      split
      · rw [eval_add, eval_add, eval_mul, eval_mul,
          eval_sumE_congr σ σ' _ (fun e he => hread e (List.mem_append_left _ he)),
          eval_sumE_congr σ σ' _ (fun e he => hread e (List.mem_append_right _ he))]
        rfl
      · exact eval_sumE_congr σ σ' _ (fun e he => hread e (List.mem_append_left _ he)))
    16 (Nat.le_refl _)
  have hrun : run (fmul pfx dst a b) σ =
      run (fcopy pfx dst "t") (run (carry pfx "t" "t") (run (carry pfx "t" "t")
        (run (block (limbs.map fun k => L pfx "t" k ::= mulLimb pfx a b k)) σ))) := by
    rw [fmul, run_block_cons, run_block_cons, run_block_cons, run_block_single]
  rw [hrun]
  have hσ1 : run (block (limbs.map fun k => L pfx "t" k ::= mulLimb pfx a b k)) σ =
      run (block ((List.range 16).map fun k => L pfx "t" k ::= mulLimb pfx a b k)) σ := rfl
  rw [hσ1]
  generalize run (block ((List.range 16).map fun k => L pfx "t" k ::= mulLimb pfx a b k)) σ = σ1
    at hprod
  obtain ⟨_, ht⟩ := hprod
  -- the limbs of `t` and their value
  have hlimb : ∀ k < 16, sv (σ1.get (L pfx "t" k)) = mulI (limbsI σ pfx a) (limbsI σ pfx b) k ∧
      -2^46 < sv (σ1.get (L pfx "t" k)) ∧ sv (σ1.get (L pfx "t" k)) < 2^46 := by
    intro k hk
    rw [ht k hk]
    exact sv_mulLimb σ pfx a b k ha hb
  have hv1 : fval σ1 pfx "t" = fval σ pfx a * fval σ pfx b -
      (2 ^ 256 - 38) * wsum (fun k => conv (limbsI σ pfx a) (limbsI σ pfx b) (k + 16)) 15 := by
    unfold fval
    rw [wsum_congr _ (mulI (limbsI σ pfx a) (limbsI σ pfx b)) 16 (fun k hk => (hlimb k hk).1)]
    exact mul_identity _ _
  -- the carries
  obtain ⟨c1, c2, c3, c4⟩ := carry2_correct pfx "t" σ1
    (fun j hj => by have := hlimb j hj; omega)
  generalize run (carry pfx "t" "t") (run (carry pfx "t" "t") σ1) = σ3 at c1 c2 c3 c4
  -- the copy
  obtain ⟨_, hcopy⟩ := run_assigns (L pfx dst) (fun i => v (L pfx "t" i)) σ3
    (fun i hi j hj hij => L_ne pfx dst i j hi hj hij)
    (fun k hk σ' hσ' => hσ' (L pfx "t" k)
      (fun j hj h => hn.dt j hj k hk ((L_eq_L ..).1 h.symm)))
    16 (Nat.le_refl _)
  have hσ4 : run (fcopy pfx dst "t") σ3 =
      run (block ((List.range 16).map fun k => L pfx dst k ::= v (L pfx "t" k))) σ3 := rfl
  rw [hσ4]
  generalize run (block ((List.range 16).map fun k => L pfx dst k ::= v (L pfx "t" k))) σ3 = σ4
    at hcopy
  have hget : ∀ k < 16, σ4.get (L pfx dst k) = σ3.get (L pfx "t" k) := fun k hk => hcopy k hk
  have hv4 : fval σ4 pfx dst = fval σ3 pfx "t" := by
    unfold fval
    exact wsum_congr _ _ 16 (fun k hk => by rw [hget k hk])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv4]
    generalize wsum (fun k => conv (limbsI σ pfx a) (limbsI σ pfx b) (k + 16)) 15 = D at hv1
    generalize fval σ pfx a * fval σ pfx b = P at hv1
    simp only [pInt] at c1 ⊢
    omega
  · intro j hj1 hj; rw [hget j hj]; exact c2 j hj1 hj
  · rw [hget 0 (by omega)]; exact c3
  · rw [hget 0 (by omega)]; exact c4

/-- The value part of `fmul_correct` in terms of the specification's field multiplication. -/
theorem fmul_spec (pfx dst a b : String) (hn : MulNames dst a b) (σ : State)
    (ha : ∀ j < 16, -2^18 < sv (σ.get (L pfx a j)) ∧ sv (σ.get (L pfx a j)) < 2^18)
    (hb : ∀ j < 16, -2^18 < sv (σ.get (L pfx b j)) ∧ sv (σ.get (L pfx b j)) < 2^18) :
    (fval (run (fmul pfx dst a b) σ) pfx dst % pInt).toNat =
      KemSpec.X25519.fmul (fval σ pfx a % pInt).toNat (fval σ pfx b % pInt).toNat := by
  have h := (fmul_correct pfx dst a b hn σ ha hb).1
  generalize fval (run (fmul pfx dst a b) σ) pfx dst = R at h
  generalize fval σ pfx a = A at h
  generalize fval σ pfx b = B at h
  have hp : (0 : Int) < pInt := by decide
  have hR : R % pInt = (A * B) % pInt := by
    generalize A * B = P at h ⊢
    simp only [pInt] at h ⊢
    omega
  have hA := Int.emod_nonneg A (Int.ne_of_gt hp)
  have hB := Int.emod_nonneg B (Int.ne_of_gt hp)
  unfold KemSpec.X25519.fmul
  rw [hR]
  apply Int.ofNat_inj.1
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hp))]
  push_cast
  have hpp : ((KemSpec.X25519.p : Nat) : Int) = pInt := by decide
  rw [Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB, hpp, ← Int.mul_emod]

/-- The ladder's `DA = D · A` satisfies the name conditions (so do its other products). -/
example : MulNames "DA" "D" "A" := ⟨by decide, by decide, by decide⟩

end KemImpl.X25519.Proofs
