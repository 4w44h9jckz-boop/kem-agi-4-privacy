import KemImpl.Correct.PolyInvNtt

/-!
# The dot-product builder computes `Σ_j f_j ×_Tq g_j`

Spec side (`dot_get_even`, `dot_get_odd`): coefficient `2i` of `dot u v` is
`(Σ_j (a₀b₀ + (a₁b₁ mod q)·γ_i)) mod q` and coefficient `2i+1` is `(Σ_j (a₀b₁ + a₁b₀)) mod q`,
where `a = u[j]`, `b = v[j]` at `2i, 2i+1`: the program's single reduction per coefficient. For
`k ≤ 4` canonical inputs these sums stay below `8q² < 2^28` (`sumN_le`), so `modqW_spec`
applies.

Program side: `run_dotS`.
-/

namespace KemImpl.Correct.PolyProof
open CT KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst gammaTable modqE csubqE qE modqW csubqW)
open KemImpl.Correct (polyOf IsCoeffs Loc.base polyOf_get)

/-! ## Algorithm 11 and (2.14), coefficient by coefficient -/

/-- `Σ_{j<n} f j`. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_mod (n : Nat) (f g : Nat → Nat) (h : ∀ j < n, f j % q = g j % q) :
    sumN n f % q = sumN n g % q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumN]
    rw [Nat.add_mod, ih (fun j hj => h j (by omega)), h n (by omega), ← Nat.add_mod]

theorem sumN_le (n B : Nat) (f : Nat → Nat) (h : ∀ j < n, f j ≤ B) : sumN n f ≤ n * B := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    simp only [sumN]
    have := ih (fun j hj => h j (by omega))
    have := h n (by omega)
    rw [Nat.succ_mul]; omega

def mulStep (f g : Poly) (s : Poly) (i : Nat) : Poly :=
  (Array.set! s (2 * i)
      (baseCaseMultiply f[2 * i]! f[2 * i + 1]! g[2 * i]! g[2 * i + 1]!
        (zetaPow (2 * bitRev7 i + 1))).fst).set! (2 * i + 1)
    (baseCaseMultiply f[2 * i]! f[2 * i + 1]! g[2 * i]! g[2 * i + 1]!
      (zetaPow (2 * bitRev7 i + 1))).snd

theorem multiplyNTTs_eq (f g : Poly) :
    multiplyNTTs f g = (List.range' 0 128).foldl (mulStep f g) (Array.replicate 256 0) := by
  simp only [multiplyNTTs, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure]
  rfl

theorem mulStep_fold (f g : Poly) : ∀ m ≤ 128,
    ((List.range' 0 m).foldl (mulStep f g) (Array.replicate 256 0)).size = 256 ∧
    ∀ i < m,
      ((List.range' 0 m).foldl (mulStep f g) (Array.replicate 256 0))[2 * i]! =
        (baseCaseMultiply f[2 * i]! f[2 * i + 1]! g[2 * i]! g[2 * i + 1]!
          (zetaPow (2 * bitRev7 i + 1))).fst ∧
      ((List.range' 0 m).foldl (mulStep f g) (Array.replicate 256 0))[2 * i + 1]! =
        (baseCaseMultiply f[2 * i]! f[2 * i + 1]! g[2 * i]! g[2 * i + 1]!
          (zetaPow (2 * bitRev7 i + 1))).snd := by
  intro m
  induction m with
  | zero => intro _; exact ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    intro hm
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul]
    generalize (List.range' 0 m).foldl (mulStep f g) (Array.replicate 256 0) = s at ih1 ih2
    unfold mulStep
    refine ⟨by rw [size_set!', size_set!', ih1], fun i hi => ?_⟩
    rw [getElem!_set!_eq _ _ _ _ (by rw [size_set!', ih1]; omega),
      getElem!_set!_eq _ _ _ _ (by rw [ih1]; omega),
      getElem!_set!_eq _ _ _ _ (by rw [size_set!', ih1]; omega),
      getElem!_set!_eq _ _ _ _ (by rw [ih1]; omega)]
    by_cases him : i = m
    · subst him; simp
    · have := ih2 i (by omega)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      exact this

/-- Coefficients `2i` and `2i+1` of `f ×_Tq g` (Algorithm 11). -/
theorem multiplyNTTs_get (f g : Poly) (i : Nat) (hi : i < 128) :
    (multiplyNTTs f g)[2 * i]! = (f[2 * i]! * g[2 * i]! +
      f[2 * i + 1]! * g[2 * i + 1]! * zetaPow (2 * bitRev7 i + 1)) % q ∧
    (multiplyNTTs f g)[2 * i + 1]! = (f[2 * i]! * g[2 * i + 1]! + f[2 * i + 1]! * g[2 * i]!) % q := by
  rw [multiplyNTTs_eq]
  obtain ⟨-, h⟩ := mulStep_fold f g 128 (Nat.le_refl _)
  exact h i hi

theorem polyZero_get (c : Nat) (hc : c < 256) : polyZero[c]! = 0 := by
  unfold polyZero; rw [getElem!_pos _ c (by simpa using hc)]; simp

/-- Coefficient `c` of `Σ_{j<n} u[j] ×_Tq v[j]`. -/
theorem dot_fold (u v : Array Poly) (c : Nat) (hc : c < 256) : ∀ n,
    ((List.range n).foldl (fun acc j => polyAdd acc (multiplyNTTs u[j]! v[j]!)) polyZero)[c]! =
      sumN n (fun j => (multiplyNTTs u[j]! v[j]!)[c]!) % q := by
  intro n
  induction n with
  | zero => simp only [List.range_zero, List.foldl_nil, sumN]; exact polyZero_get c hc
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, sumN]
    rw [polyAdd_get _ _ _ hc, ih, Nat.mod_add_mod]

theorem dot_size (u v : Array Poly) : (dot u v).size = 256 := by
  unfold dot
  cases h : u.size with
  | zero => simp [polyZero]
  | succ n =>
    rw [List.range_succ, List.foldl_append]
    simp [size_polyAdd]

/-- The even coefficients of `dot u v`, in the form the program computes them: one reduction of
`a₁b₁` and one of the sum. -/
theorem dot_get_even (u v : Array Poly) (i : Nat) (hi : i < 128) :
    (dot u v)[2 * i]! = sumN u.size (fun j =>
      u[j]![2 * i]! * v[j]![2 * i]! +
        (u[j]![2 * i + 1]! * v[j]![2 * i + 1]! % q) * zetaPow (2 * bitRev7 i + 1)) % q := by
  unfold dot
  rw [dot_fold _ _ _ (by omega)]
  apply sumN_mod
  intro j _
  rw [(multiplyNTTs_get _ _ i hi).1, Nat.mod_mod, Nat.add_mod,
    Nat.mul_mod (u[j]![2 * i + 1]! * v[j]![2 * i + 1]!), ← Nat.add_mod]
  conv => rhs; rw [Nat.add_mod, Nat.mul_mod (u[j]![2 * i + 1]! * v[j]![2 * i + 1]! % q), Nat.mod_mod,
    ← Nat.add_mod]

/-- The odd coefficients of `dot u v`, in the form the program computes them. -/
theorem dot_get_odd (u v : Array Poly) (i : Nat) (hi : i < 128) :
    (dot u v)[2 * i + 1]! = sumN u.size (fun j =>
      u[j]![2 * i]! * v[j]![2 * i + 1]! + u[j]![2 * i + 1]! * v[j]![2 * i]!) % q := by
  unfold dot
  rw [dot_fold _ _ _ (by omega)]
  apply sumN_mod
  intro j _
  rw [(multiplyNTTs_get _ _ i hi).2, Nat.mod_mod]

theorem sumN_congr (n : Nat) (f g : Nat → Nat) (h : ∀ j < n, f j = g j) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN]; rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem getElem!_ofFn_poly {k : Nat} (f : Fin k → Poly) (j : Nat) (h : j < k) :
    (Array.ofFn f)[j]! = f ⟨j, h⟩ := by
  rw [getElem!_pos (Array.ofFn f) j (by simpa using h)]; simp

theorem dot_lt (u v : Array Poly) (c : Nat) (hc : c < 256) : (dot u v)[c]! < q := by
  have : c = 2 * (c / 2) ∨ c = 2 * (c / 2) + 1 := by omega
  rcases this with e | e
  · rw [e, dot_get_even _ _ _ (by omega)]; exact Nat.mod_lt _ (by decide)
  · rw [e, dot_get_odd _ _ _ (by omega)]; exact Nat.mod_lt _ (by decide)

/-! ## The program -/

theorem w_shl1 (n : Nat) (h : 2 * n < 2 ^ 64) : n.toUInt64 <<< (1 : UInt64) = (2 * n).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, w_toNat _ (by omega), w_toNat _ h]
  show n <<< (1 % 64) % 2 ^ 64 = 2 * n
  rw [Nat.shiftLeft_eq, show (1 % 64 : Nat) = 1 from rfl, Nat.pow_one]
  omega

def dotVars (pfx : String) : List Var :=
  ["i", "j", "g", "a0", "a1", "b0", "b1", "c0", "c1", "t"].map (pfx ++ ·)

/-- The variables one step of the inner loop writes. -/
def djVars (pfx : String) : List Var := ["a0", "a1", "b0", "b1", "t", "c0", "c1"].map (pfx ++ ·)

/-- The output is in an array the builder does not read, and its offset reads no variable the
builder writes. -/
structure DotNames (pfx : String) (Γ fA gA : Arr) (h : Loc) : Prop where
  hf : h.arr ≠ fA
  hg : h.arr ≠ gA
  hΓ : h.arr ≠ Γ
  off : ∀ x ∈ h.off.vars, x ∉ dotVars pfx

def dotJ (pfx : String) (fA : Arr) (fOff : Exp → Exp) (gA : Arr) (gOff : Exp → Exp) : Stmt :=
  block [
    ld (pfx ++ "a0") fA (fOff (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1)),
    ld (pfx ++ "a1") fA (fOff (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1) + 1),
    ld (pfx ++ "b0") gA (gOff (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1)),
    ld (pfx ++ "b1") gA (gOff (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1) + 1),
    pfx ++ "t" ::= v (pfx ++ "a1") * v (pfx ++ "b1"),
    pfx ++ "t" ::= modqE (v (pfx ++ "t")),
    pfx ++ "c0" ::= v (pfx ++ "c0") + v (pfx ++ "t") * v (pfx ++ "g") +
      v (pfx ++ "a0") * v (pfx ++ "b0"),
    pfx ++ "c1" ::= v (pfx ++ "c1") + v (pfx ++ "a0") * v (pfx ++ "b1") +
      v (pfx ++ "a1") * v (pfx ++ "b0")]

def dotI (pfx : String) (Γ : Arr) (k : Nat) (fA : Arr) (fOff : Exp → Exp) (gA : Arr)
    (gOff : Exp → Exp) (h : Loc) : Stmt := block [
  ld (pfx ++ "g") Γ (v (pfx ++ "i")),
  pfx ++ "c0" ::= 0,
  pfx ++ "c1" ::= 0,
  forR (pfx ++ "j") 0 (cst k) (dotJ pfx fA fOff gA gOff),
  st h.arr (h.at (v (pfx ++ "i") <<< 1)) (modqE (v (pfx ++ "c0"))),
  st h.arr (h.at ((v (pfx ++ "i") <<< 1) + 1)) (modqE (v (pfx ++ "c1")))]

theorem dotS_eq (pfx : String) (Γ : Arr) (k : Nat) (fA : Arr) (fOff : Exp → Exp) (gA : Arr)
    (gOff : Exp → Exp) (h : Loc) :
    KemImpl.MLKEM.dotS pfx Γ k fA fOff gA gOff h =
      forR (pfx ++ "i") 0 128 (dotI pfx Γ k fA fOff gA gOff h) := rfl

theorem wv_dotJ (pfx : String) (fA : Arr) (fOff : Exp → Exp) (gA : Arr) (gOff : Exp → Exp) :
    ∀ x ∈ (dotJ pfx fA fOff gA gOff).wv, x ∈ djVars pfx := by
  intro x hx
  simp only [dotJ, Stmt.wv_block, List.flatMap_cons, List.flatMap_nil, ld, Stmt.wv,
    List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  simp only [djVars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wa_dotJ (pfx : String) (fA : Arr) (fOff : Exp → Exp) (gA : Arr) (gOff : Exp → Exp) :
    (dotJ pfx fA fOff gA gOff).wa = [] := by
  simp [dotJ, Stmt.wa_block, Stmt.wa, ld]

theorem dj_sub_dot (pfx : String) : ∀ x ∈ djVars pfx, x ∈ dotVars pfx := by
  intro x hx
  simp only [djVars, dotVars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- One step of the inner loop: the two sums grow by the pair's terms. -/
theorem run_dotJ (pfx : String) (fA : Arr) (fOff : Exp → Exp) (gA : Arr) (gOff : Exp → Exp)
    (A : Arr) (o : Nat) (σ π : State) (i jj Fj Gj γ S0 S1 : Nat) (hi : i < 128)
    (hF : Frame σ π (dotVars pfx) A o) (hfA : fA ≠ A) (hgA : gA ≠ A)
    (hiv : π.get (pfx ++ "i") = i.toUInt64) (hjv : π.get (pfx ++ "j") = jj.toUInt64)
    (hgv : π.get (pfx ++ "g") = γ.toUInt64)
    (hc0 : π.get (pfx ++ "c0") = S0.toUInt64) (hc1 : π.get (pfx ++ "c1") = S1.toUInt64)
    (hFe : ∀ τ : State, (∀ x, x ∉ dotVars pfx → τ.get x = σ.get x) →
      τ.get (pfx ++ "j") = jj.toUInt64 → eval τ (fOff (v (pfx ++ "j"))) = Fj.toUInt64)
    (hGe : ∀ τ : State, (∀ x, x ∉ dotVars pfx → τ.get x = σ.get x) →
      τ.get (pfx ++ "j") = jj.toUInt64 → eval τ (gOff (v (pfx ++ "j"))) = Gj.toUInt64)
    (hFb : Fj + 256 < 2 ^ 64) (hGb : Gj + 256 < 2 ^ 64)
    (ha1 : (σ.cell fA (Fj + 2 * i + 1)).toNat < q) (hb1 : (σ.cell gA (Gj + 2 * i + 1)).toNat < q) :
    (run (dotJ pfx fA fOff gA gOff) π).get (pfx ++ "c0") =
      (S0 + ((σ.cell fA (Fj + 2 * i)).toNat * (σ.cell gA (Gj + 2 * i)).toNat +
        ((σ.cell fA (Fj + 2 * i + 1)).toNat * (σ.cell gA (Gj + 2 * i + 1)).toNat % q) * γ)).toUInt64 ∧
    (run (dotJ pfx fA fOff gA gOff) π).get (pfx ++ "c1") =
      (S1 + ((σ.cell fA (Fj + 2 * i)).toNat * (σ.cell gA (Gj + 2 * i + 1)).toNat +
        (σ.cell fA (Fj + 2 * i + 1)).toNat * (σ.cell gA (Gj + 2 * i)).toNat)).toUInt64 := by
  have hW : ∀ x ∈ djVars pfx, x ∈ dotVars pfx := dj_sub_dot pfx
  have ni : pfx ++ "i" ∉ djVars pfx := by simp [djVars]
  have nj : pfx ++ "j" ∉ djVars pfx := by simp [djVars]
  have ng : pfx ++ "g" ∉ djVars pfx := by simp [djVars]
  have m0 : pfx ++ "a0" ∈ djVars pfx := by simp [djVars]
  have m1 : pfx ++ "a1" ∈ djVars pfx := by simp [djVars]
  have m2 : pfx ++ "b0" ∈ djVars pfx := by simp [djVars]
  have m3 : pfx ++ "b1" ∈ djVars pfx := by simp [djVars]
  have m4 : pfx ++ "t" ∈ djVars pfx := by simp [djVars]
  have m5 : pfx ++ "c0" ∈ djVars pfx := by simp [djVars]
  -- the indices, in any state that keeps `i`, `j` and the outer variables
  have hsh : ∀ τ : State, τ.get (pfx ++ "i") = i.toUInt64 →
      eval τ (v (pfx ++ "i") <<< 1) = (2 * i).toUInt64 := fun τ e => by
    show τ.get _ <<< (1 : Word) = _
    rw [e, w_shl1 _ (by omega)]
  have idx : ∀ (τ : State) (B : Arr) (off : Exp → Exp) (Bj : Nat),
      (∀ τ : State, (∀ x, x ∉ dotVars pfx → τ.get x = σ.get x) →
        τ.get (pfx ++ "j") = jj.toUInt64 → eval τ (off (v (pfx ++ "j"))) = Bj.toUInt64) →
      Bj + 256 < 2 ^ 64 → Frame σ τ (dotVars pfx) A o → Frame π τ (djVars pfx) A o →
      B ≠ A →
      τ.cell B (eval τ (off (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1))).toNat =
        σ.cell B (Bj + 2 * i) ∧
      τ.cell B (eval τ (off (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1) + 1)).toNat =
        σ.cell B (Bj + 2 * i + 1) := by
    intro τ B off Bj hB hBb F1 F2 hBA
    have e1 : eval τ (off (v (pfx ++ "j"))) = Bj.toUInt64 :=
      hB τ F1.vars (by rw [F2.vars _ nj, hjv])
    have e2 := hsh τ (by rw [F2.vars _ ni, hiv])
    have v1 : eval τ (off (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1)) = (Bj + 2 * i).toUInt64 := by
      show eval τ _ + eval τ _ = _
      rw [e1, e2, w_add]
    have v2 : eval τ (off (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1) + 1) =
        (Bj + 2 * i + 1).toUInt64 := by
      show eval τ (off (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1)) + 1 = _
      rw [v1, show (1 : Word) = (1 : Nat).toUInt64 from rfl, w_add]
    rw [v1, v2, w_toNat _ (by omega), w_toNat _ (by omega), F1.cell_ne B hBA, F1.cell_ne B hBA]
    exact ⟨rfl, rfl⟩
  -- the values
  obtain ⟨A0, hA0⟩ : ∃ x, x = σ.cell fA (Fj + 2 * i) := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ x, x = σ.cell fA (Fj + 2 * i + 1) := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ x, x = σ.cell gA (Gj + 2 * i) := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ x, x = σ.cell gA (Gj + 2 * i + 1) := ⟨_, rfl⟩
  rw [← hA0, ← hA1, ← hB0, ← hB1]
  rw [← hA1] at ha1
  rw [← hB1] at hb1
  obtain ⟨π1, h1⟩ : ∃ τ, τ = π.set (pfx ++ "a0") A0 := ⟨_, rfl⟩
  obtain ⟨π2, h2⟩ : ∃ τ, τ = π1.set (pfx ++ "a1") A1 := ⟨_, rfl⟩
  obtain ⟨π3, h3⟩ : ∃ τ, τ = π2.set (pfx ++ "b0") B0 := ⟨_, rfl⟩
  obtain ⟨π4, h4⟩ : ∃ τ, τ = π3.set (pfx ++ "b1") B1 := ⟨_, rfl⟩
  obtain ⟨π5, h5⟩ : ∃ τ, τ = π4.set (pfx ++ "t") (A1 * B1) := ⟨_, rfl⟩
  obtain ⟨π6, h6⟩ : ∃ τ, τ = π5.set (pfx ++ "t") (modqW (A1 * B1)) := ⟨_, rfl⟩
  obtain ⟨π7, h7⟩ : ∃ τ, τ = π6.set (pfx ++ "c0")
      (S0.toUInt64 + modqW (A1 * B1) * γ.toUInt64 + A0 * B0) := ⟨_, rfl⟩
  obtain ⟨π8, h8⟩ : ∃ τ, τ = π7.set (pfx ++ "c1") (S1.toUInt64 + A0 * B1 + A1 * B0) := ⟨_, rfl⟩
  have P1 : Frame π π1 (djVars pfx) A o := h1 ▸ Frame.set_var _ _ _ _ _ _ m0
  have P2 : Frame π π2 (djVars pfx) A o := h2 ▸ P1.trans (Frame.set_var _ _ _ _ _ _ m1)
  have P3 : Frame π π3 (djVars pfx) A o := h3 ▸ P2.trans (Frame.set_var _ _ _ _ _ _ m2)
  have Q0 : Frame σ π (dotVars pfx) A o := hF
  have Q1 : Frame σ π1 (dotVars pfx) A o := Q0.trans (P1.mono hW)
  have Q2 : Frame σ π2 (dotVars pfx) A o := Q0.trans (P2.mono hW)
  have Q3 : Frame σ π3 (dotVars pfx) A o := Q0.trans (P3.mono hW)
  have e1 : run (ld (pfx ++ "a0") fA (fOff (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1))) π = π1 := by
    rw [run_ld, (idx π fA fOff Fj hFe hFb Q0 (Frame.refl _ _ _ _) hfA).1, h1, hA0]
  have e2 : run (ld (pfx ++ "a1") fA (fOff (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1) + 1)) π1 =
      π2 := by
    rw [run_ld, (idx π1 fA fOff Fj hFe hFb Q1 P1 hfA).2, h2, hA1]
  have e3 : run (ld (pfx ++ "b0") gA (gOff (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1))) π2 = π3 := by
    rw [run_ld, (idx π2 gA gOff Gj hGe hGb Q2 P2 hgA).1, h3, hB0]
  have e4 : run (ld (pfx ++ "b1") gA (gOff (v (pfx ++ "j")) + (v (pfx ++ "i") <<< 1) + 1)) π3 =
      π4 := by
    rw [run_ld, (idx π3 gA gOff Gj hGe hGb Q3 P3 hgA).2, h4, hB1]
  have e5 : run (pfx ++ "t" ::= v (pfx ++ "a1") * v (pfx ++ "b1")) π4 = π5 := by
    rw [run_as, h5]
    show π4.set _ (π4.get _ * π4.get _) = _
    rw [h4, State.get_set_self, State.get_set_ne _ _ _ _ (by sne), h3,
      State.get_set_ne _ _ _ _ (by sne), h2, State.get_set_self]
  have e6 : run (pfx ++ "t" ::= modqE (v (pfx ++ "t"))) π5 = π6 := by
    rw [run_as, h6]
    show π5.set _ (modqW (π5.get _)) = _
    rw [h5, State.get_set_self]
  have g6 : ∀ x, x ∉ djVars pfx → π6.get x = π.get x := fun x hx => by
    rw [h6, State.get_set_ne _ _ _ _ (fun e => hx (by rw [← e]; exact m4)), h5,
      State.get_set_ne _ _ _ _ (fun e => hx (by rw [← e]; exact m4)), h4,
      State.get_set_ne _ _ _ _ (fun e => hx (by rw [← e]; exact m3)), h3,
      State.get_set_ne _ _ _ _ (fun e => hx (by rw [← e]; exact m2)), h2,
      State.get_set_ne _ _ _ _ (fun e => hx (by rw [← e]; exact m1)), h1,
      State.get_set_ne _ _ _ _ (fun e => hx (by rw [← e]; exact m0))]
  have ga0 : π6.get (pfx ++ "a0") = A0 := by
    rw [h6, State.get_set_ne _ _ _ _ (by sne), h5, State.get_set_ne _ _ _ _ (by sne), h4,
      State.get_set_ne _ _ _ _ (by sne), h3, State.get_set_ne _ _ _ _ (by sne), h2,
      State.get_set_ne _ _ _ _ (by sne), h1, State.get_set_self]
  have ga1 : π6.get (pfx ++ "a1") = A1 := by
    rw [h6, State.get_set_ne _ _ _ _ (by sne), h5, State.get_set_ne _ _ _ _ (by sne), h4,
      State.get_set_ne _ _ _ _ (by sne), h3, State.get_set_ne _ _ _ _ (by sne), h2,
      State.get_set_self]
  have gb0 : π6.get (pfx ++ "b0") = B0 := by
    rw [h6, State.get_set_ne _ _ _ _ (by sne), h5, State.get_set_ne _ _ _ _ (by sne), h4,
      State.get_set_ne _ _ _ _ (by sne), h3, State.get_set_self]
  have gb1 : π6.get (pfx ++ "b1") = B1 := by
    rw [h6, State.get_set_ne _ _ _ _ (by sne), h5, State.get_set_ne _ _ _ _ (by sne), h4,
      State.get_set_self]
  have gt : π6.get (pfx ++ "t") = modqW (A1 * B1) := by rw [h6, State.get_set_self]
  have gc0 : π6.get (pfx ++ "c0") = π.get (pfx ++ "c0") := by
    rw [h6, State.get_set_ne _ _ _ _ (by sne), h5, State.get_set_ne _ _ _ _ (by sne), h4,
      State.get_set_ne _ _ _ _ (by sne), h3, State.get_set_ne _ _ _ _ (by sne), h2,
      State.get_set_ne _ _ _ _ (by sne), h1, State.get_set_ne _ _ _ _ (by sne)]
  have gc1 : π6.get (pfx ++ "c1") = π.get (pfx ++ "c1") := by
    rw [h6, State.get_set_ne _ _ _ _ (by sne), h5, State.get_set_ne _ _ _ _ (by sne), h4,
      State.get_set_ne _ _ _ _ (by sne), h3, State.get_set_ne _ _ _ _ (by sne), h2,
      State.get_set_ne _ _ _ _ (by sne), h1, State.get_set_ne _ _ _ _ (by sne)]
  have e7 : run (pfx ++ "c0" ::= v (pfx ++ "c0") + v (pfx ++ "t") * v (pfx ++ "g") +
      v (pfx ++ "a0") * v (pfx ++ "b0")) π6 = π7 := by
    rw [run_as, h7]
    show π6.set _ (π6.get _ + π6.get _ * π6.get _ + π6.get _ * π6.get _) = _
    rw [gc0, gt, g6 _ ng, ga0, gb0, hc0, hgv]
  have e8 : run (pfx ++ "c1" ::= v (pfx ++ "c1") + v (pfx ++ "a0") * v (pfx ++ "b1") +
      v (pfx ++ "a1") * v (pfx ++ "b0")) π7 = π8 := by
    rw [run_as, h8]
    show π7.set _ (π7.get _ + π7.get _ * π7.get _ + π7.get _ * π7.get _) = _
    rw [h7, State.get_set_ne _ _ _ _ (by sne), State.get_set_ne _ _ _ _ (by sne),
      State.get_set_ne _ _ _ _ (by sne), State.get_set_ne _ _ _ _ (by sne),
      State.get_set_ne _ _ _ _ (by sne), gc1, ga0, gb1, ga1, gb0, hc1]
  have hrun : run (dotJ pfx fA fOff gA gOff) π = π8 := by
    rw [dotJ, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
      run_block_cons, run_block_cons, e1, e2, e3, e4, e5, e6, e7]
    exact e8
  rw [hrun]
  have ht : (modqW (A1 * B1)).toNat.toUInt64 = modqW (A1 * B1) := w_of_toNat _
  have hab := mul_lt_sq _ _ ha1 hb1
  have tN : (modqW (A1 * B1)).toNat = A1.toNat * B1.toNat % q := by
    rw [modqW_nat _ (by rw [toNat_mul_lt _ _ (by omega)]; omega), toNat_mul_lt _ _ (by omega)]
  constructor
  · rw [h8, State.get_set_ne _ _ _ _ (by sne), h7, State.get_set_self, ← ht,
      ← w_of_toNat A0, ← w_of_toNat B0, w_mul, w_mul, w_add, w_add, tN]
    congr 1
    simp only [w_of_toNat]
    omega
  · rw [h8, State.get_set_self, ← w_of_toNat A0, ← w_of_toNat A1, ← w_of_toNat B0,
      ← w_of_toNat B1, w_mul, w_mul, w_add, w_add]
    congr 1
    simp only [w_of_toNat]
    omega

/-- The two terms pair `j` adds at coefficient pair `m`, read from the input state. -/
def dt0 (σ : State) (fA gA : Arr) (F G : Nat → Nat) (γ m j : Nat) : Nat :=
  (σ.cell fA (F j + 2 * m)).toNat * (σ.cell gA (G j + 2 * m)).toNat +
    ((σ.cell fA (F j + 2 * m + 1)).toNat * (σ.cell gA (G j + 2 * m + 1)).toNat % q) * γ

def dt1 (σ : State) (fA gA : Arr) (F G : Nat → Nat) (m j : Nat) : Nat :=
  (σ.cell fA (F j + 2 * m)).toNat * (σ.cell gA (G j + 2 * m + 1)).toNat +
    (σ.cell fA (F j + 2 * m + 1)).toNat * (σ.cell gA (G j + 2 * m)).toNat

theorem coef_lt {σ : State} {A : Arr} {o : Nat} (h : IsCoeffs σ A o) (c : Nat) (hc : c < 256) :
    (σ.cell A (o + c)).toNat < q := h c hc

theorem coef_lt1 {σ : State} {A : Arr} {o : Nat} (h : IsCoeffs σ A o) (m : Nat) (hm : m < 128) :
    (σ.cell A (o + 2 * m + 1)).toNat < q := by
  have := h (2 * m + 1) (by omega); rwa [← Nat.add_assoc] at this

theorem dt0_lt (σ : State) (fA gA : Arr) (F G : Nat → Nat) (γ m j : Nat) (hm : m < 128)
    (hγ : γ < q) (hf : IsCoeffs σ fA (F j)) (hg : IsCoeffs σ gA (G j)) :
    dt0 σ fA gA F G γ m j ≤ 33554432 := by
  have h1 := mul_lt_sq _ _ (coef_lt hf (2 * m) (by omega)) (coef_lt hg (2 * m) (by omega))
  have h2 := mul_lt_sq _ _ (Nat.mod_lt ((σ.cell fA (F j + 2 * m + 1)).toNat *
    (σ.cell gA (G j + 2 * m + 1)).toNat) (by decide : q > 0)) hγ
  unfold dt0; omega

theorem dt1_lt (σ : State) (fA gA : Arr) (F G : Nat → Nat) (m j : Nat) (hm : m < 128)
    (hf : IsCoeffs σ fA (F j)) (hg : IsCoeffs σ gA (G j)) :
    dt1 σ fA gA F G m j ≤ 33554432 := by
  have h1 := mul_lt_sq _ _ (coef_lt hf (2 * m) (by omega)) (coef_lt1 hg m hm)
  have h2 := mul_lt_sq _ _ (coef_lt1 hf m hm) (coef_lt hg (2 * m) (by omega))
  unfold dt1; omega

/-- The inner loop: the two sums over the `k` pairs. -/
theorem run_dotInner (pfx : String) (fA : Arr) (fOff : Exp → Exp) (gA : Arr) (gOff : Exp → Exp)
    (A : Arr) (o : Nat) (σ ρ : State) (k m γ : Nat) (hk : k ≤ 4) (hm : m < 128) (F G : Nat → Nat)
    (hF : Frame σ ρ (dotVars pfx) A o) (hfA : fA ≠ A) (hgA : gA ≠ A)
    (hiv : ρ.get (pfx ++ "i") = m.toUInt64) (hgv : ρ.get (pfx ++ "g") = γ.toUInt64)
    (hc0 : ρ.get (pfx ++ "c0") = (0 : Nat).toUInt64) (hc1 : ρ.get (pfx ++ "c1") = (0 : Nat).toUInt64)
    (hFe : ∀ j < k, ∀ τ : State, (∀ x, x ∉ dotVars pfx → τ.get x = σ.get x) →
      τ.get (pfx ++ "j") = j.toUInt64 → (eval τ (fOff (v (pfx ++ "j")))).toNat = F j)
    (hGe : ∀ j < k, ∀ τ : State, (∀ x, x ∉ dotVars pfx → τ.get x = σ.get x) →
      τ.get (pfx ++ "j") = j.toUInt64 → (eval τ (gOff (v (pfx ++ "j")))).toNat = G j)
    (hFb : ∀ j < k, F j + 256 < 2 ^ 64) (hGb : ∀ j < k, G j + 256 < 2 ^ 64)
    (hFc : ∀ j < k, IsCoeffs σ fA (F j)) (hGc : ∀ j < k, IsCoeffs σ gA (G j)) :
    Frame σ (run (forR (pfx ++ "j") 0 (cst k) (dotJ pfx fA fOff gA gOff)) ρ) (dotVars pfx) A o ∧
    (run (forR (pfx ++ "j") 0 (cst k) (dotJ pfx fA fOff gA gOff)) ρ).arr A = ρ.arr A ∧
    (run (forR (pfx ++ "j") 0 (cst k) (dotJ pfx fA fOff gA gOff)) ρ).get (pfx ++ "i") =
      m.toUInt64 ∧
    (run (forR (pfx ++ "j") 0 (cst k) (dotJ pfx fA fOff gA gOff)) ρ).get (pfx ++ "c0") =
      (sumN k (dt0 σ fA gA F G γ m)).toUInt64 ∧
    (run (forR (pfx ++ "j") 0 (cst k) (dotJ pfx fA fOff gA gOff)) ρ).get (pfx ++ "c1") =
      (sumN k (dt1 σ fA gA F G m)).toUInt64 := by
  have ni : pfx ++ "i" ∉ (dotJ pfx fA fOff gA gOff).wv := fun h => by
    have := wv_dotJ pfx fA fOff gA gOff _ h; simp [djVars] at this
  have ng : pfx ++ "g" ∉ (dotJ pfx fA fOff gA gOff).wv := fun h => by
    have := wv_dotJ pfx fA fOff gA gOff _ h; simp [djVars] at this
  have mj : pfx ++ "j" ∈ dotVars pfx := by simp [dotVars]
  refine run_forR (pfx ++ "j") (cst k) (dotJ pfx fA fOff gA gOff) ρ k (by omega) (eval_cst _ _)
    (fun n τ => Frame σ τ (dotVars pfx) A o ∧ τ.arr A = ρ.arr A ∧
      τ.get (pfx ++ "i") = m.toUInt64 ∧ τ.get (pfx ++ "g") = γ.toUInt64 ∧
      τ.get (pfx ++ "c0") = (sumN n (dt0 σ fA gA F G γ m)).toUInt64 ∧
      τ.get (pfx ++ "c1") = (sumN n (dt1 σ fA gA F G m)).toUInt64)
    ⟨hF, rfl, hiv, hgv, hc0, hc1⟩ ?_ |> fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  intro n hn τ ⟨P1, P2, P3, P4, P5, P6⟩
  have Fπ : Frame σ (τ.set (pfx ++ "j") n.toUInt64) (dotVars pfx) A o :=
    P1.trans (Frame.set_var _ _ _ _ _ _ mj)
  obtain ⟨r0, r1⟩ := run_dotJ pfx fA fOff gA gOff A o σ (τ.set (pfx ++ "j") n.toUInt64) m n (F n)
    (G n) γ (sumN n (dt0 σ fA gA F G γ m)) (sumN n (dt1 σ fA gA F G m)) hm Fπ hfA hgA
    (by rw [State.get_set_ne _ _ _ _ (by sne)]; exact P3) (State.get_set_self _ _ _)
    (by rw [State.get_set_ne _ _ _ _ (by sne)]; exact P4)
    (by rw [State.get_set_ne _ _ _ _ (by sne)]; exact P5)
    (by rw [State.get_set_ne _ _ _ _ (by sne)]; exact P6)
    (fun τ' h1 h2 => by rw [← hFe n hn τ' h1 h2, w_of_toNat])
    (fun τ' h1 h2 => by rw [← hGe n hn τ' h1 h2, w_of_toNat])
    (hFb n hn) (hGb n hn) (coef_lt1 (hFc n hn) m hm) (coef_lt1 (hGc n hn) m hm)
  refine ⟨Fπ.trans (Frame.of_run _ _ _ _ _ (fun x hx => dj_sub_dot pfx x (wv_dotJ _ _ _ _ _ x hx))
    (wa_dotJ _ _ _ _ _)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [run_arr_of_not_mem _ _ (by rw [wa_dotJ]; exact List.not_mem_nil)]; exact P2
  · rw [run_get_of_not_mem _ _ ni, State.get_set_ne _ _ _ _ (by sne)]; exact P3
  · rw [run_get_of_not_mem _ _ ng, State.get_set_ne _ _ _ _ (by sne)]; exact P4
  · rw [r0]; rfl
  · rw [r1]; rfl

theorem sum_lt (σ : State) (fA gA : Arr) (F G : Nat → Nat) (k m : Nat) (hk : k ≤ 4) (hm : m < 128)
    (hFc : ∀ j < k, IsCoeffs σ fA (F j)) (hGc : ∀ j < k, IsCoeffs σ gA (G j)) :
    sumN k (dt0 σ fA gA F G (zetaPow (2 * bitRev7 m + 1)) m) < 2 ^ 28 ∧
    sumN k (dt1 σ fA gA F G m) < 2 ^ 28 := by
  have h0 := sumN_le k 33554432 (dt0 σ fA gA F G (zetaPow (2 * bitRev7 m + 1)) m) (fun j hj =>
    dt0_lt σ fA gA F G _ m j hm (zetaPow_lt _) (hFc j hj) (hGc j hj))
  have h1 := sumN_le k 33554432 (dt1 σ fA gA F G m) (fun j hj => dt1_lt σ fA gA F G m j hm (hFc j hj) (hGc j hj))
  omega

/-- One coefficient pair: the two output cells hold the reduced sums. -/
theorem run_dotI (pfx : String) (Γ : Arr) (k : Nat) (hk : k ≤ 4) (fA : Arr) (fOff : Exp → Exp)
    (gA : Arr) (gOff : Exp → Exp) (h : Loc) (hn : DotNames pfx Γ fA gA h) (σ τ : State) (m : Nat)
    (hm : m < 128) (F G : Nat → Nat)
    (hFe : ∀ j < k, ∀ τ : State, (∀ x, x ∉ dotVars pfx → τ.get x = σ.get x) →
      τ.get (pfx ++ "j") = j.toUInt64 → (eval τ (fOff (v (pfx ++ "j")))).toNat = F j)
    (hGe : ∀ j < k, ∀ τ : State, (∀ x, x ∉ dotVars pfx → τ.get x = σ.get x) →
      τ.get (pfx ++ "j") = j.toUInt64 → (eval τ (gOff (v (pfx ++ "j")))).toNat = G j)
    (hFb : ∀ j < k, F j + 256 < 2 ^ 64) (hGb : ∀ j < k, G j + 256 < 2 ^ 64)
    (hFc : ∀ j < k, IsCoeffs σ fA (F j)) (hGc : ∀ j < k, IsCoeffs σ gA (G j))
    (hΓ : GammaIn σ Γ) (ho : Loc.base σ h + 256 < 2 ^ 64)
    (hT : Frame σ τ (dotVars pfx) h.arr (Loc.base σ h)) (hiv : τ.get (pfx ++ "i") = m.toUInt64) :
    Frame σ (run (dotI pfx Γ k fA fOff gA gOff h) τ) (dotVars pfx) h.arr (Loc.base σ h) ∧
    (∀ j, j ≠ Loc.base σ h + 2 * m → j ≠ Loc.base σ h + 2 * m + 1 →
      (run (dotI pfx Γ k fA fOff gA gOff h) τ).cell h.arr j = τ.cell h.arr j) ∧
    ((run (dotI pfx Γ k fA fOff gA gOff h) τ).cell h.arr (Loc.base σ h + 2 * m)).toNat =
      sumN k (dt0 σ fA gA F G (zetaPow (2 * bitRev7 m + 1)) m) % q ∧
    ((run (dotI pfx Γ k fA fOff gA gOff h) τ).cell h.arr (Loc.base σ h + 2 * m + 1)).toNat =
      sumN k (dt1 σ fA gA F G m) % q := by
  have hfA : fA ≠ h.arr := fun e => hn.hf e.symm
  have hgA : gA ≠ h.arr := fun e => hn.hg e.symm
  have hΓA : Γ ≠ h.arr := fun e => hn.hΓ e.symm
  have mg : pfx ++ "g" ∈ dotVars pfx := by simp [dotVars]
  have m0 : pfx ++ "c0" ∈ dotVars pfx := by simp [dotVars]
  have m1 : pfx ++ "c1" ∈ dotVars pfx := by simp [dotVars]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = zetaPow (2 * bitRev7 m + 1) := ⟨_, rfl⟩
  rw [← hγ]
  have vG : τ.cell Γ (eval τ (v (pfx ++ "i"))).toNat = γ.toUInt64 := by
    show τ.cell Γ (τ.get _).toNat = _
    rw [hiv, w_toNat _ (by omega), hT.cell_ne Γ hΓA, hΓ.get m hm, hγ]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : State, ρ = ((τ.set (pfx ++ "g") γ.toUInt64).set (pfx ++ "c0")
      (0 : Nat).toUInt64).set (pfx ++ "c1") (0 : Nat).toUInt64 := ⟨_, rfl⟩
  have e3 : run (pfx ++ "c1" ::= 0) (run (pfx ++ "c0" ::= 0)
      (run (ld (pfx ++ "g") Γ (v (pfx ++ "i"))) τ)) = ρ := by
    rw [run_ld, vG, hρ]; rfl
  have Fρ : Frame σ ρ (dotVars pfx) h.arr (Loc.base σ h) := by
    rw [hρ]
    exact ((hT.trans (Frame.set_var _ _ _ _ _ _ mg)).trans (Frame.set_var _ _ _ _ _ _ m0)).trans
      (Frame.set_var _ _ _ _ _ _ m1)
  obtain ⟨I1, I2, I3, I4, I5⟩ := run_dotInner pfx fA fOff gA gOff h.arr (Loc.base σ h) σ ρ k m γ
    hk hm F G Fρ hfA hgA
    (by rw [hρ, State.get_set_ne _ _ _ _ (by sne), State.get_set_ne _ _ _ _ (by sne),
      State.get_set_ne _ _ _ _ (by sne)]; exact hiv)
    (by rw [hρ, State.get_set_ne _ _ _ _ (by sne), State.get_set_ne _ _ _ _ (by sne),
      State.get_set_self])
    (by rw [hρ, State.get_set_ne _ _ _ _ (by sne), State.get_set_self])
    (by rw [hρ, State.get_set_self])
    hFe hGe hFb hGb hFc hGc
  have hrun : run (dotI pfx Γ k fA fOff gA gOff h) τ =
      run (st h.arr (h.at ((v (pfx ++ "i") <<< 1) + 1)) (modqE (v (pfx ++ "c1"))))
        (run (st h.arr (h.at (v (pfx ++ "i") <<< 1)) (modqE (v (pfx ++ "c0"))))
          (run (forR (pfx ++ "j") 0 (cst k) (dotJ pfx fA fOff gA gOff)) ρ)) := by
    rw [dotI, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons, e3]
    rfl
  rw [hrun]
  generalize run (forR (pfx ++ "j") 0 (cst k) (dotJ pfx fA fOff gA gOff)) ρ = π at I1 I2 I3 I4 I5
  obtain ⟨S0b, S1b⟩ := sum_lt σ fA gA F G k m hk hm hFc hGc
  rw [← hγ] at S0b
  have ix0 : eval π (h.at (v (pfx ++ "i") <<< 1)) = (Loc.base σ h + 2 * m).toUInt64 :=
    eval_at_frame I1 h hn.off _ (2 * m) (by
      show π.get _ <<< (1 : Word) = _
      rw [I3, w_shl1 _ (by omega)])
  have vl0 : eval π (modqE (v (pfx ++ "c0"))) =
      (sumN k (dt0 σ fA gA F G γ m) % q).toUInt64 := by
    show modqW (π.get _) = _
    rw [I4, ← w_of_toNat (modqW _), modqW_nat _ (by rw [w_toNat _ (by omega)]; exact S0b),
      w_toNat _ (by omega)]
  rw [run_st h.arr (h.at (v (pfx ++ "i") <<< 1)) (modqE (v (pfx ++ "c0"))) π, ix0, vl0]
  generalize hπ' : π.store h.arr (Loc.base σ h + 2 * m).toUInt64
    (sumN k (dt0 σ fA gA F G γ m) % q).toUInt64 = π'
  have J1 : Frame σ π' (dotVars pfx) h.arr (Loc.base σ h) := by
    rw [← hπ']; exact I1.trans (Frame.store_in _ _ _ _ _ _ (by rw [w_toNat _ (by omega)]; omega))
  have ix1 : eval π' (h.at ((v (pfx ++ "i") <<< 1) + 1)) =
      (Loc.base σ h + (2 * m + 1)).toUInt64 :=
    eval_at_frame J1 h hn.off _ (2 * m + 1) (by
      show π'.get _ <<< (1 : Word) + 1 = _
      rw [← hπ', show (π.store h.arr (Loc.base σ h + 2 * m).toUInt64
        (sumN k (dt0 σ fA gA F G γ m) % q).toUInt64).get (pfx ++ "i") = π.get (pfx ++ "i")
        from rfl, I3, w_shl1 _ (by omega), show (1 : Word) = (1 : Nat).toUInt64 from rfl, w_add])
  have vl1 : eval π' (modqE (v (pfx ++ "c1"))) = (sumN k (dt1 σ fA gA F G m) % q).toUInt64 := by
    show modqW (π'.get _) = _
    rw [← hπ', show (π.store h.arr (Loc.base σ h + 2 * m).toUInt64
        (sumN k (dt0 σ fA gA F G γ m) % q).toUInt64).get (pfx ++ "c1") = π.get (pfx ++ "c1")
        from rfl, I5, ← w_of_toNat (modqW _),
      modqW_nat _ (by rw [w_toNat _ (by omega)]; exact S1b), w_toNat _ (by omega)]
  rw [run_st, ix1, vl1, ← Nat.add_assoc]
  have q0 : sumN k (dt0 σ fA gA F G γ m) % q < q := Nat.mod_lt _ (by decide)
  have q1 : sumN k (dt1 σ fA gA F G m) % q < q := Nat.mod_lt _ (by decide)
  have qq : q < 2 ^ 64 := by decide
  refine ⟨J1.trans (Frame.store_in _ _ _ _ _ _ (by rw [w_toNat _ (by omega)]; omega)), ?_, ?_, ?_⟩
  · intro j hj0 hj1
    rw [State.cell_store_self, ite_eq_right (by rw [w_toNat _ (by omega)]; exact hj1), ← hπ',
      State.cell_store_self, ite_eq_right (by rw [w_toNat _ (by omega)]; exact hj0)]
    unfold State.cell; rw [I2, hρ]; rfl
  · rw [State.cell_store_self, ite_eq_right (by rw [w_toNat _ (by omega)]; omega), ← hπ',
      State.cell_store_self, ite_eq_left (by rw [w_toNat _ (by omega)]), w_toNat _ (by omega)]
  · rw [State.cell_store_self, ite_eq_left (by rw [w_toNat _ (by omega)]), w_toNat _ (by omega)]

theorem dot_even_eq (σ : State) (fA gA : Arr) (F G : Nat → Nat) (k m : Nat) (hm : m < 128) :
    (dot (Array.ofFn (n := k) fun j => polyOf σ fA (F j.val))
      (Array.ofFn (n := k) fun j => polyOf σ gA (G j.val)))[2 * m]! =
      sumN k (dt0 σ fA gA F G (zetaPow (2 * bitRev7 m + 1)) m) % q := by
  rw [dot_get_even _ _ m hm, Array.size_ofFn]
  congr 1
  apply sumN_congr
  intro j hj
  simp only [getElem!_ofFn_poly _ j hj]
  rw [polyOf_get _ _ _ _ (by omega), polyOf_get _ _ _ _ (by omega),
    polyOf_get _ _ _ _ (by omega), polyOf_get _ _ _ _ (by omega)]
  simp only [dt0, Nat.add_assoc]

theorem dot_odd_eq (σ : State) (fA gA : Arr) (F G : Nat → Nat) (k m : Nat) (hm : m < 128) :
    (dot (Array.ofFn (n := k) fun j => polyOf σ fA (F j.val))
      (Array.ofFn (n := k) fun j => polyOf σ gA (G j.val)))[2 * m + 1]! =
      sumN k (dt1 σ fA gA F G m) % q := by
  rw [dot_get_odd _ _ m hm, Array.size_ofFn]
  congr 1
  apply sumN_congr
  intro j hj
  simp only [getElem!_ofFn_poly _ j hj]
  rw [polyOf_get _ _ _ _ (by omega), polyOf_get _ _ _ _ (by omega),
    polyOf_get _ _ _ _ (by omega), polyOf_get _ _ _ _ (by omega)]
  simp only [dt1, Nat.add_assoc]

/-- **`dotS`**: the output polynomial is `dot` of the `k` input pairs. `F j` / `G j` are the
offsets the two input offset expressions give for pair `j`, in any state that agrees with the
starting state outside the builder's variables and has the counter `pfx ++ "j"` at `j`. -/
theorem run_dotS (pfx : String) (Γ : Arr) (k : Nat) (hk : k ≤ 4) (fA : Arr) (fOff : Exp → Exp)
    (gA : Arr) (gOff : Exp → Exp) (h : Loc) (hn : DotNames pfx Γ fA gA h) (σ : State)
    (F G : Nat → Nat)
    (hF : ∀ j < k, ∀ τ : State, (∀ x, x ∉ dotVars pfx → τ.get x = σ.get x) →
      τ.get (pfx ++ "j") = j.toUInt64 → (eval τ (fOff (v (pfx ++ "j")))).toNat = F j)
    (hG : ∀ j < k, ∀ τ : State, (∀ x, x ∉ dotVars pfx → τ.get x = σ.get x) →
      τ.get (pfx ++ "j") = j.toUInt64 → (eval τ (gOff (v (pfx ++ "j")))).toNat = G j)
    (hFb : ∀ j < k, F j + 256 < 2 ^ 64) (hGb : ∀ j < k, G j + 256 < 2 ^ 64)
    (hFc : ∀ j < k, IsCoeffs σ fA (F j)) (hGc : ∀ j < k, IsCoeffs σ gA (G j))
    (hΓ : GammaIn σ Γ) (ho : Loc.base σ h + 256 < 2 ^ 64) :
    polyOf (run (KemImpl.MLKEM.dotS pfx Γ k fA fOff gA gOff h) σ) h.arr (Loc.base σ h) =
      dot (Array.ofFn (n := k) fun j => polyOf σ fA (F j.val))
        (Array.ofFn (n := k) fun j => polyOf σ gA (G j.val)) ∧
    IsCoeffs (run (KemImpl.MLKEM.dotS pfx Γ k fA fOff gA gOff h) σ) h.arr (Loc.base σ h) ∧
    Frame σ (run (KemImpl.MLKEM.dotS pfx Γ k fA fOff gA gOff h) σ) (dotVars pfx) h.arr
      (Loc.base σ h) := by
  have mi : pfx ++ "i" ∈ dotVars pfx := by simp [dotVars]
  obtain ⟨D, hD⟩ : ∃ D, D = dot (Array.ofFn (n := k) fun j => polyOf σ fA (F j.val))
      (Array.ofFn (n := k) fun j => polyOf σ gA (G j.val)) := ⟨_, rfl⟩
  rw [← hD, dotS_eq]
  have key := run_forR (pfx ++ "i") 128 (dotI pfx Γ k fA fOff gA gOff h) σ 128 (by decide) rfl
    (fun m τ => Frame σ τ (dotVars pfx) h.arr (Loc.base σ h) ∧
      ∀ c < 2 * m, (τ.cell h.arr (Loc.base σ h + c)).toNat = D[c]!)
    ⟨Frame.refl _ _ _ _, fun c hc => absurd hc (by omega)⟩
    (by
      intro m hm τ ⟨P1, P2⟩
      obtain ⟨R1, R2, R3, R4⟩ := run_dotI pfx Γ k hk fA fOff gA gOff h hn σ
        (τ.set (pfx ++ "i") m.toUInt64) m hm F G hF hG hFb hGb hFc hGc hΓ ho
        (P1.trans (Frame.set_var _ _ _ _ _ _ mi)) (State.get_set_self _ _ _)
      refine ⟨R1, fun c hc => ?_⟩
      by_cases c0 : c = 2 * m
      · rw [c0, R3, hD, dot_even_eq _ _ _ _ _ _ _ hm]
      by_cases c1 : c = 2 * m + 1
      · rw [c1, ← Nat.add_assoc, R4, hD, dot_odd_eq _ _ _ _ _ _ _ hm]
      rw [R2 _ (by omega) (by omega)]
      exact P2 c (by omega))
  obtain ⟨K1, K2⟩ := key
  have hpoly : polyOf (run (forR (pfx ++ "i") 0 128 (dotI pfx Γ k fA fOff gA gOff h)) σ) h.arr
      (Loc.base σ h) = D := by
    apply poly_ext _ _ (size_polyOf _ _ _) (by rw [hD, dot_size])
    intro c hc
    rw [polyOf_get _ _ _ _ hc]
    exact K2 c (by omega)
  refine ⟨hpoly, IsCoeffs_of_polyOf hpoly (fun c hc => by rw [hD]; exact dot_lt _ _ c hc), K1⟩

end KemImpl.Correct.PolyProof
