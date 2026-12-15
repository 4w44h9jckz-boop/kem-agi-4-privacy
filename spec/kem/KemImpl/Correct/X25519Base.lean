import KemImpl.X25519.MulProof
import KemImpl.X25519.SqProof
import KemImpl.Correct.Views
import KemImpl.X25519

/-!
# X25519 correctness, part 1: names, write sets, element predicates, field operations
-/

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

/-! ## Names

Element names and scalar names are digit-free, so limb names `pfx ++ f ++ toString i`
never collide across elements nor with scalars. -/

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

/-- Limbs of distinct digit-free elements have distinct names. -/
theorem L_ne_L {f g : String} (hf : ND f) (hg : ND g) (hfg : f ≠ g) (pfx : String) (i j : Nat) :
    L pfx f i ≠ L pfx g j := by
  intro h
  rw [L_eq_L] at h
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  exact hfg (String.toList_inj.1 (nd_append_eq hf hg (fun c hc => digit_of_toString hc)
    (fun c hc => digit_of_toString hc) h'))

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

theorem L_ne_L' {f g : String} (hf : ND f) (hg : ND g) (pfx : String) {i j : Nat} (hi : i < 16)
    (hj : j < 16) (h : f ≠ g ∨ i ≠ j) : L pfx f i ≠ L pfx g j := by
  by_cases hfg : f = g
  · subst hfg
    rcases h with h | h
    · exact absurd rfl h
    · exact L_ne pfx f i j hi hj h
  · exact L_ne_L hf hg hfg pfx i j

theorem V_ne_V {x y : String} (h : x ≠ y) (pfx : String) : V pfx x ≠ V pfx y :=
  fun e => h ((V_eq_V ..).1 e)

/-! ## Write sets -/

/-- Every variable `s` writes is a limb of an element of `W` or a scalar of `Sc`. -/
def Wr (s : Stmt) (pfx : String) (W Sc : List String) : Prop :=
  ∀ y ∈ s.wv, (∃ w ∈ W, ∃ j, y = L pfx w j) ∨ (∃ x ∈ Sc, y = V pfx x)

theorem Wr.get {s : Stmt} {pfx : String} {W Sc : List String} (h : Wr s pfx W Sc) (σ : State)
    (y : Var) (hW : ∀ w ∈ W, ∀ j, y ≠ L pfx w j) (hS : ∀ x ∈ Sc, y ≠ V pfx x) :
    (run s σ).get y = σ.get y :=
  run_get_of_not_mem s y (fun hy => by
    rcases h y hy with ⟨w, hw, j, rfl⟩ | ⟨x, hx, rfl⟩
    · exact hW w hw j rfl
    · exact hS x hx rfl) σ

/-- A limb of a digit-free element outside `W` keeps its value. -/
theorem Wr.getL {s : Stmt} {pfx : String} {W Sc : List String} (h : Wr s pfx W Sc) (σ : State)
    {g : String} (hg : ND g) (hW : ∀ w ∈ W, ND w ∧ w ≠ g) (hS : ∀ x ∈ Sc, ND x) (j : Nat) :
    (run s σ).get (L pfx g j) = σ.get (L pfx g j) :=
  h.get σ _ (fun w hw j' => L_ne_L hg (hW w hw).1 (Ne.symm (hW w hw).2) pfx j j')
    (fun x hx => L_ne_V (hS x hx) pfx g j)

/-- A digit-free scalar outside `Sc` keeps its value. -/
theorem Wr.getV {s : Stmt} {pfx : String} {W Sc : List String} (h : Wr s pfx W Sc) (σ : State)
    {x : String} (hx : ND x) (hS : x ∉ Sc) : (run s σ).get (V pfx x) = σ.get (V pfx x) :=
  h.get σ _ (fun w _ j e => L_ne_V hx pfx w j e.symm)
    (fun x' hx' e => hS (by rw [(V_eq_V ..).1 e]; exact hx'))

theorem Wr.mono {s : Stmt} {pfx : String} {W Sc W' Sc' : List String} (h : Wr s pfx W Sc)
    (hW : ∀ w ∈ W, w ∈ W') (hS : ∀ x ∈ Sc, x ∈ Sc') : Wr s pfx W' Sc' := by
  intro y hy
  rcases h y hy with ⟨w, hw, j, rfl⟩ | ⟨x, hx, rfl⟩
  · exact Or.inl ⟨w, hW w hw, j, rfl⟩
  · exact Or.inr ⟨x, hS x hx, rfl⟩

theorem Wr.blk {l : List Stmt} {pfx : String} {W Sc : List String}
    (h : ∀ s ∈ l, Wr s pfx W Sc) : Wr (block l) pfx W Sc := by
  intro y hy
  rw [Stmt.wv_block, List.mem_flatMap] at hy
  obtain ⟨s, hs, hy⟩ := hy
  exact h s hs y hy

theorem Wr.loop {i : Var} {lo hi : Exp} {b : Stmt} {pfx : String} {W Sc : List String}
    (h : Wr b pfx W Sc) (x : String) (hx : i = V pfx x) (hxS : x ∈ Sc) :
    Wr (.loop i lo hi b) pfx W Sc := by
  intro y hy
  simp only [Stmt.wv, List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact Or.inr ⟨x, hxS, hx⟩
  · exact h y hy

theorem Wr.assign (pfx x : String) (e : Exp) : Wr (V pfx x ::= e) pfx [] [x] := by
  intro y hy
  simp only [Stmt.wv, List.mem_singleton] at hy
  exact Or.inr ⟨x, List.mem_singleton_self _, hy⟩

theorem Wr.assignL (pfx f : String) (j : Nat) (e : Exp) : Wr (L pfx f j ::= e) pfx [f] [] := by
  intro y hy
  simp only [Stmt.wv, List.mem_singleton] at hy
  exact Or.inl ⟨f, List.mem_singleton_self _, j, hy⟩

theorem Wr.load (pfx x : String) (a : Arr) (e : Exp) : Wr (ld (V pfx x) a e) pfx [] [x] := by
  intro y hy
  simp only [ld, Stmt.wv, List.mem_singleton] at hy
  exact Or.inr ⟨x, List.mem_singleton_self _, hy⟩

theorem Wr.store (pfx : String) (a : Arr) (i e : Exp) : Wr (st a i e) pfx [] [] := by
  intro y hy
  simp [st, Stmt.wv] at hy

/-- Assignment blocks to the limbs of one element. -/
theorem Wr.limbsW (pfx f : String) (E : Nat → Exp) :
    Wr (block (limbs.map fun i => L pfx f i ::= E i)) pfx [f] [] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_map] at hs
  obtain ⟨i, _, rfl⟩ := hs
  exact Wr.assignL pfx f i _

theorem wr_fadd (pfx dst a b : String) : Wr (fadd pfx dst a b) pfx [dst] [] := Wr.limbsW _ _ _
theorem wr_fsub (pfx dst a b : String) : Wr (fsub pfx dst a b) pfx [dst] [] := Wr.limbsW _ _ _
theorem wr_fcopy (pfx dst a : String) : Wr (fcopy pfx dst a) pfx [dst] [] := Wr.limbsW _ _ _
theorem wr_fconst (pfx dst : String) (n : Word) : Wr (fconst pfx dst n) pfx [dst] [] := Wr.limbsW _ _ _

theorem wr_carry (pfx f : String) : Wr (carry pfx f f) pfx [f] [] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_flatMap] at hs
  obtain ⟨i, _, hs⟩ := hs
  unfold carryStep at hs
  split at hs <;>
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> exact Wr.assignL _ _ _ _

theorem wr_mulLike (pfx dst : String) (E : Nat → Exp) :
    Wr (block [block (limbs.map fun k => L pfx "t" k ::= E k), carry pfx "t" "t",
      carry pfx "t" "t", fcopy pfx dst "t"]) pfx ["t", dst] [] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact (Wr.limbsW pfx "t" E).mono (W' := ["t", dst]) (Sc' := []) (by simp) (by simp)
  · exact (wr_carry pfx "t").mono (W' := ["t", dst]) (Sc' := []) (by simp) (by simp)
  · exact (wr_carry pfx "t").mono (W' := ["t", dst]) (Sc' := []) (by simp) (by simp)
  · exact (wr_fcopy pfx dst "t").mono (W' := ["t", dst]) (Sc' := []) (by simp) (by simp)

theorem wr_fmul (pfx dst a b : String) : Wr (fmul pfx dst a b) pfx ["t", dst] [] :=
  wr_mulLike pfx dst _
theorem wr_fsq (pfx dst a : String) : Wr (fsq pfx dst a) pfx ["t", dst] [] :=
  wr_mulLike pfx dst _
theorem wr_fmulSmall (pfx dst a : String) (n : Word) :
    Wr (fmulSmall pfx dst a n) pfx ["t", dst] [] := wr_mulLike pfx dst _

theorem wr_cswap (pfx m a b : String) : Wr (cswap pfx m a b) pfx [a, b] ["c"] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_flatMap, cswapLimb, List.mem_cons, List.mem_nil_iff, or_false] at hs
  obtain ⟨i, _, hs⟩ := hs
  rcases hs with rfl | rfl | rfl
  · exact (Wr.assign pfx "c" _).mono (W' := [a, b]) (Sc' := ["c"]) (by simp) (by simp)
  · exact (Wr.assignL pfx a i _).mono (W' := [a, b]) (Sc' := ["c"]) (by simp) (by simp)
  · exact (Wr.assignL pfx b i _).mono (W' := [a, b]) (Sc' := ["c"]) (by simp) (by simp)

/-! ## Elements -/

/-- Reduced limbs, as `fmul` leaves them: limbs 1–15 in `[0, 2^16)`, limb 0 in `[-38, 2^16 + 38)`. -/
def Red (σ : State) (pfx f : String) : Prop :=
  (∀ j, 1 ≤ j → j < 16 → 0 ≤ sv (σ.get (L pfx f j)) ∧ sv (σ.get (L pfx f j)) < 65536) ∧
  -38 ≤ sv (σ.get (L pfx f 0)) ∧ sv (σ.get (L pfx f 0)) < 65536 + 38

/-- Limbs below `2^18` in magnitude, the precondition of `fmul`. -/
def Small (σ : State) (pfx f : String) : Prop :=
  ∀ j < 16, -2^18 < sv (σ.get (L pfx f j)) ∧ sv (σ.get (L pfx f j)) < 2^18

/-- The field element an element stands for, in `[0, p)`. -/
def val (σ : State) (pfx f : String) : Nat := (fval σ pfx f % pInt).toNat

/-- A reduced element with value `x`. -/
def EV (σ : State) (pfx f : String) (x : Nat) : Prop := Red σ pfx f ∧ val σ pfx f = x
/-- A small element with value `x`. -/
def ES (σ : State) (pfx f : String) (x : Nat) : Prop := Small σ pfx f ∧ val σ pfx f = x

theorem Red.small {σ : State} {pfx f : String} (h : Red σ pfx f) : Small σ pfx f := by
  intro j hj
  by_cases h0 : j = 0
  · subst h0; have := h.2; omega
  · have := h.1 j (by omega) hj; omega

theorem EV.es {σ : State} {pfx f : String} {x : Nat} (h : EV σ pfx f x) : ES σ pfx f x :=
  ⟨h.1.small, h.2⟩

theorem fval_congr (σ σ' : State) (pfx f g : String) (h : ∀ j < 16, σ'.get (L pfx g j) = σ.get (L pfx f j)) :
    fval σ' pfx g = fval σ pfx f := by
  unfold fval
  exact wsum_congr _ _ 16 (fun j hj => by rw [h j hj])

theorem EV.congr {σ σ' : State} {pfx f g : String} {x : Nat} (he : EV σ pfx f x)
    (h : ∀ j < 16, σ'.get (L pfx g j) = σ.get (L pfx f j)) : EV σ' pfx g x := by
  refine ⟨⟨fun j h1 h2 => ?_, ?_⟩, ?_⟩
  · rw [h j h2]; exact he.1.1 j h1 h2
  · rw [h 0 (by omega)]; exact he.1.2
  · unfold val; rw [fval_congr σ σ' pfx f g h]; exact he.2

theorem ES.congr {σ σ' : State} {pfx f g : String} {x : Nat} (he : ES σ pfx f x)
    (h : ∀ j < 16, σ'.get (L pfx g j) = σ.get (L pfx f j)) : ES σ' pfx g x := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [h j hj]; exact he.1 j hj
  · unfold val; rw [fval_congr σ σ' pfx f g h]; exact he.2

/-- Frames: an element whose limbs a statement does not write keeps its value and bounds. -/
theorem EV.frame {s : Stmt} {pfx : String} {W Sc : List String} {σ : State} {g : String} {x : Nat}
    (h : Wr s pfx W Sc) (hg : ND g) (hW : ∀ w ∈ W, ND w ∧ w ≠ g) (hS : ∀ c ∈ Sc, ND c)
    (he : EV σ pfx g x) : EV (run s σ) pfx g x :=
  he.congr (fun j _ => h.getL σ hg hW hS j)

theorem ES.frame {s : Stmt} {pfx : String} {W Sc : List String} {σ : State} {g : String} {x : Nat}
    (h : Wr s pfx W Sc) (hg : ND g) (hW : ∀ w ∈ W, ND w ∧ w ≠ g) (hS : ∀ c ∈ Sc, ND c)
    (he : ES σ pfx g x) : ES (run s σ) pfx g x :=
  he.congr (fun j _ => h.getL σ hg hW hS j)

/-! ## Value arithmetic -/

theorem pInt_pos : (0 : Int) < pInt := by decide

theorem p_eq : ((KemSpec.X25519.p : Nat) : Int) = pInt := by decide

theorem val_lt (σ : State) (pfx f : String) : val σ pfx f < KemSpec.X25519.p := by
  unfold val
  have h1 := Int.emod_nonneg (fval σ pfx f) (Int.ne_of_gt pInt_pos)
  have h2 := Int.emod_lt_of_pos (fval σ pfx f) pInt_pos
  have : ((fval σ pfx f % pInt).toNat : Int) < (KemSpec.X25519.p : Int) := by
    rw [Int.toNat_of_nonneg h1, p_eq]; exact h2
  omega

theorem toNat_emod (A : Int) : (((A % pInt).toNat : Nat) : Int) = A % pInt :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt pInt_pos))

/-- Values: `x ↦ (x mod p).toNat` turns integer arithmetic into the spec's. -/
theorem vmod_eq (A : Int) (n : Nat) (h : (n : Int) = A % pInt) : (A % pInt).toNat = n := by
  have := toNat_emod A; omega

theorem val_add (A B : Int) :
    ((A + B) % pInt).toNat = KemSpec.X25519.fadd (A % pInt).toNat (B % pInt).toNat := by
  apply vmod_eq
  unfold KemSpec.X25519.fadd
  push_cast
  rw [toNat_emod, toNat_emod, p_eq, ← Int.add_emod]

theorem val_sub (A B : Int) :
    ((A - B) % pInt).toNat = KemSpec.X25519.fsub (A % pInt).toNat (B % pInt).toNat := by
  unfold KemSpec.X25519.fsub
  have hA := toNat_emod A
  have hB := toNat_emod B
  have hAB := toNat_emod (A - B)
  generalize (A % pInt).toNat = x at *
  generalize (B % pInt).toNat = y at *
  generalize ((A - B) % pInt).toNat = z at *
  simp only [pInt, KemSpec.X25519.p] at *
  omega

theorem val_mul (A B : Int) :
    ((A * B) % pInt).toNat = KemSpec.X25519.fmul (A % pInt).toNat (B % pInt).toNat := by
  apply vmod_eq
  unfold KemSpec.X25519.fmul
  push_cast
  rw [toNat_emod, toNat_emod, p_eq, ← Int.mul_emod]

theorem val_of_dvd (R A : Int) (h : (R - A) % pInt = 0) : (R % pInt).toNat = (A % pInt).toNat := by
  have : R % pInt = A % pInt := by
    simp only [pInt] at h ⊢
    omega
  rw [this]

theorem sv_sub (x y : Word) (h1 : -2^63 ≤ sv x - sv y) (h2 : sv x - sv y < 2^63) :
    sv (x - y) = sv x - sv y := by
  simp only [sv, UInt64.toBitVec_sub]
  apply BitVec.toInt_sub_of_not_ssubOverflow
  simp [BitVec.ssubOverflow, sv] at *
  omega

/-! ## Linear sums -/

theorem wsum_add (g h : Nat → Int) : ∀ n, wsum (fun j => g j + h j) n = wsum g n + wsum h n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [wsum, ih, Int.add_mul]; omega

theorem wsum_sub (g h : Nat → Int) : ∀ n, wsum (fun j => g j - h j) n = wsum g n - wsum h n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [wsum, ih, Int.sub_mul]; omega

theorem wsum_smul (c : Int) (g : Nat → Int) : ∀ n, wsum (fun j => c * g j) n = c * wsum g n := by
  intro n
  induction n with
  | zero => simp [wsum]
  | succ n ih => simp only [wsum, ih, Int.mul_add, Int.mul_assoc]

/-! ## Assignment blocks -/

theorem assignsOK_of (X : Nat → Var) (E : Nat → Exp) (n : Nat)
    (hX : ∀ i < n, ∀ j < n, i ≠ j → X i ≠ X j) (hE : ∀ k < n, ∀ j < k, ∀ y ∈ (E k).vars, X j ≠ y) :
    AssignsOK X E n :=
  ⟨hX, fun k hk j hj hm => hE k hk j hj _ hm rfl⟩

/-- A limb-wise assignment block `dst_i := E i` where `E i` reads limb `i` of digit-free
elements only (and constants). -/
theorem run_limbwise (pfx dst : String) (hd : ND dst) (E : Nat → Exp) (σ : State)
    (hE : ∀ k < 16, ∀ y ∈ (E k).vars, ∃ g, ND g ∧ y = L pfx g k) :
    ∀ j < 16, (run (block (limbs.map fun i => L pfx dst i ::= E i)) σ).get (L pfx dst j) =
      eval σ (E j) := by
  have h := run_assigns (L pfx dst) E 16 (assignsOK_of _ _ _
    (fun i hi j hj hij => L_ne pfx dst i j hi hj hij)
    (fun k hk j hj y hy => by
      obtain ⟨g, hg, rfl⟩ := hE k hk y hy
      exact L_ne_L' hd hg pfx (by omega) hk (Or.inr (by omega)))) σ
  exact h.1

/-! ## `fadd`, `fsub`, `fcopy`, `fconst` -/

theorem eval_v' (σ : State) (x : Var) : eval σ (v x) = σ.get x := rfl

theorem fadd_ok {pfx dst a b : String} (hd : ND dst) (ha' : ND a) (hb' : ND b) {σ : State}
    {x y : Nat} (ha : EV σ pfx a x) (hb : EV σ pfx b y) :
    ES (run (fadd pfx dst a b) σ) pfx dst (KemSpec.X25519.fadd x y) := by
  have hr := run_limbwise pfx dst hd (fun i => v (L pfx a i) + v (L pfx b i)) σ (by
    intro k _ y hy
    simp only [v_def, Exp.vars, List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨a, ha', rfl⟩
    · exact ⟨b, hb', rfl⟩)
  have hs : ∀ j < 16, sv ((run (fadd pfx dst a b) σ).get (L pfx dst j)) =
      sv (σ.get (L pfx a j)) + sv (σ.get (L pfx b j)) := by
    intro j hj
    have e : (run (fadd pfx dst a b) σ).get (L pfx dst j) = σ.get (L pfx a j) + σ.get (L pfx b j) :=
      hr j hj
    have b1 := ha.1.small j hj
    have b2 := hb.1.small j hj
    rw [e, sv_add _ _ (by omega) (by omega)]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hs j hj]
    by_cases h0 : j = 0
    · subst h0; have := ha.1.2; have := hb.1.2; omega
    · have := ha.1.1 j (by omega) hj; have := hb.1.1 j (by omega) hj; omega
  · have hv : fval (run (fadd pfx dst a b) σ) pfx dst = fval σ pfx a + fval σ pfx b := by
      unfold fval
      rw [← wsum_add]
      exact wsum_congr _ _ 16 (fun j hj => hs j hj)
    unfold val; rw [hv, val_add]
    rw [← ha.2, ← hb.2]; rfl

theorem fsub_ok {pfx dst a b : String} (hd : ND dst) (ha' : ND a) (hb' : ND b) {σ : State}
    {x y : Nat} (ha : EV σ pfx a x) (hb : EV σ pfx b y) :
    ES (run (fsub pfx dst a b) σ) pfx dst (KemSpec.X25519.fsub x y) := by
  have hr := run_limbwise pfx dst hd (fun i => v (L pfx a i) - v (L pfx b i)) σ (by
    intro k _ y hy
    simp only [Exp.sub_def, v_def, Exp.vars, List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨a, ha', rfl⟩
    · exact ⟨b, hb', rfl⟩)
  have hs : ∀ j < 16, sv ((run (fsub pfx dst a b) σ).get (L pfx dst j)) =
      sv (σ.get (L pfx a j)) - sv (σ.get (L pfx b j)) := by
    intro j hj
    have e : (run (fsub pfx dst a b) σ).get (L pfx dst j) = σ.get (L pfx a j) - σ.get (L pfx b j) :=
      hr j hj
    have b1 := ha.1.small j hj
    have b2 := hb.1.small j hj
    rw [e, sv_sub _ _ (by omega) (by omega)]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hs j hj]
    by_cases h0 : j = 0
    · subst h0; have := ha.1.2; have := hb.1.2; omega
    · have := ha.1.1 j (by omega) hj; have := hb.1.1 j (by omega) hj; omega
  · have hv : fval (run (fsub pfx dst a b) σ) pfx dst = fval σ pfx a - fval σ pfx b := by
      unfold fval
      rw [← wsum_sub]
      exact wsum_congr _ _ 16 (fun j hj => hs j hj)
    unfold val; rw [hv, val_sub]
    rw [← ha.2, ← hb.2]; rfl

/-- Strings of digit-free names and limb indices. -/
theorem app_ne {f g : String} (hf : ND f) (hg : ND g) (hfg : f ≠ g) (i j : Nat) :
    f ++ toString i ≠ g ++ toString j :=
  fun h => L_ne_L hf hg hfg "" i j ((L_eq_L ..).2 h)

theorem sv_of_lt (w : Word) (h : w.toNat < 2 ^ 63) : sv w = w.toNat := by
  unfold sv
  rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
  rfl

theorem fcopy_get {pfx dst a : String} (hd : ND dst) (ha' : ND a) (σ : State) :
    ∀ j < 16, (run (fcopy pfx dst a) σ).get (L pfx dst j) = σ.get (L pfx a j) :=
  run_limbwise pfx dst hd (fun i => v (L pfx a i)) σ (by
    intro k _ y hy
    simp only [v_def, Exp.vars, List.mem_singleton] at hy
    exact ⟨a, ha', hy⟩)

theorem fcopy_ok {pfx dst a : String} (hd : ND dst) (ha' : ND a) {σ : State} {x : Nat}
    (ha : EV σ pfx a x) : EV (run (fcopy pfx dst a) σ) pfx dst x :=
  ha.congr (fcopy_get hd ha' σ)

theorem wsum_single (c : Int) (g : Nat → Int) (hg0 : g 0 = c) (hg : ∀ j, 1 ≤ j → g j = 0) :
    ∀ n, 1 ≤ n → wsum g n = c := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [wsum, hg0]
    · simp only [wsum, ih (by omega), hg n (by omega)]; omega

theorem fconst_ok {pfx dst : String} (hd : ND dst) (σ : State) (n : Word) (hn : n.toNat < 65536) :
    EV (run (fconst pfx dst n) σ) pfx dst n.toNat := by
  have hr := run_limbwise pfx dst hd (fun i => .const (if i = 0 then n else 0)) σ (by
    intro k _ y hy
    simp [Exp.vars] at hy)
  have hs : ∀ j < 16, sv ((run (fconst pfx dst n) σ).get (L pfx dst j)) =
      if j = 0 then (n.toNat : Int) else 0 := by
    intro j hj
    rw [show (run (fconst pfx dst n) σ).get (L pfx dst j) = if j = 0 then n else 0 from hr j hj]
    split
    · exact sv_of_lt n (by omega)
    · decide
  refine ⟨⟨fun j h1 h2 => ?_, ?_⟩, ?_⟩
  · rw [hs j h2, ite_eq_right (by omega)]; decide
  · rw [hs 0 (by omega), ite_eq_left rfl]; omega
  · unfold val fval
    rw [wsum_congr _ (fun j => if j = 0 then (n.toNat : Int) else 0) 16 (fun j hj => hs j hj)]
    rw [wsum_single (n.toNat : Int) _ (by simp) (fun j hj => by simp; omega) 16 (by omega)]
    apply vmod_eq
    rw [Int.emod_eq_of_lt (by omega) (by simp only [pInt]; omega)]

theorem mulNames_of {dst a b : String} (h : ND dst ∧ ND a ∧ ND b ∧ a ≠ "t" ∧ b ≠ "t" ∧ dst ≠ "t") :
    MulNames dst a b :=
  have hT : ND "t" := by decide
  ⟨fun i _ j _ => app_ne hT h.2.1 (Ne.symm h.2.2.2.1) i j,
   fun i _ j _ => app_ne hT h.2.2.1 (Ne.symm h.2.2.2.2.1) i j,
   fun i _ j _ => app_ne h.1 hT h.2.2.2.2.2 i j⟩

theorem sqNames_of {dst a : String} (h : ND dst ∧ ND a ∧ a ≠ "t" ∧ dst ≠ "t") : SqNames dst a :=
  have hT : ND "t" := by decide
  ⟨fun i _ j _ => app_ne hT h.2.1 (Ne.symm h.2.2.1) i j,
   fun i _ j _ => app_ne h.1 hT h.2.2.2 i j⟩

theorem fmul_ok {pfx dst a b : String} (hn : ND dst ∧ ND a ∧ ND b ∧ a ≠ "t" ∧ b ≠ "t" ∧ dst ≠ "t")
    {σ : State} {x y : Nat} (ha : ES σ pfx a x) (hb : ES σ pfx b y) :
    EV (run (fmul pfx dst a b) σ) pfx dst (KemSpec.X25519.fmul x y) := by
  obtain ⟨_, c2, c3, c4⟩ := fmul_correct pfx dst a b (mulNames_of hn) σ ha.1 hb.1
  refine ⟨⟨c2, c3, c4⟩, ?_⟩
  unfold val
  rw [fmul_spec pfx dst a b (mulNames_of hn) σ ha.1 hb.1]
  rw [← ha.2, ← hb.2]; rfl

theorem fsq_ok {pfx dst a : String} (hn : ND dst ∧ ND a ∧ a ≠ "t" ∧ dst ≠ "t")
    {σ : State} {x : Nat} (ha : ES σ pfx a x) :
    EV (run (fsq pfx dst a) σ) pfx dst (KemSpec.X25519.fmul x x) := by
  obtain ⟨c1, c2, c3, c4⟩ := fsq_correct pfx dst a (sqNames_of hn) σ ha.1
  refine ⟨⟨c2, c3, c4⟩, ?_⟩
  unfold val
  rw [val_of_dvd _ _ c1, val_mul, ← ha.2]; rfl

theorem fmulSmall_ok {pfx dst a : String} (hn : ND dst ∧ ND a ∧ a ≠ "t" ∧ dst ≠ "t")
    {σ : State} {x : Nat} (n : Word) (hn18 : n.toNat < 2 ^ 18) (ha : ES σ pfx a x) :
    EV (run (fmulSmall pfx dst a n) σ) pfx dst (KemSpec.X25519.fmul n.toNat x) := by
  have hT : ND "t" := by decide
  have hrun : run (fmulSmall pfx dst a n) σ =
      run (fcopy pfx dst "t") (run (carry pfx "t" "t") (run (carry pfx "t" "t")
        (run (block (limbs.map fun k => L pfx "t" k ::= v (L pfx a k) * .const n)) σ))) := by
    rw [fmulSmall, CT.run_block_cons, CT.run_block_cons, CT.run_block_cons, run_block_single]
  rw [hrun]
  have hr := run_limbwise pfx "t" hT (fun k => v (L pfx a k) * .const n) σ (by
    intro k _ y hy
    simp only [v_def, Exp.vars, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hy
    exact ⟨a, hn.2.1, hy⟩)
  generalize run (block (limbs.map fun k => L pfx "t" k ::= v (L pfx a k) * .const n)) σ = σ1 at hr
  have hsn : sv n = n.toNat := sv_of_lt n (by omega)
  have hl : ∀ k < 16, sv (σ1.get (L pfx "t" k)) = (n.toNat : Int) * sv (σ.get (L pfx a k)) := by
    intro k hk
    rw [show σ1.get (L pfx "t" k) = σ.get (L pfx a k) * n from hr k hk]
    rw [sv_mul18 _ _ (ha.1 k hk) (by rw [hsn]; omega), hsn, Int.mul_comm]
  have hv1 : fval σ1 pfx "t" = (n.toNat : Int) * fval σ pfx a := by
    unfold fval
    rw [← wsum_smul]
    exact wsum_congr _ _ 16 hl
  obtain ⟨c1, c2, c3, c4⟩ := carry2_correct pfx "t" σ1 (fun j hj => by
    have := hl j hj
    have := ha.1 j hj
    have h1 : (n.toNat : Int) < 2 ^ 18 := by omega
    have h2 := mul_bound (n.toNat : Int) (sv (σ.get (L pfx a j))) (by omega) (ha.1 j hj)
    omega)
  generalize run (carry pfx "t" "t") (run (carry pfx "t" "t") σ1) = σ3 at c1 c2 c3 c4
  have hc := fcopy_get (pfx := pfx) (dst := dst) (a := "t") hn.1 hT σ3
  refine ⟨⟨fun j h1 h2 => ?_, ?_, ?_⟩, ?_⟩
  · rw [hc j h2]; exact c2 j h1 h2
  · rw [hc 0 (by omega)]; exact c3
  · rw [hc 0 (by omega)]; exact c4
  · unfold val
    rw [fval_congr σ3 _ pfx "t" dst hc, val_of_dvd _ _ c1, hv1, val_mul, ← ha.2]
    congr 1
    apply vmod_eq
    rw [Int.emod_eq_of_lt (by omega) (by simp only [pInt]; omega)]

theorem cswap_ok {pfx m a b : String} (hn : CswapNames a b m) {σ : State} {x y sw : Nat}
    (hsw : sw = 0 ∨ sw = 1) (hm : σ.get (V pfx m) = 0 - sw.toUInt64)
    (ha : EV σ pfx a x) (hb : EV σ pfx b y) :
    EV (run (cswap pfx m a b) σ) pfx a (KemSpec.X25519.cswap sw x y).1 ∧
    EV (run (cswap pfx m a b) σ) pfx b (KemSpec.X25519.cswap sw x y).2 := by
  have hm' : σ.get (V pfx m) = 0 ∨ σ.get (V pfx m) = 0xFFFFFFFFFFFFFFFF := by
    rcases hsw with rfl | rfl <;> rw [hm] <;> decide
  have hc := cswap_correct pfx m a b hn σ hm'
  rcases hsw with rfl | rfl
  · have h0 : σ.get (V pfx m) = 0 := by rw [hm]; decide
    simp only [h0, ite_true] at hc
    exact ⟨ha.congr (fun j hj => (hc j hj).1), hb.congr (fun j hj => (hc j hj).2)⟩
  · have h0 : σ.get (V pfx m) ≠ 0 := by rw [hm]; decide
    simp only [h0, ite_false] at hc
    exact ⟨hb.congr (fun j hj => (hc j hj).1), ha.congr (fun j hj => (hc j hj).2)⟩

end KemImpl.Correct.X25519Proof
