import KemImpl.X25519.SqProof
import KemImpl.Correct.Views
import KemImpl.X25519

/-!
# X25519 correctness, part 1: write sets, element predicates, field operations
-/

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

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

/-- Assignment blocks to limbs of one element. -/
theorem Wr.mapL (pfx f : String) (l : List Nat) (E : Nat → Exp) :
    Wr (block (l.map fun i => L pfx f i ::= E i)) pfx [f] [] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_map] at hs
  obtain ⟨i, _, rfl⟩ := hs
  exact Wr.assignL pfx f i _

theorem Wr.limbsW (pfx f : String) (E : Nat → Exp) :
    Wr (block (limbs.map fun i => L pfx f i ::= E i)) pfx [f] [] := Wr.mapL pfx f limbs E

theorem wr_fadd (pfx dst a b : String) : Wr (fadd pfx dst a b) pfx [dst] [] := Wr.limbsW _ _ _
theorem wr_fsub (pfx dst a b : String) : Wr (fsub pfx dst a b) pfx [dst] [] := Wr.limbsW _ _ _
theorem wr_fcopy (pfx dst a : String) : Wr (fcopy pfx dst a) pfx [dst] [] := Wr.limbsW _ _ _
theorem wr_fconst (pfx dst : String) (n : Word) : Wr (fconst pfx dst n) pfx [dst] [] := Wr.limbsW _ _ _

theorem wr_carryChain (pfx f : String) : Wr (carryChain pfx f) pfx [f] [] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_flatMap, carryStep, List.mem_cons, List.mem_nil_iff, or_false] at hs
  obtain ⟨i, _, hs⟩ := hs
  rcases hs with rfl | rfl <;> exact Wr.assignL _ _ _ _

theorem wr_carry (pfx f : String) : Wr (carry pfx f) pfx [f] [] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl
  · exact wr_carryChain pfx f
  · apply Wr.blk
    intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> exact Wr.assignL _ _ _ _

theorem wr_prodCarry (pfx : String) (P : Nat → List (Exp × Exp)) :
    Wr (prodCarry pfx P) pfx ["t"] [] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl
  · exact Wr.limbsW _ _ _
  · exact wr_carry _ _

/-- The temporaries of the products and the destination. -/
abbrev mulW (dst : String) : List String := ["t", "u", "w", "z", "y", dst]

theorem wr_fmul (pfx dst a b : String) : Wr (fmul pfx dst a b) pfx (mulW dst) [] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · apply Wr.blk
    intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact (Wr.mapL pfx "u" _ _).mono (by simp) (by simp)
    · exact (Wr.mapL pfx "w" _ _).mono (by simp) (by simp)
    · exact (Wr.mapL pfx "z" _ _).mono (by simp) (by simp)
  · exact (wr_prodCarry pfx _).mono (by simp) (by simp)
  · exact (wr_fcopy pfx dst "t").mono (by simp) (by simp)

theorem wr_fsq (pfx dst a : String) : Wr (fsq pfx dst a) pfx (mulW dst) [] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · apply Wr.blk
    intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact (Wr.mapL pfx "u" _ _).mono (by simp) (by simp)
    · exact (Wr.mapL pfx "y" _ _).mono (by simp) (by simp)
    · exact (Wr.mapL pfx "w" _ _).mono (by simp) (by simp)
    · exact (Wr.mapL pfx "z" _ _).mono (by simp) (by simp)
  · exact (wr_prodCarry pfx _).mono (by simp) (by simp)
  · exact (wr_fcopy pfx dst "t").mono (by simp) (by simp)

theorem wr_fmulSmall (pfx dst a : String) (n : Word) :
    Wr (fmulSmall pfx dst a n) pfx (mulW dst) [] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact (Wr.mapL pfx "u" _ _).mono (by simp) (by simp)
  · exact (wr_prodCarry pfx _).mono (by simp) (by simp)
  · exact (wr_fcopy pfx dst "t").mono (by simp) (by simp)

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

/-- Reduced limbs, as `fmul` leaves them: limbs 1–4 below `2^51`, limb 0 below `2^51 + 2^17`. -/
def Red (σ : State) (pfx f : String) : Prop :=
  (∀ j, 1 ≤ j → j < 5 → lv σ pfx f j < 2 ^ 51) ∧ lv σ pfx f 0 < 2 ^ 51 + 2 ^ 17

/-- Limbs below `2^53`, the precondition of `fmul`. -/
def Small (σ : State) (pfx f : String) : Prop := ∀ j < 5, lv σ pfx f j < 2 ^ 53

/-- The field element an element stands for, in `[0, p)`. -/
def val (σ : State) (pfx f : String) : Nat := fval σ pfx f % KemSpec.X25519.p

/-- A reduced element with value `x`. -/
def EV (σ : State) (pfx f : String) (x : Nat) : Prop := Red σ pfx f ∧ val σ pfx f = x
/-- A small element with value `x`. -/
def ES (σ : State) (pfx f : String) (x : Nat) : Prop := Small σ pfx f ∧ val σ pfx f = x

theorem Red.lt {σ : State} {pfx f : String} (h : Red σ pfx f) : ∀ j < 5, lv σ pfx f j < 2 ^ 51 + 2 ^ 17 := by
  intro j hj
  by_cases h0 : j = 0
  · subst h0; exact h.2
  · have := h.1 j (by omega) hj; omega

theorem Red.small {σ : State} {pfx f : String} (h : Red σ pfx f) : Small σ pfx f := by
  intro j hj; have := h.lt j hj; omega

theorem EV.es {σ : State} {pfx f : String} {x : Nat} (h : EV σ pfx f x) : ES σ pfx f x :=
  ⟨h.1.small, h.2⟩

theorem EV.congr {σ σ' : State} {pfx f g : String} {x : Nat} (he : EV σ pfx f x)
    (h : ∀ j < 5, σ'.get (L pfx g j) = σ.get (L pfx f j)) : EV σ' pfx g x := by
  refine ⟨⟨fun j h1 h2 => ?_, ?_⟩, ?_⟩
  · unfold lv; rw [h j h2]; exact he.1.1 j h1 h2
  · unfold lv; rw [h 0 (by omega)]; exact he.1.2
  · unfold val; rw [fval_congr σ σ' pfx f g h]; exact he.2

theorem ES.congr {σ σ' : State} {pfx f g : String} {x : Nat} (he : ES σ pfx f x)
    (h : ∀ j < 5, σ'.get (L pfx g j) = σ.get (L pfx f j)) : ES σ' pfx g x := by
  refine ⟨fun j hj => ?_, ?_⟩
  · unfold lv; rw [h j hj]; exact he.1 j hj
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

theorem val_lt (σ : State) (pfx f : String) : val σ pfx f < KemSpec.X25519.p :=
  Nat.mod_lt _ (by decide)

/-! ## Limb-wise blocks -/

/-- A limb-wise assignment block `dst_i := E i` where `E i` reads limb `i` of digit-free
elements only (and constants). -/
theorem run_limbwise (pfx dst : String) (hd : ND dst) (E : Nat → Exp) (σ : State)
    (hE : ∀ k < 5, ∀ y ∈ (E k).vars, ∃ g, ND g ∧ y = L pfx g k) :
    ∀ j < 5, (run (block (limbs.map fun i => L pfx dst i ::= E i)) σ).get (L pfx dst j) =
      eval σ (E j) := by
  rw [limbs_assigns]
  refine (run_assigns (L pfx dst) E 5 ⟨fun i _ j _ hij e => hij ((L_inj ..).1 e),
    fun k hk j hj hm => ?_⟩ σ).1
  obtain ⟨g, hg, e⟩ := hE k hk _ hm
  exact L_ne hd hg pfx (by by_cases h : dst = g; exact Or.inr (by omega); exact Or.inl h) e

/-! ## `fadd`, `fsub`, `fcopy`, `fconst` -/

theorem fadd_ok {pfx dst a b : String} (hd : ND dst) (ha' : ND a) (hb' : ND b) {σ : State}
    {x y : Nat} (ha : EV σ pfx a x) (hb : EV σ pfx b y) :
    ES (run (fadd pfx dst a b) σ) pfx dst (KemSpec.X25519.fadd x y) := by
  have hr := run_limbwise pfx dst hd (fun i => v (L pfx a i) + v (L pfx b i)) σ (by
    intro k _ y hy
    simp only [v_def, Exp.vars, List.mem_append, List.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨a, ha', rfl⟩
    · exact ⟨b, hb', rfl⟩)
  have hs : ∀ j < 5, lv (run (fadd pfx dst a b) σ) pfx dst j = lv σ pfx a j + lv σ pfx b j := by
    intro j hj
    have b1 := ha.1.lt j hj
    have b2 := hb.1.lt j hj
    unfold lv at *
    rw [show (run (fadd pfx dst a b) σ).get (L pfx dst j) = σ.get (L pfx a j) + σ.get (L pfx b j)
      from hr j hj, toNat_add_of_lt _ _ (by omega)]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hs j hj]; have := ha.1.lt j hj; have := hb.1.lt j hj; omega
  · unfold val fval
    rw [hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs 3 (by omega), hs 4 (by omega),
      ← ha.2, ← hb.2]
    unfold val fval KemSpec.X25519.fadd
    rw [p_eq]
    omega

/-- `twoP i` as a number. -/
theorem toNat_twoP (i : Nat) : (twoP i).toNat = if i = 0 then 2 ^ 52 - 38 else 2 ^ 52 - 2 := by
  unfold twoP; split <;> rfl

theorem fsub_ok {pfx dst a b : String} (hd : ND dst) (ha' : ND a) (hb' : ND b) {σ : State}
    {x y : Nat} (ha : EV σ pfx a x) (hb : EV σ pfx b y) :
    ES (run (fsub pfx dst a b) σ) pfx dst (KemSpec.X25519.fsub x y) := by
  have hr := run_limbwise pfx dst hd (fun i => v (L pfx a i) + .const (twoP i) - v (L pfx b i)) σ
    (by
      intro k _ y hy
      simp only [v_def, Exp.add_def, Exp.sub_def, Exp.vars, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨a, ha', rfl⟩
      · exact ⟨b, hb', rfl⟩)
  have hs : ∀ j < 5, lv (run (fsub pfx dst a b) σ) pfx dst j =
      lv σ pfx a j + (if j = 0 then 2 ^ 52 - 38 else 2 ^ 52 - 2) - lv σ pfx b j := by
    intro j hj
    have b1 := ha.1.lt j hj
    have b2 := hb.1.lt j hj
    have e := toNat_twoP j
    unfold lv at *
    rw [show (run (fsub pfx dst a b) σ).get (L pfx dst j) =
      σ.get (L pfx a j) + twoP j - σ.get (L pfx b j) from hr j hj]
    have e1 : (σ.get (L pfx a j) + twoP j).toNat = (σ.get (L pfx a j)).toNat + (twoP j).toNat :=
      toNat_add_of_lt _ _ (by rw [e]; split <;> omega)
    rw [toNat_sub_of_le' _ _ (by rw [e1, e]; split <;> omega), e1, e]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hs j hj]; have := ha.1.lt j hj; have := hb.1.lt j hj; split <;> omega
  · have b0 := hb.1.2; have b1 := hb.1.1 1 (by omega) (by omega)
    have b2 := hb.1.1 2 (by omega) (by omega); have b3 := hb.1.1 3 (by omega) (by omega)
    have b4 := hb.1.1 4 (by omega) (by omega)
    unfold val fval
    rw [hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs 3 (by omega), hs 4 (by omega),
      ← ha.2, ← hb.2]
    simp only [ite_true, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, ite_false]
    unfold val fval KemSpec.X25519.fsub
    rw [p_eq]
    omega

theorem fcopy_ok {pfx dst a : String} (hd : ND dst) (ha' : ND a) {σ : State} {x : Nat}
    (ha : EV σ pfx a x) : EV (run (fcopy pfx dst a) σ) pfx dst x :=
  ha.congr (fcopy_get pfx dst a hd ha' σ)

theorem fconst_ok {pfx dst : String} (hd : ND dst) (σ : State) (n : Word) (hn : n.toNat < 65536) :
    EV (run (fconst pfx dst n) σ) pfx dst n.toNat := by
  have hr := run_limbwise pfx dst hd (fun i => .const (if i = 0 then n else 0)) σ (by
    intro k _ y hy
    simp [Exp.vars] at hy)
  have hs : ∀ j < 5, lv (run (fconst pfx dst n) σ) pfx dst j = if j = 0 then n.toNat else 0 := by
    intro j hj
    unfold lv
    rw [show (run (fconst pfx dst n) σ).get (L pfx dst j) = if j = 0 then n else 0 from hr j hj]
    split <;> rfl
  refine ⟨⟨fun j h1 h2 => ?_, ?_⟩, ?_⟩
  · rw [hs j h2]; split <;> omega
  · rw [hs 0 (by omega)]; simp only [ite_true]; omega
  · unfold val fval
    rw [hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs 3 (by omega), hs 4 (by omega)]
    simp only [ite_true, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide, ite_false]
    rw [p_eq]
    omega

/-! ## Products -/

theorem val_mulQ (R A B Q : Nat) (h : R + KemSpec.X25519.p * Q = A * B) :
    R % KemSpec.X25519.p = KemSpec.X25519.fmul (A % KemSpec.X25519.p) (B % KemSpec.X25519.p) := by
  unfold KemSpec.X25519.fmul
  rw [← Nat.mul_mod, ← h, Nat.add_mul_mod_self_left]

theorem fmul_ok {pfx dst a b : String}
    (hn : ND dst ∧ ND a ∧ ND b ∧ a ∉ tmps ∧ b ∉ tmps ∧ dst ∉ tmps)
    {σ : State} {x y : Nat} (ha : ES σ pfx a x) (hb : ES σ pfx b y) :
    EV (run (fmul pfx dst a b) σ) pfx dst (KemSpec.X25519.fmul x y) := by
  obtain ⟨Q, hQ, c2, c3⟩ := fmul_correct pfx dst a b hn σ ha.1 hb.1
  refine ⟨⟨c2, c3⟩, ?_⟩
  unfold val
  rw [val_mulQ _ _ _ _ hQ, ← ha.2, ← hb.2]; rfl

theorem fsq_ok {pfx dst a : String} (hn : ND dst ∧ ND a ∧ a ∉ tmps ∧ dst ∉ tmps)
    {σ : State} {x : Nat} (ha : ES σ pfx a x) :
    EV (run (fsq pfx dst a) σ) pfx dst (KemSpec.X25519.fmul x x) := by
  obtain ⟨Q, hQ, c2, c3⟩ := fsq_correct pfx dst a hn σ ha.1
  refine ⟨⟨c2, c3⟩, ?_⟩
  unfold val
  rw [val_mulQ _ _ _ _ hQ, ← ha.2]; rfl

theorem fmulSmall_ok {pfx dst a : String} (hn : ND dst ∧ ND a ∧ a ∉ tmps ∧ dst ∉ tmps)
    {σ : State} {x : Nat} (n : Word) (hn18 : n.toNat < 2 ^ 18) (ha : ES σ pfx a x) :
    EV (run (fmulSmall pfx dst a n) σ) pfx dst (KemSpec.X25519.fmul n.toNat x) := by
  obtain ⟨Q, hQ, c2, c3⟩ := fmulSmall_correct pfx dst a hn n hn18 σ ha.1
  refine ⟨⟨c2, c3⟩, ?_⟩
  unfold val
  rw [val_mulQ _ _ _ _ hQ, ← ha.2]
  unfold val KemSpec.X25519.fmul
  rw [Nat.mod_eq_of_lt (show n.toNat < KemSpec.X25519.p by rw [p_eq]; omega)]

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
