import KemImpl.MLKEM
import KemImpl.Correct.Views

/-!
# Shared lemmas for the polynomial-arithmetic proofs

Words that stand for small naturals (`n.toUInt64`), frames (what a builder leaves alone),
`for` loops from 0, and readings of polynomials after stores.
-/

namespace KemImpl.Correct.PolyProof
open CT KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst)
open KemImpl.Correct (polyOf IsCoeffs Loc.base eval_addOff polyOf_get)

/-! ## Words -/

theorem w_add (a b : Nat) : a.toUInt64 + b.toUInt64 = (a + b).toUInt64 := by
  rw [Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.ofNat_add]

theorem w_mul (a b : Nat) : a.toUInt64 * b.toUInt64 = (a * b).toUInt64 := by
  rw [Nat.toUInt64_eq, Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.ofNat_mul]

theorem w_toNat (a : Nat) (h : a < 2 ^ 64) : a.toUInt64.toNat = a :=
  UInt64.toNat_ofNat_of_lt' h

theorem w_of_toNat (x : UInt64) : x.toNat.toUInt64 = x := by
  rw [Nat.toUInt64_eq]; exact UInt64.ofNat_toNat

theorem w_eq_iff (x : UInt64) (n : Nat) (h : n < 2 ^ 64) : x = n.toUInt64 ↔ x.toNat = n := by
  constructor
  · intro e; rw [e, w_toNat n h]
  · intro e; rw [← e, w_of_toNat]

theorem w_zero : (0 : Nat).toUInt64 = (0 : UInt64) := rfl

theorem toNat_add_lt (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_mul_lt (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_sub_le (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem eval_cst (σ : State) (n : Nat) : eval σ (cst n) = n.toUInt64 := rfl

theorem q_eq : KemImpl.MLKEM.q = KemSpec.MLKEM.q := rfl

/-- `x mod q` on words below `2^28`, read as a natural. -/
theorem modqW_nat (x : UInt64) (h : x.toNat < 2 ^ 28) :
    (KemImpl.MLKEM.modqW x).toNat = x.toNat % q := KemImpl.MLKEM.modqW_spec x h

theorem csubqW_nat (x : UInt64) (h : x.toNat < 2 * q) :
    (KemImpl.MLKEM.csubqW x).toNat = x.toNat % q := KemImpl.MLKEM.csubqW_spec x h

theorem modqW_lt (x : UInt64) (h : x.toNat < 2 ^ 28) : (KemImpl.MLKEM.modqW x).toNat < q := by
  rw [modqW_nat x h]; exact Nat.mod_lt _ (by decide)

/-! ## Frames -/

/-- What a builder leaves alone: the variables outside `W`, the arrays other than `A`, and the
cells of `A` outside `[o, o + 256)`. -/
structure Frame (σ τ : State) (W : List Var) (A : Arr) (o : Nat) : Prop where
  vars : ∀ x, x ∉ W → τ.get x = σ.get x
  arrs : ∀ c, c ≠ A → τ.arr c = σ.arr c
  cells : ∀ j, (j < o ∨ o + 256 ≤ j) → τ.cell A j = σ.cell A j

theorem Frame.refl (σ : State) (W : List Var) (A : Arr) (o : Nat) : Frame σ σ W A o :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Frame.trans {σ τ ρ : State} {W : List Var} {A : Arr} {o : Nat} (h1 : Frame σ τ W A o)
    (h2 : Frame τ ρ W A o) : Frame σ ρ W A o :=
  ⟨fun x hx => (h2.vars x hx).trans (h1.vars x hx),
   fun c hc => (h2.arrs c hc).trans (h1.arrs c hc),
   fun j hj => (h2.cells j hj).trans (h1.cells j hj)⟩

theorem Frame.mono {σ τ : State} {W W' : List Var} {A : Arr} {o : Nat} (h : Frame σ τ W A o)
    (hW : ∀ x ∈ W, x ∈ W') : Frame σ τ W' A o :=
  ⟨fun x hx => h.vars x (fun h' => hx (hW x h')), h.arrs, h.cells⟩

theorem Frame.set_var (σ : State) (W : List Var) (A : Arr) (o : Nat) (x : Var) (w : Word)
    (hx : x ∈ W) : Frame σ (σ.set x w) W A o :=
  ⟨fun _ hy => State.get_set_ne _ _ _ _ (fun e => hy (e ▸ hx)), fun _ _ => rfl, fun _ _ => rfl⟩

theorem Frame.store_in (σ : State) (W : List Var) (A : Arr) (o : Nat) (i w : Word)
    (hi : o ≤ i.toNat ∧ i.toNat < o + 256) : Frame σ (σ.store A i w) W A o :=
  ⟨fun _ _ => rfl, fun c hc => by rw [State.arr_store, ite_eq_right (Ne.symm hc)],
   fun j hj => by rw [State.cell_store_self, ite_eq_right (by omega)]⟩

/-- A statement that writes only variables of `W` and no array. -/
theorem Frame.of_run (s : Stmt) (σ : State) (W : List Var) (A : Arr) (o : Nat)
    (hv : ∀ x ∈ s.wv, x ∈ W) (ha : s.wa = []) : Frame σ (run s σ) W A o :=
  ⟨fun x hx => run_get_of_not_mem s x (fun h => hx (hv x h)) σ,
   fun c _ => run_arr_of_not_mem s c (by rw [ha]; exact List.not_mem_nil) σ,
   fun j _ => run_cell_of_not_mem s A (by rw [ha]; exact List.not_mem_nil) σ j⟩

/-- Expressions reading no variable of `W` have the same value. -/
theorem Frame.eval_eq {σ τ : State} {W : List Var} {A : Arr} {o : Nat} (h : Frame σ τ W A o)
    (e : Exp) (he : ∀ x ∈ e.vars, x ∉ W) : eval τ e = eval σ e :=
  eval_congr _ _ e (fun x hx => h.vars x (he x hx))

theorem Frame.cell_ne {σ τ : State} {W : List Var} {A : Arr} {o : Nat} (h : Frame σ τ W A o)
    (B : Arr) (hB : B ≠ A) (j : Nat) : τ.cell B j = σ.cell B j := by
  unfold State.cell; rw [h.arrs B hB]

/-! ## Loops from 0 -/

theorem iters_zero (n : Nat) (hn : n < 2 ^ 64) : iters (0 : Word) n.toUInt64 = n := by
  simp only [iters]; rw [w_toNat n hn]; rfl

/-- The invariant rule for `for i in [0, hi)`, with `hi` evaluating to `n`. -/
theorem run_forR (i : Var) (hi : Exp) (body : Stmt) (σ : State) (n : Nat) (hn : n < 2 ^ 64)
    (hh : eval σ hi = n.toUInt64) (P : Nat → State → Prop) (h0 : P 0 σ)
    (hs : ∀ m < n, ∀ τ, P m τ → P (m + 1) (run body (τ.set i m.toUInt64))) :
    P n (run (forR i 0 hi body) σ) := by
  simp only [forR, run_loop]
  have e0 : eval σ (0 : Exp) = (0 : Word) := rfl
  rw [e0, hh, iters_zero n hn]
  exact runLoop_inv0 _ _ _ P n σ h0 (fun m hm τ hτ => by
    have := hs m hm τ hτ
    rwa [UInt64.zero_add])

/-! ## Arrays of naturals -/

theorem getElem!_set!_eq (f : Poly) (p : Nat) (x : Nat) (c : Nat) (hp : p < f.size) :
    (f.set! p x)[c]! = if c = p then x else f[c]! := by
  by_cases h : c = p
  · subst h; rw [Array.getElem!_set!_self _ _ _ hp, ite_eq_left rfl]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h), ite_eq_right h]

theorem size_set!' (f : Poly) (p x : Nat) : (f.set! p x).size = f.size := Array.size_set! _ _ _

theorem poly_ext (f g : Poly) (hf : f.size = 256) (hg : g.size = 256)
    (h : ∀ c < 256, f[c]! = g[c]!) : f = g := by
  apply Array.ext (by rw [hf, hg])
  intro c h1 h2
  have := h c (by omega)
  rwa [getElem!_pos f c h1, getElem!_pos g c h2] at this

theorem size_polyOf (σ : State) (A : Arr) (o : Nat) : (polyOf σ A o).size = 256 := by
  simp [polyOf]

theorem polyOf_set (σ : State) (x : Var) (w : Word) (A : Arr) (o : Nat) :
    polyOf (σ.set x w) A o = polyOf σ A o := rfl

/-- A store at cell `o + p` of the polynomial is a `set!` of coefficient `p`. -/
theorem polyOf_store (σ : State) (A : Arr) (o p : Nat) (i w : Word) (hi : i.toNat = o + p)
    (hp : p < 256) : polyOf (σ.store A i w) A o = (polyOf σ A o).set! p w.toNat := by
  apply poly_ext _ _ (size_polyOf _ _ _) (by rw [size_set!', size_polyOf])
  intro c hc
  rw [getElem!_set!_eq _ _ _ _ (by rw [size_polyOf]; exact hp), polyOf_get _ _ _ _ hc,
    State.cell_store_self, polyOf_get _ _ _ _ hc, hi]
  by_cases h : c = p
  · subst h; simp
  · rw [ite_eq_right (by omega), ite_eq_right h]

theorem polyOf_store_ne (σ : State) (A B : Arr) (o : Nat) (i w : Word) (h : A ≠ B) :
    polyOf (σ.store A i w) B o = polyOf σ B o := by
  unfold polyOf; congr; funext c; rw [State.cell_store_ne _ _ _ _ _ _ h]

theorem IsCoeffs_of_polyOf {σ : State} {A : Arr} {o : Nat} {f : Poly} (h : polyOf σ A o = f)
    (hf : ∀ c < 256, f[c]! < q) : IsCoeffs σ A o := by
  intro c hc
  have := polyOf_get σ A o c hc
  rw [h] at this; rw [← this]; exact hf c hc

theorem polyOf_lt {σ : State} {A : Arr} {o : Nat} (h : IsCoeffs σ A o) (c : Nat) (hc : c < 256) :
    (polyOf σ A o)[c]! < q := by
  rw [polyOf_get _ _ _ _ hc]; exact h c hc

theorem cell_of_polyOf {σ : State} {A : Arr} {o : Nat} {f : Poly} (h : polyOf σ A o = f) (c : Nat)
    (hc : c < 256) : (σ.cell A (o + c)).toNat = f[c]! := by
  rw [← polyOf_get _ _ _ _ hc, h]

/-! ## Places -/

theorem eval_at (σ : State) (l : Loc) (e : Exp) :
    eval σ (l.at e) = eval σ l.off + eval σ e := eval_addOff σ l.off e

theorem base_word (σ : State) (l : Loc) : eval σ l.off = (Loc.base σ l).toUInt64 := by
  unfold Loc.base; rw [w_of_toNat]

/-- The index `o + e` of a place. -/
theorem eval_at_nat (σ : State) (l : Loc) (e : Exp) (n : Nat) (he : eval σ e = n.toUInt64) :
    eval σ (l.at e) = (Loc.base σ l + n).toUInt64 := by
  rw [eval_at, base_word, he, w_add]

/-- The index `o + e` of a place, in a state that agrees with `σ` on the offset's variables. -/
theorem eval_at_frame {σ τ : State} {W : List Var} {A : Arr} {o : Nat} (h : Frame σ τ W A o)
    (l : Loc) (hl : ∀ x ∈ l.off.vars, x ∉ W) (e : Exp) (n : Nat) (he : eval τ e = n.toUInt64) :
    eval τ (l.at e) = (Loc.base σ l + n).toUInt64 := by
  rw [eval_at, h.eval_eq l.off hl, base_word, he, w_add]

end KemImpl.Correct.PolyProof

/-- `pfx ++ "a" ≠ pfx ++ "b"` for distinct literals. -/
macro "sne" : tactic => `(tactic| (simp only [ne_eq, String.append_right_inj]; decide))
