import KemImpl.Correct.PolyNtt

/-!
# The inverse-NTT builder computes Algorithm 10

`run_invNttS`: running `invNttS pfx Z a` on a canonical polynomial at `a`, with the zeta table
in `Z`, leaves `nttInv` of it at `a`.

Spec side: `nttInv f = (invL 7 f).map (· * 3303 % q)` (`nttInv_eq_layers`), layer `l` being
`ilayerF (2^(l+1)) (128 / 2^l − 1)`: `len = 2 << l`, and the counter `i` of Algorithm 10, which
counts down from 127, is `128 / 2^l − 1 − b` in block `b` of layer `l`. The program's table
index `(128 >>> l) − 1 − b` is that `i`.
-/

namespace KemImpl.Correct.PolyProof
open CT KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst zetaTable modqE csubqE qE modqW csubqW)
open KemImpl.Correct (polyOf IsCoeffs Loc.base polyOf_get)

/-! ## Algorithm 10 as folds -/

/-- One butterfly of Algorithm 10 (steps 8–10) at `j`, with `ζ` value `z`. -/
def ibfF (z len : Nat) (f : Poly) (j : Nat) : Poly :=
  (Array.set! f j ((f[j]! + f[j + len]!) % q)).set! (j + len)
    (z * ((Array.set! f j ((f[j]! + f[j + len]!) % q))[j + len]! + q - f[j]!) % q)

def invInner (len : Nat) (b : Poly × Nat) (blk : Nat) : Poly × Nat :=
  (List.foldl (ibfF (zetaPow (bitRev7 b.snd)) len) b.fst (List.range' (2 * len * blk) len),
    b.snd - 1)

def invOuter (b : Poly × Nat) (len : Nat) : Poly × Nat :=
  ((List.foldl (invInner len) (b.fst, b.snd) (List.range' 0 (128 / len))).fst,
   (List.foldl (invInner len) (b.fst, b.snd) (List.range' 0 (128 / len))).snd)

/-- One block of Algorithm 10. -/
def iblockF (z len start : Nat) (f : Poly) : Poly := (List.range' start len).foldl (ibfF z len) f

/-- One layer of Algorithm 10, with the counter `i` at `i0` when it starts. -/
def ilayerF (len i0 : Nat) (f : Poly) : Poly :=
  (List.range (128 / len)).foldl
    (fun g blk => iblockF (zetaPow (bitRev7 (i0 - blk))) len (2 * len * blk) g) f

/-- The first `m` layers of Algorithm 10: layer `l` has `len = 2^(l+1)` and starts with
`i = 128 / 2^l − 1`. -/
def invL (m : Nat) (f : Poly) : Poly :=
  (List.range m).foldl (fun g l => ilayerF (2 ^ (l + 1)) (128 / 2 ^ l - 1) g) f

theorem invInner_fold (len : Nat) : ∀ (n : Nat) (f : Poly) (i : Nat),
    List.foldl (invInner len) (f, i) (List.range' 0 n) =
      ((List.range n).foldl
        (fun g blk => iblockF (zetaPow (bitRev7 (i - blk))) len (2 * len * blk) g) f, i - n) := by
  intro n
  induction n with
  | zero => intro f i; rfl
  | succ n ih =>
    intro f i
    rw [List.range'_concat, List.foldl_append, ih, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, invInner, Nat.zero_add, Nat.one_mul, iblockF]
    rw [Nat.sub_sub]

theorem invOuter_eq (g : Poly) (i len : Nat) :
    invOuter (g, i) len = (ilayerF len i g, i - 128 / len) := by
  simp only [invOuter, invInner_fold, ilayerF]

theorem invL7 (f : Poly) : invL 7 f =
    ilayerF 128 1 (ilayerF 64 3 (ilayerF 32 7 (ilayerF 16 15 (ilayerF 8 31 (ilayerF 4 63
      (ilayerF 2 127 f)))))) := by
  simp only [invL, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Nat.reducePow, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub]

/-- Algorithm 10 is seven layers and a scaling by `128⁻¹ = 3303`. -/
theorem nttInv_eq_layers (f : Poly) : nttInv f = (invL 7 f).map (fun x => x * 3303 % q) := by
  simp only [nttInv, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure]
  rw [Id.run_pure]
  simp only [Std.Legacy.Range.size, Nat.add_sub_cancel_left, Nat.add_one_sub_one, Nat.div_one,
    Nat.sub_zero]
  show Array.map _ (List.foldl invOuter (f, 127) [2, 4, 8, 16, 32, 64, 128]).fst = _
  rw [invL7]
  simp only [List.foldl_cons, List.foldl_nil, invOuter_eq, Nat.reduceDiv, Nat.reduceSub]

theorem invL_zero (f : Poly) : invL 0 f = f := rfl

theorem invL_succ (m : Nat) (f : Poly) :
    invL (m + 1) f = ilayerF (2 ^ (m + 1)) (128 / 2 ^ m - 1) (invL m f) := by
  simp only [invL, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Small facts -/

theorem inv_facts : ∀ m < 7, (2 : UInt64) <<< m.toUInt64 = (2 ^ (m + 1)).toUInt64 ∧
    (64 : UInt64) >>> m.toUInt64 = (64 / 2 ^ m).toUInt64 ∧
    (2 ^ (m + 1)).toUInt64 <<< (1 : UInt64) = (2 * 2 ^ (m + 1)).toUInt64 ∧
    (128 : UInt64) >>> m.toUInt64 = (128 / 2 ^ m).toUInt64 ∧
    128 / 2 ^ (m + 1) = 64 / 2 ^ m ∧ 2 * 2 ^ (m + 1) * (64 / 2 ^ m) = 256 ∧
    128 / 2 ^ m = 2 * (64 / 2 ^ m) ∧ 0 < 2 ^ (m + 1) ∧ 64 / 2 ^ m ≤ 64 := by
  decide

theorem w_sub (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    a.toUInt64 - b.toUInt64 = (a - b).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [toNat_sub_le _ _ (by rw [w_toNat _ ha, w_toNat _ (by omega)]; exact h), w_toNat _ ha,
    w_toNat _ (by omega), w_toNat _ (by omega)]

theorem mul_lt_2sq (a b : Nat) (ha : a < q) (hb : b < 2 * q) : a * b < 2 ^ 25 := by
  have h1 : a ≤ 3328 := by simp only [q] at ha; omega
  have h2 : b ≤ 6657 := by simp only [q] at hb; omega
  have := Nat.mul_le_mul h1 h2
  omega

theorem ibfF_lt (z len j : Nat) (f : Poly) (hs : f.size = 256) (hj : j + len < 256)
    (hf : ∀ c < 256, f[c]! < q) : ∀ c < 256, (ibfF z len f j)[c]! < q := by
  unfold ibfF
  apply lt_q_set! _ _ _ (by rw [size_set!', hs]; omega) (Nat.mod_lt _ (by decide))
  exact lt_q_set! _ _ _ (by rw [hs]; omega) (Nat.mod_lt _ (by decide)) hf

/-! ## The program's pieces -/

def invVars (pfx : String) : List Var :=
  ["l", "len", "b", "j", "s", "z", "x", "y", "u"].map (pfx ++ ·)

/-- The variables one butterfly writes. -/
def ibVars (pfx : String) : List Var := ["x", "y", "u"].map (pfx ++ ·)

/-- The variables the loop over `j` writes. -/
def ijVars (pfx : String) : List Var := ["j", "x", "y", "u"].map (pfx ++ ·)

theorem ib_sub_inv (pfx : String) : ∀ x ∈ ibVars pfx, x ∈ invVars pfx := by
  intro x hx
  simp only [ibVars, invVars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl <;> simp

theorem ib_sub_ij (pfx : String) : ∀ x ∈ ibVars pfx, x ∈ ijVars pfx := by
  intro x hx
  simp only [ibVars, ijVars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl <;> simp

def invJ (pfx : String) (A : Arr) : Stmt := block [
  ld (pfx ++ "x") A (v (pfx ++ "s") + v (pfx ++ "j")),
  ld (pfx ++ "y") A (v (pfx ++ "s") + v (pfx ++ "j") + v (pfx ++ "len")),
  pfx ++ "u" ::= v (pfx ++ "x") + v (pfx ++ "y"),
  st A (v (pfx ++ "s") + v (pfx ++ "j")) (csubqE (v (pfx ++ "u"))),
  pfx ++ "u" ::= v (pfx ++ "z") * (v (pfx ++ "y") + qE - v (pfx ++ "x")),
  st A (v (pfx ++ "s") + v (pfx ++ "j") + v (pfx ++ "len")) (modqE (v (pfx ++ "u")))]

def invBk (pfx : String) (Z : Arr) (a : Loc) : Stmt := block [
  ld (pfx ++ "z") Z (((128 : Exp) >>> v (pfx ++ "l")) - 1 - v (pfx ++ "b")),
  pfx ++ "s" ::= a.at ((v (pfx ++ "len") <<< 1) * v (pfx ++ "b")),
  forR (pfx ++ "j") 0 (v (pfx ++ "len")) (invJ pfx a.arr)]

def invLy (pfx : String) (Z : Arr) (a : Loc) : Stmt := block [
  pfx ++ "len" ::= (2 : Exp) <<< v (pfx ++ "l"),
  forR (pfx ++ "b") 0 ((64 : Exp) >>> v (pfx ++ "l")) (invBk pfx Z a)]

def invSc (pfx : String) (a : Loc) : Stmt :=
  forR (pfx ++ "j") 0 256 (block [
    ld (pfx ++ "x") a.arr (a.at (v (pfx ++ "j"))),
    pfx ++ "u" ::= v (pfx ++ "x") * 3303,
    st a.arr (a.at (v (pfx ++ "j"))) (modqE (v (pfx ++ "u")))])

theorem invNttS_eq (pfx : String) (Z : Arr) (a : Loc) :
    KemImpl.MLKEM.invNttS pfx Z a = block [forR (pfx ++ "l") 0 7 (invLy pfx Z a), invSc pfx a] :=
  rfl

/-! ## One butterfly -/

theorem run_invJ (pfx : String) (A : Arr) (o len s0 jj zeta : Nat) (π : State) (g : Poly)
    (hp : polyOf π A o = g) (hc : IsCoeffs π A o)
    (hs : π.get (pfx ++ "s") = (o + s0).toUInt64) (hj : π.get (pfx ++ "j") = jj.toUInt64)
    (hl : π.get (pfx ++ "len") = len.toUInt64) (hz : π.get (pfx ++ "z") = zeta.toUInt64)
    (hzq : zeta < q) (hb : s0 + jj + len < 256) (ho : o + 256 < 2 ^ 64) (hlen : 0 < len) :
    polyOf (run (invJ pfx A) π) A o = ibfF zeta len g (s0 + jj) ∧
    IsCoeffs (run (invJ pfx A) π) A o ∧
    Frame π (run (invJ pfx A) π) (ibVars pfx) A o := by
  have hzq' : zeta < 2 ^ 64 := by simp only [q] at hzq; omega
  -- the indices
  have iH : ∀ τ : State, τ.get (pfx ++ "s") = π.get (pfx ++ "s") →
      τ.get (pfx ++ "j") = π.get (pfx ++ "j") → τ.get (pfx ++ "len") = π.get (pfx ++ "len") →
      eval τ (v (pfx ++ "s") + v (pfx ++ "j") + v (pfx ++ "len")) =
        (o + (s0 + jj + len)).toUInt64 := by
    intro τ e1 e2 e3
    show τ.get _ + τ.get _ + τ.get _ = _
    rw [e1, e2, e3, hs, hj, hl, w_add, w_add, show o + s0 + jj + len = o + (s0 + jj + len) by omega]
  have iL : ∀ τ : State, τ.get (pfx ++ "s") = π.get (pfx ++ "s") →
      τ.get (pfx ++ "j") = π.get (pfx ++ "j") →
      eval τ (v (pfx ++ "s") + v (pfx ++ "j")) = (o + (s0 + jj)).toUInt64 := by
    intro τ e1 e2
    show τ.get _ + τ.get _ = _
    rw [e1, e2, hs, hj, w_add, show o + s0 + jj = o + (s0 + jj) by omega]
  have nH : ((o + (s0 + jj + len)).toUInt64).toNat = o + (s0 + jj + len) := w_toNat _ (by omega)
  have nL : ((o + (s0 + jj)).toUInt64).toNat = o + (s0 + jj) := w_toNat _ (by omega)
  -- the values
  obtain ⟨X, hXd⟩ : ∃ X, X = π.cell A (o + (s0 + jj)) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = π.cell A (o + (s0 + jj + len)) := ⟨_, rfl⟩
  have hX : X.toNat = g[s0 + jj]! := hXd ▸ cell_of_polyOf hp _ (by omega)
  have hY : Y.toNat = g[s0 + jj + len]! := hYd ▸ cell_of_polyOf hp _ hb
  have hXq : X.toNat < q := hXd ▸ hc _ (by omega)
  have hYq : Y.toNat < q := hYd ▸ hc _ hb
  simp only [q] at hXq hYq
  have hY3 : (Y + 3329).toNat = Y.toNat + 3329 := toNat_add_lt _ _ (by simp; omega)
  have hW : (Y + 3329 - X).toNat = Y.toNat + 3329 - X.toNat := by
    rw [toNat_sub_le _ _ (by rw [hY3]; omega), hY3]
  have hWq : (Y + 3329 - X).toNat < 2 * q := by rw [hW]; simp only [q]; omega
  have hZW : (zeta.toUInt64 * (Y + 3329 - X)).toNat = zeta * (Y.toNat + 3329 - X.toNat) := by
    rw [toNat_mul_lt _ _ (by rw [w_toNat _ hzq']; have := mul_lt_2sq _ _ hzq hWq; omega),
      w_toNat _ hzq', hW]
  have hU3 : (X + Y).toNat = X.toNat + Y.toNat := toNat_add_lt _ _ (by omega)
  have hV1 : (csubqW (X + Y)).toNat = (X.toNat + Y.toNat) % q := by
    rw [csubqW_nat _ (by rw [hU3]; simp only [q]; omega), hU3]
  have hV2 : (modqW (zeta.toUInt64 * (Y + 3329 - X))).toNat =
      zeta * (Y.toNat + 3329 - X.toNat) % q := by
    rw [modqW_nat _ (by rw [hZW, ← hW]; have := mul_lt_2sq _ _ hzq hWq; omega), hZW]
  -- the states
  have mx : pfx ++ "x" ∈ ibVars pfx := by simp [ibVars]
  have my : pfx ++ "y" ∈ ibVars pfx := by simp [ibVars]
  have mu : pfx ++ "u" ∈ ibVars pfx := by simp [ibVars]
  have ns : pfx ++ "s" ∉ ibVars pfx := by simp [ibVars]
  have nj : pfx ++ "j" ∉ ibVars pfx := by simp [ibVars]
  have nl : pfx ++ "len" ∉ ibVars pfx := by simp [ibVars]
  have nz : pfx ++ "z" ∉ ibVars pfx := by simp [ibVars]
  obtain ⟨π1, h1⟩ : ∃ π1, π1 = π.set (pfx ++ "x") X := ⟨_, rfl⟩
  obtain ⟨π2, h2⟩ : ∃ π2, π2 = π1.set (pfx ++ "y") Y := ⟨_, rfl⟩
  obtain ⟨π3, h3⟩ : ∃ π3, π3 = π2.set (pfx ++ "u") (X + Y) := ⟨_, rfl⟩
  obtain ⟨π4, h4⟩ : ∃ π4, π4 = π3.store A (o + (s0 + jj)).toUInt64 (csubqW (X + Y)) := ⟨_, rfl⟩
  obtain ⟨π5, h5⟩ : ∃ π5, π5 = π4.set (pfx ++ "u") (zeta.toUInt64 * (Y + 3329 - X)) := ⟨_, rfl⟩
  obtain ⟨π6, h6⟩ : ∃ π6, π6 = π5.store A (o + (s0 + jj + len)).toUInt64
      (modqW (zeta.toUInt64 * (Y + 3329 - X))) := ⟨_, rfl⟩
  have F1 : Frame π π1 (ibVars pfx) A o := h1 ▸ Frame.set_var _ _ _ _ _ _ mx
  have F2 : Frame π π2 (ibVars pfx) A o := h2 ▸ F1.trans (Frame.set_var _ _ _ _ _ _ my)
  have F3 : Frame π π3 (ibVars pfx) A o := h3 ▸ F2.trans (Frame.set_var _ _ _ _ _ _ mu)
  have F4 : Frame π π4 (ibVars pfx) A o :=
    h4 ▸ F3.trans (Frame.store_in _ _ _ _ _ _ (by rw [nL]; omega))
  have F5 : Frame π π5 (ibVars pfx) A o := h5 ▸ F4.trans (Frame.set_var _ _ _ _ _ _ mu)
  have F6 : Frame π π6 (ibVars pfx) A o :=
    h6 ▸ F5.trans (Frame.store_in _ _ _ _ _ _ (by rw [nH]; omega))
  have e1 : run (ld (pfx ++ "x") A (v (pfx ++ "s") + v (pfx ++ "j"))) π = π1 := by
    rw [run_ld, iL π rfl rfl, nL, h1, hXd]
  have e2 : run (ld (pfx ++ "y") A (v (pfx ++ "s") + v (pfx ++ "j") + v (pfx ++ "len"))) π1 =
      π2 := by
    rw [run_ld, iH π1 (F1.vars _ ns) (F1.vars _ nj) (F1.vars _ nl), nH, h2, hYd, h1,
      State.cell_set]
  have v3 : eval π2 (v (pfx ++ "x") + v (pfx ++ "y")) = X + Y := by
    show π2.get _ + π2.get _ = _
    rw [h2, State.get_set_self, State.get_set_ne _ _ _ _ (by sne), h1, State.get_set_self]
  have e3 : run (pfx ++ "u" ::= v (pfx ++ "x") + v (pfx ++ "y")) π2 = π3 := by
    rw [run_as, v3, h3]
  have v4 : eval π3 (csubqE (v (pfx ++ "u"))) = csubqW (X + Y) := by
    show csubqW (π3.get _) = _
    rw [h3, State.get_set_self]
  have e4 : run (st A (v (pfx ++ "s") + v (pfx ++ "j")) (csubqE (v (pfx ++ "u")))) π3 = π4 := by
    rw [run_st, iL π3 (F3.vars _ ns) (F3.vars _ nj), v4, h4]
  have v5 : eval π4 (v (pfx ++ "z") * (v (pfx ++ "y") + qE - v (pfx ++ "x"))) =
      zeta.toUInt64 * (Y + 3329 - X) := by
    have gy4 : π4.get (pfx ++ "y") = Y := by
      rw [h4, State.get_store, h3, State.get_set_ne _ _ _ _ (by sne), h2, State.get_set_self]
    have gx4 : π4.get (pfx ++ "x") = X := by
      rw [h4, State.get_store, h3, State.get_set_ne _ _ _ _ (by sne), h2,
        State.get_set_ne _ _ _ _ (by sne), h1, State.get_set_self]
    show π4.get _ * (π4.get _ + 3329 - π4.get _) = _
    rw [F4.vars _ nz, hz, gy4, gx4]
  have e5 : run (pfx ++ "u" ::= v (pfx ++ "z") * (v (pfx ++ "y") + qE - v (pfx ++ "x"))) π4 =
      π5 := by
    rw [run_as, v5, h5]
  have v6 : eval π5 (modqE (v (pfx ++ "u"))) = modqW (zeta.toUInt64 * (Y + 3329 - X)) := by
    show modqW (π5.get _) = _
    rw [h5, State.get_set_self]
  have e6 : run (st A (v (pfx ++ "s") + v (pfx ++ "j") + v (pfx ++ "len"))
      (modqE (v (pfx ++ "u")))) π5 = π6 := by
    rw [run_st, iH π5 (F5.vars _ ns) (F5.vars _ nj) (F5.vars _ nl), v6, h6]
  have hrun : run (invJ pfx A) π = π6 := by
    rw [invJ, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
      e1, e2, e3, e4, e5]
    exact e6
  -- the polynomial
  have hpoly : polyOf π6 A o =
      ((g.set! (s0 + jj) (csubqW (X + Y)).toNat).set! (s0 + jj + len)
        (modqW (zeta.toUInt64 * (Y + 3329 - X))).toNat) := by
    rw [h6, polyOf_store _ _ _ (s0 + jj + len) _ _ nH hb, h5, polyOf_set, h4,
      polyOf_store _ _ _ (s0 + jj) _ _ nL (by omega), h3, polyOf_set, h2, polyOf_set, h1,
      polyOf_set, hp]
  have hsz : g.size = 256 := by rw [← hp, size_polyOf]
  have hbf : polyOf π6 A o = ibfF zeta len g (s0 + jj) := by
    rw [hpoly]
    unfold ibfF
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega), hV1, hV2, hX, hY]
    rfl
  refine ⟨hrun ▸ hbf, hrun ▸ IsCoeffs_of_polyOf hbf ?_, hrun ▸ F6⟩
  exact ibfF_lt _ _ _ _ hsz (by omega) (fun c hc' => hp ▸ polyOf_lt hc c hc')

/-! ## One block -/

/-- `Z` is not the polynomial's array, and the polynomial's offset reads no variable
`invNttS` writes. -/
structure InvNames (pfx : String) (Z : Arr) (a : Loc) : Prop where
  zA : Z ≠ a.arr
  off : ∀ x ∈ a.off.vars, x ∉ invVars pfx

theorem run_invBk (pfx : String) (Z : Arr) (a : Loc) (hn : InvNames pfx Z a) (σ τ : State)
    (m k : Nat) (hm : m < 7) (hk : k < 64 / 2 ^ m) (g : Poly)
    (hF : Frame σ τ (invVars pfx) a.arr (Loc.base σ a))
    (hp : polyOf τ a.arr (Loc.base σ a) = g) (hc : IsCoeffs τ a.arr (Loc.base σ a))
    (hl : τ.get (pfx ++ "l") = m.toUInt64)
    (hlen : τ.get (pfx ++ "len") = (2 ^ (m + 1)).toUInt64)
    (hb : τ.get (pfx ++ "b") = k.toUInt64)
    (ho : Loc.base σ a + 256 < 2 ^ 64) (hz : ZetaIn σ Z) :
    Frame σ (run (invBk pfx Z a) τ) (invVars pfx) a.arr (Loc.base σ a) ∧
    polyOf (run (invBk pfx Z a) τ) a.arr (Loc.base σ a) =
      iblockF (zetaPow (bitRev7 (128 / 2 ^ m - 1 - k))) (2 ^ (m + 1)) (2 * 2 ^ (m + 1) * k) g ∧
    IsCoeffs (run (invBk pfx Z a) τ) a.arr (Loc.base σ a) ∧
    (run (invBk pfx Z a) τ).get (pfx ++ "l") = m.toUInt64 ∧
    (run (invBk pfx Z a) τ).get (pfx ++ "len") = (2 ^ (m + 1)).toUInt64 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := inv_facts m hm
  generalize ho' : Loc.base σ a = o at hF hp hc ho ⊢
  generalize hlen' : 2 ^ (m + 1) = len at f1 f3 f5 f6 f8 hlen ⊢
  have hk2 : 2 * len * k + 2 * len ≤ 256 := by
    have := Nat.mul_le_mul_left (2 * len) (show k + 1 ≤ 64 / 2 ^ m by omega)
    rw [Nat.mul_succ, f6] at this; exact this
  -- the zeta value
  have iz : eval τ (((128 : Exp) >>> v (pfx ++ "l")) - 1 - v (pfx ++ "b")) =
      (128 / 2 ^ m - 1 - k).toUInt64 := by
    show ((128 : Word) >>> τ.get _) - 1 - τ.get _ = _
    rw [hl, hb, f4, show (1 : Word) = (1 : Nat).toUInt64 from rfl, w_sub _ _ (by omega) (by omega),
      w_sub _ _ (by omega) (by omega)]
  have hZv : τ.cell Z (128 / 2 ^ m - 1 - k) =
      (zetaPow (bitRev7 (128 / 2 ^ m - 1 - k))).toUInt64 := by
    rw [hF.cell_ne Z hn.zA, hz.get _ (by omega)]
  obtain ⟨τ1, h1⟩ : ∃ τ1,
      τ1 = τ.set (pfx ++ "z") (zetaPow (bitRev7 (128 / 2 ^ m - 1 - k))).toUInt64 := ⟨_, rfl⟩
  have e1 : run (ld (pfx ++ "z") Z (((128 : Exp) >>> v (pfx ++ "l")) - 1 - v (pfx ++ "b"))) τ =
      τ1 := by
    rw [run_ld, iz, w_toNat _ (by omega), hZv, h1]
  have F1 : Frame σ τ1 (invVars pfx) a.arr o :=
    h1 ▸ hF.trans (Frame.set_var _ _ _ _ _ _ (by simp [invVars]))
  -- the block start
  have is : eval τ1 ((v (pfx ++ "len") <<< 1) * v (pfx ++ "b")) = (2 * len * k).toUInt64 := by
    show (τ1.get _ <<< (1 : Word)) * τ1.get _ = _
    rw [h1, State.get_set_ne _ _ _ _ (by sne), State.get_set_ne _ _ _ _ (by sne), hlen, hb, f3,
      w_mul]
  obtain ⟨τ2, h2⟩ : ∃ τ2, τ2 = τ1.set (pfx ++ "s") (o + 2 * len * k).toUInt64 := ⟨_, rfl⟩
  have e2 : run (pfx ++ "s" ::= a.at ((v (pfx ++ "len") <<< 1) * v (pfx ++ "b"))) τ1 = τ2 := by
    have := eval_at_frame F1 a hn.off _ _ is
    rw [ho'] at this
    rw [run_as, this, h2]
  have F2 : Frame σ τ2 (invVars pfx) a.arr o :=
    h2 ▸ F1.trans (Frame.set_var _ _ _ _ _ _ (by simp [invVars]))
  have g2 : ∀ x, x ≠ pfx ++ "s" → x ≠ pfx ++ "z" → τ2.get x = τ.get x := fun x hx1 hx2 => by
    rw [h2, State.get_set_ne _ _ _ _ (Ne.symm hx1), h1, State.get_set_ne _ _ _ _ (Ne.symm hx2)]
  have p2 : polyOf τ2 a.arr o = g := by rw [h2, polyOf_set, h1, polyOf_set, hp]
  have c2 : IsCoeffs τ2 a.arr o := by rw [h2, h1]; exact hc
  -- the butterflies
  have hlen2 : eval τ2 (v (pfx ++ "len")) = len.toUInt64 := by
    show τ2.get _ = _; rw [g2 _ (by sne) (by sne), hlen]
  have key := run_forR (pfx ++ "j") (v (pfx ++ "len")) (invJ pfx a.arr) τ2 len (by omega) hlen2
    (fun n π => Frame σ π (invVars pfx) a.arr o ∧ Frame τ2 π (ijVars pfx) a.arr o ∧
      polyOf π a.arr o =
        (List.range' (2 * len * k) n).foldl (ibfF (zetaPow (bitRev7 (128 / 2 ^ m - 1 - k))) len) g ∧
      IsCoeffs π a.arr o)
    ⟨F2, Frame.refl _ _ _ _, p2, c2⟩
    (by
      intro n hn π ⟨G1, G2, G3, G4⟩
      obtain ⟨π0, h0⟩ : ∃ π0, π0 = π.set (pfx ++ "j") n.toUInt64 := ⟨_, rfl⟩
      rw [← h0]
      have G2' : Frame τ2 π0 (ijVars pfx) a.arr o :=
        h0 ▸ G2.trans (Frame.set_var _ _ _ _ _ _ (by simp [ijVars]))
      have G1' : Frame σ π0 (invVars pfx) a.arr o :=
        h0 ▸ G1.trans (Frame.set_var _ _ _ _ _ _ (by simp [invVars]))
      obtain ⟨r1, r2, r3⟩ := run_invJ pfx a.arr o len (2 * len * k) n
        (zetaPow (bitRev7 (128 / 2 ^ m - 1 - k))) π0
        ((List.range' (2 * len * k) n).foldl
          (ibfF (zetaPow (bitRev7 (128 / 2 ^ m - 1 - k))) len) g)
        (by rw [h0, polyOf_set]; exact G3) (by rw [h0]; exact G4)
        (by rw [G2'.vars _ (by simp [ijVars]), h2, State.get_set_self])
        (by rw [h0, State.get_set_self])
        (by rw [G2'.vars _ (by simp [ijVars]), g2 _ (by sne) (by sne), hlen])
        (by rw [G2'.vars _ (by simp [ijVars]), h2, State.get_set_ne _ _ _ _ (by sne), h1,
          State.get_set_self])
        (zetaPow_lt _) (by omega) ho f8
      refine ⟨G1'.trans (r3.mono (ib_sub_inv pfx)), G2'.trans (r3.mono (ib_sub_ij pfx)), ?_, r2⟩
      rw [r1, List.range'_concat, List.foldl_append, Nat.one_mul]
      simp only [List.foldl_cons, List.foldl_nil])
  obtain ⟨K1, K2, K3, K4⟩ := key
  have hrun : run (invBk pfx Z a) τ =
      run (forR (pfx ++ "j") 0 (v (pfx ++ "len")) (invJ pfx a.arr)) τ2 := by
    rw [invBk, run_block_cons, run_block_cons, e1, e2]; rfl
  rw [hrun]
  refine ⟨K1, K3, K4, ?_, ?_⟩
  · rw [K2.vars _ (by simp [ijVars]), g2 _ (by sne) (by sne), hl]
  · rw [K2.vars _ (by simp [ijVars]), g2 _ (by sne) (by sne), hlen]

/-! ## One layer -/

theorem run_invLy (pfx : String) (Z : Arr) (a : Loc) (hn : InvNames pfx Z a) (σ τ : State)
    (m : Nat) (hm : m < 7) (g : Poly)
    (hF : Frame σ τ (invVars pfx) a.arr (Loc.base σ a))
    (hp : polyOf τ a.arr (Loc.base σ a) = g) (hc : IsCoeffs τ a.arr (Loc.base σ a))
    (hl : τ.get (pfx ++ "l") = m.toUInt64)
    (ho : Loc.base σ a + 256 < 2 ^ 64) (hz : ZetaIn σ Z) :
    Frame σ (run (invLy pfx Z a) τ) (invVars pfx) a.arr (Loc.base σ a) ∧
    polyOf (run (invLy pfx Z a) τ) a.arr (Loc.base σ a) =
      ilayerF (2 ^ (m + 1)) (128 / 2 ^ m - 1) g ∧
    IsCoeffs (run (invLy pfx Z a) τ) a.arr (Loc.base σ a) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := inv_facts m hm
  obtain ⟨τ1, h1⟩ : ∃ τ1, τ1 = τ.set (pfx ++ "len") (2 ^ (m + 1)).toUInt64 := ⟨_, rfl⟩
  have e1 : run (pfx ++ "len" ::= (2 : Exp) <<< v (pfx ++ "l")) τ = τ1 := by
    rw [run_as, h1]
    show τ.set _ ((2 : Word) <<< τ.get _) = _
    rw [hl, f1]
  have F1 : Frame σ τ1 (invVars pfx) a.arr (Loc.base σ a) :=
    h1 ▸ hF.trans (Frame.set_var _ _ _ _ _ _ (by simp [invVars]))
  have hb1 : eval τ1 ((64 : Exp) >>> v (pfx ++ "l")) = (64 / 2 ^ m).toUInt64 := by
    show (64 : Word) >>> τ1.get _ = _
    rw [h1, State.get_set_ne _ _ _ _ (by sne), hl, f2]
  have key := run_forR (pfx ++ "b") ((64 : Exp) >>> v (pfx ++ "l")) (invBk pfx Z a) τ1
    (64 / 2 ^ m) (by omega) hb1
    (fun k ρ => Frame σ ρ (invVars pfx) a.arr (Loc.base σ a) ∧
      polyOf ρ a.arr (Loc.base σ a) = (List.range k).foldl
        (fun g blk => iblockF (zetaPow (bitRev7 (128 / 2 ^ m - 1 - blk))) (2 ^ (m + 1))
          (2 * 2 ^ (m + 1) * blk) g) g ∧
      IsCoeffs ρ a.arr (Loc.base σ a) ∧ ρ.get (pfx ++ "l") = m.toUInt64 ∧
      ρ.get (pfx ++ "len") = (2 ^ (m + 1)).toUInt64)
    ⟨F1, by rw [h1, polyOf_set, hp]; rfl, by rw [h1]; exact hc,
      by rw [h1, State.get_set_ne _ _ _ _ (by sne), hl], by rw [h1, State.get_set_self]⟩
    (by
      intro k hk ρ ⟨G1, G2, G3, G4, G5⟩
      obtain ⟨ρ0, h0⟩ : ∃ ρ0, ρ0 = ρ.set (pfx ++ "b") k.toUInt64 := ⟨_, rfl⟩
      rw [← h0]
      obtain ⟨r1, r2, r3, r4, r5⟩ := run_invBk pfx Z a hn σ ρ0 m k hm hk
        ((List.range k).foldl (fun g blk => iblockF (zetaPow (bitRev7 (128 / 2 ^ m - 1 - blk)))
          (2 ^ (m + 1)) (2 * 2 ^ (m + 1) * blk) g) g)
        (h0 ▸ G1.trans (Frame.set_var _ _ _ _ _ _ (by simp [invVars])))
        (by rw [h0, polyOf_set]; exact G2) (by rw [h0]; exact G3)
        (by rw [h0, State.get_set_ne _ _ _ _ (by sne), G4])
        (by rw [h0, State.get_set_ne _ _ _ _ (by sne), G5])
        (by rw [h0, State.get_set_self]) ho hz
      refine ⟨r1, ?_, r3, r4, r5⟩
      rw [r2, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil])
  obtain ⟨K1, K2, K3, -, -⟩ := key
  have hrun : run (invLy pfx Z a) τ =
      run (forR (pfx ++ "b") 0 ((64 : Exp) >>> v (pfx ++ "l")) (invBk pfx Z a)) τ1 := by
    rw [invLy, run_block_cons, e1]; rfl
  rw [hrun]
  refine ⟨K1, ?_, K3⟩
  rw [K2, ilayerF, f5]

/-! ## The scaling by `128⁻¹` -/

theorem run_invSc (pfx : String) (a : Loc) (hoff : ∀ x ∈ a.off.vars, x ∉ invVars pfx)
    (σ τ : State) (hF : Frame σ τ (invVars pfx) a.arr (Loc.base σ a))
    (hc : IsCoeffs τ a.arr (Loc.base σ a)) (ho : Loc.base σ a + 256 < 2 ^ 64) :
    Frame σ (run (invSc pfx a) τ) (invVars pfx) a.arr (Loc.base σ a) ∧
    polyOf (run (invSc pfx a) τ) a.arr (Loc.base σ a) =
      (polyOf τ a.arr (Loc.base σ a)).map (fun x => x * 3303 % q) ∧
    IsCoeffs (run (invSc pfx a) τ) a.arr (Loc.base σ a) := by
  generalize ho' : Loc.base σ a = o at hF hc ho ⊢
  have key := run_forR (pfx ++ "j") (cst 256)
    (block [ld (pfx ++ "x") a.arr (a.at (v (pfx ++ "j"))),
      pfx ++ "u" ::= v (pfx ++ "x") * 3303,
      st a.arr (a.at (v (pfx ++ "j"))) (modqE (v (pfx ++ "u")))]) τ 256 (by decide) rfl
    (fun m ρ => Frame σ ρ (invVars pfx) a.arr o ∧ Frame τ ρ (invVars pfx) a.arr o ∧
      (∀ c < m, ρ.cell a.arr (o + c) = modqW (τ.cell a.arr (o + c) * 3303)) ∧
      (∀ c, m ≤ c → c < 256 → ρ.cell a.arr (o + c) = τ.cell a.arr (o + c)))
    ⟨hF, Frame.refl _ _ _ _, fun c hc => absurd hc (Nat.not_lt_zero c), fun _ _ _ => rfl⟩
    (by
      intro m hm ρ ⟨hF1, hF2, hd, hr⟩
      have mj : pfx ++ "j" ∈ invVars pfx := by simp [invVars]
      have mx : pfx ++ "x" ∈ invVars pfx := by simp [invVars]
      have mu : pfx ++ "u" ∈ invVars pfx := by simp [invVars]
      obtain ⟨ρ0, h0⟩ : ∃ ρ0, ρ0 = ρ.set (pfx ++ "j") m.toUInt64 := ⟨_, rfl⟩
      rw [← h0]
      obtain ⟨X, hXd⟩ : ∃ X, X = τ.cell a.arr (o + m) := ⟨_, rfl⟩
      obtain ⟨ρ1, h1⟩ : ∃ ρ1, ρ1 = ρ0.set (pfx ++ "x") X := ⟨_, rfl⟩
      obtain ⟨ρ2, h2⟩ : ∃ ρ2, ρ2 = ρ1.set (pfx ++ "u") (X * 3303) := ⟨_, rfl⟩
      obtain ⟨ρ3, h3⟩ : ∃ ρ3, ρ3 = ρ2.store a.arr (o + m).toUInt64 (modqW (X * 3303)) := ⟨_, rfl⟩
      have A0 : Frame σ ρ0 (invVars pfx) a.arr o := h0 ▸ hF1.trans (Frame.set_var _ _ _ _ _ _ mj)
      have A1 : Frame σ ρ1 (invVars pfx) a.arr o := h1 ▸ A0.trans (Frame.set_var _ _ _ _ _ _ mx)
      have A2 : Frame σ ρ2 (invVars pfx) a.arr o := h2 ▸ A1.trans (Frame.set_var _ _ _ _ _ _ mu)
      have B0 : Frame τ ρ0 (invVars pfx) a.arr o := h0 ▸ hF2.trans (Frame.set_var _ _ _ _ _ _ mj)
      have B2 : Frame τ ρ2 (invVars pfx) a.arr o :=
        h2 ▸ h1 ▸ B0.trans ((Frame.set_var _ _ _ _ _ _ mx).trans (Frame.set_var _ _ _ _ _ _ mu))
      have gj0 : ρ0.get (pfx ++ "j") = m.toUInt64 := by rw [h0, State.get_set_self]
      have gj2 : ρ2.get (pfx ++ "j") = m.toUInt64 := by
        rw [h2, State.get_set_ne _ _ _ _ (by sne), h1, State.get_set_ne _ _ _ _ (by sne), gj0]
      have i0 : eval ρ0 (a.at (v (pfx ++ "j"))) = (o + m).toUInt64 :=
        ho' ▸ eval_at_frame A0 a hoff _ m gj0
      have i2 : eval ρ2 (a.at (v (pfx ++ "j"))) = (o + m).toUInt64 :=
        ho' ▸ eval_at_frame A2 a hoff _ m gj2
      have nm : ((o + m).toUInt64).toNat = o + m := w_toNat _ (by omega)
      have e1 : run (ld (pfx ++ "x") a.arr (a.at (v (pfx ++ "j")))) ρ0 = ρ1 := by
        rw [run_ld, i0, nm, h1, hXd, h0, State.cell_set, hr m (Nat.le_refl _) hm]
      have e2 : run (pfx ++ "u" ::= v (pfx ++ "x") * 3303) ρ1 = ρ2 := by
        rw [run_as, h2]
        show ρ1.set _ (ρ1.get _ * 3303) = _
        rw [h1, State.get_set_self]
      have e3 : run (st a.arr (a.at (v (pfx ++ "j"))) (modqE (v (pfx ++ "u")))) ρ2 = ρ3 := by
        rw [run_st, i2, h3]
        show ρ2.store _ _ (modqW (ρ2.get _)) = _
        rw [h2, State.get_set_self]
      have hrun : run (block [ld (pfx ++ "x") a.arr (a.at (v (pfx ++ "j"))),
          pfx ++ "u" ::= v (pfx ++ "x") * 3303,
          st a.arr (a.at (v (pfx ++ "j"))) (modqE (v (pfx ++ "u")))]) ρ0 = ρ3 := by
        rw [run_block_cons, run_block_cons, e1, e2]; exact e3
      rw [hrun]
      have c2 : ∀ j, ρ2.cell a.arr j = ρ.cell a.arr j := fun j => by
        rw [h2, State.cell_set, h1, State.cell_set, h0, State.cell_set]
      refine ⟨h3 ▸ A2.trans (Frame.store_in _ _ _ _ _ _ (by rw [nm]; omega)),
        h3 ▸ B2.trans (Frame.store_in _ _ _ _ _ _ (by rw [nm]; omega)), fun c hc' => ?_,
        fun c hc1 hc2 => ?_⟩
      · rw [h3, State.cell_store_self, nm]
        by_cases hcm : c = m
        · subst hcm; rw [ite_eq_left rfl, hXd]
        · rw [ite_eq_right (by omega), c2]; exact hd c (by omega)
      · rw [h3, State.cell_store_self, nm, ite_eq_right (by omega), c2]
        exact hr c (by omega) hc2)
  obtain ⟨K1, -, K3, -⟩ := key
  have hv : ∀ c < 256, ((run (invSc pfx a) τ).cell a.arr (o + c)).toNat =
      (τ.cell a.arr (o + c)).toNat * 3303 % q := by
    intro c hc'
    have e : (τ.cell a.arr (o + c)).toNat < 3329 := hc c hc'
    have hm : (τ.cell a.arr (o + c) * 3303).toNat = (τ.cell a.arr (o + c)).toNat * 3303 :=
      toNat_mul_lt _ _ (by simp; omega)
    show ((run (forR _ 0 (cst 256) _) τ).cell a.arr (o + c)).toNat = _
    rw [K3 c hc', modqW_nat _ (by rw [hm]; omega), hm]
  have hpoly : polyOf (run (invSc pfx a) τ) a.arr o =
      (polyOf τ a.arr o).map (fun x => x * 3303 % q) := by
    apply poly_ext _ _ (size_polyOf _ _ _) (by simp [size_polyOf])
    intro c hc'
    rw [getElem!_map_nat _ _ _ (by rw [size_polyOf]; exact hc'), polyOf_get _ _ _ _ hc',
      polyOf_get _ _ _ _ hc', hv c hc']
  exact ⟨K1, hpoly, fun c hc' => by rw [hv c hc']; exact Nat.mod_lt _ (by decide)⟩

/-! ## The inverse NTT -/

/-- **Target 3.** `invNttS pfx Z a` computes Algorithm 10 on the canonical polynomial at `a`,
in place, when `Z` holds the zeta table; it writes no other cell, array, or variable outside
`invVars pfx`. -/
theorem run_invNttS (pfx : String) (Z : Arr) (a : Loc) (hn : InvNames pfx Z a) (σ : State)
    (ho : Loc.base σ a + 256 < 2 ^ 64) (hc : IsCoeffs σ a.arr (Loc.base σ a)) (hz : ZetaIn σ Z) :
    polyOf (run (KemImpl.MLKEM.invNttS pfx Z a) σ) a.arr (Loc.base σ a) =
      nttInv (polyOf σ a.arr (Loc.base σ a)) ∧
    IsCoeffs (run (KemImpl.MLKEM.invNttS pfx Z a) σ) a.arr (Loc.base σ a) ∧
    Frame σ (run (KemImpl.MLKEM.invNttS pfx Z a) σ) (invVars pfx) a.arr (Loc.base σ a) := by
  rw [invNttS_eq, run_block_cons, show ∀ (s : Stmt) (τ : State), run (block [s]) τ = run s τ
    from fun _ _ => rfl]
  have key := run_forR (pfx ++ "l") 7 (invLy pfx Z a) σ 7 (by decide) rfl
    (fun m τ => Frame σ τ (invVars pfx) a.arr (Loc.base σ a) ∧
      polyOf τ a.arr (Loc.base σ a) = invL m (polyOf σ a.arr (Loc.base σ a)) ∧
      IsCoeffs τ a.arr (Loc.base σ a))
    ⟨Frame.refl _ _ _ _, (invL_zero _).symm, hc⟩
    (by
      intro m hm τ ⟨G1, G2, G3⟩
      obtain ⟨τ0, h0⟩ : ∃ τ0, τ0 = τ.set (pfx ++ "l") m.toUInt64 := ⟨_, rfl⟩
      rw [← h0]
      obtain ⟨r1, r2, r3⟩ := run_invLy pfx Z a hn σ τ0 m hm
        (invL m (polyOf σ a.arr (Loc.base σ a)))
        (h0 ▸ G1.trans (Frame.set_var _ _ _ _ _ _ (by simp [invVars])))
        (by rw [h0, polyOf_set]; exact G2) (by rw [h0]; exact G3)
        (by rw [h0, State.get_set_self]) ho hz
      exact ⟨r1, by rw [r2, invL_succ], r3⟩)
  obtain ⟨K1, K2, K3⟩ := key
  obtain ⟨S1, S2, S3⟩ := run_invSc pfx a hn.off σ _ K1 K3 ho
  exact ⟨by rw [S2, K2, nttInv_eq_layers], S3, S1⟩

end KemImpl.Correct.PolyProof
