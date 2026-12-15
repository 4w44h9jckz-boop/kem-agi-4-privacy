import KemImpl.Correct.PolyMap

/-!
# The NTT builder computes Algorithm 9

`run_nttS`: running `nttS pfx Z a` on a canonical polynomial at `a`, with the zeta table in `Z`,
leaves `ntt` of it at `a`.

Spec side: `ntt f = nttL 7 f` (`ntt_eq_layers`), layer `l` being `layerF (128 / 2^l) (2^l)`:
`len = 128 >>> l` and the counter `i` of Algorithm 9 is `2^l + b` in block `b` (it starts at 1
and each layer has `2^l` blocks). The program's table index `(1 <<< l) + b` is that `i`.

Program side: one butterfly (`run_nttJ`), one block (`run_nttBk`), one layer (`run_nttLy`).
-/

namespace KemImpl.Correct.PolyProof
open CT KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst zetaTable modqE csubqE qE modqW csubqW)
open KemImpl.Correct (polyOf IsCoeffs Loc.base polyOf_get)

/-! ## Algorithm 9 as folds -/

/-- One butterfly of Algorithm 9 (steps 8–10) at `j`, with `ζ` value `z`. -/
def bfF (z len : Nat) (f : Poly) (j : Nat) : Poly :=
  (Array.set! f (j + len) ((f[j]! + q - z * f[j + len]! % q) % q)).set! j
    (((Array.set! f (j + len) ((f[j]! + q - z * f[j + len]! % q) % q))[j]! + z * f[j + len]! % q) % q)

def nttInner (len : Nat) (b : Poly × Nat) (blk : Nat) : Poly × Nat :=
  (List.foldl (bfF (zetaPow (bitRev7 b.snd)) len) b.fst (List.range' (2 * len * blk) len), b.snd + 1)

def nttOuter (b : Poly × Nat) (len : Nat) : Poly × Nat :=
  ((List.foldl (nttInner len) (b.fst, b.snd) (List.range' 0 (128 / len))).fst,
   (List.foldl (nttInner len) (b.fst, b.snd) (List.range' 0 (128 / len))).snd)

/-- One block of Algorithm 9: the butterflies `j ∈ [start, start + len)`. -/
def blockF (z len start : Nat) (f : Poly) : Poly := (List.range' start len).foldl (bfF z len) f

/-- One layer of Algorithm 9, with the counter `i` at `i0` when it starts. -/
def layerF (len i0 : Nat) (f : Poly) : Poly :=
  (List.range (128 / len)).foldl
    (fun g blk => blockF (zetaPow (bitRev7 (i0 + blk))) len (2 * len * blk) g) f

/-- The first `m` layers of Algorithm 9: layer `l` has `len = 128 / 2^l` and starts with
`i = 2^l`. -/
def nttL (m : Nat) (f : Poly) : Poly :=
  (List.range m).foldl (fun g l => layerF (128 / 2 ^ l) (2 ^ l) g) f

theorem nttInner_fold (len : Nat) : ∀ (n : Nat) (f : Poly) (i : Nat),
    List.foldl (nttInner len) (f, i) (List.range' 0 n) =
      ((List.range n).foldl
        (fun g blk => blockF (zetaPow (bitRev7 (i + blk))) len (2 * len * blk) g) f, i + n) := by
  intro n
  induction n with
  | zero => intro f i; rfl
  | succ n ih =>
    intro f i
    rw [List.range'_concat, List.foldl_append, ih, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, nttInner, Nat.zero_add, Nat.one_mul, blockF]
    rw [Nat.add_assoc]

theorem nttOuter_eq (g : Poly) (i len : Nat) :
    nttOuter (g, i) len = (layerF len i g, i + 128 / len) := by
  simp only [nttOuter, nttInner_fold, layerF]

theorem nttL7 (f : Poly) : nttL 7 f =
    layerF 2 64 (layerF 4 32 (layerF 8 16 (layerF 16 8 (layerF 32 4 (layerF 64 2
      (layerF 128 1 f)))))) := by
  simp only [nttL, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Nat.reducePow, Nat.reduceDiv]

/-- Algorithm 9 is seven layers. -/
theorem ntt_eq_layers (f : Poly) : ntt f = nttL 7 f := by
  simp only [ntt, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel_left, Nat.add_one_sub_one, Nat.div_one, Nat.sub_zero,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  show (List.foldl nttOuter (f, 1) [128, 64, 32, 16, 8, 4, 2]).fst = _
  rw [nttL7]
  simp only [List.foldl_cons, List.foldl_nil, nttOuter_eq, Nat.reduceDiv, Nat.reduceAdd]

theorem nttL_zero (f : Poly) : nttL 0 f = f := rfl

theorem nttL_succ (m : Nat) (f : Poly) :
    nttL (m + 1) f = layerF (128 / 2 ^ m) (2 ^ m) (nttL m f) := by
  simp only [nttL, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Small facts -/

theorem layer_facts : ∀ m < 7, (128 : UInt64) >>> m.toUInt64 = (128 / 2^m).toUInt64 ∧
    (1 : UInt64) <<< m.toUInt64 = (2^m).toUInt64 ∧
    (128 / 2^m).toUInt64 <<< (1 : UInt64) = (2 * (128 / 2^m)).toUInt64 ∧
    128 / (128 / 2^m) = 2^m ∧ 2 * (128 / 2^m) * 2^m = 256 ∧ 2^m ≤ 64 ∧ 0 < 128 / 2^m := by
  decide

theorem lt_q_set! (f : Poly) (p x : Nat) (hp : p < f.size) (hx : x < q)
    (hf : ∀ c < 256, f[c]! < q) : ∀ c < 256, (f.set! p x)[c]! < q := by
  intro c hc
  rw [getElem!_set!_eq _ _ _ _ hp]
  split
  · exact hx
  · exact hf c hc

theorem mul_lt_sq (a b : Nat) (ha : a < q) (hb : b < q) : a * b < 2 ^ 24 := by
  have h1 : a ≤ 3328 := by simp only [q] at ha; omega
  have h2 : b ≤ 3328 := by simp only [q] at hb; omega
  have := Nat.mul_le_mul h1 h2
  omega

theorem bfF_lt (z len j : Nat) (f : Poly) (hs : f.size = 256) (hj : j + len < 256)
    (hf : ∀ c < 256, f[c]! < q) : ∀ c < 256, (bfF z len f j)[c]! < q := by
  unfold bfF
  apply lt_q_set! _ _ _ (by rw [size_set!', hs]; omega) (Nat.mod_lt _ (by decide))
  exact lt_q_set! _ _ _ (by rw [hs]; omega) (Nat.mod_lt _ (by decide)) hf

/-! ## The program's pieces -/

def nttVars (pfx : String) : List Var :=
  ["l", "len", "b", "j", "s", "z", "x", "y", "t", "u"].map (pfx ++ ·)

/-- The variables one butterfly writes. -/
def bfVars (pfx : String) : List Var := ["x", "y", "u", "t"].map (pfx ++ ·)

/-- The variables the loop over `j` writes. -/
def jVars (pfx : String) : List Var := ["j", "x", "y", "u", "t"].map (pfx ++ ·)

def nttJ (pfx : String) (A : Arr) : Stmt := block [
  ld (pfx ++ "x") A (v (pfx ++ "s") + v (pfx ++ "j") + v (pfx ++ "len")),
  ld (pfx ++ "y") A (v (pfx ++ "s") + v (pfx ++ "j")),
  pfx ++ "u" ::= v (pfx ++ "z") * v (pfx ++ "x"),
  pfx ++ "t" ::= modqE (v (pfx ++ "u")),
  pfx ++ "u" ::= v (pfx ++ "y") + qE - v (pfx ++ "t"),
  st A (v (pfx ++ "s") + v (pfx ++ "j") + v (pfx ++ "len")) (csubqE (v (pfx ++ "u"))),
  pfx ++ "u" ::= v (pfx ++ "y") + v (pfx ++ "t"),
  st A (v (pfx ++ "s") + v (pfx ++ "j")) (csubqE (v (pfx ++ "u")))]

def nttBk (pfx : String) (Z : Arr) (a : Loc) : Stmt := block [
  ld (pfx ++ "z") Z (((1 : Exp) <<< v (pfx ++ "l")) + v (pfx ++ "b")),
  pfx ++ "s" ::= a.at ((v (pfx ++ "len") <<< 1) * v (pfx ++ "b")),
  forR (pfx ++ "j") 0 (v (pfx ++ "len")) (nttJ pfx a.arr)]

def nttLy (pfx : String) (Z : Arr) (a : Loc) : Stmt := block [
  pfx ++ "len" ::= (128 : Exp) >>> v (pfx ++ "l"),
  forR (pfx ++ "b") 0 ((1 : Exp) <<< v (pfx ++ "l")) (nttBk pfx Z a)]

theorem nttS_eq (pfx : String) (Z : Arr) (a : Loc) :
    KemImpl.MLKEM.nttS pfx Z a = forR (pfx ++ "l") 0 7 (nttLy pfx Z a) := rfl

theorem run_ld (x : Var) (A : Arr) (e : Exp) (τ : State) :
    run (ld x A e) τ = τ.set x (τ.cell A (eval τ e).toNat) := rfl
theorem run_as (x : Var) (e : Exp) (τ : State) : run (x ::= e) τ = τ.set x (eval τ e) := rfl
theorem run_st (A : Arr) (i e : Exp) (τ : State) :
    run (st A i e) τ = τ.store A (eval τ i) (eval τ e) := rfl

/-! ## One butterfly -/

theorem run_nttJ (pfx : String) (A : Arr) (o len s0 jj zeta : Nat) (π : State) (g : Poly)
    (hp : polyOf π A o = g) (hc : IsCoeffs π A o)
    (hs : π.get (pfx ++ "s") = (o + s0).toUInt64) (hj : π.get (pfx ++ "j") = jj.toUInt64)
    (hl : π.get (pfx ++ "len") = len.toUInt64) (hz : π.get (pfx ++ "z") = zeta.toUInt64)
    (hzq : zeta < q) (hb : s0 + jj + len < 256) (ho : o + 256 < 2 ^ 64) (hlen : 0 < len) :
    polyOf (run (nttJ pfx A) π) A o = bfF zeta len g (s0 + jj) ∧
    IsCoeffs (run (nttJ pfx A) π) A o ∧
    Frame π (run (nttJ pfx A) π) (bfVars pfx) A o := by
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
  obtain ⟨X, hXd⟩ : ∃ X, X = π.cell A (o + (s0 + jj + len)) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = π.cell A (o + (s0 + jj)) := ⟨_, rfl⟩
  have hX : X.toNat = g[s0 + jj + len]! := hXd ▸ cell_of_polyOf hp _ hb
  have hY : Y.toNat = g[s0 + jj]! := hYd ▸ cell_of_polyOf hp _ (by omega)
  have hXq : X.toNat < q := hXd ▸ hc _ hb
  have hYq : Y.toNat < q := hYd ▸ hc _ (by omega)
  have hZX : (zeta.toUInt64 * X).toNat = zeta * X.toNat := by
    rw [toNat_mul_lt _ _ (by rw [w_toNat _ hzq']; have := mul_lt_sq _ _ hzq hXq; omega),
      w_toNat _ hzq']
  obtain ⟨T, hTd⟩ : ∃ T, T = modqW (zeta.toUInt64 * X) := ⟨_, rfl⟩
  have hT : T.toNat = zeta * X.toNat % q := by
    rw [hTd, modqW_nat _ (by rw [hZX]; have := mul_lt_sq _ _ hzq hXq; omega), hZX]
  have hTq : T.toNat < q := by rw [hT]; exact Nat.mod_lt _ (by decide)
  simp only [q] at hXq hYq hTq
  have hY3 : (Y + 3329).toNat = Y.toNat + 3329 := toNat_add_lt _ _ (by simp; omega)
  have hU5 : (Y + 3329 - T).toNat = Y.toNat + 3329 - T.toNat := by
    rw [toNat_sub_le _ _ (by rw [hY3]; omega), hY3]
  have hU7 : (Y + T).toNat = Y.toNat + T.toNat := toNat_add_lt _ _ (by omega)
  have hV1 : (csubqW (Y + 3329 - T)).toNat = (Y.toNat + 3329 - T.toNat) % q := by
    rw [csubqW_nat _ (by rw [hU5]; simp only [q]; omega), hU5]
  have hV2 : (csubqW (Y + T)).toNat = (Y.toNat + T.toNat) % q := by
    rw [csubqW_nat _ (by rw [hU7]; simp only [q]; omega), hU7]
  -- the states
  have mx : pfx ++ "x" ∈ bfVars pfx := by simp [bfVars]
  have my : pfx ++ "y" ∈ bfVars pfx := by simp [bfVars]
  have mu : pfx ++ "u" ∈ bfVars pfx := by simp [bfVars]
  have mt : pfx ++ "t" ∈ bfVars pfx := by simp [bfVars]
  have ns : pfx ++ "s" ∉ bfVars pfx := by simp [bfVars]
  have nj : pfx ++ "j" ∉ bfVars pfx := by simp [bfVars]
  have nl : pfx ++ "len" ∉ bfVars pfx := by simp [bfVars]
  have nz : pfx ++ "z" ∉ bfVars pfx := by simp [bfVars]
  obtain ⟨π1, h1⟩ : ∃ π1, π1 = π.set (pfx ++ "x") X := ⟨_, rfl⟩
  obtain ⟨π2, h2⟩ : ∃ π2, π2 = π1.set (pfx ++ "y") Y := ⟨_, rfl⟩
  obtain ⟨π3, h3⟩ : ∃ π3, π3 = π2.set (pfx ++ "u") (zeta.toUInt64 * X) := ⟨_, rfl⟩
  obtain ⟨π4, h4⟩ : ∃ π4, π4 = π3.set (pfx ++ "t") T := ⟨_, rfl⟩
  obtain ⟨π5, h5⟩ : ∃ π5, π5 = π4.set (pfx ++ "u") (Y + 3329 - T) := ⟨_, rfl⟩
  obtain ⟨π6, h6⟩ : ∃ π6, π6 = π5.store A (o + (s0 + jj + len)).toUInt64 (csubqW (Y + 3329 - T)) :=
    ⟨_, rfl⟩
  obtain ⟨π7, h7⟩ : ∃ π7, π7 = π6.set (pfx ++ "u") (Y + T) := ⟨_, rfl⟩
  obtain ⟨π8, h8⟩ : ∃ π8, π8 = π7.store A (o + (s0 + jj)).toUInt64 (csubqW (Y + T)) := ⟨_, rfl⟩
  have F1 : Frame π π1 (bfVars pfx) A o := h1 ▸ Frame.set_var _ _ _ _ _ _ mx
  have F2 : Frame π π2 (bfVars pfx) A o := h2 ▸ F1.trans (Frame.set_var _ _ _ _ _ _ my)
  have F3 : Frame π π3 (bfVars pfx) A o := h3 ▸ F2.trans (Frame.set_var _ _ _ _ _ _ mu)
  have F4 : Frame π π4 (bfVars pfx) A o := h4 ▸ F3.trans (Frame.set_var _ _ _ _ _ _ mt)
  have F5 : Frame π π5 (bfVars pfx) A o := h5 ▸ F4.trans (Frame.set_var _ _ _ _ _ _ mu)
  have F6 : Frame π π6 (bfVars pfx) A o :=
    h6 ▸ F5.trans (Frame.store_in _ _ _ _ _ _ (by rw [nH]; omega))
  have F7 : Frame π π7 (bfVars pfx) A o := h7 ▸ F6.trans (Frame.set_var _ _ _ _ _ _ mu)
  have F8 : Frame π π8 (bfVars pfx) A o :=
    h8 ▸ F7.trans (Frame.store_in _ _ _ _ _ _ (by rw [nL]; omega))
  have e1 : run (ld (pfx ++ "x") A (v (pfx ++ "s") + v (pfx ++ "j") + v (pfx ++ "len"))) π = π1 := by
    rw [run_ld, iH π rfl rfl rfl, nH, h1, hXd]
  have e2 : run (ld (pfx ++ "y") A (v (pfx ++ "s") + v (pfx ++ "j"))) π1 = π2 := by
    rw [run_ld, iL π1 (F1.vars _ ns) (F1.vars _ nj), nL, h2, hYd, h1, State.cell_set]
  have v3 : eval π2 (v (pfx ++ "z") * v (pfx ++ "x")) = zeta.toUInt64 * X := by
    show π2.get _ * π2.get _ = _
    rw [F2.vars _ nz, hz, h2, State.get_set_ne _ _ _ _ (by sne), h1, State.get_set_self]
  have e3 : run (pfx ++ "u" ::= v (pfx ++ "z") * v (pfx ++ "x")) π2 = π3 := by
    rw [run_as, v3, h3]
  have v4 : eval π3 (modqE (v (pfx ++ "u"))) = T := by
    show modqW (π3.get _) = _
    rw [h3, State.get_set_self, hTd]
  have e4 : run (pfx ++ "t" ::= modqE (v (pfx ++ "u"))) π3 = π4 := by
    rw [run_as, v4, h4]
  have v5 : eval π4 (v (pfx ++ "y") + qE - v (pfx ++ "t")) = Y + 3329 - T := by
    show π4.get _ + 3329 - π4.get _ = _
    rw [h4, State.get_set_self, State.get_set_ne _ _ _ _ (by sne), h3,
      State.get_set_ne _ _ _ _ (by sne), h2, State.get_set_self]
  have e5 : run (pfx ++ "u" ::= v (pfx ++ "y") + qE - v (pfx ++ "t")) π4 = π5 := by
    rw [run_as, v5, h5]
  have v6 : eval π5 (csubqE (v (pfx ++ "u"))) = csubqW (Y + 3329 - T) := by
    show csubqW (π5.get _) = _
    rw [h5, State.get_set_self]
  have e6 : run (st A (v (pfx ++ "s") + v (pfx ++ "j") + v (pfx ++ "len"))
      (csubqE (v (pfx ++ "u")))) π5 = π6 := by
    rw [run_st, iH π5 (F5.vars _ ns) (F5.vars _ nj) (F5.vars _ nl), v6, h6]
  have v7 : eval π6 (v (pfx ++ "y") + v (pfx ++ "t")) = Y + T := by
    show π6.get _ + π6.get _ = _
    rw [h6, State.get_store, State.get_store, h5, State.get_set_ne _ _ _ _ (by sne),
      State.get_set_ne _ _ _ _ (by sne), h4, State.get_set_self, State.get_set_ne _ _ _ _ (by sne),
      h3, State.get_set_ne _ _ _ _ (by sne), h2, State.get_set_self]
  have e7 : run (pfx ++ "u" ::= v (pfx ++ "y") + v (pfx ++ "t")) π6 = π7 := by
    rw [run_as, v7, h7]
  have v8 : eval π7 (csubqE (v (pfx ++ "u"))) = csubqW (Y + T) := by
    show csubqW (π7.get _) = _
    rw [h7, State.get_set_self]
  have e8 : run (st A (v (pfx ++ "s") + v (pfx ++ "j")) (csubqE (v (pfx ++ "u")))) π7 = π8 := by
    rw [run_st, iL π7 (F7.vars _ ns) (F7.vars _ nj), v8, h8]
  have hrun : run (nttJ pfx A) π = π8 := by
    rw [nttJ, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
      run_block_cons, run_block_cons, e1, e2, e3, e4, e5, e6, e7]
    exact e8
  -- the polynomial
  have hpoly : polyOf π8 A o =
      ((g.set! (s0 + jj + len) (csubqW (Y + 3329 - T)).toNat).set! (s0 + jj)
        (csubqW (Y + T)).toNat) := by
    rw [h8, polyOf_store _ _ _ (s0 + jj) _ _ nL (by omega), h7, polyOf_set, h6,
      polyOf_store _ _ _ (s0 + jj + len) _ _ nH hb, h5, polyOf_set, h4, polyOf_set, h3,
      polyOf_set, h2, polyOf_set, h1, polyOf_set, hp]
  have hsz : g.size = 256 := by rw [← hp, size_polyOf]
  have hbf : polyOf π8 A o = bfF zeta len g (s0 + jj) := by
    rw [hpoly]
    unfold bfF
    rw [Array.getElem!_set!_ne _ _ _ _ (by omega), hV1, hV2, hT, hX, hY]
    rfl
  refine ⟨hrun ▸ hbf, hrun ▸ IsCoeffs_of_polyOf hbf ?_, hrun ▸ F8⟩
  exact bfF_lt _ _ _ _ hsz (by omega) (fun c hc' => hp ▸ polyOf_lt hc c hc')

theorem bf_sub_ntt (pfx : String) : ∀ x ∈ bfVars pfx, x ∈ nttVars pfx := by
  intro x hx
  simp only [bfVars, nttVars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> simp

theorem bf_sub_j (pfx : String) : ∀ x ∈ bfVars pfx, x ∈ jVars pfx := by
  intro x hx
  simp only [bfVars, jVars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> simp

/-! ## One block -/

/-- `Z` is not the polynomial's array, and the polynomial's offset reads no variable `nttS`
writes. -/
structure NttNames (pfx : String) (Z : Arr) (a : Loc) : Prop where
  zA : Z ≠ a.arr
  off : ∀ x ∈ a.off.vars, x ∉ nttVars pfx

theorem run_nttBk (pfx : String) (Z : Arr) (a : Loc) (hn : NttNames pfx Z a) (σ τ : State)
    (m k : Nat) (hm : m < 7) (hk : k < 2 ^ m) (g : Poly)
    (hF : Frame σ τ (nttVars pfx) a.arr (Loc.base σ a))
    (hp : polyOf τ a.arr (Loc.base σ a) = g) (hc : IsCoeffs τ a.arr (Loc.base σ a))
    (hl : τ.get (pfx ++ "l") = m.toUInt64)
    (hlen : τ.get (pfx ++ "len") = (128 / 2 ^ m).toUInt64)
    (hb : τ.get (pfx ++ "b") = k.toUInt64)
    (ho : Loc.base σ a + 256 < 2 ^ 64) (hz : ZetaIn σ Z) :
    Frame σ (run (nttBk pfx Z a) τ) (nttVars pfx) a.arr (Loc.base σ a) ∧
    polyOf (run (nttBk pfx Z a) τ) a.arr (Loc.base σ a) =
      blockF (zetaPow (bitRev7 (2 ^ m + k))) (128 / 2 ^ m) (2 * (128 / 2 ^ m) * k) g ∧
    IsCoeffs (run (nttBk pfx Z a) τ) a.arr (Loc.base σ a) ∧
    (run (nttBk pfx Z a) τ).get (pfx ++ "l") = m.toUInt64 ∧
    (run (nttBk pfx Z a) τ).get (pfx ++ "len") = (128 / 2 ^ m).toUInt64 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := layer_facts m hm
  generalize ho' : Loc.base σ a = o at hF hp hc ho ⊢
  generalize hlen' : 128 / 2 ^ m = len at f1 f3 f4 f5 f7 hlen ⊢
  have hk2 : 2 * len * k + 2 * len ≤ 256 := by
    have := Nat.mul_le_mul_left (2 * len) (show k + 1 ≤ 2 ^ m by omega)
    rw [Nat.mul_succ, f5] at this; exact this
  -- the zeta value
  have iz : eval τ (((1 : Exp) <<< v (pfx ++ "l")) + v (pfx ++ "b")) = (2 ^ m + k).toUInt64 := by
    show ((1 : Word) <<< τ.get _) + τ.get _ = _
    rw [hl, hb, f2, w_add]
  have hZv : τ.cell Z (2 ^ m + k) = (zetaPow (bitRev7 (2 ^ m + k))).toUInt64 := by
    rw [hF.cell_ne Z hn.zA, hz.get _ (by omega)]
  obtain ⟨τ1, h1⟩ : ∃ τ1, τ1 = τ.set (pfx ++ "z") (zetaPow (bitRev7 (2 ^ m + k))).toUInt64 :=
    ⟨_, rfl⟩
  have e1 : run (ld (pfx ++ "z") Z (((1 : Exp) <<< v (pfx ++ "l")) + v (pfx ++ "b"))) τ = τ1 := by
    rw [run_ld, iz, w_toNat _ (by omega), hZv, h1]
  have F1 : Frame σ τ1 (nttVars pfx) a.arr o :=
    h1 ▸ hF.trans (Frame.set_var _ _ _ _ _ _ (by simp [nttVars]))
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
  have F2 : Frame σ τ2 (nttVars pfx) a.arr o :=
    h2 ▸ F1.trans (Frame.set_var _ _ _ _ _ _ (by simp [nttVars]))
  have g2 : ∀ x, x ≠ pfx ++ "s" → x ≠ pfx ++ "z" → τ2.get x = τ.get x := fun x hx1 hx2 => by
    rw [h2, State.get_set_ne _ _ _ _ (Ne.symm hx1), h1, State.get_set_ne _ _ _ _ (Ne.symm hx2)]
  have p2 : polyOf τ2 a.arr o = g := by rw [h2, polyOf_set, h1, polyOf_set, hp]
  have c2 : IsCoeffs τ2 a.arr o := by rw [h2, h1]; exact hc
  -- the butterflies
  have hlen2 : eval τ2 (v (pfx ++ "len")) = len.toUInt64 := by
    show τ2.get _ = _; rw [g2 _ (by sne) (by sne), hlen]
  have key := run_forR (pfx ++ "j") (v (pfx ++ "len")) (nttJ pfx a.arr) τ2 len (by omega) hlen2
    (fun n π => Frame σ π (nttVars pfx) a.arr o ∧ Frame τ2 π (jVars pfx) a.arr o ∧
      polyOf π a.arr o =
        (List.range' (2 * len * k) n).foldl (bfF (zetaPow (bitRev7 (2 ^ m + k))) len) g ∧
      IsCoeffs π a.arr o)
    ⟨F2, Frame.refl _ _ _ _, p2, c2⟩
    (by
      intro n hn π ⟨G1, G2, G3, G4⟩
      obtain ⟨π0, h0⟩ : ∃ π0, π0 = π.set (pfx ++ "j") n.toUInt64 := ⟨_, rfl⟩
      rw [← h0]
      have G2' : Frame τ2 π0 (jVars pfx) a.arr o :=
        h0 ▸ G2.trans (Frame.set_var _ _ _ _ _ _ (by simp [jVars]))
      have G1' : Frame σ π0 (nttVars pfx) a.arr o :=
        h0 ▸ G1.trans (Frame.set_var _ _ _ _ _ _ (by simp [nttVars]))
      obtain ⟨r1, r2, r3⟩ := run_nttJ pfx a.arr o len (2 * len * k) n
        (zetaPow (bitRev7 (2 ^ m + k))) π0
        ((List.range' (2 * len * k) n).foldl (bfF (zetaPow (bitRev7 (2 ^ m + k))) len) g)
        (by rw [h0, polyOf_set]; exact G3) (by rw [h0]; exact G4)
        (by rw [G2'.vars _ (by simp [jVars]), h2, State.get_set_self])
        (by rw [h0, State.get_set_self])
        (by rw [G2'.vars _ (by simp [jVars]), g2 _ (by sne) (by sne), hlen])
        (by rw [G2'.vars _ (by simp [jVars]), h2, State.get_set_ne _ _ _ _ (by sne), h1,
          State.get_set_self])
        (zetaPow_lt _) (by omega) ho f7
      refine ⟨G1'.trans (r3.mono (bf_sub_ntt pfx)), G2'.trans (r3.mono (bf_sub_j pfx)), ?_, r2⟩
      rw [r1, List.range'_concat, List.foldl_append, Nat.one_mul]
      simp only [List.foldl_cons, List.foldl_nil])
  obtain ⟨K1, K2, K3, K4⟩ := key
  have hrun : run (nttBk pfx Z a) τ =
      run (forR (pfx ++ "j") 0 (v (pfx ++ "len")) (nttJ pfx a.arr)) τ2 := by
    rw [nttBk, run_block_cons, run_block_cons, e1, e2]; rfl
  rw [hrun]
  refine ⟨K1, K3, K4, ?_, ?_⟩
  · rw [K2.vars _ (by simp [jVars]), g2 _ (by sne) (by sne), hl]
  · rw [K2.vars _ (by simp [jVars]), g2 _ (by sne) (by sne), hlen]

/-! ## One layer -/

theorem run_nttLy (pfx : String) (Z : Arr) (a : Loc) (hn : NttNames pfx Z a) (σ τ : State)
    (m : Nat) (hm : m < 7) (g : Poly)
    (hF : Frame σ τ (nttVars pfx) a.arr (Loc.base σ a))
    (hp : polyOf τ a.arr (Loc.base σ a) = g) (hc : IsCoeffs τ a.arr (Loc.base σ a))
    (hl : τ.get (pfx ++ "l") = m.toUInt64)
    (ho : Loc.base σ a + 256 < 2 ^ 64) (hz : ZetaIn σ Z) :
    Frame σ (run (nttLy pfx Z a) τ) (nttVars pfx) a.arr (Loc.base σ a) ∧
    polyOf (run (nttLy pfx Z a) τ) a.arr (Loc.base σ a) = layerF (128 / 2 ^ m) (2 ^ m) g ∧
    IsCoeffs (run (nttLy pfx Z a) τ) a.arr (Loc.base σ a) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := layer_facts m hm
  obtain ⟨τ1, h1⟩ : ∃ τ1, τ1 = τ.set (pfx ++ "len") (128 / 2 ^ m).toUInt64 := ⟨_, rfl⟩
  have e1 : run (pfx ++ "len" ::= (128 : Exp) >>> v (pfx ++ "l")) τ = τ1 := by
    rw [run_as, h1]
    show τ.set _ ((128 : Word) >>> τ.get _) = _
    rw [hl, f1]
  have F1 : Frame σ τ1 (nttVars pfx) a.arr (Loc.base σ a) :=
    h1 ▸ hF.trans (Frame.set_var _ _ _ _ _ _ (by simp [nttVars]))
  have hb1 : eval τ1 ((1 : Exp) <<< v (pfx ++ "l")) = (2 ^ m).toUInt64 := by
    show (1 : Word) <<< τ1.get _ = _
    rw [h1, State.get_set_ne _ _ _ _ (by sne), hl, f2]
  have key := run_forR (pfx ++ "b") ((1 : Exp) <<< v (pfx ++ "l")) (nttBk pfx Z a) τ1 (2 ^ m)
    (by omega) hb1
    (fun k ρ => Frame σ ρ (nttVars pfx) a.arr (Loc.base σ a) ∧
      polyOf ρ a.arr (Loc.base σ a) = (List.range k).foldl
        (fun g blk => blockF (zetaPow (bitRev7 (2 ^ m + blk))) (128 / 2 ^ m)
          (2 * (128 / 2 ^ m) * blk) g) g ∧
      IsCoeffs ρ a.arr (Loc.base σ a) ∧ ρ.get (pfx ++ "l") = m.toUInt64 ∧
      ρ.get (pfx ++ "len") = (128 / 2 ^ m).toUInt64)
    ⟨F1, by rw [h1, polyOf_set, hp]; rfl, by rw [h1]; exact hc,
      by rw [h1, State.get_set_ne _ _ _ _ (by sne), hl], by rw [h1, State.get_set_self]⟩
    (by
      intro k hk ρ ⟨G1, G2, G3, G4, G5⟩
      obtain ⟨ρ0, h0⟩ : ∃ ρ0, ρ0 = ρ.set (pfx ++ "b") k.toUInt64 := ⟨_, rfl⟩
      rw [← h0]
      obtain ⟨r1, r2, r3, r4, r5⟩ := run_nttBk pfx Z a hn σ ρ0 m k hm hk
        ((List.range k).foldl (fun g blk => blockF (zetaPow (bitRev7 (2 ^ m + blk))) (128 / 2 ^ m)
          (2 * (128 / 2 ^ m) * blk) g) g)
        (h0 ▸ G1.trans (Frame.set_var _ _ _ _ _ _ (by simp [nttVars])))
        (by rw [h0, polyOf_set]; exact G2) (by rw [h0]; exact G3)
        (by rw [h0, State.get_set_ne _ _ _ _ (by sne), G4])
        (by rw [h0, State.get_set_ne _ _ _ _ (by sne), G5])
        (by rw [h0, State.get_set_self]) (ho) hz
      refine ⟨r1, ?_, r3, r4, r5⟩
      rw [r2, List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil])
  obtain ⟨K1, K2, K3, -, -⟩ := key
  have hrun : run (nttLy pfx Z a) τ =
      run (forR (pfx ++ "b") 0 ((1 : Exp) <<< v (pfx ++ "l")) (nttBk pfx Z a)) τ1 := by
    rw [nttLy, run_block_cons, e1]; rfl
  rw [hrun]
  refine ⟨K1, ?_, K3⟩
  rw [K2, layerF, f4]

/-! ## The NTT -/

/-- **Target 2.** `nttS pfx Z a` computes Algorithm 9 on the canonical polynomial at `a`, in
place, when `Z` holds the zeta table; it writes no other cell, array, or variable outside
`nttVars pfx`. -/
theorem run_nttS (pfx : String) (Z : Arr) (a : Loc) (hn : NttNames pfx Z a) (σ : State)
    (ho : Loc.base σ a + 256 < 2 ^ 64) (hc : IsCoeffs σ a.arr (Loc.base σ a)) (hz : ZetaIn σ Z) :
    polyOf (run (KemImpl.MLKEM.nttS pfx Z a) σ) a.arr (Loc.base σ a) =
      ntt (polyOf σ a.arr (Loc.base σ a)) ∧
    IsCoeffs (run (KemImpl.MLKEM.nttS pfx Z a) σ) a.arr (Loc.base σ a) ∧
    Frame σ (run (KemImpl.MLKEM.nttS pfx Z a) σ) (nttVars pfx) a.arr (Loc.base σ a) := by
  rw [nttS_eq]
  have key := run_forR (pfx ++ "l") 7 (nttLy pfx Z a) σ 7 (by decide) rfl
    (fun m τ => Frame σ τ (nttVars pfx) a.arr (Loc.base σ a) ∧
      polyOf τ a.arr (Loc.base σ a) = nttL m (polyOf σ a.arr (Loc.base σ a)) ∧
      IsCoeffs τ a.arr (Loc.base σ a))
    ⟨Frame.refl _ _ _ _, (nttL_zero _).symm, hc⟩
    (by
      intro m hm τ ⟨G1, G2, G3⟩
      obtain ⟨τ0, h0⟩ : ∃ τ0, τ0 = τ.set (pfx ++ "l") m.toUInt64 := ⟨_, rfl⟩
      rw [← h0]
      obtain ⟨r1, r2, r3⟩ := run_nttLy pfx Z a hn σ τ0 m hm
        (nttL m (polyOf σ a.arr (Loc.base σ a)))
        (h0 ▸ G1.trans (Frame.set_var _ _ _ _ _ _ (by simp [nttVars])))
        (by rw [h0, polyOf_set]; exact G2) (by rw [h0]; exact G3)
        (by rw [h0, State.get_set_self]) ho hz
      exact ⟨r1, by rw [r2, nttL_succ], r3⟩)
  obtain ⟨K1, K2, K3⟩ := key
  exact ⟨by rw [K2, ntt_eq_layers], K3, K1⟩

end KemImpl.Correct.PolyProof
