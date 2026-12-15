import KemImpl.Correct.KpkeSpec

/-!
# `prfCbdS`, `memEq` and `cmovArr`

`run_prfCbdS`: the polynomial for `N < cnt` at `dst + 256 N` is
`SamplePolyCBD_η(PRF_η(s, n0 + N))`, with coefficients below `q`, and no other cell of `dst`'s
array changes. `run_memEq`: the result is 1 when the two ranges agree, else 0.
`run_cmovArr`: the destination takes the source where the condition is 1, and keeps its cells
where it is 0.
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc addOff cst polyAt prfCbdS copyS shake256S cbdS)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base eval_addOff size_bytesOf
  bytesOf_get polyOf_get)

/-! ## prfCbdS -/

/-- The names `prfCbdS pfx hp hS η s n0 cnt dst` needs apart. -/
structure PrfNames (pfx hp : String) (hS : Arr) (η : Nat) (s dst : Loc) : Prop where
  copy : Codec.CopyNames (pfx ++ "p") ⟨pfx ++ "P", 0⟩ s
  sponge : Sponge.SpongeNames hp hS (pfx ++ "P") (pfx ++ "O") 0 0
  cbd : Codec.CbdNames (pfx ++ "c") η ⟨pfx ++ "O", 0⟩ (dst.plus (v (pfx ++ "i") <<< 8))
  iSp : pfx ++ "i" ∉ (shake256S hp hS (pfx ++ "P") 0 33 (pfx ++ "O") 0 (64 * η)).wv
  kSp : ∀ a ∈ [pfx ++ "P", dst.arr],
    a ∉ (shake256S hp hS (pfx ++ "P") 0 33 (pfx ++ "O") 0 (64 * η)).wa
  PD : pfx ++ "P" ≠ dst.arr
  sOff : s.off.vars = []
  dOff : dst.off.vars = []

theorem base_zero (τ : State) (A : Arr) : Loc.base τ (⟨A, 0⟩ : Loc) = 0 := rfl

theorem eval_zero_toNat (τ : State) : (eval τ (0 : Exp)).toNat = 0 := rfl

def prfBody (pfx hp : String) (hS : Arr) (η : Nat) (n0 : Nat) (dst : Loc) : Stmt := block [
  st (pfx ++ "P") 32 (v (pfx ++ "i") + cst n0),
  shake256S hp hS (pfx ++ "P") 0 33 (pfx ++ "O") 0 (64 * η),
  cbdS (pfx ++ "c") η ⟨pfx ++ "O", 0⟩ (dst.plus (v (pfx ++ "i") <<< 8))]

theorem prfCbdS_eq (pfx hp : String) (hS : Arr) (η : Nat) (s : Loc) (n0 cnt : Nat) (dst : Loc) :
    prfCbdS pfx hp hS η s n0 cnt dst = block [
      copyS (pfx ++ "p") ⟨pfx ++ "P", 0⟩ s 32,
      forR (pfx ++ "i") 0 (cst cnt) (prfBody pfx hp hS η n0 dst)] := rfl

/-- **prfCbdS**: `dst_N = SamplePolyCBD_η(PRF_η(s, n0 + N))` for `N < cnt`. -/
theorem run_prfCbdS (pfx hp : String) (hS : Arr) (η : Nat) (hη1 : 1 ≤ η) (hη : η ≤ 3) (s : Loc)
    (n0 cnt : Nat) (dst : Loc) (hn : PrfNames pfx hp hS η s dst) (σ : State)
    (hn0 : n0 + cnt ≤ 256) (hs : Loc.base σ s + 32 < 2 ^ 60)
    (hd : Loc.base σ dst + 256 * cnt < 2 ^ 60) (hsb : IsBytes σ s.arr (Loc.base σ s) 32) :
    (∀ N < cnt,
      polyOf (run (prfCbdS pfx hp hS η s n0 cnt dst) σ) dst.arr (Loc.base σ dst + 256 * N) =
        samplePolyCBD η (PRF η (bytesOf σ s.arr (Loc.base σ s) 32) (n0 + N).toUInt8) ∧
      IsCoeffs (run (prfCbdS pfx hp hS η s n0 cnt dst) σ) dst.arr (Loc.base σ dst + 256 * N)) ∧
    (∀ j, (j < Loc.base σ dst ∨ Loc.base σ dst + 256 * cnt ≤ j) →
      (run (prfCbdS pfx hp hS η s n0 cnt dst) σ).cell dst.arr j = σ.cell dst.arr j) := by
  obtain ⟨hcp, hsp, hcb, iSp, kSp, PD, sOff, dOff⟩ := hn
  rw [prfCbdS_eq, run_block_cons]
  obtain ⟨c1, -, -, c4⟩ := Codec.run_copyS (pfx ++ "p") ⟨pfx ++ "P", 0⟩ s 32 hcp σ (by omega)
    (by rw [base_zero]; omega)
  generalize hσ1 : run (copyS (pfx ++ "p") ⟨pfx ++ "P", 0⟩ s 32) σ = σ1 at c1 c4
  rw [base_zero] at c1
  have c1' : ∀ k < 32, σ1.cell (pfx ++ "P") k = σ.cell s.arr (Loc.base σ s + k) := by
    intro k hk; have := c1 k hk; rw [Nat.zero_add] at this; exact this
  clear c1
  have hdA : σ1.arr dst.arr = σ.arr dst.arr := c4 _ (Ne.symm PD)
  generalize hbs : Loc.base σ s = bs at *
  generalize hbd : Loc.base σ dst = bd at *
  let F : Nat → Poly := fun N =>
    samplePolyCBD η (PRF η (bytesOf σ s.arr bs 32) (n0 + N).toUInt8)
  have key := PolyProof.run_forR (pfx ++ "i") (cst cnt) (prfBody pfx hp hS η n0 dst) σ1 cnt
    (by omega) rfl
    (fun m τ => (∀ j < 32, τ.cell (pfx ++ "P") j = σ.cell s.arr (bs + j)) ∧
      (∀ N < m, polyOf τ dst.arr (bd + 256 * N) = F N ∧ IsCoeffs τ dst.arr (bd + 256 * N)) ∧
      (∀ j, (j < bd ∨ bd + 256 * m ≤ j) → τ.cell dst.arr j = σ.cell dst.arr j))
    ⟨fun j hj => c1' j hj, fun N hN => absurd hN (by omega),
      fun j _ => cell_of_arr hdA j⟩
    (by
      intro m hm τ ⟨I1, I2, I3⟩
      simp only [prfBody, run_block_cons, run_block_nil]
      generalize hτ0 : τ.set (pfx ++ "i") m.toUInt64 = τ0
      have g0 : τ0.get (pfx ++ "i") = m.toUInt64 := by rw [← hτ0, State.get_set_self]
      -- `P[32] := i + n0`
      have hst : run (st (pfx ++ "P") 32 (v (pfx ++ "i") + cst n0)) τ0 =
          τ0.store (pfx ++ "P") 32 (m + n0).toUInt64 := by
        show τ0.store _ _ (τ0.get (pfx ++ "i") + n0.toUInt64) = _
        rw [g0, w_add]; rfl
      rw [hst]
      generalize hτ1 : τ0.store (pfx ++ "P") 32 (m + n0).toUInt64 = τ1
      have p1 : ∀ j < 32, τ1.cell (pfx ++ "P") j = σ.cell s.arr (bs + j) := by
        intro j hj
        rw [← hτ1, State.cell_store_self, ite_eq_right (by intro h; simp at h; omega), ← hτ0,
          State.cell_set, I1 j hj]
      have p32 : τ1.cell (pfx ++ "P") 32 = (m + n0).toUInt64 := by
        rw [← hτ1, State.cell_store_self, ite_eq_left (by rfl)]
      have dA1 : ∀ j, τ1.cell dst.arr j = τ.cell dst.arr j := by
        intro j; rw [← hτ1, State.cell_store_ne _ _ _ _ _ _ PD, ← hτ0, State.cell_set]
      have g1 : τ1.get (pfx ++ "i") = m.toUInt64 := by rw [← hτ1, State.get_store, g0]
      have hb1 : IsBytes τ1 (pfx ++ "P") 0 33 := by
        intro j hj
        rw [Nat.zero_add]
        by_cases h32 : j < 32
        · rw [p1 j h32]; exact hsb j h32
        · rw [show j = 32 by omega, p32, w_toNat _ (by omega)]; omega
      have hby1 : bytesOf τ1 (pfx ++ "P") 0 33 =
          (bytesOf σ s.arr bs 32).push (n0 + m).toUInt8 := by
        have e32 : bytesOf τ1 (pfx ++ "P") 0 32 = bytesOf σ s.arr bs 32 :=
          bytesOf_congr' (fun i hi => by rw [Nat.zero_add, p1 i hi])
        rw [show (33 : Nat) = 32 + 1 from rfl, bytesOf_push, e32, Nat.zero_add, p32,
          toUInt8_toUInt64, Nat.add_comm m n0]
      -- SHAKE256
      obtain ⟨s1, s2, -, -, -⟩ := Sponge.run_shake256S hp hS (pfx ++ "P") 0 33 (pfx ++ "O") 0
        (64 * η) τ1 hsp (by omega) (by rw [eval_zero_toNat]; omega)
        (by rw [eval_zero_toNat]; omega) (by omega) (by rw [eval_zero_toNat]; exact hb1)
      simp only [eval_zero_toNat] at s1 s2
      rw [hby1] at s1
      generalize hτ2 : run (shake256S hp hS (pfx ++ "P") 0 33 (pfx ++ "O") 0 (64 * η)) τ1 = τ2
        at s1 s2
      have g2 : τ2.get (pfx ++ "i") = m.toUInt64 := by
        rw [← hτ2, run_get_of_not_mem _ _ iSp, g1]
      have pA2 : τ2.arr (pfx ++ "P") = τ1.arr (pfx ++ "P") := by
        rw [← hτ2]; exact run_arr_of_not_mem _ _ (kSp _ (by simp)) _
      have dA2 : τ2.arr dst.arr = τ1.arr dst.arr := by
        rw [← hτ2]; exact run_arr_of_not_mem _ _ (kSp _ (by simp)) _
      -- SamplePolyCBD
      have hbase : Loc.base τ2 (dst.plus (v (pfx ++ "i") <<< 8)) = bd + 256 * m := by
        rw [base_dst_shl τ2 dst (pfx ++ "i") m g2 (by omega)
          (by rw [base_const dst dOff σ, hbd]; have := Nat.mul_le_mul_left 256 (Nat.le_of_lt hm); omega),
          base_const dst dOff σ, hbd]
      obtain ⟨b1, b2, b3, b4⟩ := Codec.run_cbdS (pfx ++ "c") η hη ⟨pfx ++ "O", 0⟩
        (dst.plus (v (pfx ++ "i") <<< 8)) hcb τ2 (by rw [base_zero]; omega)
        (by rw [hbase]; have := Nat.mul_le_mul_left 256 (Nat.le_of_lt hm); omega)
        (by rw [base_zero]; exact s2)
      rw [hbase] at b1 b2 b3
      rw [base_zero, s1] at b1
      generalize run (cbdS (pfx ++ "c") η ⟨pfx ++ "O", 0⟩ (dst.plus (v (pfx ++ "i") <<< 8))) τ2
        = τ3 at b1 b2 b3 b4
      have b4' : ∀ a, a ≠ dst.arr → τ3.arr a = τ2.arr a := b4
      simp only [loc_plus_arr] at b1 b2 b3
      have dA3 : ∀ j, (j < bd + 256 * m ∨ bd + 256 * m + 256 ≤ j) →
          τ3.cell dst.arr j = τ.cell dst.arr j := by
        intro j hj; rw [b3 j hj, cell_of_arr dA2, dA1]
      refine ⟨fun j hj => ?_, fun N hN => ?_, fun j hj => ?_⟩
      · rw [cell_of_arr (b4' _ PD), cell_of_arr pA2, p1 j hj]
      · by_cases hNm : N < m
        · have hle : bd + 256 * N + 256 ≤ bd + 256 * m := by
            have := Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt hNm); rw [Nat.mul_succ] at this
            omega
          have hc : ∀ j, bd + 256 * N ≤ j → j < bd + 256 * N + 256 →
              τ3.cell dst.arr j = τ.cell dst.arr j := fun j _ h2 => dA3 j (Or.inl (by omega))
          rw [polyOf_congr_cells hc]
          exact ⟨(I2 N hNm).1, isCoeffs_congr_cells hc (I2 N hNm).2⟩
        · have : N = m := by omega
          subst this
          exact ⟨b1, b2⟩
      · rw [dA3 j (by rw [Nat.mul_succ] at hj; omega)]
        exact I3 j (by rw [Nat.mul_succ] at hj; omega))
  obtain ⟨-, K2, K3⟩ := key
  exact ⟨K2, K3⟩

/-! ## memEq -/

def memEqBody (pfx : String) (a b : Arr) : Stmt := block [
  ld (pfx ++ "x") a (v (pfx ++ "i")),
  ld (pfx ++ "y") b (v (pfx ++ "i")),
  (pfx ++ "acc") ::= v (pfx ++ "acc") ||| (v (pfx ++ "x") ^^^ v (pfx ++ "y"))]

theorem memEq_eq (pfx : String) (dst : Var) (a b : Arr) (n : Nat) :
    memEq pfx dst a b n = block [(pfx ++ "acc") ::= 0,
      forR (pfx ++ "i") 0 (.const n.toUInt64) (memEqBody pfx a b),
      dst ::= isZero (v (pfx ++ "acc"))] := rfl

theorem memEq_wa (pfx : String) (dst : Var) (a b : Arr) (n : Nat) :
    (memEq pfx dst a b n).wa = [] := by
  simp [memEq, Stmt.wa, Stmt.wa_block, forR, ld]

/-- **memEq**: `dst` is 1 when the first `n` cells of `a` and `b` agree, else 0. -/
theorem run_memEq (pfx : String) (dst : Var) (a b : Arr) (n : Nat) (hn : n < 2 ^ 64)
    (σ : State) :
    (run (memEq pfx dst a b n) σ).get dst =
      if (∀ j < n, σ.cell a j = σ.cell b j) then 1 else 0 := by
  have hxi : pfx ++ "x" ≠ pfx ++ "i" := by sne
  have hyi : pfx ++ "y" ≠ pfx ++ "i" := by sne
  have hyx : pfx ++ "y" ≠ pfx ++ "x" := by sne
  have hai : pfx ++ "acc" ≠ pfx ++ "i" := by sne
  have hax : pfx ++ "acc" ≠ pfx ++ "x" := by sne
  have hay : pfx ++ "acc" ≠ pfx ++ "y" := by sne
  rw [memEq_eq]
  simp only [run_block_cons, run_block_nil]
  generalize hτ0 : run ((pfx ++ "acc") ::= 0) σ = τ0
  have a0 : τ0.get (pfx ++ "acc") = 0 := by rw [← hτ0]; exact State.get_set_self _ _ _
  have r0 : ∀ c, τ0.arr c = σ.arr c := by intro c; rw [← hτ0]; rfl
  have key := PolyProof.run_forR (pfx ++ "i") (.const n.toUInt64) (memEqBody pfx a b) τ0 n hn rfl
    (fun m τ => (∀ c, τ.arr c = σ.arr c) ∧
      (τ.get (pfx ++ "acc") = 0 ↔ ∀ j < m, σ.cell a j = σ.cell b j))
    ⟨r0, by rw [a0]; exact ⟨fun _ j hj => absurd hj (by omega), fun _ => rfl⟩⟩
    (by
      intro m hm τ ⟨R, A⟩
      have hm' : m.toUInt64.toNat = m := w_toNat m (by omega)
      simp only [memEqBody, run_block_cons, run_block_nil, ld, run]
      generalize hτ1 : ((τ.set (pfx ++ "i") m.toUInt64).set (pfx ++ "x")
        ((τ.set (pfx ++ "i") m.toUInt64).load a
          (eval (τ.set (pfx ++ "i") m.toUInt64) (v (pfx ++ "i"))))) = τ1
      generalize hτ2 : τ1.set (pfx ++ "y") (τ1.load b (eval τ1 (v (pfx ++ "i")))) = τ2
      have gi1 : τ1.get (pfx ++ "i") = m.toUInt64 := by
        rw [← hτ1, State.get_set_ne _ _ _ _ hxi, State.get_set_self]
      have gx : τ2.get (pfx ++ "x") = σ.cell a m := by
        rw [← hτ2, State.get_set_ne _ _ _ _ hyx, ← hτ1, State.get_set_self, State.load_eq_cell]
        simp only [v_def, eval, State.get_set_self, hm', State.cell_set]
        exact cell_of_arr (R a) m
      have gy : τ2.get (pfx ++ "y") = σ.cell b m := by
        rw [← hτ2, State.get_set_self, State.load_eq_cell]
        simp only [v_def, eval, gi1, hm']
        rw [← hτ1]; simp only [State.cell_set]; exact cell_of_arr (R b) m
      have gacc : τ2.get (pfx ++ "acc") = τ.get (pfx ++ "acc") := by
        rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hay), ← hτ1,
          State.get_set_ne _ _ _ _ (Ne.symm hax), State.get_set_ne _ _ _ _ (Ne.symm hai)]
      have ar2 : ∀ c, τ2.arr c = τ.arr c := by intro c; rw [← hτ2, ← hτ1]; rfl
      refine ⟨fun c => by rw [State.arr_set, ar2, R], ?_⟩
      rw [State.get_set_self]
      show τ2.get (pfx ++ "acc") ||| (τ2.get (pfx ++ "x") ^^^ τ2.get (pfx ++ "y")) = 0 ↔ _
      rw [gacc, gx, gy, UInt64.or_eq_zero_iff, A, UInt64.xor_eq_zero_iff]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjm : j < m
        · exact h1 j hjm
        · rw [show j = m by omega]; exact h2
      · intro h
        exact ⟨fun j hj => h j (by omega), h m (by omega)⟩)
  obtain ⟨-, K⟩ := key
  generalize run (forR (pfx ++ "i") 0 (.const n.toUInt64) (memEqBody pfx a b)) τ0 = τ at K
  show (τ.set dst (eval τ (isZero (v (pfx ++ "acc"))))).get dst = _
  rw [State.get_set_self, Sponge.eval_isZero']
  show (if τ.get (pfx ++ "acc") = 0 then (1 : Word) else 0) = _
  by_cases h : ∀ j < n, σ.cell a j = σ.cell b j
  · rw [ite_eq_left (K.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (K.mp h')), ite_eq_right h]

/-- Bytes agree when their cells do. -/
theorem bytesOf_eq_iff (σ : State) (a b : Arr) (o p n : Nat) (ha : IsBytes σ a o n)
    (hb : IsBytes σ b p n) :
    bytesOf σ a o n = bytesOf σ b p n ↔ ∀ j < n, σ.cell a (o + j) = σ.cell b (p + j) := by
  constructor
  · intro h j hj
    have e := congrArg (fun B : ByteArray => B[j]!) h
    rw [bytesOf_get _ _ _ _ _ hj, bytesOf_get _ _ _ _ _ hj] at e
    have e2 := congrArg UInt8.toNat e
    rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (ha j hj),
      Nat.mod_eq_of_lt (hb j hj)] at e2
    exact UInt64.toNat_inj.mp e2
  · intro h
    exact (bytesOf_congr' (fun i hi => h i hi))

/-! ## cmovArr -/

def cmovBody (pfx : String) (dst src : Arr) : Stmt := block [
  ld (pfx ++ "x") dst (v (pfx ++ "i")),
  ld (pfx ++ "y") src (v (pfx ++ "i")),
  st dst (v (pfx ++ "i")) (select (v (pfx ++ "m")) (v (pfx ++ "y")) (v (pfx ++ "x")))]

theorem cmovArr_eq (pfx : String) (c : Exp) (dst src : Arr) (n : Nat) :
    cmovArr pfx c dst src n = block [(pfx ++ "m") ::= (0 : Exp) - c,
      forR (pfx ++ "i") 0 (.const n.toUInt64) (cmovBody pfx dst src)] := rfl

theorem cmovArr_wa (pfx : String) (c : Exp) (dst src : Arr) (n : Nat) :
    (cmovArr pfx c dst src n).wa = [dst] := by
  simp [cmovArr, Stmt.wa, Stmt.wa_block, forR, ld, st]

theorem select_ones (a b : UInt64) : b ^^^ ((0 - 1) &&& (a ^^^ b)) = a := by
  simp [UInt64.xor_comm a b, ← UInt64.xor_assoc]

theorem select_zero (a b : UInt64) : b ^^^ ((0 - 0) &&& (a ^^^ b)) = b := by simp

/-- **cmovArr**: for a condition `c ∈ {0, 1}`, the first `n` cells of `dst` become those of
`src` when `c = 1` and stay when `c = 0`; nothing else in memory changes. -/
theorem run_cmovArr (pfx : String) (c : Exp) (dst src : Arr) (n : Nat) (hn : n < 2 ^ 64)
    (hds : dst ≠ src) (σ : State) (hc : eval σ c = 0 ∨ eval σ c = 1) :
    (∀ j < n, (run (cmovArr pfx c dst src n) σ).cell dst j =
      if eval σ c = 1 then σ.cell src j else σ.cell dst j) ∧
    (∀ j, n ≤ j → (run (cmovArr pfx c dst src n) σ).cell dst j = σ.cell dst j) ∧
    (∀ a, a ≠ dst → (run (cmovArr pfx c dst src n) σ).arr a = σ.arr a) := by
  have hxi : pfx ++ "x" ≠ pfx ++ "i" := by sne
  have hyi : pfx ++ "y" ≠ pfx ++ "i" := by sne
  have hyx : pfx ++ "y" ≠ pfx ++ "x" := by sne
  have hmi : pfx ++ "m" ≠ pfx ++ "i" := by sne
  have hmx : pfx ++ "m" ≠ pfx ++ "x" := by sne
  have hmy : pfx ++ "m" ≠ pfx ++ "y" := by sne
  rw [cmovArr_eq]
  simp only [run_block_cons, run_block_nil]
  generalize hτ0 : run ((pfx ++ "m") ::= (0 : Exp) - c) σ = τ0
  have m0 : τ0.get (pfx ++ "m") = 0 - eval σ c := by
    rw [← hτ0]; exact State.get_set_self _ _ _
  have r0 : ∀ a, τ0.arr a = σ.arr a := by intro a; rw [← hτ0]; rfl
  have key := PolyProof.run_forR (pfx ++ "i") (.const n.toUInt64) (cmovBody pfx dst src) τ0 n hn rfl
    (fun m τ => τ.get (pfx ++ "m") = 0 - eval σ c ∧ (∀ a, a ≠ dst → τ.arr a = σ.arr a) ∧
      (∀ j < m, τ.cell dst j = if eval σ c = 1 then σ.cell src j else σ.cell dst j) ∧
      (∀ j, m ≤ j → τ.cell dst j = σ.cell dst j))
    ⟨m0, fun a _ => r0 a, fun j hj => absurd hj (by omega), fun j _ => cell_of_arr (r0 dst) j⟩
    (by
      intro m hm τ ⟨M, R, C1, C2⟩
      have hm' : m.toUInt64.toNat = m := w_toNat m (by omega)
      simp only [cmovBody, run_block_cons, run_block_nil, ld, st, run]
      generalize hτ1 : ((τ.set (pfx ++ "i") m.toUInt64).set (pfx ++ "x")
        ((τ.set (pfx ++ "i") m.toUInt64).load dst
          (eval (τ.set (pfx ++ "i") m.toUInt64) (v (pfx ++ "i"))))) = τ1
      generalize hτ2 : τ1.set (pfx ++ "y") (τ1.load src (eval τ1 (v (pfx ++ "i")))) = τ2
      have gi : τ2.get (pfx ++ "i") = m.toUInt64 := by
        rw [← hτ2, State.get_set_ne _ _ _ _ hyi, ← hτ1, State.get_set_ne _ _ _ _ hxi,
          State.get_set_self]
      have gi1 : τ1.get (pfx ++ "i") = m.toUInt64 := by
        rw [← hτ1, State.get_set_ne _ _ _ _ hxi, State.get_set_self]
      have gx : τ2.get (pfx ++ "x") = τ.cell dst m := by
        rw [← hτ2, State.get_set_ne _ _ _ _ hyx, ← hτ1, State.get_set_self,
          State.load_eq_cell]
        simp only [v_def, eval, State.get_set_self, hm']; rfl
      have gy : τ2.get (pfx ++ "y") = τ.cell src m := by
        rw [← hτ2, State.get_set_self, State.load_eq_cell]
        simp only [v_def, eval, gi1, hm']
        rw [← hτ1]; rfl
      have gm : τ2.get (pfx ++ "m") = 0 - eval σ c := by
        rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hmy), ← hτ1,
          State.get_set_ne _ _ _ _ (Ne.symm hmx), State.get_set_ne _ _ _ _ (Ne.symm hmi), M]
      have ar2 : ∀ a, τ2.arr a = τ.arr a := by intro a; rw [← hτ2, ← hτ1]; rfl
      have hidx : (eval τ2 (v (pfx ++ "i"))).toNat = m := by simp only [v_def, eval, gi, hm']
      have hval : eval τ2 (select (v (pfx ++ "m")) (v (pfx ++ "y")) (v (pfx ++ "x")))
          = if eval σ c = 1 then σ.cell src m else σ.cell dst m := by
        show τ2.get (pfx ++ "x") ^^^ (τ2.get (pfx ++ "m") &&&
          (τ2.get (pfx ++ "y") ^^^ τ2.get (pfx ++ "x"))) = _
        rw [gx, gy, gm, C2 m (Nat.le_refl m), cell_of_arr (R src (Ne.symm hds))]
        rcases hc with h | h <;> rw [h]
        · rw [ite_eq_right (by decide)]; exact select_zero _ _
        · rw [ite_eq_left rfl]; exact select_ones _ _
      refine ⟨by rw [State.get_store, gm], fun a ha => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [State.arr_store, ite_eq_right (Ne.symm ha), ar2, R a ha]
      · rw [State.cell_store_self, hidx]
        by_cases hjm : j = m
        · rw [ite_eq_left hjm, hjm, hval]
        · rw [ite_eq_right hjm, cell_of_arr (ar2 dst), C1 j (by omega)]
      · rw [State.cell_store_self, hidx, ite_eq_right (by omega), cell_of_arr (ar2 dst), C2 j (by omega)])
  obtain ⟨-, K2, K3, K4⟩ := key
  exact ⟨K3, K4, K2⟩

end KemImpl.Correct.KPKE
