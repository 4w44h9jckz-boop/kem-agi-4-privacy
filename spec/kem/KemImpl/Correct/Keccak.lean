import CT.Logic
import KemImpl.Keccak

/-!
# Keccak-f[1600] in the language computes FIPS 202's permutation

`run_keccakF`: for any prefix and state array whose names pass `KeccakNames` (a decidable
condition, settled by `decide` once the names are concrete strings), running
`KemImpl.Keccak.keccakF pfx S` leaves in cells 0–24 of `S` the lanes that
`KemSpec.Keccak.keccakF` computes from the lanes there before, and changes no other array but
its round-constant table.

The proof follows one round lane by lane (`roundL`): the spec's θ, ρ, π, χ and ι read each
lane at a fixed index (`theta_get` … `iota_get`), and the program's round is five blocks of
assignments to distinct variables (`CT.run_assigns`) and ι. Everything rests on Lean's three
standard axioms.
-/

namespace KemImpl.Correct.Keccak
open CT KemSpec.Keccak
open KemImpl.Keccak (lane rotlE round)

/-! ## One round, lane by lane -/

/-- θ's column parity `C[x]`. -/
def colC (a : Nat → UInt64) (x : Nat) : UInt64 :=
  a x ^^^ a (x + 5) ^^^ a (x + 10) ^^^ a (x + 15) ^^^ a (x + 20)

/-- θ's `D[x] = C[x − 1] ⊕ rot(C[x + 1], 1)`. -/
def colD (a : Nat → UInt64) (x : Nat) : UInt64 :=
  colC a ((x + 4) % 5) ^^^ rotl (colC a ((x + 1) % 5)) 1

def thetaL (a : Nat → UInt64) (i : Nat) : UInt64 := a i ^^^ colD a (i % 5)

/-- π's source: `A'[x, y] = A[(x + 3y) mod 5, x]`. -/
def piSrc (j : Nat) : Nat := idx (j % 5 + 3 * (j / 5)) (j % 5)

def rhoPiL (a : Nat → UInt64) (j : Nat) : UInt64 := rotl (thetaL a (piSrc j)) rhoOffsets[piSrc j]!

def chiL (a : Nat → UInt64) (i : Nat) : UInt64 :=
  rhoPiL a i ^^^ ((~~~rhoPiL a (idx (i % 5 + 1) (i / 5))) &&& rhoPiL a (idx (i % 5 + 2) (i / 5)))

/-- Lane `i` after one round with round constant `rc`. -/
def roundL (rc : UInt64) (a : Nat → UInt64) (i : Nat) : UInt64 :=
  if i = 0 then chiL a 0 ^^^ rc else chiL a i

theorem idx_lt (x y : Nat) : idx x y < 25 := by
  unfold idx; have := Nat.mod_lt x (show 5 > 0 by decide); have := Nat.mod_lt y (show 5 > 0 by decide)
  omega

theorem piSrc_lt (j : Nat) : piSrc j < 25 := idx_lt _ _

theorem getElem!_ofFn25 (f : Fin 25 → UInt64) (i : Nat) (h : i < 25) :
    (Array.ofFn f)[i]! = f ⟨i, h⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa using h)]; simp

/-! ### The spec's steps -/

theorem theta_get (s : Lanes) (i : Nat) (hi : i < 25) :
    (theta s)[i]! = thetaL (fun j => s[j]!) i := by
  have h4 : (i % 5 + 4) % 5 < 5 := Nat.mod_lt _ (by decide)
  have h1 : (i % 5 + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  unfold theta
  rw [getElem!_ofFn25 _ i hi]
  simp only [thetaL, colD, colC, idx, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h1]
  simp

theorem rho_get (a : Lanes) (i : Nat) (hi : i < 25) : (rho a)[i]! = rotl a[i]! rhoOffsets[i]! := by
  unfold rho; rw [getElem!_ofFn25 _ i hi]

theorem pi_get (a : Lanes) (j : Nat) (hj : j < 25) : (pi a)[j]! = a[piSrc j]! := by
  unfold pi; rw [getElem!_ofFn25 _ j hj]; rfl

theorem chi_get (a : Lanes) (i : Nat) (hi : i < 25) :
    (chi a)[i]! = a[i]! ^^^ ((~~~a[idx (i % 5 + 1) (i / 5)]!) &&& a[idx (i % 5 + 2) (i / 5)]!) := by
  unfold chi; rw [getElem!_ofFn25 _ i hi]

theorem iota_get (ir : Nat) (a : Lanes) (ha : a.size = 25) (i : Nat) (hi : i < 25) :
    (iota ir a)[i]! = if i = 0 then a[0]! ^^^ roundConstant ir else a[i]! := by
  unfold iota
  simp only [Array.set!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h0 : i = 0
  · subst h0; simp [ha]
  · simp [h0, Ne.symm h0]

theorem size_chi (a : Lanes) : (chi a).size = 25 := by simp [chi]

/-- The spec's round, lane by lane. -/
theorem round_get (ir : Nat) (s : Lanes) (i : Nat) (hi : i < 25) :
    (iota ir (chi (pi (rho (theta s)))))[i]! = roundL (roundConstant ir) (fun j => s[j]!) i := by
  have hp : ∀ j < 25, (pi (rho (theta s)))[j]! = rhoPiL (fun j => s[j]!) j := by
    intro j hj
    rw [pi_get _ j hj, rho_get _ _ (piSrc_lt j), theta_get _ _ (piSrc_lt j)]
    rfl
  rw [iota_get ir _ (size_chi _) i hi]
  unfold roundL
  by_cases h0 : i = 0
  · subst h0
    rw [ite_eq_left rfl, ite_eq_left rfl, chi_get _ 0 (by decide), hp 0 (by decide),
      hp _ (idx_lt _ _), hp _ (idx_lt _ _)]
    rfl
  · rw [ite_eq_right h0, ite_eq_right h0, chi_get _ i hi, hp i hi, hp _ (idx_lt _ _),
      hp _ (idx_lt _ _)]
    rfl

/-- The spec's 24 rounds as a fold. -/
def rounds (m : Nat) (s : Lanes) : Lanes :=
  (List.range m).foldl (fun s ir => iota ir (chi (pi (rho (theta s))))) s

theorem keccakF_eq_rounds (s : Lanes) : keccakF s = rounds 24 s := by
  simp [keccakF, rounds, List.range_eq_range']

theorem rounds_succ (m : Nat) (s : Lanes) :
    rounds (m + 1) s = iota m (chi (pi (rho (theta (rounds m s))))) := by
  simp [rounds, List.range_succ, List.foldl_append]

theorem size_rounds (m : Nat) (s : Lanes) (hs : s.size = 25) : (rounds m s).size = 25 := by
  induction m with
  | zero => exact hs
  | succ m _ => rw [rounds_succ]; simp [iota, chi]

theorem lanes_ext (a b : Lanes) (ha : a.size = 25) (hb : b.size = 25)
    (h : ∀ j < 25, a[j]! = b[j]!) : a = b := by
  apply Array.ext (by rw [ha, hb])
  intro j h1 h2
  have := h j (by omega)
  rwa [getElem!_pos a j h1, getElem!_pos b j h2] at this

/-- `roundL` reads only lanes 0–24. -/
theorem roundL_congr (rc : UInt64) (a b : Nat → UInt64) (h : ∀ j < 25, a j = b j) (i : Nat)
    (hi : i < 25) : roundL rc a i = roundL rc b i := by
  have hC : ∀ x < 5, colC a x = colC b x := fun x hx => by
    simp only [colC]
    rw [h x (by omega), h (x + 5) (by omega), h (x + 10) (by omega), h (x + 15) (by omega),
      h (x + 20) (by omega)]
  have hD : ∀ x, colD a x = colD b x := fun x => by
    simp only [colD]
    rw [hC _ (Nat.mod_lt _ (by decide)), hC _ (Nat.mod_lt _ (by decide))]
  have hR : ∀ j, rhoPiL a j = rhoPiL b j := fun j => by
    simp only [rhoPiL, thetaL]
    rw [h _ (piSrc_lt j), hD]
  have _ := hi
  simp only [roundL, chiL, hR]

/-! ## The program's round -/

theorem eval_rotlE (σ : State) (e : Exp) (n : Nat) : eval σ (rotlE e n) = rotl (eval σ e) n := by
  unfold rotlE rotl
  dsimp only
  split <;> rfl

def cN (pfx : String) (x : Nat) : Var := pfx ++ "c" ++ toString x
def dN (pfx : String) (x : Nat) : Var := pfx ++ "d" ++ toString x
def bN (pfx : String) (i : Nat) : Var := pfx ++ "b" ++ toString i
def rcV (pfx : String) : Var := pfx ++ "rc"

def E1 (pfx : String) (x : Nat) : Exp :=
  v (lane pfx x) ^^^ v (lane pfx (x + 5)) ^^^ v (lane pfx (x + 10)) ^^^ v (lane pfx (x + 15)) ^^^
    v (lane pfx (x + 20))
def E2 (pfx : String) (x : Nat) : Exp :=
  v (cN pfx ((x + 4) % 5)) ^^^ rotlE (v (cN pfx ((x + 1) % 5))) 1
def E3 (pfx : String) (i : Nat) : Exp := v (lane pfx i) ^^^ v (dN pfx (i % 5))
/-- ρ and π write `B[y, 2x + 3y]` from lane `(x, y)`. -/
def X4 (pfx : String) (i : Nat) : Var := bN pfx (idx (i / 5) (2 * (i % 5) + 3 * (i / 5)))
def E4 (pfx : String) (i : Nat) : Exp := rotlE (v (lane pfx i)) rhoOffsets[i]!
def E5 (pfx : String) (i : Nat) : Exp :=
  v (bN pfx i) ^^^ ((~~~v (bN pfx (idx (i % 5 + 1) (i / 5)))) &&& v (bN pfx (idx (i % 5 + 2) (i / 5))))

theorem run_round_split (pfx : String) (rc : Arr) (ir : Var) (σ : State) :
    run (round pfx rc ir) σ =
      run (block [ld (rcV pfx) rc (v ir), lane pfx 0 ::= v (lane pfx 0) ^^^ v (rcV pfx)])
        (run (assigns (lane pfx) (E5 pfx) 25) (run (assigns (X4 pfx) (E4 pfx) 25)
          (run (assigns (lane pfx) (E3 pfx) 25) (run (assigns (dN pfx) (E2 pfx) 5)
            (run (assigns (cN pfx) (E1 pfx) 5) σ))))) := by
  simp only [round, run_block_append]
  rfl

/-- The names one round needs apart: each block's targets distinct and not read after being
written, the column variables apart from the lanes, and the round-number variable `ir` apart
from everything the round writes. Every field is decidable: `names_ok` proves them for concrete
names. -/
structure RoundNames (pfx ir : String) : Prop where
  s1 : AssignsOK (cN pfx) (E1 pfx) 5
  s2 : AssignsOK (dN pfx) (E2 pfx) 5
  s3 : AssignsOK (lane pfx) (E3 pfx) 25
  s4 : AssignsOK (X4 pfx) (E4 pfx) 25
  s5 : AssignsOK (lane pfx) (E5 pfx) 25
  ca : ∀ x < 5, ∀ i < 25, cN pfx x ≠ lane pfx i
  da : ∀ x < 5, ∀ i < 25, dN pfx x ≠ lane pfx i
  ra : ∀ i < 25, rcV pfx ≠ lane pfx i
  ci : ∀ x < 5, cN pfx x ≠ ir
  di : ∀ x < 5, dN pfx x ≠ ir
  ai : ∀ i < 25, lane pfx i ≠ ir
  bi : ∀ i < 25, X4 pfx i ≠ ir

/-- ρ and π reach every `B` variable: `B[j]` comes from lane `piSrc j`. -/
theorem X4_piSrc : ∀ j < 25, idx (piSrc j / 5) (2 * (piSrc j % 5) + 3 * (piSrc j / 5)) = j := by
  decide

/-- One round of the program, on the lane variables: lane `i` becomes `roundL`, with the round
constant read from `rc` at the index in `ir`. -/
theorem run_round (pfx : String) (rc : Arr) (ir : Var) (hn : RoundNames pfx ir) (σ : State) :
    ∀ i < 25, (run (round pfx rc ir) σ).get (lane pfx i) =
      roundL (σ.cell rc (σ.get ir).toNat) (fun j => σ.get (lane pfx j)) i := by
  obtain ⟨n1, n2, n3, n4, n5, nca, nda, nrc, nc, nd, nl, nb⟩ := hn
  intro i hi
  rw [run_round_split]
  generalize hσ1 : run (assigns (cN pfx) (E1 pfx) 5) σ = σ1
  generalize hσ2 : run (assigns (dN pfx) (E2 pfx) 5) σ1 = σ2
  generalize hσ3 : run (assigns (lane pfx) (E3 pfx) 25) σ2 = σ3
  generalize hσ4 : run (assigns (X4 pfx) (E4 pfx) 25) σ3 = σ4
  generalize hσ5 : run (assigns (lane pfx) (E5 pfx) 25) σ4 = σ5
  obtain ⟨h1v, h1f, h1a⟩ := hσ1 ▸ run_assigns _ _ _ n1 σ
  obtain ⟨h2v, h2f, h2a⟩ := hσ2 ▸ run_assigns _ _ _ n2 σ1
  obtain ⟨h3v, h3f, h3a⟩ := hσ3 ▸ run_assigns _ _ _ n3 σ2
  obtain ⟨h4v, h4f, h4a⟩ := hσ4 ▸ run_assigns _ _ _ n4 σ3
  obtain ⟨h5v, h5f, h5a⟩ := hσ5 ▸ run_assigns _ _ _ n5 σ4
  let L := fun j => σ.get (lane pfx j)
  -- θ
  have f1 : ∀ x < 5, σ1.get (cN pfx x) = colC L x := fun x hx => h1v x hx
  have l2 : ∀ j < 25, σ2.get (lane pfx j) = L j := fun j hj => by
    rw [h2f _ (fun x hx => nda x hx j hj), h1f _ (fun x hx => nca x hx j hj)]
  have f2 : ∀ x < 5, σ2.get (dN pfx x) = colD L x := fun x hx => by
    rw [h2v x hx]
    simp only [E2, Exp.xor_def, v_def, eval, BinOp.apply, eval_rotlE]
    rw [f1 _ (Nat.mod_lt _ (by decide)), f1 _ (Nat.mod_lt _ (by decide))]
    rfl
  have f3 : ∀ j < 25, σ3.get (lane pfx j) = thetaL L j := fun j hj => by
    rw [h3v j hj]
    simp only [E3, Exp.xor_def, v_def, eval, BinOp.apply]
    rw [l2 j hj, f2 _ (Nat.mod_lt _ (by decide))]
    rfl
  -- ρ and π
  have f4 : ∀ j < 25, σ4.get (bN pfx j) = rhoPiL L j := fun j hj => by
    have e : X4 pfx (piSrc j) = bN pfx j := by unfold X4; rw [X4_piSrc j hj]
    rw [← e, h4v _ (piSrc_lt j)]
    simp only [E4, eval_rotlE, v_def, eval]
    rw [f3 _ (piSrc_lt j)]
    rfl
  -- χ
  have f5 : ∀ j < 25, σ5.get (lane pfx j) = chiL L j := fun j hj => by
    rw [h5v j hj]
    simp only [E5, Exp.xor_def, Exp.and_def, Exp.not_def, v_def, eval, BinOp.apply, UnOp.apply]
    rw [f4 j hj, f4 _ (idx_lt _ _), f4 _ (idx_lt _ _)]
    rfl
  -- the round number and the table are unchanged
  have hir : σ5.get ir = σ.get ir := by
    rw [h5f _ (fun j hj => nl j hj), h4f _ (fun j hj => nb j hj),
      h3f _ (fun j hj => nl j hj),
      h2f _ (fun x hx => nd x hx), h1f _ (fun x hx => nc x hx)]
  have hrc : ∀ j, σ5.cell rc j = σ.cell rc j := fun j => by
    unfold State.cell; rw [h5a, h4a, h3a, h2a, h1a]
  -- ι
  simp only [run_block_cons, run_block_nil, run, ld, Exp.xor_def, v_def, eval, BinOp.apply]
  have hne0 : rcV pfx ≠ lane pfx 0 := nrc 0 (by decide)
  rw [State.get_set_ne _ _ _ _ hne0, State.get_set_self, State.load_eq_cell, hir, hrc]
  unfold roundL
  by_cases h0 : i = 0
  · subst h0
    rw [State.get_set_self, ite_eq_left rfl, f5 0 (by decide)]
  · rw [State.get_set_ne _ _ _ _ (n5.1 0 (by decide) i hi (Ne.symm h0)),
      State.get_set_ne _ _ _ _ (nrc i hi), ite_eq_right h0, f5 i hi]

theorem wa_round (pfx : String) (rc : Arr) (ir : Var) : (round pfx rc ir).wa = [] := by
  simp [round, Stmt.wa_block, Stmt.wa, ld]

/-! ## The permutation -/

/-- The lanes in cells 0–24 of `S`. -/
def lanesOf (σ : State) (S : Arr) : Lanes := Array.ofFn (n := 25) fun j => σ.cell S j

structure KeccakNames (pfx S : String) : Prop where
  round : RoundNames pfx (pfx ++ "ir")
  rcS : pfx ++ "RC" ≠ S
  loads : LoadsOK (lane pfx) (fun i => .const i.toUInt64) 25

theorem keccakF_split (pfx : String) (S : Arr) (σ : State) :
    run (KemImpl.Keccak.keccakF pfx S) σ =
      run (stores S (fun i => .const i.toUInt64) (fun i => v (lane pfx i)) 25)
        (run (forR (pfx ++ "ir") 0 24 (round pfx (pfx ++ "RC") (pfx ++ "ir")))
          (run (loads (lane pfx) S (fun i => .const i.toUInt64) 25)
            (run (stores (pfx ++ "RC") (fun i => .const i.toUInt64)
              (fun i => .const (roundConstant i)) 24) σ))) := by
  simp only [KemImpl.Keccak.keccakF, run_block_append]
  rfl

theorem toNat_toUInt64_lt (k : Nat) (h : k < 2 ^ 64) : (k.toUInt64).toNat = k :=
  UInt64.toNat_ofNat_of_lt' h

/-- Keccak-f[1600] in the language: cells 0–24 of `S` end up holding the spec's permutation of
what they held; the rest of `S` and every array other than the round-constant table are
unchanged. -/
theorem run_keccakF (pfx : String) (S : Arr) (hn : KeccakNames pfx S) (σ : State) :
    lanesOf (run (KemImpl.Keccak.keccakF pfx S) σ) S = keccakF (lanesOf σ S) ∧
    (∀ j, 25 ≤ j → (run (KemImpl.Keccak.keccakF pfx S) σ).cell S j = σ.cell S j) ∧
    (∀ b, b ≠ S → b ≠ pfx ++ "RC" → (run (KemImpl.Keccak.keccakF pfx S) σ).arr b = σ.arr b) := by
  obtain ⟨nr, nS, nl⟩ := hn
  rw [keccakF_split]
  -- the table
  generalize hσ1 : run (stores (pfx ++ "RC") (fun i => .const i.toUInt64)
    (fun i => .const (roundConstant i)) 24) σ = σ1
  obtain ⟨t1, -, t3, -⟩ := hσ1 ▸ run_stores (pfx ++ "RC") (fun i => .const i.toUInt64)
    (fun i => .const (roundConstant i)) 24 σ (fun i hi j hj hij => by
      simp only [eval]
      rw [toNat_toUInt64_lt i (by omega), toNat_toUInt64_lt j (by omega)]; exact hij)
  have tab : ∀ r < 24, σ1.cell (pfx ++ "RC") r = roundConstant r := fun r hr => by
    have := t1 r hr
    simp only [eval] at this
    rwa [toNat_toUInt64_lt r (by omega)] at this
  have sS : σ1.arr S = σ.arr S := t3 S (Ne.symm nS)
  -- the loads
  generalize hσ2 : run (loads (lane pfx) S (fun i => .const i.toUInt64) 25) σ1 = σ2
  obtain ⟨l1, -, l3⟩ := hσ2 ▸ run_loads (lane pfx) S (fun i => .const i.toUInt64) 25 nl σ1
  have lanes2 : ∀ j < 25, σ2.get (lane pfx j) = (lanesOf σ S)[j]! := fun j hj => by
    rw [l1 j hj, lanesOf, getElem!_ofFn25 _ j hj]
    simp only [eval]
    rw [toNat_toUInt64_lt j (by omega)]
    unfold State.cell; rw [sS]
  -- the rounds
  generalize hσ3 : run (forR (pfx ++ "ir") 0 24 (round pfx (pfx ++ "RC") (pfx ++ "ir"))) σ2 = σ3
  have inv : (∀ j < 25, σ3.get (lane pfx j) = (rounds 24 (lanesOf σ S))[j]!) ∧
      ∀ b, σ3.arr b = σ2.arr b := by
    rw [← hσ3]
    simp only [forR, run_loop]
    have hit : iters (eval σ2 0) (eval σ2 24) = 24 := rfl
    rw [hit]
    refine runLoop_inv0 _ _ _ (fun m τ => (∀ j < 25, τ.get (lane pfx j) =
        (rounds m (lanesOf σ S))[j]!) ∧ ∀ b, τ.arr b = σ2.arr b) 24 σ2
      ⟨fun j hj => by rw [lanes2 j hj]; rfl, fun _ => rfl⟩ ?_
    intro m hm τ ⟨hτl, hτa⟩
    refine ⟨fun j hj => ?_, fun b => ?_⟩
    · rw [run_round pfx _ _ nr _ j hj, rounds_succ, round_get m _ j hj]
      have hirv : ((τ.set (pfx ++ "ir") (eval σ2 0 + m.toUInt64)).get (pfx ++ "ir")).toNat = m := by
        rw [State.get_set_self]
        show ((0 : UInt64) + m.toUInt64).toNat = m
        rw [UInt64.zero_add, toNat_toUInt64_lt m (by omega)]
      rw [hirv]
      have hcell : (τ.set (pfx ++ "ir") (eval σ2 0 + m.toUInt64)).cell (pfx ++ "RC") m =
          roundConstant m := by
        rw [State.cell_set]; unfold State.cell; rw [hτa, l3]; exact tab m hm
      rw [hcell]
      exact roundL_congr _ _ _ (fun j' hj' => by
        rw [State.get_set_ne _ _ _ _ (Ne.symm (nr.ai j' hj')), hτl j' hj']) j hj
    · rw [run_arr_of_not_mem _ _ (by rw [wa_round]; exact List.not_mem_nil), State.arr_set]
      exact hτa b
  -- the stores
  generalize hσ4 : run (stores S (fun i => .const i.toUInt64) (fun i => v (lane pfx i)) 25) σ3 = σ4
  obtain ⟨s1, s2, s3, -⟩ := hσ4 ▸ run_stores S (fun i => .const i.toUInt64)
    (fun i => v (lane pfx i)) 25 σ3 (fun i hi j hj hij => by
      simp only [eval]
      rw [toNat_toUInt64_lt i (by omega), toNat_toUInt64_lt j (by omega)]; exact hij)
  have sl : (lanesOf σ S).size = 25 := by simp [lanesOf]
  refine ⟨?_, fun j hj => ?_, fun b hb1 hb2 => ?_⟩
  · rw [keccakF_eq_rounds]
    apply lanes_ext _ _ (by simp [lanesOf]) (size_rounds 24 _ sl)
    intro j hj
    rw [lanesOf, getElem!_ofFn25 _ j hj]
    have := s1 j hj
    simp only [eval, v_def] at this
    rw [toNat_toUInt64_lt j (by omega)] at this
    rw [this, inv.1 j hj]
  · rw [s2 j (fun k hk => by simp only [eval]; rw [toNat_toUInt64_lt k (by omega)]; omega)]
    unfold State.cell; rw [inv.2, l3, sS]
  · rw [s3 b hb1, inv.2, l3, t3 b hb2]

end KemImpl.Correct.Keccak
