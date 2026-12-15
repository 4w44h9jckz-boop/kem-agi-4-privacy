import KemImpl.Correct.X25519Base

/-!
# X25519 correctness, part 2: the ladder
-/

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

/-! ## The spec's ladder as a fold -/

open KemSpec.X25519 (bits a24 cswap fadd fsub fmul fpow) in
/-- One iteration of the spec's ladder loop, on `(x_2, z_2, x_3, z_3, swap)`. -/
def lstep (k x1 : Nat) (s : Nat × Nat × Nat × Nat × Nat) (i : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let kt := (k >>> (bits - 1 - i)) &&& 1
  let sw := s.2.2.2.2 ^^^ kt
  let x2 := (cswap sw s.1 s.2.2.1).1
  let x3 := (cswap sw s.1 s.2.2.1).2
  let z2 := (cswap sw s.2.1 s.2.2.2.1).1
  let z3 := (cswap sw s.2.1 s.2.2.2.1).2
  let A := fadd x2 z2
  let AA := fmul A A
  let B := fsub x2 z2
  let BB := fmul B B
  let E := fsub AA BB
  let C := fadd x3 z3
  let D := fsub x3 z3
  let DA := fmul D A
  let CB := fmul C B
  (fmul AA BB, fmul E (fadd AA (fmul a24 E)), fmul (fadd DA CB) (fadd DA CB),
    fmul x1 (fmul (fsub DA CB) (fsub DA CB)), kt)

open KemSpec.X25519 (cswap fmul fpow p) in
/-- The spec's ladder after the loop. -/
def lfinal (s : Nat × Nat × Nat × Nat × Nat) : Nat :=
  fmul (cswap s.2.2.2.2 s.1 s.2.2.1).1 (fpow (cswap s.2.2.2.2 s.2.1 s.2.2.2.1).1 (p - 2))

open KemSpec.X25519 (ladder p) in
theorem ladder_eq (k u : Nat) :
    ladder k u = lfinal ((List.range 255).foldl (lstep k (u % p)) (1, 0, u % p, 1, 0)) := by
  unfold ladder
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, KemSpec.X25519.bits]
  simp only [show (255 - 0 + 1 - 1) / 1 = 255 from rfl, ← List.range_eq_range']
  simp only [pure_bind, Id.run_pure]
  have key : ∀ F : Nat × Nat × Nat × Nat × Nat → Nat → Nat × Nat × Nat × Nat × Nat,
      F = lstep k (u % p) →
      lfinal (List.foldl F (1, 0, u % p, 1, 0) (List.range 255)) =
        lfinal (List.foldl (lstep k (u % p)) (1, 0, u % p, 1, 0) (List.range 255)) := by
    intro F h; rw [h]
  refine key _ ?_
  funext b a
  rfl

/-- The spec's state after `m` iterations. -/
def S (kn x1 m : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (List.range m).foldl (lstep kn x1) (1, 0, x1, 1, 0)

theorem S_succ (kn x1 m : Nat) : S kn x1 (m + 1) = lstep kn x1 (S kn x1 m) m := by
  simp [S, List.range_succ, List.foldl_append]

/-! ## Statements that write no array -/

theorem wa_limbs (pfx f : String) (E : Nat → Exp) :
    (block (limbs.map fun i => L pfx f i ::= E i)).wa = [] := by
  simp [Stmt.wa_block, Stmt.wa]

theorem wa_carry (pfx f : String) : (carry pfx f f).wa = [] := by
  simp only [carry, Stmt.wa_block, List.flatMap_eq_nil_iff]
  intro s hs
  simp only [List.mem_flatMap] at hs
  obtain ⟨i, _, hs⟩ := hs
  unfold carryStep at hs
  split at hs <;>
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> rfl

theorem wa_mulLike (pfx dst : String) (E : Nat → Exp) :
    (block [block (limbs.map fun k => L pfx "t" k ::= E k), carry pfx "t" "t",
      carry pfx "t" "t", fcopy pfx dst "t"]).wa = [] := by
  simp only [Stmt.wa_block, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← Stmt.wa_block, wa_limbs, wa_carry, show (fcopy pfx dst "t").wa = [] from wa_limbs ..]
  rfl

@[simp] theorem wa_fadd (pfx d a b : String) : (fadd pfx d a b).wa = [] := wa_limbs ..
@[simp] theorem wa_fsub (pfx d a b : String) : (fsub pfx d a b).wa = [] := wa_limbs ..
@[simp] theorem wa_fcopy (pfx d a : String) : (fcopy pfx d a).wa = [] := wa_limbs ..
@[simp] theorem wa_fconst (pfx d : String) (n : Word) : (fconst pfx d n).wa = [] := wa_limbs ..
@[simp] theorem wa_fmul (pfx d a b : String) : (fmul pfx d a b).wa = [] := wa_mulLike ..
@[simp] theorem wa_fsq (pfx d a : String) : (fsq pfx d a).wa = [] := wa_mulLike ..
@[simp] theorem wa_fmulSmall (pfx d a : String) (n : Word) : (fmulSmall pfx d a n).wa = [] :=
  wa_mulLike ..
@[simp] theorem wa_cswap (pfx m a b : String) : (cswap pfx m a b).wa = [] := by
  simp only [cswap, Stmt.wa_block, List.flatMap_eq_nil_iff]
  intro s hs
  simp only [List.mem_flatMap, cswapLimb, List.mem_cons, List.mem_nil_iff, or_false] at hs
  obtain ⟨i, _, hs⟩ := hs
  rcases hs with rfl | rfl | rfl <;> rfl

theorem wa_ladderStep (pfx : String) : (ladderStep pfx).wa = [] := by
  simp [ladderStep, Stmt.wa_block, Stmt.wa, ld]

theorem arr_run_of_wa {s : Stmt} (h : s.wa = []) (σ : State) (a : Arr) : (run s σ).arr a = σ.arr a :=
  run_arr_of_not_mem s a (by rw [h]; exact List.not_mem_nil) σ

/-! ## Frame macros -/

/-- Carry an `EV` fact through a statement with a known write set. -/
macro "frE " w:term:max h:term:max : term =>
  `(EV.frame $w (by decide) (by decide) (by decide) $h)
/-- Carry an `ES` fact through a statement with a known write set. -/
macro "frS " w:term:max h:term:max : term =>
  `(ES.frame $w (by decide) (by decide) (by decide) $h)
/-- Carry a scalar's value through a statement with a known write set. -/
macro "frV " w:term:max h:term:max : term =>
  `(Eq.trans (Wr.getV $w _ (by decide) (by decide)) $h)

/-! ## One ladder step -/

/-- The loop invariant: the program's elements stand for the spec's state `s`. -/
structure LInv (pfx : String) (x1 : Nat) (A0 : Array Word) (s : Nat × Nat × Nat × Nat × Nat)
    (τ : State) : Prop where
  xa : EV τ pfx "xa" x1
  xb : EV τ pfx "xb" s.1
  zb : EV τ pfx "zb" s.2.1
  xc : EV τ pfx "xc" s.2.2.1
  zc : EV τ pfx "zc" s.2.2.2.1
  sw : τ.get (V pfx "sw") = s.2.2.2.2.toUInt64
  swb : s.2.2.2.2 = 0 ∨ s.2.2.2.2 = 1
  ks : τ.arr (V pfx "ks") = A0

theorem bt_facts : ∀ m < 255, (((254 : Word) - (0 + m.toUInt64)) >>> 3).toNat = (254 - m) / 8 ∧
    ((254 : Word) - (0 + m.toUInt64)) &&& 7 = ((254 - m) % 8).toUInt64 := by decide +kernel

theorem xor_toUInt64 (a b : Nat) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a.toUInt64 ^^^ b.toUInt64 = (a ^^^ b).toUInt64 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem xor_bit (a b : Nat) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a ^^^ b = 0 ∨ a ^^^ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem and_one_bit (x : Nat) : x &&& 1 = 0 ∨ x &&& 1 = 1 := by
  rw [Nat.and_one_is_mod]; omega

theorem EV.setV {σ : State} {pfx g : String} {v : Nat} {x : String} (hx : ND x) (w : Word)
    (h : EV σ pfx g v) : EV (σ.set (V pfx x) w) pfx g v :=
  h.congr (fun j _ => State.get_set_ne _ _ _ _ (fun e => L_ne_V hx pfx g j e.symm))

open KemSpec.X25519 (bits) in
theorem ladderStep_ok (pfx : String) (kn x1 : Nat) (A0 : Array Word)
    (hA : ∀ t < 255, (A0.getD (t / 8) 0 >>> (t % 8).toUInt64) &&& 1 = ((kn >>> t) &&& 1).toUInt64)
    (m : Nat) (hm : m < 255) (s : Nat × Nat × Nat × Nat × Nat) (τ : State)
    (h : LInv pfx x1 A0 s τ) :
    LInv pfx x1 A0 (lstep kn x1 s m) (run (ladderStep pfx) (τ.set (V pfx "i") (0 + m.toUInt64))) := by
  obtain ⟨X2, Z2, X3, Z3, SW⟩ := s
  obtain ⟨hxa, hxb, hzb, hxc, hzc, hsw, hswb, hks⟩ := h
  simp only at hxb hzb hxc hzc hsw hswb
  have hks' : (run (ladderStep pfx) (τ.set (V pfx "i") (0 + m.toUInt64))).arr (V pfx "ks") = A0 := by
    rw [arr_run_of_wa (wa_ladderStep pfx)]; exact hks
  have hktb := and_one_bit (kn >>> (bits - 1 - m))
  have hswb' := xor_bit SW _ hswb hktb
  suffices H :
      EV (run (ladderStep pfx) (τ.set (V pfx "i") (0 + m.toUInt64))) pfx "xa" x1 ∧
      EV (run (ladderStep pfx) (τ.set (V pfx "i") (0 + m.toUInt64))) pfx "xb"
        (lstep kn x1 (X2, Z2, X3, Z3, SW) m).1 ∧
      EV (run (ladderStep pfx) (τ.set (V pfx "i") (0 + m.toUInt64))) pfx "zb"
        (lstep kn x1 (X2, Z2, X3, Z3, SW) m).2.1 ∧
      EV (run (ladderStep pfx) (τ.set (V pfx "i") (0 + m.toUInt64))) pfx "xc"
        (lstep kn x1 (X2, Z2, X3, Z3, SW) m).2.2.1 ∧
      EV (run (ladderStep pfx) (τ.set (V pfx "i") (0 + m.toUInt64))) pfx "zc"
        (lstep kn x1 (X2, Z2, X3, Z3, SW) m).2.2.2.1 ∧
      (run (ladderStep pfx) (τ.set (V pfx "i") (0 + m.toUInt64))).get (V pfx "sw") =
        ((kn >>> (bits - 1 - m)) &&& 1).toUInt64 by
    exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2, hktb, hks'⟩
  -- the counter
  have hxa := hxa.setV (x := "i") (by decide) (0 + m.toUInt64)
  have hxb := hxb.setV (x := "i") (by decide) (0 + m.toUInt64)
  have hzb := hzb.setV (x := "i") (by decide) (0 + m.toUInt64)
  have hxc := hxc.setV (x := "i") (by decide) (0 + m.toUInt64)
  have hzc := hzc.setV (x := "i") (by decide) (0 + m.toUInt64)
  have hsw : (τ.set (V pfx "i") (0 + m.toUInt64)).get (V pfx "sw") = SW.toUInt64 := by
    rw [State.get_set_ne _ _ _ _ (V_ne_V (by decide) pfx)]; exact hsw
  have hi : (τ.set (V pfx "i") (0 + m.toUInt64)).get (V pfx "i") = 0 + m.toUInt64 :=
    State.get_set_self _ _ _
  have hcell : ∀ j, (τ.set (V pfx "i") (0 + m.toUInt64)).cell (V pfx "ks") j = A0.getD j 0 := by
    intro j; rw [State.cell_set]; unfold State.cell; rw [hks]
  generalize τ.set (V pfx "i") (0 + m.toUInt64) = σ at *
  rw [ladderStep]
  -- 1. bt := 254 - i
  rw [CT.run_block_cons]
  have hbt : (run (V pfx "bt" ::= (254 : Exp) - v (V pfx "i")) σ).get (V pfx "bt") =
      254 - (0 + m.toUInt64) := by
    rw [run_assign, State.get_set_self]; show (254 : Word) - σ.get (V pfx "i") = _; rw [hi]
  have hxa := frE (Wr.assign pfx "bt" ((254 : Exp) - v (V pfx "i"))) hxa
  have hxb := frE (Wr.assign pfx "bt" ((254 : Exp) - v (V pfx "i"))) hxb
  have hzb := frE (Wr.assign pfx "bt" ((254 : Exp) - v (V pfx "i"))) hzb
  have hxc := frE (Wr.assign pfx "bt" ((254 : Exp) - v (V pfx "i"))) hxc
  have hzc := frE (Wr.assign pfx "bt" ((254 : Exp) - v (V pfx "i"))) hzc
  have hsw := frV (Wr.assign pfx "bt" ((254 : Exp) - v (V pfx "i"))) hsw
  have hcell : ∀ j, (run (V pfx "bt" ::= (254 : Exp) - v (V pfx "i")) σ).cell (V pfx "ks") j =
      A0.getD j 0 := fun j => by rw [run_assign, State.cell_set]; exact hcell j
  generalize run (V pfx "bt" ::= (254 : Exp) - v (V pfx "i")) σ = σ at *
  -- 2. kb := ks[bt >> 3]
  rw [CT.run_block_cons]
  have hkb : (run (ld (V pfx "kb") (V pfx "ks") (v (V pfx "bt") >>> 3)) σ).get (V pfx "kb") =
      A0.getD ((254 - m) / 8) 0 := by
    show (σ.set (V pfx "kb") (σ.load (V pfx "ks") (σ.get (V pfx "bt") >>> 3))).get (V pfx "kb") = _
    rw [State.get_set_self, State.load_eq_cell, hcell, hbt, (bt_facts m hm).1]
  have hbt := frV (Wr.load pfx "kb" (V pfx "ks") (v (V pfx "bt") >>> 3)) hbt
  have hxa := frE (Wr.load pfx "kb" (V pfx "ks") (v (V pfx "bt") >>> 3)) hxa
  have hxb := frE (Wr.load pfx "kb" (V pfx "ks") (v (V pfx "bt") >>> 3)) hxb
  have hzb := frE (Wr.load pfx "kb" (V pfx "ks") (v (V pfx "bt") >>> 3)) hzb
  have hxc := frE (Wr.load pfx "kb" (V pfx "ks") (v (V pfx "bt") >>> 3)) hxc
  have hzc := frE (Wr.load pfx "kb" (V pfx "ks") (v (V pfx "bt") >>> 3)) hzc
  have hsw := frV (Wr.load pfx "kb" (V pfx "ks") (v (V pfx "bt") >>> 3)) hsw
  generalize run (ld (V pfx "kb") (V pfx "ks") (v (V pfx "bt") >>> 3)) σ = σ at *
  clear hcell
  -- 3. kt := (kb >> (bt & 7)) & 1
  rw [CT.run_block_cons]
  have hkt : (run (V pfx "kt" ::= (v (V pfx "kb") >>> (v (V pfx "bt") &&& 7)) &&& 1) σ).get
      (V pfx "kt") = ((kn >>> (bits - 1 - m)) &&& 1).toUInt64 := by
    rw [run_assign, State.get_set_self]
    show (σ.get (V pfx "kb") >>> (σ.get (V pfx "bt") &&& 7)) &&& 1 = _
    rw [hkb, hbt, (bt_facts m hm).2, hA (254 - m) (by omega)]
    rfl
  have hxa := frE (Wr.assign pfx "kt" ((v (V pfx "kb") >>> (v (V pfx "bt") &&& 7)) &&& 1)) hxa
  have hxb := frE (Wr.assign pfx "kt" ((v (V pfx "kb") >>> (v (V pfx "bt") &&& 7)) &&& 1)) hxb
  have hzb := frE (Wr.assign pfx "kt" ((v (V pfx "kb") >>> (v (V pfx "bt") &&& 7)) &&& 1)) hzb
  have hxc := frE (Wr.assign pfx "kt" ((v (V pfx "kb") >>> (v (V pfx "bt") &&& 7)) &&& 1)) hxc
  have hzc := frE (Wr.assign pfx "kt" ((v (V pfx "kb") >>> (v (V pfx "bt") &&& 7)) &&& 1)) hzc
  have hsw := frV (Wr.assign pfx "kt" ((v (V pfx "kb") >>> (v (V pfx "bt") &&& 7)) &&& 1)) hsw
  generalize run (V pfx "kt" ::= (v (V pfx "kb") >>> (v (V pfx "bt") &&& 7)) &&& 1) σ = σ at *
  clear hkb hbt
  -- 4. sw := sw ^ kt
  rw [CT.run_block_cons]
  have hsw4 : (run (V pfx "sw" ::= v (V pfx "sw") ^^^ v (V pfx "kt")) σ).get (V pfx "sw") =
      (SW ^^^ ((kn >>> (bits - 1 - m)) &&& 1)).toUInt64 := by
    rw [run_assign, State.get_set_self]
    show σ.get (V pfx "sw") ^^^ σ.get (V pfx "kt") = _
    rw [hsw, hkt, xor_toUInt64 _ _ hswb hktb]
  have hxa := frE (Wr.assign pfx "sw" (v (V pfx "sw") ^^^ v (V pfx "kt"))) hxa
  have hxb := frE (Wr.assign pfx "sw" (v (V pfx "sw") ^^^ v (V pfx "kt"))) hxb
  have hzb := frE (Wr.assign pfx "sw" (v (V pfx "sw") ^^^ v (V pfx "kt"))) hzb
  have hxc := frE (Wr.assign pfx "sw" (v (V pfx "sw") ^^^ v (V pfx "kt"))) hxc
  have hzc := frE (Wr.assign pfx "sw" (v (V pfx "sw") ^^^ v (V pfx "kt"))) hzc
  have hkt := frV (Wr.assign pfx "sw" (v (V pfx "sw") ^^^ v (V pfx "kt"))) hkt
  generalize run (V pfx "sw" ::= v (V pfx "sw") ^^^ v (V pfx "kt")) σ = σ at *
  clear hsw
  -- 5. m := 0 - sw
  rw [CT.run_block_cons]
  have hmm : (run (V pfx "m" ::= (0 : Exp) - v (V pfx "sw")) σ).get (V pfx "m") =
      0 - (SW ^^^ ((kn >>> (bits - 1 - m)) &&& 1)).toUInt64 := by
    rw [run_assign, State.get_set_self]
    show 0 - σ.get (V pfx "sw") = _
    rw [hsw4]
  have hxa := frE (Wr.assign pfx "m" ((0 : Exp) - v (V pfx "sw"))) hxa
  have hxb := frE (Wr.assign pfx "m" ((0 : Exp) - v (V pfx "sw"))) hxb
  have hzb := frE (Wr.assign pfx "m" ((0 : Exp) - v (V pfx "sw"))) hzb
  have hxc := frE (Wr.assign pfx "m" ((0 : Exp) - v (V pfx "sw"))) hxc
  have hzc := frE (Wr.assign pfx "m" ((0 : Exp) - v (V pfx "sw"))) hzc
  have hkt := frV (Wr.assign pfx "m" ((0 : Exp) - v (V pfx "sw"))) hkt
  generalize run (V pfx "m" ::= (0 : Exp) - v (V pfx "sw")) σ = σ at *
  clear hsw4
  -- 6. cswap x
  rw [CT.run_block_cons]
  obtain ⟨hxb6, hxc6⟩ := cswap_ok cswapNames_x hswb' hmm hxb hxc
  have hxa := frE (wr_cswap pfx "m" "xb" "xc") hxa
  have hzb := frE (wr_cswap pfx "m" "xb" "xc") hzb
  have hzc := frE (wr_cswap pfx "m" "xb" "xc") hzc
  have hkt := frV (wr_cswap pfx "m" "xb" "xc") hkt
  have hmm := frV (wr_cswap pfx "m" "xb" "xc") hmm
  generalize run (cswap pfx "m" "xb" "xc") σ = σ at *
  clear hxb hxc
  -- 7. cswap z
  rw [CT.run_block_cons]
  obtain ⟨hzb7, hzc7⟩ := cswap_ok cswapNames_z hswb' hmm hzb hzc
  have hxa := frE (wr_cswap pfx "m" "zb" "zc") hxa
  have hxb := frE (wr_cswap pfx "m" "zb" "zc") hxb6
  have hxc := frE (wr_cswap pfx "m" "zb" "zc") hxc6
  have hkt := frV (wr_cswap pfx "m" "zb" "zc") hkt
  generalize run (cswap pfx "m" "zb" "zc") σ = σ at *
  clear hzb hzc hxb6 hxc6 hmm
  -- 8. sw := kt
  rw [CT.run_block_cons]
  have hsw : (run (V pfx "sw" ::= v (V pfx "kt")) σ).get (V pfx "sw") =
      ((kn >>> (bits - 1 - m)) &&& 1).toUInt64 := by
    rw [run_assign, State.get_set_self]; exact hkt
  have hxa := frE (Wr.assign pfx "sw" (v (V pfx "kt"))) hxa
  have hxb := frE (Wr.assign pfx "sw" (v (V pfx "kt"))) hxb
  have hzb := frE (Wr.assign pfx "sw" (v (V pfx "kt"))) hzb7
  have hxc := frE (Wr.assign pfx "sw" (v (V pfx "kt"))) hxc
  have hzc := frE (Wr.assign pfx "sw" (v (V pfx "kt"))) hzc7
  generalize run (V pfx "sw" ::= v (V pfx "kt")) σ = σ at *
  clear hkt hzb7 hzc7
  -- 9. A := xb + zb
  rw [CT.run_block_cons]
  have hA9 := fadd_ok (pfx := pfx) (dst := "A") (by decide) (by decide) (by decide) hxb hzb
  have hxa := frE (wr_fadd pfx "A" "xb" "zb") hxa
  have hxb := frE (wr_fadd pfx "A" "xb" "zb") hxb
  have hzb := frE (wr_fadd pfx "A" "xb" "zb") hzb
  have hxc := frE (wr_fadd pfx "A" "xb" "zb") hxc
  have hzc := frE (wr_fadd pfx "A" "xb" "zb") hzc
  have hsw := frV (wr_fadd pfx "A" "xb" "zb") hsw
  generalize run (fadd pfx "A" "xb" "zb") σ = σ at *
  -- 10. AA := A^2
  rw [CT.run_block_cons]
  have hAA := fsq_ok (pfx := pfx) (dst := "AA") (by decide) hA9
  have hxa := frE (wr_fsq pfx "AA" "A") hxa
  have hxb := frE (wr_fsq pfx "AA" "A") hxb
  have hzb := frE (wr_fsq pfx "AA" "A") hzb
  have hxc := frE (wr_fsq pfx "AA" "A") hxc
  have hzc := frE (wr_fsq pfx "AA" "A") hzc
  have hA9 := frS (wr_fsq pfx "AA" "A") hA9
  have hsw := frV (wr_fsq pfx "AA" "A") hsw
  generalize run (fsq pfx "AA" "A") σ = σ at *
  -- 11. B := xb - zb
  rw [CT.run_block_cons]
  have hB := fsub_ok (pfx := pfx) (dst := "B") (by decide) (by decide) (by decide) hxb hzb
  have hxa := frE (wr_fsub pfx "B" "xb" "zb") hxa
  have hxc := frE (wr_fsub pfx "B" "xb" "zb") hxc
  have hzc := frE (wr_fsub pfx "B" "xb" "zb") hzc
  have hA9 := frS (wr_fsub pfx "B" "xb" "zb") hA9
  have hAA := frE (wr_fsub pfx "B" "xb" "zb") hAA
  have hsw := frV (wr_fsub pfx "B" "xb" "zb") hsw
  generalize run (fsub pfx "B" "xb" "zb") σ = σ at *
  clear hxb hzb
  -- 12. BB := B^2
  rw [CT.run_block_cons]
  have hBB := fsq_ok (pfx := pfx) (dst := "BB") (by decide) hB
  have hxa := frE (wr_fsq pfx "BB" "B") hxa
  have hxc := frE (wr_fsq pfx "BB" "B") hxc
  have hzc := frE (wr_fsq pfx "BB" "B") hzc
  have hA9 := frS (wr_fsq pfx "BB" "B") hA9
  have hAA := frE (wr_fsq pfx "BB" "B") hAA
  have hB := frS (wr_fsq pfx "BB" "B") hB
  have hsw := frV (wr_fsq pfx "BB" "B") hsw
  generalize run (fsq pfx "BB" "B") σ = σ at *
  -- 13. E := AA - BB
  rw [CT.run_block_cons]
  have hE := fsub_ok (pfx := pfx) (dst := "E") (by decide) (by decide) (by decide) hAA hBB
  have hxa := frE (wr_fsub pfx "E" "AA" "BB") hxa
  have hxc := frE (wr_fsub pfx "E" "AA" "BB") hxc
  have hzc := frE (wr_fsub pfx "E" "AA" "BB") hzc
  have hA9 := frS (wr_fsub pfx "E" "AA" "BB") hA9
  have hAA := frE (wr_fsub pfx "E" "AA" "BB") hAA
  have hB := frS (wr_fsub pfx "E" "AA" "BB") hB
  have hBB := frE (wr_fsub pfx "E" "AA" "BB") hBB
  have hsw := frV (wr_fsub pfx "E" "AA" "BB") hsw
  generalize run (fsub pfx "E" "AA" "BB") σ = σ at *
  -- 14. C := xc + zc
  rw [CT.run_block_cons]
  have hC := fadd_ok (pfx := pfx) (dst := "C") (by decide) (by decide) (by decide) hxc hzc
  have hxa := frE (wr_fadd pfx "C" "xc" "zc") hxa
  have hxc := frE (wr_fadd pfx "C" "xc" "zc") hxc
  have hzc := frE (wr_fadd pfx "C" "xc" "zc") hzc
  have hA9 := frS (wr_fadd pfx "C" "xc" "zc") hA9
  have hAA := frE (wr_fadd pfx "C" "xc" "zc") hAA
  have hB := frS (wr_fadd pfx "C" "xc" "zc") hB
  have hBB := frE (wr_fadd pfx "C" "xc" "zc") hBB
  have hE := frS (wr_fadd pfx "C" "xc" "zc") hE
  have hsw := frV (wr_fadd pfx "C" "xc" "zc") hsw
  generalize run (fadd pfx "C" "xc" "zc") σ = σ at *
  -- 15. D := xc - zc
  rw [CT.run_block_cons]
  have hD := fsub_ok (pfx := pfx) (dst := "D") (by decide) (by decide) (by decide) hxc hzc
  have hxa := frE (wr_fsub pfx "D" "xc" "zc") hxa
  have hA9 := frS (wr_fsub pfx "D" "xc" "zc") hA9
  have hAA := frE (wr_fsub pfx "D" "xc" "zc") hAA
  have hB := frS (wr_fsub pfx "D" "xc" "zc") hB
  have hBB := frE (wr_fsub pfx "D" "xc" "zc") hBB
  have hE := frS (wr_fsub pfx "D" "xc" "zc") hE
  have hC := frS (wr_fsub pfx "D" "xc" "zc") hC
  have hsw := frV (wr_fsub pfx "D" "xc" "zc") hsw
  generalize run (fsub pfx "D" "xc" "zc") σ = σ at *
  clear hxc hzc
  -- 16. DA := D * A
  rw [CT.run_block_cons]
  have hDA := fmul_ok (pfx := pfx) (dst := "DA") (by decide) hD hA9
  have hxa := frE (wr_fmul pfx "DA" "D" "A") hxa
  have hAA := frE (wr_fmul pfx "DA" "D" "A") hAA
  have hB := frS (wr_fmul pfx "DA" "D" "A") hB
  have hBB := frE (wr_fmul pfx "DA" "D" "A") hBB
  have hE := frS (wr_fmul pfx "DA" "D" "A") hE
  have hC := frS (wr_fmul pfx "DA" "D" "A") hC
  have hsw := frV (wr_fmul pfx "DA" "D" "A") hsw
  generalize run (fmul pfx "DA" "D" "A") σ = σ at *
  clear hD hA9
  -- 17. CB := C * B
  rw [CT.run_block_cons]
  have hCB := fmul_ok (pfx := pfx) (dst := "CB") (by decide) hC hB
  have hxa := frE (wr_fmul pfx "CB" "C" "B") hxa
  have hAA := frE (wr_fmul pfx "CB" "C" "B") hAA
  have hBB := frE (wr_fmul pfx "CB" "C" "B") hBB
  have hE := frS (wr_fmul pfx "CB" "C" "B") hE
  have hDA := frE (wr_fmul pfx "CB" "C" "B") hDA
  have hsw := frV (wr_fmul pfx "CB" "C" "B") hsw
  generalize run (fmul pfx "CB" "C" "B") σ = σ at *
  clear hC hB
  -- 18. S := DA + CB
  rw [CT.run_block_cons]
  have hS := fadd_ok (pfx := pfx) (dst := "S") (by decide) (by decide) (by decide) hDA hCB
  have hxa := frE (wr_fadd pfx "S" "DA" "CB") hxa
  have hAA := frE (wr_fadd pfx "S" "DA" "CB") hAA
  have hBB := frE (wr_fadd pfx "S" "DA" "CB") hBB
  have hE := frS (wr_fadd pfx "S" "DA" "CB") hE
  have hDA := frE (wr_fadd pfx "S" "DA" "CB") hDA
  have hCB := frE (wr_fadd pfx "S" "DA" "CB") hCB
  have hsw := frV (wr_fadd pfx "S" "DA" "CB") hsw
  generalize run (fadd pfx "S" "DA" "CB") σ = σ at *
  -- 19. xc := S^2
  rw [CT.run_block_cons]
  have hxc := fsq_ok (pfx := pfx) (dst := "xc") (by decide) hS
  have hxa := frE (wr_fsq pfx "xc" "S") hxa
  have hAA := frE (wr_fsq pfx "xc" "S") hAA
  have hBB := frE (wr_fsq pfx "xc" "S") hBB
  have hE := frS (wr_fsq pfx "xc" "S") hE
  have hDA := frE (wr_fsq pfx "xc" "S") hDA
  have hCB := frE (wr_fsq pfx "xc" "S") hCB
  have hsw := frV (wr_fsq pfx "xc" "S") hsw
  generalize run (fsq pfx "xc" "S") σ = σ at *
  clear hS
  -- 20. S := DA - CB
  rw [CT.run_block_cons]
  have hS := fsub_ok (pfx := pfx) (dst := "S") (by decide) (by decide) (by decide) hDA hCB
  have hxa := frE (wr_fsub pfx "S" "DA" "CB") hxa
  have hAA := frE (wr_fsub pfx "S" "DA" "CB") hAA
  have hBB := frE (wr_fsub pfx "S" "DA" "CB") hBB
  have hE := frS (wr_fsub pfx "S" "DA" "CB") hE
  have hxc := frE (wr_fsub pfx "S" "DA" "CB") hxc
  have hsw := frV (wr_fsub pfx "S" "DA" "CB") hsw
  generalize run (fsub pfx "S" "DA" "CB") σ = σ at *
  clear hDA hCB
  -- 21. S := S^2
  rw [CT.run_block_cons]
  have hS2 := fsq_ok (pfx := pfx) (dst := "S") (by decide) hS
  have hxa := frE (wr_fsq pfx "S" "S") hxa
  have hAA := frE (wr_fsq pfx "S" "S") hAA
  have hBB := frE (wr_fsq pfx "S" "S") hBB
  have hE := frS (wr_fsq pfx "S" "S") hE
  have hxc := frE (wr_fsq pfx "S" "S") hxc
  have hsw := frV (wr_fsq pfx "S" "S") hsw
  generalize run (fsq pfx "S" "S") σ = σ at *
  clear hS
  -- 22. zc := xa * S
  rw [CT.run_block_cons]
  have hzc := fmul_ok (pfx := pfx) (dst := "zc") (by decide) hxa.es hS2.es
  have hxa := frE (wr_fmul pfx "zc" "xa" "S") hxa
  have hAA := frE (wr_fmul pfx "zc" "xa" "S") hAA
  have hBB := frE (wr_fmul pfx "zc" "xa" "S") hBB
  have hE := frS (wr_fmul pfx "zc" "xa" "S") hE
  have hxc := frE (wr_fmul pfx "zc" "xa" "S") hxc
  have hsw := frV (wr_fmul pfx "zc" "xa" "S") hsw
  generalize run (fmul pfx "zc" "xa" "S") σ = σ at *
  clear hS2
  -- 23. xb := AA * BB
  rw [CT.run_block_cons]
  have hxb := fmul_ok (pfx := pfx) (dst := "xb") (by decide) hAA.es hBB.es
  have hxa := frE (wr_fmul pfx "xb" "AA" "BB") hxa
  have hAA := frE (wr_fmul pfx "xb" "AA" "BB") hAA
  have hE := frS (wr_fmul pfx "xb" "AA" "BB") hE
  have hxc := frE (wr_fmul pfx "xb" "AA" "BB") hxc
  have hzc := frE (wr_fmul pfx "xb" "AA" "BB") hzc
  have hsw := frV (wr_fmul pfx "xb" "AA" "BB") hsw
  generalize run (fmul pfx "xb" "AA" "BB") σ = σ at *
  clear hBB
  -- 24. S := a24 * E
  rw [CT.run_block_cons]
  have hS := fmulSmall_ok (pfx := pfx) (dst := "S") (by decide) (KemSpec.X25519.a24.toUInt64)
    (by decide) hE
  have hxa := frE (wr_fmulSmall pfx "S" "E" (KemSpec.X25519.a24.toUInt64)) hxa
  have hAA := frE (wr_fmulSmall pfx "S" "E" (KemSpec.X25519.a24.toUInt64)) hAA
  have hE := frS (wr_fmulSmall pfx "S" "E" (KemSpec.X25519.a24.toUInt64)) hE
  have hxc := frE (wr_fmulSmall pfx "S" "E" (KemSpec.X25519.a24.toUInt64)) hxc
  have hzc := frE (wr_fmulSmall pfx "S" "E" (KemSpec.X25519.a24.toUInt64)) hzc
  have hxb := frE (wr_fmulSmall pfx "S" "E" (KemSpec.X25519.a24.toUInt64)) hxb
  have hsw := frV (wr_fmulSmall pfx "S" "E" (KemSpec.X25519.a24.toUInt64)) hsw
  generalize run (fmulSmall pfx "S" "E" (KemSpec.X25519.a24.toUInt64)) σ = σ at *
  -- 25. S := AA + S
  rw [CT.run_block_cons]
  have hS25 := fadd_ok (pfx := pfx) (dst := "S") (by decide) (by decide) (by decide) hAA hS
  have hxa := frE (wr_fadd pfx "S" "AA" "S") hxa
  have hE := frS (wr_fadd pfx "S" "AA" "S") hE
  have hxc := frE (wr_fadd pfx "S" "AA" "S") hxc
  have hzc := frE (wr_fadd pfx "S" "AA" "S") hzc
  have hxb := frE (wr_fadd pfx "S" "AA" "S") hxb
  have hsw := frV (wr_fadd pfx "S" "AA" "S") hsw
  generalize run (fadd pfx "S" "AA" "S") σ = σ at *
  clear hS hAA
  -- 26. zb := E * S
  have hzb := fmul_ok (pfx := pfx) (dst := "zb") (by decide) hE hS25
  have hxa := frE (wr_fmul pfx "zb" "E" "S") hxa
  have hxc := frE (wr_fmul pfx "zb" "E" "S") hxc
  have hzc := frE (wr_fmul pfx "zb" "E" "S") hzc
  have hxb := frE (wr_fmul pfx "zb" "E" "S") hxb
  have hsw := frV (wr_fmul pfx "zb" "E" "S") hsw
  have e : KemSpec.X25519.a24.toUInt64.toNat = KemSpec.X25519.a24 := by decide
  rw [e] at hzb
  exact ⟨hxa, hxb, hzb, hxc, hzc, hsw⟩

end KemImpl.Correct.X25519Proof

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

theorem iters_255 : iters 0 255 = 255 := by decide

/-- The 255-step ladder loop. -/
theorem ladder_loop (pfx : String) (kn x1 : Nat) (A0 : Array Word)
    (hA : ∀ t < 255, (A0.getD (t / 8) 0 >>> (t % 8).toUInt64) &&& 1 = ((kn >>> t) &&& 1).toUInt64)
    (σ : State) (h0 : LInv pfx x1 A0 (S kn x1 0) σ) :
    LInv pfx x1 A0 (S kn x1 255) (run (forR (V pfx "i") 0 255 (ladderStep pfx)) σ) := by
  rw [forR, run_loop]
  show LInv pfx x1 A0 (S kn x1 255) (runLoop (run (ladderStep pfx)) (V pfx "i") 0 (iters 0 255) 0 σ)
  rw [iters_255]
  exact runLoop_inv0 (run (ladderStep pfx)) (V pfx "i") 0
    (fun m τ => LInv pfx x1 A0 (S kn x1 m) τ) 255 σ h0
    (fun m hm τ hτ => by
      show LInv pfx x1 A0 (S kn x1 (m + 1)) _
      rw [S_succ]
      exact ladderStep_ok pfx kn x1 A0 hA m hm _ τ hτ)

end KemImpl.Correct.X25519Proof
