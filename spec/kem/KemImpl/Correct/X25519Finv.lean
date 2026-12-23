import KemImpl.Correct.X25519Ladder

/-!
# X25519 correctness, part 3: inversion
-/

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

/-! ## The spec's `fpow` -/

theorem forIn_ite_foldl (c : Nat → Bool) (f g : Nat → Nat → Nat) :
    ∀ (l : List Nat) (init : Nat),
    (forIn (m := Id) l init (fun i s => if c i = true then pure (ForInStep.yield (f s i))
      else pure (ForInStep.yield (g s i)))) =
    pure (l.foldl (fun s i => if c i = true then f s i else g s i) init) := by
  intro l
  induction l with
  | nil => intro init; rfl
  | cons a l ih =>
    intro init
    rw [List.forIn_cons, List.foldl_cons]
    by_cases h : c a = true
    · simp only [h, ite_true]; exact ih _
    · simp only [h]; exact ih _

open KemSpec.X25519 (fpow fmul) in
theorem fpow_foldl (x e : Nat) : fpow x e = (List.range 256).foldl
    (fun r i => if e.testBit (255 - i) = true then fmul (fmul r r) x else fmul r r) 1 := by
  unfold fpow
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show (256 - 0 + 1 - 1) / 1 = 256 from rfl, ← List.range_eq_range']
  rw [forIn_ite_foldl (fun i => e.testBit (255 - i)) (fun s _ => fmul (fmul s s) x)
    (fun s _ => fmul s s)]
  rfl

/-- `z^e mod p` -/
def pw (z e : Nat) : Nat := z ^ e % KemSpec.X25519.p

theorem fmul_pw (z a b : Nat) : KemSpec.X25519.fmul (pw z a) (pw z b) = pw z (a + b) := by
  unfold KemSpec.X25519.fmul pw; rw [← Nat.mul_mod, ← Nat.pow_add]

theorem fmul_pw_x (z a : Nat) : KemSpec.X25519.fmul (pw z a) z = pw z (a + 1) := by
  unfold KemSpec.X25519.fmul pw
  rw [Nat.pow_succ, Nat.mul_mod (z ^ a % _), Nat.mod_mod, ← Nat.mul_mod]

theorem pw_one (z : Nat) (hz : z < KemSpec.X25519.p) : pw z 1 = z := by
  unfold pw; rw [Nat.pow_one, Nat.mod_eq_of_lt hz]

/-- `fpow x e = x^e mod p` for `e < 2^256`. -/
theorem fpow_eq (x e : Nat) (he : e < 2 ^ 256) : KemSpec.X25519.fpow x e = pw x e := by
  rw [fpow_foldl]
  have key : ∀ n ≤ 256, (List.range n).foldl (fun r i => if e.testBit (255 - i) = true then
      KemSpec.X25519.fmul (KemSpec.X25519.fmul r r) x else KemSpec.X25519.fmul r r) 1 =
      pw x (e / 2 ^ (256 - n)) := by
    intro n hn
    induction n with
    | zero =>
      rw [Nat.div_eq_of_lt (by simpa using he)]
      show 1 = x ^ 0 % KemSpec.X25519.p
      rw [Nat.pow_zero]; decide
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hk : 256 - n = (255 - n) + 1 := by omega
      have hk' : 256 - (n + 1) = 255 - n := by omega
      simp only [hk, hk']
      generalize 255 - n = k
      have hq : e / 2 ^ k = (e / 2 ^ (k + 1) + e / 2 ^ (k + 1)) + e / 2 ^ k % 2 := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hb : e / 2 ^ k % 2 = 1
      · simp only [hb, decide_true, ite_true]
        rw [fmul_pw, fmul_pw_x, hq, hb]
      · simp only [hb, decide_false, Bool.false_eq_true, ite_false]
        have h0 : e / 2 ^ k % 2 = 0 := by omega
        rw [fmul_pw, hq, h0]; rfl
  rw [key 256 (Nat.le_refl _)]
  simp

/-! ## Squaring runs -/

theorem wr_fsqN (pfx a : String) (n : Nat) : Wr (fsqN pfx a n) pfx (mulW a) ["j"] :=
  Wr.loop ((wr_fsq pfx a a).mono (W' := mulW a) (Sc' := ["j"]) (by simp) (by simp)) "j" rfl
    (by simp)

@[simp] theorem wa_fsqN (pfx a : String) (n : Nat) : (fsqN pfx a n).wa = [] := by
  simp [fsqN, forR, Stmt.wa]

theorem fsqN_ok {pfx a : String} (ha : ND a ∧ a ∉ tmps) (n : Nat) (hn : n < 2 ^ 64) {σ : State}
    {z e : Nat} (h : EV σ pfx a (pw z e)) : EV (run (fsqN pfx a n) σ) pfx a (pw z (e * 2 ^ n)) := by
  rw [fsqN, forR, run_loop]
  show EV (runLoop (run (fsq pfx a a)) (V pfx "j") 0 (iters 0 n.toUInt64) 0 σ) pfx a _
  rw [iters_const n hn]
  exact runLoop_inv0 (run (fsq pfx a a)) (V pfx "j") 0 (fun m τ => EV τ pfx a (pw z (e * 2 ^ m)))
    n σ (by rw [Nat.pow_zero, Nat.mul_one]; exact h)
    (fun m _ τ hτ => by
      have h1 := hτ.setV (x := "j") (by decide) (0 + m.toUInt64)
      have h2 := fsq_ok (pfx := pfx) (dst := a) ⟨ha.1, ha.1, ha.2, ha.2⟩ h1.es
      show EV _ pfx a (pw z (e * 2 ^ (m + 1)))
      rw [fmul_pw] at h2
      rwa [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two])

/-! ## The addition chain -/

theorem wr_finv (pfx : String) :
    Wr (finv pfx "zi" "zb") pfx ["ia", "ib", "ic", "id", "t", "u", "w", "z", "y", "zi"] ["j"] := by
  apply Wr.blk
  intro s hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | with_reducible refine (wr_fsq _ _ _).mono ?_ ?_
  | with_reducible refine (wr_fmul _ _ _ _).mono ?_ ?_
  | with_reducible refine (wr_fcopy _ _ _).mono ?_ ?_
  | with_reducible refine (wr_fsqN _ _ _).mono ?_ ?_
  all_goals simp

@[simp] theorem wa_finv (pfx d z : String) : (finv pfx d z).wa = [] := by
  simp [finv, Stmt.wa_block]

theorem finv_ok (pfx : String) {σ : State} {x : Nat} (h : EV σ pfx "zb" x) :
    EV (run (finv pfx "zi" "zb") σ) pfx "zi" (pw x (KemSpec.X25519.p - 2)) := by
  have hx : x < KemSpec.X25519.p := h.2 ▸ val_lt σ pfx "zb"
  have hz : EV σ pfx "zb" (pw x 1) := by rw [pw_one x hx]; exact h
  clear h
  rw [finv]
  -- 1
  rw [CT.run_block_cons]
  have ha := fsq_ok (pfx := pfx) (dst := "ia") (by decide) hz.es
  have hz := frE (wr_fsq pfx "ia" "zb") hz
  rw [fmul_pw] at ha
  generalize run (fsq pfx "ia" "zb") σ = σ at *
  -- 2
  rw [CT.run_block_cons]
  have hb := fcopy_ok (pfx := pfx) (dst := "ib") (by decide) (by decide) ha
  have hz := frE (wr_fcopy pfx "ib" "ia") hz
  have ha := frE (wr_fcopy pfx "ib" "ia") ha
  generalize run (fcopy pfx "ib" "ia") σ = σ at *
  -- 3
  rw [CT.run_block_cons]
  have hb := fsqN_ok (pfx := pfx) (a := "ib") (by decide) 2 (by decide) hb
  have hz := frE (wr_fsqN pfx "ib" 2) hz
  have ha := frE (wr_fsqN pfx "ib" 2) ha
  generalize run (fsqN pfx "ib" 2) σ = σ at *
  -- 4
  rw [CT.run_block_cons]
  have hb := fmul_ok (pfx := pfx) (dst := "ib") (by decide) hb.es hz.es
  have ha := frE (wr_fmul pfx "ib" "ib" "zb") ha
  rw [fmul_pw] at hb
  generalize run (fmul pfx "ib" "ib" "zb") σ = σ at *
  clear hz
  -- 5
  rw [CT.run_block_cons]
  have ha := fmul_ok (pfx := pfx) (dst := "ia") (by decide) ha.es hb.es
  have hb := frE (wr_fmul pfx "ia" "ia" "ib") hb
  rw [fmul_pw] at ha
  generalize run (fmul pfx "ia" "ia" "ib") σ = σ at *
  -- 6
  rw [CT.run_block_cons]
  have hc := fsq_ok (pfx := pfx) (dst := "ic") (by decide) ha.es
  have ha := frE (wr_fsq pfx "ic" "ia") ha
  have hb := frE (wr_fsq pfx "ic" "ia") hb
  rw [fmul_pw] at hc
  generalize run (fsq pfx "ic" "ia") σ = σ at *
  -- 7
  rw [CT.run_block_cons]
  have hb := fmul_ok (pfx := pfx) (dst := "ib") (by decide) hc.es hb.es
  have ha := frE (wr_fmul pfx "ib" "ic" "ib") ha
  rw [fmul_pw] at hb
  generalize run (fmul pfx "ib" "ic" "ib") σ = σ at *
  clear hc
  -- 8
  rw [CT.run_block_cons]
  have hc := fcopy_ok (pfx := pfx) (dst := "ic") (by decide) (by decide) hb
  have ha := frE (wr_fcopy pfx "ic" "ib") ha
  have hb := frE (wr_fcopy pfx "ic" "ib") hb
  generalize run (fcopy pfx "ic" "ib") σ = σ at *
  -- 9
  rw [CT.run_block_cons]
  have hc := fsqN_ok (pfx := pfx) (a := "ic") (by decide) 5 (by decide) hc
  have ha := frE (wr_fsqN pfx "ic" 5) ha
  have hb := frE (wr_fsqN pfx "ic" 5) hb
  generalize run (fsqN pfx "ic" 5) σ = σ at *
  -- 10
  rw [CT.run_block_cons]
  have hb := fmul_ok (pfx := pfx) (dst := "ib") (by decide) hc.es hb.es
  have ha := frE (wr_fmul pfx "ib" "ic" "ib") ha
  rw [fmul_pw] at hb
  generalize run (fmul pfx "ib" "ic" "ib") σ = σ at *
  clear hc
  -- 11
  rw [CT.run_block_cons]
  have hc := fcopy_ok (pfx := pfx) (dst := "ic") (by decide) (by decide) hb
  have ha := frE (wr_fcopy pfx "ic" "ib") ha
  have hb := frE (wr_fcopy pfx "ic" "ib") hb
  generalize run (fcopy pfx "ic" "ib") σ = σ at *
  -- 12
  rw [CT.run_block_cons]
  have hc := fsqN_ok (pfx := pfx) (a := "ic") (by decide) 10 (by decide) hc
  have ha := frE (wr_fsqN pfx "ic" 10) ha
  have hb := frE (wr_fsqN pfx "ic" 10) hb
  generalize run (fsqN pfx "ic" 10) σ = σ at *
  -- 13
  rw [CT.run_block_cons]
  have hc := fmul_ok (pfx := pfx) (dst := "ic") (by decide) hc.es hb.es
  have ha := frE (wr_fmul pfx "ic" "ic" "ib") ha
  have hb := frE (wr_fmul pfx "ic" "ic" "ib") hb
  rw [fmul_pw] at hc
  generalize run (fmul pfx "ic" "ic" "ib") σ = σ at *
  -- 14
  rw [CT.run_block_cons]
  have hd := fcopy_ok (pfx := pfx) (dst := "id") (by decide) (by decide) hc
  have ha := frE (wr_fcopy pfx "id" "ic") ha
  have hb := frE (wr_fcopy pfx "id" "ic") hb
  have hc := frE (wr_fcopy pfx "id" "ic") hc
  generalize run (fcopy pfx "id" "ic") σ = σ at *
  -- 15
  rw [CT.run_block_cons]
  have hd := fsqN_ok (pfx := pfx) (a := "id") (by decide) 20 (by decide) hd
  have ha := frE (wr_fsqN pfx "id" 20) ha
  have hb := frE (wr_fsqN pfx "id" 20) hb
  have hc := frE (wr_fsqN pfx "id" 20) hc
  generalize run (fsqN pfx "id" 20) σ = σ at *
  -- 16
  rw [CT.run_block_cons]
  have hc := fmul_ok (pfx := pfx) (dst := "ic") (by decide) hd.es hc.es
  have ha := frE (wr_fmul pfx "ic" "id" "ic") ha
  have hb := frE (wr_fmul pfx "ic" "id" "ic") hb
  rw [fmul_pw] at hc
  generalize run (fmul pfx "ic" "id" "ic") σ = σ at *
  clear hd
  -- 17
  rw [CT.run_block_cons]
  have hc := fsqN_ok (pfx := pfx) (a := "ic") (by decide) 10 (by decide) hc
  have ha := frE (wr_fsqN pfx "ic" 10) ha
  have hb := frE (wr_fsqN pfx "ic" 10) hb
  generalize run (fsqN pfx "ic" 10) σ = σ at *
  -- 18
  rw [CT.run_block_cons]
  have hb := fmul_ok (pfx := pfx) (dst := "ib") (by decide) hc.es hb.es
  have ha := frE (wr_fmul pfx "ib" "ic" "ib") ha
  rw [fmul_pw] at hb
  generalize run (fmul pfx "ib" "ic" "ib") σ = σ at *
  clear hc
  -- 19
  rw [CT.run_block_cons]
  have hc := fcopy_ok (pfx := pfx) (dst := "ic") (by decide) (by decide) hb
  have ha := frE (wr_fcopy pfx "ic" "ib") ha
  have hb := frE (wr_fcopy pfx "ic" "ib") hb
  generalize run (fcopy pfx "ic" "ib") σ = σ at *
  -- 20
  rw [CT.run_block_cons]
  have hc := fsqN_ok (pfx := pfx) (a := "ic") (by decide) 50 (by decide) hc
  have ha := frE (wr_fsqN pfx "ic" 50) ha
  have hb := frE (wr_fsqN pfx "ic" 50) hb
  generalize run (fsqN pfx "ic" 50) σ = σ at *
  -- 21
  rw [CT.run_block_cons]
  have hc := fmul_ok (pfx := pfx) (dst := "ic") (by decide) hc.es hb.es
  have ha := frE (wr_fmul pfx "ic" "ic" "ib") ha
  have hb := frE (wr_fmul pfx "ic" "ic" "ib") hb
  rw [fmul_pw] at hc
  generalize run (fmul pfx "ic" "ic" "ib") σ = σ at *
  -- 22
  rw [CT.run_block_cons]
  have hd := fcopy_ok (pfx := pfx) (dst := "id") (by decide) (by decide) hc
  have ha := frE (wr_fcopy pfx "id" "ic") ha
  have hb := frE (wr_fcopy pfx "id" "ic") hb
  have hc := frE (wr_fcopy pfx "id" "ic") hc
  generalize run (fcopy pfx "id" "ic") σ = σ at *
  -- 23
  rw [CT.run_block_cons]
  have hd := fsqN_ok (pfx := pfx) (a := "id") (by decide) 100 (by decide) hd
  have ha := frE (wr_fsqN pfx "id" 100) ha
  have hb := frE (wr_fsqN pfx "id" 100) hb
  have hc := frE (wr_fsqN pfx "id" 100) hc
  generalize run (fsqN pfx "id" 100) σ = σ at *
  -- 24
  rw [CT.run_block_cons]
  have hc := fmul_ok (pfx := pfx) (dst := "ic") (by decide) hd.es hc.es
  have ha := frE (wr_fmul pfx "ic" "id" "ic") ha
  have hb := frE (wr_fmul pfx "ic" "id" "ic") hb
  rw [fmul_pw] at hc
  generalize run (fmul pfx "ic" "id" "ic") σ = σ at *
  clear hd
  -- 25
  rw [CT.run_block_cons]
  have hc := fsqN_ok (pfx := pfx) (a := "ic") (by decide) 50 (by decide) hc
  have ha := frE (wr_fsqN pfx "ic" 50) ha
  have hb := frE (wr_fsqN pfx "ic" 50) hb
  generalize run (fsqN pfx "ic" 50) σ = σ at *
  -- 26
  rw [CT.run_block_cons]
  have hb := fmul_ok (pfx := pfx) (dst := "ib") (by decide) hc.es hb.es
  have ha := frE (wr_fmul pfx "ib" "ic" "ib") ha
  rw [fmul_pw] at hb
  generalize run (fmul pfx "ib" "ic" "ib") σ = σ at *
  clear hc
  -- 27
  rw [CT.run_block_cons]
  have hb := fsqN_ok (pfx := pfx) (a := "ib") (by decide) 5 (by decide) hb
  have ha := frE (wr_fsqN pfx "ib" 5) ha
  generalize run (fsqN pfx "ib" 5) σ = σ at *
  -- 28
  have hzi := fmul_ok (pfx := pfx) (dst := "zi") (by decide) hb.es ha.es
  rw [fmul_pw] at hzi
  have e : ∀ E, E = KemSpec.X25519.p - 2 → EV (run (fmul pfx "zi" "ib" "ia") σ) pfx "zi" (pw x E) →
      EV (run (fmul pfx "zi" "ib" "ia") σ) pfx "zi" (pw x (KemSpec.X25519.p - 2)) := by
    intro E hE h; rw [← hE]; exact h
  exact e _ (by decide) hzi

end KemImpl.Correct.X25519Proof
