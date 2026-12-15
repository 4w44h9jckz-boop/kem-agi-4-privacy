import KemImpl.Correct.X25519Codec

/-!
# X25519 correctness: `KemImpl.X25519.x25519` computes RFC 7748's `X25519`
-/

namespace KemImpl.Correct.X25519Proof
open CT KemImpl.X25519 KemImpl.X25519.Proofs

/-- The names `run_x25519` needs: the program's own array `pfx ++ "ks"` (the clamped scalar) is
none of the three arrays. Every field is decidable, so `names_ok` proves it for concrete names. -/
structure X25519Names (pfx : String) (k u out : CT.Arr) : Prop where
  k_ne : k ≠ pfx ++ "ks"
  u_ne : u ≠ pfx ++ "ks"
  out_ne : out ≠ pfx ++ "ks"

example : X25519Names "x_" "k" "u" "out" := by names_ok
example : X25519Names "Xk_" "WskX" "Wbase" "WpkXs" := by names_ok
example : X25519Names "Xe_" "WekX" "Wbase" "WctXs" := by names_ok
example : X25519Names "Xs_" "WekX" "WpkX" "WssX" := by names_ok
example : X25519Names "Xd_" "WskX" "WctX" "WssX" := by names_ok

theorem arr_chain {s : Stmt} (h : s.wa = []) {σ σ1 : State} (hσ : ∀ a, σ.arr a = σ1.arr a) :
    ∀ a, (run s σ).arr a = σ1.arr a :=
  fun a => (arr_run_of_wa h σ a).trans (hσ a)

theorem wa_ladderLoop (pfx : String) : (forR (V pfx "i") 0 255 (ladderStep pfx)).wa = [] :=
  wa_ladderStep pfx

theorem run_x25519 (pfx : String) (k u out : CT.Arr) (hn : X25519Names pfx k u out) (σ : CT.State)
    (hk : KemImpl.Correct.IsBytes σ k 0 32) (hu : KemImpl.Correct.IsBytes σ u 0 32) :
    KemImpl.Correct.bytesOf (CT.run (KemImpl.X25519.x25519 pfx k u out) σ) out 0 32 =
      KemSpec.X25519.x25519 (KemImpl.Correct.bytesOf σ k 0 32) (KemImpl.Correct.bytesOf σ u 0 32) ∧
    KemImpl.Correct.IsBytes (CT.run (KemImpl.X25519.x25519 pfx k u out) σ) out 0 32 ∧
    (∀ b, b ≠ out → b ≠ pfx ++ "ks" →
      (CT.run (KemImpl.X25519.x25519 pfx k u out) σ).arr b = σ.arr b) ∧
    (∀ j, 32 ≤ j → (CT.run (KemImpl.X25519.x25519 pfx k u out) σ).cell out j = σ.cell out j) := by
  obtain ⟨hkn, hun, hon⟩ := hn
  have hspec : KemSpec.X25519.x25519 (KemImpl.Correct.bytesOf σ k 0 32)
      (KemImpl.Correct.bytesOf σ u 0 32) =
      KemSpec.X25519.encodeUCoordinate (lfinal (S
        (KemSpec.X25519.decodeScalar25519 (KemImpl.Correct.bytesOf σ k 0 32))
        (KemSpec.X25519.decodeUCoordinate (KemImpl.Correct.bytesOf σ u 0 32) % KemSpec.X25519.p)
        255)) := by
    unfold KemSpec.X25519.x25519; rw [ladder_eq]; rfl
  rw [hspec]
  rw [KemImpl.X25519.x25519]
  -- 1. decodeScalar
  rw [CT.run_block_cons]
  obtain ⟨d1, d2⟩ := decodeScalar_ok pfx k hkn σ
  have hA := ladder_bits σ k hk ((run (decodeScalar pfx k) σ).arr (V pfx "ks")) (fun j hj => d1 j hj)
  have hu1 : KemImpl.Correct.IsBytes (run (decodeScalar pfx k) σ) u 0 32 := fun i hi => by
    unfold State.cell; rw [d2 u hun]; exact hu i hi
  have hub : KemImpl.Correct.bytesOf (run (decodeScalar pfx k) σ) u 0 32 =
      KemImpl.Correct.bytesOf σ u 0 32 :=
    KemImpl.Correct.bytesOf_congr _ _ u u 0 0 32 (fun i _ => by unfold State.cell; rw [d2 u hun])
  generalize run (decodeScalar pfx k) σ = σ1 at d1 d2 hA hu1 hub
  generalize KemSpec.X25519.decodeScalar25519 (KemImpl.Correct.bytesOf σ k 0 32) = kn at hA ⊢
  -- 2. decodeU
  rw [CT.run_block_cons]
  obtain ⟨e1, e2⟩ := decodeU_ok pfx "xa" u σ1 hu1
  rw [hub] at e2
  generalize KemSpec.X25519.decodeUCoordinate (KemImpl.Correct.bytesOf σ u 0 32) = un at e2 ⊢
  have hxa : EV (run (decodeU pfx "xa" u) σ1) pfx "xa" (un % KemSpec.X25519.p) := by
    refine ⟨⟨fun j _ h2 => e1 j h2, ?_, ?_⟩, ?_⟩
    · have := e1 0 (by decide); omega
    · have := e1 0 (by decide); omega
    · unfold val; rw [e2]
      apply vmod_eq
      rw [← p_eq]
      exact Int.natCast_emod un KemSpec.X25519.p
  have ha : ∀ a, (run (decodeU pfx "xa" u) σ1).arr a = σ1.arr a := arr_run_of_wa (wa_decodeU ..) σ1
  generalize run (decodeU pfx "xa" u) σ1 = σ2 at hxa ha
  generalize un % KemSpec.X25519.p = x1 at hxa ⊢
  -- 3. xb := 1
  rw [CT.run_block_cons]
  have hxb : EV (run (fconst pfx "xb" 1) σ2) pfx "xb" 1 := fconst_ok (by decide) σ2 1 (by decide)
  have hxa := frE (wr_fconst pfx "xb" 1) hxa
  have ha := arr_chain (wa_fconst pfx "xb" 1) ha
  generalize run (fconst pfx "xb" 1) σ2 = σ2 at hxa hxb ha
  -- 4. zb := 0
  rw [CT.run_block_cons]
  have hzb : EV (run (fconst pfx "zb" 0) σ2) pfx "zb" 0 := fconst_ok (by decide) σ2 0 (by decide)
  have hxa := frE (wr_fconst pfx "zb" 0) hxa
  have hxb := frE (wr_fconst pfx "zb" 0) hxb
  have ha := arr_chain (wa_fconst pfx "zb" 0) ha
  generalize run (fconst pfx "zb" 0) σ2 = σ2 at hxa hxb hzb ha
  -- 5. xc := xa
  rw [CT.run_block_cons]
  have hxc : EV (run (fcopy pfx "xc" "xa") σ2) pfx "xc" x1 := fcopy_ok (by decide) (by decide) hxa
  have hxa := frE (wr_fcopy pfx "xc" "xa") hxa
  have hxb := frE (wr_fcopy pfx "xc" "xa") hxb
  have hzb := frE (wr_fcopy pfx "xc" "xa") hzb
  have ha := arr_chain (wa_fcopy pfx "xc" "xa") ha
  generalize run (fcopy pfx "xc" "xa") σ2 = σ2 at hxa hxb hzb hxc ha
  -- 6. zc := 1
  rw [CT.run_block_cons]
  have hzc : EV (run (fconst pfx "zc" 1) σ2) pfx "zc" 1 := fconst_ok (by decide) σ2 1 (by decide)
  have hxa := frE (wr_fconst pfx "zc" 1) hxa
  have hxb := frE (wr_fconst pfx "zc" 1) hxb
  have hzb := frE (wr_fconst pfx "zc" 1) hzb
  have hxc := frE (wr_fconst pfx "zc" 1) hxc
  have ha := arr_chain (wa_fconst pfx "zc" 1) ha
  generalize run (fconst pfx "zc" 1) σ2 = σ2 at hxa hxb hzb hxc hzc ha
  -- 7. sw := 0
  rw [CT.run_block_cons, run_assign]
  have hsw : (σ2.set (V pfx "sw") (eval σ2 0)).get (V pfx "sw") = (0 : Nat).toUInt64 := by
    rw [State.get_set_self]; rfl
  have hxa := hxa.setV (x := "sw") (by decide) (eval σ2 0)
  have hxb := hxb.setV (x := "sw") (by decide) (eval σ2 0)
  have hzb := hzb.setV (x := "sw") (by decide) (eval σ2 0)
  have hxc := hxc.setV (x := "sw") (by decide) (eval σ2 0)
  have hzc := hzc.setV (x := "sw") (by decide) (eval σ2 0)
  have ha : ∀ a, (σ2.set (V pfx "sw") (eval σ2 0)).arr a = σ1.arr a := fun a => by
    rw [State.arr_set]; exact ha a
  generalize σ2.set (V pfx "sw") (eval σ2 0) = σ2 at hxa hxb hzb hxc hzc hsw ha
  -- 8. the ladder
  rw [CT.run_block_cons]
  have hL := ladder_loop pfx kn x1 (σ1.arr (V pfx "ks")) hA σ2
    ⟨hxa, hxb, hzb, hxc, hzc, hsw, Or.inl rfl, ha (V pfx "ks")⟩
  have ha := arr_chain (wa_ladderLoop pfx) ha
  generalize run (forR (V pfx "i") 0 255 (ladderStep pfx)) σ2 = σ2 at hL ha
  generalize S kn x1 255 = s at hL ⊢
  obtain ⟨X2, Z2, X3, Z3, SW⟩ := s
  obtain ⟨_, hxb, hzb, hxc, hzc, hsw, hswb, _⟩ := hL
  simp only at hxb hzb hxc hzc hsw hswb
  -- 9. m := 0 - sw
  rw [CT.run_block_cons, run_assign]
  have hm : (σ2.set (V pfx "m") (eval σ2 ((0 : Exp) - v (V pfx "sw")))).get (V pfx "m") =
      0 - SW.toUInt64 := by
    rw [State.get_set_self]; show (0 : Word) - σ2.get (V pfx "sw") = _; rw [hsw]
  have hxb := hxb.setV (x := "m") (by decide) (eval σ2 ((0 : Exp) - v (V pfx "sw")))
  have hzb := hzb.setV (x := "m") (by decide) (eval σ2 ((0 : Exp) - v (V pfx "sw")))
  have hxc := hxc.setV (x := "m") (by decide) (eval σ2 ((0 : Exp) - v (V pfx "sw")))
  have hzc := hzc.setV (x := "m") (by decide) (eval σ2 ((0 : Exp) - v (V pfx "sw")))
  have ha : ∀ a, (σ2.set (V pfx "m") (eval σ2 ((0 : Exp) - v (V pfx "sw")))).arr a = σ1.arr a :=
    fun a => by rw [State.arr_set]; exact ha a
  generalize σ2.set (V pfx "m") (eval σ2 ((0 : Exp) - v (V pfx "sw"))) = σ2 at hxb hzb hxc hzc hm ha
  -- 10. cswap xb xc
  rw [CT.run_block_cons]
  obtain ⟨hxb', hxc'⟩ := cswap_ok (pfx := pfx) cswapNames_x hswb hm hxb hxc
  have hzb := frE (wr_cswap pfx "m" "xb" "xc") hzb
  have hzc := frE (wr_cswap pfx "m" "xb" "xc") hzc
  have hm := frV (wr_cswap pfx "m" "xb" "xc") hm
  have ha := arr_chain (wa_cswap pfx "m" "xb" "xc") ha
  generalize run (cswap pfx "m" "xb" "xc") σ2 = σ2 at hxb' hxc' hzb hzc hm ha
  -- 11. cswap zb zc
  rw [CT.run_block_cons]
  obtain ⟨hzb', _⟩ := cswap_ok (pfx := pfx) cswapNames_z hswb hm hzb hzc
  have hxb' := frE (wr_cswap pfx "m" "zb" "zc") hxb'
  have ha := arr_chain (wa_cswap pfx "m" "zb" "zc") ha
  generalize run (cswap pfx "m" "zb" "zc") σ2 = σ2 at hxb' hzb' ha
  -- 12. zi := zb^(p-2)
  rw [CT.run_block_cons]
  have hzi := finv_ok pfx hzb'
  have hxb' := frE (wr_finv pfx) hxb'
  have ha := arr_chain (wa_finv pfx "zi" "zb") ha
  generalize run (finv pfx "zi" "zb") σ2 = σ2 at hzi hxb' ha
  -- 13. xb := xb * zi
  rw [CT.run_block_cons]
  have hr := fmul_ok (pfx := pfx) (dst := "xb") (a := "xb") (b := "zi") (by decide) hxb'.es hzi.es
  have ha := arr_chain (wa_fmul pfx "xb" "xb" "zi") ha
  generalize run (fmul pfx "xb" "xb" "zi") σ2 = σ2 at hr ha
  -- 14. canonical form
  rw [CT.run_block_cons]
  obtain ⟨cl, cv⟩ := canon_ok pfx "xb" (by decide) (by decide) hr
  have ha := arr_chain (wa_canon pfx "xb") ha
  generalize run (canon pfx "xb") σ2 = σ2 at cl cv ha
  -- 15. encode
  rw [run_block_single]
  have hfin : lfinal (X2, Z2, X3, Z3, SW) = KemSpec.X25519.fmul (KemSpec.X25519.cswap SW X2 X3).1
      (pw (KemSpec.X25519.cswap SW Z2 Z3).1 (KemSpec.X25519.p - 2)) := by
    unfold lfinal; rw [fpow_eq _ _ (by decide)]
  have hlt : KemSpec.X25519.fmul (KemSpec.X25519.cswap SW X2 X3).1
      (pw (KemSpec.X25519.cswap SW Z2 Z3).1 (KemSpec.X25519.p - 2)) < KemSpec.X25519.p :=
    Nat.mod_lt _ (by decide)
  obtain ⟨o1, o2, o3, o4, _⟩ := encode_ok pfx "xb" out σ2 cl _ cv hlt
  rw [hfin]
  refine ⟨o1, o2, fun b hb hbk => ?_, fun j hj => ?_⟩
  · rw [o4 b hb, ha b]; exact d2 b hbk
  · rw [o3 j hj]; unfold State.cell; rw [ha out, d2 out hon]

/-! ## The program on its inputs -/

theorem cell_of_words (σ : State) (a : Arr) (b : KemSpec.Bytes) (h : σ.arr a = b.toWords) (i : Nat)
    (hi : i < b.data.size) : σ.cell a i = (b.data[i]).toUInt64 := by
  unfold State.cell
  rw [h]
  simp only [KemSpec.Bytes.toWords, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem hi]
  rfl

theorem bytesOf_of_words (σ : State) (a : Arr) (b : KemSpec.Bytes) (h : σ.arr a = b.toWords)
    (hs : b.size = 32) :
    KemImpl.Correct.bytesOf σ a 0 32 = b ∧ KemImpl.Correct.IsBytes σ a 0 32 := by
  have hs' : b.data.size = 32 := hs
  refine ⟨?_, fun i hi => ?_⟩
  · unfold KemImpl.Correct.bytesOf
    obtain ⟨data⟩ := b
    refine congrArg ByteArray.mk ?_
    apply Array.ext (by simp [← hs'])
    intro i h1 _
    simp only [Array.size_ofFn] at h1
    simp only [Array.getElem_ofFn, Nat.zero_add]
    rw [cell_of_words σ a _ h i (by rw [hs']; exact h1)]
    apply UInt8.toNat_inj.mp
    simp
  · rw [Nat.zero_add, cell_of_words σ a _ h i (by rw [hs']; exact hi)]
    simp only [UInt8.toNat_toUInt64]
    exact (b.data[i]).toNat_lt_size

theorem ofInputs_k (k u : KemSpec.Bytes) :
    (State.ofInputs [] [("k", k.toWords), ("u", u.toWords)]).arr "k" = k.toWords := by
  simp only [State.ofInputs, State.setArr, State.arr, List.foldl]
  rw [Std.HashMap.getD_insert, Std.HashMap.getD_insert]
  simp

theorem ofInputs_u (k u : KemSpec.Bytes) :
    (State.ofInputs [] [("k", k.toWords), ("u", u.toWords)]).arr "u" = u.toWords := by
  simp only [State.ofInputs, State.setArr, State.arr, List.foldl]
  rw [Std.HashMap.getD_insert, Std.HashMap.getD_insert]
  simp

theorem x25519Prog_correct (k u : KemSpec.Bytes) (hk : k.size = 32) (hu : u.size = 32) :
    KemImpl.Correct.bytesOf (CT.run KemImpl.X25519.x25519Prog
      (CT.State.ofInputs [] [("k", k.toWords), ("u", u.toWords)])) "out" 0 32 =
        KemSpec.X25519.x25519 k u := by
  obtain ⟨bk, ik⟩ := bytesOf_of_words _ "k" k (ofInputs_k k u) hk
  obtain ⟨bu, iu⟩ := bytesOf_of_words _ "u" u (ofInputs_u k u) hu
  have := (run_x25519 "x_" "k" "u" "out" (by names_ok) _ ik iu).1
  rw [bk, bu] at this
  exact this

end KemImpl.Correct.X25519Proof
