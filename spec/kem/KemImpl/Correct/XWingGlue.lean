import KemImpl.XWing
import KemImpl.Correct.Sponge
import KemImpl.Correct.Codec
import KemImpl.Correct.Refine

/-!
# X-Wing's glue programs

What `basePointS` and `combinerS` (`KemImpl/XWing.lean`) compute: the base point `9` as 32
bytes, and draft-06's combiner `SHA3-256(ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ label)`. Also the byte-view
lemmas the X-Wing proofs share (`bytesOf_append`, `bytesOf_extract`, frames).
-/

namespace KemImpl.Correct.XWingProof
open CT KemSpec KemImpl.MLKEM
open KemImpl.Correct (bytesOf IsBytes Loc.base bytesOf_congr size_bytesOf)
open KemImpl.Correct.Codec (bytesOf_eq_of run_copyS CopyNames)

theorem bytesOf_append (σ : State) (A : Arr) (o n m : Nat) :
    bytesOf σ A o (n + m) = bytesOf σ A o n ++ bytesOf σ A (o + n) m := by
  apply KemImpl.Correct.Sponge.bytes_ext
  rw [ByteArray.data_append]
  apply Array.ext
  · simp [bytesOf]
  · intro i h1 h2
    simp only [bytesOf, Array.size_ofFn] at h1
    rw [Array.getElem_append]
    split
    · simp [bytesOf]
    · rename_i h
      simp only [bytesOf, Array.size_ofFn] at h
      simp [bytesOf, Nat.add_assoc, Nat.add_sub_cancel' (Nat.le_of_not_lt h)]

theorem base_const (σ : State) (a : Arr) (n : Nat) (h : n < 2 ^ 64) :
    Loc.base σ ⟨a, (OfNat.ofNat n : Exp)⟩ = n := by
  show (OfNat.ofNat n : UInt64).toNat = n
  exact UInt64.toNat_ofNat_of_lt' h

/-! ## The base point -/

theorem run_basePointS (dst : Arr) (σ : State) :
    bytesOf (run (KemImpl.XWing.basePointS dst) σ) dst 0 32 = KemSpec.XWing.base ∧
    IsBytes (run (KemImpl.XWing.basePointS dst) σ) dst 0 32 ∧
    (∀ a, a ≠ dst → (run (KemImpl.XWing.basePointS dst) σ).arr a = σ.arr a) ∧
    (∀ x, x ≠ "Wbi" → (run (KemImpl.XWing.basePointS dst) σ).get x = σ.get x) := by
  have e : KemImpl.XWing.basePointS dst =
      block [forR "Wbi" 0 32 (st dst (v "Wbi") 0), st dst 0 9] := rfl
  rw [e, run_block_cons, run_block_cons, run_block_nil]
  generalize hτ : run (forR "Wbi" 0 32 (st dst (v "Wbi") 0)) σ = τ
  -- the loop zeroes cells 0 .. 32 and touches nothing else
  have hz : ∀ j < 32, τ.cell dst j = 0 := by
    intro j hj
    rw [← hτ, forR, run_loop]
    have hit : iters (eval σ (0 : Exp)) (eval σ (32 : Exp)) = 32 := rfl
    rw [hit]
    refine runLoop_inv0 _ "Wbi" _ (fun m τ => ∀ j < m, τ.cell dst j = 0) 32 σ
      (fun j hj => absurd hj (Nat.not_lt_zero j)) ?_ j hj
    intro m hm τ' hP j' hj'
    show ((τ'.set "Wbi" _).store dst (eval _ (v "Wbi")) (eval _ 0)).cell dst j' = 0
    have hm' : (eval (τ'.set "Wbi" (eval σ (0 : Exp) + m.toUInt64)) (v "Wbi")).toNat = m := by
      show ((τ'.set "Wbi" _).get "Wbi").toNat = m
      rw [State.get_set_self]
      show ((0 : UInt64) + m.toUInt64).toNat = m
      rw [UInt64.zero_add, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hm (by decide))]
    rw [State.cell_store_self, State.cell_set, hm']
    split
    · rfl
    · rename_i hne
      exact hP j' (by omega)
  have ha : ∀ a, a ≠ dst → τ.arr a = σ.arr a := by
    intro a h; rw [← hτ]; exact run_arr_of_not_mem _ a (by simp [forR, st, Stmt.wa]; exact h) σ
  have hv : ∀ x, x ≠ "Wbi" → τ.get x = σ.get x := by
    intro x h; rw [← hτ]; exact run_get_of_not_mem _ x (by simp [forR, st, Stmt.wv]; exact h) σ
  have hcell : ∀ j < 32, (run (st dst 0 9) τ).cell dst j = if j = 0 then 9 else 0 := by
    intro j hj
    show (τ.store dst (eval τ 0) (eval τ 9)).cell dst j = _
    rw [State.cell_store_self]
    by_cases h0 : j = 0
    · subst h0; rfl
    · rw [ite_eq_right (by intro h; exact h0 h), ite_eq_right h0, hz j hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine bytesOf_eq_of _ _ _ _ _ (by rfl) ?_
    intro i hi
    rw [Nat.zero_add, hcell i hi]
    have key : ∀ i < 32, (if i = 0 then (9 : UInt64) else 0).toUInt8 = KemSpec.XWing.base[i]! := by
      decide +kernel
    exact key i hi
  · intro i hi
    rw [Nat.zero_add, hcell i hi]
    split <;> decide
  · intro a h
    show (τ.store dst (eval τ 0) (eval τ 9)).arr a = σ.arr a
    rw [← ha a h, State.arr_store, ite_eq_right (Ne.symm h)]
  · intro x h
    show (τ.store dst (eval τ 0) (eval τ 9)).get x = σ.get x
    rw [State.get_store, hv x h]

/-! ## The combiner -/

/-- The label's bytes, as the program stores them. -/
def labelL : List Nat := [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c]

theorem combinerS_eq (ssM ssX ctX pkX ss : Arr) :
    KemImpl.XWing.combinerS ssM ssX ctX pkX ss = block [
      copyS "Wc" ⟨"Wcin", 0⟩ ⟨ssM, 0⟩ 32,
      copyS "Wc" ⟨"Wcin", 32⟩ ⟨ssX, 0⟩ 32,
      copyS "Wc" ⟨"Wcin", 64⟩ ⟨ctX, 0⟩ 32,
      copyS "Wc" ⟨"Wcin", 96⟩ ⟨pkX, 0⟩ 32,
      stores "Wcin" (fun k => cst (128 + k)) (fun k => cst (labelL[k]!)) 6,
      sha3_256S "WH" "WHS" "Wcin" 0 134 ss 0] := rfl

structure CombNames (ssM ssX ctX pkX ss : Arr) : Prop where
  m : ssM ≠ "Wcin"
  x : ssX ≠ "Wcin"
  c : ctX ≠ "Wcin"
  p : pkX ≠ "Wcin"
  sponge : KemImpl.Correct.Sponge.SpongeNames "WH" "WHS" "Wcin" ss 0 0

example : CombNames "WssM" "WssX" "WctXs" "WpkX" "ss" := by names_ok
example : CombNames "WssM" "WssX" "WctX" "WpkXs" "ss" := by names_ok

theorem cell_of_arr {σ τ : State} {a : Arr} (h : τ.arr a = σ.arr a) (j : Nat) :
    τ.cell a j = σ.cell a j := by
  unfold State.cell; rw [h]

/-- One copy of 32 bytes from `src[0 ..)` to `Wcin[o ..)`. -/
theorem copy32 (src : Arr) (o : Nat) (ho : o + 32 < 2 ^ 64) (hs : src ≠ "Wcin") (σ : State) :
    (∀ k < 32, (run (copyS "Wc" ⟨"Wcin", (OfNat.ofNat o : Exp)⟩ ⟨src, 0⟩ 32) σ).cell "Wcin" (o + k) =
      σ.cell src k) ∧
    (∀ j, (j < o ∨ o + 32 ≤ j) →
      (run (copyS "Wc" ⟨"Wcin", (OfNat.ofNat o : Exp)⟩ ⟨src, 0⟩ 32) σ).cell "Wcin" j = σ.cell "Wcin" j) ∧
    (∀ a, a ≠ "Wcin" →
      (run (copyS "Wc" ⟨"Wcin", (OfNat.ofNat o : Exp)⟩ ⟨src, 0⟩ 32) σ).arr a = σ.arr a) := by
  have hn : CopyNames "Wc" ⟨"Wcin", (OfNat.ofNat o : Exp)⟩ ⟨src, 0⟩ :=
    ⟨Ne.symm hs, by simp [Exp.vars], by simp [Exp.vars], by simp [Exp.vars], by simp [Exp.vars]⟩
  have bs : Loc.base σ ⟨src, 0⟩ = 0 := base_const σ src 0 (by decide)
  have bd : Loc.base σ ⟨"Wcin", (OfNat.ofNat o : Exp)⟩ = o := base_const σ "Wcin" o (by omega)
  have h := run_copyS "Wc" ⟨"Wcin", (OfNat.ofNat o : Exp)⟩ ⟨src, 0⟩ 32 hn σ (by rw [bs]; decide)
    (by rw [bd]; exact ho)
  rw [bs, bd] at h
  refine ⟨fun k hk => ?_, h.2.2.1, h.2.2.2⟩
  have := h.1 k hk
  rwa [Nat.zero_add] at this

theorem run_combinerS (ssM ssX ctX pkX ss : Arr) (hn : CombNames ssM ssX ctX pkX ss) (σ : State)
    (hm : IsBytes σ ssM 0 32) (hx : IsBytes σ ssX 0 32) (hc : IsBytes σ ctX 0 32)
    (hp : IsBytes σ pkX 0 32) :
    bytesOf (run (KemImpl.XWing.combinerS ssM ssX ctX pkX ss) σ) ss 0 32 =
      KemSpec.XWing.combiner (bytesOf σ ssM 0 32) (bytesOf σ ssX 0 32) (bytesOf σ ctX 0 32)
        (bytesOf σ pkX 0 32) ∧
    IsBytes (run (KemImpl.XWing.combinerS ssM ssX ctX pkX ss) σ) ss 0 32 ∧
    (∀ a, a ≠ "Wcin" → a ≠ "WHS" → a ≠ ss → a ≠ "WH" ++ "f" ++ "RC" →
      (run (KemImpl.XWing.combinerS ssM ssX ctX pkX ss) σ).arr a = σ.arr a) := by
  obtain ⟨nm, nx, nc, np, ns⟩ := hn
  rw [combinerS_eq, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_nil]
  have c1 := copy32 ssM 0 (by decide) nm σ
  generalize run (copyS "Wc" ⟨"Wcin", (OfNat.ofNat 0 : Exp)⟩ ⟨ssM, 0⟩ 32) σ = σ1 at c1 ⊢
  have c2 := copy32 ssX 32 (by decide) nx σ1
  generalize run (copyS "Wc" ⟨"Wcin", (OfNat.ofNat 32 : Exp)⟩ ⟨ssX, 0⟩ 32) σ1 = σ2 at c2 ⊢
  have c3 := copy32 ctX 64 (by decide) nc σ2
  generalize run (copyS "Wc" ⟨"Wcin", (OfNat.ofNat 64 : Exp)⟩ ⟨ctX, 0⟩ 32) σ2 = σ3 at c3 ⊢
  have c4 := copy32 pkX 96 (by decide) np σ3
  generalize run (copyS "Wc" ⟨"Wcin", (OfNat.ofNat 96 : Exp)⟩ ⟨pkX, 0⟩ 32) σ3 = σ4 at c4 ⊢
  have eI : ∀ k < 6, (eval σ4 (cst (128 + k))).toNat = 128 + k := by
    intro k hk; exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (by omega : 128 + k < 134) (by decide))
  have st := run_stores "Wcin" (fun k => cst (128 + k)) (fun k => cst (labelL[k]!)) 6 σ4
    (fun i hi j hj hij => by simp only [eI i hi, eI j hj]; omega)
  generalize run (stores "Wcin" (fun k => cst (128 + k)) (fun k => cst (labelL[k]!)) 6) σ4 = σ5
    at st ⊢
  have f5 : ∀ j < 128, σ5.cell "Wcin" j = σ4.cell "Wcin" j := fun j hj =>
    st.2.1 j (fun i hi => by rw [eI i hi]; omega)
  have hA : ∀ k < 32, σ5.cell "Wcin" k = σ.cell ssM k := by
    intro k hk
    rw [f5 k (by omega), c4.2.1 k (Or.inl (by omega)), c3.2.1 k (Or.inl (by omega)),
      c2.2.1 k (Or.inl (by omega))]
    have := c1.1 k hk; rwa [Nat.zero_add] at this
  have hB : ∀ k < 32, σ5.cell "Wcin" (32 + k) = σ.cell ssX k := by
    intro k hk
    rw [f5 _ (by omega), c4.2.1 _ (Or.inl (by omega)), c3.2.1 _ (Or.inl (by omega)), c2.1 k hk,
      cell_of_arr (c1.2.2 ssX nx)]
  have hC : ∀ k < 32, σ5.cell "Wcin" (64 + k) = σ.cell ctX k := by
    intro k hk
    rw [f5 _ (by omega), c4.2.1 _ (Or.inl (by omega)), c3.1 k hk, cell_of_arr (c2.2.2 ctX nc),
      cell_of_arr (c1.2.2 ctX nc)]
  have hD : ∀ k < 32, σ5.cell "Wcin" (96 + k) = σ.cell pkX k := by
    intro k hk
    rw [f5 _ (by omega), c4.1 k hk, cell_of_arr (c3.2.2 pkX np), cell_of_arr (c2.2.2 pkX np),
      cell_of_arr (c1.2.2 pkX np)]
  have hL : ∀ k < 6, σ5.cell "Wcin" (128 + k) = (labelL[k]!).toUInt64 := by
    intro k hk
    have := st.1 k hk
    rwa [eI k hk] at this
  -- the combiner's input
  have keyL : ∀ i < 6, ((labelL[i]!).toUInt64).toUInt8 = KemSpec.XWing.label[i]! := by decide +kernel
  have keyB : ∀ i < 6, ((labelL[i]!).toUInt64).toNat < 256 := by decide +kernel
  have hin : bytesOf σ5 "Wcin" 0 134 = bytesOf σ ssM 0 32 ++ bytesOf σ ssX 0 32 ++
      bytesOf σ ctX 0 32 ++ bytesOf σ pkX 0 32 ++ KemSpec.XWing.label := by
    have e1 : bytesOf σ5 "Wcin" 0 134 = bytesOf σ5 "Wcin" 0 128 ++ bytesOf σ5 "Wcin" 128 6 :=
      bytesOf_append σ5 "Wcin" 0 128 6
    have e2 : bytesOf σ5 "Wcin" 0 128 = bytesOf σ5 "Wcin" 0 96 ++ bytesOf σ5 "Wcin" 96 32 :=
      bytesOf_append σ5 "Wcin" 0 96 32
    have e3 : bytesOf σ5 "Wcin" 0 96 = bytesOf σ5 "Wcin" 0 64 ++ bytesOf σ5 "Wcin" 64 32 :=
      bytesOf_append σ5 "Wcin" 0 64 32
    have e4 : bytesOf σ5 "Wcin" 0 64 = bytesOf σ5 "Wcin" 0 32 ++ bytesOf σ5 "Wcin" 32 32 :=
      bytesOf_append σ5 "Wcin" 0 32 32
    have p1 : bytesOf σ5 "Wcin" 0 32 = bytesOf σ ssM 0 32 :=
      bytesOf_congr σ σ5 ssM "Wcin" 0 0 32 (fun i hi => by simpa using hA i hi)
    have p2 : bytesOf σ5 "Wcin" 32 32 = bytesOf σ ssX 0 32 :=
      bytesOf_congr σ σ5 ssX "Wcin" 0 32 32 (fun i hi => by rw [Nat.zero_add]; exact hB i hi)
    have p3 : bytesOf σ5 "Wcin" 64 32 = bytesOf σ ctX 0 32 :=
      bytesOf_congr σ σ5 ctX "Wcin" 0 64 32 (fun i hi => by rw [Nat.zero_add]; exact hC i hi)
    have p4 : bytesOf σ5 "Wcin" 96 32 = bytesOf σ pkX 0 32 :=
      bytesOf_congr σ σ5 pkX "Wcin" 0 96 32 (fun i hi => by rw [Nat.zero_add]; exact hD i hi)
    have p5 : bytesOf σ5 "Wcin" 128 6 = KemSpec.XWing.label :=
      bytesOf_eq_of σ5 "Wcin" 128 6 KemSpec.XWing.label (by decide) (fun i hi => by
        rw [hL i hi]; exact keyL i hi)
    rw [e1, e2, e3, e4, p1, p2, p3, p4, p5]
  have hbytes : IsBytes σ5 "Wcin" 0 134 := by
    intro i hi
    rw [Nat.zero_add]
    have byte : ∀ (A : Arr) (o : Nat), IsBytes σ A 0 32 → o ≤ i → i < o + 32 →
        σ5.cell "Wcin" (o + (i - o)) = σ.cell A (i - o) → (σ5.cell "Wcin" i).toNat < 256 := by
      intro A o hA' h1 h2 h3
      rw [show o + (i - o) = i by omega] at h3
      rw [h3]
      have := hA' (i - o) (by omega); rwa [Nat.zero_add] at this
    by_cases h1 : i < 32
    · exact byte ssM 0 hm (by omega) (by omega) (by rw [Nat.sub_zero, Nat.zero_add]; exact hA i h1)
    by_cases h2 : i < 64
    · exact byte ssX 32 hx (by omega) (by omega) (hB _ (by omega))
    by_cases h3 : i < 96
    · exact byte ctX 64 hc (by omega) (by omega) (hC _ (by omega))
    by_cases h4 : i < 128
    · exact byte pkX 96 hp (by omega) (by omega) (hD _ (by omega))
    have := hL (i - 128) (by omega)
    rw [show 128 + (i - 128) = i by omega] at this
    rw [this]; exact keyB _ (by omega)
  have h0 : (eval σ5 (0 : Exp)).toNat = 0 := rfl
  have sp := Sponge.run_sha3_256S "WH" "WHS" "Wcin" 0 134 ss 0 σ5 ns (by rw [h0]; decide)
    (by rw [h0]; decide) (by decide) (by rw [h0]; exact hbytes)
  unfold Sponge.SpongeResult at sp
  rw [h0] at sp
  refine ⟨?_, sp.2.1, ?_⟩
  · rw [sp.1, hin]; rfl
  · intro a hW hS hss hRC
    rw [sp.2.2.2.1 a hS hss hRC, st.2.2.1 a hW, c4.2.2 a hW, c3.2.2 a hW, c2.2.2 a hW, c1.2.2 a hW]


/-! ## Frames and slices -/

theorem bytesOf_run_of_not_mem (s : Stmt) (a : Arr) (ha : a ∉ s.wa) (σ : State) (o n : Nat) :
    bytesOf (run s σ) a o n = bytesOf σ a o n :=
  bytesOf_congr _ _ _ _ _ _ _ (fun _ _ => run_cell_of_not_mem s a ha σ _)

theorem isBytes_run_of_not_mem (s : Stmt) (a : Arr) (ha : a ∉ s.wa) (σ : State) (o n : Nat)
    (h : IsBytes σ a o n) : IsBytes (run s σ) a o n := by
  intro i hi; rw [run_cell_of_not_mem s a ha σ]; exact h i hi

theorem bytesOf_extract (σ : State) (A : Arr) (o m a n : Nat) (h : a + n ≤ m) :
    (bytesOf σ A o m).extract a (a + n) = bytesOf σ A (o + a) n := by
  apply KemImpl.Correct.Sponge.bytes_ext
  rw [ByteArray.data_extract]
  apply Array.ext
  · simp [bytesOf]; omega
  · intro i h1 h2
    simp [bytesOf, Nat.add_assoc]

theorem bytesOf_slice (σ : State) (A : Arr) (o m a n : Nat) (h : a + n ≤ m) :
    (bytesOf σ A o m).slice a n = bytesOf σ A (o + a) n :=
  bytesOf_extract σ A o m a n h

theorem isBytes_sub {σ : State} {A : Arr} {o m : Nat} (h : IsBytes σ A o m) (a n : Nat)
    (hn : a + n ≤ m) : IsBytes σ A (o + a) n := by
  intro i hi; rw [Nat.add_assoc]; exact h (a + i) (by omega)

end KemImpl.Correct.XWingProof
