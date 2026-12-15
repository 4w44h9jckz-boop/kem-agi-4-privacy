import KemImpl.Correct.XWingGlue
import KemImpl.Correct.XWingLayout
import KemImpl.Correct.X25519Main

/-!
# X-Wing's programs refine draft-06's X-Wing

`xwing_keyGen`, `xwing_encaps` and `xwing_decaps` follow `keyGenProg`, `encapsProg` and
`decapsProg` (`KemImpl/XWing.lean`) step by step: SHAKE256 (`Sponge`), the copies (`Codec`),
the base point and the combiner (`XWingGlue`), and the X25519 ladder (`X25519Main`). The three
ML-KEM-768 runs inside them are taken through their contracts `KeyGenC`, `EncapsC` and
`DecapsC`, which state that each run computes FIPS 203's `KeyGen_internal`, `Encaps_internal`
or `Decaps_internal` at X-Wing's array names. `xwing_refines_of` puts the three together as
`KemSpec.RefinesOn` on `KemSpec.XWing.domain (sampleBlocks + sampleFuel)`. `KemImpl.Correct.Main`
proves the three contracts from the ML-KEM theorems, which gives `KemImpl.Correct.xwing_refines`.
-/

namespace KemImpl.Correct.XWingProof
open CT KemSpec KemImpl.MLKEM
open KemImpl.Correct (bytesOf IsBytes Loc.base bytesOf_congr size_bytesOf)
open KemImpl.Correct.Codec (bytesOf_eq_of run_copyS CopyNames)

abbrev nbAll : Nat := sampleBlocks + sampleFuel

/-- ML-KEM-768 key generation as X-Wing's `expandS` runs it. -/
def kgS : Stmt :=
  keyGenS KemSpec.MLKEM.mlkem768 "Mk" ⟨"Wexp", 0⟩ ⟨"Wexp", 32⟩ ⟨"WekM", 0⟩ ⟨"WdkM", 0⟩

/-- What `kgS` computes. -/
def KeyGenC : Prop := ∀ σ : State, IsBytes σ "Wexp" 0 64 →
    KemSpec.MLKEM.MatrixWithin nbAll 3 (KemSpec.MLKEM.keyGenRho KemSpec.MLKEM.mlkem768 (bytesOf σ "Wexp" 0 64)) →
    bytesOf (run kgS σ) "WekM" 0 1184 =
      (KemSpec.MLKEM.keyGenInternal KemSpec.MLKEM.mlkem768 (bytesOf σ "Wexp" 0 32) (bytesOf σ "Wexp" 32 32)).1 ∧
    bytesOf (run kgS σ) "WdkM" 0 2400 =
      (KemSpec.MLKEM.keyGenInternal KemSpec.MLKEM.mlkem768 (bytesOf σ "Wexp" 0 32) (bytesOf σ "Wexp" 32 32)).2 ∧
    IsBytes (run kgS σ) "WekM" 0 1184 ∧ IsBytes (run kgS σ) "WdkM" 0 2400

/-- A copy between arrays at constant offsets. -/
theorem copyC (pfx : String) (dst src : Arr) (od os n : Nat) (hds : dst ≠ src)
    (hd : od + n < 2 ^ 64) (hs : os + n < 2 ^ 64) (σ : State) (hb : IsBytes σ src os n) :
    bytesOf (run (copyS pfx ⟨dst, (OfNat.ofNat od : Exp)⟩ ⟨src, (OfNat.ofNat os : Exp)⟩ n) σ) dst od n =
      bytesOf σ src os n ∧
    IsBytes (run (copyS pfx ⟨dst, (OfNat.ofNat od : Exp)⟩ ⟨src, (OfNat.ofNat os : Exp)⟩ n) σ) dst od n ∧
    (∀ k, (k < od ∨ od + n ≤ k) →
      (run (copyS pfx ⟨dst, (OfNat.ofNat od : Exp)⟩ ⟨src, (OfNat.ofNat os : Exp)⟩ n) σ).cell dst k =
        σ.cell dst k) ∧
    (∀ a, a ≠ dst →
      (run (copyS pfx ⟨dst, (OfNat.ofNat od : Exp)⟩ ⟨src, (OfNat.ofNat os : Exp)⟩ n) σ).arr a =
        σ.arr a) := by
  have hn : CopyNames pfx ⟨dst, (OfNat.ofNat od : Exp)⟩ ⟨src, (OfNat.ofNat os : Exp)⟩ :=
    ⟨hds, by simp [Exp.vars], by simp [Exp.vars], by simp [Exp.vars], by simp [Exp.vars]⟩
  have bs : Loc.base σ ⟨src, (OfNat.ofNat os : Exp)⟩ = os := base_const σ src os (by omega)
  have bd : Loc.base σ ⟨dst, (OfNat.ofNat od : Exp)⟩ = od := base_const σ dst od (by omega)
  have h := run_copyS pfx ⟨dst, (OfNat.ofNat od : Exp)⟩ ⟨src, (OfNat.ofNat os : Exp)⟩ n hn σ
    (by rw [bs]; exact hs) (by rw [bd]; exact hd)
  rw [bs, bd] at h
  refine ⟨h.2.1, fun i hi => ?_, h.2.2.1, h.2.2.2⟩
  rw [h.1 i hi]; exact hb i hi

theorem bytesOf_of_arr {σ τ : State} {a : Arr} (h : τ.arr a = σ.arr a) (o n : Nat) :
    bytesOf τ a o n = bytesOf σ a o n :=
  bytesOf_congr _ _ _ _ _ _ _ (fun _ _ => cell_of_arr h _)

theorem isBytes_of_arr {σ τ : State} {a : Arr} (h : τ.arr a = σ.arr a) {o n : Nat}
    (hb : IsBytes σ a o n) : IsBytes τ a o n := by
  intro i hi; rw [cell_of_arr h]; exact hb i hi

theorem isBytes_prefix {σ : State} {A : Arr} {o m : Nat} (h : IsBytes σ A o m) (n : Nat)
    (hn : n ≤ m) : IsBytes σ A o n := fun i hi => h i (by omega)

theorem eval_zero (τ : State) : (eval τ (0 : Exp)).toNat = 0 := rfl

theorem expandS_eq : KemImpl.XWing.expandS = block [shake256S "WH" "WHS" "sk" 0 32 "Wexp" 0 96, kgS,
    copyS "Wc" ⟨"WskX", 0⟩ ⟨"Wexp", 64⟩ 32, KemImpl.XWing.basePointS "Wbase",
    KemImpl.X25519.x25519 "Xk_" "WskX" "Wbase" "WpkXs"] := rfl

/-- X-Wing's key expansion (draft-06 section 5.2). -/
theorem run_expandS (hK : KeyGenC) (σ : State) (hsk : IsBytes σ "sk" 0 32)
    (hdom : KemSpec.MLKEM.MatrixWithin nbAll 3
      (KemSpec.MLKEM.keyGenRho KemSpec.MLKEM.mlkem768 (KemSpec.XWing.mlkemCoins (bytesOf σ "sk" 0 32)))) :
    bytesOf (run KemImpl.XWing.expandS σ) "WekM" 0 1184 =
      (KemSpec.MLKEM.keyGenInternal KemSpec.MLKEM.mlkem768 ((KemSpec.Keccak.shake256 (bytesOf σ "sk" 0 32) 96).slice 0 32)
        ((KemSpec.Keccak.shake256 (bytesOf σ "sk" 0 32) 96).slice 32 32)).1 ∧
    bytesOf (run KemImpl.XWing.expandS σ) "WdkM" 0 2400 =
      (KemSpec.MLKEM.keyGenInternal KemSpec.MLKEM.mlkem768 ((KemSpec.Keccak.shake256 (bytesOf σ "sk" 0 32) 96).slice 0 32)
        ((KemSpec.Keccak.shake256 (bytesOf σ "sk" 0 32) 96).slice 32 32)).2 ∧
    IsBytes (run KemImpl.XWing.expandS σ) "WekM" 0 1184 ∧
    IsBytes (run KemImpl.XWing.expandS σ) "WdkM" 0 2400 ∧
    bytesOf (run KemImpl.XWing.expandS σ) "WskX" 0 32 =
      (KemSpec.Keccak.shake256 (bytesOf σ "sk" 0 32) 96).slice 64 32 ∧
    IsBytes (run KemImpl.XWing.expandS σ) "WskX" 0 32 ∧
    bytesOf (run KemImpl.XWing.expandS σ) "WpkXs" 0 32 =
      KemSpec.X25519.x25519 ((KemSpec.Keccak.shake256 (bytesOf σ "sk" 0 32) 96).slice 64 32) KemSpec.XWing.base ∧
    IsBytes (run KemImpl.XWing.expandS σ) "WpkXs" 0 32 := by
  generalize hE : KemSpec.Keccak.shake256 (bytesOf σ "sk" 0 32) 96 = E
  rw [expandS_eq, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_nil]
  -- 1: Wexp := SHAKE256(sk, 96)
  have h1 := Sponge.run_shake256S "WH" "WHS" "sk" 0 32 "Wexp" 0 96 σ (by names_ok) (by decide)
    (by rw [eval_zero]; decide) (by rw [eval_zero]; decide) (by decide) (by rw [eval_zero]; exact hsk)
  unfold Sponge.SpongeResult at h1
  generalize run (shake256S "WH" "WHS" "sk" 0 32 "Wexp" 0 96) σ = σ1 at h1 ⊢
  have h1a : bytesOf σ1 "Wexp" 0 96 = E := by rw [← hE]; exact h1.1
  have eD : bytesOf σ1 "Wexp" 0 32 = E.slice 0 32 := by
    rw [← h1a]; exact (bytesOf_slice σ1 "Wexp" 0 96 0 32 (by decide)).symm
  have eZ : bytesOf σ1 "Wexp" 32 32 = E.slice 32 32 := by
    rw [← h1a]; exact (bytesOf_slice σ1 "Wexp" 0 96 32 32 (by decide)).symm
  have eX : bytesOf σ1 "Wexp" 64 32 = E.slice 64 32 := by
    rw [← h1a]; exact (bytesOf_slice σ1 "Wexp" 0 96 64 32 (by decide)).symm
  have eC : bytesOf σ1 "Wexp" 0 64 = KemSpec.XWing.mlkemCoins (bytesOf σ "sk" 0 32) := by
    unfold KemSpec.XWing.mlkemCoins; rw [hE, ← h1a]; exact (bytesOf_extract σ1 "Wexp" 0 96 0 64 (by decide)).symm
  -- 2: ML-KEM-768 key generation
  have h2 := hK σ1 (isBytes_prefix h1.2.1 64 (by decide)) (by rw [eC]; exact hdom)
  rw [eD, eZ] at h2
  have f2 := bytesOf_run_of_not_mem kgS "Wexp" (by decide +kernel) σ1 64 32
  have g2 := isBytes_run_of_not_mem kgS "Wexp" (by decide +kernel) σ1 64 32
    (isBytes_sub h1.2.1 64 32 (by decide))
  generalize run kgS σ1 = σ2 at h2 f2 g2 ⊢
  -- 3: WskX := Wexp[64 : 96]
  have h3 := copyC "Wc" "WskX" "Wexp" 0 64 32 (by decide) (by decide) (by decide) σ2 g2
  have a3 : ∀ a, a ≠ "WskX" → (run (copyS "Wc" ⟨"WskX", 0⟩ ⟨"Wexp", 64⟩ 32) σ2).arr a = σ2.arr a :=
    fun a h => run_arr_of_not_mem _ a (by simp [copyS, forR, st, ld, Stmt.wa, Stmt.wa_block]; exact h) σ2
  generalize run (copyS "Wc" ⟨"WskX", 0⟩ ⟨"Wexp", 64⟩ 32) σ2 = σ3 at h3 a3 ⊢
  rw [f2, eX] at h3
  -- 4: the base point
  have h4 := run_basePointS "Wbase" σ3
  generalize run (KemImpl.XWing.basePointS "Wbase") σ3 = σ4 at h4 ⊢
  -- 5: pk_X := X25519(sk_X, 9)
  have hk4 : IsBytes σ4 "WskX" 0 32 := isBytes_of_arr (h4.2.2.1 _ (by decide)) h3.2.1
  have h5 := X25519Proof.run_x25519 "Xk_" "WskX" "Wbase" "WpkXs" (by names_ok) σ4 hk4 h4.2.1
  rw [bytesOf_of_arr (h4.2.2.1 _ (by decide)), h3.1, h4.1] at h5
  have a5 : ∀ a, a ≠ "WpkXs" → a ≠ "Xk_" ++ "ks" →
      (run (KemImpl.X25519.x25519 "Xk_" "WskX" "Wbase" "WpkXs") σ4).arr a = σ4.arr a := h5.2.2.1
  have f5 : ∀ a, a ≠ "WpkXs" → a ≠ "Xk_" ++ "ks" → a ≠ "Wbase" → a ≠ "WskX" →
      (run (KemImpl.X25519.x25519 "Xk_" "WskX" "Wbase" "WpkXs") σ4).arr a = σ2.arr a :=
    fun a h1 h2 h3' h4' => by rw [a5 a h1 h2, h4.2.2.1 a h3', a3 a h4']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h5.1, h5.2.1⟩
  · rw [bytesOf_of_arr (f5 _ (by decide) (by decide) (by decide) (by decide))]; exact h2.1
  · rw [bytesOf_of_arr (f5 _ (by decide) (by decide) (by decide) (by decide))]; exact h2.2.1
  · exact isBytes_of_arr (f5 _ (by decide) (by decide) (by decide) (by decide)) h2.2.2.1
  · exact isBytes_of_arr (f5 _ (by decide) (by decide) (by decide) (by decide)) h2.2.2.2
  · rw [bytesOf_of_arr (a5 _ (by decide) (by decide)), bytesOf_of_arr (h4.2.2.1 _ (by decide))]
    exact h3.1
  · exact isBytes_of_arr (a5 _ (by decide) (by decide)) (isBytes_of_arr (h4.2.2.1 _ (by decide)) h3.2.1)

theorem keyGenProg_eq : KemImpl.XWing.keyGenProg = block [KemImpl.XWing.expandS,
    copyS "Wc" ⟨"pk", 0⟩ ⟨"WekM", 0⟩ 1184, copyS "Wc" ⟨"pk", 1184⟩ ⟨"WpkXs", 0⟩ 32] := rfl

theorem nodup1 (a : Arr) (b : Bytes) : ([(a, b)].map Prod.fst).Nodup := by simp

/-- X-Wing key generation (draft-06 section 5.2.1) agrees with the specification. -/
theorem xwing_keyGen (hK : KeyGenC) (sk : Bytes) (hs : sk.size = 32)
    (hdom : (KemSpec.XWing.domain nbAll).keyGen sk) :
    progXWing.keyGen sk = KemSpec.XWing.det.keyGen sk := by
  have hb := bytesOf_progInputs [("sk", sk)] "sk" sk (nodup1 _ _) (by simp)
  have hib := isBytes_progInputs [("sk", sk)] "sk" sk (nodup1 _ _) (by simp)
  rw [hs] at hb hib
  have he := run_expandS hK _ hib (by rw [hb]; exact hdom)
  rw [hb] at he
  show (progOutput (run KemImpl.XWing.keyGenProg (progInputs [("sk", sk)])) "pk" 1216, sk) =
    ((KemSpec.XWing.generateKeyPairDerand KemSpec.XWing.spec sk).2,
      (KemSpec.XWing.generateKeyPairDerand KemSpec.XWing.spec sk).1)
  refine Prod.ext ?_ rfl
  show progOutput (run KemImpl.XWing.keyGenProg (progInputs [("sk", sk)])) "pk" 1216 =
    (KemSpec.XWing.generateKeyPairDerand KemSpec.XWing.spec sk).2
  rw [keyGenProg_eq, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  generalize run KemImpl.XWing.expandS (progInputs [("sk", sk)]) = σ1 at he ⊢
  have c1 := copyC "Wc" "pk" "WekM" 0 0 1184 (by decide) (by decide) (by decide) σ1 he.2.2.1
  generalize run (copyS "Wc" ⟨"pk", 0⟩ ⟨"WekM", 0⟩ 1184) σ1 = σ2 at c1 ⊢
  have hpk2 : IsBytes σ2 "WpkXs" 0 32 := isBytes_of_arr (c1.2.2.2 _ (by decide)) he.2.2.2.2.2.2.2
  have c2 := copyC "Wc" "pk" "WpkXs" 1184 0 32 (by decide) (by decide) (by decide) σ2 hpk2
  generalize run (copyS "Wc" ⟨"pk", 1184⟩ ⟨"WpkXs", 0⟩ 32) σ2 = σ3 at c2 ⊢
  rw [progOutput_eq]
  have e1 : bytesOf σ3 "pk" 0 1216 = bytesOf σ3 "pk" 0 1184 ++ bytesOf σ3 "pk" 1184 32 :=
    bytesOf_append σ3 "pk" 0 1184 32
  have p1 : bytesOf σ3 "pk" 0 1184 = bytesOf σ2 "pk" 0 1184 :=
    bytesOf_congr _ _ _ _ _ _ _ (fun i hi => c2.2.2.1 _ (Or.inl (by omega)))
  rw [e1, p1, c1.1, c2.1, bytesOf_of_arr (c1.2.2.2 _ (by decide)), he.1, he.2.2.2.2.2.2.1]
  rfl

/-! ## Encapsulation -/

theorem bytesOf_sub0 {σ : State} {A : Arr} {m : Nat} {b : Bytes} (h : bytesOf σ A 0 m = b)
    (a n : Nat) (hn : a + n ≤ m) : bytesOf σ A a n = b.slice a n := by
  rw [← h, bytesOf_slice σ A 0 m a n hn, Nat.zero_add]

theorem isBytes_sub0 {σ : State} {A : Arr} {m : Nat} (h : IsBytes σ A 0 m) (a n : Nat)
    (hn : a + n ≤ m) : IsBytes σ A a n := by
  have := isBytes_sub h a n hn; rwa [Nat.zero_add] at this

/-- ML-KEM-768 encapsulation as X-Wing's `encapsProg` runs it. -/
def enS : Stmt :=
  encapsS KemSpec.MLKEM.mlkem768 "Me" ⟨"pk", 0⟩ ⟨"eseed", 0⟩ ⟨"ct", 0⟩ ⟨"WssM", 0⟩

/-- What `enS` computes. -/
def EncapsC : Prop := ∀ σ : State, IsBytes σ "pk" 0 1184 → IsBytes σ "eseed" 0 32 →
    KemSpec.MLKEM.MatrixWithin nbAll 3 ((bytesOf σ "pk" 0 1184).extract 1152 1184) →
    bytesOf (run enS σ) "WssM" 0 32 = (KemSpec.MLKEM.encapsInternal KemSpec.MLKEM.mlkem768
      (bytesOf σ "pk" 0 1184) (bytesOf σ "eseed" 0 32)).1 ∧
    bytesOf (run enS σ) "ct" 0 1088 = (KemSpec.MLKEM.encapsInternal KemSpec.MLKEM.mlkem768
      (bytesOf σ "pk" 0 1184) (bytesOf σ "eseed" 0 32)).2 ∧
    IsBytes (run enS σ) "WssM" 0 32 ∧ IsBytes (run enS σ) "ct" 0 1088


theorem encapsProg_eq :
    KemImpl.XWing.encapsProg = block [copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32,
    copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32, KemImpl.XWing.basePointS "Wbase",
    KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs", KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX",
    enS, copyS "Wc" ⟨"ct", 1088⟩ ⟨"WctXs", 0⟩ 32,
    KemImpl.XWing.combinerS "WssM" "WssX" "WctXs" "WpkX" "ss"] := rfl

/-- X-Wing encapsulation (draft-06 section 5.4.1) agrees with the specification. -/
theorem xwing_encaps (hE : EncapsC) (pk e : Bytes) (hpk : pk.size = 1216) (he : e.size = 64)
    (hdom : (KemSpec.XWing.domain nbAll).encaps pk e) :
    progXWing.encaps pk e = KemSpec.XWing.det.encaps pk e := by
  have nd : ([("pk", pk), ("eseed", e)].map Prod.fst).Nodup := by simp
  have bP := bytesOf_progInputs [("pk", pk), ("eseed", e)] "pk" pk nd (by simp)
  have iP := isBytes_progInputs [("pk", pk), ("eseed", e)] "pk" pk nd (by simp)
  have bE := bytesOf_progInputs [("pk", pk), ("eseed", e)] "eseed" e nd (by simp)
  have iE := isBytes_progInputs [("pk", pk), ("eseed", e)] "eseed" e nd (by simp)
  rw [hpk] at bP iP; rw [he] at bE iE
  show (progOutput (run KemImpl.XWing.encapsProg (progInputs [("pk", pk), ("eseed", e)])) "ss" 32,
      progOutput (run KemImpl.XWing.encapsProg (progInputs [("pk", pk), ("eseed", e)])) "ct" 1120) =
    KemSpec.XWing.encapsulateDerand KemSpec.XWing.spec pk e
  rw [encapsProg_eq, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  generalize progInputs [("pk", pk), ("eseed", e)] = σ0 at bP iP bE iE ⊢
  -- 1: WpkX := pk[1184 : 1216]
  have c1 : bytesOf (run (copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32) σ0) "WpkX" 0 32 = bytesOf σ0 "pk" 1184 32 ∧
      IsBytes (run (copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32) σ0) "WpkX" 0 32 ∧ _ ∧ _ :=
    copyC "Wq" "WpkX" "pk" 0 1184 32 (by decide) (by decide) (by decide) σ0
      (isBytes_sub0 iP 1184 32 (by decide))
  have k1 : ∀ a, a ≠ "WpkX" → (run (copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32) σ0).arr a = σ0.arr a := c1.2.2.2
  generalize run (copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32) σ0 = σ1 at c1 k1 ⊢
  -- 2: WekX := eseed[32 : 64]
  have c2 : bytesOf (run (copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32) σ1) "WekX" 0 32 = bytesOf σ1 "eseed" 32 32 ∧
      IsBytes (run (copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32) σ1) "WekX" 0 32 ∧ _ ∧ _ :=
    copyC "Wc" "WekX" "eseed" 0 32 32 (by decide) (by decide) (by decide) σ1
      (isBytes_of_arr (k1 _ (by decide)) (isBytes_sub0 iE 32 32 (by decide)))
  have k2 : ∀ a, a ≠ "WekX" → (run (copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32) σ1).arr a = σ1.arr a := c2.2.2.2
  generalize run (copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32) σ1 = σ2 at c2 k2 ⊢
  -- 3: the base point
  have h3 := run_basePointS "Wbase" σ2
  have k3 : ∀ a, a ≠ "Wbase" → (run (KemImpl.XWing.basePointS "Wbase") σ2).arr a = σ2.arr a := h3.2.2.1
  generalize run (KemImpl.XWing.basePointS "Wbase") σ2 = σ3 at h3 k3 ⊢
  -- 4: ct_X := X25519(ek_X, 9)
  have x3 : IsBytes σ3 "WekX" 0 32 := isBytes_of_arr (k3 _ (by decide)) c2.2.1
  have h4 := X25519Proof.run_x25519 "Xe_" "WekX" "Wbase" "WctXs" (by names_ok) σ3 x3 h3.2.1
  have k4 : ∀ a, a ∉ (KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs").wa → (run (KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs") σ3).arr a = σ3.arr a :=
    fun a h => run_arr_of_not_mem _ a h σ3
  generalize run (KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs") σ3 = σ4 at h4 k4 ⊢
  -- 5: ss_X := X25519(ek_X, pk_X)
  have x4 : IsBytes σ4 "WekX" 0 32 := isBytes_of_arr (k4 _ (by decide +kernel)) x3
  have p4 : IsBytes σ4 "WpkX" 0 32 :=
    isBytes_of_arr (k4 _ (by decide +kernel)) (isBytes_of_arr (k3 _ (by decide))
      (isBytes_of_arr (k2 _ (by decide)) c1.2.1))
  have h5 := X25519Proof.run_x25519 "Xs_" "WekX" "WpkX" "WssX" (by names_ok) σ4 x4 p4
  have k5 : ∀ a, a ∉ (KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX").wa → (run (KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX") σ4).arr a = σ4.arr a :=
    fun a h => run_arr_of_not_mem _ a h σ4
  generalize run (KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX") σ4 = σ5 at h5 k5 ⊢
  -- the inputs are still in place
  have fP : σ5.arr "pk" = σ0.arr "pk" := by
    rw [k5 _ (by decide +kernel), k4 _ (by decide +kernel), k3 _ (by decide), k2 _ (by decide),
      k1 _ (by decide)]
  have fE : σ5.arr "eseed" = σ0.arr "eseed" := by
    rw [k5 _ (by decide +kernel), k4 _ (by decide +kernel), k3 _ (by decide), k2 _ (by decide),
      k1 _ (by decide)]
  -- 6: (ss_M, ct_M) := ML-KEM-768.Encaps_internal(pk_M, eseed[0 : 32])
  have bPM : bytesOf σ5 "pk" 0 1184 = pk.slice 0 1184 := by
    rw [bytesOf_of_arr fP]; exact bytesOf_sub0 bP 0 1184 (by decide)
  have bEM : bytesOf σ5 "eseed" 0 32 = e.slice 0 32 := by
    rw [bytesOf_of_arr fE]; exact bytesOf_sub0 bE 0 32 (by decide)
  have h6 := hE σ5 (isBytes_of_arr fP (isBytes_prefix iP 1184 (by decide)))
    (isBytes_of_arr fE (isBytes_prefix iE 32 (by decide))) (by
      rw [bPM]
      have : (pk.slice 0 1184).extract 1152 1184 = pk.extract 1152 1184 := by
        unfold KemSpec.Bytes.slice; rw [ByteArray.extract_extract]; rfl
      rw [this]; exact hdom)
  rw [bPM, bEM] at h6
  have k6 : ∀ a, a ∉ enS.wa → (run enS σ5).arr a = σ5.arr a :=
    fun a h => run_arr_of_not_mem _ a h σ5
  generalize run enS σ5 = σ6 at h6 k6 ⊢
  -- 7: ct[1088 : 1120] := ct_X
  have fC6 : σ6.arr "WctXs" = σ4.arr "WctXs" := by
    rw [k6 _ (by decide +kernel), k5 _ (by decide +kernel)]
  have c7 := copyC "Wc" "ct" "WctXs" 1088 0 32 (by decide) (by decide) (by decide) σ6
    (isBytes_of_arr fC6 h4.2.1)
  generalize run (copyS "Wc" ⟨"ct", 1088⟩ ⟨"WctXs", 0⟩ 32) σ6 = σ7 at c7 ⊢
  have k7 : ∀ a, a ≠ "ct" → σ7.arr a = σ6.arr a := c7.2.2.2
  -- 8: ss := Combiner(ss_M, ss_X, ct_X, pk_X)
  have fM : σ7.arr "WssM" = σ6.arr "WssM" := k7 _ (by decide)
  have fX : σ7.arr "WssX" = σ5.arr "WssX" := by rw [k7 _ (by decide), k6 _ (by decide +kernel)]
  have fC : σ7.arr "WctXs" = σ4.arr "WctXs" := by rw [k7 _ (by decide), fC6]
  have fK : σ7.arr "WpkX" = σ4.arr "WpkX" := by
    rw [k7 _ (by decide), k6 _ (by decide +kernel), k5 _ (by decide +kernel)]
  have h8 := run_combinerS "WssM" "WssX" "WctXs" "WpkX" "ss" (by names_ok) σ7
    (isBytes_of_arr fM h6.2.2.1) (isBytes_of_arr fX h5.2.1) (isBytes_of_arr fC h4.2.1)
    (isBytes_of_arr fK p4)
  generalize run (KemImpl.XWing.combinerS "WssM" "WssX" "WctXs" "WpkX" "ss") σ7 = σ8 at h8 ⊢
  have k8 : σ8.arr "ct" = σ7.arr "ct" := h8.2.2 _ (by decide) (by decide) (by decide) (by decide)
  -- the values
  have vEk3 : bytesOf σ3 "WekX" 0 32 = e.slice 32 32 := by
    rw [bytesOf_of_arr (k3 _ (by decide)), c2.1, bytesOf_of_arr (k1 _ (by decide))]
    exact bytesOf_sub0 bE 32 32 (by decide)
  have vEk4 : bytesOf σ4 "WekX" 0 32 = e.slice 32 32 := by
    rw [bytesOf_of_arr (k4 _ (by decide +kernel))]; exact vEk3
  have vPk4 : bytesOf σ4 "WpkX" 0 32 = pk.slice 1184 32 := by
    rw [bytesOf_of_arr (k4 _ (by decide +kernel)), bytesOf_of_arr (k3 _ (by decide)),
      bytesOf_of_arr (k2 _ (by decide)), c1.1]
    exact bytesOf_sub0 bP 1184 32 (by decide)
  have e1 : bytesOf σ7 "ct" 0 1120 = bytesOf σ7 "ct" 0 1088 ++ bytesOf σ7 "ct" 1088 32 :=
    bytesOf_append σ7 "ct" 0 1088 32
  have p1 : bytesOf σ7 "ct" 0 1088 = bytesOf σ6 "ct" 0 1088 :=
    bytesOf_congr _ _ _ _ _ _ _ (fun i hi => c7.2.2.1 _ (Or.inl (by omega)))
  rw [progOutput_eq, progOutput_eq, h8.1, bytesOf_of_arr k8, e1, p1, c7.1]
  rw [bytesOf_of_arr fM, bytesOf_of_arr fX, bytesOf_of_arr fC, bytesOf_of_arr fK,
    bytesOf_of_arr fC6, h6.1, h6.2.1, h5.1, h4.1, vEk4, vPk4, vEk3, h3.1]
  rfl

/-! ## Decapsulation -/

/-- ML-KEM-768 decapsulation as X-Wing's `decapsProg` runs it. -/
def deS : Stmt :=
  decapsS KemSpec.MLKEM.mlkem768 "Md" ⟨"WdkM", 0⟩ ⟨"WekM", 0⟩ ⟨"WdkM", cst (768 * 3 + 32)⟩
    ⟨"WdkM", cst (768 * 3 + 64)⟩ "WctM" "WssM"

/-- What `deS` computes, when `WekM` holds the `ek` inside `WdkM`. -/
def DecapsC : Prop := ∀ σ : State, IsBytes σ "WdkM" 0 2400 → IsBytes σ "WekM" 0 1184 →
    IsBytes σ "WctM" 0 1088 →
    bytesOf σ "WekM" 0 1184 = (bytesOf σ "WdkM" 0 2400).extract 1152 2336 →
    KemSpec.MLKEM.MatrixWithin nbAll 3 ((bytesOf σ "WekM" 0 1184).extract 1152 1184) →
    bytesOf (run deS σ) "WssM" 0 32 = KemSpec.MLKEM.decapsInternal KemSpec.MLKEM.mlkem768
      (bytesOf σ "WdkM" 0 2400) (bytesOf σ "WctM" 0 1088) ∧
    IsBytes (run deS σ) "WssM" 0 32

theorem decapsProg_eq : KemImpl.XWing.decapsProg = block [KemImpl.XWing.expandS,
    copyS "Wq" ⟨"WctM", 0⟩ ⟨"ct", 0⟩ 1088, copyS "Wq" ⟨"WctX", 0⟩ ⟨"ct", 1088⟩ 32, deS,
    KemImpl.X25519.x25519 "Xd_" "WskX" "WctX" "WssX",
    KemImpl.XWing.combinerS "WssM" "WssX" "WctX" "WpkXs" "ss"] := rfl

/-- X-Wing decapsulation (draft-06 section 5.5) agrees with the specification. -/
theorem xwing_decaps (hK : KeyGenC) (hD : DecapsC) (sk ct : Bytes) (hs : sk.size = 32)
    (hc : ct.size = 1120) (hdom : (KemSpec.XWing.domain nbAll).decaps sk ct) :
    progXWing.decaps sk ct = KemSpec.XWing.det.decaps sk ct := by
  have nd : ([("sk", sk), ("ct", ct)].map Prod.fst).Nodup := by simp
  have bS := bytesOf_progInputs [("sk", sk), ("ct", ct)] "sk" sk nd (by simp)
  have iS := isBytes_progInputs [("sk", sk), ("ct", ct)] "sk" sk nd (by simp)
  have bC := bytesOf_progInputs [("sk", sk), ("ct", ct)] "ct" ct nd (by simp)
  have iC := isBytes_progInputs [("sk", sk), ("ct", ct)] "ct" ct nd (by simp)
  rw [hs] at bS iS; rw [hc] at bC iC
  show progOutput (run KemImpl.XWing.decapsProg (progInputs [("sk", sk), ("ct", ct)])) "ss" 32 =
    KemSpec.XWing.decapsulate KemSpec.XWing.spec ct sk
  rw [decapsProg_eq, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_nil]
  generalize progInputs [("sk", sk), ("ct", ct)] = σ0 at bS iS bC iC ⊢
  -- 1: the key expansion
  have h1 := run_expandS hK σ0 iS (by rw [bS]; exact hdom)
  rw [bS] at h1
  have fC1 : (run KemImpl.XWing.expandS σ0).arr "ct" = σ0.arr "ct" :=
    run_arr_of_not_mem _ _ (by decide +kernel) σ0
  generalize run KemImpl.XWing.expandS σ0 = σ1 at h1 fC1 ⊢
  -- 2, 3: ct_M and ct_X
  have c2 := copyC "Wq" "WctM" "ct" 0 0 1088 (by decide) (by decide) (by decide) σ1
    (isBytes_of_arr fC1 (isBytes_prefix iC 1088 (by decide)))
  generalize run (copyS "Wq" ⟨"WctM", 0⟩ ⟨"ct", 0⟩ 1088) σ1 = σ2 at c2 ⊢
  have k2 : ∀ a, a ≠ "WctM" → σ2.arr a = σ1.arr a := c2.2.2.2
  have c3 := copyC "Wq" "WctX" "ct" 0 1088 32 (by decide) (by decide) (by decide) σ2
    (isBytes_of_arr ((k2 _ (by decide)).trans fC1) (isBytes_sub0 iC 1088 32 (by decide)))
  generalize run (copyS "Wq" ⟨"WctX", 0⟩ ⟨"ct", 1088⟩ 32) σ2 = σ3 at c3 ⊢
  have k3 : ∀ a, a ≠ "WctX" → σ3.arr a = σ2.arr a := c3.2.2.2
  have vCM : bytesOf σ3 "WctM" 0 1088 = ct.slice 0 1088 := by
    rw [bytesOf_of_arr (k3 _ (by decide)), c2.1, bytesOf_of_arr fC1]
    exact bytesOf_sub0 bC 0 1088 (by decide)
  have vCX : bytesOf σ3 "WctX" 0 32 = ct.slice 1088 32 := by
    rw [c3.1, bytesOf_of_arr ((k2 _ (by decide)).trans fC1)]
    exact bytesOf_sub0 bC 1088 32 (by decide)
  -- 4: ss_M := ML-KEM-768.Decaps_internal(sk_M, ct_M)
  have fD : σ3.arr "WdkM" = σ1.arr "WdkM" := (k3 _ (by decide)).trans (k2 _ (by decide))
  have fE : σ3.arr "WekM" = σ1.arr "WekM" := (k3 _ (by decide)).trans (k2 _ (by decide))
  have hz : ((KemSpec.Keccak.shake256 sk 96).slice 32 32).size = 32 := by
    unfold KemSpec.Bytes.slice; rw [ByteArray.size_extract, size_shake256]; rfl
  have lay := keyGen768_layout _ _ hz (by rw [← h1.1]; exact size_bytesOf _ _ _ _)
    (by rw [← h1.2.1]; exact size_bytesOf _ _ _ _)
  have eR : KemSpec.MLKEM.keyGenRho KemSpec.MLKEM.mlkem768 (KemSpec.XWing.mlkemCoins sk) =
      (KemSpec.MLKEM.G (((KemSpec.Keccak.shake256 sk 96).slice 0 32).push
        KemSpec.MLKEM.mlkem768.k.toUInt8)).1 := by
    unfold KemSpec.MLKEM.keyGenRho KemSpec.XWing.mlkemCoins KemSpec.Bytes.slice
    rw [ByteArray.extract_extract]; rfl
  have h4 := hD σ3 (isBytes_of_arr fD h1.2.2.2.1) (isBytes_of_arr fE h1.2.2.1)
    (isBytes_of_arr (k3 _ (by decide)) c2.2.1)
    (by rw [bytesOf_of_arr fE, bytesOf_of_arr fD, h1.1, h1.2.1]; exact lay.1.symm)
    (by rw [bytesOf_of_arr fE, h1.1, lay.2, ← eR]; exact hdom)
  rw [bytesOf_of_arr fD, h1.2.1, vCM] at h4
  have k4 : ∀ a, a ∉ deS.wa → (run deS σ3).arr a = σ3.arr a :=
    fun a h => run_arr_of_not_mem _ a h σ3
  generalize run deS σ3 = σ4 at h4 k4 ⊢
  -- 5: ss_X := X25519(sk_X, ct_X)
  have fSk : σ4.arr "WskX" = σ1.arr "WskX" := by
    rw [k4 _ (by decide +kernel), k3 _ (by decide), k2 _ (by decide)]
  have fCx : σ4.arr "WctX" = σ3.arr "WctX" := k4 _ (by decide +kernel)
  have h5 := X25519Proof.run_x25519 "Xd_" "WskX" "WctX" "WssX" (by names_ok) σ4
    (isBytes_of_arr fSk h1.2.2.2.2.2.1) (isBytes_of_arr fCx c3.2.1)
  rw [bytesOf_of_arr fSk, bytesOf_of_arr fCx, h1.2.2.2.2.1, vCX] at h5
  have k5 : ∀ a, a ≠ "WssX" → a ≠ "Xd_" ++ "ks" →
      (run (KemImpl.X25519.x25519 "Xd_" "WskX" "WctX" "WssX") σ4).arr a = σ4.arr a := h5.2.2.1
  generalize run (KemImpl.X25519.x25519 "Xd_" "WskX" "WctX" "WssX") σ4 = σ5 at h5 k5 ⊢
  -- 6: ss := Combiner(ss_M, ss_X, ct_X, pk_X)
  have gM : σ5.arr "WssM" = σ4.arr "WssM" := k5 _ (by decide) (by decide)
  have gCx : σ5.arr "WctX" = σ3.arr "WctX" := (k5 _ (by decide) (by decide)).trans fCx
  have gPk : σ5.arr "WpkXs" = σ1.arr "WpkXs" := by
    rw [k5 _ (by decide) (by decide), k4 _ (by decide +kernel), k3 _ (by decide), k2 _ (by decide)]
  have h6 := run_combinerS "WssM" "WssX" "WctX" "WpkXs" "ss" (by names_ok) σ5
    (isBytes_of_arr gM h4.2) h5.2.1 (isBytes_of_arr gCx c3.2.1)
    (isBytes_of_arr gPk h1.2.2.2.2.2.2.2)
  generalize run (KemImpl.XWing.combinerS "WssM" "WssX" "WctX" "WpkXs" "ss") σ5 = σ6 at h6 ⊢
  rw [progOutput_eq, h6.1, bytesOf_of_arr gM, bytesOf_of_arr gCx, bytesOf_of_arr gPk, h4.1, h5.1,
    vCX, h1.2.2.2.2.2.2.1]
  rfl

/-! ## Refinement -/

/-- The X-Wing programs refine draft-06's X-Wing on every input where SampleNTT finishes within
`sampleBlocks + sampleFuel` blocks, given what the three ML-KEM-768 runs inside them compute. -/
theorem xwing_refines_of (hK : KeyGenC) (hE : EncapsC) (hD : DecapsC) :
    KemSpec.RefinesOn KemSpec.XWing.sizes (KemSpec.XWing.domain nbAll) progXWing
      KemSpec.XWing.det where
  keyGen c hc hd := xwing_keyGen hK c hc hd
  encaps ek c hek hc hd := xwing_encaps hE ek c hek hc hd
  decaps dk ct hdk hct hd := xwing_decaps hK hD dk ct hdk hct hd

end KemImpl.Correct.XWingProof
