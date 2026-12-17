import KemImpl.Correct.FrodoBits
import KemImpl.Correct.PolyCommon
namespace KemImpl.Correct.FrodoProof
open CT KemImpl.Frodo
open KemSpec.Frodo (Params)

theorem shl_w (x : UInt64) (s : Nat) (hs : s < 64) : x <<< s.toUInt64 = x * (2 ^ s).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul, w_toNat' s (by omega), Nat.mod_eq_of_lt hs,
    Nat.shiftLeft_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mul_mod_mod]

theorem shl3 (x : UInt64) : x <<< (3 : UInt64) = x * (8 : Nat).toUInt64 := shl_w x 3 (by decide)
theorem shl1 (x : UInt64) : x <<< (1 : UInt64) = x * (2 : Nat).toUInt64 := shl_w x 1 (by decide)
theorem shl8 (x : UInt64) : x <<< (8 : UInt64) = x * (256 : Nat).toUInt64 := shl_w x 8 (by decide)

theorem ev_shl3 (τ : State) (i : Var) (m e : Nat) (h : τ.get i = m.toUInt64) :
    eval τ ((v i <<< 3) + cN e) = (m * 8 + e).toUInt64 := by
  show τ.get i <<< (3 : UInt64) + e.toUInt64 = _
  rw [h, shl3, w_mul', w_add']

theorem ev_lin (τ : State) (i : Var) (o D m k : Nat) (h : τ.get i = m.toUInt64) :
    eval τ (cN o + v i * cN D + cN k) = (o + m * D + k).toUInt64 := by
  show o.toUInt64 + τ.get i * D.toUInt64 + k.toUInt64 = _
  rw [h, w_mul', w_add', w_add']

theorem bytes_eq (a b : KemSpec.Bytes) (n : Nat) (ha : a.size = n) (hb : b.size = n)
    (h : ∀ i < n, a[i]! = b[i]!) : a = b := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  simp only [ByteArray.size] at ha hb
  congr 1
  apply Array.ext (by omega)
  intro i h1 h2
  have := h i (by omega)
  rwa [getElem!_bytes, getElem!_bytes, getElem!_pos a i h1, getElem!_pos b i h2] at this

theorem toUInt8_of_toNat (c : UInt64) (x : UInt8) (h : c.toNat = x.toNat) : c.toUInt8 = x :=
  UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, h, Nat.mod_eq_of_lt x.toNat_lt])

theorem run_forR_congr (i : Var) (lo hi : Exp) (b b' : Stmt) (h : ∀ τ, run b τ = run b' τ)
    (σ : State) : run (forR i lo hi b) σ = run (forR i lo hi b') σ := by
  simp only [forR, run_loop]; rw [show run b = run b' from funext h]

theorem testBit_and_ff (a : UInt64) (b : Nat) :
    (a &&& 0xFF).toNat.testBit b = (decide (b < 8) && a.toNat.testBit b) := by
  rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_comm]
  congr 1
  show Nat.testBit (2 ^ 8 - 1) b = _
  rw [Nat.testBit_two_pow_sub_one]

/-! ## Pack -/

def packV (D k : Nat) : Exp :=
  orAll (((List.range 8).filter fun e => D * e < 8 * k + 8 && 8 * k < D * e + D).map
    fun (e : Nat) => shiftBy (v ("pk_x" ++ toString e)) ((8 * k + 8 : Int) - (D * e + D))) &&& 0xFF

theorem run_pack_eq (D : Nat) (src dst : Arr) (dstOff count : Nat) (σ : State) :
    run (KemImpl.Frodo.pack D src dst dstOff count) σ =
      run (forR "i0" 0 (cN (count / 8)) (.seq
        (loads (fun e => "pk_x" ++ toString e) src (fun e => (v "i0" <<< 3) + cN e) 8)
        (stores dst (fun k => cN dstOff + v "i0" * cN D + cN k) (packV D) D))) σ :=
  run_forR_congr _ _ _ _ _ (fun τ => run_block_append _ _ τ) σ

theorem pack_byte (D : Nat) (hD : D = 15 ∨ D = 16) (k : Nat) (hk : k < D) (τ : State)
    (c : Nat → Nat) (hc : ∀ e < 8, c e < 2 ^ D)
    (hx : ∀ e < 8, (τ.get ("pk_x" ++ toString e)).toNat = c e) (b : Nat) :
    (eval τ (packV D k)).toNat.testBit b =
    (decide (b < 8) && (c ((8 * k + (7 - b)) / D)).testBit (D - 1 - (8 * k + (7 - b)) % D)) := by
  unfold packV
  show (eval τ (orAll _) &&& 0xFF).toNat.testBit b = _
  rw [testBit_and_ff]
  by_cases hb : b < 8
  · simp only [hb, decide_true, Bool.true_and]
    rw [testBit_orAll, Bool.eq_iff_iff]
    simp only [List.any_map, List.any_eq_true, List.mem_filter, List.mem_range, Function.comp,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he8, h1, h2⟩, hbit⟩
      have hD' : 0 < D := by omega
      rw [testBit_shiftBy _ _ _ (by rcases hD with rfl | rfl <;> omega)
        (by rcases hD with rfl | rfl <;> omega) b (by omega)] at hbit
      simp only [v_def, eval, hx e he8, Bool.and_eq_true, decide_eq_true_eq] at hbit
      obtain ⟨hs, hbit⟩ := hbit
      generalize hm : (↑b - ((8 * k + 8 : Int) - (D * e + D))).toNat = m at hbit
      have hmD : m < D := by
        rcases Nat.lt_or_ge m D with h | h
        · exact h
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hc e he8)
            (Nat.pow_le_pow_right (by decide) h))] at hbit
          exact absurd hbit (by decide)
      have e1 : (8 * k + (7 - b)) / D = e ∧ D - 1 - (8 * k + (7 - b)) % D = m := by
        rcases hD with rfl | rfl <;> omega
      rw [e1.1, e1.2]; exact hbit
    · intro hbit
      have hlt : (8 * k + (7 - b)) / D < 8 := by rcases hD with rfl | rfl <;> omega
      refine ⟨(8 * k + (7 - b)) / D, ⟨hlt, by rcases hD with rfl | rfl <;> omega,
        by rcases hD with rfl | rfl <;> omega⟩, ?_⟩
      rw [testBit_shiftBy _ _ _ (by rcases hD with rfl | rfl <;> omega)
        (by rcases hD with rfl | rfl <;> omega) b (by omega)]
      simp only [v_def, eval, hx _ hlt, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by rcases hD with rfl | rfl <;> omega, ?_⟩
      have e2 : (↑b - ((8 * k + 8 : Int) - (D * ((8 * k + (7 - b)) / D : Nat) + D))).toNat =
          D - 1 - (8 * k + (7 - b)) % D := by
        rcases hD with rfl | rfl <;> omega
      rw [e2]; exact hbit
  · simp [hb]

theorem getElem!_ofFn' (N : Nat) (f : Nat → Nat) (i : Nat) (h : i < N) :
    (Array.ofFn (n := N) fun k => f k.val)[i]! = f i := by
  rw [getElem!_pos _ i (by simp; exact h), Array.getElem_ofFn]

theorem arith_pack (D m k b : Nat) (hD : D = 15 ∨ D = 16) (hk : k < D) (hb : b < 8) :
    (8 * (D * m + k) + (7 - b)) / D = 8 * m + (8 * k + (7 - b)) / D ∧
    (8 * (D * m + k) + (7 - b)) % D = (8 * k + (7 - b)) % D := by
  rcases hD with rfl | rfl <;> omega

theorem run_seq (s t : Stmt) (σ : State) : run (.seq s t) σ = run t (run s σ) := rfl

theorem cell_set (σ : State) (x : Var) (w : Word) (a : Arr) (j : Nat) :
    (σ.set x w).cell a j = σ.cell a j := rfl

theorem pkx_ne_i0 : ∀ j < 8, "pk_x" ++ toString j ≠ "i0" := by decide +kernel

theorem loadsOK_pack : LoadsOK (fun e => "pk_x" ++ toString e) (fun e => (v "i0" <<< 3) + cN e) 8 := by
  decide +kernel

theorem run_pack (p : Params) (hD : p.D = 15 ∨ p.D = 16) (src dst : Arr) (dstOff G : Nat)
    (hsd : src ≠ dst) (σ : State) (hbig : dstOff + 16 * G < 2 ^ 32)
    (hc : ∀ k < 8 * G, (σ.cell src k).toNat < 2 ^ p.D) :
    bytesOf (run (KemImpl.Frodo.pack p.D src dst dstOff (8 * G)) σ) dst dstOff (p.D * G) =
      KemSpec.Frodo.pack p (Array.ofFn (n := 8 * G) fun k => (σ.cell src k).toNat) ∧
    IsBytes (run (KemImpl.Frodo.pack p.D src dst dstOff (8 * G)) σ) dst dstOff (p.D * G) ∧
    (∀ j, (j < dstOff ∨ dstOff + p.D * G ≤ j) →
      (run (KemImpl.Frodo.pack p.D src dst dstOff (8 * G)) σ).cell dst j = σ.cell dst j) ∧
    (∀ a, a ≠ dst → (run (KemImpl.Frodo.pack p.D src dst dstOff (8 * G)) σ).arr a = σ.arr a) := by
  have hD16 : p.D ≤ 16 := by omega
  rw [run_pack_eq, show 8 * G / 8 = G by omega]
  generalize hC : (Array.ofFn (n := 8 * G) fun k => (σ.cell src k).toNat) = C
  have hCsize : C.size = 8 * G := by rw [← hC]; simp
  have hCget : ∀ i < 8 * G, C[i]! = (σ.cell src i).toNat := fun i hi => by
    rw [← hC]; exact getElem!_ofFn' (8 * G) (fun k => (σ.cell src k).toNat) i hi
  have hpsize : (KemSpec.Frodo.pack p C).size = p.D * G := by
    rw [size_pack, hCsize, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]
  have key := PolyProof.run_forR "i0" (cN G) _ σ G (by omega) rfl
    (fun m τ => (∀ j < p.D * m, (τ.cell dst (dstOff + j)).toNat = (KemSpec.Frodo.pack p C)[j]!.toNat) ∧
      (∀ j, (j < dstOff ∨ dstOff + p.D * m ≤ j) → τ.cell dst j = σ.cell dst j) ∧
      (∀ a, a ≠ dst → τ.arr a = σ.arr a))
    ⟨fun j hj => by omega, fun _ _ => rfl, fun _ _ => rfl⟩ (by
      intro m hm τ ⟨I1, I2, I3⟩
      rw [run_seq]
      have hi0 : (τ.set "i0" m.toUInt64).get "i0" = m.toUInt64 := State.get_set_self _ _ _
      obtain ⟨L1, L2, L3⟩ := run_loads _ src _ 8 loadsOK_pack (τ.set "i0" m.toUInt64)
      generalize run (loads _ src _ 8) (τ.set "i0" m.toUInt64) = τ2 at L1 L2 L3
      have hx : ∀ e < 8, (τ2.get ("pk_x" ++ toString e)).toNat = (σ.cell src (m * 8 + e)).toNat := by
        intro e he
        rw [L1 e he, ev_shl3 _ _ _ _ hi0, w_toNat' _ (by omega), cell_set]
        unfold State.cell; rw [I3 src hsd]
      have hi0' : τ2.get "i0" = m.toUInt64 := by
        rw [L2 "i0" pkx_ne_i0, hi0]
      have hmD : p.D * m + p.D ≤ 16 * G := by
        have h1 : (m + 1) * p.D ≤ G * p.D := Nat.mul_le_mul_right _ (by omega)
        have h2 : G * p.D ≤ G * 16 := Nat.mul_le_mul_left _ hD16
        rw [Nat.add_mul, Nat.one_mul] at h1
        rw [Nat.mul_comm p.D m]; omega
      have hidx : ∀ k < p.D, (eval τ2 (cN dstOff + v "i0" * cN p.D + cN k)).toNat =
          dstOff + p.D * m + k := fun k hk => by
        rw [ev_lin _ _ _ _ _ _ hi0', Nat.mul_comm m p.D, w_toNat' _ (by omega)]
      obtain ⟨S1, S2, S3, -⟩ := run_stores dst (fun k => cN dstOff + v "i0" * cN p.D + cN k)
        (packV p.D) p.D τ2 (fun i hi j hj hij => by rw [hidx i hi, hidx j hj]; omega)
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun a ha => ?_⟩
      · by_cases hjm : j < p.D * m
        · rw [S2 (dstOff + j) (fun k hk => by rw [hidx k hk]; omega)]
          unfold State.cell; rw [L3 dst]
          exact I1 j hjm
        · obtain ⟨k, rfl⟩ : ∃ k, j = p.D * m + k := ⟨j - p.D * m, by omega⟩
          have hk : k < p.D := by rw [Nat.mul_succ] at hj; omega
          have e1 := S1 k hk
          rw [hidx k hk] at e1
          rw [← Nat.add_assoc, e1]
          apply Nat.eq_of_testBit_eq
          intro b
          rw [pack_byte p.D hD k hk τ2 (fun e => (σ.cell src (m * 8 + e)).toNat)
            (fun e he => hc _ (by omega)) hx b, pack_get p C _ (by
              rw [hCsize, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
              have := Nat.mul_le_mul_left p.D (show m + 1 ≤ G by omega)
              omega) b]
          by_cases hb : b < 8
          · obtain ⟨a1, a2⟩ := arith_pack p.D m k b hD hk hb
            have hlt : (8 * k + (7 - b)) / p.D < 8 := by rcases hD with h | h <;> rw [h] <;> omega
            rw [a1, a2, hCget _ (by omega), Nat.mul_comm 8 m]
          · simp [hb]
      · rw [S2 j (fun k hk => by rw [hidx k hk]; rw [Nat.mul_succ] at hj; omega)]
        unfold State.cell; rw [L3 dst]
        exact I2 j (by rw [Nat.mul_succ] at hj; omega)
      · rw [S3 a ha, L3 a]; exact I3 a ha)
  obtain ⟨F1, F2, F3⟩ := key
  refine ⟨bytes_eq _ _ (p.D * G) (size_bytesOf _ _ _ _) hpsize (fun i hi => ?_),
    fun i hi => ?_, F2, F3⟩
  · rw [bytesOf_get _ _ _ _ _ hi]; exact toUInt8_of_toNat _ _ (F1 i hi)
  · rw [F1 i hi]; exact UInt8.toNat_lt _


/-! ## Loads ORed into accumulators -/

/-- `y := src[I k]; A k := A k ||| G k` for `k < n`, where `G k` reads only `y`. -/
theorem run_orAcc (y : Var) (src : Arr) (I : Nat → Exp) (S : Nat → Stmt) (A : Nat → Var)
    (G : Nat → Exp) (hAy : ∀ k, A k ≠ y) (hI : ∀ k, ∀ x ∈ (I k).vars, x ≠ y ∧ ∀ j, A j ≠ x)
    (hG : ∀ k, ∀ x ∈ (G k).vars, x = y) (n : Nat)
    (hS : ∀ k < n, ∀ τ, run (S k) τ = τ.set (A k) (τ.get (A k) ||| eval τ (G k))) (σ : State) :
    (∀ x, x ≠ y → ∀ b,
      ((run (block ((List.range n).map fun k => block [ld y src (I k), S k])) σ).get x).toNat.testBit b =
      ((σ.get x).toNat.testBit b || (List.range n).any fun k =>
        decide (A k = x) && (eval (σ.set y (σ.cell src (eval σ (I k)).toNat)) (G k)).toNat.testBit b)) ∧
    (∀ x, x ≠ y → (∀ k < n, A k ≠ x) →
      (run (block ((List.range n).map fun k => block [ld y src (I k), S k])) σ).get x = σ.get x) ∧
    (∀ a, (run (block ((List.range n).map fun k => block [ld y src (I k), S k])) σ).arr a = σ.arr a) := by
  induction n with
  | zero => exact ⟨fun x _ b => by simp [run_block_nil], fun _ _ _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun k hk => hS k (by omega))
    rw [run_block_map_succ]
    generalize run (block ((List.range n).map fun k => block [ld y src (I k), S k])) σ = ρ at ih1 ih2 ih3
    have hIn : eval ρ (I n) = eval σ (I n) :=
      eval_congr _ _ _ (fun x hx => ih2 x (hI n x hx).1 (fun k _ => (hI n x hx).2 k))
    have hcell : ρ.cell src (eval σ (I n)).toNat = σ.cell src (eval σ (I n)).toNat := by
      unfold State.cell; rw [ih3]
    have hrun : run (block [ld y src (I n), S n]) ρ =
        (ρ.set y (σ.cell src (eval σ (I n)).toNat)).set (A n)
          (ρ.get (A n) ||| eval (σ.set y (σ.cell src (eval σ (I n)).toNat)) (G n)) := by
      show run (S n) (ρ.set y (ρ.load src (eval ρ (I n)))) = _
      rw [hS n (by omega), State.load_eq_cell, hIn, hcell, State.get_set_ne _ _ _ _ (Ne.symm (hAy n))]
      congr 2
      exact eval_congr _ _ _ (fun x hx => by rw [hG n x hx, State.get_set_self, State.get_set_self])
    rw [hrun]
    refine ⟨fun x hxy b => ?_, fun x hxy hA => ?_, fun a => ih3 a⟩
    · rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      by_cases hx : A n = x
      · subst hx
        rw [State.get_set_self, UInt64.toNat_or, Nat.testBit_or, ih1 _ hxy]
        simp [Bool.or_assoc]
      · rw [State.get_set_ne _ _ _ _ hx, State.get_set_ne _ _ _ _ (Ne.symm hxy), ih1 x hxy]
        simp [hx]
    · rw [State.get_set_ne _ _ _ _ (hA n (by omega)), State.get_set_ne _ _ _ _ (Ne.symm hxy)]
      exact ih2 x hxy (fun k hk => hA k (by omega))

theorem testBit_u64_ge (x : UInt64) (b : Nat) (hb : 64 ≤ b) : x.toNat.testBit b = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) hb))

theorem any_range_iff (n : Nat) (f : Nat → Bool) :
    (List.range n).any f = true ↔ ∃ k < n, f k = true := by
  simp [List.any_eq_true]

theorem bit_eq (Y Z : Nat → Nat) (P Q : Prop) [Decidable P] [Decidable Q] (a a' c c' : Nat)
    (hP : P ↔ Q) (ha : P → a = a') (hc : P → c = c') (hY : P → Y a = Z a) :
    (decide P && (Y a).testBit c) = (decide Q && (Z a').testBit c') := by
  by_cases h : P
  · rw [hY h, ha h, hc h]; simp [h, hP.mp h]
  · simp [h, show ¬ Q from fun hq => h (hP.mpr hq)]

theorem testBit_mask (a : UInt64) (D i : Nat) (hD : D ≤ 64) :
    (a &&& (2 ^ D - 1).toUInt64).toNat.testBit i = (decide (i < D) && a.toNat.testBit i) := by
  rw [UInt64.toNat_and, Nat.testBit_and, w_toNat' _ (by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hD; omega), Nat.testBit_two_pow_sub_one,
    Bool.and_comm]

/-- A byte shifted left by `s ≥ 0`: bit `b` is bit `b - s` of the byte. -/
theorem testBit_byteShift (σ : State) (y : Var) (s : Nat) (hs : s < 64) (b : Nat) (hb : b < 64) :
    (eval σ (shiftBy (v y) (s : Int))).toNat.testBit b =
      (decide (s ≤ b) && (σ.get y).toNat.testBit (b - s)) := by
  rw [testBit_shiftBy _ _ _ (by omega) (by omega) b hb]
  simp only [v_def, eval]
  by_cases h : s ≤ b
  · simp only [show (s : Int) ≤ b by omega, h, decide_true, Bool.true_and]
    congr 1; omega
  · simp [h, show ¬ (s : Int) ≤ b by omega]

/-! ## Unpack -/

def upS (D k : Nat) : Stmt :=
  if k < 8 then "up_hi" ::= v "up_hi" ||| shiftBy (v "up_y") (8 * (7 - k))
  else "up_lo" ::= v "up_lo" ||| shiftBy (v "up_y") (8 * (D - 1 - k))

def upA (k : Nat) : Var := if k < 8 then "up_hi" else "up_lo"

def upG (D k : Nat) : Exp :=
  if k < 8 then shiftBy (v "up_y") ((8 * (7 - k) : Nat) : Int)
  else shiftBy (v "up_y") ((8 * (D - 1 - k) : Nat) : Int)

def upV (D e : Nat) : Exp :=
  let hi := v "up_hi"
  let lo := v "up_lo"
  let L := 8 * (D - 8)
  let s := D * (7 - e)
  let val :=
    if s ≥ L then shiftBy hi (-((s - L : Nat) : Int))
    else if s + D ≤ L then shiftBy lo (-(s : Int))
    else shiftBy hi (L - s) ||| shiftBy lo (-(s : Int))
  val &&& cN (2 ^ D - 1)

theorem run_unpack_eq (D : Nat) (src : Arr) (srcOff : Nat) (dst : Arr) (count : Nat) (σ : State) :
    run (KemImpl.Frodo.unpack D src srcOff dst count) σ =
      run (forR "i0" 0 (cN (count / 8)) (.seq (.seq (block ["up_hi" ::= 0, "up_lo" ::= 0])
        (block ((List.range D).map fun k =>
          block [ld "up_y" src (cN srcOff + v "i0" * cN D + cN k), upS D k])))
        (stores dst (fun e => (v "i0" <<< 3) + cN e) (upV D) 8))) σ :=
  run_forR_congr _ _ _ _ _ (fun τ => by rw [run_block_append, run_block_append]; rfl) σ

theorem upS_run (D : Nat) (hD : D ≤ 16) (k : Nat) (hk : k < D) (τ : State) :
    run (upS D k) τ = τ.set (upA k) (τ.get (upA k) ||| eval τ (upG D k)) := by
  unfold upS upA upG
  split
  · rename_i h
    show τ.set _ (τ.get "up_hi" ||| eval τ (shiftBy (v "up_y") _)) = _
    rw [show ((8 * (7 - k) : Nat) : Int) = 8 * (7 - (k : Int)) by omega]
  · rename_i h
    show τ.set _ (τ.get "up_lo" ||| eval τ (shiftBy (v "up_y") _)) = _
    rw [show ((8 * (D - 1 - k) : Nat) : Int) = 8 * ((D : Int) - 1 - (k : Int)) by omega]

theorem vars_shiftBy (e : Exp) (s : Int) : (shiftBy e s).vars = e.vars := by
  unfold shiftBy; split
  · rfl
  · split <;> simp [Exp.vars, cN]

theorem byte_testBit_high (y : Nat) (hy : y < 256) (j : Nat) (hj : 8 ≤ j) : y.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy
    (show 2 ^ 8 ≤ 2 ^ j from Nat.pow_le_pow_right (by decide) hj))

theorem hi_closed (D : Nat) (hD : D ≤ 16) (hD8 : 8 ≤ D) (Y : Nat → Nat) (hY : ∀ k < D, Y k < 256)
    (F : Nat → State) (hF : ∀ k < D, ((F k).get "up_y").toNat = Y k) (b : Nat) :
    (false || (List.range D).any fun k =>
      decide (upA k = "up_hi") && (eval (F k) (upG D k)).toNat.testBit b) =
    (decide (b < 64) && (Y (7 - b / 8)).testBit (b % 8)) := by
  rw [Bool.false_or]
  by_cases hb : b < 64
  · rw [Bool.eq_iff_iff, any_range_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hb, true_and]
    constructor
    · rintro ⟨k, hk, hA, hbit⟩
      have hk8 : k < 8 := by
        unfold upA at hA; split at hA
        · assumption
        · exact absurd hA (by decide)
      unfold upG at hbit
      simp only [hk8, ↓reduceIte] at hbit
      rw [testBit_byteShift _ _ _ (by omega) b hb, hF k hk] at hbit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
      obtain ⟨h1, h2⟩ := hbit
      have h3 : b - 8 * (7 - k) < 8 := by
        rcases Nat.lt_or_ge (b - 8 * (7 - k)) 8 with h | h
        · exact h
        · rw [byte_testBit_high _ (hY k hk) _ h] at h2
          exact absurd h2 (by decide)
      rw [show 7 - b / 8 = k by omega, show b % 8 = b - 8 * (7 - k) by omega]; exact h2
    · intro h
      refine ⟨7 - b / 8, by omega, by unfold upA; simp [show 7 - b / 8 < 8 by omega], ?_⟩
      unfold upG
      simp only [show 7 - b / 8 < 8 by omega, ↓reduceIte]
      rw [testBit_byteShift _ _ _ (by omega) b hb, hF _ (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      rw [show b - 8 * (7 - (7 - b / 8)) = b % 8 by omega]; exact h
  · simp only [hb, decide_false, Bool.false_and]
    rw [← Bool.not_eq_true, any_range_iff]
    rintro ⟨k, hk, h⟩
    rw [testBit_u64_ge _ _ (by omega), Bool.and_false] at h
    exact absurd h (by decide)

theorem lo_closed (D : Nat) (hD : D ≤ 16) (Y : Nat → Nat) (hY : ∀ k < D, Y k < 256)
    (F : Nat → State) (hF : ∀ k < D, ((F k).get "up_y").toNat = Y k) (b : Nat) :
    (false || (List.range D).any fun k =>
      decide (upA k = "up_lo") && (eval (F k) (upG D k)).toNat.testBit b) =
    (decide (b < 8 * (D - 8)) && (Y (D - 1 - b / 8)).testBit (b % 8)) := by
  rw [Bool.false_or]
  by_cases hb : b < 64
  · rw [Bool.eq_iff_iff, any_range_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, hA, hbit⟩
      have hk8 : ¬ k < 8 := by
        unfold upA at hA; split at hA
        · exact absurd hA (by decide)
        · assumption
      unfold upG at hbit
      simp only [hk8, ↓reduceIte] at hbit
      rw [testBit_byteShift _ _ _ (by omega) b hb, hF k hk] at hbit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
      obtain ⟨h1, h2⟩ := hbit
      have h3 : b - 8 * (D - 1 - k) < 8 := by
        rcases Nat.lt_or_ge (b - 8 * (D - 1 - k)) 8 with h | h
        · exact h
        · rw [byte_testBit_high _ (hY k hk) _ h] at h2
          exact absurd h2 (by decide)
      refine ⟨by omega, ?_⟩
      rw [show D - 1 - b / 8 = k by omega, show b % 8 = b - 8 * (D - 1 - k) by omega]; exact h2
    · rintro ⟨hbL, h⟩
      refine ⟨D - 1 - b / 8, by omega, by unfold upA; simp [show ¬ D - 1 - b / 8 < 8 by omega], ?_⟩
      unfold upG
      simp only [show ¬ D - 1 - b / 8 < 8 by omega, ↓reduceIte]
      rw [testBit_byteShift _ _ _ (by omega) b hb, hF _ (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      rw [show b - 8 * (D - 1 - (D - 1 - b / 8)) = b % 8 by omega]; exact h
  · simp only [show ¬ b < 8 * (D - 8) by omega, decide_false, Bool.false_and]
    rw [← Bool.not_eq_true, any_range_iff]
    rintro ⟨k, hk, h⟩
    rw [testBit_u64_ge _ _ (by omega), Bool.and_false] at h
    exact absurd h (by decide)

theorem fin1 (Y : Nat → Nat) (P1 P2 : Prop) [Decidable P1] [Decidable P2] (a a' c c' : Nat)
    (h1 : P1) (h2 : P2) (ha : a = a') (hc : c = c') :
    (decide P1 && (decide P2 && (Y a).testBit c)) = (Y a').testBit c' := by
  subst ha hc; simp [h1, h2]

theorem fin2a (Y : Nat → Nat) (A B C E : Prop) [Decidable A] [Decidable B] [Decidable C]
    [Decidable E] (a1 c1 a2 c2 a' c' : Nat) (h : ¬ (A ∧ B)) (hC : C) (hE : E) (ha : a2 = a')
    (hc : c2 = c') :
    ((decide A && (decide B && (Y a1).testBit c1)) || (decide C && (decide E && (Y a2).testBit c2))) =
      (Y a').testBit c' := by
  subst ha hc
  by_cases hA : A
  · simp [hA, show ¬ B from fun hB => h ⟨hA, hB⟩, hC, hE]
  · simp [hA, hC, hE]

theorem fin2b (Y : Nat → Nat) (A B C E : Prop) [Decidable A] [Decidable B] [Decidable C]
    [Decidable E] (a1 c1 a2 c2 a' c' : Nat) (hA : A) (hB : B) (h : ¬ (C ∧ E)) (ha : a1 = a')
    (hc : c1 = c') :
    ((decide A && (decide B && (Y a1).testBit c1)) || (decide C && (decide E && (Y a2).testBit c2))) =
      (Y a').testBit c' := by
  subst ha hc
  by_cases hC : C
  · simp [hA, hB, hC, show ¬ E from fun hE => h ⟨hC, hE⟩]
  · simp [hA, hB, hC]

theorem unpack_entry (D : Nat) (hD : D = 15 ∨ D = 16) (e : Nat) (he : e < 8) (τ : State)
    (Y : Nat → Nat)
    (hhi : ∀ b, (τ.get "up_hi").toNat.testBit b =
      (decide (b < 64) && (Y (7 - b / 8)).testBit (b % 8)))
    (hlo : ∀ b, (τ.get "up_lo").toNat.testBit b =
      (decide (b < 8 * (D - 8)) && (Y (D - 1 - b / 8)).testBit (b % 8)))
    (i : Nat) :
    (eval τ (upV D e)).toNat.testBit i =
      (decide (i < D) && (Y ((e * D + (D - 1 - i)) / 8)).testBit (7 - (e * D + (D - 1 - i)) % 8)) := by
  dsimp only [upV]
  rw [eval_and, eval_cN, testBit_mask _ _ _ (by omega)]
  by_cases hi : i < D
  · simp only [hi, decide_true, Bool.true_and]
    by_cases hsl : D * (7 - e) + i < 8 * (D - 8)
    all_goals rcases hD with rfl | rfl
    all_goals
      split
      · rw [testBit_shiftBy _ _ _ (by omega) (by omega) i (by omega)]
        simp only [v_def, eval, hhi]
        exact fin1 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      · split
        · rw [testBit_shiftBy _ _ _ (by omega) (by omega) i (by omega)]
          simp only [v_def, eval, hlo]
          exact fin1 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        · rw [eval_or, UInt64.toNat_or, Nat.testBit_or,
            testBit_shiftBy _ _ _ (by omega) (by omega) i (by omega),
            testBit_shiftBy _ _ _ (by omega) (by omega) i (by omega)]
          simp only [v_def, eval, hhi, hlo]
          first
          | exact fin2a _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
          | exact fin2b _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp [hi]

theorem mul8_add (m e D : Nat) : (8 * m + e) * D = 8 * (D * m) + e * D := by
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm m D]

theorem upA_ne (k : Nat) (x : Var) (h1 : x ≠ "up_hi") (h2 : x ≠ "up_lo") : upA k ≠ x := by
  unfold upA; split
  · exact fun h => h1 h.symm
  · exact fun h => h2 h.symm

theorem cell_byte_toNat (σ : State) (A : Arr) (o n i : Nat) (hb : IsBytes σ A o n) (hi : i < n) :
    (bytesOf σ A o n)[i]!.toNat = (σ.cell A (o + i)).toNat := by
  rw [bytesOf_get _ _ _ _ _ hi, UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (hb i hi)]

theorem run_unpack (p : Params) (hD : p.D = 15 ∨ p.D = 16) (src : Arr) (srcOff : Nat) (dst : Arr)
    (G : Nat) (hsd : src ≠ dst) (σ : State) (hbig : srcOff + 16 * G < 2 ^ 32)
    (hb : IsBytes σ src srcOff (p.D * G)) :
    (∀ k < 8 * G, ((run (KemImpl.Frodo.unpack p.D src srcOff dst (8 * G)) σ).cell dst k).toNat =
      (KemSpec.Frodo.unpack p (bytesOf σ src srcOff (p.D * G)) (8 * G))[k]!) ∧
    (∀ j, 8 * G ≤ j → (run (KemImpl.Frodo.unpack p.D src srcOff dst (8 * G)) σ).cell dst j =
      σ.cell dst j) ∧
    (∀ a, a ≠ dst → (run (KemImpl.Frodo.unpack p.D src srcOff dst (8 * G)) σ).arr a = σ.arr a) := by
  have hD16 : p.D ≤ 16 := by omega
  have hD8 : 8 ≤ p.D := by omega
  rw [run_unpack_eq, show 8 * G / 8 = G by omega]
  generalize ho : bytesOf σ src srcOff (p.D * G) = o
  have hosize : o.size = p.D * G := by rw [← ho, size_bytesOf]
  have key := PolyProof.run_forR "i0" (cN G) _ σ G (by omega) rfl
    (fun m τ => (∀ k < 8 * m, (τ.cell dst k).toNat = (KemSpec.Frodo.unpack p o (8 * G))[k]!) ∧
      (∀ j, 8 * m ≤ j → τ.cell dst j = σ.cell dst j) ∧
      (∀ a, a ≠ dst → τ.arr a = σ.arr a))
    ⟨fun k hk => by omega, fun _ _ => rfl, fun _ _ => rfl⟩ (by
      intro m hm τ ⟨I1, I2, I3⟩
      rw [run_seq, run_seq]
      have hmD : p.D * m + p.D ≤ p.D * G := by
        have := Nat.mul_le_mul_left p.D (show m + 1 ≤ G by omega)
        rw [Nat.mul_succ] at this; exact this
      have hDG : p.D * G ≤ 16 * G := Nat.mul_le_mul_right _ hD16
      -- the two accumulators start at zero
      generalize hρ0 : run (block ["up_hi" ::= 0, "up_lo" ::= 0]) (τ.set "i0" m.toUInt64) = ρ0
      have r0hi : ρ0.get "up_hi" = 0 := by
        rw [← hρ0]; show (((τ.set "i0" _).set "up_hi" 0).set "up_lo" 0).get "up_hi" = 0
        rw [State.get_set_ne _ _ _ _ (by decide), State.get_set_self]
      have r0lo : ρ0.get "up_lo" = 0 := by
        rw [← hρ0]; exact State.get_set_self _ _ _
      have r0i : ρ0.get "i0" = m.toUInt64 := by
        rw [← hρ0]; show (((τ.set "i0" _).set "up_hi" 0).set "up_lo" 0).get "i0" = _
        rw [State.get_set_ne _ _ _ _ (by decide), State.get_set_ne _ _ _ _ (by decide),
          State.get_set_self]
      have r0a : ∀ a, ρ0.arr a = τ.arr a := by intro a; rw [← hρ0]; rfl
      -- the bytes of group m
      have hidx : ∀ k < p.D, (eval ρ0 (cN srcOff + v "i0" * cN p.D + cN k)).toNat =
          srcOff + p.D * m + k := fun k hk => by
        rw [ev_lin _ _ _ _ _ _ r0i, Nat.mul_comm m p.D, w_toNat' _ (by omega)]
      have hcell : ∀ k < p.D, (ρ0.cell src (eval ρ0 (cN srcOff + v "i0" * cN p.D + cN k)).toNat) =
          σ.cell src (srcOff + p.D * m + k) := fun k hk => by
        rw [hidx k hk]; unfold State.cell; rw [r0a, I3 src hsd]
      have hY : ∀ k < p.D, (σ.cell src (srcOff + p.D * m + k)).toNat < 256 := fun k hk => by
        have := hb (p.D * m + k) (by omega); rwa [← Nat.add_assoc] at this
      obtain ⟨O1, O2, O3⟩ := run_orAcc "up_y" src (fun k => cN srcOff + v "i0" * cN p.D + cN k)
        (upS p.D) upA (upG p.D) (fun k => upA_ne k _ (by decide) (by decide))
        (fun k x hx => by
          simp [Exp.vars, cN] at hx; subst hx
          exact ⟨by decide, fun j => upA_ne j _ (by decide) (by decide)⟩)
        (fun k x hx => by
          unfold upG at hx; split at hx <;> simpa [vars_shiftBy, Exp.vars] using hx)
        p.D (fun k hk τ => upS_run p.D hD16 k hk τ) ρ0
      generalize run (block ((List.range p.D).map fun k =>
        block [ld "up_y" src (cN srcOff + v "i0" * cN p.D + cN k), upS p.D k])) ρ0 = ρ1 at O1 O2 O3
      have hhi : ∀ b, (ρ1.get "up_hi").toNat.testBit b = (decide (b < 64) &&
          ((fun k => (σ.cell src (srcOff + p.D * m + k)).toNat) (7 - b / 8)).testBit (b % 8)) := by
        intro b
        rw [O1 _ (by decide), r0hi, UInt64.toNat_zero, Nat.zero_testBit]
        exact hi_closed p.D hD16 hD8 _ hY (fun k => ρ0.set "up_y"
          (ρ0.cell src (eval ρ0 (cN srcOff + v "i0" * cN p.D + cN k)).toNat))
          (fun k hk => by rw [State.get_set_self, hcell k hk]) b
      have hlo : ∀ b, (ρ1.get "up_lo").toNat.testBit b = (decide (b < 8 * (p.D - 8)) &&
          ((fun k => (σ.cell src (srcOff + p.D * m + k)).toNat) (p.D - 1 - b / 8)).testBit (b % 8)) := by
        intro b
        rw [O1 _ (by decide), r0lo, UInt64.toNat_zero, Nat.zero_testBit]
        exact lo_closed p.D hD16 _ hY (fun k => ρ0.set "up_y"
          (ρ0.cell src (eval ρ0 (cN srcOff + v "i0" * cN p.D + cN k)).toNat))
          (fun k hk => by rw [State.get_set_self, hcell k hk]) b
      have r1i : ρ1.get "i0" = m.toUInt64 := by
        rw [O2 _ (by decide) (fun k _ => upA_ne k _ (by decide) (by decide)), r0i]
      have hsidx : ∀ e < 8, (eval ρ1 ((v "i0" <<< 3) + cN e)).toNat = 8 * m + e := fun e he => by
        rw [ev_shl3 _ _ _ _ r1i, w_toNat' _ (by omega)]; omega
      obtain ⟨S1, S2, S3, -⟩ := run_stores dst (fun e => (v "i0" <<< 3) + cN e) (upV p.D) 8 ρ1
        (fun i hi j hj hij => by rw [hsidx i hi, hsidx j hj]; omega)
      have hρ1c : ∀ j, ρ1.cell dst j = τ.cell dst j := fun j => by
        unfold State.cell; rw [O3, r0a]
      refine ⟨fun k hk => ?_, fun j hj => ?_, fun a ha => ?_⟩
      · by_cases hkm : k < 8 * m
        · rw [S2 k (fun e he => by rw [hsidx e he]; omega), hρ1c]; exact I1 k hkm
        · obtain ⟨e, rfl⟩ : ∃ e, k = 8 * m + e := ⟨k - 8 * m, by omega⟩
          have he : e < 8 := by omega
          have e1 := S1 e he
          rw [hsidx e he] at e1
          rw [e1]
          apply Nat.eq_of_testBit_eq
          intro i
          rw [unpack_entry p.D hD e he ρ1 (fun k => (σ.cell src (srcOff + p.D * m + k)).toNat) hhi hlo i, (unpack_get p o (8 * G) (8 * m + e) (by omega)).1 i,
            bitsMSB_getD]
          by_cases hi : i < p.D
          · have ht : (8 * m + e) * p.D + (p.D - 1 - i) =
                8 * (p.D * m) + (e * p.D + (p.D - 1 - i)) := by rw [mul8_add]; omega
            have hlt : (e * p.D + (p.D - 1 - i)) / 8 < p.D := by
              rcases hD with h | h <;> rw [h] at hi ⊢ <;> omega
            rw [ht, ← ho, cell_byte_toNat _ _ _ _ _ hb (by omega)]
            simp only [hi, decide_true, Bool.true_and]
            rw [size_bytesOf, show (8 * (p.D * m) + (e * p.D + (p.D - 1 - i))) / 8 =
              p.D * m + (e * p.D + (p.D - 1 - i)) / 8 by omega,
              show (8 * (p.D * m) + (e * p.D + (p.D - 1 - i))) % 8 = (e * p.D + (p.D - 1 - i)) % 8 by omega]
            simp only [show 8 * (p.D * m) + (e * p.D + (p.D - 1 - i)) < 8 * (p.D * G) by omega,
              decide_true, Bool.true_and]
            rw [← Nat.add_assoc]
          · simp [hi]
      · rw [S2 j (fun e he => by rw [hsidx e he]; omega), hρ1c]; exact I2 j (by omega)
      · rw [S3 a ha, O3, r0a]; exact I3 a ha)
  exact key

end KemImpl.Correct.FrodoProof
