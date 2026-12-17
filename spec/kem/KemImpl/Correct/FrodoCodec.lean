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


end KemImpl.Correct.FrodoProof
