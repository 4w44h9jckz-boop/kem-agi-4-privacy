import KemImpl.Correct.FrodoMatrix

/-!
# FrodoKEM with SHAKE: the programs refine the specification

`frodo_refines`: for the six SHAKE parameter sets (FrodoKEM-640, -976 and -1344, salted and
ephemeral), the constant-time key generation, encapsulation and decapsulation programs
(`KemImpl.Frodo`) return what the specification (`KemSpec.Frodo`) returns, on every input of
the right lengths.
-/

namespace KemImpl.Correct.FrodoProof
open CT KemImpl.Frodo
open KemSpec.Frodo (Params)
open KemImpl.Correct.KSponge (run_fshake KSpongeNames spongeVars)
open KemImpl.Correct.KPKE (bytesOf_append bytesOf_congr' cell_of_arr bytesOf_extract)

/-- What the proofs use of a SHAKE parameter set. -/
structure ShakeOK (p : Params) : Prop where
  prg : p.prg = .shake
  D : p.D = 15 ∨ p.D = 16
  B : p.B = 2 ∨ p.B = 3 ∨ p.B = 4
  nbar : p.nbar = 8
  n : p.n < 2 ^ 11
  sec : p.lenSec = 8 * p.B
  se : p.lenSE ≤ 64
  salt : p.lenSalt ≤ 64
  T : ∀ i < p.d, p.T[i]! < 2 ^ 15
  d : p.d < 2 ^ 8

theorem keyGen_eq (p : Params) (h : ShakeOK p) : KemImpl.Frodo.keyGen p = block [
    shake p "rand" (p.lenSec + p.lenSE) 16 "seedA" 0 16,
    st "sein" 0 0x5F,
    copyArr "cp_" "sein" "rand" p.lenSE 1 p.lenSec,
    shake p "sein" 0 (1 + p.lenSE) "rb" 0 (4 * p.n * 8),
    sampleMatrix p "rb" 0 "ST" (8 * p.n),
    sampleMatrix p "rb" (8 * p.n) "E" (8 * p.n),
    copyArr "cp_" "ga_in" "seedA" 16 2 0,
    forR "i0" 0 (cN p.n) (kgBody p),
    copyArr "cp_" "pk" "seedA" 16,
    pack p.D "Bm" "pk" 16 (8 * p.n),
    shake p "pk" 0 p.pkBytes "pkhA" 0 p.lenSec,
    copyArr "cp_" "sk" "rand" p.lenSec,
    copyArr "cp_" "sk" "pk" p.pkBytes p.lenSec 0,
    forR "i0" 0 (cN (8 * p.n)) (block [
      ld "w_lo" "ST" (v "i0"),
      st "sk" (cN (p.lenSec + p.pkBytes) + (v "i0" <<< 1)) (v "w_lo" &&& 0xFF),
      st "sk" (cN (p.lenSec + p.pkBytes + 1) + (v "i0" <<< 1)) (v "w_lo" >>> 8)]),
    copyArr "cp_" "sk" "pkhA" p.lenSec (p.lenSec + p.pkBytes + 2 * p.n * 8) 0] := by
  unfold KemImpl.Frodo.keyGen genSetup
  rw [h.prg]; simp only [h.nbar, Nat.mul_comm p.n 8]; rfl

/-! ## Inputs -/

theorem bytes_append_assoc (a b c : KemSpec.Bytes) : a ++ (b ++ c) = a ++ b ++ c := by
  apply KemImpl.Correct.Sponge.bytes_ext
  simp [ByteArray.data_append, Array.append_assoc]

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem input_slice (σ : State) (A : Arr) (b : KemSpec.Bytes) (hb : bytesOf σ A 0 b.size = b)
    (off len : Nat) (h : off + len ≤ b.size) : bytesOf σ A off len = b.slice off len := by
  unfold KemSpec.Bytes.slice
  rw [← hb, bytesOf_extract _ _ _ _ _ _ (by omega) h, Nat.zero_add, Nat.add_sub_cancel_left]

theorem isBytes_sub (σ : State) (A : Arr) (o n off len : Nat) (hb : IsBytes σ A o n)
    (h : off + len ≤ n) : IsBytes σ A (o + off) len := fun i hi => by
  rw [Nat.add_assoc]; exact hb (off + i) (by omega)

theorem toZq_lt (p : Params) (hD : p.D = 15 ∨ p.D = 16) (e : Int) : KemSpec.Frodo.toZq p e < p.q := by
  unfold KemSpec.Frodo.toZq; rcases q_cases p hD with h | h <;> rw [h] <;> omega

/-! ## Key generation -/

theorem nsum_congr (f g : Nat → Nat) (n : Nat) (h : ∀ k < n, f k = g k) : nsum f n = nsum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsum_succ, nsum_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

/-- The specification's `B = A S + E` from the program's entries. -/
theorem bm_eq (p : Params) (hD : p.D = 15 ∨ p.D = 16) (hnb : p.nbar = 8) (A : Array Nat)
    (r : Array Nat) (Bc : Nat → Nat)
    (hBm : ∀ i < p.n, ∀ j < 8, Bc (8 * i + j) =
      (nsum (fun k => A[i * p.n + k]! *
          (KemSpec.Frodo.sample p r[0 + (j * p.n + k)]! % 65536).toNat) p.n +
        (KemSpec.Frodo.sample p r[p.n * 8 + (8 * i + j)]! % 65536).toNat) % p.q) :
    (Array.ofFn (n := 8 * p.n) fun k => Bc k) =
      KemSpec.Frodo.matAdd p (KemSpec.Frodo.matMul p A
        ((KemSpec.Frodo.transpose (KemSpec.Frodo.sampleMatrix p r 0 p.nbar p.n) p.nbar p.n).map
          (KemSpec.Frodo.toZq p)) p.n p.n p.nbar)
        ((KemSpec.Frodo.sampleMatrix p r (p.n * p.nbar) p.n p.nbar).map (KemSpec.Frodo.toZq p)) := by
  rw [hnb]
  apply Array.ext
  · simp [size_matAdd, size_matMul, size_sampleMatrix, Nat.mul_comm]
  intro k h1 _
  simp only [Array.size_ofFn] at h1
  rw [Array.getElem_ofFn]
  show Bc k = _
  rw [← getElem!_pos _ k (by simp [size_matAdd, size_matMul, size_sampleMatrix]; omega)]
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < p.n ∧ j < 8 ∧ k = 8 * i + j :=
    ⟨k / 8, k % 8, by omega, Nat.mod_lt _ (by omega), by omega⟩
  rw [matAdd_get _ _ _ _ (by simp [size_matMul]; omega) (by simp [size_sampleMatrix]; omega),
    getElem!_map' _ _ _ (by simp [size_sampleMatrix]; omega), sampleMatrix_get _ _ _ _ _ _ (by omega)]
  have hmm := matMul_get p A ((KemSpec.Frodo.transpose (KemSpec.Frodo.sampleMatrix p r 0 8 p.n) 8
    p.n).map (KemSpec.Frodo.toZq p)) p.n p.n 8 i j hi hj
  rw [show i * 8 + j = 8 * i + j by omega] at hmm
  rw [hmm, hBm i hi j hj]
  apply add_mod_eq
  · rw [Nat.mod_mod]
    apply nsum_mod
    intro t ht
    have b1 : t * 8 + j < 8 * p.n := by
      have := Nat.mul_le_mul_right 8 (show t + 1 ≤ p.n by omega); rw [Nat.succ_mul] at this; omega
    have b2 : j * p.n + t < 8 * p.n := by
      have := Nat.mul_le_mul_right p.n (show j + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega
    rw [getElem!_map' _ _ _ (by simp [size_transpose]; omega),
      transpose_get _ _ _ _ _ ht hj, sampleMatrix_get _ _ _ _ _ _ (by omega),
      Nat.mul_mod, toZq_16 p hD, Nat.mul_mod _ (KemSpec.Frodo.toZq p _),
      Nat.mod_eq_of_lt (toZq_lt p hD _), Nat.mod_mod, Nat.mod_mul_mod]
  · rw [toZq_16 p hD, Nat.mod_eq_of_lt (toZq_lt p hD _)]

theorem pkBytes_eq (p : Params) (h : ShakeOK p) : p.pkBytes = 16 + p.D * p.n := by
  unfold Params.pkBytes Params.lenA; rw [h.nbar, Nat.mul_div_cancel _ (by decide)]

theorem skBytes_eq (p : Params) (h : ShakeOK p) :
    p.skBytes = p.lenSec + p.pkBytes + 2 * p.n * 8 + p.lenSec := by
  unfold Params.skBytes; rw [h.nbar]

theorem Dn_lt (p : Params) (h : ShakeOK p) : p.D * p.n < 2 ^ 16 := by
  have := h.n; rcases h.D with hD | hD <;> rw [hD] <;> omega

theorem bytes_one (σ : State) (A : Arr) (o : Nat) (w : UInt8) (h : (σ.cell A o).toUInt8 = w) :
    bytesOf σ A o 1 = ⟨#[w]⟩ := by
  apply bytes_eq _ _ 1 (size_bytesOf _ _ _ _) rfl
  intro i hi
  rw [bytesOf_get _ _ _ _ _ hi, show i = 0 by omega, Nat.add_zero, h]; rfl

/-- Key generation, the program's side: what each output field holds. -/
theorem run_keyGen (p : Params) (h : ShakeOK p) (rand : KemSpec.Bytes)
    (hr : rand.size = p.lenSec + p.lenSE + 16) (σ0 : State)
    (i0b : bytesOf σ0 "rand" 0 rand.size = rand) (i0i : IsBytes σ0 "rand" 0 rand.size) :
    ∃ Bc : Nat → Nat,
      (∀ i < p.n, ∀ j < 8, Bc (8 * i + j) =
        (nsum (fun k => (KemSpec.Frodo.genSHAKE p
              (p.shake (rand.slice (p.lenSec + p.lenSE) 16) 16))[i * p.n + k]! *
            (KemSpec.Frodo.sample p (KemSpec.Frodo.words16 (p.shake (⟨#[0x5F]⟩ ++
              rand.slice p.lenSec p.lenSE) (4 * p.n * 8)))[0 + (j * p.n + k)]! % 65536).toNat) p.n +
          (KemSpec.Frodo.sample p (KemSpec.Frodo.words16 (p.shake (⟨#[0x5F]⟩ ++
              rand.slice p.lenSec p.lenSE) (4 * p.n * 8)))[p.n * 8 + (8 * i + j)]! % 65536).toNat) %
          p.q) ∧
      bytesOf (run (KemImpl.Frodo.keyGen p) σ0) "pk" 0 p.pkBytes =
        p.shake (rand.slice (p.lenSec + p.lenSE) 16) 16 ++
          KemSpec.Frodo.pack p (Array.ofFn (n := 8 * p.n) fun k => Bc k) ∧
      bytesOf (run (KemImpl.Frodo.keyGen p) σ0) "sk" 0 p.skBytes = rand.slice 0 p.lenSec ++
        bytesOf (run (KemImpl.Frodo.keyGen p) σ0) "pk" 0 p.pkBytes ++
        KemSpec.Frodo.encodeST (KemSpec.Frodo.sampleMatrix p (KemSpec.Frodo.words16
          (p.shake (⟨#[0x5F]⟩ ++ rand.slice p.lenSec p.lenSE) (4 * p.n * 8))) 0 8 p.n) ++
        p.shake (bytesOf (run (KemImpl.Frodo.keyGen p) σ0) "pk" 0 p.pkBytes) p.lenSec := by
  have hD := h.D; have hn := h.n; have hse := h.se; have hsec := h.sec
  have hB := h.B
  have hpk := pkBytes_eq p h
  have hDn := Dn_lt p h
  have hsl : ∀ off len, off + len ≤ rand.size → bytesOf σ0 "rand" off len = rand.slice off len :=
    fun off len hl => input_slice σ0 "rand" rand i0b off len hl
  have hib : ∀ off len, off + len ≤ rand.size → IsBytes σ0 "rand" off len := fun off len hl => by
    have := isBytes_sub σ0 "rand" 0 _ off len i0i hl; rwa [Nat.zero_add] at this
  rw [keyGen_eq p h]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons]
  -- seedA = SHAKE(z, 16)
  obtain ⟨a1, a2, a3, a4⟩ := run_fshake p "rand" (p.lenSec + p.lenSE) 16 "seedA" 0 16 σ0
    (by names_ok) (by omega) (by omega) (hib _ _ (by omega))
  rw [hsl _ _ (by omega)] at a1
  generalize run (shake p "rand" (p.lenSec + p.lenSE) 16 "seedA" 0 16) σ0 = σ1 at a1 a2 a3 a4 ⊢
  -- sein = 0x5F || seedSE
  have e2 : run (st "sein" 0 0x5F) σ1 = σ1.store "sein" 0 0x5F := rfl
  rw [e2]
  generalize hσ2 : σ1.store "sein" 0 0x5F = σ2
  have b20 : σ2.cell "sein" 0 = 0x5F := by rw [← hσ2, State.cell_store_self]; rfl
  have b2a : ∀ a, a ≠ "sein" → σ2.arr a = σ1.arr a := fun a ha => by
    rw [← hσ2, State.arr_store, ite_neg' (fun e => ha e.symm)]
  obtain ⟨c1, c2, c3⟩ := run_copyArr "cp_" "sein" "rand" p.lenSE 1 p.lenSec (by decide) (by omega)
    (by omega) σ2
  have c4 := bytes_copyArr "cp_" "sein" "rand" p.lenSE 1 p.lenSec (by decide) (by omega) (by omega) σ2
  generalize run (copyArr "cp_" "sein" "rand" p.lenSE 1 p.lenSec) σ2 = σ3 at c1 c2 c3 c4 ⊢
  have hrand2 : σ2.arr "rand" = σ0.arr "rand" := by
    rw [b2a _ (by decide), a4 _ (by decide) (by decide) (by decide)]
  have hsein : bytesOf σ3 "sein" 0 (1 + p.lenSE) = ⟨#[0x5F]⟩ ++ rand.slice p.lenSec p.lenSE := by
    rw [bytesOf_append, Nat.zero_add, c4, KPKE.bytesOf_of_arr hrand2, hsl _ _ (by omega)]
    congr 1
    exact bytes_one _ _ _ _ (by rw [c2 0 (Or.inl (by omega)), b20]; rfl)
  have hseinb : IsBytes σ3 "sein" 0 (1 + p.lenSE) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [c2 0 (Or.inl (by omega)), b20]; decide
    · have := c1 (i - 1) (by omega)
      rw [show 0 + i = 1 + (i - 1) by omega, this, cell_of_arr hrand2]
      exact hib p.lenSec p.lenSE (by omega) (i - 1) (by omega)
  -- r = SHAKE(0x5F || seedSE, 32 n)
  obtain ⟨d1, d2, d3, d4⟩ := run_fshake p "sein" 0 (1 + p.lenSE) "rb" 0 (4 * p.n * 8) σ3
    (by names_ok) (by omega) (by omega) hseinb
  rw [hsein] at d1
  generalize run (shake p "sein" 0 (1 + p.lenSE) "rb" 0 (4 * p.n * 8)) σ3 = σ4 at d1 d2 d3 d4 ⊢
  -- S^T and E
  obtain ⟨e1, e2, e3⟩ := run_sampleMatrix p h.T h.d "rb" 0 "ST" (8 * p.n) (by decide) σ4
    (4 * p.n * 8) (by omega) (by omega) d2
  rw [d1] at e1
  generalize run (sampleMatrix p "rb" 0 "ST" (8 * p.n)) σ4 = σ5 at e1 e2 e3 ⊢
  have d2' : IsBytes σ5 "rb" 0 (4 * p.n * 8) := fun i hi => by
    rw [cell_of_arr (e3 _ (by decide))]; exact d2 i hi
  have d1' : bytesOf σ5 "rb" 0 (4 * p.n * 8) = bytesOf σ4 "rb" 0 (4 * p.n * 8) :=
    KPKE.bytesOf_of_arr (e3 _ (by decide)) _ _
  obtain ⟨f1, f2, f3⟩ := run_sampleMatrix p h.T h.d "rb" (8 * p.n) "E" (8 * p.n) (by decide) σ5
    (4 * p.n * 8) (by omega) (by omega) d2'
  rw [d1', d1] at f1
  generalize run (sampleMatrix p "rb" (8 * p.n) "E" (8 * p.n)) σ5 = σ6 at f1 f2 f3 ⊢
  have hseedA6 : σ6.arr "seedA" = σ1.arr "seedA" := by
    rw [f3 _ (by decide), e3 _ (by decide), d4 _ (by decide) (by decide) (by decide),
      c3 _ (by decide), b2a _ (by decide)]
  -- ga_in = i || seedA
  obtain ⟨g1, g2, g3⟩ := run_copyArr "cp_" "ga_in" "seedA" 16 2 0 (by decide) (by omega) (by omega) σ6
  have g4 := bytes_copyArr "cp_" "ga_in" "seedA" 16 2 0 (by decide) (by omega) (by omega) σ6
  rw [KPKE.bytesOf_of_arr hseedA6, a1] at g4
  have g5 : IsBytes (run (copyArr "cp_" "ga_in" "seedA" 16 2 0) σ6) "ga_in" 2 16 := fun i hi => by
    rw [g1 i hi, Nat.zero_add, cell_of_arr hseedA6]; have := a2 i hi; rwa [Nat.zero_add] at this
  generalize run (copyArr "cp_" "ga_in" "seedA" 16 2 0) σ6 = σ7 at g1 g2 g3 g4 g5 ⊢
  -- B = A S + E
  obtain ⟨k1, k2⟩ := run_kgLoop p h.prg hD (by omega) σ7 g5
  rw [g4] at k1
  generalize run (forR "i0" 0 (cN p.n) (kgBody p)) σ7 = σ8 at k1 k2 ⊢
  have hST7 : ∀ k, σ7.cell "ST" k = σ5.cell "ST" k := fun k => by
    rw [cell_of_arr (g3 _ (by decide)), cell_of_arr (f3 _ (by decide))]
  have hE7 : ∀ k, σ7.cell "E" k = σ6.cell "E" k := fun k => by rw [cell_of_arr (g3 _ (by decide))]
  have hjn : ∀ j < 8, ∀ k < p.n, j * p.n + k < 8 * p.n := fun j hj k hk => by
    have := Nat.mul_le_mul_right p.n (show j + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega
  have hin : ∀ i < p.n, ∀ j < 8, 8 * i + j < 8 * p.n := fun i hi j hj => by omega
  refine ⟨fun k => (σ8.cell "Bm" k).toNat, ?_, ?_⟩
  · intro i hi j hj
    show (σ8.cell "Bm" (8 * i + j)).toNat = _
    rw [k1 i hi j hj, hE7, f1 _ (hin i hi j hj), show p.n * 8 = 8 * p.n from Nat.mul_comm _ _]
    congr 2
    exact nsum_congr _ _ _ (fun k hk => by rw [hST7, e1 _ (hjn j hj k hk)])
  have hseedA8 : σ8.arr "seedA" = σ1.arr "seedA" := by
    rw [k2 _ (by decide), g3 _ (by decide), hseedA6]
  -- pk = seedA || Pack(B)
  obtain ⟨h1, h2, h3⟩ := run_copyArr "cp_" "pk" "seedA" 16 0 0 (by decide) (by omega) (by omega) σ8
  have h4 := bytes_copyArr "cp_" "pk" "seedA" 16 0 0 (by decide) (by omega) (by omega) σ8
  rw [KPKE.bytesOf_of_arr hseedA8, a1] at h4
  have h5 := isBytes_copyArr "cp_" "pk" "seedA" 16 0 0 (by decide) (by omega) (by omega) σ8
    (fun i hi => by rw [cell_of_arr hseedA8]; exact a2 i hi)
  have hBm9 : ∀ k, (run (copyArr "cp_" "pk" "seedA" 16 0 0) σ8).cell "Bm" k = σ8.cell "Bm" k :=
    fun k => cell_of_arr (h3 _ (by decide)) k
  generalize run (copyArr "cp_" "pk" "seedA" 16 0 0) σ8 = σ9 at h1 h2 h3 h4 h5 hBm9 ⊢
  have hBmq : ∀ k < 8 * p.n, (σ9.cell "Bm" k).toNat < 2 ^ p.D := by
    intro k hk
    obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < p.n ∧ j < 8 ∧ k = 8 * i + j :=
      ⟨k / 8, k % 8, by omega, Nat.mod_lt _ (by omega), by omega⟩
    rw [hBm9, k1 i hi j hj]; exact Nat.mod_lt _ (by unfold Params.q; exact Nat.two_pow_pos _)
  obtain ⟨q1, q2, q3, q4⟩ := run_pack p hD "Bm" "pk" 16 p.n (by decide) σ9 (by omega) hBmq
  generalize run (pack p.D "Bm" "pk" 16 (8 * p.n)) σ9 = σ10 at q1 q2 q3 q4 ⊢
  have hpk10 : bytesOf σ10 "pk" 0 p.pkBytes = p.shake (rand.slice (p.lenSec + p.lenSE) 16) 16 ++
      KemSpec.Frodo.pack p (Array.ofFn (n := 8 * p.n) fun k => (σ8.cell "Bm" k).toNat) := by
    have hA : bytesOf σ10 "pk" 0 16 = bytesOf σ9 "pk" 0 16 :=
      bytesOf_congr' (fun i hi => by rw [q3 _ (Or.inl (by omega))])
    have hB : (Array.ofFn (n := 8 * p.n) fun k => (σ9.cell "Bm" k).toNat) =
        Array.ofFn (n := 8 * p.n) fun k => (σ8.cell "Bm" k).toNat := by simp only [hBm9]
    rw [hpk, bytesOf_append, Nat.zero_add, q1, hA, h4, hB]
  have hpk10b : IsBytes σ10 "pk" 0 p.pkBytes := by
    intro i hi
    rcases Nat.lt_or_ge i 16 with h' | h'
    · rw [q3 _ (Or.inl (by omega))]; exact h5 i h'
    · have := q2 (i - 16) (by omega); rwa [show 16 + (i - 16) = 0 + i by omega] at this
  -- pkh = SHAKE(pk, lensec)
  obtain ⟨m1, m2, m3, m4⟩ := run_fshake p "pk" 0 p.pkBytes "pkhA" 0 p.lenSec σ10
    (by names_ok) (by omega) (by omega) hpk10b
  generalize run (shake p "pk" 0 p.pkBytes "pkhA" 0 p.lenSec) σ10 = σ11 at m1 m2 m3 m4 ⊢
  -- sk = s || pk || S^T || pkh
  obtain ⟨n1, n2, n3⟩ := run_copyArr "cp_" "sk" "rand" p.lenSec 0 0 (by decide) (by omega) (by omega) σ11
  generalize run (copyArr "cp_" "sk" "rand" p.lenSec 0 0) σ11 = σ12 at n1 n2 n3 ⊢
  obtain ⟨o1, o2, o3⟩ := run_copyArr "cp_" "sk" "pk" p.pkBytes p.lenSec 0 (by decide) (by omega)
    (by omega) σ12
  generalize run (copyArr "cp_" "sk" "pk" p.pkBytes p.lenSec 0) σ12 = σ13 at o1 o2 o3 ⊢
  obtain ⟨w1, w2, w3⟩ := run_skWords (p.lenSec + p.pkBytes) (8 * p.n) (by omega) σ13
  generalize run (forR "i0" 0 (cN (8 * p.n)) (block [
      ld "w_lo" "ST" (v "i0"),
      st "sk" (cN (p.lenSec + p.pkBytes) + (v "i0" <<< 1)) (v "w_lo" &&& 0xFF),
      st "sk" (cN (p.lenSec + p.pkBytes + 1) + (v "i0" <<< 1)) (v "w_lo" >>> 8)])) σ13 = σ14
    at w1 w2 w3 ⊢
  obtain ⟨x1, x2, x3⟩ := run_copyArr "cp_" "sk" "pkhA" p.lenSec (p.lenSec + p.pkBytes + 2 * p.n * 8) 0
    (by decide) (by omega) (by omega) σ14
  have x4 := bytes_copyArr "cp_" "sk" "pkhA" p.lenSec (p.lenSec + p.pkBytes + 2 * p.n * 8) 0
    (by decide) (by omega) (by omega) σ14
  rw [show run (block [copyArr "cp_" "sk" "pkhA" p.lenSec (p.lenSec + p.pkBytes + 2 * p.n * 8) 0])
    σ14 = run (copyArr "cp_" "sk" "pkhA" p.lenSec (p.lenSec + p.pkBytes + 2 * p.n * 8) 0) σ14 from rfl]
  generalize run (copyArr "cp_" "sk" "pkhA" p.lenSec (p.lenSec + p.pkBytes + 2 * p.n * 8) 0) σ14 = σ15
    at x1 x2 x3 x4 ⊢
  have hpk15 : σ15.arr "pk" = σ10.arr "pk" := by
    rw [x3 _ (by decide), w3 _ (by decide), o3 _ (by decide), n3 _ (by decide),
      m4 _ (by decide) (by decide) (by decide)]
  rw [KPKE.bytesOf_of_arr hpk15]
  refine ⟨hpk10, ?_⟩
  have hrand11 : σ11.arr "rand" = σ0.arr "rand" := by
    rw [m4 _ (by decide) (by decide) (by decide), q4 _ (by decide), h3 _ (by decide),
      k2 _ (by decide), g3 _ (by decide), f3 _ (by decide), e3 _ (by decide),
      d4 _ (by decide) (by decide) (by decide), c3 _ (by decide), b2a _ (by decide),
      a4 _ (by decide) (by decide) (by decide)]
  have hST13 : ∀ k, σ13.cell "ST" k = σ5.cell "ST" k := fun k => by
    rw [cell_of_arr (o3 _ (by decide)), cell_of_arr (n3 _ (by decide)),
      cell_of_arr (m4 _ (by decide) (by decide) (by decide)), cell_of_arr (q4 _ (by decide)),
      cell_of_arr (h3 _ (by decide)), cell_of_arr (k2 _ (by decide)), cell_of_arr (g3 _ (by decide)),
      cell_of_arr (f3 _ (by decide))]
  have hpkh14 : σ14.arr "pkhA" = σ11.arr "pkhA" := by
    rw [w3 _ (by decide), o3 _ (by decide), n3 _ (by decide)]
  have hsk1 : ∀ i, i < p.lenSec + p.pkBytes →
      σ15.cell "sk" i = σ13.cell "sk" i := fun i hi => by
    rw [x2 _ (Or.inl (by omega)), w2 _ (Or.inl hi)]
  have P1 : bytesOf σ15 "sk" 0 p.lenSec = rand.slice 0 p.lenSec := by
    rw [← hsl 0 p.lenSec (by omega)]
    apply bytesOf_congr'
    intro i hi
    rw [hsk1 _ (by omega), o2 _ (Or.inl (by omega)), n1 i hi, cell_of_arr hrand11]
  have P2 : bytesOf σ15 "sk" (0 + p.lenSec) p.pkBytes = bytesOf σ10 "pk" 0 p.pkBytes := by
    apply bytesOf_congr'
    intro i hi
    rw [hsk1 _ (by omega), Nat.zero_add, o1 i hi, cell_of_arr (n3 _ (by decide)),
      cell_of_arr (m4 _ (by decide) (by decide) (by decide))]
  have hSTv : ∀ k < 8 * p.n, (σ13.cell "ST" k).toNat = (KemSpec.Frodo.sample p
      (KemSpec.Frodo.words16 (p.shake (⟨#[0x5F]⟩ ++ rand.slice p.lenSec p.lenSE)
        (4 * p.n * 8)))[0 + k]! % 65536).toNat := fun k hk => by rw [hST13, e1 k hk]
  have P3 : bytesOf σ15 "sk" (0 + (p.lenSec + p.pkBytes)) (2 * p.n * 8) =
      KemSpec.Frodo.encodeST (KemSpec.Frodo.sampleMatrix p (KemSpec.Frodo.words16
        (p.shake (⟨#[0x5F]⟩ ++ rand.slice p.lenSec p.lenSE) (4 * p.n * 8))) 0 8 p.n) := by
    apply bytes_eq _ _ (2 * p.n * 8) (size_bytesOf _ _ _ _)
      (by rw [size_encodeST, size_sampleMatrix]; omega)
    intro t ht
    rw [bytesOf_get _ _ _ _ _ ht, (encodeST_spec _).2 t (by rw [size_sampleMatrix]; omega),
      sampleMatrix_get _ _ _ _ _ _ (by omega), x2 _ (Or.inl (by omega))]
    have hk : t / 2 < 8 * p.n := by omega
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · rw [show 0 + (p.lenSec + p.pkBytes) + t = p.lenSec + p.pkBytes + 2 * (t / 2) by omega,
        (w1 (t / 2) hk).1, ite_pos' h0]
      apply toUInt8_eq_ofNat
      rw [UInt64.toNat_and, show (0xFF : UInt64).toNat = 2 ^ 8 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hSTv _ hk, Nat.mod_mod]
    · rw [show 0 + (p.lenSec + p.pkBytes) + t = p.lenSec + p.pkBytes + 2 * (t / 2) + 1 by omega,
        (w1 (t / 2) hk).2, ite_neg' (by omega)]
      apply toUInt8_eq_ofNat
      rw [UInt64.toNat_shiftRight, show (8 : UInt64).toNat % 64 = 8 from rfl,
        Nat.shiftRight_eq_div_pow, hSTv _ hk]
  have P4 : bytesOf σ15 "sk" (0 + (p.lenSec + p.pkBytes + 2 * p.n * 8)) p.lenSec =
      p.shake (bytesOf σ10 "pk" 0 p.pkBytes) p.lenSec := by
    rw [Nat.zero_add, x4, KPKE.bytesOf_of_arr hpkh14, m1]
  rw [skBytes_eq p h, bytesOf_append, bytesOf_append, bytesOf_append, P1, P2, P3, P4]

/-- Key generation returns the specification's `(pk, sk)`. -/
theorem keyGen_correct (p : Params) (h : ShakeOK p) (rand : KemSpec.Bytes)
    (hr : rand.size = p.lenSec + p.lenSE + 16) :
    progOutput (run (KemImpl.Frodo.keyGen p) (progInputs [("rand", rand)])) "pk" p.pkBytes =
      (KemSpec.Frodo.keyGen p rand).1 ∧
    progOutput (run (KemImpl.Frodo.keyGen p) (progInputs [("rand", rand)])) "sk" p.skBytes =
      (KemSpec.Frodo.keyGen p rand).2 := by
  have hnd : (([("rand", rand)] : List (Arr × KemSpec.Bytes)).map Prod.fst).Nodup := by simp
  obtain ⟨Bc, hBc, hpk, hsk⟩ := run_keyGen p h rand hr (progInputs [("rand", rand)])
    (bytesOf_progInputs _ "rand" rand hnd (by simp)) (isBytes_progInputs _ "rand" rand hnd (by simp))
  have hBm := bm_eq p h.D h.nbar _ _ Bc hBc
  rw [progOutput_eq, progOutput_eq, hsk, hpk, hBm]
  simp only [KemSpec.Frodo.keyGen, KemSpec.Frodo.keyGenInternal, KemSpec.Frodo.gen, h.prg,
    Params.lenA, h.nbar]
  refine ⟨trivial, ?_⟩
  rw [bytes_append_assoc]

end KemImpl.Correct.FrodoProof
