import KemImpl.Correct.FrodoMatrix
import KemImpl.Correct.KpkePrf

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
open KemImpl.Correct.KPKE (bytesOf_append bytesOf_congr' cell_of_arr bytesOf_extract run_memEq
  memEq_wa run_cmovArr)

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

theorem split_row (n k : Nat) (hk : k < 8 * n) : ∃ i t, i < 8 ∧ t < n ∧ k = i * n + t :=
  ⟨k / n, k % n, (Nat.div_lt_iff_lt_mul (by omega)).2 hk,
    Nat.mod_lt _ (by omega), (Nat.div_add_mod' k n).symm⟩

theorem row_lt (n i t : Nat) (hi : i < 8) (ht : t < n) : i * n + t < 8 * n := by
  have := Nat.mul_le_mul_right n (show i + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega

/-- The specification's `B' = S' A + E'` from the program's entries. -/
theorem bp_eq (p : Params) (hD : p.D = 15 ∨ p.D = 16) (hnb : p.nbar = 8) (A r : Array Nat)
    (Bc : Nat → Nat)
    (hB : ∀ i < 8, ∀ k < p.n, Bc (i * p.n + k) =
      (nsum (fun t => (KemSpec.Frodo.sample p r[0 + (i * p.n + t)]! % 65536).toNat *
          A[t * p.n + k]!) p.n +
        (KemSpec.Frodo.sample p r[p.n * 8 + (i * p.n + k)]! % 65536).toNat) % p.q) :
    (Array.ofFn (n := 8 * p.n) fun k => Bc k) =
      KemSpec.Frodo.matAdd p (KemSpec.Frodo.matMul p
        ((KemSpec.Frodo.sampleMatrix p r 0 p.nbar p.n).map (KemSpec.Frodo.toZq p)) A p.nbar p.n p.n)
        ((KemSpec.Frodo.sampleMatrix p r (p.n * p.nbar) p.nbar p.n).map (KemSpec.Frodo.toZq p)) := by
  rw [hnb]
  apply Array.ext
  · simp [size_matAdd, size_matMul, size_sampleMatrix, Nat.mul_comm]
  intro k h1 _
  simp only [Array.size_ofFn] at h1
  rw [Array.getElem_ofFn]
  show Bc k = _
  rw [← getElem!_pos _ k (by simp [size_matAdd, size_matMul, size_sampleMatrix]; omega)]
  obtain ⟨i, t, hi, ht, rfl⟩ := split_row p.n k h1
  rw [matAdd_get _ _ _ _ (by simp [size_matMul]; omega) (by simp [size_sampleMatrix]; omega),
    getElem!_map' _ _ _ (by simp [size_sampleMatrix]; omega), sampleMatrix_get _ _ _ _ _ _ h1,
    matMul_get _ _ _ _ _ _ _ _ hi ht, hB i hi t ht]
  apply add_mod_eq
  · rw [Nat.mod_mod]
    apply nsum_mod
    intro s hs
    rw [getElem!_map' _ _ _ (by simp [size_sampleMatrix]; exact row_lt p.n i s hi hs),
      sampleMatrix_get _ _ _ _ _ _ (row_lt p.n i s hi hs), ← Nat.mod_mul_mod, toZq_16 p hD]
  · rw [toZq_16 p hD, Nat.mod_eq_of_lt (toZq_lt p hD _)]

/-- The specification's `C = S' B + E'' + Encode(u)` from the program's entries. -/
theorem c_eq (p : Params) (hD : p.D = 15 ∨ p.D = 16) (hnb : p.nbar = 8) (r Bm enc : Array Nat)
    (Cc : Nat → Nat) (henc : enc.size = 64)
    (hC : ∀ i < 8, ∀ j < 8, Cc (8 * i + j) =
      (nsum (fun k => (KemSpec.Frodo.sample p r[0 + (i * p.n + k)]! % 65536).toNat *
          Bm[k * 8 + j]!) p.n +
        (KemSpec.Frodo.sample p r[2 * p.n * 8 + (8 * i + j)]! % 65536).toNat + enc[8 * i + j]!) %
        p.q) :
    (Array.ofFn (n := 64) fun k => Cc k) =
      KemSpec.Frodo.matAdd p (KemSpec.Frodo.matAdd p (KemSpec.Frodo.matMul p
        ((KemSpec.Frodo.sampleMatrix p r 0 p.nbar p.n).map (KemSpec.Frodo.toZq p)) Bm p.nbar p.n p.nbar)
        ((KemSpec.Frodo.sampleMatrix p r (2 * p.n * p.nbar) p.nbar p.nbar).map
          (KemSpec.Frodo.toZq p))) enc := by
  rw [hnb]
  apply Array.ext
  · simp [size_matAdd, size_matMul, size_sampleMatrix, henc]
  intro k h1 _
  simp only [Array.size_ofFn] at h1
  rw [Array.getElem_ofFn]
  show Cc k = _
  rw [← getElem!_pos _ k (by simp [size_matAdd, size_matMul, size_sampleMatrix, henc]; omega)]
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < 8 ∧ j < 8 ∧ k = 8 * i + j :=
    ⟨k / 8, k % 8, by omega, Nat.mod_lt _ (by omega), by omega⟩
  rw [matAdd_get _ _ _ _ (by simp [size_matAdd, size_matMul, size_sampleMatrix]; omega)
      (by rw [henc]; omega),
    matAdd_get _ _ _ _ (by simp [size_matMul]; omega) (by simp [size_sampleMatrix]; omega),
    getElem!_map' _ _ _ (by simp [size_sampleMatrix]; omega), sampleMatrix_get _ _ _ _ _ _ h1]
  have hmm := matMul_get p ((KemSpec.Frodo.sampleMatrix p r 0 8 p.n).map (KemSpec.Frodo.toZq p))
    Bm 8 p.n 8 i j hi hj
  rw [show i * 8 + j = 8 * i + j by omega] at hmm
  rw [hmm, hC i hi j hj]
  have hN : nsum (fun k => (KemSpec.Frodo.sample p r[0 + (i * p.n + k)]! % 65536).toNat *
      Bm[k * 8 + j]!) p.n % p.q = nsum (fun k =>
        ((KemSpec.Frodo.sampleMatrix p r 0 8 p.n).map (KemSpec.Frodo.toZq p))[i * p.n + k]! *
          Bm[k * 8 + j]!) p.n % p.q := by
    apply nsum_mod
    intro s hs
    rw [getElem!_map' _ _ _ (by simp [size_sampleMatrix]; exact row_lt p.n i s hi hs),
      sampleMatrix_get _ _ _ _ _ _ (row_lt p.n i s hi hs), ← Nat.mod_mul_mod, toZq_16 p hD]
  have hE := toZq_16 p hD (KemSpec.Frodo.sample p r[2 * p.n * 8 + (8 * i + j)]!)
  have hE2 := toZq_lt p hD (KemSpec.Frodo.sample p r[2 * p.n * 8 + (8 * i + j)]!)
  generalize nsum (fun k => (KemSpec.Frodo.sample p r[0 + (i * p.n + k)]! % 65536).toNat *
      Bm[k * 8 + j]!) p.n = N at hN ⊢
  generalize nsum (fun k =>
        ((KemSpec.Frodo.sampleMatrix p r 0 8 p.n).map (KemSpec.Frodo.toZq p))[i * p.n + k]! *
          Bm[k * 8 + j]!) p.n = N' at hN ⊢
  generalize (KemSpec.Frodo.sample p r[2 * p.n * 8 + (8 * i + j)]! % 65536).toNat = E at hE ⊢
  generalize KemSpec.Frodo.toZq p (KemSpec.Frodo.sample p r[2 * p.n * 8 + (8 * i + j)]!) = E' at hE hE2 ⊢
  rcases q_cases p hD with hq | hq <;> rw [hq] at hN hE hE2 ⊢ <;> omega

/-! ## The steps encapsulation and decapsulation share -/

theorem encryptCore_eq (p : Params) (h : ShakeOK p) : encryptCore p = block [
    shake p "gin" 0 (2 * p.lenSec + p.lenSalt) "g" 0 (p.lenSE + p.lenSec),
    st "sein" 0 0x96,
    copyArr "cp_" "sein" "g" p.lenSE 1 0,
    shake p "sein" 0 (1 + p.lenSE) "rb" 0 (2 * (2 * p.n * 8 + 8 * 8)),
    sampleMatrix p "rb" 0 "Sp" (8 * p.n),
    sampleMatrix p "rb" (8 * p.n) "Bpp" (8 * p.n),
    sampleMatrix p "rb" (2 * p.n * 8) "Epp" (8 * 8),
    copyArr "cp_" "ga_in" "pk" 16 2 0,
    forR "i0" 0 (cN p.n) (bpBody p),
    forR "i0" 0 (cN (8 * p.n)) (block [ld "mm_t" "Bpp" (v "i0"),
      st "Bpp" (v "i0") (v "mm_t" &&& cN (p.q - 1))]),
    unpack p.D "pk" 16 "Bpk" (8 * p.n),
    encode p "gin" p.lenSec "Enc",
    forR "i0" 0 (cN 8) (cpBody p)] := by
  unfold encryptCore genSetup
  rw [h.prg]; simp only [h.nbar, Nat.mul_comm p.n 8]; rfl

theorem encryptFrom_eq (p : Params) (seedA b pkh u salt : KemSpec.Bytes) :
    KemSpec.Frodo.encryptFrom p seedA b pkh u salt =
      (KemSpec.Frodo.matAdd p (KemSpec.Frodo.matMul p
        ((KemSpec.Frodo.sampleMatrix p (KemSpec.Frodo.words16 (p.shake (⟨#[0x96]⟩ ++
            (p.shake (pkh ++ u ++ salt) (p.lenSE + p.lenSec)).slice 0 p.lenSE)
            (2 * (2 * p.n * p.nbar + p.nbar * p.nbar)))) 0 p.nbar p.n).map (KemSpec.Frodo.toZq p))
          (KemSpec.Frodo.gen p seedA) p.nbar p.n p.n)
        ((KemSpec.Frodo.sampleMatrix p (KemSpec.Frodo.words16 (p.shake (⟨#[0x96]⟩ ++
            (p.shake (pkh ++ u ++ salt) (p.lenSE + p.lenSec)).slice 0 p.lenSE)
            (2 * (2 * p.n * p.nbar + p.nbar * p.nbar)))) (p.n * p.nbar) p.nbar p.n).map
          (KemSpec.Frodo.toZq p)),
      KemSpec.Frodo.matAdd p (KemSpec.Frodo.matAdd p (KemSpec.Frodo.matMul p
        ((KemSpec.Frodo.sampleMatrix p (KemSpec.Frodo.words16 (p.shake (⟨#[0x96]⟩ ++
            (p.shake (pkh ++ u ++ salt) (p.lenSE + p.lenSec)).slice 0 p.lenSE)
            (2 * (2 * p.n * p.nbar + p.nbar * p.nbar)))) 0 p.nbar p.n).map (KemSpec.Frodo.toZq p))
          (KemSpec.Frodo.unpack p b (p.n * p.nbar)) p.nbar p.n p.nbar)
        ((KemSpec.Frodo.sampleMatrix p (KemSpec.Frodo.words16 (p.shake (⟨#[0x96]⟩ ++
            (p.shake (pkh ++ u ++ salt) (p.lenSE + p.lenSec)).slice 0 p.lenSE)
            (2 * (2 * p.n * p.nbar + p.nbar * p.nbar)))) (2 * p.n * p.nbar) p.nbar p.nbar).map
          (KemSpec.Frodo.toZq p)))
        (KemSpec.Frodo.encode p (KemSpec.Frodo.bitsLE u)),
      (p.shake (pkh ++ u ++ salt) (p.lenSE + p.lenSec)).slice p.lenSE p.lenSec) := rfl

/-- The arrays `encryptCore` writes. -/
def encWrites : List Arr := ["g", "h_S", "h_f_RC", "sein", "rb", "Sp", "Bpp", "Epp", "ga_in",
  "Arow", "ga_out", "Bpk", "Enc", "Cpp"]

/-- `encryptCore` computes the specification's `encryptFrom`: `B''` and `C'` entry by entry, and
`k'` in `g`. -/
theorem run_encryptCore (p : Params) (h : ShakeOK p) (σ : State)
    (pkh u salt seedA b : KemSpec.Bytes)
    (hg1 : bytesOf σ "gin" 0 p.lenSec = pkh) (hg2 : bytesOf σ "gin" p.lenSec p.lenSec = u)
    (hg3 : bytesOf σ "gin" (2 * p.lenSec) p.lenSalt = salt)
    (hgb : IsBytes σ "gin" 0 (2 * p.lenSec + p.lenSalt))
    (hp1 : bytesOf σ "pk" 0 16 = seedA) (hp2 : bytesOf σ "pk" 16 (p.D * p.n) = b)
    (hpa : IsBytes σ "pk" 0 16) (hpb : IsBytes σ "pk" 16 (p.D * p.n)) :
    (Array.ofFn (n := 8 * p.n) fun k => ((run (encryptCore p) σ).cell "Bpp" k).toNat) =
      (KemSpec.Frodo.encryptFrom p seedA b pkh u salt).1 ∧
    (Array.ofFn (n := 64) fun k => ((run (encryptCore p) σ).cell "Cpp" k).toNat) =
      (KemSpec.Frodo.encryptFrom p seedA b pkh u salt).2.1 ∧
    bytesOf (run (encryptCore p) σ) "g" p.lenSE p.lenSec =
      (KemSpec.Frodo.encryptFrom p seedA b pkh u salt).2.2 ∧
    IsBytes (run (encryptCore p) σ) "g" p.lenSE p.lenSec ∧
    (∀ k < 8 * p.n, ((run (encryptCore p) σ).cell "Bpp" k).toNat < p.q) ∧
    (∀ k < 64, ((run (encryptCore p) σ).cell "Cpp" k).toNat < p.q) ∧
    (∀ a, a ∉ encWrites → (run (encryptCore p) σ).arr a = σ.arr a) := by
  have hD := h.D; have hn := h.n; have hse := h.se; have hsec := h.sec; have hB := h.B
  have hsalt := h.salt
  have hDn := Dn_lt p h
  have hq : 0 < p.q := by unfold Params.q; exact Nat.two_pow_pos _
  have hgin : bytesOf σ "gin" 0 (2 * p.lenSec + p.lenSalt) = pkh ++ u ++ salt := by
    rw [show 2 * p.lenSec + p.lenSalt = p.lenSec + p.lenSec + p.lenSalt by omega, bytesOf_append,
      bytesOf_append]
    simp only [Nat.zero_add]
    rw [hg1, hg2, show p.lenSec + p.lenSec = 2 * p.lenSec by omega, hg3]
  rw [encryptFrom_eq, encryptCore_eq p h]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons]
  rw [show ∀ τ, run (block [forR "i0" 0 (cN 8) (cpBody p)]) τ =
    run (forR "i0" 0 (cN 8) (cpBody p)) τ from fun _ => rfl]
  -- seedSE || k = SHAKE(pkh || u || salt)
  obtain ⟨a1, a2, a3, a4⟩ := run_fshake p "gin" 0 (2 * p.lenSec + p.lenSalt) "g" 0
    (p.lenSE + p.lenSec) σ (by names_ok) (by omega) (by omega) hgb
  rw [hgin] at a1
  generalize run (shake p "gin" 0 (2 * p.lenSec + p.lenSalt) "g" 0 (p.lenSE + p.lenSec)) σ = σ1
    at a1 a2 a3 a4 ⊢
  generalize hG : p.shake (pkh ++ u ++ salt) (p.lenSE + p.lenSec) = G at a1 ⊢
  have hGs : G.size = p.lenSE + p.lenSec := by rw [← a1, size_bytesOf]
  have hGsl : ∀ off len, off + len ≤ p.lenSE + p.lenSec → bytesOf σ1 "g" off len = G.slice off len :=
    fun off len hl => input_slice σ1 "g" G (by rw [hGs]; exact a1) off len (by omega)
  -- sein = 0x96 || seedSE
  have e2 : run (st "sein" 0 0x96) σ1 = σ1.store "sein" 0 0x96 := rfl
  rw [e2]
  generalize hσ2 : σ1.store "sein" 0 0x96 = σ2
  have b20 : σ2.cell "sein" 0 = 0x96 := by rw [← hσ2, State.cell_store_self]; rfl
  have b2a : ∀ a, a ≠ "sein" → σ2.arr a = σ1.arr a := fun a ha => by
    rw [← hσ2, State.arr_store, ite_neg' (fun e => ha e.symm)]
  obtain ⟨c1, c2, c3⟩ := run_copyArr "cp_" "sein" "g" p.lenSE 1 0 (by decide) (by omega)
    (by omega) σ2
  have c4 := bytes_copyArr "cp_" "sein" "g" p.lenSE 1 0 (by decide) (by omega) (by omega) σ2
  generalize run (copyArr "cp_" "sein" "g" p.lenSE 1 0) σ2 = σ3 at c1 c2 c3 c4 ⊢
  have hg2' : σ2.arr "g" = σ1.arr "g" := b2a _ (by decide)
  have hsein : bytesOf σ3 "sein" 0 (1 + p.lenSE) = ⟨#[0x96]⟩ ++ G.slice 0 p.lenSE := by
    rw [bytesOf_append, Nat.zero_add, c4, KPKE.bytesOf_of_arr hg2', hGsl _ _ (by omega)]
    congr 1
    exact bytes_one _ _ _ _ (by rw [c2 0 (Or.inl (by omega)), b20]; rfl)
  have hseinb : IsBytes σ3 "sein" 0 (1 + p.lenSE) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [c2 0 (Or.inl (by omega)), b20]; decide
    · have := c1 (i - 1) (by omega)
      rw [show 0 + i = 1 + (i - 1) by omega, this, cell_of_arr hg2']
      exact a2 (i - 1) (by omega)
  -- r = SHAKE(0x96 || seedSE)
  obtain ⟨d1, d2, d3, d4⟩ := run_fshake p "sein" 0 (1 + p.lenSE) "rb" 0
    (2 * (2 * p.n * 8 + 8 * 8)) σ3 (by names_ok) (by omega) (by omega) hseinb
  rw [hsein] at d1
  generalize run (shake p "sein" 0 (1 + p.lenSE) "rb" 0 (2 * (2 * p.n * 8 + 8 * 8))) σ3 = σ4
    at d1 d2 d3 d4 ⊢
  have hr : KemSpec.Frodo.words16 (bytesOf σ4 "rb" 0 (2 * (2 * p.n * 8 + 8 * 8))) =
      KemSpec.Frodo.words16 (p.shake (⟨#[0x96]⟩ ++ G.slice 0 p.lenSE)
        (2 * (2 * p.n * p.nbar + p.nbar * p.nbar))) := by rw [d1, h.nbar]
  generalize KemSpec.Frodo.words16 (p.shake (⟨#[0x96]⟩ ++ G.slice 0 p.lenSE)
    (2 * (2 * p.n * p.nbar + p.nbar * p.nbar))) = r at hr ⊢
  -- S', E', E''
  obtain ⟨e1, e2, e3⟩ := run_sampleMatrix p h.T h.d "rb" 0 "Sp" (8 * p.n) (by decide) σ4
    (2 * (2 * p.n * 8 + 8 * 8)) (by omega) (by omega) d2
  rw [hr] at e1
  generalize run (sampleMatrix p "rb" 0 "Sp" (8 * p.n)) σ4 = σ5 at e1 e2 e3 ⊢
  have d2' : IsBytes σ5 "rb" 0 (2 * (2 * p.n * 8 + 8 * 8)) := fun i hi => by
    rw [cell_of_arr (e3 _ (by decide))]; exact d2 i hi
  obtain ⟨f1, f2, f3⟩ := run_sampleMatrix p h.T h.d "rb" (8 * p.n) "Bpp" (8 * p.n) (by decide) σ5
    (2 * (2 * p.n * 8 + 8 * 8)) (by omega) (by omega) d2'
  rw [KPKE.bytesOf_of_arr (e3 _ (by decide)), hr] at f1
  generalize run (sampleMatrix p "rb" (8 * p.n) "Bpp" (8 * p.n)) σ5 = σ6 at f1 f2 f3 ⊢
  have d2'' : IsBytes σ6 "rb" 0 (2 * (2 * p.n * 8 + 8 * 8)) := fun i hi => by
    rw [cell_of_arr (f3 _ (by decide))]; exact d2' i hi
  obtain ⟨g1, g2, g3⟩ := run_sampleMatrix p h.T h.d "rb" (2 * p.n * 8) "Epp" (8 * 8) (by decide) σ6
    (2 * (2 * p.n * 8 + 8 * 8)) (by omega) (by omega) d2''
  rw [KPKE.bytesOf_of_arr (f3 _ (by decide)), KPKE.bytesOf_of_arr (e3 _ (by decide)), hr] at g1
  generalize run (sampleMatrix p "rb" (2 * p.n * 8) "Epp" (8 * 8)) σ6 = σ7 at g1 g2 g3 ⊢
  have hpk7 : σ7.arr "pk" = σ.arr "pk" := by
    rw [g3 _ (by decide), f3 _ (by decide), e3 _ (by decide),
      d4 _ (by decide) (by decide) (by decide), c3 _ (by decide), b2a _ (by decide),
      a4 _ (by decide) (by decide) (by decide)]
  -- ga_in = i || seedA
  obtain ⟨j1, j2, j3⟩ := run_copyArr "cp_" "ga_in" "pk" 16 2 0 (by decide) (by omega) (by omega) σ7
  have j4 := bytes_copyArr "cp_" "ga_in" "pk" 16 2 0 (by decide) (by omega) (by omega) σ7
  rw [KPKE.bytesOf_of_arr hpk7, hp1] at j4
  have j5 : IsBytes (run (copyArr "cp_" "ga_in" "pk" 16 2 0) σ7) "ga_in" 2 16 := fun i hi => by
    rw [j1 i hi, Nat.zero_add, cell_of_arr hpk7]; have := hpa i hi; rwa [Nat.zero_add] at this
  generalize run (copyArr "cp_" "ga_in" "pk" 16 2 0) σ7 = σ8 at j1 j2 j3 j4 j5 ⊢
  -- B'' = S' A + E'
  obtain ⟨k1, k2, k3⟩ := run_bpLoop p h.prg hD (by omega) σ8 j5
  rw [j4] at k1
  generalize run (forR "i0" 0 (cN p.n) (bpBody p)) σ8 = σ9 at k1 k2 k3 ⊢
  obtain ⟨m1, m2⟩ := run_maskLoop p hD (8 * p.n) (by omega) σ9
  generalize run (forR "i0" 0 (cN (8 * p.n)) (block [ld "mm_t" "Bpp" (v "i0"),
    st "Bpp" (v "i0") (v "mm_t" &&& cN (p.q - 1))])) σ9 = σ10 at m1 m2 ⊢
  have hk3 : ∀ a, a ≠ "Bpp" → a ≠ "Arow" → a ≠ "ga_in" → a ≠ "ga_out" → a ≠ "h_S" →
      a ≠ "h_f_RC" → σ9.arr a = σ8.arr a := fun a h1 h2 h3 h4 h5 h6 =>
    k3 a (by simp [h1, h2, h3, h4, h5, h6])
  have hpk10 : σ10.arr "pk" = σ.arr "pk" := by
    rw [m2 _ (by decide), hk3 _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), j3 _ (by decide), hpk7]
  have hpb10 : IsBytes σ10 "pk" 16 (p.D * p.n) := fun i hi => by
    rw [cell_of_arr hpk10]; exact hpb i hi
  -- B = Unpack(b)
  obtain ⟨u1, u2, u3⟩ := run_unpack p hD "pk" 16 "Bpk" p.n (by decide) σ10 (by omega) hpb10
  rw [KPKE.bytesOf_of_arr hpk10, hp2] at u1
  generalize run (unpack p.D "pk" 16 "Bpk" (8 * p.n)) σ10 = σ11 at u1 u2 u3 ⊢
  have hgin11 : σ11.arr "gin" = σ.arr "gin" := by
    rw [u3 _ (by decide), m2 _ (by decide), hk3 _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), j3 _ (by decide), g3 _ (by decide), f3 _ (by decide),
      e3 _ (by decide), d4 _ (by decide) (by decide) (by decide), c3 _ (by decide),
      b2a _ (by decide), a4 _ (by decide) (by decide) (by decide)]
  have hu11 : IsBytes σ11 "gin" p.lenSec (8 * p.B) := fun i hi => by
    rw [cell_of_arr hgin11]
    have := hgb (p.lenSec + i) (by omega); rw [Nat.zero_add] at this; exact this
  -- Encode(u)
  obtain ⟨v1, v2, v3⟩ := run_encode p hB hD h.nbar "gin" p.lenSec "Enc" (by decide) σ11 (by omega)
    hu11
  rw [KPKE.bytesOf_of_arr hgin11, ← hsec, hg2] at v1
  generalize run (encode p "gin" p.lenSec "Enc") σ11 = σ12 at v1 v2 v3 ⊢
  -- C' = S' B + E'' + Encode(u)
  obtain ⟨w1, w2⟩ := run_cpLoop p hD (by omega) σ12
  generalize run (forR "i0" 0 (cN 8) (cpBody p)) σ12 = σ13 at w1 w2 ⊢
  have hSp8 : ∀ k, σ8.cell "Sp" k = σ5.cell "Sp" k := fun k => by
    rw [cell_of_arr (j3 _ (by decide)), cell_of_arr (g3 _ (by decide)),
      cell_of_arr (f3 _ (by decide))]
  have hSp12 : ∀ k, σ12.cell "Sp" k = σ8.cell "Sp" k := fun k => by
    rw [cell_of_arr (v3 _ (by decide)), cell_of_arr (u3 _ (by decide)),
      cell_of_arr (m2 _ (by decide)), cell_of_arr (hk3 _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))]
  have hBpp8 : ∀ k, σ8.cell "Bpp" k = σ6.cell "Bpp" k := fun k => by
    rw [cell_of_arr (j3 _ (by decide)), cell_of_arr (g3 _ (by decide))]
  have hBpp13 : ∀ k, σ13.cell "Bpp" k = σ10.cell "Bpp" k := fun k => by
    rw [cell_of_arr (w2 _ (by decide)), cell_of_arr (v3 _ (by decide)),
      cell_of_arr (u3 _ (by decide))]
  have hEpp12 : ∀ k, σ12.cell "Epp" k = σ7.cell "Epp" k := fun k => by
    rw [cell_of_arr (v3 _ (by decide)), cell_of_arr (u3 _ (by decide)),
      cell_of_arr (m2 _ (by decide)), cell_of_arr (hk3 _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)), cell_of_arr (j3 _ (by decide))]
  have hBpk12 : ∀ k, σ12.cell "Bpk" k = σ11.cell "Bpk" k := fun k => cell_of_arr (v3 _ (by decide)) k
  have hg13 : σ13.arr "g" = σ1.arr "g" := by
    rw [w2 _ (by decide), v3 _ (by decide), u3 _ (by decide), m2 _ (by decide),
      hk3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      j3 _ (by decide), g3 _ (by decide), f3 _ (by decide), e3 _ (by decide),
      d4 _ (by decide) (by decide) (by decide), c3 _ (by decide), b2a _ (by decide)]
  have hgen : KemSpec.Frodo.gen p seedA = KemSpec.Frodo.genSHAKE p seedA := by
    unfold KemSpec.Frodo.gen; rw [h.prg]
  rw [hgen]
  refine ⟨bp_eq p hD h.nbar _ r (fun k => (σ13.cell "Bpp" k).toNat) ?_,
    c_eq p hD h.nbar r (KemSpec.Frodo.unpack p b (p.n * p.nbar))
      (KemSpec.Frodo.encode p (KemSpec.Frodo.bitsLE u)) (fun k => (σ13.cell "Cpp" k).toNat)
      (by rw [size_encode, h.nbar]) ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi k hk
    show (σ13.cell "Bpp" (i * p.n + k)).toNat = _
    have hik := row_lt p.n i k hi hk
    rw [hBpp13, m1 _ hik, k1 i hi k hk, toNat_add_mod _ (q_dvd p hD), Nat.add_comm (nsum _ _)]
    apply add_mod_eq
    · rw [hBpp8, f1 _ hik, Nat.mul_comm p.n 8]
    · rw [toNat_usum_mod _ (q_dvd p hD)]
      congr 1
      apply nsum_congr
      intro t ht
      have hA := genSHAKE_get p seedA t k ht hk
      have hA2 : (KemSpec.Frodo.genSHAKE p seedA)[t * p.n + k]! < 2 ^ 64 := by
        rw [hA]
        exact Nat.lt_trans (Nat.mod_lt _ hq) (by rcases q_cases p hD with e | e <;> rw [e] <;> decide)
      rw [hSp8, e1 _ (row_lt p.n i t hi ht), w_toNat' _ hA2]
  · intro i hi j hj
    show (σ13.cell "Cpp" (8 * i + j)).toNat = _
    have hN : nsum (fun k => (σ12.cell "Sp" (i * p.n + k)).toNat *
        (σ12.cell "Bpk" (k * 8 + j)).toNat) p.n =
        nsum (fun k => (KemSpec.Frodo.sample p r[0 + (i * p.n + k)]! % 65536).toNat *
          (KemSpec.Frodo.unpack p b (p.n * p.nbar))[k * 8 + j]!) p.n :=
      nsum_congr _ _ _ (fun k hk => by
        rw [hSp12, hSp8, e1 _ (row_lt p.n i k hi hk), hBpk12, u1 _ (by omega), h.nbar,
          Nat.mul_comm p.n 8])
    rw [w1 i hi j hj, hN, hEpp12, g1 _ (by omega), v1 _ (by omega)]
  · rw [KPKE.bytesOf_of_arr hg13, hGsl _ _ (by omega)]
  · intro i hi
    rw [cell_of_arr hg13]
    have := a2 (p.lenSE + i) (by omega); rw [Nat.zero_add] at this; exact this
  · intro k hk
    rw [hBpp13, m1 k hk]; exact Nat.mod_lt _ hq
  · intro k hk
    obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < 8 ∧ j < 8 ∧ k = 8 * i + j :=
      ⟨k / 8, k % 8, by omega, Nat.mod_lt _ (by omega), by omega⟩
    rw [w1 i hi j hj]; exact Nat.mod_lt _ hq
  · intro a ha
    simp only [encWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ := ha
    rw [w2 _ n14, v3 _ n13, u3 _ n12, m2 _ n7, hk3 _ n7 n10 n9 n11 n2 n3, j3 _ n9, g3 _ n8,
      f3 _ n7, e3 _ n6, d4 _ n2 n5 n3, c3 _ n4, b2a _ n4, a4 _ n2 n1 n3]

/-! ## Encapsulation -/

theorem encaps_spec (p : Params) (pk c : KemSpec.Bytes) : KemSpec.Frodo.encaps p pk c =
    (KemSpec.Frodo.pack p (KemSpec.Frodo.encryptFrom p (pk.slice 0 16) (pk.slice 16 (p.pkBytes - 16))
        (p.shake pk p.lenSec) (c.slice 0 p.lenSec) (c.slice p.lenSec p.lenSalt)).1 ++
      KemSpec.Frodo.pack p (KemSpec.Frodo.encryptFrom p (pk.slice 0 16) (pk.slice 16 (p.pkBytes - 16))
        (p.shake pk p.lenSec) (c.slice 0 p.lenSec) (c.slice p.lenSec p.lenSalt)).2.1 ++
      c.slice p.lenSec p.lenSalt,
    p.shake (KemSpec.Frodo.pack p (KemSpec.Frodo.encryptFrom p (pk.slice 0 16)
        (pk.slice 16 (p.pkBytes - 16)) (p.shake pk p.lenSec) (c.slice 0 p.lenSec)
        (c.slice p.lenSec p.lenSalt)).1 ++
      KemSpec.Frodo.pack p (KemSpec.Frodo.encryptFrom p (pk.slice 0 16) (pk.slice 16 (p.pkBytes - 16))
        (p.shake pk p.lenSec) (c.slice 0 p.lenSec) (c.slice p.lenSec p.lenSalt)).2.1 ++
      c.slice p.lenSec p.lenSalt ++
      (KemSpec.Frodo.encryptFrom p (pk.slice 0 16) (pk.slice 16 (p.pkBytes - 16))
        (p.shake pk p.lenSec) (c.slice 0 p.lenSec) (c.slice p.lenSec p.lenSalt)).2.2) p.lenSec) :=
  rfl

theorem encaps_eq (p : Params) (h : ShakeOK p) : KemImpl.Frodo.encaps p = block [
    shake p "pk" 0 p.pkBytes "gin" 0 p.lenSec,
    copyArr "cp_" "gin" "rand" (p.lenSec + p.lenSalt) p.lenSec 0,
    encryptCore p,
    pack p.D "Bpp" "ct" 0 (8 * p.n),
    pack p.D "Cpp" "ct" p.c1Bytes (8 * 8),
    copyArr "cp_" "ct" "rand" p.lenSalt (p.c1Bytes + p.c2Bytes) p.lenSec,
    copyArr "cp_" "fin" "ct" p.ctBytes 0 0,
    copyArr "cp_" "fin" "g" p.lenSec p.ctBytes p.lenSE,
    shake p "fin" 0 (p.ctBytes + p.lenSec) "ss" 0 p.lenSec] := by
  unfold KemImpl.Frodo.encaps
  simp only [h.nbar]

theorem c1Bytes_eq (p : Params) (h : ShakeOK p) : p.c1Bytes = p.D * p.n := by
  unfold Params.c1Bytes; rw [h.nbar, Nat.mul_div_cancel _ (by decide)]

theorem c2Bytes_eq (p : Params) (h : ShakeOK p) : p.c2Bytes = p.D * 8 := by
  unfold Params.c2Bytes; rw [h.nbar]; omega

/-- Encapsulation returns the specification's `(ss, ct)`. -/
theorem encaps_correct (p : Params) (h : ShakeOK p) (pk c : KemSpec.Bytes)
    (hpk : pk.size = p.pkBytes) (hc : c.size = p.lenSec + p.lenSalt) :
    progOutput (run (KemImpl.Frodo.encaps p) (progInputs [("pk", pk), ("rand", c)])) "ss"
        p.lenSec = (KemSpec.Frodo.encaps p pk c).2 ∧
    progOutput (run (KemImpl.Frodo.encaps p) (progInputs [("pk", pk), ("rand", c)])) "ct"
        p.ctBytes = (KemSpec.Frodo.encaps p pk c).1 := by
  have hD := h.D; have hn := h.n; have hse := h.se; have hsec := h.sec; have hsalt := h.salt
  have hB := h.B
  have hDn := Dn_lt p h
  have hpkB := pkBytes_eq p h
  have hc1 := c1Bytes_eq p h
  have hc2 := c2Bytes_eq p h
  have hctB : p.ctBytes = p.D * p.n + p.D * 8 + p.lenSalt := by
    unfold Params.ctBytes; rw [hc1, hc2]
  have hD8 : p.D * 8 ≤ 128 := by rcases hD with e | e <;> rw [e] <;> omega
  have hnd : (([("pk", pk), ("rand", c)] : List (Arr × KemSpec.Bytes)).map Prod.fst).Nodup := by
    simp
  have i0b := bytesOf_progInputs _ "pk" pk hnd (by simp)
  have i0i := isBytes_progInputs _ "pk" pk hnd (by simp)
  have i1b := bytesOf_progInputs _ "rand" c hnd (by simp)
  have i1i := isBytes_progInputs _ "rand" c hnd (by simp)
  generalize progInputs [("pk", pk), ("rand", c)] = σ0 at i0b i0i i1b i1i ⊢
  have hpsl : ∀ off len, off + len ≤ pk.size → bytesOf σ0 "pk" off len = pk.slice off len :=
    fun off len hl => input_slice σ0 "pk" pk i0b off len hl
  have hcsl : ∀ off len, off + len ≤ c.size → bytesOf σ0 "rand" off len = c.slice off len :=
    fun off len hl => input_slice σ0 "rand" c i1b off len hl
  rw [progOutput_eq, progOutput_eq, encaps_spec, encaps_eq p h]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons]
  rw [show ∀ τ, run (block [shake p "fin" 0 (p.ctBytes + p.lenSec) "ss" 0 p.lenSec]) τ =
    run (shake p "fin" 0 (p.ctBytes + p.lenSec) "ss" 0 p.lenSec) τ from fun _ => rfl]
  -- pkh = SHAKE(pk, lensec)
  obtain ⟨a1, a2, a3, a4⟩ := run_fshake p "pk" 0 p.pkBytes "gin" 0 p.lenSec σ0 (by names_ok)
    (by omega) (by omega) (by rw [← hpk]; exact i0i)
  have hpk0 : bytesOf σ0 "pk" 0 p.pkBytes = pk := by rw [← hpk]; exact i0b
  rw [hpk0] at a1
  generalize run (shake p "pk" 0 p.pkBytes "gin" 0 p.lenSec) σ0 = σ1 at a1 a2 a3 a4 ⊢
  -- gin = pkh || u || salt
  obtain ⟨b1, b2, b3⟩ := run_copyArr "cp_" "gin" "rand" (p.lenSec + p.lenSalt) p.lenSec 0
    (by decide) (by omega) (by omega) σ1
  generalize run (copyArr "cp_" "gin" "rand" (p.lenSec + p.lenSalt) p.lenSec 0) σ1 = σ2
    at b1 b2 b3 ⊢
  have hrand1 : σ1.arr "rand" = σ0.arr "rand" := a4 _ (by decide) (by decide) (by decide)
  have hpk2 : σ2.arr "pk" = σ0.arr "pk" := by
    rw [b3 _ (by decide), a4 _ (by decide) (by decide) (by decide)]
  have hg1 : bytesOf σ2 "gin" 0 p.lenSec = p.shake pk p.lenSec := by
    rw [← a1]; exact bytesOf_congr' (fun i hi => b2 _ (Or.inl (by omega)))
  have hg2 : bytesOf σ2 "gin" p.lenSec p.lenSec = c.slice 0 p.lenSec := by
    rw [← hcsl 0 p.lenSec (by omega)]
    exact bytesOf_congr' (fun i hi => by rw [b1 i (by omega), cell_of_arr hrand1])
  have hg3 : bytesOf σ2 "gin" (2 * p.lenSec) p.lenSalt = c.slice p.lenSec p.lenSalt := by
    rw [← hcsl p.lenSec p.lenSalt (by omega)]
    exact bytesOf_congr' (fun i hi => by
      rw [show 2 * p.lenSec + i = p.lenSec + (p.lenSec + i) by omega, b1 _ (by omega),
        cell_of_arr hrand1, Nat.zero_add])
  have hgb : IsBytes σ2 "gin" 0 (2 * p.lenSec + p.lenSalt) := by
    intro i hi
    rcases Nat.lt_or_ge i p.lenSec with h' | h'
    · rw [b2 _ (Or.inl (by omega))]; exact a2 i h'
    · rw [show 0 + i = p.lenSec + (i - p.lenSec) by omega, b1 _ (by omega), cell_of_arr hrand1]
      exact i1i (i - p.lenSec) (by omega)
  have hp1 : bytesOf σ2 "pk" 0 16 = pk.slice 0 16 := by
    rw [KPKE.bytesOf_of_arr hpk2, hpsl _ _ (by omega)]
  have hp2 : bytesOf σ2 "pk" 16 (p.D * p.n) = pk.slice 16 (p.pkBytes - 16) := by
    rw [KPKE.bytesOf_of_arr hpk2, hpsl _ _ (by omega), hpkB, Nat.add_sub_cancel_left]
  have hpa : IsBytes σ2 "pk" 0 16 := fun i hi => by
    rw [cell_of_arr hpk2]; exact i0i i (by omega)
  have hpb : IsBytes σ2 "pk" 16 (p.D * p.n) := fun i hi => by
    rw [cell_of_arr hpk2]; have := i0i (16 + i) (by omega); rw [Nat.zero_add] at this; exact this
  -- B'', C', k'
  obtain ⟨E1, E2, E3, E4, E5, E6, E7⟩ :=
    run_encryptCore p h σ2 _ _ _ _ _ hg1 hg2 hg3 hgb hp1 hp2 hpa hpb
  generalize KemSpec.Frodo.encryptFrom p (pk.slice 0 16) (pk.slice 16 (p.pkBytes - 16))
    (p.shake pk p.lenSec) (c.slice 0 p.lenSec) (c.slice p.lenSec p.lenSalt) = e at E1 E2 E3 ⊢
  generalize run (encryptCore p) σ2 = σ3 at E1 E2 E3 E4 E5 E6 E7 ⊢
  -- c1 = Pack(B')
  obtain ⟨p1, p2, p3, p4⟩ := run_pack p hD "Bpp" "ct" 0 p.n (by decide) σ3 (by omega) E5
  rw [E1] at p1
  generalize run (pack p.D "Bpp" "ct" 0 (8 * p.n)) σ3 = σ4 at p1 p2 p3 p4 ⊢
  -- c2 = Pack(C)
  have hC43 : ∀ k, σ4.cell "Cpp" k = σ3.cell "Cpp" k := fun k => cell_of_arr (p4 _ (by decide)) k
  have hC4 : ∀ k < 8 * 8, (σ4.cell "Cpp" k).toNat < 2 ^ p.D := fun k hk => by
    rw [hC43]; exact E6 k hk
  obtain ⟨q1, q2, q3, q4⟩ := run_pack p hD "Cpp" "ct" p.c1Bytes 8 (by decide) σ4 (by omega) hC4
  have hCe : (Array.ofFn (n := 8 * 8) fun k => (σ4.cell "Cpp" k).toNat) = e.2.1 := by
    show (Array.ofFn (n := 64) fun k => (σ4.cell "Cpp" k).toNat) = e.2.1
    rw [← E2]; simp only [hC43]
  rw [hCe] at q1
  generalize run (pack p.D "Cpp" "ct" p.c1Bytes (8 * 8)) σ4 = σ5 at q1 q2 q3 q4 ⊢
  -- ct = c1 || c2 || salt
  obtain ⟨r1, r2, r3⟩ := run_copyArr "cp_" "ct" "rand" p.lenSalt (p.c1Bytes + p.c2Bytes) p.lenSec
    (by decide) (by omega) (by omega) σ5
  generalize run (copyArr "cp_" "ct" "rand" p.lenSalt (p.c1Bytes + p.c2Bytes) p.lenSec) σ5 = σ6
    at r1 r2 r3 ⊢
  have hrand5 : σ5.arr "rand" = σ0.arr "rand" := by
    rw [q4 _ (by decide), p4 _ (by decide), E7 _ (by decide), b3 _ (by decide), hrand1]
  have hct : bytesOf σ6 "ct" 0 p.ctBytes = KemSpec.Frodo.pack p e.1 ++
      KemSpec.Frodo.pack p e.2.1 ++ c.slice p.lenSec p.lenSalt := by
    have P1 : bytesOf σ6 "ct" 0 (p.D * p.n) = KemSpec.Frodo.pack p e.1 := by
      rw [← p1]
      exact bytesOf_congr' (fun i hi => by
        rw [r2 _ (Or.inl (by omega)), q3 _ (Or.inl (by omega))])
    have P2 : bytesOf σ6 "ct" (0 + p.D * p.n) (p.D * 8) = KemSpec.Frodo.pack p e.2.1 := by
      rw [← q1, Nat.zero_add, ← hc1]
      exact bytesOf_congr' (fun i hi => r2 _ (Or.inl (by omega)))
    have P3 : bytesOf σ6 "ct" (0 + (p.D * p.n + p.D * 8)) p.lenSalt =
        c.slice p.lenSec p.lenSalt := by
      rw [← hcsl p.lenSec p.lenSalt (by omega)]
      exact bytesOf_congr' (fun i hi => by
        rw [show 0 + (p.D * p.n + p.D * 8) + i = p.c1Bytes + p.c2Bytes + i by omega, r1 i hi,
          cell_of_arr hrand5])
    rw [hctB, bytesOf_append, bytesOf_append, P1, P2, P3]
  have hctb : IsBytes σ6 "ct" 0 p.ctBytes := by
    intro i hi
    rcases Nat.lt_or_ge i (p.D * p.n) with h1 | h1
    · rw [r2 _ (Or.inl (by omega)), q3 _ (Or.inl (by omega))]; exact p2 i h1
    rcases Nat.lt_or_ge i (p.D * p.n + p.D * 8) with h2 | h2
    · rw [r2 _ (Or.inl (by omega)), show 0 + i = p.c1Bytes + (i - p.D * p.n) by omega]
      exact q2 (i - p.D * p.n) (by omega)
    · rw [show 0 + i = p.c1Bytes + p.c2Bytes + (i - (p.D * p.n + p.D * 8)) by omega,
        r1 _ (by omega), cell_of_arr hrand5]
      have := i1i (p.lenSec + (i - (p.D * p.n + p.D * 8))) (by omega)
      rw [Nat.zero_add] at this; exact this
  -- fin = ct || k
  obtain ⟨s1, s2, s3⟩ := run_copyArr "cp_" "fin" "ct" p.ctBytes 0 0 (by decide) (by omega)
    (by omega) σ6
  have s4 := bytes_copyArr "cp_" "fin" "ct" p.ctBytes 0 0 (by decide) (by omega) (by omega) σ6
  have s5 := isBytes_copyArr "cp_" "fin" "ct" p.ctBytes 0 0 (by decide) (by omega) (by omega) σ6
    hctb
  rw [hct] at s4
  generalize run (copyArr "cp_" "fin" "ct" p.ctBytes 0 0) σ6 = σ7 at s1 s2 s3 s4 s5 ⊢
  obtain ⟨t1, t2, t3⟩ := run_copyArr "cp_" "fin" "g" p.lenSec p.ctBytes p.lenSE (by decide)
    (by omega) (by omega) σ7
  have t4 := bytes_copyArr "cp_" "fin" "g" p.lenSec p.ctBytes p.lenSE (by decide) (by omega)
    (by omega) σ7
  have hg7 : σ7.arr "g" = σ3.arr "g" := by
    rw [s3 _ (by decide), r3 _ (by decide), q4 _ (by decide), p4 _ (by decide)]
  rw [KPKE.bytesOf_of_arr hg7, E3] at t4
  generalize run (copyArr "cp_" "fin" "g" p.lenSec p.ctBytes p.lenSE) σ7 = σ8 at t1 t2 t3 t4 ⊢
  have hfin : bytesOf σ8 "fin" 0 (p.ctBytes + p.lenSec) = KemSpec.Frodo.pack p e.1 ++
      KemSpec.Frodo.pack p e.2.1 ++ c.slice p.lenSec p.lenSalt ++ e.2.2 := by
    have : bytesOf σ8 "fin" 0 p.ctBytes = bytesOf σ7 "fin" 0 p.ctBytes :=
      bytesOf_congr' (fun i hi => t2 _ (Or.inl (by omega)))
    rw [bytesOf_append, Nat.zero_add, t4, this, s4]
  have hfinb : IsBytes σ8 "fin" 0 (p.ctBytes + p.lenSec) := by
    intro i hi
    rcases Nat.lt_or_ge i p.ctBytes with h1 | h1
    · rw [t2 _ (Or.inl (by omega))]; exact s5 i h1
    · rw [show 0 + i = p.ctBytes + (i - p.ctBytes) by omega, t1 _ (by omega), cell_of_arr hg7]
      exact E4 (i - p.ctBytes) (by omega)
  -- ss = SHAKE(c1 || c2 || salt || k, lensec)
  obtain ⟨z1, z2, z3, z4⟩ := run_fshake p "fin" 0 (p.ctBytes + p.lenSec) "ss" 0 p.lenSec σ8
    (by names_ok) (by omega) (by omega) hfinb
  rw [hfin] at z1
  generalize run (shake p "fin" 0 (p.ctBytes + p.lenSec) "ss" 0 p.lenSec) σ8 = σ9
    at z1 z2 z3 z4 ⊢
  have hct9 : σ9.arr "ct" = σ6.arr "ct" := by
    rw [z4 _ (by decide) (by decide) (by decide), t3 _ (by decide), s3 _ (by decide)]
  rw [KPKE.bytesOf_of_arr hct9, hct, z1]
  exact ⟨rfl, rfl⟩

/-! ## Decapsulation -/

/-- The specification's `M = C - B' S` from the program's entries. -/
theorem m_eq (p : Params) (hD : p.D = 15 ∨ p.D = 16) (hnb : p.nbar = 8) (Cm Bp : Array Nat)
    (stB : KemSpec.Bytes) (Mc : Nat → Nat) (hCm : Cm.size = 64) (hst : stB.size = 2 * (8 * p.n))
    (hM : ∀ i < 8, ∀ j < 8, Mc (8 * i + j) = (Cm[8 * i + j]! + p.q -
      nsum (fun k => Bp[i * p.n + k]! * (KemSpec.Frodo.words16 stB)[j * p.n + k]!) p.n % p.q) %
        p.q) :
    (Array.ofFn (n := 64) fun k => Mc k) = KemSpec.Frodo.matSub p Cm (KemSpec.Frodo.matMul p Bp
      ((KemSpec.Frodo.transpose (KemSpec.Frodo.decodeST stB) p.nbar p.n).map
        (KemSpec.Frodo.toZq p)) p.nbar p.n p.nbar) := by
  rw [hnb]
  apply Array.ext
  · simp [size_matSub, size_matMul, hCm]
  intro k h1 _
  simp only [Array.size_ofFn] at h1
  rw [Array.getElem_ofFn]
  show Mc k = _
  rw [← getElem!_pos _ k (by simp [size_matSub, size_matMul, hCm]; omega)]
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < 8 ∧ j < 8 ∧ k = 8 * i + j :=
    ⟨k / 8, k % 8, by omega, Nat.mod_lt _ (by omega), by omega⟩
  rw [matSub_get _ _ _ _ (by omega) (by simp [size_matMul]; omega)]
  have hmm := matMul_get p Bp ((KemSpec.Frodo.transpose (KemSpec.Frodo.decodeST stB) 8 p.n).map
    (KemSpec.Frodo.toZq p)) 8 p.n 8 i j hi hj
  rw [show i * 8 + j = 8 * i + j by omega] at hmm
  rw [hmm, hM i hi j hj]
  have hN : nsum (fun k => Bp[i * p.n + k]! * (KemSpec.Frodo.words16 stB)[j * p.n + k]!) p.n % p.q =
      nsum (fun k => Bp[i * p.n + k]! * ((KemSpec.Frodo.transpose (KemSpec.Frodo.decodeST stB) 8
        p.n).map (KemSpec.Frodo.toZq p))[k * 8 + j]!) p.n % p.q := by
    apply nsum_mod
    intro t ht
    have hjt := row_lt p.n j t hj ht
    rw [getElem!_map' _ _ _ (by simp [size_transpose]; omega), transpose_get _ _ _ _ _ ht hj,
      decodeST_get p hD _ _ (by rw [hst]; omega), Nat.mul_mod_mod]
  rw [hN]

theorem ofFn_of_get (N : Nat) (X : Array Nat) (hX : X.size = N) (f : Nat → Word)
    (h : ∀ k < N, (f k).toNat = X[k]!) : (Array.ofFn (n := N) fun k => (f k).toNat) = X := by
  apply Array.ext (by simp [hX])
  intro i h1 h2
  simp only [Array.getElem_ofFn]
  simp only [Array.size_ofFn] at h1
  rw [h i h1, getElem!_pos X i h2]

theorem ofFn_beq_iff (N : Nat) (f g : Nat → Word) :
    ((Array.ofFn (n := N) fun k => (f k).toNat) == (Array.ofFn (n := N) fun k => (g k).toNat)) =
      true ↔ ∀ j < N, f j = g j := by
  rw [beq_iff_eq]
  constructor
  · intro h j hj
    have := congrArg (fun X : Array Nat => X.getD j 0) h
    simp [Array.getD, hj] at this
    exact UInt64.toNat_inj.mp this
  · intro h
    congr 1
    funext k
    rw [h k k.isLt]

theorem decaps_eq (p : Params) (h : ShakeOK p) : KemImpl.Frodo.decaps p = block [
    unpack p.D "ct" 0 "Bp" (8 * p.n),
    unpack p.D "ct" p.c1Bytes "Cm" (8 * 8),
    forR "i0" 0 (cN (p.n * 8)) (block [
      ld "w_lo" "sk_ST" (v "i0" <<< 1),
      ld "w_hi" "sk_ST" ((v "i0" <<< 1) + 1),
      st "ST" (v "i0") (v "w_lo" ||| (v "w_hi" <<< 8))]),
    forR "i0" 0 (cN 8) (dmBody p),
    copyArr "cp_" "gin" "pkh" p.lenSec 0 0,
    decode p "M" "gin" p.lenSec,
    copyArr "cp_" "gin" "ct" p.lenSalt (2 * p.lenSec) (p.c1Bytes + p.c2Bytes),
    encryptCore p,
    memEq "cp_" "ok1" "Bp" "Bpp" (8 * p.n),
    memEq "cp_" "ok2" "Cm" "Cpp" (8 * 8),
    copyArr "cp_" "kh" "sk_s" p.lenSec 0 0,
    copyArr "cp_" "kp" "g" p.lenSec 0 p.lenSE,
    cmovArr "cp_" (v "ok1" &&& v "ok2") "kh" "kp" p.lenSec,
    copyArr "cp_" "fin" "ct" p.ctBytes 0 0,
    copyArr "cp_" "fin" "kh" p.lenSec p.ctBytes 0,
    shake p "fin" 0 (p.ctBytes + p.lenSec) "ss" 0 p.lenSec] := by
  unfold KemImpl.Frodo.decaps
  simp only [h.nbar]
  rfl

/-- The specification's `M = C - B' S` of decapsulation, from the ciphertext and the `S^T` field. -/
def decM (p : Params) (ct stB : KemSpec.Bytes) : Array Nat :=
  KemSpec.Frodo.matSub p (KemSpec.Frodo.unpack p (ct.slice p.c1Bytes p.c2Bytes) (p.nbar * p.nbar))
    (KemSpec.Frodo.matMul p (KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n))
      ((KemSpec.Frodo.transpose (KemSpec.Frodo.decodeST stB) p.nbar p.n).map (KemSpec.Frodo.toZq p))
      p.nbar p.n p.nbar)

theorem get_copyArr (pfx : String) (dst src : Arr) (n dO sO : Nat) (x : Var)
    (hx1 : x ≠ pfx ++ "i") (hx2 : x ≠ pfx ++ "x") (σ : State) :
    (run (copyArr pfx dst src n dO sO) σ).get x = σ.get x :=
  run_get_of_not_mem _ x (fun hm => by
    rcases wv_copyArr pfx dst src n dO sO x hm with e | e
    · exact hx1 e
    · exact hx2 e) σ

theorem and01 (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : Word) else 0) &&& (if Q then 1 else 0)) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Decapsulation, the program's side, from the five input fields. -/
theorem run_decaps (p : Params) (h : ShakeOK p) (σ0 : State) (ct s0 pkI stI pkhI : KemSpec.Bytes)
    (hct : ct.size = p.ctBytes) (hs0 : s0.size = p.lenSec) (hpkI : pkI.size = p.pkBytes)
    (hstI : stI.size = 2 * p.n * 8) (hpkhI : pkhI.size = p.lenSec)
    (i1b : bytesOf σ0 "ct" 0 ct.size = ct) (i1i : IsBytes σ0 "ct" 0 ct.size)
    (i2b : bytesOf σ0 "sk_s" 0 s0.size = s0) (i2i : IsBytes σ0 "sk_s" 0 s0.size)
    (i3b : bytesOf σ0 "pk" 0 pkI.size = pkI) (i3i : IsBytes σ0 "pk" 0 pkI.size)
    (i4b : bytesOf σ0 "sk_ST" 0 stI.size = stI) (i4i : IsBytes σ0 "sk_ST" 0 stI.size)
    (i5b : bytesOf σ0 "pkh" 0 pkhI.size = pkhI) (i5i : IsBytes σ0 "pkh" 0 pkhI.size)
    (e : Array Nat × Array Nat × KemSpec.Bytes)
    (he : KemSpec.Frodo.encryptFrom p (pkI.slice 0 16) (pkI.slice 16 (p.pkBytes - 16)) pkhI
      (KemSpec.Frodo.bytesOfBitsLE (KemSpec.Frodo.decode p (decM p ct stI)))
      (ct.slice (p.c1Bytes + p.c2Bytes) p.lenSalt) = e) :
    bytesOf (run (KemImpl.Frodo.decaps p) σ0) "ss" 0 p.lenSec =
      p.shake (ct.slice 0 p.c1Bytes ++ ct.slice p.c1Bytes p.c2Bytes ++
        ct.slice (p.c1Bytes + p.c2Bytes) p.lenSalt ++
        (if (KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n) == e.1 &&
            KemSpec.Frodo.unpack p (ct.slice p.c1Bytes p.c2Bytes) (p.nbar * p.nbar) == e.2.1) = true
          then e.2.2 else s0)) p.lenSec := by
  have hD := h.D; have hn := h.n; have hse := h.se; have hsec := h.sec; have hsalt := h.salt
  have hB := h.B
  have hDn := Dn_lt p h
  have hpkB := pkBytes_eq p h
  have hc1 := c1Bytes_eq p h
  have hc2 := c2Bytes_eq p h
  have hctB : p.ctBytes = p.D * p.n + p.D * 8 + p.lenSalt := by
    unfold Params.ctBytes; rw [hc1, hc2]
  have hD8 : p.D * 8 ≤ 128 := by rcases hD with e | e <;> rw [e] <;> omega
  have hq : 0 < p.q := by unfold Params.q; exact Nat.two_pow_pos _
  have hcsl : ∀ off len, off + len ≤ ct.size → bytesOf σ0 "ct" off len = ct.slice off len :=
    fun off len hl => input_slice σ0 "ct" ct i1b off len hl
  have hib : ∀ off len, off + len ≤ ct.size → IsBytes σ0 "ct" off len := fun off len hl => by
    have := isBytes_sub σ0 "ct" 0 _ off len i1i hl; rwa [Nat.zero_add] at this
  rw [decaps_eq p h]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons]
  rw [show ∀ τ, run (block [shake p "fin" 0 (p.ctBytes + p.lenSec) "ss" 0 p.lenSec]) τ =
    run (shake p "fin" 0 (p.ctBytes + p.lenSec) "ss" 0 p.lenSec) τ from fun _ => rfl]
  -- B' = Unpack(c1), C = Unpack(c2)
  obtain ⟨u1, u2, u3⟩ := run_unpack p hD "ct" 0 "Bp" p.n (by decide) σ0 (by omega)
    (hib 0 _ (by omega))
  rw [hcsl 0 _ (by omega), ← hc1] at u1
  generalize run (unpack p.D "ct" 0 "Bp" (8 * p.n)) σ0 = σ1 at u1 u2 u3 ⊢
  have hct1 : σ1.arr "ct" = σ0.arr "ct" := u3 _ (by decide)
  obtain ⟨v1, v2, v3⟩ := run_unpack p hD "ct" p.c1Bytes "Cm" 8 (by decide) σ1 (by omega)
    (fun i hi => by rw [cell_of_arr hct1]; exact hib p.c1Bytes (p.D * 8) (by omega) i hi)
  rw [KPKE.bytesOf_of_arr hct1, hcsl _ _ (by omega), ← hc2] at v1
  generalize run (unpack p.D "ct" p.c1Bytes "Cm" (8 * 8)) σ1 = σ2 at v1 v2 v3 ⊢
  -- S^T as words
  have hst2 : σ2.arr "sk_ST" = σ0.arr "sk_ST" := by rw [v3 _ (by decide), u3 _ (by decide)]
  obtain ⟨w1, w2⟩ := run_stWords (p.n * 8) (by omega) σ2 (fun i hi => by
    rw [cell_of_arr hst2]; exact i4i i (by omega))
  generalize run (forR "i0" 0 (cN (p.n * 8)) (block [
      ld "w_lo" "sk_ST" (v "i0" <<< 1),
      ld "w_hi" "sk_ST" ((v "i0" <<< 1) + 1),
      st "ST" (v "i0") (v "w_lo" ||| (v "w_hi" <<< 8))])) σ2 = σ3 at w1 w2 ⊢
  have hBpv : ∀ k < 8 * p.n, (σ3.cell "Bp" k).toNat =
      (KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n))[k]! := fun k hk => by
    rw [cell_of_arr (w2 _ (by decide)), cell_of_arr (v3 _ (by decide)), u1 k hk, h.nbar]
  have hCmv : ∀ k < 64, (σ3.cell "Cm" k).toNat =
      (KemSpec.Frodo.unpack p (ct.slice p.c1Bytes p.c2Bytes) (p.nbar * p.nbar))[k]! := fun k hk => by
    rw [cell_of_arr (w2 _ (by decide)), v1 k hk, h.nbar]
  have hSTv : ∀ k < p.n * 8, (σ3.cell "ST" k).toNat = (KemSpec.Frodo.words16 stI)[k]! :=
    fun k hk => by
      rw [w1 k hk, words16_get _ _ (by omega), ← i4b, cell_byte_toNat _ _ _ _ _ i4i (by omega),
        cell_byte_toNat _ _ _ _ _ i4i (by omega), Nat.zero_add, Nat.zero_add, cell_of_arr hst2,
        cell_of_arr hst2]
  -- M = C - B' S
  have hCm3 : ∀ k < 64, (σ3.cell "Cm" k).toNat < p.q := fun k hk => by
    rw [hCmv k hk]; exact (unpack_get p _ _ k (by rw [h.nbar]; omega)).2
  obtain ⟨x1, x2⟩ := run_dmLoop p hD (by omega) σ3 hCm3
  generalize run (forR "i0" 0 (cN 8) (dmBody p)) σ3 = σ4 at x1 x2 ⊢
  have hM : (Array.ofFn (n := 64) fun k => (σ4.cell "M" k).toNat) = decM p ct stI := by
    unfold decM
    apply m_eq p hD h.nbar (KemSpec.Frodo.unpack p (ct.slice p.c1Bytes p.c2Bytes) (p.nbar * p.nbar))
      (KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n)) stI
      (fun k => (σ4.cell "M" k).toNat) (by unfold KemSpec.Frodo.unpack; simp [h.nbar])
      (by rw [hstI]; omega)
    intro i hi j hj
    show (σ4.cell "M" (8 * i + j)).toNat = _
    have hN : nsum (fun k => (σ3.cell "Bp" (i * p.n + k)).toNat *
        (σ3.cell "ST" (j * p.n + k)).toNat) p.n = nsum (fun k =>
          (KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n))[i * p.n + k]! *
          (KemSpec.Frodo.words16 stI)[j * p.n + k]!) p.n :=
      nsum_congr _ _ _ (fun k hk => by
        have h1 := row_lt p.n i k hi hk
        have h2 := row_lt p.n j k hj hk
        rw [hBpv _ h1, hSTv _ (by omega)])
    rw [x1 i hi j hj, hCmv _ (by omega), hN]
  -- gin = pkh || u' || salt, u' = Decode(M)
  have hpkh4 : σ4.arr "pkh" = σ0.arr "pkh" := by
    rw [x2 _ (by decide), w2 _ (by decide), v3 _ (by decide), u3 _ (by decide)]
  obtain ⟨y1, y2, y3⟩ := run_copyArr "cp_" "gin" "pkh" p.lenSec 0 0 (by decide) (by omega)
    (by omega) σ4
  generalize run (copyArr "cp_" "gin" "pkh" p.lenSec 0 0) σ4 = σ5 at y1 y2 y3 ⊢
  have hM5 : ∀ k, σ5.cell "M" k = σ4.cell "M" k := fun k => cell_of_arr (y3 _ (by decide)) k
  have hMq : ∀ k < 64, (σ5.cell "M" k).toNat < 2 ^ p.D := fun k hk => by
    obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < 8 ∧ j < 8 ∧ k = 8 * i + j :=
      ⟨k / 8, k % 8, by omega, Nat.mod_lt _ (by omega), by omega⟩
    rw [hM5, x1 i hi j hj]; exact Nat.mod_lt _ hq
  obtain ⟨z1, z2, z3, z4⟩ := run_decode p hB hD h.nbar "M" "gin" p.lenSec (by decide) σ5 (by omega)
    hMq
  have hM5' : (Array.ofFn (n := 64) fun k => (σ5.cell "M" k).toNat) = decM p ct stI := by
    rw [← hM]; simp only [hM5]
  rw [hM5', ← hsec] at z1
  rw [← hsec] at z2 z3
  generalize run (decode p "M" "gin" p.lenSec) σ5 = σ6 at z1 z2 z3 z4 ⊢
  obtain ⟨r1, r2, r3⟩ := run_copyArr "cp_" "gin" "ct" p.lenSalt (2 * p.lenSec)
    (p.c1Bytes + p.c2Bytes) (by decide) (by omega) (by omega) σ6
  generalize run (copyArr "cp_" "gin" "ct" p.lenSalt (2 * p.lenSec) (p.c1Bytes + p.c2Bytes)) σ6 = σ7
    at r1 r2 r3 ⊢
  have hct6 : σ6.arr "ct" = σ0.arr "ct" := by
    rw [z4 _ (by decide), y3 _ (by decide), x2 _ (by decide), w2 _ (by decide), v3 _ (by decide),
      u3 _ (by decide)]
  have hpk7 : σ7.arr "pk" = σ0.arr "pk" := by
    rw [r3 _ (by decide), z4 _ (by decide), y3 _ (by decide), x2 _ (by decide), w2 _ (by decide),
      v3 _ (by decide), u3 _ (by decide)]
  have hg1 : bytesOf σ7 "gin" 0 p.lenSec = pkhI := by
    rw [← i5b, hpkhI]
    exact bytesOf_congr' (fun i hi => by
      rw [r2 _ (Or.inl (by omega)), z3 _ (Or.inl (by omega)), y1 i hi, cell_of_arr hpkh4])
  have hg2 : bytesOf σ7 "gin" p.lenSec p.lenSec =
      KemSpec.Frodo.bytesOfBitsLE (KemSpec.Frodo.decode p (decM p ct stI)) := by
    rw [← z1]; exact bytesOf_congr' (fun i hi => r2 _ (Or.inl (by omega)))
  have hg3 : bytesOf σ7 "gin" (2 * p.lenSec) p.lenSalt =
      ct.slice (p.c1Bytes + p.c2Bytes) p.lenSalt := by
    rw [← hcsl _ _ (by omega)]
    exact bytesOf_congr' (fun i hi => by rw [r1 i hi, cell_of_arr hct6])
  have hgb : IsBytes σ7 "gin" 0 (2 * p.lenSec + p.lenSalt) := by
    intro i hi
    rcases Nat.lt_or_ge i p.lenSec with h1 | h1
    · rw [r2 _ (Or.inl (by omega)), z3 _ (Or.inl (by omega)), y1 i h1, cell_of_arr hpkh4]
      exact i5i i (by omega)
    rcases Nat.lt_or_ge i (2 * p.lenSec) with h2 | h2
    · rw [r2 _ (Or.inl (by omega)), show 0 + i = p.lenSec + (i - p.lenSec) by omega]
      exact z2 (i - p.lenSec) (by omega)
    · rw [show 0 + i = 2 * p.lenSec + (i - 2 * p.lenSec) by omega, r1 _ (by omega),
        cell_of_arr hct6]
      have := i1i (p.c1Bytes + p.c2Bytes + (i - 2 * p.lenSec)) (by omega)
      rw [Nat.zero_add] at this; exact this
  have hpsl : ∀ off len, off + len ≤ pkI.size → bytesOf σ0 "pk" off len = pkI.slice off len :=
    fun off len hl => input_slice σ0 "pk" pkI i3b off len hl
  have hp1 : bytesOf σ7 "pk" 0 16 = pkI.slice 0 16 := by
    rw [KPKE.bytesOf_of_arr hpk7, hpsl _ _ (by omega)]
  have hp2 : bytesOf σ7 "pk" 16 (p.D * p.n) = pkI.slice 16 (p.pkBytes - 16) := by
    rw [KPKE.bytesOf_of_arr hpk7, hpsl _ _ (by omega), hpkB, Nat.add_sub_cancel_left]
  have hpa : IsBytes σ7 "pk" 0 16 := fun i hi => by
    rw [cell_of_arr hpk7]; exact i3i i (by omega)
  have hpb : IsBytes σ7 "pk" 16 (p.D * p.n) := fun i hi => by
    rw [cell_of_arr hpk7]; have := i3i (16 + i) (by omega); rw [Nat.zero_add] at this; exact this
  -- B'', C', k'
  obtain ⟨E1, E2, E3, E4, E5, E6, E7⟩ :=
    run_encryptCore p h σ7 _ _ _ _ _ hg1 hg2 hg3 hgb hp1 hp2 hpa hpb
  rw [he] at E1 E2 E3
  generalize run (encryptCore p) σ7 = σ8 at E1 E2 E3 E4 E5 E6 E7 ⊢
  have hBp8 : ∀ k, σ8.cell "Bp" k = σ3.cell "Bp" k := fun k => by
    rw [cell_of_arr (E7 _ (by decide)), cell_of_arr (r3 _ (by decide)),
      cell_of_arr (z4 _ (by decide)), cell_of_arr (y3 _ (by decide)),
      cell_of_arr (x2 _ (by decide))]
  have hCm8 : ∀ k, σ8.cell "Cm" k = σ3.cell "Cm" k := fun k => by
    rw [cell_of_arr (E7 _ (by decide)), cell_of_arr (r3 _ (by decide)),
      cell_of_arr (z4 _ (by decide)), cell_of_arr (y3 _ (by decide)),
      cell_of_arr (x2 _ (by decide))]
  -- B' = B''? C = C'?
  have Q1 := run_memEq "cp_" "ok1" "Bp" "Bpp" (8 * p.n) (by omega) σ8
  have mq1 : ∀ a, (run (memEq "cp_" "ok1" "Bp" "Bpp" (8 * p.n)) σ8).arr a = σ8.arr a :=
    fun a => run_arr_of_not_mem _ a (by rw [memEq_wa]; simp) σ8
  generalize run (memEq "cp_" "ok1" "Bp" "Bpp" (8 * p.n)) σ8 = σ9 at Q1 mq1 ⊢
  have Q2 := run_memEq "cp_" "ok2" "Cm" "Cpp" (8 * 8) (by omega) σ9
  have mq2 : ∀ a, (run (memEq "cp_" "ok2" "Cm" "Cpp" (8 * 8)) σ9).arr a = σ9.arr a :=
    fun a => run_arr_of_not_mem _ a (by rw [memEq_wa]; simp) σ9
  have g10 : (run (memEq "cp_" "ok2" "Cm" "Cpp" (8 * 8)) σ9).get "ok1" = σ9.get "ok1" :=
    run_get_of_not_mem _ _ (by simp [memEq, forR, Stmt.wv, Stmt.wv_block, ld]) σ9
  generalize run (memEq "cp_" "ok2" "Cm" "Cpp" (8 * 8)) σ9 = σ10 at Q2 mq2 g10 ⊢
  have Q2' : σ10.get "ok2" = if (∀ j : Nat, j < 64 → σ9.cell "Cm" j = σ9.cell "Cpp" j) then 1 else 0 := Q2
  -- kh = s, kp = k'
  obtain ⟨a1, a2, a3⟩ := run_copyArr "cp_" "kh" "sk_s" p.lenSec 0 0 (by decide) (by omega)
    (by omega) σ10
  have g11a := get_copyArr "cp_" "kh" "sk_s" p.lenSec 0 0 "ok1" (by decide) (by decide) σ10
  have g11b := get_copyArr "cp_" "kh" "sk_s" p.lenSec 0 0 "ok2" (by decide) (by decide) σ10
  generalize run (copyArr "cp_" "kh" "sk_s" p.lenSec 0 0) σ10 = σ11 at a1 a2 a3 g11a g11b ⊢
  obtain ⟨b1, b2, b3⟩ := run_copyArr "cp_" "kp" "g" p.lenSec 0 p.lenSE (by decide) (by omega)
    (by omega) σ11
  have g12a := get_copyArr "cp_" "kp" "g" p.lenSec 0 p.lenSE "ok1" (by decide) (by decide) σ11
  have g12b := get_copyArr "cp_" "kp" "g" p.lenSec 0 p.lenSE "ok2" (by decide) (by decide) σ11
  generalize run (copyArr "cp_" "kp" "g" p.lenSec 0 p.lenSE) σ11 = σ12 at b1 b2 b3 g12a g12b ⊢
  have hev : eval σ12 (v "ok1" &&& v "ok2") =
      if ((∀ j < 8 * p.n, σ8.cell "Bp" j = σ8.cell "Bpp" j) ∧
        (∀ j : Nat, j < 64 → σ9.cell "Cm" j = σ9.cell "Cpp" j)) then 1 else 0 := by
    show σ12.get "ok1" &&& σ12.get "ok2" = _
    rw [g12a, g12b, g11a, g11b, g10, Q1, Q2']
    exact and01 _ _
  have hc01 : eval σ12 (v "ok1" &&& v "ok2") = 0 ∨ eval σ12 (v "ok1" &&& v "ok2") = 1 := by
    rw [hev]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨k1, k2, k3⟩ := run_cmovArr "cp_" (v "ok1" &&& v "ok2") "kh" "kp" p.lenSec (by omega)
    (by decide) σ12 hc01
  generalize run (cmovArr "cp_" (v "ok1" &&& v "ok2") "kh" "kp" p.lenSec) σ12 = σ13 at k1 k2 k3 ⊢
  have hg11 : σ11.arr "g" = σ8.arr "g" := by rw [a3 _ (by decide), mq2, mq1]
  have hsks : σ10.arr "sk_s" = σ0.arr "sk_s" := by
    rw [mq2, mq1, E7 _ (by decide), r3 _ (by decide), z4 _ (by decide), y3 _ (by decide),
      x2 _ (by decide), w2 _ (by decide), v3 _ (by decide), u3 _ (by decide)]
  have hBpArr : KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n) =
      Array.ofFn (n := 8 * p.n) fun k => (σ8.cell "Bp" k).toNat :=
    (ofFn_of_get _ _ (by unfold KemSpec.Frodo.unpack; simp [h.nbar]) _
      (fun k hk => by rw [hBp8, hBpv k hk])).symm
  have hCmArr : KemSpec.Frodo.unpack p (ct.slice p.c1Bytes p.c2Bytes) (p.nbar * p.nbar) =
      Array.ofFn (n := 64) fun k => (σ9.cell "Cm" k).toNat :=
    (ofFn_of_get _ _ (by unfold KemSpec.Frodo.unpack; simp [h.nbar]) _
      (fun k hk => by rw [cell_of_arr (mq1 _), hCm8, hCmv k hk])).symm
  have hCpp9 : e.2.1 = Array.ofFn (n := 64) fun k => (σ9.cell "Cpp" k).toNat := by
    rw [← E2]; simp only [cell_of_arr (mq1 _)]
  have hiff : ((KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n) == e.1 &&
      KemSpec.Frodo.unpack p (ct.slice p.c1Bytes p.c2Bytes) (p.nbar * p.nbar) == e.2.1) = true) ↔
      ((∀ j < 8 * p.n, σ8.cell "Bp" j = σ8.cell "Bpp" j) ∧
        (∀ j < 64, σ9.cell "Cm" j = σ9.cell "Cpp" j)) := by
    rw [Bool.and_eq_true, hBpArr, ← E1, hCmArr, hCpp9]
    exact and_congr (ofFn_beq_iff _ _ _) (ofFn_beq_iff _ _ _)
  have hkh : bytesOf σ13 "kh" 0 p.lenSec =
      if (KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n) == e.1 &&
        KemSpec.Frodo.unpack p (ct.slice p.c1Bytes p.c2Bytes) (p.nbar * p.nbar) == e.2.1) = true
      then e.2.2 else s0 := by
    by_cases hcnd : (KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n) == e.1 &&
        KemSpec.Frodo.unpack p (ct.slice p.c1Bytes p.c2Bytes) (p.nbar * p.nbar) == e.2.1) = true
    · rw [ite_pos' hcnd]
      have hc1v : eval σ12 (v "ok1" &&& v "ok2") = 1 := by rw [hev, ite_pos' (hiff.mp hcnd)]
      rw [← E3]
      exact bytesOf_congr' (fun i hi => by
        rw [k1 (0 + i) (by omega), hc1v, ite_pos' rfl, b1 i hi, cell_of_arr hg11])
    · rw [ite_neg' hcnd]
      have hc0v : eval σ12 (v "ok1" &&& v "ok2") = 0 := by
        rw [hev, ite_neg' (fun hh => hcnd (hiff.mpr hh))]
      rw [← i2b, hs0]
      exact bytesOf_congr' (fun i hi => by
        rw [k1 (0 + i) (by omega), hc0v, ite_neg' (by decide), cell_of_arr (b3 _ (by decide)),
          a1 i hi, cell_of_arr hsks])
  have hkhb : IsBytes σ13 "kh" 0 p.lenSec := by
    intro i hi
    rw [k1 (0 + i) (by omega)]
    split
    · rw [b1 i hi, cell_of_arr hg11]; exact E4 i hi
    · rw [cell_of_arr (b3 _ (by decide)), a1 i hi, cell_of_arr hsks]; exact i2i i (by omega)
  -- fin = ct || kHat
  have hct13 : σ13.arr "ct" = σ0.arr "ct" := by
    rw [k3 _ (by decide), b3 _ (by decide), a3 _ (by decide), mq2, mq1, E7 _ (by decide),
      r3 _ (by decide), hct6]
  have hct0 : bytesOf σ0 "ct" 0 p.ctBytes = ct := by rw [← hct]; exact i1b
  obtain ⟨f1, f2, f3⟩ := run_copyArr "cp_" "fin" "ct" p.ctBytes 0 0 (by decide) (by omega)
    (by omega) σ13
  have f4 := bytes_copyArr "cp_" "fin" "ct" p.ctBytes 0 0 (by decide) (by omega) (by omega) σ13
  have f5 := isBytes_copyArr "cp_" "fin" "ct" p.ctBytes 0 0 (by decide) (by omega) (by omega) σ13
    (fun i hi => by rw [cell_of_arr hct13]; exact i1i i (by omega))
  rw [KPKE.bytesOf_of_arr hct13, hct0] at f4
  generalize run (copyArr "cp_" "fin" "ct" p.ctBytes 0 0) σ13 = σ14 at f1 f2 f3 f4 f5 ⊢
  have hkh14 : σ14.arr "kh" = σ13.arr "kh" := f3 _ (by decide)
  obtain ⟨t1, t2, t3⟩ := run_copyArr "cp_" "fin" "kh" p.lenSec p.ctBytes 0 (by decide) (by omega)
    (by omega) σ14
  have t4 := bytes_copyArr "cp_" "fin" "kh" p.lenSec p.ctBytes 0 (by decide) (by omega) (by omega)
    σ14
  rw [KPKE.bytesOf_of_arr hkh14, hkh] at t4
  generalize run (copyArr "cp_" "fin" "kh" p.lenSec p.ctBytes 0) σ14 = σ15 at t1 t2 t3 t4 ⊢
  have hfin : bytesOf σ15 "fin" 0 (p.ctBytes + p.lenSec) = ct ++
      (if (KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n) == e.1 &&
        KemSpec.Frodo.unpack p (ct.slice p.c1Bytes p.c2Bytes) (p.nbar * p.nbar) == e.2.1) = true
      then e.2.2 else s0) := by
    have : bytesOf σ15 "fin" 0 p.ctBytes = bytesOf σ14 "fin" 0 p.ctBytes :=
      bytesOf_congr' (fun i hi => t2 _ (Or.inl (by omega)))
    rw [bytesOf_append, Nat.zero_add, t4, this, f4]
  have hfinb : IsBytes σ15 "fin" 0 (p.ctBytes + p.lenSec) := by
    intro i hi
    rcases Nat.lt_or_ge i p.ctBytes with h1 | h1
    · rw [t2 _ (Or.inl (by omega))]; exact f5 i h1
    · rw [show 0 + i = p.ctBytes + (i - p.ctBytes) by omega, t1 _ (by omega),
        cell_of_arr hkh14]
      exact hkhb (i - p.ctBytes) (by omega)
  -- ss = SHAKE(c1 || c2 || salt || kHat, lensec)
  obtain ⟨s1, s2, s3, s4⟩ := run_fshake p "fin" 0 (p.ctBytes + p.lenSec) "ss" 0 p.lenSec σ15
    (by names_ok) (by omega) (by omega) hfinb
  rw [hfin] at s1
  rw [s1]
  have hsplit : ct.slice 0 p.c1Bytes ++ ct.slice p.c1Bytes p.c2Bytes ++
      ct.slice (p.c1Bytes + p.c2Bytes) p.lenSalt = ct := by
    rw [← hcsl 0 p.c1Bytes (by omega), ← hcsl p.c1Bytes p.c2Bytes (by omega),
      ← hcsl _ _ (by omega)]
    conv => rhs; rw [← hct0]
    rw [show p.ctBytes = p.c1Bytes + p.c2Bytes + p.lenSalt from rfl, bytesOf_append, bytesOf_append]
    simp only [Nat.zero_add]
  rw [hsplit]

theorem size_slice (b : KemSpec.Bytes) (off len : Nat) (h : off + len ≤ b.size) :
    (b.slice off len).size = len := by
  unfold KemSpec.Bytes.slice; rw [ByteArray.size_extract]; omega

theorem slice_slice (b : KemSpec.Bytes) (o n o' n' : Nat) (h : o' + n' ≤ n) :
    (b.slice o n).slice o' n' = b.slice (o + o') n' := by
  unfold KemSpec.Bytes.slice
  rw [ByteArray.extract_extract, Nat.min_eq_left (by omega), Nat.add_assoc]

theorem decaps_spec (p : Params) (sk ct : KemSpec.Bytes) : KemSpec.Frodo.decaps p sk ct =
    p.shake (ct.slice 0 p.c1Bytes ++ ct.slice p.c1Bytes p.c2Bytes ++
      ct.slice (p.c1Bytes + p.c2Bytes) p.lenSalt ++
      (if (KemSpec.Frodo.unpack p (ct.slice 0 p.c1Bytes) (p.nbar * p.n) ==
            (KemSpec.Frodo.encryptFrom p (sk.slice p.lenSec 16)
              (sk.slice (p.lenSec + 16) (p.pkBytes - 16))
              (sk.slice (p.lenSec + p.pkBytes + 2 * p.n * p.nbar) p.lenSec)
              (KemSpec.Frodo.bytesOfBitsLE (KemSpec.Frodo.decode p
                (decM p ct (sk.slice (p.lenSec + p.pkBytes) (2 * p.n * p.nbar)))))
              (ct.slice (p.c1Bytes + p.c2Bytes) p.lenSalt)).1 &&
          KemSpec.Frodo.unpack p (ct.slice p.c1Bytes p.c2Bytes) (p.nbar * p.nbar) ==
            (KemSpec.Frodo.encryptFrom p (sk.slice p.lenSec 16)
              (sk.slice (p.lenSec + 16) (p.pkBytes - 16))
              (sk.slice (p.lenSec + p.pkBytes + 2 * p.n * p.nbar) p.lenSec)
              (KemSpec.Frodo.bytesOfBitsLE (KemSpec.Frodo.decode p
                (decM p ct (sk.slice (p.lenSec + p.pkBytes) (2 * p.n * p.nbar)))))
              (ct.slice (p.c1Bytes + p.c2Bytes) p.lenSalt)).2.1) = true
        then (KemSpec.Frodo.encryptFrom p (sk.slice p.lenSec 16)
              (sk.slice (p.lenSec + 16) (p.pkBytes - 16))
              (sk.slice (p.lenSec + p.pkBytes + 2 * p.n * p.nbar) p.lenSec)
              (KemSpec.Frodo.bytesOfBitsLE (KemSpec.Frodo.decode p
                (decM p ct (sk.slice (p.lenSec + p.pkBytes) (2 * p.n * p.nbar)))))
              (ct.slice (p.c1Bytes + p.c2Bytes) p.lenSalt)).2.2
        else sk.slice 0 p.lenSec)) p.lenSec := rfl

/-- The inputs of the decapsulation program: the ciphertext and the four fields of `sk`. -/
def decapsInputs (p : Params) (sk ct : KemSpec.Bytes) : List (Arr × KemSpec.Bytes) :=
  [("ct", ct), ("sk_s", sk.slice 0 p.lenSec), ("pk", sk.slice p.lenSec p.pkBytes),
    ("sk_ST", sk.slice (p.lenSec + p.pkBytes) (2 * p.n * p.nbar)),
    ("pkh", sk.slice (p.lenSec + p.pkBytes + 2 * p.n * p.nbar) p.lenSec)]

/-- Decapsulation returns the specification's shared secret. -/
theorem decaps_correct (p : Params) (h : ShakeOK p) (sk ct : KemSpec.Bytes)
    (hsk : sk.size = p.skBytes) (hct : ct.size = p.ctBytes) :
    progOutput (run (KemImpl.Frodo.decaps p) (progInputs (decapsInputs p sk ct))) "ss" p.lenSec =
      KemSpec.Frodo.decaps p sk ct := by
  have hskB := skBytes_eq p h
  have hpkB := pkBytes_eq p h
  have hnd : ((decapsInputs p sk ct).map Prod.fst).Nodup := by simp [decapsInputs]
  have m1 : ("ct", ct) ∈ decapsInputs p sk ct := by simp [decapsInputs]
  have m2 : ("sk_s", sk.slice 0 p.lenSec) ∈ decapsInputs p sk ct := by simp [decapsInputs]
  have m3 : ("pk", sk.slice p.lenSec p.pkBytes) ∈ decapsInputs p sk ct := by simp [decapsInputs]
  have m4 : ("sk_ST", sk.slice (p.lenSec + p.pkBytes) (2 * p.n * p.nbar)) ∈ decapsInputs p sk ct := by
    simp [decapsInputs]
  have m5 : ("pkh", sk.slice (p.lenSec + p.pkBytes + 2 * p.n * p.nbar) p.lenSec) ∈
      decapsInputs p sk ct := by simp [decapsInputs]
  rw [progOutput_eq, decaps_spec]
  exact run_decaps p h _ ct _ _ _ _ hct (size_slice _ _ _ (by omega))
    (size_slice _ _ _ (by omega)) (by rw [size_slice _ _ _ (by rw [h.nbar]; omega), h.nbar])
    (size_slice _ _ _ (by rw [h.nbar]; omega))
    (bytesOf_progInputs _ _ _ hnd m1) (isBytes_progInputs _ _ _ hnd m1)
    (bytesOf_progInputs _ _ _ hnd m2) (isBytes_progInputs _ _ _ hnd m2)
    (bytesOf_progInputs _ _ _ hnd m3) (isBytes_progInputs _ _ _ hnd m3)
    (bytesOf_progInputs _ _ _ hnd m4) (isBytes_progInputs _ _ _ hnd m4)
    (bytesOf_progInputs _ _ _ hnd m5) (isBytes_progInputs _ _ _ hnd m5) _
    (by rw [slice_slice _ _ _ _ _ (by omega), slice_slice _ _ _ _ _ (by omega), Nat.add_zero])

/-! ## The six SHAKE parameter sets -/

open KemSpec.Frodo (frodo640 frodo976 frodo1344) in
theorem shakeOK (e : Bool) (p : Params)
    (hp : p = frodo640 e .shake ∨ p = frodo976 e .shake ∨ p = frodo1344 e .shake) : ShakeOK p := by
  rcases hp with rfl | rfl | rfl <;> cases e <;>
    exact ⟨rfl, by decide, by decide, rfl, by decide, rfl, by decide, by decide, by decide, by decide⟩

end KemImpl.Correct.FrodoProof

namespace KemImpl.Correct
open CT KemSpec
open KemSpec.Frodo (frodo640 frodo976 frodo1344)

/-- FrodoKEM's programs. Key generation reads `rand = s || seedSE || z`, encapsulation
`rand = u || salt`; decapsulation takes the ciphertext and the four fields of `sk` as separate
arrays. -/
def progFrodo (p : KemSpec.Frodo.Params) : DetKEM where
  keyGen c :=
    let σ := run (KemImpl.Frodo.keyGen p) (progInputs [("rand", c)])
    (progOutput σ "pk" p.pkBytes, progOutput σ "sk" p.skBytes)
  encaps pk c :=
    let σ := run (KemImpl.Frodo.encaps p) (progInputs [("pk", pk), ("rand", c)])
    (progOutput σ "ss" p.lenSec, progOutput σ "ct" p.ctBytes)
  decaps sk ct :=
    let σ := run (KemImpl.Frodo.decaps p) (progInputs [("ct", ct), ("sk_s", sk.slice 0 p.lenSec),
      ("pk", sk.slice p.lenSec p.pkBytes),
      ("sk_ST", sk.slice (p.lenSec + p.pkBytes) (2 * p.n * p.nbar)),
      ("pkh", sk.slice (p.lenSec + p.pkBytes + 2 * p.n * p.nbar) p.lenSec)])
    progOutput σ "ss" p.lenSec

/-- FrodoKEM-640, -976 and -1344 with SHAKE, salted (`e = false`) and ephemeral (`e = true`):
the programs refine the specification on every input of the right lengths. -/
theorem frodo_refines (e : Bool) (p : KemSpec.Frodo.Params)
    (hp : p = frodo640 e .shake ∨ p = frodo976 e .shake ∨ p = frodo1344 e .shake) :
    RefinesOn (KemSpec.Frodo.sizes p) Domain.all (progFrodo p) (KemSpec.Frodo.det p) := by
  have h := FrodoProof.shakeOK e p hp
  refine ⟨fun c hc _ => ?_, fun pk c hpk hc _ => ?_, fun sk ct hsk hct _ => ?_⟩
  · obtain ⟨h1, h2⟩ := FrodoProof.keyGen_correct p h c hc
    exact Prod.ext h1 h2
  · obtain ⟨h1, h2⟩ := FrodoProof.encaps_correct p h pk c hpk hc
    exact Prod.ext h1 h2
  · exact FrodoProof.decaps_correct p h sk ct hsk hct

end KemImpl.Correct
