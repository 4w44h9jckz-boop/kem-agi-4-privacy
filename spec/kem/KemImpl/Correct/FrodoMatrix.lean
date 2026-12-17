import KemImpl.Correct.FrodoSample
import KemImpl.Correct.FrodoSponge
import KemImpl.Correct.KpkeCommon

/-!
# FrodoKEM's matrix arithmetic

The specification's matrix products, sums and `Gen` (Sections 6.7 and 7) entry by entry, and
the program's loops that compute them: the products accumulate in 64-bit words, which agree
with the specification modulo `q` because `q` divides `2^64`.
-/

namespace KemImpl.Correct.FrodoProof
open CT KemImpl.Frodo
open KemSpec.Frodo (Params)
open KemImpl.Correct.KSponge (run_kSponge KSpongeNames)
open KemImpl.Correct.KPKE (bytesOf_append bytesOf_congr' cell_of_arr)

/-! ## The specification, entry by entry -/

/-- `Σ_{k < n} f k`, in the specification's order. -/
def nsum (f : Nat → Nat) (n : Nat) : Nat := (List.range' 0 n).foldl (fun a k => a + f k) 0

theorem nsum_succ (f : Nat → Nat) (n : Nat) : nsum f (n + 1) = nsum f n + f n := by
  simp [nsum, List.range'_concat, List.foldl_append]

theorem nsum_mod (q : Nat) (f g : Nat → Nat) (n : Nat) (h : ∀ k < n, f k % q = g k % q) :
    nsum f n % q = nsum g n % q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nsum_succ, nsum_succ, Nat.add_mod, ih (fun k hk => h k (by omega)), h n (by omega),
      ← Nat.add_mod]

theorem getElem!_map' {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (a : Array α) (i : Nat)
    (hi : i < a.size) : (a.map f)[i]! = f a[i]! := by
  rw [getElem!_pos (a.map f) i (by simpa using hi), getElem!_pos a i hi, Array.getElem_map]

theorem size_matMul (p : Params) (X Y : Array Nat) (n1 n2 n3 : Nat) :
    (KemSpec.Frodo.matMul p X Y n1 n2 n3).size = n1 * n3 := by
  simp [KemSpec.Frodo.matMul]

theorem matMul_get (p : Params) (X Y : Array Nat) (n1 n2 n3 i j : Nat) (hi : i < n1)
    (hj : j < n3) :
    (KemSpec.Frodo.matMul p X Y n1 n2 n3)[i * n3 + j]! =
      nsum (fun k => X[i * n2 + k]! * Y[k * n3 + j]!) n2 % p.q := by
  have hlt : i * n3 + j < n1 * n3 := by
    have := Nat.mul_le_mul_right n3 (show i + 1 ≤ n1 by omega)
    rw [Nat.succ_mul] at this; omega
  unfold KemSpec.Frodo.matMul
  rw [getElem!_pos _ _ (by simpa using hlt), Array.getElem_ofFn]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, Id.run]
  have e1 : (i * n3 + j) / n3 = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have e2 : (i * n3 + j) % n3 = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp [e1, e2, nsum]; rfl

theorem size_matAdd (p : Params) (X Y : Array Nat) :
    (KemSpec.Frodo.matAdd p X Y).size = min X.size Y.size := by
  simp [KemSpec.Frodo.matAdd]

theorem matAdd_get (p : Params) (X Y : Array Nat) (k : Nat) (hX : k < X.size) (hY : k < Y.size) :
    (KemSpec.Frodo.matAdd p X Y)[k]! = (X[k]! + Y[k]!) % p.q := by
  unfold KemSpec.Frodo.matAdd
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_zipWith, getElem!_pos X k hX,
    getElem!_pos Y k hY]

theorem size_matSub (p : Params) (X Y : Array Nat) :
    (KemSpec.Frodo.matSub p X Y).size = min X.size Y.size := by
  simp [KemSpec.Frodo.matSub]

theorem matSub_get (p : Params) (X Y : Array Nat) (k : Nat) (hX : k < X.size) (hY : k < Y.size) :
    (KemSpec.Frodo.matSub p X Y)[k]! = (X[k]! + p.q - Y[k]!) % p.q := by
  unfold KemSpec.Frodo.matSub
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_zipWith, getElem!_pos X k hX,
    getElem!_pos Y k hY]

theorem size_transpose {α : Type} [Inhabited α] (X : Array α) (n1 n2 : Nat) :
    (KemSpec.Frodo.transpose X n1 n2).size = n2 * n1 := by
  simp [KemSpec.Frodo.transpose]

/-- Entry `(k, j)` of the transpose of an `n1 × n2` matrix is entry `(j, k)`. -/
theorem transpose_get {α : Type} [Inhabited α] (X : Array α) (n1 n2 k j : Nat) (hk : k < n2)
    (hj : j < n1) : (KemSpec.Frodo.transpose X n1 n2)[k * n1 + j]! = X[j * n2 + k]! := by
  have hlt : k * n1 + j < n2 * n1 := by
    have := Nat.mul_le_mul_right n1 (show k + 1 ≤ n2 by omega)
    rw [Nat.succ_mul] at this; omega
  unfold KemSpec.Frodo.transpose
  rw [getElem!_pos _ _ (by simpa using hlt), Array.getElem_ofFn]
  have e1 : (k * n1 + j) / n1 = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have e2 : (k * n1 + j) % n1 = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [e1, e2]

theorem size_sampleMatrix (p : Params) (r : Array Nat) (off n1 n2 : Nat) :
    (KemSpec.Frodo.sampleMatrix p r off n1 n2).size = n1 * n2 := by
  simp [KemSpec.Frodo.sampleMatrix]

theorem sampleMatrix_get (p : Params) (r : Array Nat) (off n1 n2 k : Nat) (hk : k < n1 * n2) :
    (KemSpec.Frodo.sampleMatrix p r off n1 n2)[k]! = KemSpec.Frodo.sample p r[off + k]! := by
  unfold KemSpec.Frodo.sampleMatrix
  rw [getElem!_pos _ _ (by simpa using hk), Array.getElem_ofFn]

/-- The nested push loops of `Gen`. -/
theorem foldl_rows (G : Nat → Nat → Nat) (n : Nat) : ∀ m,
    List.foldl (fun (b : Array Nat) a => b ++ (List.map (G a) (List.range' 0 n)).toArray) #[]
      (List.range' 0 m) = Array.ofFn (n := m * n) fun ij => G (ij.val / n) (ij.val % n) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range'_concat, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    apply Array.ext (by simp [Nat.succ_mul])
    intro i _ h2
    have h1 : i < m * n + n := by simpa [Nat.succ_mul] using h2
    rw [Array.getElem_ofFn]
    by_cases hi : i < m * n
    · rw [Array.getElem_append_left (by simpa using hi), Array.getElem_ofFn]
    · rw [Array.getElem_append_right (by simp; omega)]
      simp only [List.getElem_toArray, List.getElem_map, List.getElem_range', Array.size_ofFn,
        Nat.zero_add, Nat.one_mul]
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp at h1
        · exact h
      have e1 : i / n = m := by
        apply Nat.div_eq_of_lt_le
        · omega
        · rw [Nat.succ_mul]; omega
      have e2 : i % n = i - m * n := by
        have := Nat.div_add_mod i n; rw [e1] at this; rw [Nat.mul_comm] at this; omega
      rw [e1, e2]

theorem genSHAKE_get (p : Params) (s : KemSpec.Bytes) (i j : Nat) (hi : i < p.n) (hj : j < p.n) :
    (KemSpec.Frodo.genSHAKE p s)[i * p.n + j]! =
      ((KemSpec.Keccak.shake128 (⟨#[UInt8.ofNat (i % 256), UInt8.ofNat (i / 256)]⟩ ++ s)
          (2 * p.n))[2 * j]!.toNat +
        256 * (KemSpec.Keccak.shake128 (⟨#[UInt8.ofNat (i % 256), UInt8.ofNat (i / 256)]⟩ ++ s)
          (2 * p.n))[2 * j + 1]!.toNat) % p.q := by
  have hlt : i * p.n + j < p.n * p.n := by
    have := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.n by omega)
    rw [Nat.succ_mul] at this; omega
  unfold KemSpec.Frodo.genSHAKE
  simp [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  rw [foldl_rows (fun a x => ((KemSpec.Keccak.shake128 (⟨#[UInt8.ofNat (a % 256), UInt8.ofNat (a / 256)]⟩ ++ s)
          (2 * p.n))[2 * x]!.toNat +
        256 * (KemSpec.Keccak.shake128 (⟨#[UInt8.ofNat (a % 256), UInt8.ofNat (a / 256)]⟩ ++ s)
          (2 * p.n))[2 * x + 1]!.toNat) % p.q)]
  show (Array.ofFn _)[i * p.n + j]! = _
  rw [getElem!_pos _ _ (by simpa using hlt), Array.getElem_ofFn]
  have e1 : (i * p.n + j) / p.n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have e2 : (i * p.n + j) % p.n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [e1, e2]

/-! ## `S^T` in the secret key, and reduction modulo `q` -/

theorem push_get (a : Array UInt8) (x : UInt8) (t : Nat) :
    (a.push x)[t]! = if t < a.size then a[t]! else if t = a.size then x else default := by
  by_cases h1 : t < a.size
  · rw [getElem!_pos (a.push x) t (by simp; omega), Array.getElem_push_lt h1, getElem!_pos a t h1]
    simp [h1]
  · by_cases h2 : t = a.size
    · subst h2; rw [getElem!_pos (a.push x) _ (by simp), Array.getElem_push_eq]; simp
    · rw [getElem!_neg (a.push x) t (by simp; omega)]; simp [h1, h2]

theorem encodeST_spec (ST : Array Int) :
    (KemSpec.Frodo.encodeST ST).size = 2 * ST.size ∧
    ∀ t < 2 * ST.size, (KemSpec.Frodo.encodeST ST)[t]! =
      UInt8.ofNat (if t % 2 = 0 then (ST[t / 2]! % 65536).toNat % 256
        else (ST[t / 2]! % 65536).toNat / 256) := by
  unfold KemSpec.Frodo.encodeST
  simp only [Array.forIn_pure_yield_eq_foldl, Id.run, Nat.toUInt8_eq]
  refine Array.foldl_induction (fun i (b : KemSpec.Bytes) => b.size = 2 * i ∧ ∀ t < 2 * i, b[t]! =
      UInt8.ofNat (if t % 2 = 0 then (ST[t / 2]! % 65536).toNat % 256
        else (ST[t / 2]! % 65536).toNat / 256)) ⟨rfl, fun t ht => by omega⟩ ?_
  intro i b ⟨hs, hb⟩
  rcases b with ⟨a⟩
  simp only [ByteArray.size] at hs
  show ByteArray.size ⟨(a.push _).push _⟩ = _ ∧ ∀ t < _, (⟨(a.push _).push _⟩ : KemSpec.Bytes)[t]! = _
  refine ⟨by simp [ByteArray.size]; omega, fun t ht => ?_⟩
  rw [getElem!_bytes, push_get, push_get]
  have hST : ST[t / 2]! = ST[i] ∨ t < 2 * i.val := by
    by_cases h : t < 2 * i.val
    · exact Or.inr h
    · left; rw [getElem!_pos ST (t / 2) (by omega)]; congr 1; omega
  by_cases h1 : t < 2 * i.val
  · simp only [Array.size_push, show t < a.size by omega, ↓reduceIte, show t < a.size + 1 by omega]
    have := hb t h1; rwa [getElem!_bytes] at this
  · rcases hST with hST | hST
    · rw [hST]
      by_cases h2 : t = 2 * i.val
      · obtain rfl : t = a.size := by omega
        simp [show a.size % 2 = 0 by omega]
      · obtain rfl : t = a.size + 1 := by omega
        simp [show ¬ (a.size + 1) % 2 = 0 by omega]
    · omega

theorem size_encodeST (ST : Array Int) : (KemSpec.Frodo.encodeST ST).size = 2 * ST.size :=
  (encodeST_spec ST).1

theorem q_cases (p : Params) (hD : p.D = 15 ∨ p.D = 16) : p.q = 32768 ∨ p.q = 65536 := by
  unfold Params.q; rcases hD with h | h <;> rw [h] <;> decide

/-- A 16-bit residue reduced mod `q` is the specification's `toZq`. -/
theorem toZq_16 (p : Params) (hD : p.D = 15 ∨ p.D = 16) (e : Int) :
    (e % 65536).toNat % p.q = KemSpec.Frodo.toZq p e := by
  unfold KemSpec.Frodo.toZq
  rcases q_cases p hD with h | h <;> rw [h] <;> omega

theorem decodeST_get (p : Params) (hD : p.D = 15 ∨ p.D = 16) (b : KemSpec.Bytes) (k : Nat)
    (hk : k < b.size / 2) :
    KemSpec.Frodo.toZq p (KemSpec.Frodo.decodeST b)[k]! = (KemSpec.Frodo.words16 b)[k]! % p.q := by
  unfold KemSpec.Frodo.decodeST
  rw [getElem!_map' _ _ _ (by simp [KemSpec.Frodo.words16]; omega)]
  unfold KemSpec.Frodo.toZq
  rcases q_cases p hD with h | h <;> rw [h] <;> split <;> omega

/-! ## Words modulo `q` -/

/-- `Σ_{k < n} f k` in 64-bit words, the program's accumulation order. -/
def usum (f : Nat → Word) (n : Nat) : Word := (List.range' 0 n).foldl (fun a k => a + f k) 0

theorem usum_succ (f : Nat → Word) (n : Nat) : usum f (n + 1) = usum f n + f n := by
  simp [usum, List.range'_concat, List.foldl_append]

theorem q_dvd (p : Params) (hD : p.D = 15 ∨ p.D = 16) : p.q ∣ 2 ^ 64 := by
  rcases q_cases p hD with h | h <;> rw [h] <;> decide

theorem toNat_add_mod (q : Nat) (hq : q ∣ 2 ^ 64) (a b : Word) :
    (a + b).toNat % q = (a.toNat + b.toNat) % q := by
  rw [UInt64.toNat_add, Nat.mod_mod_of_dvd _ hq]

theorem toNat_mul_mod (q : Nat) (hq : q ∣ 2 ^ 64) (a b : Word) :
    (a * b).toNat % q = (a.toNat * b.toNat) % q := by
  rw [UInt64.toNat_mul, Nat.mod_mod_of_dvd _ hq]

theorem toNat_sub_mod (q : Nat) (hq : q ∣ 2 ^ 64) (a b : Word) :
    (a - b).toNat % q = (2 ^ 64 - b.toNat + a.toNat) % q := by
  rw [UInt64.toNat_sub, Nat.mod_mod_of_dvd _ hq]

theorem toNat_usum_mod (q : Nat) (hq : q ∣ 2 ^ 64) (x y : Nat → Word) (n : Nat) :
    (usum (fun t => x t * y t) n).toNat % q = nsum (fun t => (x t).toNat * (y t).toNat) n % q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [usum_succ, nsum_succ, toNat_add_mod q hq, Nat.add_mod, ih, toNat_mul_mod q hq]
    exact (Nat.add_mod _ _ _).symm

theorem mask_toNat (p : Params) (hD : p.D = 15 ∨ p.D = 16) (x : Word) :
    (x &&& (p.q - 1).toUInt64).toNat = x.toNat % p.q := by
  rw [UInt64.toNat_and]
  rcases q_cases p hD with h | h <;> rw [h]
  · rw [show ((32768 - 1 : Nat).toUInt64).toNat = 2 ^ 15 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  · rw [show ((65536 - 1 : Nat).toUInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-! ## The products' inner loops -/

theorem acc_ne : ∀ j < 8, acc j ≠ "mm_a" ∧ acc j ≠ "mm_b" ∧ acc j ≠ "mm_c" ∧ acc j ≠ "mm_e" ∧
    acc j ≠ "mm_f" ∧ acc j ≠ "i0" ∧ acc j ≠ "i1" := by decide +kernel

theorem acc_inj : ∀ j < 8, ∀ j' < 8, acc j = acc j' → j = j' := by decide +kernel

/-- One accumulation: `acc j += X * yA[yI j]`. -/
def accStep (X : Var) (yA : Arr) (yI : Nat → Exp) (j : Nat) : Stmt :=
  block [ld "mm_c" yA (yI j), acc j ::= v (acc j) + v X * v "mm_c"]

/-- One step of the inner loop of a product: `X := xA[xI]`, then `acc j += X * yA[yI j]` for
every `j < 8`. -/
def accBody (X : Var) (xA : Arr) (xI : Exp) (yA : Arr) (yI : Nat → Exp) : Stmt :=
  block ([ld X xA xI] ++ (List.range 8).map (accStep X yA yI))

theorem run_accSteps (X : Var) (yA : Arr) (yI : Nat → Exp) (hX : X = "mm_a" ∨ X = "mm_b")
    (hy : ∀ j < 8, ∀ x ∈ (yI j).vars, x = "i0" ∨ x = "i1") (τ : State) : ∀ m ≤ 8,
    (∀ j < m, (run (block ((List.range m).map (accStep X yA yI))) τ).get (acc j) =
      τ.get (acc j) + τ.get X * τ.cell yA (eval τ (yI j)).toNat) ∧
    (∀ y, y ≠ "mm_c" → (∀ j < m, y ≠ acc j) →
      (run (block ((List.range m).map (accStep X yA yI))) τ).get y = τ.get y) ∧
    (∀ a, (run (block ((List.range m).map (accStep X yA yI))) τ).arr a = τ.arr a) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨fun j hj => absurd hj (by omega), fun _ _ _ => rfl, fun _ => rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨I1, I2, I3⟩ := ih (by omega)
    rw [run_block_map_succ]
    generalize run (block ((List.range m).map (accStep X yA yI))) τ = ρ at I1 I2 I3
    have hXc : X ≠ "mm_c" := by rcases hX with h | h <;> rw [h] <;> decide
    have hXa : ∀ j < 8, X ≠ acc j := fun j hj => by
      have := acc_ne j hj; rcases hX with h | h <;> rw [h] <;> exact fun e => by
        first | exact this.1 e.symm | exact this.2.1 e.symm
    have ev : eval ρ (yI m) = eval τ (yI m) := by
      apply eval_congr; intro x hx
      rcases hy m (by omega) x hx with h | h <;> subst h <;>
        refine I2 _ (by decide) (fun j hj => ?_) <;> have := acc_ne j (by omega)
      · exact fun e => this.2.2.2.2.2.1 e.symm
      · exact fun e => this.2.2.2.2.2.2 e.symm
    have hc : run (ld "mm_c" yA (yI m)) ρ = ρ.set "mm_c" (τ.cell yA (eval τ (yI m)).toNat) := by
      show State.set _ _ (State.load _ _ _) = _
      rw [State.load_eq_cell, ev]; unfold State.cell; rw [I3]
    unfold accStep
    rw [run_block_cons, run_block_cons, run_block_nil, hc]
    have ham : ∀ j < m, acc m ≠ acc j := fun j hj e => by
      have := acc_inj m (by omega) j (by omega) e; omega
    have hval : eval (ρ.set "mm_c" (τ.cell yA (eval τ (yI m)).toNat))
        (v (acc m) + v X * v "mm_c") =
        τ.get (acc m) + τ.get X * τ.cell yA (eval τ (yI m)).toNat := by
      rw [eval_add, eval_mul, eval_var, eval_var, eval_var, State.get_set_self,
        State.get_set_ne _ _ _ _ (fun e => (acc_ne m (by omega)).2.2.1 e.symm),
        State.get_set_ne _ _ _ _ (fun e => hXc e.symm),
        I2 _ (acc_ne m (by omega)).2.2.1 ham, I2 X hXc (fun j hj => hXa j (by omega))]
    show (∀ j < m + 1, State.get (State.set _ _ (eval _ _)) _ = _) ∧
      (∀ y, y ≠ "mm_c" → (∀ j < m + 1, y ≠ acc j) → State.get (State.set _ _ (eval _ _)) y = _) ∧ _
    rw [hval]
    refine ⟨fun j hj => ?_, fun y hy1 hy2 => ?_, fun a => I3 a⟩
    · by_cases hjm : j = m
      · subst hjm; rw [State.get_set_self]
      · rw [State.get_set_ne _ _ _ _ (fun e => hjm (acc_inj m (by omega) j (by omega) e).symm),
          State.get_set_ne _ _ _ _ (fun e => (acc_ne j (by omega)).2.2.1 e.symm), I1 j (by omega)]
    · rw [State.get_set_ne _ _ _ _ (fun e => hy2 m (by omega) e.symm),
        State.get_set_ne _ _ _ _ (fun e => hy1 e.symm), I2 y hy1 (fun j hj => hy2 j (by omega))]

theorem run_accBody (X : Var) (xA : Arr) (xI : Exp) (yA : Arr) (yI : Nat → Exp)
    (hX : X = "mm_a" ∨ X = "mm_b") (hy : ∀ j < 8, ∀ x ∈ (yI j).vars, x = "i0" ∨ x = "i1")
    (τ : State) :
    (∀ j < 8, (run (accBody X xA xI yA yI) τ).get (acc j) =
      τ.get (acc j) + τ.cell xA (eval τ xI).toNat * τ.cell yA (eval τ (yI j)).toNat) ∧
    (∀ y, y ≠ X → y ≠ "mm_c" → (∀ j < 8, y ≠ acc j) → (run (accBody X xA xI yA yI) τ).get y = τ.get y) ∧
    (∀ a, (run (accBody X xA xI yA yI) τ).arr a = τ.arr a) := by
  unfold accBody
  rw [List.singleton_append, run_block_cons]
  have h1 : run (ld X xA xI) τ = τ.set X (τ.cell xA (eval τ xI).toNat) := by
    show State.set _ _ (State.load _ _ _) = _
    rw [State.load_eq_cell]
  rw [h1]
  obtain ⟨A1, A2, A3⟩ := run_accSteps X yA yI hX hy (τ.set X (τ.cell xA (eval τ xI).toNat)) 8 (Nat.le_refl _)
  have hXa : ∀ j < 8, acc j ≠ X := fun j hj => by
    have := acc_ne j hj; rcases hX with h | h <;> rw [h]
    · exact this.1
    · exact this.2.1
  have ev : ∀ j < 8, eval (τ.set X (τ.cell xA (eval τ xI).toNat)) (yI j) = eval τ (yI j) := by
    intro j hj
    apply eval_set_of_not_mem
    intro hm
    rcases hy j hj X hm with h | h <;> rcases hX with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  refine ⟨fun j hj => ?_, fun y hy1 hy2 hy3 => ?_, fun a => by rw [A3]; rfl⟩
  · rw [A1 j hj, State.get_set_self, State.get_set_ne _ _ _ _ (fun e => hXa j hj e.symm), ev j hj]
    rfl
  · rw [A2 y hy2 hy3, State.get_set_ne _ _ _ _ (fun e => hy1 e.symm)]

/-- The inner loop of a product: after it, `acc j` has grown by
`Σ_{t < n} xA[fx t] · yA[fy j t]`, in 64-bit words. -/
theorem run_accLoop (X : Var) (xA : Arr) (xI : Exp) (yA : Arr) (yI : Nat → Exp)
    (hX : X = "mm_a" ∨ X = "mm_b") (hy : ∀ j < 8, ∀ x ∈ (yI j).vars, x = "i0" ∨ x = "i1")
    (n : Nat) (hn : n < 2 ^ 64) (σ : State) (fx : Nat → Nat) (fy : Nat → Nat → Nat)
    (hfx : ∀ τ : State, ∀ t < n, τ.get "i0" = σ.get "i0" → τ.get "i1" = t.toUInt64 →
      (eval τ xI).toNat = fx t)
    (hfy : ∀ j < 8, ∀ τ : State, ∀ t < n, τ.get "i0" = σ.get "i0" → τ.get "i1" = t.toUInt64 →
      (eval τ (yI j)).toNat = fy j t) :
    (∀ j < 8, (run (forR "i1" 0 (cN n) (accBody X xA xI yA yI)) σ).get (acc j) =
      σ.get (acc j) + usum (fun t => σ.cell xA (fx t) * σ.cell yA (fy j t)) n) ∧
    (∀ y, y ≠ X → y ≠ "mm_c" → y ≠ "i1" → (∀ j < 8, y ≠ acc j) →
      (run (forR "i1" 0 (cN n) (accBody X xA xI yA yI)) σ).get y = σ.get y) ∧
    (∀ a, (run (forR "i1" 0 (cN n) (accBody X xA xI yA yI)) σ).arr a = σ.arr a) := by
  have hX0 : X ≠ "i0" := by rcases hX with h | h <;> rw [h] <;> decide
  refine PolyProof.run_forR "i1" (cN n) _ σ n hn rfl
    (fun m τ => (∀ j < 8, τ.get (acc j) = σ.get (acc j) +
        usum (fun t => σ.cell xA (fx t) * σ.cell yA (fy j t)) m) ∧
      (∀ y, y ≠ X → y ≠ "mm_c" → y ≠ "i1" → (∀ j < 8, y ≠ acc j) → τ.get y = σ.get y) ∧
      (∀ a, τ.arr a = σ.arr a))
    ⟨fun j _ => by rw [show usum _ 0 = 0 from rfl, UInt64.add_zero], fun _ _ _ _ _ => rfl,
      fun _ => rfl⟩ ?_
  intro m hm τ ⟨I1, I2, I3⟩
  obtain ⟨B1, B2, B3⟩ := run_accBody X xA xI yA yI hX hy (τ.set "i1" m.toUInt64)
  have hi0 : (τ.set "i1" m.toUInt64).get "i0" = σ.get "i0" := by
    rw [State.get_set_ne _ _ _ _ (by decide)]
    exact I2 "i0" (fun e => hX0 e.symm) (by decide) (by decide)
      (fun j hj e => (acc_ne j hj).2.2.2.2.2.1 e.symm)
  have hi1 : (τ.set "i1" m.toUInt64).get "i1" = m.toUInt64 := State.get_set_self _ _ _
  have hcell : ∀ a k, (τ.set "i1" m.toUInt64).cell a k = σ.cell a k := fun a k => by
    unfold State.cell; rw [show (τ.set "i1" m.toUInt64).arr a = τ.arr a from rfl, I3]
  refine ⟨fun j hj => ?_, fun y hy1 hy2 hy3 hy4 => ?_, fun a => by rw [B3]; exact I3 a⟩
  · rw [B1 j hj, hfx _ m hm hi0 hi1, hfy j hj _ m hm hi0 hi1, hcell, hcell,
      State.get_set_ne _ _ _ _ (fun e => (acc_ne j hj).2.2.2.2.2.2 e.symm), I1 j hj, usum_succ,
      UInt64.add_assoc]
  · rw [B2 y hy1 hy2 hy4, State.get_set_ne _ _ _ _ (fun e => hy3 e.symm), I2 y hy1 hy2 hy3 hy4]

/-! ## One row of `A` (Section 6.7.2) -/

theorem genRow_shake (p : Params) (hprg : p.prg = .shake) (i : Exp) :
    genRow p i = block [
      st "ga_in" 0 (i &&& 0xFF),
      st "ga_in" 1 (i >>> 8),
      KemImpl.Keccak.shake128 "h_" "ga_in" 0 18 "ga_out" 0 (2 * p.n),
      forR "i1" 0 (cN p.n) (block [
        ld "g_lo" "ga_out" (v "i1" <<< 1),
        ld "g_hi" "ga_out" ((v "i1" <<< 1) + 1),
        st "Arow" (v "i1") ((v "g_lo" ||| (v "g_hi" <<< 8)) &&& cN (p.q - 1))])] := by
  unfold genRow; rw [hprg]

/-- The row loop of `Gen`: `Arow[k] = (out[2k] + 256 out[2k+1]) mod q`. -/
theorem run_rowLoop (p : Params) (hD : p.D = 15 ∨ p.D = 16) (hn : p.n < 2 ^ 16) (σ : State)
    (hb : IsBytes σ "ga_out" 0 (2 * p.n)) :
    (∀ k < p.n, ((run (forR "i1" 0 (cN p.n) (block [
        ld "g_lo" "ga_out" (v "i1" <<< 1),
        ld "g_hi" "ga_out" ((v "i1" <<< 1) + 1),
        st "Arow" (v "i1") ((v "g_lo" ||| (v "g_hi" <<< 8)) &&& cN (p.q - 1))])) σ).cell "Arow" k).toNat =
      ((σ.cell "ga_out" (2 * k)).toNat + 256 * (σ.cell "ga_out" (2 * k + 1)).toNat) % p.q) ∧
    (∀ a, a ≠ "Arow" → (run (forR "i1" 0 (cN p.n) (block [
        ld "g_lo" "ga_out" (v "i1" <<< 1),
        ld "g_hi" "ga_out" ((v "i1" <<< 1) + 1),
        st "Arow" (v "i1") ((v "g_lo" ||| (v "g_hi" <<< 8)) &&& cN (p.q - 1))])) σ).arr a = σ.arr a) := by
  refine PolyProof.run_forR "i1" (cN p.n) _ σ p.n (by omega) rfl
    (fun m τ => (∀ k < m, (τ.cell "Arow" k).toNat =
        ((σ.cell "ga_out" (2 * k)).toNat + 256 * (σ.cell "ga_out" (2 * k + 1)).toNat) % p.q) ∧
      (∀ a, a ≠ "Arow" → τ.arr a = σ.arr a))
    ⟨fun k hk => by omega, fun _ _ => rfl⟩ ?_
  intro m hm τ ⟨I1, I2⟩
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  have hsrc : ∀ j, τ.cell "ga_out" j = σ.cell "ga_out" j := fun j => by
    unfold State.cell; rw [I2 "ga_out" (by decide)]
  have hlo : (σ.cell "ga_out" (2 * m)).toNat < 256 := by
    have := hb (2 * m) (by omega); rwa [Nat.zero_add] at this
  have hhi : (σ.cell "ga_out" (2 * m + 1)).toNat < 256 := by
    have := hb (2 * m + 1) (by omega); rwa [Nat.zero_add] at this
  have e0 : ((m.toUInt64 <<< (1 : UInt64))).toNat = 2 * m := by
    rw [shl1, w_mul', w_toNat' _ (by omega), Nat.mul_comm]
  generalize hρ1 : run (ld "g_lo" "ga_out" (v "i1" <<< 1)) (τ.set "i1" m.toUInt64) = ρ1
  have r1 : ρ1 = (τ.set "i1" m.toUInt64).set "g_lo" (σ.cell "ga_out" (2 * m)) := by
    rw [← hρ1]; show State.set _ _ (State.load _ _ _) = _
    rw [State.load_eq_cell, eval_shl, eval_var, State.get_set_self, Exp.ofNat_def, eval_const, e0,
      cell_set, hsrc]
  subst r1
  generalize hρ2 : run (ld "g_hi" "ga_out" ((v "i1" <<< 1) + 1)) _ = ρ2
  have r2 : ρ2 = ((τ.set "i1" m.toUInt64).set "g_lo" (σ.cell "ga_out" (2 * m))).set "g_hi"
      (σ.cell "ga_out" (2 * m + 1)) := by
    rw [← hρ2]; show State.set _ _ (State.load _ _ _) = _
    rw [State.load_eq_cell, eval_add, eval_shl, eval_var, State.get_set_ne _ _ _ _ (by decide),
      State.get_set_self, Exp.ofNat_def, eval_const]
    rw [show ((m.toUInt64 <<< (1 : UInt64)) + (1 : UInt64)).toNat = 2 * m + 1 by
      rw [UInt64.toNat_add, e0]; simp; omega, cell_set, cell_set, hsrc]
  subst r2
  generalize hρ : ((τ.set "i1" m.toUInt64).set "g_lo" (σ.cell "ga_out" (2 * m))).set "g_hi"
      (σ.cell "ga_out" (2 * m + 1)) = ρ
  have ev1 : eval ρ (v "i1") = m.toUInt64 := by
    rw [← hρ, eval_var, State.get_set_ne _ _ _ _ (by decide), State.get_set_ne _ _ _ _ (by decide),
      State.get_set_self]
  have ev2 : (eval ρ ((v "g_lo" ||| (v "g_hi" <<< 8)) &&& cN (p.q - 1))).toNat =
      ((σ.cell "ga_out" (2 * m)).toNat + 256 * (σ.cell "ga_out" (2 * m + 1)).toNat) % p.q := by
    rw [eval_and, eval_cN, mask_toNat p hD, eval_or, eval_shl, eval_var, eval_var, ← hρ,
      State.get_set_self, State.get_set_ne _ _ _ _ (by decide), State.get_set_self, Exp.ofNat_def,
      eval_const, shl8, UInt64.toNat_or, UInt64.toNat_mul, w_toNat' 256 (by decide),
      Nat.mod_eq_of_lt (show (σ.cell "ga_out" (2 * m + 1)).toNat * 256 < 2 ^ 64 by omega),
      or_shift8 _ _ hlo]
  have hρa : ∀ a, ρ.arr a = τ.arr a := fun a => by rw [← hρ]; rfl
  show (∀ k < m + 1, ((ρ.store "Arow" (eval ρ _) (eval ρ _)).cell "Arow" k).toNat = _) ∧
    (∀ a, a ≠ "Arow" → (ρ.store "Arow" (eval ρ _) (eval ρ _)).arr a = _)
  rw [ev1]
  refine ⟨fun k hk => ?_, fun a ha => ?_⟩
  · rw [State.cell_store_self, w_toNat' _ (by omega)]
    by_cases hkm : k = m
    · subst hkm; simp only [↓reduceIte]; exact ev2
    · rw [ite_neg' hkm]; unfold State.cell; rw [hρa]; exact I1 k (by omega)
  · rw [State.arr_store, ite_neg' (fun h => ha h.symm), hρa]; exact I2 a ha

theorem toUInt8_eq_ofNat (x : Word) (n : Nat) (h : x.toNat % 256 = n % 256) :
    x.toUInt8 = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt8.toNat_ofNat']; exact h

theorem names_ga : KSpongeNames "h_" "ga_in" "ga_out" := by names_ok

/-- Row `i` of `A` from `seedA` in `ga_in[2..18)`. -/
theorem run_genRow (p : Params) (hprg : p.prg = .shake) (hD : p.D = 15 ∨ p.D = 16)
    (hn : p.n < 2 ^ 15) (σ : State) (i : Nat) (hi : i < p.n) (h0 : σ.get "i0" = i.toUInt64)
    (hseed : IsBytes σ "ga_in" 2 16) :
    (∀ k < p.n, ((run (genRow p (v "i0")) σ).cell "Arow" k).toNat =
      (KemSpec.Frodo.genSHAKE p (bytesOf σ "ga_in" 2 16))[i * p.n + k]!) ∧
    (∀ k, 2 ≤ k → (run (genRow p (v "i0")) σ).cell "ga_in" k = σ.cell "ga_in" k) ∧
    (∀ a, a ≠ "Arow" → a ≠ "ga_in" → a ≠ "ga_out" → a ≠ "h_S" → a ≠ "h_f_RC" →
      (run (genRow p (v "i0")) σ).arr a = σ.arr a) := by
  rw [genRow_shake p hprg, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_nil]
  generalize hσ2 : run (st "ga_in" 1 (v "i0" >>> 8)) (run (st "ga_in" 0 (v "i0" &&& 0xFF)) σ) = σ2
  have r1 : run (st "ga_in" 0 (v "i0" &&& 0xFF)) σ = σ.store "ga_in" 0 (i.toUInt64 &&& 255) := by
    show State.store σ "ga_in" (eval σ 0) (eval σ (v "i0" &&& 0xFF)) = _
    rw [eval_and, eval_var, h0, Exp.ofNat_def, Exp.ofNat_def, eval_const, eval_const]
  rw [r1] at hσ2
  have r2 : σ2 = (σ.store "ga_in" 0 (i.toUInt64 &&& 255)).store "ga_in" 1 (i.toUInt64 >>> 8) := by
    rw [← hσ2]
    show State.store (σ.store "ga_in" 0 (i.toUInt64 &&& 255)) "ga_in" (eval _ 1) (eval _ (v "i0" >>> 8)) = _
    rw [eval_shr, eval_var, State.get_store, h0, Exp.ofNat_def, Exp.ofNat_def, eval_const, eval_const]
  have c20 : σ2.cell "ga_in" 0 = i.toUInt64 &&& 255 := by
    rw [r2, State.cell_store_self, State.cell_store_self]; rfl
  have c21 : σ2.cell "ga_in" 1 = i.toUInt64 >>> 8 := by
    rw [r2, State.cell_store_self]; rfl
  have c2 : ∀ k, 2 ≤ k → σ2.cell "ga_in" k = σ.cell "ga_in" k := by
    intro k hk
    rw [r2, State.cell_store_self, State.cell_store_self, ite_neg' (by simp; omega),
      ite_neg' (by simp; omega)]
  have a2 : ∀ a, a ≠ "ga_in" → σ2.arr a = σ.arr a := fun a ha => by
    rw [← hσ2]
    show (State.store (State.store σ _ _ _) _ _ _).arr _ = _
    rw [State.arr_store, ite_neg' (fun h => ha h.symm), State.arr_store, ite_neg' (fun h => ha h.symm)]
  have hlo : (i.toUInt64 &&& 255).toNat = i % 256 := by
    rw [UInt64.toNat_and, w_toNat' i (by omega), show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hhi : (i.toUInt64 >>> 8).toNat = i / 256 := by
    rw [UInt64.toNat_shiftRight, w_toNat' i (by omega)]
    show i >>> (8 % 64) = i / 256
    rw [Nat.shiftRight_eq_div_pow]
  have hin : bytesOf σ2 "ga_in" 0 18 =
      ⟨#[UInt8.ofNat (i % 256), UInt8.ofNat (i / 256)]⟩ ++ bytesOf σ "ga_in" 2 16 := by
    rw [show (18 : Nat) = 2 + 16 from rfl, bytesOf_append]
    congr 1
    · apply bytes_eq _ _ 2 (size_bytesOf _ _ _ _) rfl
      intro k hk
      rw [bytesOf_get _ _ _ _ _ hk]
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [Nat.zero_add, c20, toUInt8_eq_ofNat _ _ (by rw [hlo])]; rfl
      · rw [Nat.zero_add, c21, toUInt8_eq_ofNat _ _ (by rw [hhi])]; rfl
    · apply bytesOf_congr'
      intro k hk
      rw [c2 _ (by omega)]
  have hbytes : IsBytes σ2 "ga_in" 0 18 := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | h
    · rw [c20, hlo]; omega
    · rw [c21, hhi]; omega
    · rw [c2 _ (by omega)]
      have := hseed (k - 2) (by omega); rwa [show 2 + (k - 2) = 0 + k by omega] at this
  have hob : "h_" ++ "ob" ∉ (KemImpl.Keccak.keccakF ("h_" ++ "f_") ("h_" ++ "S")).wv := by
    decide +kernel
  obtain ⟨s1, s2, s3, s4⟩ := run_kSponge "h_" 168 0x1F "ga_in" 0 18 "ga_out" 0 (2 * p.n) σ2 names_ga
    hob (by decide) (by decide) (by decide) (by decide) (by omega) hbytes
  rw [show KemImpl.Keccak.shake128 "h_" "ga_in" 0 18 "ga_out" 0 (2 * p.n) =
    KemImpl.Keccak.sponge "h_" 168 0x1F "ga_in" (KemImpl.MLKEM.cst 0) 18 "ga_out"
      (KemImpl.MLKEM.cst 0) (2 * p.n) from rfl]
  generalize hσ3 : run (KemImpl.Keccak.sponge "h_" 168 0x1F "ga_in" (KemImpl.MLKEM.cst 0) 18
    "ga_out" (KemImpl.MLKEM.cst 0) (2 * p.n)) σ2 = σ3 at s1 s2 s3 s4
  obtain ⟨l1, l2⟩ := run_rowLoop p hD (by omega) σ3 s2
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun a h1 h2 h3 h4 h5 => ?_⟩
  · rw [l1 k hk, genSHAKE_get p _ i k hi hk, ← hin]
    rw [show KemSpec.Keccak.shake128 (bytesOf σ2 "ga_in" 0 18) (2 * p.n) = bytesOf σ3 "ga_out" 0 (2 * p.n)
      from s1.symm]
    rw [cell_byte_toNat _ _ _ _ _ s2 (by omega), cell_byte_toNat _ _ _ _ _ s2 (by omega),
      Nat.zero_add, Nat.zero_add]
  · rw [cell_of_arr (l2 "ga_in" (by decide)), cell_of_arr (s4 "ga_in" (by decide) (by decide) (by decide)),
      c2 _ hk]
  · rw [l2 a h1, s4 a h4 h3 h5, a2 a h2]

theorem wv_genRow (p : Params) (hprg : p.prg = .shake) (y : Var) (hy : y ∈ (genRow p (v "i0")).wv) :
    y ∈ KemImpl.Correct.KSponge.spongeVars "h_" ∨ y = "i1" ∨ y = "g_lo" ∨ y = "g_hi" := by
  rw [genRow_shake p hprg] at hy
  simp only [Stmt.wv_block, List.flatMap_cons, List.flatMap_nil, List.mem_append, st, ld, forR,
    Stmt.wv, List.not_mem_nil, or_false, false_or, List.mem_cons, List.append_nil] at hy
  rcases hy with h | h | h | h
  · exact Or.inl (KemImpl.Correct.KSponge.mem_wv_sponge _ _ _ _ _ _ _ _ _ y h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem i0_not_genRow (p : Params) (hprg : p.prg = .shake) : "i0" ∉ (genRow p (v "i0")).wv := by
  intro h
  rcases wv_genRow p hprg _ h with h | h | h | h
  · revert h; decide +kernel
  all_goals exact absurd h (by decide)

/-! ## Eight results per row -/

/-- Eight blocks, block `j` storing `V j` at `O[8 i + j]` and writing only the variables `W`
and the array `O`, run in order. -/
theorem run_outs (O : Arr) (S : Nat → Stmt) (W : List Var) (i : Nat) (V : Nat → Word)
    (σ : State) (hwv : ∀ j < 8, ∀ y ∈ (S j).wv, y ∈ W) (hwa : ∀ j < 8, ∀ a ∈ (S j).wa, a = O)
    (hS : ∀ j < 8, ∀ τ : State, (∀ y, y ∉ W → τ.get y = σ.get y) →
      (∀ a, a ≠ O → τ.arr a = σ.arr a) →
      (run (S j) τ).cell O (8 * i + j) = V j ∧
      ∀ k, k ≠ 8 * i + j → (run (S j) τ).cell O k = τ.cell O k) :
    (∀ j < 8, (run (block ((List.range 8).map S)) σ).cell O (8 * i + j) = V j) ∧
    (∀ k, (k < 8 * i ∨ 8 * i + 8 ≤ k) → (run (block ((List.range 8).map S)) σ).cell O k = σ.cell O k) ∧
    (∀ a, a ≠ O → (run (block ((List.range 8).map S)) σ).arr a = σ.arr a) ∧
    (∀ y, y ∉ W → (run (block ((List.range 8).map S)) σ).get y = σ.get y) := by
  suffices h : ∀ m ≤ 8,
      (∀ j < m, (run (block ((List.range m).map S)) σ).cell O (8 * i + j) = V j) ∧
      (∀ k, (k < 8 * i ∨ 8 * i + m ≤ k) → (run (block ((List.range m).map S)) σ).cell O k = σ.cell O k) ∧
      (∀ a, a ≠ O → (run (block ((List.range m).map S)) σ).arr a = σ.arr a) ∧
      (∀ y, y ∉ W → (run (block ((List.range m).map S)) σ).get y = σ.get y) from h 8 (Nat.le_refl _)
  intro m
  induction m with
  | zero => intro _; exact ⟨fun j hj => absurd hj (by omega), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨I1, I2, I3, I4⟩ := ih (by omega)
    rw [run_block_map_succ]
    generalize run (block ((List.range m).map S)) σ = τ at I1 I2 I3 I4
    obtain ⟨h1, h2⟩ := hS m (by omega) τ I4 I3
    refine ⟨fun j hj => ?_, fun k hk => ?_, fun a ha => ?_, fun y hy => ?_⟩
    · by_cases hjm : j = m
      · subst hjm; exact h1
      · rw [h2 _ (by omega), I1 j (by omega)]
    · rw [h2 _ (by omega), I2 k (by omega)]
    · rw [run_arr_of_not_mem _ _ (fun h => ha (hwa m (by omega) a h)), I3 a ha]
    · rw [run_get_of_not_mem _ _ (fun h => hy (hwv m (by omega) y h)), I4 y hy]

/-- `(a + b) mod q` from residues. -/
theorem add_mod_eq (q a b a' b' : Nat) (ha : a % q = a' % q) (hb : b % q = b' % q) :
    (a + b) % q = (a' + b') % q := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

theorem toNat_acc (p : Params) (hD : p.D = 15 ∨ p.D = 16) (x y : Nat → Word) (n : Nat)
    (X Y : Nat → Nat) (hx : ∀ t < n, (x t).toNat = X t) (hy : ∀ t < n, (y t).toNat % p.q = Y t % p.q) :
    (0 + usum (fun t => x t * y t) n).toNat % p.q = nsum (fun t => X t * Y t) n % p.q := by
  rw [UInt64.zero_add, toNat_usum_mod _ (q_dvd p hD)]
  apply nsum_mod
  intro t ht
  rw [hx t ht, Nat.mul_mod, hy t ht, ← Nat.mul_mod]

/-! ## `B = A S + E` in key generation -/

def kgOut (p : Params) (j : Nat) : Stmt := block [
  ld "mm_e" "E" ((v "i0" <<< 3) + cN j),
  st "Bm" ((v "i0" <<< 3) + cN j) ((v (acc j) + v "mm_e") &&& cN (p.q - 1))]

def kgBody (p : Params) : Stmt := block (
  [genRow p (v "i0")] ++ (List.range 8).map (fun j => acc j ::= 0) ++
  [forR "i1" 0 (cN p.n) (accBody "mm_a" "Arow" (v "i1") "ST" (fun j => cN (j * p.n) + v "i1"))] ++
  (List.range 8).map (kgOut p))

theorem i0_ne_acc : ∀ j < 8, "i0" ≠ acc j := fun j hj e => (acc_ne j hj).2.2.2.2.2.1 e.symm

theorem eval_i1 (τ : State) (t : Nat) (ht : t < 2 ^ 64) (h : τ.get "i1" = t.toUInt64) :
    (eval τ (v "i1")).toNat = t := by
  rw [eval_var, h, w_toNat' _ ht]

theorem eval_lin1 (τ : State) (o t : Nat) (ht : o + t < 2 ^ 64) (h : τ.get "i1" = t.toUInt64) :
    (eval τ (cN o + v "i1")).toNat = o + t := by
  rw [eval_add, eval_cN, eval_var, h, w_add', w_toNat' _ ht]

theorem vars_lin1 (o : Nat) : ∀ x ∈ (cN o + v "i1").vars, x = "i0" ∨ x = "i1" := by
  intro x hx; simp [Exp.vars, cN] at hx; exact Or.inr hx

/-- One row of `B = A S + E`. -/
theorem run_kgBody (p : Params) (hprg : p.prg = .shake) (hD : p.D = 15 ∨ p.D = 16)
    (hn : p.n < 2 ^ 15) (σ τ : State) (m : Nat) (hm : m < p.n)
    (hseed : ∀ k, 2 ≤ k → τ.cell "ga_in" k = σ.cell "ga_in" k)
    (hs : IsBytes σ "ga_in" 2 16)
    (harr : ∀ a, a ∉ ["Bm", "Arow", "ga_in", "ga_out", "h_S", "h_f_RC"] → τ.arr a = σ.arr a) :
    (∀ j < 8, ((run (kgBody p) (τ.set "i0" m.toUInt64)).cell "Bm" (8 * m + j)).toNat =
      (nsum (fun k => (KemSpec.Frodo.genSHAKE p (bytesOf σ "ga_in" 2 16))[m * p.n + k]! *
        (σ.cell "ST" (j * p.n + k)).toNat) p.n + (σ.cell "E" (8 * m + j)).toNat) % p.q) ∧
    (∀ k, (k < 8 * m ∨ 8 * m + 8 ≤ k) →
      (run (kgBody p) (τ.set "i0" m.toUInt64)).cell "Bm" k = τ.cell "Bm" k) ∧
    (∀ k, 2 ≤ k → (run (kgBody p) (τ.set "i0" m.toUInt64)).cell "ga_in" k = σ.cell "ga_in" k) ∧
    (∀ a, a ∉ ["Bm", "Arow", "ga_in", "ga_out", "h_S", "h_f_RC"] →
      (run (kgBody p) (τ.set "i0" m.toUInt64)).arr a = σ.arr a) := by
  unfold kgBody
  rw [run_block_append, run_block_append, run_block_append]
  -- the row of A
  have hseed' : IsBytes (τ.set "i0" m.toUInt64) "ga_in" 2 16 := fun k hk => by
    rw [cell_set, hseed _ (by omega)]; exact hs k hk
  have hsd : bytesOf (τ.set "i0" m.toUInt64) "ga_in" 2 16 = bytesOf σ "ga_in" 2 16 :=
    bytesOf_congr' (fun k _ => by rw [cell_set, hseed _ (by omega)])
  obtain ⟨g1, g2, g3⟩ := run_genRow p hprg hD hn (τ.set "i0" m.toUInt64) m hm
    (State.get_set_self _ _ _) hseed'
  rw [hsd] at g1
  have g4 : (run (genRow p (v "i0")) (τ.set "i0" m.toUInt64)).get "i0" = m.toUInt64 := by
    rw [run_get_of_not_mem _ _ (i0_not_genRow p hprg), State.get_set_self]
  rw [show block [genRow p (v "i0")] = genRow p (v "i0") from rfl]
  generalize run (genRow p (v "i0")) (τ.set "i0" m.toUInt64) = ρ1 at g1 g2 g3 g4 ⊢
  -- the accumulators
  rw [show block ((List.range 8).map (fun j => acc j ::= 0)) = assigns acc (fun _ => 0) 8 from rfl]
  obtain ⟨z1, z2, z3⟩ := run_assigns acc (fun _ => 0) 8 (by decide +kernel) ρ1
  generalize run (assigns acc (fun _ => 0) 8) ρ1 = ρ2 at z1 z2 z3 ⊢
  have z4 : ρ2.get "i0" = m.toUInt64 := by rw [z2 _ (fun j hj => (i0_ne_acc j hj).symm), g4]
  -- the products
  have hjn : ∀ j < 8, j * p.n < 2 ^ 18 := fun j hj => by
    have := Nat.mul_le_mul_right p.n (show j ≤ 8 by omega); omega
  obtain ⟨l1, l2, l3⟩ := run_accLoop "mm_a" "Arow" (v "i1") "ST" (fun j => cN (j * p.n) + v "i1")
    (Or.inl rfl) (fun j _ => vars_lin1 _) p.n (by omega) ρ2 (fun t => t) (fun j t => j * p.n + t)
    (fun τ t ht _ h => eval_i1 τ t (by omega) h)
    (fun j hj τ t ht _ h => eval_lin1 τ _ t (by have := hjn j hj; omega) h)
  rw [show block [forR "i1" 0 (cN p.n) (accBody "mm_a" "Arow" (v "i1") "ST"
    (fun j => cN (j * p.n) + v "i1"))] = forR "i1" 0 (cN p.n) (accBody "mm_a" "Arow" (v "i1") "ST"
    (fun j => cN (j * p.n) + v "i1")) from rfl]
  generalize run (forR "i1" 0 (cN p.n) (accBody "mm_a" "Arow" (v "i1") "ST"
    (fun j => cN (j * p.n) + v "i1"))) ρ2 = ρ3 at l1 l2 l3 ⊢
  have l4 : ρ3.get "i0" = m.toUInt64 := by
    rw [l2 "i0" (by decide) (by decide) (by decide) i0_ne_acc, z4]
  -- the stores
  have hwv : ∀ j < 8, ∀ y ∈ (kgOut p j).wv, y ∈ ["mm_e"] := by
    intro j _ y hy; simpa [kgOut, Stmt.wv, Stmt.wv_block, ld, st] using hy
  have hwa : ∀ j < 8, ∀ a ∈ (kgOut p j).wa, a = "Bm" := by
    intro j _ a ha; simpa [kgOut, Stmt.wa, Stmt.wa_block, ld, st] using ha
  obtain ⟨o1, o2, o3, o4⟩ := run_outs "Bm" (kgOut p) ["mm_e"] m
    (fun j => (ρ3.get (acc j) + ρ3.cell "E" (8 * m + j)) &&& (p.q - 1).toUInt64) ρ3 hwv hwa (by
      intro j hj τ hv ha
      have hi0 : τ.get "i0" = m.toUInt64 := by rw [hv "i0" (by decide), l4]
      have ei : ∀ ρ : State, ρ.get "i0" = m.toUInt64 → eval ρ ((v "i0" <<< 3) + cN j) =
          (8 * m + j).toUInt64 := fun ρ h => by rw [ev_shl3 ρ "i0" m j h, Nat.mul_comm]
      have hE : τ.cell "E" (8 * m + j) = ρ3.cell "E" (8 * m + j) := by
        unfold State.cell; rw [ha "E" (by decide)]
      unfold kgOut
      rw [run_block_cons, run_block_cons, run_block_nil]
      have hld : run (ld "mm_e" "E" ((v "i0" <<< 3) + cN j)) τ =
          τ.set "mm_e" (ρ3.cell "E" (8 * m + j)) := by
        show State.set _ _ (State.load _ _ _) = _
        rw [State.load_eq_cell, ei τ hi0, w_toNat' _ (by omega), hE]
      rw [hld]
      show (State.store _ _ (eval _ _) (eval _ _)).cell _ _ = _ ∧
        ∀ k, k ≠ _ → (State.store _ _ (eval _ _) (eval _ _)).cell _ _ = _
      rw [ei (τ.set "mm_e" (ρ3.cell "E" (8 * m + j))) (by rw [State.get_set_ne _ _ _ _ (by decide), hi0])]
      have hv' : eval (τ.set "mm_e" (ρ3.cell "E" (8 * m + j))) ((v (acc j) + v "mm_e") &&& cN (p.q - 1)) =
          (ρ3.get (acc j) + ρ3.cell "E" (8 * m + j)) &&& (p.q - 1).toUInt64 := by
        rw [eval_and, eval_add, eval_var, eval_var, eval_cN, State.get_set_self,
          State.get_set_ne _ _ _ _ (fun e => (acc_ne j hj).2.2.2.1 e.symm),
          hv (acc j) (by simp; exact (acc_ne j hj).2.2.2.1)]
      rw [hv']
      refine ⟨by rw [State.cell_store_self, w_toNat' _ (by omega)]; simp, fun k hk => ?_⟩
      rw [State.cell_store_self, w_toNat' _ (by omega), ite_neg' hk]; rfl)
  refine ⟨fun j hj => ?_, fun k hk => ?_, fun k hk => ?_, fun a ha => ?_⟩
  · rw [o1 j hj, mask_toNat p hD, toNat_add_mod _ (q_dvd p hD), l1 j hj, z1 j hj]
    have hST : ∀ k, ρ2.cell "ST" k = σ.cell "ST" k := fun k => by
      rw [cell_of_arr (z3 "ST"), cell_of_arr (g3 "ST" (by decide) (by decide) (by decide) (by decide)
        (by decide)), cell_set]; exact cell_of_arr (harr "ST" (by decide)) k
    have hE : ρ3.cell "E" (8 * m + j) = σ.cell "E" (8 * m + j) := by
      rw [cell_of_arr (l3 "E"), cell_of_arr (z3 "E"), cell_of_arr (g3 "E" (by decide) (by decide)
        (by decide) (by decide) (by decide)), cell_set]; exact cell_of_arr (harr "E" (by decide)) _
    rw [hE]
    apply add_mod_eq _ _ _ _ _ _ rfl
    exact toNat_acc p hD _ _ p.n _ _ (fun t ht => by rw [cell_of_arr (z3 "Arow")]; exact g1 t ht)
      (fun t _ => by rw [hST])
  · rw [o2 k hk, cell_of_arr (l3 "Bm"), cell_of_arr (z3 "Bm"),
      cell_of_arr (g3 "Bm" (by decide) (by decide) (by decide) (by decide) (by decide))]; rfl
  · rw [cell_of_arr (o3 "ga_in" (by decide)), cell_of_arr (l3 "ga_in"), cell_of_arr (z3 "ga_in"),
      g2 k hk, cell_set, hseed k hk]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
    rw [o3 a h1, l3, z3, g3 a h2 h3 h4 h5 h6]
    exact harr a (by simp [h1, h2, h3, h4, h5, h6])

/-- `B = A S + E` in key generation, before packing: entry `(i, j)` is
`(Σ_k A[i, k] S^T[j, k] + E[i, j]) mod q`. -/
theorem run_kgLoop (p : Params) (hprg : p.prg = .shake) (hD : p.D = 15 ∨ p.D = 16)
    (hn : p.n < 2 ^ 15) (σ : State) (hs : IsBytes σ "ga_in" 2 16) :
    (∀ i < p.n, ∀ j < 8, ((run (forR "i0" 0 (cN p.n) (kgBody p)) σ).cell "Bm" (8 * i + j)).toNat =
      (nsum (fun k => (KemSpec.Frodo.genSHAKE p (bytesOf σ "ga_in" 2 16))[i * p.n + k]! *
        (σ.cell "ST" (j * p.n + k)).toNat) p.n + (σ.cell "E" (8 * i + j)).toNat) % p.q) ∧
    (∀ a, a ∉ ["Bm", "Arow", "ga_in", "ga_out", "h_S", "h_f_RC"] →
      (run (forR "i0" 0 (cN p.n) (kgBody p)) σ).arr a = σ.arr a) := by
  have key := PolyProof.run_forR "i0" (cN p.n) (kgBody p) σ p.n (by omega) rfl
    (fun t τ => (∀ i < t, ∀ j < 8, (τ.cell "Bm" (8 * i + j)).toNat =
      (nsum (fun k => (KemSpec.Frodo.genSHAKE p (bytesOf σ "ga_in" 2 16))[i * p.n + k]! *
        (σ.cell "ST" (j * p.n + k)).toNat) p.n + (σ.cell "E" (8 * i + j)).toNat) % p.q) ∧
      (∀ k, 2 ≤ k → τ.cell "ga_in" k = σ.cell "ga_in" k) ∧
      (∀ a, a ∉ ["Bm", "Arow", "ga_in", "ga_out", "h_S", "h_f_RC"] → τ.arr a = σ.arr a))
    ⟨fun i hi => absurd hi (by omega), fun _ _ => rfl, fun _ _ => rfl⟩ (by
      intro m hm τ ⟨I1, I2, I3⟩
      obtain ⟨b1, b2, b3, b4⟩ := run_kgBody p hprg hD hn σ τ m hm I2 hs I3
      refine ⟨fun i hi j hj => ?_, b3, b4⟩
      by_cases him : i = m
      · subst him; exact b1 j hj
      · rw [b2 _ (Or.inl (by omega))]; exact I1 i (by omega) j hj)
  exact ⟨key.1, key.2.2⟩

/-! ## Products with `nHat` rows: `C' = S' B + ...` and `M = C - B' S` -/

/-- Clearing the accumulators, then the inner loop. -/
theorem run_accRow (X : Var) (xA : Arr) (xI : Exp) (yA : Arr) (yI : Nat → Exp)
    (hX : X = "mm_a" ∨ X = "mm_b") (hy : ∀ j < 8, ∀ x ∈ (yI j).vars, x = "i0" ∨ x = "i1")
    (n : Nat) (hn : n < 2 ^ 64) (τ : State) (m : Nat) (h0 : τ.get "i0" = m.toUInt64)
    (fx : Nat → Nat) (fy : Nat → Nat → Nat)
    (hfx : ∀ ρ : State, ∀ t < n, ρ.get "i0" = m.toUInt64 → ρ.get "i1" = t.toUInt64 →
      (eval ρ xI).toNat = fx t)
    (hfy : ∀ j < 8, ∀ ρ : State, ∀ t < n, ρ.get "i0" = m.toUInt64 → ρ.get "i1" = t.toUInt64 →
      (eval ρ (yI j)).toNat = fy j t) :
    (∀ j < 8, (run (block ((List.range 8).map (fun j => acc j ::= 0) ++
        [forR "i1" 0 (cN n) (accBody X xA xI yA yI)])) τ).get (acc j) =
      0 + usum (fun t => τ.cell xA (fx t) * τ.cell yA (fy j t)) n) ∧
    (run (block ((List.range 8).map (fun j => acc j ::= 0) ++
        [forR "i1" 0 (cN n) (accBody X xA xI yA yI)])) τ).get "i0" = m.toUInt64 ∧
    (∀ a, (run (block ((List.range 8).map (fun j => acc j ::= 0) ++
        [forR "i1" 0 (cN n) (accBody X xA xI yA yI)])) τ).arr a = τ.arr a) := by
  have hX0 : X ≠ "i0" := by rcases hX with h | h <;> rw [h] <;> decide
  rw [run_block_append]
  rw [show block ((List.range 8).map (fun j => acc j ::= 0)) = assigns acc (fun _ => 0) 8 from rfl]
  obtain ⟨z1, z2, z3⟩ := run_assigns acc (fun _ => 0) 8 (by decide +kernel) τ
  generalize run (assigns acc (fun _ => 0) 8) τ = ρ2 at z1 z2 z3 ⊢
  have z4 : ρ2.get "i0" = m.toUInt64 := by rw [z2 _ (fun j hj => (i0_ne_acc j hj).symm), h0]
  obtain ⟨l1, l2, l3⟩ := run_accLoop X xA xI yA yI hX hy n hn ρ2 fx fy
    (fun ρ t ht h h1 => hfx ρ t ht (by rw [h, z4]) h1)
    (fun j hj ρ t ht h h1 => hfy j hj ρ t ht (by rw [h, z4]) h1)
  rw [show block [forR "i1" 0 (cN n) (accBody X xA xI yA yI)] =
    forR "i1" 0 (cN n) (accBody X xA xI yA yI) from rfl]
  refine ⟨fun j hj => ?_, ?_, fun a => by rw [l3, z3]⟩
  · rw [l1 j hj, z1 j hj]; simp only [cell_of_arr (z3 xA), cell_of_arr (z3 yA)]; rfl
  · rw [l2 "i0" (fun e => hX0 e.symm) (by decide) (by decide) i0_ne_acc, z4]

theorem eval_rowcol (τ : State) (m n t : Nat) (h0 : τ.get "i0" = m.toUInt64)
    (h1 : τ.get "i1" = t.toUInt64) (hb : m * n + t < 2 ^ 64) :
    (eval τ (v "i0" * cN n + v "i1")).toNat = m * n + t := by
  rw [eval_add, eval_mul, eval_var, eval_var, eval_cN, h0, h1, w_mul', w_add', w_toNat' _ hb]

theorem vars_shl3 (j : Nat) : ∀ x ∈ ((v "i1" <<< 3) + cN j).vars, x = "i0" ∨ x = "i1" := by
  intro x hx; simp [Exp.vars, cN] at hx; exact Or.inr hx

def cpOut (p : Params) (j : Nat) : Stmt := block [
  ld "mm_e" "Epp" ((v "i0" <<< 3) + cN j),
  ld "mm_f" "Enc" ((v "i0" <<< 3) + cN j),
  st "Cpp" ((v "i0" <<< 3) + cN j) ((v (acc j) + v "mm_e" + v "mm_f") &&& cN (p.q - 1))]

def cpBody (p : Params) : Stmt := block (
  (List.range 8).map (fun j => acc j ::= 0) ++
  [forR "i1" 0 (cN p.n) (accBody "mm_b" "Sp" (v "i0" * cN p.n + v "i1") "Bpk"
    (fun j => (v "i1" <<< 3) + cN j))] ++
  (List.range 8).map (cpOut p))

/-- `C' = S' B + E'' + Encode(u)`, before the final reduction is read: entry `(i, j)` is
`(Σ_k S'[i, k] B[k, j] + E''[i, j] + Encode(u)[i, j]) mod q`. -/
theorem run_cpLoop (p : Params) (hD : p.D = 15 ∨ p.D = 16) (hn : p.n < 2 ^ 15) (σ : State) :
    (∀ i < 8, ∀ j < 8, ((run (forR "i0" 0 (cN 8) (cpBody p)) σ).cell "Cpp" (8 * i + j)).toNat =
      (nsum (fun k => (σ.cell "Sp" (i * p.n + k)).toNat * (σ.cell "Bpk" (k * 8 + j)).toNat) p.n +
        (σ.cell "Epp" (8 * i + j)).toNat + (σ.cell "Enc" (8 * i + j)).toNat) % p.q) ∧
    (∀ a, a ≠ "Cpp" → (run (forR "i0" 0 (cN 8) (cpBody p)) σ).arr a = σ.arr a) := by
  have key := PolyProof.run_forR "i0" (cN 8) (cpBody p) σ 8 (by omega) rfl
    (fun t τ => (∀ i < t, ∀ j < 8, (τ.cell "Cpp" (8 * i + j)).toNat =
      (nsum (fun k => (σ.cell "Sp" (i * p.n + k)).toNat * (σ.cell "Bpk" (k * 8 + j)).toNat) p.n +
        (σ.cell "Epp" (8 * i + j)).toNat + (σ.cell "Enc" (8 * i + j)).toNat) % p.q) ∧
      (∀ a, a ≠ "Cpp" → τ.arr a = σ.arr a))
    ⟨fun i hi => absurd hi (by omega), fun _ _ => rfl⟩ (by
      intro m hm τ ⟨I1, I2⟩
      unfold cpBody
      rw [run_block_append]
      have hmn : m * p.n ≤ 8 * p.n := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨r1, r2, r3⟩ := run_accRow "mm_b" "Sp" (v "i0" * cN p.n + v "i1") "Bpk"
        (fun j => (v "i1" <<< 3) + cN j) (Or.inr rfl) (fun j _ => vars_shl3 j) p.n (by omega)
        (τ.set "i0" m.toUInt64) m (State.get_set_self _ _ _) (fun t => m * p.n + t)
        (fun j t => t * 8 + j)
        (fun ρ t ht h0 h1 => eval_rowcol ρ m p.n t h0 h1 (by omega))
        (fun j hj ρ t ht _ h1 => by rw [ev_shl3 ρ "i1" t j h1, w_toNat' _ (by omega)])
      generalize run (block ((List.range 8).map (fun j => acc j ::= 0) ++
        [forR "i1" 0 (cN p.n) (accBody "mm_b" "Sp" (v "i0" * cN p.n + v "i1") "Bpk"
          (fun j => (v "i1" <<< 3) + cN j))])) (τ.set "i0" m.toUInt64) = ρ3 at r1 r2 r3 ⊢
      have hwv : ∀ j < 8, ∀ y ∈ (cpOut p j).wv, y ∈ ["mm_e", "mm_f"] := by
        intro j _ y hy; simp [cpOut, Stmt.wv, Stmt.wv_block, ld, st] at hy; simp [hy]
      have hwa : ∀ j < 8, ∀ a ∈ (cpOut p j).wa, a = "Cpp" := by
        intro j _ a ha; simpa [cpOut, Stmt.wa, Stmt.wa_block, ld, st] using ha
      have ei : ∀ (ρ : State) j, ρ.get "i0" = m.toUInt64 → eval ρ ((v "i0" <<< 3) + cN j) =
          (8 * m + j).toUInt64 := fun ρ j h => by rw [ev_shl3 ρ "i0" m j h, Nat.mul_comm]
      obtain ⟨o1, o2, o3, o4⟩ := run_outs "Cpp" (cpOut p) ["mm_e", "mm_f"] m
        (fun j => (ρ3.get (acc j) + ρ3.cell "Epp" (8 * m + j) + ρ3.cell "Enc" (8 * m + j)) &&&
          (p.q - 1).toUInt64) ρ3 hwv hwa (by
          intro j hj τ hv ha
          have hi0 : τ.get "i0" = m.toUInt64 := by rw [hv "i0" (by decide), r2]
          have hE : ∀ a, a ≠ "Cpp" → τ.cell a (8 * m + j) = ρ3.cell a (8 * m + j) := fun a h => by
            unfold State.cell; rw [ha a h]
          unfold cpOut
          rw [run_block_cons, run_block_cons, run_block_cons, run_block_nil]
          have hl1 : run (ld "mm_e" "Epp" ((v "i0" <<< 3) + cN j)) τ =
              τ.set "mm_e" (ρ3.cell "Epp" (8 * m + j)) := by
            show State.set _ _ (State.load _ _ _) = _
            rw [State.load_eq_cell, ei τ j hi0, w_toNat' _ (by omega), hE _ (by decide)]
          rw [hl1]
          have hl2 : run (ld "mm_f" "Enc" ((v "i0" <<< 3) + cN j))
              (τ.set "mm_e" (ρ3.cell "Epp" (8 * m + j))) =
              (τ.set "mm_e" (ρ3.cell "Epp" (8 * m + j))).set "mm_f" (ρ3.cell "Enc" (8 * m + j)) := by
            show State.set _ _ (State.load _ _ _) = _
            rw [State.load_eq_cell, ei (τ.set "mm_e" (ρ3.cell "Epp" (8 * m + j))) j
              (by rw [State.get_set_ne _ _ _ _ (by decide), hi0]), w_toNat' _ (by omega),
              cell_set, hE _ (by decide)]
          rw [hl2]
          show (State.store _ _ (eval _ _) (eval _ _)).cell _ _ = _ ∧
            ∀ k, k ≠ _ → (State.store _ _ (eval _ _) (eval _ _)).cell _ _ = _
          have hi0' : ((τ.set "mm_e" (ρ3.cell "Epp" (8 * m + j))).set "mm_f"
              (ρ3.cell "Enc" (8 * m + j))).get "i0" = m.toUInt64 := by
            rw [State.get_set_ne _ _ _ _ (by decide), State.get_set_ne _ _ _ _ (by decide), hi0]
          rw [ei _ j hi0']
          have hv' : eval ((τ.set "mm_e" (ρ3.cell "Epp" (8 * m + j))).set "mm_f"
              (ρ3.cell "Enc" (8 * m + j))) ((v (acc j) + v "mm_e" + v "mm_f") &&& cN (p.q - 1)) =
              (ρ3.get (acc j) + ρ3.cell "Epp" (8 * m + j) + ρ3.cell "Enc" (8 * m + j)) &&&
                (p.q - 1).toUInt64 := by
            have g1 : ((τ.set "mm_e" (ρ3.cell "Epp" (8 * m + j))).set "mm_f"
                (ρ3.cell "Enc" (8 * m + j))).get (acc j) = ρ3.get (acc j) := by
              rw [State.get_set_ne _ _ _ _ (fun e => (acc_ne j hj).2.2.2.2.1 e.symm),
                State.get_set_ne _ _ _ _ (fun e => (acc_ne j hj).2.2.2.1 e.symm),
                hv (acc j) (by simp; exact ⟨(acc_ne j hj).2.2.2.1, (acc_ne j hj).2.2.2.2.1⟩)]
            have g2 : ((τ.set "mm_e" (ρ3.cell "Epp" (8 * m + j))).set "mm_f"
                (ρ3.cell "Enc" (8 * m + j))).get "mm_e" = ρ3.cell "Epp" (8 * m + j) := by
              rw [State.get_set_ne _ _ _ _ (by decide), State.get_set_self]
            rw [eval_and, eval_add, eval_add, eval_var, eval_var, eval_var, eval_cN, g1, g2,
              State.get_set_self]
          rw [hv']
          refine ⟨by rw [State.cell_store_self, w_toNat' _ (by omega)]; simp, fun k hk => ?_⟩
          rw [State.cell_store_self, w_toNat' _ (by omega), ite_neg' hk]; rfl)
      refine ⟨fun i hi j hj => ?_, fun a ha => ?_⟩
      · by_cases him : i = m
        · subst him
          have hc' : ∀ a, a ≠ "Cpp" → ∀ k, (τ.set "i0" i.toUInt64).cell a k = σ.cell a k :=
            fun a h k => by rw [cell_set]; exact cell_of_arr (I2 a h) k
          have hc : ∀ a, a ≠ "Cpp" → ∀ k, ρ3.cell a k = σ.cell a k := fun a h k => by
            rw [cell_of_arr (r3 a)]; exact hc' a h k
          rw [o1 j hj, mask_toNat p hD, toNat_add_mod _ (q_dvd p hD), hc "Enc" (by decide)]
          apply add_mod_eq _ _ _ _ _ _ rfl
          rw [toNat_add_mod _ (q_dvd p hD), hc "Epp" (by decide), r1 j hj]
          apply add_mod_eq _ _ _ _ _ _ rfl
          exact toNat_acc p hD _ _ p.n _ _ (fun t _ => by rw [hc' "Sp" (by decide)])
            (fun t _ => by rw [hc' "Bpk" (by decide)])
        · rw [o2 _ (Or.inl (by omega)), cell_of_arr (r3 "Cpp"), cell_set]
          exact I1 i (by omega) j hj
      · rw [o3 a ha, r3, show (τ.set "i0" m.toUInt64).arr a = τ.arr a from rfl, I2 a ha])
  exact key

theorem sub_mod_eq (p : Params) (hD : p.D = 15 ∨ p.D = 16) (x c y : Nat) (hx : x < 2 ^ 64)
    (hc : c < p.q) (hxy : x % p.q = y % p.q) : (2 ^ 64 - x + c) % p.q = (c + p.q - y % p.q) % p.q := by
  rcases q_cases p hD with h | h <;> rw [h] at hc hxy ⊢ <;> omega

def dmOut (p : Params) (j : Nat) : Stmt := block [
  ld "mm_e" "Cm" ((v "i0" <<< 3) + cN j),
  st "M" ((v "i0" <<< 3) + cN j) ((v "mm_e" - v (acc j)) &&& cN (p.q - 1))]

def dmBody (p : Params) : Stmt := block (
  (List.range 8).map (fun j => acc j ::= 0) ++
  [forR "i1" 0 (cN p.n) (accBody "mm_b" "Bp" (v "i0" * cN p.n + v "i1") "ST"
    (fun j => cN (j * p.n) + v "i1"))] ++
  (List.range 8).map (dmOut p))

/-- `M = C - B' S` in decapsulation: entry `(i, j)` is `(C[i, j] - Σ_k B'[i, k] S^T[j, k]) mod q`. -/
theorem run_dmLoop (p : Params) (hD : p.D = 15 ∨ p.D = 16) (hn : p.n < 2 ^ 15) (σ : State)
    (hCm : ∀ k < 64, (σ.cell "Cm" k).toNat < p.q) :
    (∀ i < 8, ∀ j < 8, ((run (forR "i0" 0 (cN 8) (dmBody p)) σ).cell "M" (8 * i + j)).toNat =
      ((σ.cell "Cm" (8 * i + j)).toNat + p.q -
        nsum (fun k => (σ.cell "Bp" (i * p.n + k)).toNat * (σ.cell "ST" (j * p.n + k)).toNat) p.n %
          p.q) % p.q) ∧
    (∀ a, a ≠ "M" → (run (forR "i0" 0 (cN 8) (dmBody p)) σ).arr a = σ.arr a) := by
  have key := PolyProof.run_forR "i0" (cN 8) (dmBody p) σ 8 (by omega) rfl
    (fun t τ => (∀ i < t, ∀ j < 8, (τ.cell "M" (8 * i + j)).toNat =
      ((σ.cell "Cm" (8 * i + j)).toNat + p.q -
        nsum (fun k => (σ.cell "Bp" (i * p.n + k)).toNat * (σ.cell "ST" (j * p.n + k)).toNat) p.n %
          p.q) % p.q) ∧
      (∀ a, a ≠ "M" → τ.arr a = σ.arr a))
    ⟨fun i hi => absurd hi (by omega), fun _ _ => rfl⟩ (by
      intro m hm τ ⟨I1, I2⟩
      unfold dmBody
      rw [run_block_append]
      have hmn : m * p.n ≤ 8 * p.n := Nat.mul_le_mul_right _ (by omega)
      have hjn : ∀ j < 8, j * p.n < 2 ^ 18 := fun j hj => by
        have := Nat.mul_le_mul_right p.n (show j ≤ 8 by omega); omega
      obtain ⟨r1, r2, r3⟩ := run_accRow "mm_b" "Bp" (v "i0" * cN p.n + v "i1") "ST"
        (fun j => cN (j * p.n) + v "i1") (Or.inr rfl) (fun j _ => vars_lin1 _) p.n (by omega)
        (τ.set "i0" m.toUInt64) m (State.get_set_self _ _ _) (fun t => m * p.n + t)
        (fun j t => j * p.n + t)
        (fun ρ t ht h0 h1 => eval_rowcol ρ m p.n t h0 h1 (by omega))
        (fun j hj ρ t ht _ h1 => eval_lin1 ρ _ t (by have := hjn j hj; omega) h1)
      generalize run (block ((List.range 8).map (fun j => acc j ::= 0) ++
        [forR "i1" 0 (cN p.n) (accBody "mm_b" "Bp" (v "i0" * cN p.n + v "i1") "ST"
          (fun j => cN (j * p.n) + v "i1"))])) (τ.set "i0" m.toUInt64) = ρ3 at r1 r2 r3 ⊢
      have hwv : ∀ j < 8, ∀ y ∈ (dmOut p j).wv, y ∈ ["mm_e"] := by
        intro j _ y hy; simpa [dmOut, Stmt.wv, Stmt.wv_block, ld, st] using hy
      have hwa : ∀ j < 8, ∀ a ∈ (dmOut p j).wa, a = "M" := by
        intro j _ a ha; simpa [dmOut, Stmt.wa, Stmt.wa_block, ld, st] using ha
      have ei : ∀ (ρ : State) j, ρ.get "i0" = m.toUInt64 → eval ρ ((v "i0" <<< 3) + cN j) =
          (8 * m + j).toUInt64 := fun ρ j h => by rw [ev_shl3 ρ "i0" m j h, Nat.mul_comm]
      obtain ⟨o1, o2, o3, o4⟩ := run_outs "M" (dmOut p) ["mm_e"] m
        (fun j => (ρ3.cell "Cm" (8 * m + j) - ρ3.get (acc j)) &&& (p.q - 1).toUInt64) ρ3 hwv hwa (by
          intro j hj τ hv ha
          have hi0 : τ.get "i0" = m.toUInt64 := by rw [hv "i0" (by decide), r2]
          have hE : τ.cell "Cm" (8 * m + j) = ρ3.cell "Cm" (8 * m + j) := by
            unfold State.cell; rw [ha "Cm" (by decide)]
          unfold dmOut
          rw [run_block_cons, run_block_cons, run_block_nil]
          have hl1 : run (ld "mm_e" "Cm" ((v "i0" <<< 3) + cN j)) τ =
              τ.set "mm_e" (ρ3.cell "Cm" (8 * m + j)) := by
            show State.set _ _ (State.load _ _ _) = _
            rw [State.load_eq_cell, ei τ j hi0, w_toNat' _ (by omega), hE]
          rw [hl1]
          show (State.store _ _ (eval _ _) (eval _ _)).cell _ _ = _ ∧
            ∀ k, k ≠ _ → (State.store _ _ (eval _ _) (eval _ _)).cell _ _ = _
          rw [ei (τ.set "mm_e" (ρ3.cell "Cm" (8 * m + j))) j
            (by rw [State.get_set_ne _ _ _ _ (by decide), hi0])]
          have g1 : (τ.set "mm_e" (ρ3.cell "Cm" (8 * m + j))).get (acc j) = ρ3.get (acc j) := by
            rw [State.get_set_ne _ _ _ _ (fun e => (acc_ne j hj).2.2.2.1 e.symm),
              hv (acc j) (by simp; exact (acc_ne j hj).2.2.2.1)]
          have hv' : eval (τ.set "mm_e" (ρ3.cell "Cm" (8 * m + j)))
              ((v "mm_e" - v (acc j)) &&& cN (p.q - 1)) =
              (ρ3.cell "Cm" (8 * m + j) - ρ3.get (acc j)) &&& (p.q - 1).toUInt64 := by
            rw [eval_and, eval_sub, eval_var, eval_var, eval_cN, g1, State.get_set_self]
          rw [hv']
          refine ⟨by rw [State.cell_store_self, w_toNat' _ (by omega)]; simp, fun k hk => ?_⟩
          rw [State.cell_store_self, w_toNat' _ (by omega), ite_neg' hk]; rfl)
      refine ⟨fun i hi j hj => ?_, fun a ha => ?_⟩
      · by_cases him : i = m
        · subst him
          have hc' : ∀ a, a ≠ "M" → ∀ k, (τ.set "i0" i.toUInt64).cell a k = σ.cell a k :=
            fun a h k => by rw [cell_set]; exact cell_of_arr (I2 a h) k
          have hc : ∀ a, a ≠ "M" → ∀ k, ρ3.cell a k = σ.cell a k := fun a h k => by
            rw [cell_of_arr (r3 a)]; exact hc' a h k
          rw [o1 j hj, mask_toNat p hD, toNat_sub_mod _ (q_dvd p hD), hc "Cm" (by decide), r1 j hj]
          apply sub_mod_eq p hD _ _ _ (UInt64.toNat_lt _) (hCm _ (by omega))
          exact toNat_acc p hD _ _ p.n _ _ (fun t _ => by rw [hc' "Bp" (by decide)])
            (fun t _ => by rw [hc' "ST" (by decide)])
        · rw [o2 _ (Or.inl (by omega)), cell_of_arr (r3 "M"), cell_set]
          exact I1 i (by omega) j hj
      · rw [o3 a ha, r3, show (τ.set "i0" m.toUInt64).arr a = τ.arr a from rfl, I2 a ha])
  exact key

/-! ## `B'' = S' A + E'` in encapsulation, accumulated in place -/

theorem sv_ne : ∀ r < 8, sv r ≠ "mm_a" ∧ sv r ≠ "mm_t" ∧ sv r ≠ "i0" ∧ sv r ≠ "i1" := by
  decide +kernel

theorem rep_inj (n r r' k t : Nat) (hk : k < n) (ht : t < n) (h : r * n + k = r' * n + t) :
    r = r' ∧ k = t := by
  have h1 : (r * n + k) / n = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  have h2 : (r' * n + t) / n = r' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  have h3 : (r * n + k) % n = k := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have h4 : (r' * n + t) % n = t := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [h] at h1 h3; exact ⟨h1.symm.trans h2, h3.symm.trans h4⟩

def bpStep (p : Params) (r : Nat) : Stmt := block [
  ld "mm_t" "Bpp" (cN (r * p.n) + v "i1"),
  st "Bpp" (cN (r * p.n) + v "i1") (v "mm_t" + v (sv r) * v "mm_a")]

def bpInner (p : Params) : Stmt := block ([ld "mm_a" "Arow" (v "i1")] ++ (List.range 8).map (bpStep p))

def bpBody (p : Params) : Stmt := block (
  [genRow p (v "i0")] ++ (List.range 8).map (fun r => ld (sv r) "Sp" (cN (r * p.n) + v "i0")) ++
  [forR "i1" 0 (cN p.n) (bpInner p)])

theorem run_bpSteps (p : Params) (hn : p.n < 2 ^ 15) (t : Nat) (ht : t < p.n) (τ : State)
    (h1 : τ.get "i1" = t.toUInt64) : ∀ m ≤ 8,
    (∀ r < m, (run (block ((List.range m).map (bpStep p))) τ).cell "Bpp" (r * p.n + t) =
      τ.cell "Bpp" (r * p.n + t) + τ.get (sv r) * τ.get "mm_a") ∧
    (∀ k, (∀ r < m, k ≠ r * p.n + t) →
      (run (block ((List.range m).map (bpStep p))) τ).cell "Bpp" k = τ.cell "Bpp" k) ∧
    (∀ a, a ≠ "Bpp" → (run (block ((List.range m).map (bpStep p))) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ "mm_t" → (run (block ((List.range m).map (bpStep p))) τ).get y = τ.get y) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨fun r hr => absurd hr (by omega), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨I1, I2, I3, I4⟩ := ih (by omega)
    rw [run_block_map_succ]
    generalize run (block ((List.range m).map (bpStep p))) τ = ρ at I1 I2 I3 I4
    have hmn : m * p.n ≤ 8 * p.n := Nat.mul_le_mul_right _ (by omega)
    have hidx : ∀ ρ' : State, ρ'.get "i1" = t.toUInt64 →
        eval ρ' (cN (m * p.n) + v "i1") = (m * p.n + t).toUInt64 := fun ρ' h => by
      rw [eval_add, eval_cN, eval_var, h, w_add']
    have hi1 : ρ.get "i1" = t.toUInt64 := by rw [I4 _ (by decide), h1]
    have hown : ρ.cell "Bpp" (m * p.n + t) = τ.cell "Bpp" (m * p.n + t) := by
      apply I2; intro r hr e
      have := (rep_inj p.n m r t t ht ht e).1; omega
    unfold bpStep
    rw [run_block_cons, run_block_cons, run_block_nil]
    have hl : run (ld "mm_t" "Bpp" (cN (m * p.n) + v "i1")) ρ =
        ρ.set "mm_t" (τ.cell "Bpp" (m * p.n + t)) := by
      show State.set _ _ (State.load _ _ _) = _
      rw [State.load_eq_cell, hidx ρ hi1, w_toNat' _ (by omega), hown]
    rw [hl]
    show (∀ r < m + 1, (State.store _ _ (eval _ _) (eval _ _)).cell _ _ = _) ∧
      (∀ k, (∀ r < m + 1, k ≠ _) → (State.store _ _ (eval _ _) (eval _ _)).cell _ _ = _) ∧
      (∀ a, a ≠ "Bpp" → (State.store _ _ (eval _ _) (eval _ _)).arr a = _) ∧
      (∀ y, y ≠ "mm_t" → (State.store _ _ (eval _ _) (eval _ _)).get y = _)
    have hsm := sv_ne m (by omega)
    rw [hidx _ (by rw [State.get_set_ne _ _ _ _ (by decide), hi1])]
    have hv : eval (ρ.set "mm_t" (τ.cell "Bpp" (m * p.n + t))) (v "mm_t" + v (sv m) * v "mm_a") =
        τ.cell "Bpp" (m * p.n + t) + τ.get (sv m) * τ.get "mm_a" := by
      rw [eval_add, eval_mul, eval_var, eval_var, eval_var, State.get_set_self,
        State.get_set_ne _ _ _ _ (fun e => hsm.2.1 e.symm), State.get_set_ne _ _ _ _ (by decide),
        I4 _ hsm.2.1, I4 _ (by decide)]
    rw [hv]
    have ht' : (m * p.n + t).toUInt64.toNat = m * p.n + t := w_toNat' _ (by omega)
    refine ⟨fun r hr => ?_, fun k hk => ?_, fun a ha => ?_, fun y hy => ?_⟩
    · rw [State.cell_store_self, ht']
      by_cases hrm : r = m
      · subst hrm; simp
      · rw [ite_neg' (fun e => hrm (rep_inj p.n r m t t ht ht e).1), cell_set]
        exact I1 r (by omega)
    · rw [State.cell_store_self, ht', ite_neg' (hk m (by omega)), cell_set]
      exact I2 k (fun r hr => hk r (by omega))
    · rw [State.arr_store, ite_neg' (fun h => ha h.symm)]; exact I3 a ha
    · rw [State.get_store, State.get_set_ne _ _ _ _ (fun e => hy e.symm)]; exact I4 y hy

theorem run_bpInnerLoop (p : Params) (hn : p.n < 2 ^ 15) (σ : State) :
    (∀ r < 8, ∀ k < p.n, (run (forR "i1" 0 (cN p.n) (bpInner p)) σ).cell "Bpp" (r * p.n + k) =
      σ.cell "Bpp" (r * p.n + k) + σ.get (sv r) * σ.cell "Arow" k) ∧
    (∀ k, 8 * p.n ≤ k → (run (forR "i1" 0 (cN p.n) (bpInner p)) σ).cell "Bpp" k = σ.cell "Bpp" k) ∧
    (∀ a, a ≠ "Bpp" → (run (forR "i1" 0 (cN p.n) (bpInner p)) σ).arr a = σ.arr a) ∧
    (∀ y, y ≠ "mm_a" → y ≠ "mm_t" → y ≠ "i1" →
      (run (forR "i1" 0 (cN p.n) (bpInner p)) σ).get y = σ.get y) := by
  have key := PolyProof.run_forR "i1" (cN p.n) (bpInner p) σ p.n (by omega) rfl
    (fun t τ => (∀ r < 8, ∀ k < p.n, τ.cell "Bpp" (r * p.n + k) =
        σ.cell "Bpp" (r * p.n + k) + (if k < t then σ.get (sv r) * σ.cell "Arow" k else 0)) ∧
      (∀ k, 8 * p.n ≤ k → τ.cell "Bpp" k = σ.cell "Bpp" k) ∧
      (∀ a, a ≠ "Bpp" → τ.arr a = σ.arr a) ∧
      (∀ y, y ≠ "mm_a" → y ≠ "mm_t" → y ≠ "i1" → τ.get y = σ.get y))
    ⟨fun r _ k _ => by simp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ (by
      intro t ht τ ⟨I1, I2, I3, I4⟩
      unfold bpInner
      rw [List.singleton_append, run_block_cons]
      have hl : run (ld "mm_a" "Arow" (v "i1")) (τ.set "i1" t.toUInt64) =
          (τ.set "i1" t.toUInt64).set "mm_a" (σ.cell "Arow" t) := by
        show State.set _ _ (State.load _ _ _) = _
        rw [State.load_eq_cell, eval_var, State.get_set_self, w_toNat' _ (by omega), cell_set]
        unfold State.cell; rw [I3 _ (by decide)]
      rw [hl]
      obtain ⟨b1, b2, b3, b4⟩ := run_bpSteps p hn t ht ((τ.set "i1" t.toUInt64).set "mm_a"
        (σ.cell "Arow" t)) (by rw [State.get_set_ne _ _ _ _ (by decide), State.get_set_self]) 8
        (Nat.le_refl _)
      have hsv : ∀ r < 8, ((τ.set "i1" t.toUInt64).set "mm_a" (σ.cell "Arow" t)).get (sv r) =
          σ.get (sv r) := fun r hr => by
        have := sv_ne r hr
        rw [State.get_set_ne _ _ _ _ (fun e => this.1 e.symm),
          State.get_set_ne _ _ _ _ (fun e => this.2.2.2 e.symm), I4 _ this.1 this.2.1 this.2.2.2]
      have hmn : ∀ r < 8, r * p.n + p.n ≤ 8 * p.n := fun r hr => by
        have := Nat.mul_le_mul_right p.n (show r + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega
      refine ⟨fun r hr k hk => ?_, fun k hk => ?_, fun a ha => ?_, fun y h1 h2 h3 => ?_⟩
      · by_cases hkt : k = t
        · subst hkt
          rw [b1 r hr, hsv r hr, State.get_set_self, cell_set, cell_set, I1 r hr k hk]
          simp
        · rw [b2 _ (fun r' _ e => hkt (rep_inj p.n r r' k t hk ht e).2), cell_set, cell_set,
            I1 r hr k hk]
          by_cases hkt' : k < t
          · simp [hkt', show k < t + 1 by omega]
          · simp [hkt', show ¬ k < t + 1 by omega]
      · rw [b2 _ (fun r' hr' e => by have := hmn r' hr'; omega), cell_set, cell_set, I2 k hk]
      · rw [b3 a ha]; exact I3 a ha
      · rw [b4 y h2, State.get_set_ne _ _ _ _ (fun e => h1 e.symm),
          State.get_set_ne _ _ _ _ (fun e => h3 e.symm), I4 y h1 h2 h3])
  obtain ⟨k1, k2, k3, k4⟩ := key
  exact ⟨fun r hr k hk => by rw [k1 r hr k hk]; simp [hk], k2, k3, k4⟩

theorem word_of_toNat (x : Word) (a : Nat) (h : x.toNat = a) : x = a.toUInt64 := by
  rw [← h]; exact UInt64.ofNat_toNat.symm

/-- `S' A` added into `B''`, one row of `A` at a time: entry `(r, k)` grows by
`Σ_i S'[r, i] A[i, k]`, in 64-bit words. -/
theorem run_bpLoop (p : Params) (hprg : p.prg = .shake) (hD : p.D = 15 ∨ p.D = 16)
    (hn : p.n < 2 ^ 15) (σ : State) (hs : IsBytes σ "ga_in" 2 16) :
    (∀ r < 8, ∀ k < p.n, (run (forR "i0" 0 (cN p.n) (bpBody p)) σ).cell "Bpp" (r * p.n + k) =
      σ.cell "Bpp" (r * p.n + k) + usum (fun i => σ.cell "Sp" (r * p.n + i) *
        ((KemSpec.Frodo.genSHAKE p (bytesOf σ "ga_in" 2 16))[i * p.n + k]!).toUInt64) p.n) ∧
    (∀ k, 8 * p.n ≤ k → (run (forR "i0" 0 (cN p.n) (bpBody p)) σ).cell "Bpp" k = σ.cell "Bpp" k) ∧
    (∀ a, a ∉ ["Bpp", "Arow", "ga_in", "ga_out", "h_S", "h_f_RC"] →
      (run (forR "i0" 0 (cN p.n) (bpBody p)) σ).arr a = σ.arr a) := by
  have key := PolyProof.run_forR "i0" (cN p.n) (bpBody p) σ p.n (by omega) rfl
    (fun t τ => (∀ r < 8, ∀ k < p.n, τ.cell "Bpp" (r * p.n + k) =
      σ.cell "Bpp" (r * p.n + k) + usum (fun i => σ.cell "Sp" (r * p.n + i) *
        ((KemSpec.Frodo.genSHAKE p (bytesOf σ "ga_in" 2 16))[i * p.n + k]!).toUInt64) t) ∧
      (∀ k, 8 * p.n ≤ k → τ.cell "Bpp" k = σ.cell "Bpp" k) ∧
      (∀ k, 2 ≤ k → τ.cell "ga_in" k = σ.cell "ga_in" k) ∧
      (∀ a, a ∉ ["Bpp", "Arow", "ga_in", "ga_out", "h_S", "h_f_RC"] → τ.arr a = σ.arr a))
    ⟨fun r _ k _ => by rw [show usum _ 0 = 0 from rfl, UInt64.add_zero], fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩ (by
      intro m hm τ ⟨I1, I2, I3, I4⟩
      unfold bpBody
      rw [run_block_append, run_block_append]
      have hseed' : IsBytes (τ.set "i0" m.toUInt64) "ga_in" 2 16 := fun k hk => by
        rw [cell_set, I3 _ (by omega)]; exact hs k hk
      have hsd : bytesOf (τ.set "i0" m.toUInt64) "ga_in" 2 16 = bytesOf σ "ga_in" 2 16 :=
        bytesOf_congr' (fun k _ => by rw [cell_set, I3 _ (by omega)])
      obtain ⟨g1, g2, g3⟩ := run_genRow p hprg hD hn (τ.set "i0" m.toUInt64) m hm
        (State.get_set_self _ _ _) hseed'
      rw [hsd] at g1
      have g4 : (run (genRow p (v "i0")) (τ.set "i0" m.toUInt64)).get "i0" = m.toUInt64 := by
        rw [run_get_of_not_mem _ _ (i0_not_genRow p hprg), State.get_set_self]
      rw [show block [genRow p (v "i0")] = genRow p (v "i0") from rfl]
      generalize run (genRow p (v "i0")) (τ.set "i0" m.toUInt64) = ρ1 at g1 g2 g3 g4 ⊢
      rw [show block ((List.range 8).map (fun r => ld (sv r) "Sp" (cN (r * p.n) + v "i0"))) =
        loads sv "Sp" (fun r => cN (r * p.n) + v "i0") 8 from rfl]
      obtain ⟨s1, s2, s3⟩ := run_loads sv "Sp" (fun r => cN (r * p.n) + v "i0") 8
        ⟨by decide +kernel, fun k _ j hj h => by
          simp [Exp.vars, cN] at h; exact (sv_ne j (by omega)).2.2.1 h⟩ ρ1
      generalize run (loads sv "Sp" (fun r => cN (r * p.n) + v "i0") 8) ρ1 = ρ2 at s1 s2 s3 ⊢
      rw [show block [forR "i1" 0 (cN p.n) (bpInner p)] = forR "i1" 0 (cN p.n) (bpInner p) from rfl]
      obtain ⟨n1, n2, n3, n4⟩ := run_bpInnerLoop p hn ρ2
      have hc1 : ∀ a, a ∉ ["Bpp", "Arow", "ga_in", "ga_out", "h_S", "h_f_RC"] → ∀ k,
          ρ2.cell a k = σ.cell a k := fun a ha k => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
        rw [cell_of_arr (s3 a), cell_of_arr (g3 a h2 h3 h4 h5 h6), cell_set]
        exact cell_of_arr (I4 a (by simp [h1, h2, h3, h4, h5, h6])) k
      have hBpp : ∀ k, ρ2.cell "Bpp" k = τ.cell "Bpp" k := fun k => by
        rw [cell_of_arr (s3 _), cell_of_arr (g3 _ (by decide) (by decide) (by decide) (by decide)
          (by decide)), cell_set]
      refine ⟨fun r hr k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun a ha => ?_⟩
      · have e1 : ρ2.get (sv r) = σ.cell "Sp" (r * p.n + m) := by
          rw [s1 r hr, eval_add, eval_cN, eval_var, g4, w_add', w_toNat' _ (by
            have := Nat.mul_le_mul_right p.n (show r ≤ 8 by omega); omega)]
          rw [cell_of_arr (g3 "Sp" (by decide) (by decide) (by decide) (by decide) (by decide)),
            cell_set]
          exact cell_of_arr (I4 "Sp" (by decide)) _
        have e2 : ρ2.cell "Arow" k =
            ((KemSpec.Frodo.genSHAKE p (bytesOf σ "ga_in" 2 16))[m * p.n + k]!).toUInt64 := by
          rw [cell_of_arr (s3 _)]; exact word_of_toNat _ _ (g1 k hk)
        rw [n1 r hr k hk, hBpp, I1 r hr k hk, usum_succ, UInt64.add_assoc, e1, e2]
      · rw [n2 k hk, hBpp, I2 k hk]
      · rw [cell_of_arr (n3 _ (by decide)), cell_of_arr (s3 _), g2 k hk, cell_set, I3 k hk]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ha
        rw [n3 a h1, s3, g3 a h2 h3 h4 h5 h6]
        exact I4 a (by simp [h1, h2, h3, h4, h5, h6]))
  exact ⟨key.1, key.2.1, key.2.2.2⟩

/-- The reduction of `B''` modulo `q`. -/
theorem run_maskLoop (p : Params) (hD : p.D = 15 ∨ p.D = 16) (N : Nat) (hN : N < 2 ^ 32)
    (σ : State) :
    (∀ k < N, ((run (forR "i0" 0 (cN N) (block [ld "mm_t" "Bpp" (v "i0"),
        st "Bpp" (v "i0") (v "mm_t" &&& cN (p.q - 1))])) σ).cell "Bpp" k).toNat =
      (σ.cell "Bpp" k).toNat % p.q) ∧
    (∀ a, a ≠ "Bpp" → (run (forR "i0" 0 (cN N) (block [ld "mm_t" "Bpp" (v "i0"),
        st "Bpp" (v "i0") (v "mm_t" &&& cN (p.q - 1))])) σ).arr a = σ.arr a) := by
  refine PolyProof.run_forR "i0" (cN N) _ σ N (by omega) rfl
    (fun m τ => (∀ k < m, (τ.cell "Bpp" k).toNat = (σ.cell "Bpp" k).toNat % p.q) ∧
      (∀ k, m ≤ k → τ.cell "Bpp" k = σ.cell "Bpp" k) ∧ (∀ a, a ≠ "Bpp" → τ.arr a = σ.arr a))
    ⟨fun k hk => absurd hk (by omega), fun _ _ => rfl, fun _ _ => rfl⟩ ?_ |>.elim
    (fun h1 h2 => ⟨h1, h2.2⟩)
  intro m hm τ ⟨I1, I2, I3⟩
  rw [run_block_cons, run_block_cons, run_block_nil]
  have hl : run (ld "mm_t" "Bpp" (v "i0")) (τ.set "i0" m.toUInt64) =
      (τ.set "i0" m.toUInt64).set "mm_t" (σ.cell "Bpp" m) := by
    show State.set _ _ (State.load _ _ _) = _
    rw [State.load_eq_cell, eval_var, State.get_set_self, w_toNat' _ (by omega), cell_set,
      I2 m (by omega)]
  rw [hl]
  show (∀ k < m + 1, ((State.store _ _ (eval _ _) (eval _ _)).cell _ _).toNat = _) ∧
    (∀ k, m + 1 ≤ k → (State.store _ _ (eval _ _) (eval _ _)).cell _ _ = _) ∧
    (∀ a, a ≠ "Bpp" → (State.store _ _ (eval _ _) (eval _ _)).arr a = _)
  rw [eval_var, State.get_set_ne _ _ _ _ (by decide), State.get_set_self, eval_and, eval_var,
    State.get_set_self, eval_cN]
  have ht : m.toUInt64.toNat = m := w_toNat' _ (by omega)
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun a ha => ?_⟩
  · rw [State.cell_store_self, ht]
    by_cases hkm : k = m
    · subst hkm; simp only [↓reduceIte]; exact mask_toNat p hD _
    · rw [ite_neg' hkm, cell_set, cell_set]; exact I1 k (by omega)
  · rw [State.cell_store_self, ht, ite_neg' (by omega), cell_set, cell_set]; exact I2 k (by omega)
  · rw [State.arr_store, ite_neg' (fun h => ha h.symm)]; exact I3 a ha

/-! ## `S^T` between entries and bytes -/

/-- Decapsulation reads `S^T` as 16-bit words. -/
theorem run_stWords (N : Nat) (hN : N < 2 ^ 30) (σ : State) (hb : IsBytes σ "sk_ST" 0 (2 * N)) :
    (∀ k < N, ((run (forR "i0" 0 (cN N) (block [
        ld "w_lo" "sk_ST" (v "i0" <<< 1),
        ld "w_hi" "sk_ST" ((v "i0" <<< 1) + 1),
        st "ST" (v "i0") (v "w_lo" ||| (v "w_hi" <<< 8))])) σ).cell "ST" k).toNat =
      (σ.cell "sk_ST" (2 * k)).toNat + 256 * (σ.cell "sk_ST" (2 * k + 1)).toNat) ∧
    (∀ a, a ≠ "ST" → (run (forR "i0" 0 (cN N) (block [
        ld "w_lo" "sk_ST" (v "i0" <<< 1),
        ld "w_hi" "sk_ST" ((v "i0" <<< 1) + 1),
        st "ST" (v "i0") (v "w_lo" ||| (v "w_hi" <<< 8))])) σ).arr a = σ.arr a) := by
  refine PolyProof.run_forR "i0" (cN N) _ σ N (by omega) rfl
    (fun m τ => (∀ k < m, (τ.cell "ST" k).toNat =
        (σ.cell "sk_ST" (2 * k)).toNat + 256 * (σ.cell "sk_ST" (2 * k + 1)).toNat) ∧
      (∀ a, a ≠ "ST" → τ.arr a = σ.arr a))
    ⟨fun k hk => by omega, fun _ _ => rfl⟩ ?_
  intro m hm τ ⟨I1, I2⟩
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  have hsrc : ∀ j, τ.cell "sk_ST" j = σ.cell "sk_ST" j := fun j => by
    unfold State.cell; rw [I2 "sk_ST" (by decide)]
  have hlo : (σ.cell "sk_ST" (2 * m)).toNat < 256 := by
    have := hb (2 * m) (by omega); rwa [Nat.zero_add] at this
  have hhi : (σ.cell "sk_ST" (2 * m + 1)).toNat < 256 := by
    have := hb (2 * m + 1) (by omega); rwa [Nat.zero_add] at this
  have e0 : ((m.toUInt64 <<< (1 : UInt64))).toNat = 2 * m := by
    rw [shl1, w_mul', w_toNat' _ (by omega), Nat.mul_comm]
  generalize hρ1 : run (ld "w_lo" "sk_ST" (v "i0" <<< 1)) (τ.set "i0" m.toUInt64) = ρ1
  have r1 : ρ1 = (τ.set "i0" m.toUInt64).set "w_lo" (σ.cell "sk_ST" (2 * m)) := by
    rw [← hρ1]; show State.set _ _ (State.load _ _ _) = _
    rw [State.load_eq_cell, eval_shl, eval_var, State.get_set_self, Exp.ofNat_def, eval_const, e0,
      cell_set, hsrc]
  subst r1
  generalize hρ2 : run (ld "w_hi" "sk_ST" ((v "i0" <<< 1) + 1)) _ = ρ2
  have r2 : ρ2 = ((τ.set "i0" m.toUInt64).set "w_lo" (σ.cell "sk_ST" (2 * m))).set "w_hi"
      (σ.cell "sk_ST" (2 * m + 1)) := by
    rw [← hρ2]; show State.set _ _ (State.load _ _ _) = _
    rw [State.load_eq_cell, eval_add, eval_shl, eval_var, State.get_set_ne _ _ _ _ (by decide),
      State.get_set_self, Exp.ofNat_def, eval_const]
    rw [show ((m.toUInt64 <<< (1 : UInt64)) + (1 : UInt64)).toNat = 2 * m + 1 by
      rw [UInt64.toNat_add, e0]; simp; omega, cell_set, cell_set, hsrc]
  subst r2
  generalize hρ : ((τ.set "i0" m.toUInt64).set "w_lo" (σ.cell "sk_ST" (2 * m))).set "w_hi"
      (σ.cell "sk_ST" (2 * m + 1)) = ρ
  have ev1 : eval ρ (v "i0") = m.toUInt64 := by
    rw [← hρ, eval_var, State.get_set_ne _ _ _ _ (by decide), State.get_set_ne _ _ _ _ (by decide),
      State.get_set_self]
  have ev2 : (eval ρ (v "w_lo" ||| (v "w_hi" <<< 8))).toNat =
      (σ.cell "sk_ST" (2 * m)).toNat + 256 * (σ.cell "sk_ST" (2 * m + 1)).toNat := by
    rw [eval_or, eval_shl, eval_var, eval_var, ← hρ,
      State.get_set_self, State.get_set_ne _ _ _ _ (by decide), State.get_set_self, Exp.ofNat_def,
      eval_const, shl8, UInt64.toNat_or, UInt64.toNat_mul, w_toNat' 256 (by decide),
      Nat.mod_eq_of_lt (show (σ.cell "sk_ST" (2 * m + 1)).toNat * 256 < 2 ^ 64 by omega),
      or_shift8 _ _ hlo]
  have hρa : ∀ a, ρ.arr a = τ.arr a := fun a => by rw [← hρ]; rfl
  show (∀ k < m + 1, ((ρ.store "ST" (eval ρ _) (eval ρ _)).cell "ST" k).toNat = _) ∧
    (∀ a, a ≠ "ST" → (ρ.store "ST" (eval ρ _) (eval ρ _)).arr a = _)
  rw [ev1]
  refine ⟨fun k hk => ?_, fun a ha => ?_⟩
  · rw [State.cell_store_self, w_toNat' _ (by omega)]
    by_cases hkm : k = m
    · subst hkm; simp only [↓reduceIte]; exact ev2
    · rw [ite_neg' hkm]; unfold State.cell; rw [hρa]; exact I1 k (by omega)
  · rw [State.arr_store, ite_neg' (fun h => ha h.symm), hρa]; exact I2 a ha

/-- Key generation writes `S^T` into the secret key as little-endian 16-bit words. -/
theorem run_skWords (o N : Nat) (hN : o + 2 * N + 2 < 2 ^ 32) (σ : State) :
    (∀ k < N, (run (forR "i0" 0 (cN N) (block [
        ld "w_lo" "ST" (v "i0"),
        st "sk" (cN o + (v "i0" <<< 1)) (v "w_lo" &&& 0xFF),
        st "sk" (cN (o + 1) + (v "i0" <<< 1)) (v "w_lo" >>> 8)])) σ).cell "sk" (o + 2 * k) =
        σ.cell "ST" k &&& 0xFF ∧
      (run (forR "i0" 0 (cN N) (block [
        ld "w_lo" "ST" (v "i0"),
        st "sk" (cN o + (v "i0" <<< 1)) (v "w_lo" &&& 0xFF),
        st "sk" (cN (o + 1) + (v "i0" <<< 1)) (v "w_lo" >>> 8)])) σ).cell "sk" (o + 2 * k + 1) =
        σ.cell "ST" k >>> 8) ∧
    (∀ j, (j < o ∨ o + 2 * N ≤ j) → (run (forR "i0" 0 (cN N) (block [
        ld "w_lo" "ST" (v "i0"),
        st "sk" (cN o + (v "i0" <<< 1)) (v "w_lo" &&& 0xFF),
        st "sk" (cN (o + 1) + (v "i0" <<< 1)) (v "w_lo" >>> 8)])) σ).cell "sk" j = σ.cell "sk" j) ∧
    (∀ a, a ≠ "sk" → (run (forR "i0" 0 (cN N) (block [
        ld "w_lo" "ST" (v "i0"),
        st "sk" (cN o + (v "i0" <<< 1)) (v "w_lo" &&& 0xFF),
        st "sk" (cN (o + 1) + (v "i0" <<< 1)) (v "w_lo" >>> 8)])) σ).arr a = σ.arr a) := by
  refine PolyProof.run_forR "i0" (cN N) _ σ N (by omega) rfl
    (fun m τ => (∀ k < m, τ.cell "sk" (o + 2 * k) = σ.cell "ST" k &&& 0xFF ∧
        τ.cell "sk" (o + 2 * k + 1) = σ.cell "ST" k >>> 8) ∧
      (∀ j, (j < o ∨ o + 2 * m ≤ j) → τ.cell "sk" j = σ.cell "sk" j) ∧
      (∀ a, a ≠ "sk" → τ.arr a = σ.arr a))
    ⟨fun k hk => by omega, fun _ _ => rfl, fun _ _ => rfl⟩ ?_
  intro m hm τ ⟨I1, I2, I3⟩
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  have hl : run (ld "w_lo" "ST" (v "i0")) (τ.set "i0" m.toUInt64) =
      (τ.set "i0" m.toUInt64).set "w_lo" (σ.cell "ST" m) := by
    show State.set _ _ (State.load _ _ _) = _
    rw [State.load_eq_cell, eval_var, State.get_set_self, w_toNat' _ (by omega), cell_set]
    unfold State.cell; rw [I3 "ST" (by decide)]
  rw [hl]
  generalize hρ : (τ.set "i0" m.toUInt64).set "w_lo" (σ.cell "ST" m) = ρ
  have g0 : ρ.get "i0" = m.toUInt64 := by
    rw [← hρ, State.get_set_ne _ _ _ _ (by decide), State.get_set_self]
  have g1 : ρ.get "w_lo" = σ.cell "ST" m := by rw [← hρ, State.get_set_self]
  have ix : ∀ ρ' : State, ρ'.get "i0" = m.toUInt64 → ∀ c, c ≤ o + 1 →
      eval ρ' (cN c + (v "i0" <<< 1)) = (c + 2 * m).toUInt64 := fun ρ' h c hc => by
    rw [eval_add, eval_cN, eval_shl, eval_var, h, Exp.ofNat_def, eval_const, shl1, w_mul', w_add',
      Nat.mul_comm]
  have hs1 : run (st "sk" (cN o + (v "i0" <<< 1)) (v "w_lo" &&& 0xFF)) ρ =
      ρ.store "sk" (o + 2 * m).toUInt64 (σ.cell "ST" m &&& 255) := by
    show State.store _ _ (eval _ _) (eval _ _) = _
    rw [ix ρ g0 o (by omega), eval_and, eval_var, g1, Exp.ofNat_def, eval_const]
  rw [hs1]
  have hs2 : run (st "sk" (cN (o + 1) + (v "i0" <<< 1)) (v "w_lo" >>> 8))
      (ρ.store "sk" (o + 2 * m).toUInt64 (σ.cell "ST" m &&& 255)) =
      (ρ.store "sk" (o + 2 * m).toUInt64 (σ.cell "ST" m &&& 255)).store "sk"
        (o + 1 + 2 * m).toUInt64 (σ.cell "ST" m >>> 8) := by
    show State.store _ _ (eval _ _) (eval _ _) = _
    rw [ix _ (by rw [State.get_store, g0]) (o + 1) (Nat.le_refl _), eval_shr, eval_var,
      State.get_store, g1, Exp.ofNat_def, eval_const]
  rw [hs2]
  have t1 : (o + 2 * m).toUInt64.toNat = o + 2 * m := w_toNat' _ (by omega)
  have t2 : (o + 1 + 2 * m).toUInt64.toNat = o + 2 * m + 1 := by rw [w_toNat' _ (by omega)]; omega
  have hρc : ∀ j, ρ.cell "sk" j = τ.cell "sk" j := fun j => by rw [← hρ]; rfl
  have hρa : ∀ a, ρ.arr a = τ.arr a := fun a => by rw [← hρ]; rfl
  refine ⟨fun k hk => ?_, fun j hj => ?_, fun a ha => ?_⟩
  · rw [State.cell_store_self, State.cell_store_self, t1, t2, State.cell_store_self,
      State.cell_store_self, t1, t2]
    by_cases hkm : k = m
    · subst hkm; simp
    · rw [ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), hρc, hρc]
      exact I1 k (by omega)
  · rw [State.cell_store_self, State.cell_store_self, t1, t2, ite_neg' (by omega),
      ite_neg' (by omega), hρc, I2 j (by omega)]
  · rw [State.arr_store, ite_neg' (fun h => ha h.symm), State.arr_store,
      ite_neg' (fun h => ha h.symm), hρa, I3 a ha]

end KemImpl.Correct.FrodoProof
