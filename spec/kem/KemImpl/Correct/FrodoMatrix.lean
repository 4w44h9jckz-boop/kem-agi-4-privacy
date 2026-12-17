import KemImpl.Correct.FrodoSample

/-!
# FrodoKEM's matrix arithmetic

The specification's matrix products, sums and `Gen` (Sections 6.7 and 7) entry by entry, and
the program's loops that compute them: the products accumulate in 64-bit words, which agree
with the specification modulo `q` because `q` divides `2^64`.
-/

namespace KemImpl.Correct.FrodoProof
open CT KemImpl.Frodo
open KemSpec.Frodo (Params)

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

end KemImpl.Correct.FrodoProof
