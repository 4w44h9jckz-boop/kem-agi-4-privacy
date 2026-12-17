/-
Privacy/FrodoLWE.lean -- FrodoPKE's IND-CPA and pseudorandom ciphertexts from decision LWE, and
salted FrodoKEM's IND-CCA and ANO-CCA from decision LWE and the correctness error, in the
classical random oracle model.

The scheme, the LWE game and the spread are in `FrodoPKE.lean`. Write LWE₁(D) for the
decision-LWE advantage of `D` with `n` samples and `nbar` secrets of dimension `n` (`lweAdvantage`
at `(Fin n, Fin n, Fin nbar)`), and LWE₂(D) for `n + nbar` samples and `mbar` secrets of dimension
`n` (at `(Fin n, Fin n ⊕ Fin nbar, Fin mbar)`). In both, `A` is uniform and the secrets and errors
are drawn from `χ`.

PROVED (`prct_le_lwe`): for every adversary `A` against the pseudorandomness of FrodoPKE's
ciphertexts (`SaltedFO.prctAdvantage`),

  PRCT(A) ≤ LWE₁(keyRed A true) + LWE₂(ctRed A) + LWE₁(keyRed A false).

PROVED (`cpa_le_lwe`): for every one-time IND-CPA adversary `A` (`SaltedFO.cpaAdvantage`), with
`A_b = cpaToPrct A b` the adversary that keeps its first message if `b` and its second otherwise,

  IND-CPA(A) ≤ LWE₁(keyRed A_true true) + LWE₂(ctRed A_true)
             + LWE₂(ctRed A_false) + LWE₁(keyRed A_false true).

The hops. First the public key `(A, A S + E)` becomes a uniform `(A, U)` (`key_real`,
`key_rand`): `keyRed` reads LWE₁ samples `(A₀, S₀ A₀ + E₀)` transposed, as
`(A₀ᵀ, A₀ᵀ S₀ᵀ + E₀ᵀ)`, and `A₀ᵀ`, `S₀ᵀ`, `E₀ᵀ` are distributed as `A`, `S`, `E`. Then, with
`[A | U]` uniform, the ciphertext `(S' A + E', S' U + E'' + Encode m)` is the LWE₂ sample
`S' [A | U] + [E' | E'']` with `Encode m` added to its second block, and a uniform sample gives a
uniform ciphertext, a uniform matrix plus a fixed one being uniform (`ct_real`, `ct_rand`). Each
LWE instance has a uniform matrix: `A` in the first hop, `[A | U]` in the second. The reductions
use their samples, the public sampler and the adversary, and no secret.

PRCT's experiment with a uniform ciphertext keeps the real public key, so its bound has a second
key hop, back from `(A, U)`. IND-CPA's bound has one key hop and one ciphertext hop for each
message; the two meet at a uniform key and a uniform ciphertext, where the message does not
matter. `cpaAdvantage` is the distance between the two messages' experiments, twice the advantage
`|Pr[b' = b] - 1/2|` for a uniform bit `b`, and each message keeps its own reductions: the bound
for that advantage with reductions that guess the bit, LWE₁ + LWE₂, is not the form proved here.

PROVED (`saltedFrodo_indcca`, `saltedFrodo_ano`): salted FrodoKEM, `SaltedFO.saltedFO` over
`kg n nbar smp`, `enc smp encode` and `dec decode`, with a correctness error at most `δ`
(`expCorrErr ≤ δ`). Its IND-CCA is bounded by `saltedFO_indcca` with `γ = chiMax smp ^ (mbar * n)`
(`enc_spread`) and the IND-CPA advantage of `cpaRed B` replaced by the four LWE terms above
(`cpaLWE`):

  IND-CCA(B) ≤ 2 * (δ * (qG₁ + 1 + qG₂ + qD₁ + qD₂) + chiMax ^ (mbar * n) * (qD₁ + qD₂))
             + 2 * (cpaLWE(cpaRed B) + (qG₁ + qG₂) / |Msg| + (qH₁ + qD₁ + qH₂ + qD₂) / |Seed|).

Its key-revealing ANO-CCA is bounded by `saltedFO_ano_bound` with the same `γ`, and for each bit
`b` the terms `3 * IND-CPA + PRCT` replaced by `3 * cpaLWE(cpaRed (redANOR b A))
+ prctLWE(prctRed (redANOR b A))`. So, in the classical random oracle model, salted FrodoKEM's
IND-CCA and ANO-CCA rest on the two decision-LWE instances above and on `δ` alone, besides the
query counts and the sizes of the message and seed spaces.

Computed for FrodoKEM's tables, not proved here: with `smp` the specification's `Sample`, `χ`'s
largest probability is that of 0, `2 * (T_X(0) + 1) / 2^16`: 9288/65536 ≈ 0.1417 for
FrodoKEM-640, so `γ ≤ (9288/65536)^5120 ≈ 2^-14432`; 11278/65536 and `γ ≤ 2^-19822` for
FrodoKEM-976; 18286/65536 and `γ ≤ 2^-19800` for FrodoKEM-1344 (`mbar * n` = 5120, 7808, 10752).
Cited, not proved: the decryption failure probabilities the FrodoKEM specification reports for
`δ`, 2^-138.7, 2^-199.6 and 2^-252.5.

The model's simplifications: `FrodoPKE.lean`'s (`A` uniform, where FrodoKEM expands it from
`seedA` and its own security argument treats that expansion as ideal; the sampler and
`Encode`, `Decode` as parameters; matrices over `ZMod q`, not bytes) and `SaltedFO.lean`'s (the
two SHAKE calls as one random oracle, which gives the 16-bit strings of the coins directly; the
public key for its hash). The random oracle is classical. NOT PROVED: the correctness error `δ`,
the hardness of LWE, the quantum random oracle model.
-/
import Privacy.FrodoPKE
import Privacy.SaltedFOANO

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace FrodoPKE

open SaltedFO

section Tools

/-- A uniform draw read through a bijection is a uniform draw. -/
theorem unif_bind_bij {α β γ : Type} [SampleableType α] [SampleableType β] {f : α → β}
    (hf : Function.Bijective f) (k : β → ProbComp γ) :
    (do let a ← $ᵗ α; k (f a)) =ᵈ ($ᵗ β >>= k) := by
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective hf).bind_left k
  rwa [bind_map_left] at h

/-- Two independent uniform draws combined by a bijection are one uniform draw. -/
theorem unif_pair_bij {α β γ δ : Type} [SampleableType α] [SampleableType β] [SampleableType γ]
    {f : α → β → γ} (hf : Function.Bijective (Function.uncurry f)) (k : γ → ProbComp δ) :
    (do let a ← $ᵗ α; let b ← $ᵗ β; k (f a b)) =ᵈ ($ᵗ γ >>= k) := by
  have h := (SampleableType.evalDistEq_uniformSample_pair_of_bijective hf).bind_left k
  simpa only [bind_assoc, pure_bind] using h

/-- Transposition is a bijection. -/
theorem transpose_bij {m n α : Type} :
    Function.Bijective (Matrix.transpose : Matrix m n α → Matrix n m α) :=
  ⟨fun _ _ h => by simpa using congrArg Matrix.transpose h,
    fun M => ⟨M.transpose, Matrix.transpose_transpose M⟩⟩

/-- The matrix `[A | B]`: the columns of `A`, then those of `B`. -/
def joinCols {m n₁ n₂ α : Type} (A : Matrix m n₁ α) (B : Matrix m n₂ α) : Matrix m (n₁ ⊕ n₂) α :=
  Matrix.of fun i => Sum.elim (A i) (B i)

/-- The columns of `M` indexed on the left. -/
def leftCols {m n₁ n₂ α : Type} (M : Matrix m (n₁ ⊕ n₂) α) : Matrix m n₁ α :=
  Matrix.of fun i j => M i (Sum.inl j)

/-- The columns of `M` indexed on the right. -/
def rightCols {m n₁ n₂ α : Type} (M : Matrix m (n₁ ⊕ n₂) α) : Matrix m n₂ α :=
  Matrix.of fun i j => M i (Sum.inr j)

@[simp] theorem leftCols_joinCols {m n₁ n₂ α : Type} (A : Matrix m n₁ α) (B : Matrix m n₂ α) :
    leftCols (joinCols A B) = A := rfl

@[simp] theorem rightCols_joinCols {m n₁ n₂ α : Type} (A : Matrix m n₁ α) (B : Matrix m n₂ α) :
    rightCols (joinCols A B) = B := rfl

/-- Joining columns is a bijection from pairs of matrices. -/
theorem joinCols_bij {m n₁ n₂ α : Type} :
    Function.Bijective (Function.uncurry
      (joinCols : Matrix m n₁ α → Matrix m n₂ α → Matrix m (n₁ ⊕ n₂) α)) := by
  refine ⟨?_, fun M => ⟨(leftCols M, rightCols M), ?_⟩⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 := congrArg leftCols h
    have h2 := congrArg rightCols h
    simp only [Function.uncurry_apply_pair, leftCols_joinCols, rightCols_joinCols] at h1 h2
    rw [h1, h2]
  · ext i (j | j) <;> rfl

theorem mul_joinCols {m k n₁ n₂ α : Type} [Fintype k] [Semiring α] (S : Matrix m k α)
    (A : Matrix k n₁ α) (B : Matrix k n₂ α) : S * joinCols A B = joinCols (S * A) (S * B) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, joinCols]

theorem map_joinCols {m n₁ n₂ α β : Type} (A : Matrix m n₁ α) (B : Matrix m n₂ α) (f : α → β) :
    (joinCols A B).map f = joinCols (A.map f) (B.map f) := by
  ext i (j | j) <;> rfl

theorem joinCols_add {m n₁ n₂ α : Type} [Add α] (A₁ B₁ : Matrix m n₁ α) (A₂ B₂ : Matrix m n₂ α) :
    joinCols A₁ A₂ + joinCols B₁ B₂ = joinCols (A₁ + B₁) (A₂ + B₂) := by
  ext i (j | j) <;> rfl

end Tools

section Hops

variable {q : ℕ} [NeZero q] {n nbar mbar : ℕ} {Msg : Type}

/-- The ciphertext pseudorandomness experiment of FrodoPKE after key generation, at the public
key `pk`. -/
def prctBody (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) (pk : PK q n nbar) (real : Bool) :
    ProbComp Bool := do
  let m ← adv.chooseMessage pk
  let c ← if real then (do let r ← $ᵗ Coins n nbar mbar; return enc smp encode pk m.1 r)
    else $ᵗ CT q n nbar mbar
  adv.distinguish m.2 c

/-- The same experiment at a uniform public key `(A, U)`. -/
def unifExp (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) (real : Bool) : ProbComp Bool := do
  let A ← $ᵗ Matrix (Fin n) (Fin n) (ZMod q)
  let U ← $ᵗ Matrix (Fin n) (Fin nbar) (ZMod q)
  prctBody smp encode adv (A, U) real

/-- **The reduction for the public key.** On samples `(A₀, Y)` of LWE with `nbar` secrets of
dimension `n` and `n` samples, it runs the experiment at the public key `(A₀ᵀ, Yᵀ)`: the
adversary's message encrypted with uniform coins if `real`, a uniform ciphertext otherwise. It
uses only the samples, the sampler and its own coins. -/
def keyRed (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) (real : Bool) :
    LWEAdversary q (Fin n) (Fin n) (Fin nbar) :=
  fun x => prctBody smp encode adv (x.1.transpose, x.2.transpose) real

/-- **The reduction for the ciphertext.** On samples `(M, Y)` of LWE with `mbar` secrets of
dimension `n` and `n + nbar` samples, it reads `M` as `[A | B]` and `Y` as `[B' | V]`, runs the
adversary at the public key `(A, B)` and gives it the ciphertext `(B', V + Encode m)` for its
message `m`. It uses only the samples. -/
def ctRed (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) :
    LWEAdversary q (Fin n) (Fin n ⊕ Fin nbar) (Fin mbar) :=
  fun x => do
    let m ← adv.chooseMessage (leftCols x.1, rightCols x.1)
    adv.distinguish m.2 (leftCols x.2, rightCols x.2 + encode m.1)

/-- The pseudorandomness experiment is key generation followed by `prctBody`. -/
theorem prctExp_eq (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) (real : Bool) :
    prctExp (kg n nbar smp) (enc smp encode) adv real
      = (do let A ← $ᵗ Matrix (Fin n) (Fin n) (ZMod q)
            let rS ← $ᵗ Matrix (Fin n) (Fin nbar) Str16
            let rE ← $ᵗ Matrix (Fin n) (Fin nbar) Str16
            prctBody smp encode adv (A, A * rS.map smp + rE.map smp) real) := by
  simp only [prctExp, kg, prctBody, bind_assoc, pure_bind]

/-- With LWE samples, the key reduction's experiment is FrodoPKE's. -/
theorem key_real (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) (real : Bool) :
    lweExp smp (keyRed smp encode adv real) true
      =ᵈ prctExp (kg n nbar smp) (enc smp encode) adv real := by
  rw [prctExp_eq]
  have h : ∀ (A₀ : Matrix (Fin n) (Fin n) (ZMod q)) (rS rE : Matrix (Fin nbar) (Fin n) Str16),
      keyRed smp encode adv real (A₀, rS.map smp * A₀ + rE.map smp)
        = prctBody smp encode adv
          (A₀.transpose, A₀.transpose * rS.transpose.map smp + rE.transpose.map smp) real := by
    intro A₀ rS rE
    simp only [keyRed, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_map]
  simp only [lweExp, lweReal, ↓reduceIte, bind_assoc, pure_bind, h]
  refine (unif_bind_bij (transpose_bij (m := Fin n) (n := Fin n) (α := ZMod q)) (fun A => do
    let rS ← $ᵗ Matrix (Fin nbar) (Fin n) Str16
    let rE ← $ᵗ Matrix (Fin nbar) (Fin n) Str16
    prctBody smp encode adv (A, A * rS.transpose.map smp + rE.transpose.map smp) real)).trans ?_
  refine EvalDistEq.bind_right _ fun A => ?_
  refine (unif_bind_bij (transpose_bij (m := Fin nbar) (n := Fin n) (α := Str16)) (fun rS => do
    let rE ← $ᵗ Matrix (Fin nbar) (Fin n) Str16
    prctBody smp encode adv (A, A * rS.map smp + rE.transpose.map smp) real)).trans ?_
  refine EvalDistEq.bind_right _ fun rS => ?_
  exact unif_bind_bij (transpose_bij (m := Fin nbar) (n := Fin n) (α := Str16))
    (fun rE => prctBody smp encode adv (A, A * rS.map smp + rE.map smp) real)

/-- With uniform samples, the key reduction's experiment is the one at a uniform public key. -/
theorem key_rand (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) (real : Bool) :
    lweExp smp (keyRed smp encode adv real) false =ᵈ unifExp smp encode adv real := by
  simp only [lweExp, lweRand, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, keyRed,
    unifExp]
  refine (unif_bind_bij (transpose_bij (m := Fin n) (n := Fin n) (α := ZMod q)) (fun A => do
    let U ← $ᵗ Matrix (Fin nbar) (Fin n) (ZMod q)
    prctBody smp encode adv (A, U.transpose) real)).trans ?_
  refine EvalDistEq.bind_right _ fun A => ?_
  exact unif_bind_bij (transpose_bij (m := Fin nbar) (n := Fin n) (α := ZMod q))
    (fun U => prctBody smp encode adv (A, U) real)

/-- With LWE samples, the ciphertext reduction's experiment is the one at a uniform public key
with the message encrypted. -/
theorem ct_real (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) :
    lweExp smp (ctRed encode adv) true =ᵈ unifExp smp encode adv true := by
  simp only [lweExp, lweReal, ↓reduceIte, bind_assoc, pure_bind]
  refine ((unif_pair_bij joinCols_bij (fun M => do
      let rS ← $ᵗ Matrix (Fin mbar) (Fin n) Str16
      let rE ← $ᵗ Matrix (Fin mbar) (Fin n ⊕ Fin nbar) Str16
      ctRed encode adv (M, rS.map smp * M + rE.map smp))).symm).trans ?_
  unfold unifExp
  refine EvalDistEq.bind_right _ fun A => EvalDistEq.bind_right _ fun U => ?_
  have hk : ∀ rS : Matrix (Fin mbar) (Fin n) Str16,
      ($ᵗ Matrix (Fin mbar) (Fin n ⊕ Fin nbar) Str16 >>= fun rE =>
        ctRed encode adv (joinCols A U, rS.map smp * joinCols A U + rE.map smp))
      =ᵈ (do
        let r1 ← $ᵗ Matrix (Fin mbar) (Fin n) Str16
        let r2 ← $ᵗ Matrix (Fin mbar) (Fin nbar) Str16
        ctRed encode adv (joinCols A U, rS.map smp * joinCols A U + (joinCols r1 r2).map smp)) :=
    fun rS => (unif_pair_bij joinCols_bij _).symm
  refine (EvalDistEq.bind_right _ hk).trans ?_
  simp only [ctRed, prctBody, ↓reduceIte, mul_joinCols, map_joinCols, joinCols_add,
    leftCols_joinCols, rightCols_joinCols, bind_assoc, pure_bind]
  refine EvalDistEq.trans ?_ (FOTools.swapD ($ᵗ Coins n nbar mbar) (adv.chooseMessage (A, U))
    fun r m => adv.distinguish m.2 (enc smp encode (A, U) m.1 r))
  simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind, enc]
  rfl

/-- With uniform samples, the ciphertext reduction's experiment is the one at a uniform public
key with a uniform ciphertext. -/
theorem ct_rand (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) :
    lweExp smp (ctRed encode adv) false =ᵈ unifExp smp encode adv false := by
  simp only [lweExp, lweRand, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine ((unif_pair_bij joinCols_bij (fun M => do
      let U' ← $ᵗ Matrix (Fin mbar) (Fin n ⊕ Fin nbar) (ZMod q)
      ctRed encode adv (M, U'))).symm).trans ?_
  unfold unifExp
  refine EvalDistEq.bind_right _ fun A => EvalDistEq.bind_right _ fun U => ?_
  refine ((unif_pair_bij joinCols_bij (fun U' => ctRed encode adv (joinCols A U, U'))).symm).trans
    ?_
  simp only [ctRed, prctBody, Bool.false_eq_true, ↓reduceIte, leftCols_joinCols,
    rightCols_joinCols]
  have h1 : (do
      let u1 ← $ᵗ Matrix (Fin mbar) (Fin n) (ZMod q)
      let u2 ← $ᵗ Matrix (Fin mbar) (Fin nbar) (ZMod q)
      let m ← adv.chooseMessage (A, U)
      adv.distinguish m.2 (u1, u2 + encode m.1))
      = (do
      let u ← $ᵗ CT q n nbar mbar
      let m ← adv.chooseMessage (A, U)
      adv.distinguish m.2 (u.1, u.2 + encode m.1)) := by
    simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
  rw [h1]
  refine (FOTools.swapD _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun m => ?_
  exact unif_bind_bij (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (encode m.1))).bijective
    (fun c => adv.distinguish m.2 c)

/-- **Pseudorandom ciphertexts of FrodoPKE from decision LWE.** The pseudorandomness advantage of
`adv` is at most two LWE₁ advantages, of the key reduction with the real and with a uniform
ciphertext, and one LWE₂ advantage, of the ciphertext reduction. -/
theorem prct_le_lwe (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) :
    prctAdvantage (kg n nbar smp) (enc smp encode) adv
      ≤ lweAdvantage smp (keyRed smp encode adv true) + lweAdvantage smp (ctRed encode adv)
        + lweAdvantage smp (keyRed smp encode adv false) := by
  unfold prctAdvantage lweAdvantage
  rw [← (key_real smp encode adv true).evalDist_eq, ← (key_real smp encode adv false).evalDist_eq,
    (key_rand smp encode adv true).evalDist_eq, (key_rand smp encode adv false).evalDist_eq,
    (ct_real smp encode adv).evalDist_eq, (ct_rand smp encode adv).evalDist_eq]
  refine (Measure.boolDist_triangle _ 𝒟[unifExp smp encode adv true] _).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl
    ((Measure.boolDist_triangle _ 𝒟[unifExp smp encode adv false] _).trans ?_)
  rw [Measure.boolDist_comm 𝒟[unifExp smp encode adv false]]

/-- The IND-CPA experiment for message `b` is the pseudorandomness experiment of `cpaToPrct adv b`
with the real ciphertext. -/
theorem cpaExp_eq (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : CPAAdversary (PK q n nbar) Msg (CT q n nbar mbar)) (b : Bool) :
    cpaExp (kg n nbar smp) (enc smp encode) adv b
      = prctExp (kg n nbar smp) (enc smp encode) (cpaToPrct adv b) true := by
  simp only [cpaExp, prctExp, cpaToPrct, bind_assoc, pure_bind, ↓reduceIte]

/-- **IND-CPA of FrodoPKE from decision LWE.** The one-time IND-CPA advantage of `adv` is at most,
for each of its two messages, an LWE₁ advantage of the key reduction and an LWE₂ advantage of the
ciphertext reduction. -/
theorem cpa_le_lwe (smp : Str16 → ZMod q) (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : CPAAdversary (PK q n nbar) Msg (CT q n nbar mbar)) :
    cpaAdvantage (kg n nbar smp) (enc smp encode) adv
      ≤ lweAdvantage smp (keyRed smp encode (cpaToPrct adv true) true)
        + lweAdvantage smp (ctRed encode (cpaToPrct adv true))
        + lweAdvantage smp (ctRed encode (cpaToPrct adv false))
        + lweAdvantage smp (keyRed smp encode (cpaToPrct adv false) true) := by
  have hrnd : unifExp smp encode (cpaToPrct adv true) false
      = unifExp smp encode (cpaToPrct adv false) false := by
    simp only [unifExp, prctBody, cpaToPrct, bind_assoc, pure_bind, Bool.false_eq_true,
      ↓reduceIte]
  unfold cpaAdvantage lweAdvantage
  rw [cpaExp_eq, cpaExp_eq, ← (key_real smp encode _ true).evalDist_eq,
    ← (key_real smp encode _ true).evalDist_eq, (key_rand smp encode _ true).evalDist_eq,
    (key_rand smp encode _ true).evalDist_eq, (ct_real smp encode _).evalDist_eq,
    (ct_real smp encode _).evalDist_eq, (ct_rand smp encode _).evalDist_eq,
    (ct_rand smp encode _).evalDist_eq, hrnd]
  refine (Measure.boolDist_triangle _ 𝒟[unifExp smp encode (cpaToPrct adv true) true] _).trans ?_
  rw [add_assoc, add_assoc]
  refine add_le_add le_rfl ((Measure.boolDist_triangle _
    𝒟[unifExp smp encode (cpaToPrct adv false) false] _).trans (add_le_add le_rfl ?_))
  refine (Measure.boolDist_triangle _ 𝒟[unifExp smp encode (cpaToPrct adv false) true] _).trans ?_
  exact add_le_add (le_of_eq (Measure.boolDist_comm _ _)) (le_of_eq (Measure.boolDist_comm _ _))

end Hops

/-! ## Salted FrodoKEM on decision LWE -/

section Join

variable {q : ℕ} [NeZero q] {n nbar mbar : ℕ} {Msg Salt Seed Key : Type}
  [SampleableType Msg] [SampleableType Salt] [SampleableType Seed] [SampleableType Key]
  [DecidableEq Msg] [DecidableEq Salt] [DecidableEq Seed]

/-- The bound of `cpa_le_lwe`: four decision-LWE advantages, for the public key (`n` samples,
`nbar` secrets) and for the ciphertext (`n + nbar` samples, `mbar` secrets), one of each for
either message. -/
noncomputable def cpaLWE (smp : Str16 → ZMod q)
    (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : CPAAdversary (PK q n nbar) Msg (CT q n nbar mbar)) : ℝ≥0∞ :=
  lweAdvantage smp (keyRed smp encode (cpaToPrct adv true) true)
    + lweAdvantage smp (ctRed encode (cpaToPrct adv true))
    + lweAdvantage smp (ctRed encode (cpaToPrct adv false))
    + lweAdvantage smp (keyRed smp encode (cpaToPrct adv false) true)

/-- The bound of `prct_le_lwe`: three decision-LWE advantages, two for the public key and one
for the ciphertext. -/
noncomputable def prctLWE (smp : Str16 → ZMod q)
    (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (adv : PRCTAdversary (PK q n nbar) Msg (CT q n nbar mbar)) : ℝ≥0∞ :=
  lweAdvantage smp (keyRed smp encode adv true) + lweAdvantage smp (ctRed encode adv)
    + lweAdvantage smp (keyRed smp encode adv false)

set_option hygiene false in
/-- The IND-CCA adversary's oracles. -/
local notation "ASpec" =>
  advSpec (PK q n nbar) Msg Salt (CT q n nbar mbar) Seed (Coins n nbar mbar) Key

set_option hygiene false in
/-- The anonymity adversary's oracles. -/
local notation "NSpec" =>
  anoSpec (PK q n nbar) Msg Salt (CT q n nbar mbar) Seed (Coins n nbar mbar) Key

set_option hygiene false in
/-- The random oracle of salted FrodoKEM. -/
local notation "FSpec" =>
  foSpec (PK q n nbar) Msg Salt (CT q n nbar mbar) Seed (Coins n nbar mbar) Key

/-- **IND-CCA of salted FrodoKEM from decision LWE**, in the classical random oracle model.
`saltedFO_indcca` over FrodoPKE, with the spread `chiMax smp ^ (mbar * n)` of `enc_spread` and the
IND-CPA advantage of `cpaRed B` bounded by `cpa_le_lwe`. The correctness error `δ` is a
hypothesis. -/
theorem saltedFrodo_indcca [Fintype Msg] [Fintype Seed] (smp : Str16 → ZMod q)
    (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (decode : Matrix (Fin mbar) (Fin nbar) (ZMod q) → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) (kg n nbar smp) (enc smp encode)
      (dec decode)).IND_CCA_Adversary)
    (δ : ℝ≥0∞) (hδ : expCorrErr (enc smp encode) (dec decode) (kg n nbar smp) ≤ δ)
    (qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ : ℕ)
    (hG₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp ASpec _) (fun t => isG t = true) qG₁)
    (hG₂ : ∀ st cs K, IsQueryBoundP (B.postChallenge st cs K : OracleComp ASpec _)
      (fun t => isG t = true) qG₂)
    (hH₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp ASpec _) (fun t => isH t = true) qH₁)
    (hH₂ : ∀ st cs K, IsQueryBoundP (B.postChallenge st cs K : OracleComp ASpec _)
      (fun t => isH t = true) qH₂)
    (hD₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp ASpec _) (fun t => isD t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP (B.postChallenge st cs K : OracleComp ASpec _)
      (fun t => isD t = true) qD₂) :
    (saltedFO (kg n nbar smp) (enc smp encode) (dec decode)).IND_CCA_Advantage
        (ProbCompRuntime.rom FSpec) B
      ≤ 2 * (δ * ((qG₁ + 1 + qG₂ : ℕ) + (qD₁ + qD₂ : ℕ))
          + chiMax smp ^ (mbar * n) * (qD₁ + qD₂ : ℕ))
        + 2 * (cpaLWE smp encode (cpaRed (kg n nbar smp) (enc smp encode) (dec decode) B)
          + ((qG₁ + qG₂ : ℕ) : ℝ≥0∞) / Fintype.card Msg
          + ((qH₁ + qD₁ + (qH₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Seed) := by
  refine (saltedFO_indcca (kg n nbar smp) (enc smp encode) (dec decode) B δ
    (chiMax smp ^ (mbar * n)) hδ (fun kp _ u c => enc_spread smp encode kp.1 u c)
    qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ hG₁ hG₂ hH₁ hH₂ hD₁ hD₂).trans ?_
  gcongr
  exact cpa_le_lwe smp encode _

/-- **ANO-CCA of salted FrodoKEM from decision LWE**, in the classical random oracle model.
`saltedFO_ano_bound` over FrodoPKE, with the spread of `enc_spread`, and for each bit the IND-CPA
and pseudorandomness advantages of `cpaRed (redANOR b A)` and `prctRed (redANOR b A)` bounded by
`cpa_le_lwe` and `prct_le_lwe`. VCVio's key-revealing ANO-CCA game. The correctness error `δ` is a
hypothesis. -/
theorem saltedFrodo_ano [Fintype Msg] [Fintype Seed] (smp : Str16 → ZMod q)
    (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q))
    (decode : Matrix (Fin mbar) (Fin nbar) (ZMod q) → Msg)
    (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) (kg n nbar smp) (enc smp encode)
      (dec decode)).ANO_CCA_Adversary)
    (δ : ℝ≥0∞) (hδ : expCorrErr (enc smp encode) (dec decode) (kg n nbar smp) ≤ δ)
    (qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ : ℕ)
    (hG₁ : ∀ pk0 pk1, IsQueryBoundP (A.preChallenge pk0 pk1 : OracleComp NSpec _)
      (fun t => isGA t = true) qG₁)
    (hG₂ : ∀ st cs K, IsQueryBoundP (A.postChallenge st cs K : OracleComp NSpec _)
      (fun t => isGA t = true) qG₂)
    (hH₁ : ∀ pk0 pk1, IsQueryBoundP (A.preChallenge pk0 pk1 : OracleComp NSpec _)
      (fun t => isHA t = true) qH₁)
    (hH₂ : ∀ st cs K, IsQueryBoundP (A.postChallenge st cs K : OracleComp NSpec _)
      (fun t => isHA t = true) qH₂)
    (hD₁ : ∀ pk0 pk1, IsQueryBoundP (A.preChallenge pk0 pk1 : OracleComp NSpec _)
      (fun t => isDA t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP (A.postChallenge st cs K : OracleComp NSpec _)
      (fun t => isDA t = true) qD₂) :
    (saltedFO (kg n nbar smp) (enc smp encode) (dec decode)).ANO_CCA_Advantage
        (ProbCompRuntime.rom FSpec) A
      ≤ 6 * (δ * ((qG₁ + qD₁ + 1 + (qG₂ + qD₂) : ℕ) + (qD₁ + qD₂ : ℕ))
          + chiMax smp ^ (mbar * n) * (qD₁ + qD₂ : ℕ))
        + 2 * (δ * ((qG₁ + qD₁ + (qG₂ + qD₂) : ℕ) + (qD₁ + qD₂ : ℕ))
          + chiMax smp ^ (mbar * n) * (qD₁ + qD₂ : ℕ))
        + 6 * (((qG₁ + qD₁ + (qG₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Msg
          + ((qH₁ + qD₁ + qD₁ + (qH₂ + qD₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Seed)
        + (3 * cpaLWE smp encode (cpaRed (kg n nbar smp) (enc smp encode) (dec decode)
            (AnoROM.redANOR (saltedFO (kg n nbar smp) (enc smp encode) (dec decode)) true A))
          + prctLWE smp encode (prctRed (kg n nbar smp) (enc smp encode) (dec decode)
            (AnoROM.redANOR (saltedFO (kg n nbar smp) (enc smp encode) (dec decode)) true A)))
        + (3 * cpaLWE smp encode (cpaRed (kg n nbar smp) (enc smp encode) (dec decode)
            (AnoROM.redANOR (saltedFO (kg n nbar smp) (enc smp encode) (dec decode)) false A))
          + prctLWE smp encode (prctRed (kg n nbar smp) (enc smp encode) (dec decode)
            (AnoROM.redANOR (saltedFO (kg n nbar smp) (enc smp encode) (dec decode)) false A)))
    := by
  refine (saltedFO_ano_bound (kg n nbar smp) (enc smp encode) (dec decode) A δ
    (chiMax smp ^ (mbar * n)) hδ (fun kp _ u c => enc_spread smp encode kp.1 u c)
    qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ hG₁ hG₂ hH₁ hH₂ hD₁ hD₂).trans ?_
  gcongr
  · exact cpa_le_lwe smp encode _
  · exact prct_le_lwe smp encode _
  · exact cpa_le_lwe smp encode _
  · exact prct_le_lwe smp encode _

end Join

end FrodoPKE

end PQSAP
