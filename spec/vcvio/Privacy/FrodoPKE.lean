/-
Privacy/FrodoPKE.lean -- FrodoPKE over the integers mod `q`, the decision-LWE game it rests on,
and the spread of its encryption.

FrodoPKE as `spec/kem/KemSpec/Frodo.lean` writes it (`keyGenInternal`, `encryptFrom`, `decaps`),
over `ZMod q` with dimensions `n`, `nbar` and `mbar` (FrodoKEM: `q = 2^D`, `nbar = mbar = 8`):

  Key generation draws `A` (`n × n`), and `S`, `E` (`n × nbar`) from `χ`; `B = A S + E`.
  The public key is `(A, B)` and the secret key `S`.
  Encryption of `m` with coins `r` draws `S'`, `E'` (`mbar × n`) and `E''` (`mbar × nbar`)
  from `χ` and returns `(B', C) = (S' A + E', S' B + E'' + Encode m)`.
  Decryption returns `Decode (C - B' S)`.

The error distribution `χ` is the image of a uniform 16-bit string (`Str16`, the specification's
`r^(i)` as a number) under a sampler `smp : Str16 → ZMod q`, applied entrywise; the coins of
key generation and encryption are those strings. The sampler is a parameter: FrodoKEM's is
`Sample` with its table `T_X` (`KemSpec.Frodo.sample`, read mod `q`), and nothing here depends
on which function it is. The message space and `Encode`, `Decode` are parameters too
(`encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q)`, `decode` back); no property of either
is used, except that `Decode` enters the correctness error, which stays a hypothesis. Key
generation draws the strings for `S` in the shape `n × nbar`, where the specification draws them
for `Sᵀ`; the distribution is the same.

The algorithms have the shape `(kgP, enc, dec)` of `SaltedFO.saltedFO`: `kg n nbar smp`,
`enc smp encode` and `dec decode`.

Decision LWE (`lweReal`, `lweRand`, `lweExp`, `lweAdvantage`): for index types `κ`, `μ`, `ν`,
tell `(A, S A + E)` from `(A, U)`, with `A` uniform `κ × μ`, `S` (`ν × κ`) and `E` (`ν × μ`) from
`χ`, and `U` uniform. The secret multiplies on the left: there are `|ν|` secrets of dimension
`|κ|` and `|μ|` samples. It has the shape of VCVio's `NoisyLearning` decision game (a real and a
random experiment, the advantage the distance between their probabilities of `true`); VCVio's
`matrixProblem` draws one uniform secret vector, and here the secrets are a matrix drawn from `χ`,
as in FrodoKEM's argument. `FrodoLWE.lean` uses the game at `(κ, μ, ν) = (n, n, nbar)` for the
public key and at `(n, n + nbar, mbar)` for the ciphertext.

PROVED (`enc_spread`): for every public key, message and ciphertext, encrypting the message with
uniform coins gives the ciphertext with probability at most `chiMax smp ^ (mbar * n)`, where
`chiMax smp` is `χ`'s largest probability: `B' = S' A + E'` fixes `E'` once `S'` is drawn, and
`E'` has `mbar * n` independent entries.

Computed, not proved here: with `smp` FrodoKEM-640's `Sample`, the largest probability is that of
0, `2 * (T_X(0) + 1) / 2^16 = 9288/65536 ≈ 0.1417` (counted over the 65536 inputs), so the
spread is at most `(9288/65536)^5120 ≈ 2^-14432`.

Simplifications of the model: `A` is uniform, where FrodoKEM expands it from `seedA` with AES128
or SHAKE128 (FrodoKEM's own security argument treats that expansion as ideal); the sampler is
a parameter; matrices are over `ZMod q` and not packed into bytes.

NOT PROVED here: the correctness error of FrodoPKE (a hypothesis wherever it enters) and the
hardness of LWE (its advantages appear as terms).
-/
import Privacy.FOTools

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace FrodoPKE

/-- A 16-bit string, as the number it encodes: the input of FrodoKEM's sampler. -/
abbrev Str16 := Fin 65536

/-! ## The scheme -/

section Scheme

variable {q : ℕ} [NeZero q] {Msg : Type}

/-- The public key `(A, B)`, with `A` of size `n × n` and `B` of size `n × nbar`. -/
abbrev PK (q n nbar : ℕ) := Matrix (Fin n) (Fin n) (ZMod q) × Matrix (Fin n) (Fin nbar) (ZMod q)

/-- The secret key `S`, of size `n × nbar`. -/
abbrev SK (q n nbar : ℕ) := Matrix (Fin n) (Fin nbar) (ZMod q)

/-- The ciphertext `(B', C)`, with `B'` of size `mbar × n` and `C` of size `mbar × nbar`. -/
abbrev CT (q n nbar mbar : ℕ) :=
  Matrix (Fin mbar) (Fin n) (ZMod q) × Matrix (Fin mbar) (Fin nbar) (ZMod q)

/-- The coins of encryption: the 16-bit strings that the sampler maps to `S'`, `E'` and `E''`. -/
abbrev Coins (n nbar mbar : ℕ) :=
  Matrix (Fin mbar) (Fin n) Str16 × Matrix (Fin mbar) (Fin n) Str16
    × Matrix (Fin mbar) (Fin nbar) Str16

/-- Equality of public keys is decidable (a named instance keeps the instance terms that
contain it small). -/
instance instDecidableEqPK (q n nbar : ℕ) : DecidableEq (PK q n nbar) :=
  inferInstanceAs
    (DecidableEq (Matrix (Fin n) (Fin n) (ZMod q) × Matrix (Fin n) (Fin nbar) (ZMod q)))

/-- Equality of ciphertexts is decidable. -/
instance instDecidableEqCT (q n nbar mbar : ℕ) : DecidableEq (CT q n nbar mbar) :=
  inferInstanceAs
    (DecidableEq (Matrix (Fin mbar) (Fin n) (ZMod q) × Matrix (Fin mbar) (Fin nbar) (ZMod q)))

/-- Key generation: `A` uniform, `S` and `E` sampled entrywise from uniform 16-bit strings,
`B = A S + E`. -/
def kg (n nbar : ℕ) (smp : Str16 → ZMod q) : ProbComp (PK q n nbar × SK q n nbar) := do
  let A ← $ᵗ Matrix (Fin n) (Fin n) (ZMod q)
  let rS ← $ᵗ Matrix (Fin n) (Fin nbar) Str16
  let rE ← $ᵗ Matrix (Fin n) (Fin nbar) Str16
  return ((A, A * rS.map smp + rE.map smp), rS.map smp)

/-- Encryption with explicit coins: `(B', C) = (S' A + E', S' B + E'' + Encode m)`. -/
def enc {n nbar mbar : ℕ} (smp : Str16 → ZMod q)
    (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q)) (pk : PK q n nbar) (m : Msg)
    (r : Coins n nbar mbar) : CT q n nbar mbar :=
  (r.1.map smp * pk.1 + r.2.1.map smp, r.1.map smp * pk.2 + r.2.2.map smp + encode m)

/-- Decryption: `Decode (C - B' S)`. -/
def dec {n nbar mbar : ℕ} (decode : Matrix (Fin mbar) (Fin nbar) (ZMod q) → Msg)
    (S : SK q n nbar) (c : CT q n nbar mbar) : Msg :=
  decode (c.2 - c.1 * S)

end Scheme

/-! ## Decision LWE -/

section LWE

variable {q : ℕ} [NeZero q] {κ μ ν : Type} [FinEnum κ] [FinEnum μ] [FinEnum ν] [Fintype κ]

/-- An adversary against decision LWE: a guess from `(A, Y)`. -/
abbrev LWEAdversary (q : ℕ) (κ μ ν : Type) :=
  Matrix κ μ (ZMod q) × Matrix ν μ (ZMod q) → ProbComp Bool

/-- LWE samples `(A, S A + E)`: `A` uniform `κ × μ`, `S` (`ν × κ`) and `E` (`ν × μ`) sampled
entrywise from uniform 16-bit strings. -/
def lweReal (smp : Str16 → ZMod q) : ProbComp (Matrix κ μ (ZMod q) × Matrix ν μ (ZMod q)) := do
  let A ← $ᵗ Matrix κ μ (ZMod q)
  let rS ← $ᵗ Matrix ν κ Str16
  let rE ← $ᵗ Matrix ν μ Str16
  return (A, rS.map smp * A + rE.map smp)

/-- Uniform samples `(A, U)`. -/
def lweRand : ProbComp (Matrix κ μ (ZMod q) × Matrix ν μ (ZMod q)) := do
  let A ← $ᵗ Matrix κ μ (ZMod q)
  let U ← $ᵗ Matrix ν μ (ZMod q)
  return (A, U)

/-- The decision-LWE experiment: the adversary's guess on LWE samples if `real`, on uniform
samples otherwise. -/
def lweExp (smp : Str16 → ZMod q) (D : LWEAdversary q κ μ ν) (real : Bool) : ProbComp Bool := do
  let x ← if real then lweReal smp else lweRand
  D x

/-- The decision-LWE advantage: the distance between the experiments' probabilities of
`true`. -/
noncomputable def lweAdvantage (smp : Str16 → ZMod q) (D : LWEAdversary q κ μ ν) : ℝ≥0∞ :=
  𝒟[lweExp smp D true].boolDist 𝒟[lweExp smp D false]

end LWE

/-! ## The spread of encryption -/

section Spread

variable {q : ℕ} {Msg : Type}

/-- `χ`'s largest probability: the largest probability that the sampler maps a uniform 16-bit
string to a given value. -/
noncomputable def chiMax (smp : Str16 → ZMod q) : ℝ≥0∞ :=
  ⨆ x : ZMod q, Pr{let w ← $ᵗ Str16}[smp w = x]

/-- A matrix of `a * b` entries sampled independently from `χ` equals a given matrix with
probability at most `chiMax smp ^ (a * b)`. -/
theorem entries_le {a b : ℕ} (smp : Str16 → ZMod q) (M : Matrix (Fin a) (Fin b) (ZMod q)) :
    Pr{let r ← $ᵗ Matrix (Fin a) (Fin b) Str16}[r.map smp = M] ≤ chiMax smp ^ (a * b) := by
  classical
  rw [← SampleableType.prEvent_uniformSample_equiv (Matrix.of : (Fin a → Fin b → Str16) ≃ _),
    SampleableType.prEvent_uniformSample]
  have hset : Finset.univ.filter (fun r : Fin a → Fin b → Str16 => (Matrix.of r).map smp = M)
      = Fintype.piFinset (fun i => Fintype.piFinset
          (fun j => Finset.univ.filter (fun w : Str16 => smp w = M i j))) := by
    ext r
    simp [Fintype.mem_piFinset, ← Matrix.ext_iff]
  rw [hset, Fintype.card_piFinset]
  simp only [Fintype.card_piFinset]
  have hW : (Fintype.card Str16 : ℝ≥0∞) ≠ 0 := by simp
  have hW' : (Fintype.card Str16 : ℝ≥0∞) ≠ ⊤ := by simp
  have hij : ∀ i j, ((Finset.univ.filter (fun w : Str16 => smp w = M i j)).card : ℝ≥0∞)
      ≤ chiMax smp * Fintype.card Str16 := by
    intro i j
    rw [← ENNReal.div_le_iff hW hW', ← SampleableType.prEvent_uniformSample]
    exact le_iSup (fun x : ZMod q => Pr{let w ← $ᵗ Str16}[smp w = x]) (M i j)
  have hcard : (Fintype.card (Fin a → Fin b → Str16) : ℝ≥0∞)
      = (Fintype.card Str16 : ℝ≥0∞) ^ (a * b) := by
    simp [← pow_mul, mul_comm]
  rw [hcard]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← mul_pow]
  push_cast
  calc ∏ i : Fin a, ∏ j : Fin b,
        ((Finset.univ.filter (fun w : Str16 => smp w = M i j)).card : ℝ≥0∞)
      ≤ ∏ _i : Fin a, ∏ _j : Fin b, chiMax smp * Fintype.card Str16 :=
        Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun j _ => hij i j
    _ = (chiMax smp * Fintype.card Str16) ^ (a * b) := by
        simp [Finset.prod_const, ← pow_mul, mul_comm]

/-- **The spread of FrodoPKE's encryption.** For every public key, message and ciphertext,
encrypting the message with uniform coins gives the ciphertext with probability at most
`chiMax smp ^ (mbar * n)`: the first component `S' A + E'` fixes `E'` once `S'` is drawn. -/
theorem enc_spread {n nbar mbar : ℕ} (smp : Str16 → ZMod q)
    (encode : Msg → Matrix (Fin mbar) (Fin nbar) (ZMod q)) (pk : PK q n nbar) (m : Msg)
    (c : CT q n nbar mbar) :
    Pr{let r ← $ᵗ Coins n nbar mbar}[enc smp encode pk m r = c] ≤ chiMax smp ^ (mbar * n) := by
  refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst _ fun rS => ?_
  refine SampleableType.prEvent_uniformSample_prod_le_of_forall_snd _ fun rE2 => ?_
  refine (prEvent_mono_of_support _ _ (fun rE1 => rE1.map smp = c.1 - rS.map smp * pk.1)
    fun rE1 _ h => ?_).trans (entries_le smp _)
  rw [← h]
  simp [enc]

end Spread

end FrodoPKE

end PQSAP
