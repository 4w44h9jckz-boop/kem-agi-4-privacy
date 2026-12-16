/-
Privacy/SaltedFOANO.lean -- ciphertext-only and key-revealing anonymity of `saltedFO` in the
classical random oracle model, from the encryption's pseudorandom ciphertexts, IND-CPA,
`δ`-correctness and `γ`-spread.

PROVED (`saltedFO_wano`): let the encryption `(kgP, enc, dec)` be `δ`-correct and `γ`-spread as
in `saltedFO_indcca`, and let the anonymity adversary `A`'s first phase make at most `qG₁`, `qH₁`
and `qD₁` queries to the first oracle, the second oracle and decapsulation (under either key),
and its second phase at most `qG₂`, `qH₂` and `qD₂`, whatever their inputs. With the oracle
lazily sampled, writing `qG = qG₁ + qD₁ + qG₂ + qD₂`, `qD = qD₁ + qD₂` and
`qH = qH₁ + 2 * qD₁ + qH₂ + 2 * qD₂`,

  wANO(A) ≤ 2 * (δ * (qG + 1 + qD) + γ * qD) + 2 * (δ * (qG + qD) + γ * qD)
          + 2 * (qG / |Msg| + qH / |Seed|)
          + sum over b of (IND-CPA(cpaRed (redANOR b A)) + PRCT(prctRed (redANOR b A))).

PRCT is the advantage against the encryption's ciphertext pseudorandomness (`prctExp`,
`prctAdvantage`): the adversary chooses a message from the public key and tells its encryption
with uniform coins from a uniform ciphertext. `prctRed B` is a reduction that runs `B` with the
oracle simulated and decapsulation answered from the oracle's table, never using the secret key.
`cpa_le_prct` bounds IND-CPA by two PRCT advantages, so the bound also follows from pseudorandom
ciphertexts, `δ` and `γ` alone.

PROVED (`saltedFO_ano_bound`): VCVio's key-revealing ANO-CCA advantage of `A` against `saltedFO`
is at most `6 * (δ * (qG + 1 + qD) + γ * qD) + 2 * (δ * (qG + qD) + γ * qD)
+ 6 * (qG / |Msg| + qH / |Seed|)`, plus, for each `b`, three times the IND-CPA advantage of
`cpaRed (redANOR b A)` and the PRCT advantage of `prctRed (redANOR b A)`. It is `saltedFO_ano`
with its two IND-CCA terms bounded by `saltedFO_indcca`, at the query bounds of `redANOR b A`
that `red_boundG`, `red_boundH` and `red_boundD` derive from `A`'s.

The route:
- `hopR` (`AnoROM.lean`) makes each fixed-bit game of ciphertext-only anonymity the IND-CCA game
  with a uniform key against `redANOR b A`, whose challenge key is key `b` and which decapsulates
  under the other key itself.
- `rnd_hop`: for any IND-CCA adversary `B`, that game is close to the same game against `rndFO`,
  `saltedFO` with a uniform challenge ciphertext and salt. The steps are the decapsulation
  simulation for each game (`decaps_sim_kg`), the fresh-challenge hop and its bad event from the
  IND-CCA proof (`sf_hop`, `badF_le`), and the fresh challenge's ciphertext made uniform by
  `prctRed B` (`prct_real`, `prct_rnd`).
- `anoExp_rnd`: against `rndFO` the anonymity game does not depend on the bit, so the two
  uniform-challenge games are equal (`hopR` again, with `redANOR_rnd`).

No collision between the two public keys enters: each hop is about one key, and the other key's
decapsulation stays inside the adversary `redANOR b A`. The model is `SaltedFO.lean`'s. Not
covered: the quantum random oracle model, the correctness of `saltedFO`, and LWE-based proofs of
the encryption's properties, which are hypotheses here.
-/
import Privacy.SaltedFOCCA

open OracleComp OracleSpec ENNReal MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PQSAP

namespace SaltedFO

section ANO

variable {PK SK Msg Coins C Salt Seed Key : Type} [SampleableType Msg] [SampleableType Salt]
  [SampleableType Coins] [SampleableType Seed] [SampleableType Key] [SampleableType C]
  [DecidableEq PK] [DecidableEq Msg] [DecidableEq Salt] [DecidableEq C] [DecidableEq Seed]

set_option hygiene false in
/-- The random oracle model's handler. -/
local notation "ROM" => (foSpec PK Msg Salt C Seed Coins Key).romImpl

/-! ## The KEM with a uniform challenge -/

/-- `saltedFO` with its encapsulation replaced by a uniform ciphertext, a uniform salt and a
uniform key, whatever the public key. Key generation and decapsulation are `saltedFO`'s. -/
noncomputable def rndFO (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) :
    KEMScheme (OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key)) Key PK
      (SK × PK × Seed) (C × Salt) where
  keygen := (saltedFO kgP enc dec).keygen
  encaps _ := liftM (do
    let salt ← $ᵗ Salt
    let c ← $ᵗ C
    let k ← $ᵗ Key
    return ((c, salt), k) : ProbComp _)
  decaps := (saltedFO kgP enc dec).decaps

/-- An IND-CCA adversary against `saltedFO` is one against `rndFO`: the oracles are the same. -/
def toRndI {kgP : ProbComp (PK × SK)} {enc : PK → Msg → Coins → C} {dec : SK → C → Msg}
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary) :
    (rndFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary :=
  ⟨B.State, B.preChallenge, B.postChallenge⟩

/-- An anonymity adversary against `saltedFO` is one against `rndFO`. -/
def toRndA {kgP : ProbComp (PK × SK)} {enc : PK → Msg → Coins → C} {dec : SK → C → Msg}
    (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary) :
    (rndFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary :=
  ⟨A.State, A.preChallenge, A.postChallenge⟩

/-- The reduction to IND-CCA builds the same adversary for both KEMs. -/
theorem redANOR_rnd (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) (b : Bool)
    (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary) :
    AnoROM.redANOR (rndFO kgP enc dec) b (toRndA A)
      = toRndI (AnoROM.redANOR (saltedFO kgP enc dec) b A) := rfl

/-- With a uniform challenge, the anonymity game does not depend on the hidden bit. -/
theorem anoExp_rnd (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (A : (rndFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary) :
    AnoROM.anoExpR (rndFO kgP enc dec) A false true
      = AnoROM.anoExpR (rndFO kgP enc dec) A false false := rfl

/-! ## The game with a uniform challenge as one program -/

/-- The IND-CCA game of `rndFO` with a uniform key, after key generation, as one program over
the adversary's oracles. -/
noncomputable def gameR (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (pk : PK) : OracleComp (advSpec PK Msg Salt C Seed Coins Key) Bool := do
  let st ← (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) B.State)
  let e ← AnoROM.liftL (C := C × Salt) (K := Key) ((rndFO kgP enc dec).encaps pk)
  let kR ← AnoROM.liftL (C := C × Salt) (K := Key)
    (liftM ($ᵗ Key) : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) Key)
  simulateQ (refuse e.1) (B.postChallenge st e.1 kR)

/-- **The uniform-challenge game as one program.** VCVio's IND-CCA game of `rndFO` against `B`
with a uniform key, run in the random oracle model, is key generation followed by `gameR` with
decapsulation by the secret key. -/
theorem indExp_runR (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary) :
    (simulateQ ROM (AnoROM.indExpR (rndFO kgP enc dec) (toRndI B) false)).run' ∅
      = (kgP >>= fun kp => ($ᵗ Seed) >>= fun s =>
          (simulateQ (realImpl enc dec kp.2 kp.1 s) (gameR kgP enc dec B kp.1)).run' ∅ :
            ProbComp Bool) := by
  unfold AnoROM.indExpR
  rw [show (rndFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).keygen = liftM (do
    let kp ← kgP
    let s ← $ᵗ Seed
    return (kp.1, (kp.2, kp.1, s)) : ProbComp _) from rfl, AnoROM.run'_liftM_bind]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun kp => bind_congr fun s => ?_
  congr 1
  simp only [simulateQ_bind]
  erw [pre_compose kgP enc dec kp.2 kp.1 s]
  conv_rhs => unfold gameR; erw [simulateQ_bind]
  simp only [simulateQ_bind, realImpl_liftL]
  refine bind_congr fun st => bind_congr fun e => bind_congr fun kR => ?_
  erw [post_compose kgP enc dec kp.2 kp.1 s]
  exact (refuse_real enc dec kp.2 kp.1 s e.1 _).symm

/-- The uniform-challenge game with decapsulation from the table. -/
theorem sr_run (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (pk : PK) (s : Seed) :
    (simulateQ (simImpl enc pk s) (gameR kgP enc dec B pk)).run' ∅
      = preRun kgP enc dec B pk s >>= fun z => (do
          let salt ← $ᵗ Salt
          let c ← $ᵗ C
          let _k ← $ᵗ Key
          let kR ← $ᵗ Key
          (simulateQ (postImpl enc pk s (c, salt)) (B.postChallenge z.1 (c, salt) kR)).run'
            z.2) := by
  conv_lhs => unfold gameR; erw [simulateQ_bind]
  simp only [simulateQ_bind, simImpl_liftL, StateT.run'_eq, StateT.run_bind, map_bind, preRun]
  refine bind_congr fun z => ?_
  simp only [rndFO, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, bind_assoc, pure_bind,
    map_bind]
  refine bind_congr fun salt => bind_congr fun c => bind_congr fun k => bind_congr fun kR => ?_
  exact congrArg (fun m => Prod.fst <$> StateT.run m z.2) (refuse_sim enc pk s _ _)

/-! ## Query bounds of the uniform-challenge game -/

theorem gameR_bound (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (pk : PK) (P : (advSpec PK Msg Salt C Seed Coins Key).Domain → Prop) [DecidablePred P]
    (n₁ n₂ : ℕ)
    (h₁ : IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      P n₁)
    (h₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _) P n₂)
    (hE : ∀ {α : Type} (oa : ProbComp α), IsQueryBoundP
      (liftM oa : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) α)
      (fun t => P (.inl t)) 0) :
    IsQueryBoundP (gameR kgP enc dec B pk) P (n₁ + n₂) := by
  unfold gameR
  refine isQueryBoundP_bind_le h₁ (m := n₂) (fun st _ => ?_) le_rfl
  refine isQueryBoundP_bind_le (liftL_bound P _ 0 (hE _)) (m := n₂) (fun e _ => ?_) (by omega)
  refine isQueryBoundP_bind_le (liftL_bound P _ 0 (hE _)) (m := n₂) (fun kR _ => ?_) (by omega)
  have := IsQueryBoundP.simulateQ_of_step_le (cost := 1) (impl := refuse e.1)
    (h₂ st e.1 kR)
    (fun t ht => by simpa [ht] using refuse_step e.1 P t)
    (fun t ht => by simpa [ht] using refuse_step e.1 P t)
  rw [mul_one] at this
  exact this

/-- The uniform-challenge game as one program makes at most `qG₁ + qG₂` queries to the first
oracle. -/
theorem gameR_boundG (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (pk : PK) (qG₁ qG₂ : ℕ)
    (hG₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) qG₁)
    (hG₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) qG₂) :
    IsQueryBoundP (gameR kgP enc dec B pk) (fun t => isG t = true) (qG₁ + qG₂) :=
  gameR_bound kgP enc dec B pk _ qG₁ qG₂ (hG₁ pk) hG₂ fun oa => liftM_bound_isG oa

/-- The uniform-challenge game as one program makes at most `qD₁ + qD₂` decapsulation
queries. -/
theorem gameR_boundD (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (pk : PK) (qD₁ qD₂ : ℕ)
    (hD₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isD t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isD t = true) qD₂) :
    IsQueryBoundP (gameR kgP enc dec B pk) (fun t => isD t = true) (qD₁ + qD₂) :=
  gameR_bound kgP enc dec B pk _ qD₁ qD₂ (hD₁ pk) hD₂ fun oa =>
    (isQueryBoundP_false _).of_imp fun t ht => by simp [isD] at ht

/-! ## Pseudorandom ciphertexts -/

/-- An adversary against the pseudorandomness of the encryption's ciphertexts, in the shape of
`CPAAdversary`: it chooses a message from the public key, then guesses from a ciphertext. -/
structure PRCTAdversary (PK Msg C : Type) where
  /-- The state carried from the first phase to the second. -/
  State : Type
  /-- The message and a state, from the public key. -/
  chooseMessage : PK → ProbComp (Msg × State)
  /-- The guess, from the state and the ciphertext. -/
  distinguish : State → C → ProbComp Bool

/-- The ciphertext pseudorandomness experiment of `(kgP, enc)`: with `real` the ciphertext
encrypts the adversary's message with uniform coins, otherwise it is a uniform ciphertext. -/
noncomputable def prctExp (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (A : PRCTAdversary PK Msg C) (real : Bool) : ProbComp Bool := do
  let kp ← kgP
  let m ← A.chooseMessage kp.1
  let c ← if real then (do let r ← $ᵗ Coins; return enc kp.1 m.1 r) else $ᵗ C
  A.distinguish m.2 c

/-- The ciphertext pseudorandomness advantage: the distance between the experiments'
probabilities of `true`. -/
noncomputable def prctAdvantage (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (A : PRCTAdversary PK Msg C) : ℝ≥0∞ :=
  𝒟[prctExp kgP enc A true].boolDist 𝒟[prctExp kgP enc A false]

/-- The IND-CPA adversary as a ciphertext pseudorandomness adversary that chooses its first
message (`i`) or its second. -/
def cpaToPrct (A : CPAAdversary PK Msg C) (i : Bool) : PRCTAdversary PK Msg C where
  State := A.State
  chooseMessage pk := do
    let m ← A.chooseMessages pk
    return (if i then m.1 else m.2.1, m.2.2)
  distinguish := A.distinguish

/-- **Pseudorandom ciphertexts give IND-CPA.** The one-time IND-CPA advantage of `A` is at most
the sum of the ciphertext pseudorandomness advantages of `cpaToPrct A true` and
`cpaToPrct A false`. -/
theorem cpa_le_prct (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (A : CPAAdversary PK Msg C) :
    cpaAdvantage kgP enc A
      ≤ prctAdvantage kgP enc (cpaToPrct A true) + prctAdvantage kgP enc (cpaToPrct A false) := by
  have hreal : ∀ i, cpaExp kgP enc A i = prctExp kgP enc (cpaToPrct A i) true := by
    intro i
    simp only [cpaExp, prctExp, cpaToPrct, bind_assoc, pure_bind, ↓reduceIte]
  have hrnd : prctExp kgP enc (cpaToPrct A true) false
      = prctExp kgP enc (cpaToPrct A false) false := by
    simp only [prctExp, cpaToPrct, bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
  unfold cpaAdvantage prctAdvantage
  rw [hreal, hreal]
  refine (Measure.boolDist_triangle _ 𝒟[prctExp kgP enc (cpaToPrct A true) false] _).trans
    (add_le_add le_rfl ?_)
  rw [hrnd, Measure.boolDist_comm]

/-- **The reduction to ciphertext pseudorandomness.** It draws a rejection seed and runs the
first phase with the random oracle simulated and decapsulation from the table, then chooses a
uniform message and a uniform salt. On the ciphertext `c` it runs the second phase on
`(c, salt)` with a uniform key, the oracle simulated and decapsulation from the table, and
returns the guess. It never uses the secret key. -/
noncomputable def prctRed (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary) :
    PRCTAdversary PK Msg C where
  State := PK × Seed × (B.State × Cache PK Msg Salt C Seed Coins Key) × Salt
  chooseMessage pk := do
    let s ← $ᵗ Seed
    let z ← preRun kgP enc dec B pk s
    let u ← $ᵗ Msg
    let salt ← $ᵗ Salt
    return (u, (pk, s, z, salt))
  distinguish st c := do
    let K ← $ᵗ Key
    (simulateQ (postImpl enc st.1 st.2.1 (c, st.2.2.2))
      (B.postChallenge st.2.2.1.1 (c, st.2.2.2) K)).run' st.2.2.1.2

/-- With the real ciphertext, the reduction's experiment is the fresh game's output. -/
theorem prct_real (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary) :
    ((fun x => x.2.1.1) <$> fGame kgP enc dec B) =ᵈ prctExp kgP enc (prctRed kgP enc dec B) true := by
  unfold fGame chalF prctExp prctRed
  simp only [map_bind, map_pure, bind_assoc, pure_bind, ↓reduceIte]
  refine FOTools.bindD_support _ fun kp _ => ?_
  refine FOTools.bindD_support _ fun s _ => ?_
  refine FOTools.bindD_support _ fun z _ => ?_
  refine FOTools.bindD_support _ fun u _ => ?_
  refine FOTools.bindD_support _ fun salt _ => ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_assoc, pure_bind]
  refine FOTools.bindD_support _ fun r _ => ?_
  refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
  refine FOTools.bindD_support _ fun K _ => ?_
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  exact EvalDistEq.rfl

/-- With a uniform ciphertext, the reduction's experiment is the uniform-challenge game with
decapsulation from the table. -/
theorem prct_rnd (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary) :
    (kgP >>= fun kp => ($ᵗ Seed) >>= fun s =>
        (simulateQ (simImpl enc kp.1 s) (gameR kgP enc dec B kp.1)).run' ∅ : ProbComp Bool)
      =ᵈ prctExp kgP enc (prctRed kgP enc dec B) false := by
  unfold prctExp prctRed
  simp only [sr_run, bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine FOTools.bindD_support _ fun kp _ => ?_
  refine FOTools.bindD_support _ fun s _ => ?_
  refine FOTools.bindD_support _ fun z _ => ?_
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_const _ _).symm
  refine FOTools.bindD_support _ fun salt _ => ?_
  refine FOTools.bindD_support _ fun c _ => ?_
  exact OracleComp.EvalDistEq.bind_const _ _

/-! ## The challenge made uniform, for one key -/

/-- **The challenge made uniform.** For an IND-CCA adversary `B` against `saltedFO` with the
query bounds of `saltedFO_indcca`, the game with a uniform key and `saltedFO`'s challenge and the
game with a uniform key and a uniform challenge (`rndFO`) are within the decapsulation
simulation's term for each game, the fresh game's bad event as bounded by `badF_le`, and the
ciphertext pseudorandomness advantage of `prctRed B`. -/
theorem rnd_hop [Fintype Msg] [Fintype Seed] (kgP : ProbComp (PK × SK))
    (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (δ γ : ℝ≥0∞) (hδ : expCorrErr enc dec kgP ≤ δ)
    (hγ : ∀ kp ∈ support kgP, ∀ u c, Pr{let r ← $ᵗ Coins}[enc kp.1 u r = c] ≤ γ)
    (qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ : ℕ)
    (hG₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) qG₁)
    (hG₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) qG₂)
    (hH₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isH t = true) qH₁)
    (hH₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isH t = true) qH₂)
    (hD₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isD t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isD t = true) qD₂) :
    𝒟[(simulateQ ROM (AnoROM.indExpR (saltedFO kgP enc dec) B false)).run' ∅].boolDist
        𝒟[(simulateQ ROM (AnoROM.indExpR (rndFO kgP enc dec) (toRndI B) false)).run' ∅]
      ≤ (δ * ((qG₁ + 1 + qG₂ : ℕ) + (qD₁ + qD₂ : ℕ)) + γ * (qD₁ + qD₂ : ℕ))
        + (cpaAdvantage kgP enc (cpaRed kgP enc dec B)
          + ((qG₁ + qG₂ : ℕ) : ℝ≥0∞) / Fintype.card Msg
          + ((qH₁ + qD₁ + (qH₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Seed)
        + prctAdvantage kgP enc (prctRed kgP enc dec B)
        + (δ * ((qG₁ + qG₂ : ℕ) + (qD₁ + qD₂ : ℕ)) + γ * (qD₁ + qD₂ : ℕ)) := by
  rw [indExp_run, indExp_runR]
  have hD0 := (decaps_sim_kg enc dec kgP γ hγ (gameP kgP enc dec B false) (qG₁ + 1 + qG₂)
    (qD₁ + qD₂) (fun pk => gameP_boundG kgP enc dec B false pk qG₁ qG₂ hG₁ hG₂)
    (fun pk => gameP_boundD kgP enc dec B false pk qD₁ qD₂ hD₁ hD₂)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hδ (by positivity)) le_rfl)
  have hD1 := (decaps_sim_kg enc dec kgP γ hγ (gameR kgP enc dec B) (qG₁ + qG₂) (qD₁ + qD₂)
    (fun pk => gameR_boundG kgP enc dec B pk qG₁ qG₂ hG₁ hG₂)
    (fun pk => gameR_boundD kgP enc dec B pk qD₁ qD₂ hD₁ hD₂)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hδ (by positivity)) le_rfl)
  have hS := (sf_hop kgP enc dec B false).trans
    (badF_le kgP enc dec B qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ hG₁ hG₂ hH₁ hH₂ hD₁ hD₂)
  have hR := (prct_real kgP enc dec B).evalDist_eq
  have hN := (prct_rnd kgP enc dec B).evalDist_eq
  let R0 : ProbComp Bool := do
    let kp ← kgP
    let s ← $ᵗ Seed
    (simulateQ (realImpl enc dec kp.2 kp.1 s) (gameP kgP enc dec B false kp.1)).run' ∅
  let S0 : ProbComp Bool := do
    let kp ← kgP
    let s ← $ᵗ Seed
    (simulateQ (simImpl enc kp.1 s) (gameP kgP enc dec B false kp.1)).run' ∅
  let R1 : ProbComp Bool := do
    let kp ← kgP
    let s ← $ᵗ Seed
    (simulateQ (realImpl enc dec kp.2 kp.1 s) (gameR kgP enc dec B kp.1)).run' ∅
  let S1 : ProbComp Bool := do
    let kp ← kgP
    let s ← $ᵗ Seed
    (simulateQ (simImpl enc kp.1 s) (gameR kgP enc dec B kp.1)).run' ∅
  let F := (fun x => x.2.1.1) <$> fGame kgP enc dec B
  calc 𝒟[R0].boolDist 𝒟[R1]
      ≤ 𝒟[R0].boolDist 𝒟[S0] + (𝒟[S0].boolDist 𝒟[F]
          + (𝒟[prctExp kgP enc (prctRed kgP enc dec B) true].boolDist
              𝒟[prctExp kgP enc (prctRed kgP enc dec B) false]
            + 𝒟[S1].boolDist 𝒟[R1])) := by
        refine (Measure.boolDist_triangle _ 𝒟[S0] _).trans (add_le_add le_rfl ?_)
        refine (Measure.boolDist_triangle _ 𝒟[F] _).trans (add_le_add le_rfl ?_)
        rw [hR, ← hN]
        exact Measure.boolDist_triangle _ _ _
    _ ≤ _ := by
        refine (add_le_add ((boolDist_le_tv _ _).trans hD0) (add_le_add
          ((boolDist_le_tv _ _).trans hS) (add_le_add le_rfl
            ((boolDist_le_tv _ _).trans ((measureETVDist_comm _ _).trans_le hD1))))).trans
          (le_of_eq ?_)
        unfold prctAdvantage
        ring

/-! ## Query bounds of the reduction from anonymity to IND-CCA -/

/-- The anonymity adversary's oracles. -/
abbrev anoSpec (PK Msg Salt C Seed Coins Key : Type) :=
  (unifSpec + foSpec PK Msg Salt C Seed Coins Key) + ((Bool × (C × Salt)) →ₒ Option Key)

/-- The anonymity adversary's queries to the first oracle. -/
def isGA : (ℕ ⊕ foDom PK Msg Salt C Seed) ⊕ (Bool × (C × Salt)) → Bool
  | .inl (.inr (.inl _)) => true
  | _ => false

/-- The anonymity adversary's queries to the second oracle. -/
def isHA : (ℕ ⊕ foDom PK Msg Salt C Seed) ⊕ (Bool × (C × Salt)) → Bool
  | .inl (.inr (.inr _)) => true
  | _ => false

/-- The anonymity adversary's decapsulation queries, under either key. -/
def isDA : (ℕ ⊕ foDom PK Msg Salt C Seed) ⊕ (Bool × (C × Salt)) → Bool
  | .inr _ => true
  | _ => false

theorem decaps_boundG (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) (sk : SK × PK × Seed) (ct : C × Salt) :
    IsQueryBoundP ((saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).decaps sk ct)
      (fun t => isG (C := C) (.inl t) = true) 1 := by
  rcases sk with ⟨skP, pk, s⟩
  rw [decaps_eq]
  refine (isQueryBoundP_query_bind_iff _ _ _ 1).2 ⟨Or.inr Nat.one_pos, fun g => ?_⟩
  simp only [isG, ↓reduceIte]
  exact (isQueryBoundP_query_bind_iff _ _ _ 0).2 ⟨Or.inl (by simp), fun h => trivial⟩

theorem decaps_boundH (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) (sk : SK × PK × Seed) (ct : C × Salt) :
    IsQueryBoundP ((saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).decaps sk ct)
      (fun t => isH (C := C) (.inl t) = true) 1 := by
  rcases sk with ⟨skP, pk, s⟩
  rw [decaps_eq]
  refine (isQueryBoundP_query_bind_iff _ _ _ 1).2 ⟨Or.inl (by simp [isH]), fun g => ?_⟩
  simp only [isH, Bool.false_eq_true, ↓reduceIte]
  exact (isQueryBoundP_query_bind_iff _ _ _ 1).2 ⟨Or.inr Nat.one_pos, fun h => trivial⟩

/-- A step of the reduction's first-phase oracles makes at most one `P`-query, and none unless
the anonymity adversary's query satisfies `pA`. -/
theorem anoPre_step (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) (b : Bool) (sk : SK × PK × Seed)
    (P : (advSpec PK Msg Salt C Seed Coins Key).Domain → Prop) [DecidablePred P]
    (pA : (anoSpec PK Msg Salt C Seed Coins Key).Domain → Prop) [DecidablePred pA]
    (h1 : ∀ t, P (.inl t) → pA (.inl t)) (h2 : ∀ bc, pA (.inr bc))
    (h3 : ∀ ct, IsQueryBoundP ((saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc
      dec).decaps sk ct) (fun t => P (.inl t)) 1)
    (t : (anoSpec PK Msg Salt C Seed Coins Key).Domain) :
    IsQueryBoundP (AnoROM.anoPreImplR (saltedFO kgP enc dec) b sk t) P
      (if pA t then 1 else 0) := by
  rcases t with t | ⟨j, c⟩
  · dsimp only [AnoROM.anoPreImplR, QueryImpl.add]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [h1 t h]
  · simp only [h2, ↓reduceIte]
    dsimp only [AnoROM.anoPreImplR, QueryImpl.add]
    by_cases hj : j = b
    · simp only [hj, ↓reduceIte]
      exact (isQueryBoundP_query_iff (p := P) _ _).2 fun _ => Nat.one_pos
    · simp only [hj, ↓reduceIte]
      exact liftL_bound P _ 1 (h3 c)

/-- The same for the second phase's oracles. -/
theorem anoPost_step (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) (b : Bool) (sk : SK × PK × Seed) (cs : C × Salt)
    (P : (advSpec PK Msg Salt C Seed Coins Key).Domain → Prop) [DecidablePred P]
    (pA : (anoSpec PK Msg Salt C Seed Coins Key).Domain → Prop) [DecidablePred pA]
    (h1 : ∀ t, P (.inl t) → pA (.inl t)) (h2 : ∀ bc, pA (.inr bc))
    (h3 : ∀ ct, IsQueryBoundP ((saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc
      dec).decaps sk ct) (fun t => P (.inl t)) 1)
    (t : (anoSpec PK Msg Salt C Seed Coins Key).Domain) :
    IsQueryBoundP (AnoROM.anoPostImplR (saltedFO kgP enc dec) b sk cs t) P
      (if pA t then 1 else 0) := by
  rcases t with t | ⟨j, c⟩
  · dsimp only [AnoROM.anoPostImplR, QueryImpl.add]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [h1 t h]
  · simp only [h2, ↓reduceIte]
    dsimp only [AnoROM.anoPostImplR, QueryImpl.add]
    by_cases hj : j = b
    · simp only [hj, ↓reduceIte]
      exact (isQueryBoundP_query_iff (p := P) _ _).2 fun _ => Nat.one_pos
    · by_cases hc : c = cs
      · simp only [hj, hc, ↓reduceIte]
        trivial
      · simp only [hj, hc, ↓reduceIte]
        exact liftL_bound P _ 1 (h3 c)

/-- The reduction's first phase makes at most `n` `P`-queries if the anonymity adversary's first
phase makes at most `n` `pA`-queries. -/
theorem redANOR_pre_bound (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) (b : Bool)
    (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary)
    (P : (advSpec PK Msg Salt C Seed Coins Key).Domain → Prop) [DecidablePred P]
    (pA : (anoSpec PK Msg Salt C Seed Coins Key).Domain → Prop) [DecidablePred pA]
    (h1 : ∀ t, P (.inl t) → pA (.inl t)) (h2 : ∀ bc, pA (.inr bc))
    (h3 : ∀ sk ct, IsQueryBoundP ((saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc
      dec).decaps sk ct) (fun t => P (.inl t)) 1)
    (hK : ∀ {α : Type} (oa : ProbComp α), IsQueryBoundP
      (liftM oa : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) α)
      (fun t => P (.inl t)) 0)
    (n : ℕ) (hA : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _) pA n)
    (pk : PK) :
    IsQueryBoundP ((AnoROM.redANOR (saltedFO kgP enc dec) b A).preChallenge pk :
      OracleComp (advSpec PK Msg Salt C Seed Coins Key) _) P n := by
  refine isQueryBoundP_bind_le (liftL_bound P _ 0 (hK _)) (m := n) (fun kpo _ => ?_) (by omega)
  refine isQueryBoundP_bind_le (n := n) ?_ (m := 0) (fun st _ => trivial) (by omega)
  have := IsQueryBoundP.simulateQ_of_step_le (cost := 1)
    (hA (if b then kpo.1 else pk) (if b then pk else kpo.1))
    (fun t ht => by simpa [ht] using anoPre_step kgP enc dec b kpo.2 P pA h1 h2 (h3 kpo.2) t)
    (fun t ht => by simpa [ht] using anoPre_step kgP enc dec b kpo.2 P pA h1 h2 (h3 kpo.2) t)
  rw [mul_one] at this
  exact this

/-- The same for the second phase. -/
theorem redANOR_post_bound (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) (b : Bool)
    (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary)
    (P : (advSpec PK Msg Salt C Seed Coins Key).Domain → Prop) [DecidablePred P]
    (pA : (anoSpec PK Msg Salt C Seed Coins Key).Domain → Prop) [DecidablePred pA]
    (h1 : ∀ t, P (.inl t) → pA (.inl t)) (h2 : ∀ bc, pA (.inr bc))
    (h3 : ∀ sk ct, IsQueryBoundP ((saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc
      dec).decaps sk ct) (fun t => P (.inl t)) 1)
    (n : ℕ) (hA : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _) pA n)
    (st : (AnoROM.redANOR (saltedFO kgP enc dec) b A).State) (cs : C × Salt) (K : Key) :
    IsQueryBoundP ((AnoROM.redANOR (saltedFO kgP enc dec) b A).postChallenge st cs K :
      OracleComp (advSpec PK Msg Salt C Seed Coins Key) _) P n := by
  have := IsQueryBoundP.simulateQ_of_step_le (cost := 1) (hA st.1 cs K)
    (impl := AnoROM.anoPostImplR (saltedFO kgP enc dec) b st.2.2 cs)
    (fun t ht => by simpa [ht] using anoPost_step kgP enc dec b st.2.2 cs P pA h1 h2 (h3 st.2.2) t)
    (fun t ht => by simpa [ht] using anoPost_step kgP enc dec b st.2.2 cs P pA h1 h2 (h3 st.2.2) t)
  rw [mul_one] at this
  exact this

theorem liftM_bound_isH {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) α)
      (fun t => isH (C := C) (.inl t) = true) 0 :=
  (isQueryBoundP_liftM_isRight oa).of_imp fun t ht => by
    rcases t with n | x
    · exact absurd ht (by simp [isH])
    · rfl

/-- The reduction's queries to the first oracle: the anonymity adversary's, and one for each
decapsulation query under the other key. -/
theorem red_boundG (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (b : Bool)
    (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary)
    (qG₁ qG₂ qD₁ qD₂ : ℕ)
    (hG₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isGA t = true) qG₁)
    (hG₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isGA t = true) qG₂)
    (hD₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isDA t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isDA t = true) qD₂) :
    (∀ pk, IsQueryBoundP ((AnoROM.redANOR (saltedFO kgP enc dec) b A).preChallenge pk :
      OracleComp (advSpec PK Msg Salt C Seed Coins Key) _) (fun t => isG t = true) (qG₁ + qD₁)) ∧
    (∀ st cs K, IsQueryBoundP ((AnoROM.redANOR (saltedFO kgP enc dec) b A).postChallenge st cs K :
      OracleComp (advSpec PK Msg Salt C Seed Coins Key) _) (fun t => isG t = true) (qG₂ + qD₂)) :=
  ⟨redANOR_pre_bound kgP enc dec b A _ (fun t => isGA t = true ∨ isDA t = true)
      (fun t ht => by rcases t with n | p | y <;> simp_all [isG, isGA])
      (fun bc => Or.inr rfl) (decaps_boundG kgP enc dec) (fun oa => liftM_bound_isG oa) _
      (fun pk0 pk1 => (hG₁ pk0 pk1).or (hD₁ pk0 pk1)),
    redANOR_post_bound kgP enc dec b A _ (fun t => isGA t = true ∨ isDA t = true)
      (fun t ht => by rcases t with n | p | y <;> simp_all [isG, isGA])
      (fun bc => Or.inr rfl) (decaps_boundG kgP enc dec) _
      (fun st cs K => (hG₂ st cs K).or (hD₂ st cs K))⟩

/-- The reduction's queries to the second oracle: the anonymity adversary's, and one for each
decapsulation query under the other key. -/
theorem red_boundH (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (b : Bool)
    (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary)
    (qH₁ qH₂ qD₁ qD₂ : ℕ)
    (hH₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isHA t = true) qH₁)
    (hH₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isHA t = true) qH₂)
    (hD₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isDA t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isDA t = true) qD₂) :
    (∀ pk, IsQueryBoundP ((AnoROM.redANOR (saltedFO kgP enc dec) b A).preChallenge pk :
      OracleComp (advSpec PK Msg Salt C Seed Coins Key) _) (fun t => isH t = true) (qH₁ + qD₁)) ∧
    (∀ st cs K, IsQueryBoundP ((AnoROM.redANOR (saltedFO kgP enc dec) b A).postChallenge st cs K :
      OracleComp (advSpec PK Msg Salt C Seed Coins Key) _) (fun t => isH t = true) (qH₂ + qD₂)) :=
  ⟨redANOR_pre_bound kgP enc dec b A _ (fun t => isHA t = true ∨ isDA t = true)
      (fun t ht => by rcases t with n | p | y <;> simp_all [isH, isHA])
      (fun bc => Or.inr rfl) (decaps_boundH kgP enc dec) (fun oa => liftM_bound_isH oa) _
      (fun pk0 pk1 => (hH₁ pk0 pk1).or (hD₁ pk0 pk1)),
    redANOR_post_bound kgP enc dec b A _ (fun t => isHA t = true ∨ isDA t = true)
      (fun t ht => by rcases t with n | p | y <;> simp_all [isH, isHA])
      (fun bc => Or.inr rfl) (decaps_boundH kgP enc dec) _
      (fun st cs K => (hH₂ st cs K).or (hD₂ st cs K))⟩

/-- The reduction's decapsulation queries: the anonymity adversary's under the challenge key. -/
theorem red_boundD (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (b : Bool)
    (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary)
    (qD₁ qD₂ : ℕ)
    (hD₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isDA t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isDA t = true) qD₂) :
    (∀ pk, IsQueryBoundP ((AnoROM.redANOR (saltedFO kgP enc dec) b A).preChallenge pk :
      OracleComp (advSpec PK Msg Salt C Seed Coins Key) _) (fun t => isD t = true) qD₁) ∧
    (∀ st cs K, IsQueryBoundP ((AnoROM.redANOR (saltedFO kgP enc dec) b A).postChallenge st cs K :
      OracleComp (advSpec PK Msg Salt C Seed Coins Key) _) (fun t => isD t = true) qD₂) :=
  ⟨redANOR_pre_bound kgP enc dec b A _ (fun t => isDA t = true)
      (fun t ht => by simp [isD] at ht) (fun bc => rfl)
      (fun sk ct => ((isQueryBoundP_false _).of_imp fun t ht => by simp [isD] at ht).mono
        (Nat.zero_le 1))
      (fun oa => (isQueryBoundP_false _).of_imp fun t ht => by simp [isD] at ht) _ hD₁,
    redANOR_post_bound kgP enc dec b A _ (fun t => isDA t = true)
      (fun t ht => by simp [isD] at ht) (fun bc => rfl)
      (fun sk ct => ((isQueryBoundP_false _).of_imp fun t ht => by simp [isD] at ht).mono
        (Nat.zero_le 1)) _ hD₂⟩

/-! ## Ciphertext-only anonymity -/

/-- **Ciphertext-only anonymity of `saltedFO` in the classical random oracle model.** Let the
encryption be `δ`-correct and `γ`-spread at every key pair `kgP` outputs, and let the anonymity
adversary's first phase make at most `qG₁`, `qH₁` and `qD₁` queries to the first oracle, the second
oracle and decapsulation under either key, and its second phase at most `qG₂`, `qH₂` and `qD₂`,
whatever its inputs. Its ciphertext-only anonymity advantage against `saltedFO`, with the oracle
lazily sampled, is at most the decapsulation simulation's terms, the guess of a uniform message
and of a uniform seed, and, for each bit `b`, the IND-CPA advantage of `cpaRed (redANOR b A)` and
the ciphertext pseudorandomness advantage of `prctRed (redANOR b A)`. The query counts are those
of `redANOR b A`: each decapsulation query under the other key adds one query to each oracle. -/
theorem saltedFO_wano [Fintype Msg] [Fintype Seed] (kgP : ProbComp (PK × SK))
    (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary)
    (δ γ : ℝ≥0∞) (hδ : expCorrErr enc dec kgP ≤ δ)
    (hγ : ∀ kp ∈ support kgP, ∀ u c, Pr{let r ← $ᵗ Coins}[enc kp.1 u r = c] ≤ γ)
    (qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ : ℕ)
    (hG₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isGA t = true) qG₁)
    (hG₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isGA t = true) qG₂)
    (hH₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isHA t = true) qH₁)
    (hH₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isHA t = true) qH₂)
    (hD₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isDA t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isDA t = true) qD₂) :
    AnoROM.wanoAdvantageR (saltedFO kgP enc dec) A
      ≤ 2 * (δ * ((qG₁ + qD₁ + 1 + (qG₂ + qD₂) : ℕ) + (qD₁ + qD₂ : ℕ)) + γ * (qD₁ + qD₂ : ℕ))
        + 2 * (δ * ((qG₁ + qD₁ + (qG₂ + qD₂) : ℕ) + (qD₁ + qD₂ : ℕ)) + γ * (qD₁ + qD₂ : ℕ))
        + 2 * (((qG₁ + qD₁ + (qG₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Msg
          + ((qH₁ + qD₁ + qD₁ + (qH₂ + qD₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Seed)
        + (cpaAdvantage kgP enc (cpaRed kgP enc dec (AnoROM.redANOR (saltedFO kgP enc dec) true A))
          + prctAdvantage kgP enc
            (prctRed kgP enc dec (AnoROM.redANOR (saltedFO kgP enc dec) true A)))
        + (cpaAdvantage kgP enc (cpaRed kgP enc dec (AnoROM.redANOR (saltedFO kgP enc dec) false A))
          + prctAdvantage kgP enc
            (prctRed kgP enc dec (AnoROM.redANOR (saltedFO kgP enc dec) false A))) := by
  let kgS : ProbComp (PK × (SK × PK × Seed)) := do
    let kp ← kgP
    let s ← $ᵗ Seed
    return (kp.1, (kp.2, kp.1, s))
  have hB := fun b => rnd_hop kgP enc dec (AnoROM.redANOR (saltedFO kgP enc dec) b A) δ γ hδ hγ
    (qG₁ + qD₁) (qG₂ + qD₂) (qH₁ + qD₁) (qH₂ + qD₂) qD₁ qD₂
    (red_boundG kgP enc dec b A qG₁ qG₂ qD₁ qD₂ hG₁ hG₂ hD₁ hD₂).1
    (red_boundG kgP enc dec b A qG₁ qG₂ qD₁ qD₂ hG₁ hG₂ hD₁ hD₂).2
    (red_boundH kgP enc dec b A qH₁ qH₂ qD₁ qD₂ hH₁ hH₂ hD₁ hD₂).1
    (red_boundH kgP enc dec b A qH₁ qH₂ qD₁ qD₂ hH₁ hH₂ hD₁ hD₂).2
    (red_boundD kgP enc dec b A qD₁ qD₂ hD₁ hD₂).1
    (red_boundD kgP enc dec b A qD₁ qD₂ hD₁ hD₂).2
  have hX : 𝒟[(simulateQ ROM (AnoROM.indExpR (rndFO kgP enc dec)
        (toRndI (AnoROM.redANOR (saltedFO kgP enc dec) true A)) false)).run' ∅]
      = 𝒟[(simulateQ ROM (AnoROM.indExpR (rndFO kgP enc dec)
        (toRndI (AnoROM.redANOR (saltedFO kgP enc dec) false A)) false)).run' ∅] := by
    rw [← redANOR_rnd, ← redANOR_rnd, ← ProbCompRuntime.rom_evalDist,
      ← ProbCompRuntime.rom_evalDist, ← AnoROM.hopR _ kgS rfl _ false true,
      ← AnoROM.hopR _ kgS rfl _ false false, anoExp_rnd]
  have hF := hB false
  rw [← hX, Measure.boolDist_comm] at hF
  unfold AnoROM.wanoAdvantageR
  rw [AnoROM.hopR _ kgS rfl A false true, AnoROM.hopR _ kgS rfl A false false,
    ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  refine (Measure.boolDist_triangle _ 𝒟[(simulateQ ROM (AnoROM.indExpR (rndFO kgP enc dec)
    (toRndI (AnoROM.redANOR (saltedFO kgP enc dec) true A)) false)).run' ∅] _).trans
    ((add_le_add (hB true) hF).trans (le_of_eq ?_))
  ring

/-! ## Key-revealing anonymity -/

/-- **Key-revealing anonymity of `saltedFO` in the classical random oracle model.** Under the
hypotheses of `saltedFO_wano`, VCVio's ANO-CCA advantage against `saltedFO` with the oracle lazily
sampled is bounded by `saltedFO_ano`'s three terms: the two IND-CCA advantages of `redANOR b A`,
each bounded by `saltedFO_indcca`, and the ciphertext-only anonymity advantage, bounded by
`saltedFO_wano`. -/
theorem saltedFO_ano_bound [Fintype Msg] [Fintype Seed] (kgP : ProbComp (PK × SK))
    (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (A : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).ANO_CCA_Adversary)
    (δ γ : ℝ≥0∞) (hδ : expCorrErr enc dec kgP ≤ δ)
    (hγ : ∀ kp ∈ support kgP, ∀ u c, Pr{let r ← $ᵗ Coins}[enc kp.1 u r = c] ≤ γ)
    (qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ : ℕ)
    (hG₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isGA t = true) qG₁)
    (hG₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isGA t = true) qG₂)
    (hH₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isHA t = true) qH₁)
    (hH₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isHA t = true) qH₂)
    (hD₁ : ∀ pk0 pk1, IsQueryBoundP
      (A.preChallenge pk0 pk1 : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isDA t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP
      (A.postChallenge st cs K : OracleComp (anoSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isDA t = true) qD₂) :
    (saltedFO kgP enc dec).ANO_CCA_Advantage
        (ProbCompRuntime.rom (foSpec PK Msg Salt C Seed Coins Key)) A
      ≤ 6 * (δ * ((qG₁ + qD₁ + 1 + (qG₂ + qD₂) : ℕ) + (qD₁ + qD₂ : ℕ)) + γ * (qD₁ + qD₂ : ℕ))
        + 2 * (δ * ((qG₁ + qD₁ + (qG₂ + qD₂) : ℕ) + (qD₁ + qD₂ : ℕ)) + γ * (qD₁ + qD₂ : ℕ))
        + 6 * (((qG₁ + qD₁ + (qG₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Msg
          + ((qH₁ + qD₁ + qD₁ + (qH₂ + qD₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Seed)
        + (3 * cpaAdvantage kgP enc
            (cpaRed kgP enc dec (AnoROM.redANOR (saltedFO kgP enc dec) true A))
          + prctAdvantage kgP enc
            (prctRed kgP enc dec (AnoROM.redANOR (saltedFO kgP enc dec) true A)))
        + (3 * cpaAdvantage kgP enc
            (cpaRed kgP enc dec (AnoROM.redANOR (saltedFO kgP enc dec) false A))
          + prctAdvantage kgP enc
            (prctRed kgP enc dec (AnoROM.redANOR (saltedFO kgP enc dec) false A))) := by
  have hI := fun b => saltedFO_indcca kgP enc dec (AnoROM.redANOR (saltedFO kgP enc dec) b A)
    δ γ hδ hγ (qG₁ + qD₁) (qG₂ + qD₂) (qH₁ + qD₁) (qH₂ + qD₂) qD₁ qD₂
    (red_boundG kgP enc dec b A qG₁ qG₂ qD₁ qD₂ hG₁ hG₂ hD₁ hD₂).1
    (red_boundG kgP enc dec b A qG₁ qG₂ qD₁ qD₂ hG₁ hG₂ hD₁ hD₂).2
    (red_boundH kgP enc dec b A qH₁ qH₂ qD₁ qD₂ hH₁ hH₂ hD₁ hD₂).1
    (red_boundH kgP enc dec b A qH₁ qH₂ qD₁ qD₂ hH₁ hH₂ hD₁ hD₂).2
    (red_boundD kgP enc dec b A qD₁ qD₂ hD₁ hD₂).1
    (red_boundD kgP enc dec b A qD₁ qD₂ hD₁ hD₂).2
  have hW := saltedFO_wano kgP enc dec A δ γ hδ hγ qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ hG₁ hG₂ hH₁ hH₂ hD₁ hD₂
  refine (AnoROM.ano_of_ind_wanoR (saltedFO kgP enc dec) _ rfl A).trans ?_
  refine (add_le_add (add_le_add (hI true) hW) (hI false)).trans (le_of_eq ?_)
  ring

end ANO

end SaltedFO

end PQSAP

