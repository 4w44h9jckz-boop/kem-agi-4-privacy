/-
Privacy/SaltedFOCCA.lean -- IND-CCA of `saltedFO` in the classical random oracle model, from the
encryption's IND-CPA, `δ`-correctness and `γ`-spread.

PROVED (`saltedFO_indcca`): let the encryption `(kgP, enc, dec)` be `δ`-correct
(`expCorrErr enc dec kgP ≤ δ`) and `γ`-spread at every key pair `kgP` outputs, and let the
adversary `B`'s first phase make at most `qG₁`, `qH₁` and `qD₁` queries to the first oracle (at
`(pk, u, salt)` points), the second oracle (at `(c, salt, k)` points) and decapsulation, and its
second phase at most `qG₂`, `qH₂` and `qD₂`, whatever their inputs. With the oracle lazily
sampled,

  IND-CCA(B) ≤ 2 * (δ * (qG₁ + 1 + qG₂ + qD₁ + qD₂) + γ * (qD₁ + qD₂))
             + 2 * (IND-CPA(cpaRed B) + (qG₁ + qG₂) / |Msg| + (qH₁ + qD₁ + qH₂ + qD₂) / |Seed|).

IND-CPA is the one-time IND-CPA advantage of the encryption with uniform coins (`cpaExp`,
`cpaAdvantage`: VCVio's two-phase game with the bit fixed, at the `ProbComp` runtime), and
`cpaRed B` is a VCVio program that runs `B` with the oracle simulated and decapsulation answered
from the oracle's table, never using the secret key.

The route:
- `indExp_run`: VCVio's game with the bit fixed, run in the random oracle model, is key
  generation followed by one program `gameP` over the adversary's oracles, with decapsulation by
  the secret key. `decaps_sim_kg` (`SaltedFODecaps.lean`) moves it to decapsulation from the
  table, for either bit, with `gameP`'s query bounds (`gameP_boundG`, `gameP_boundD`).
- `chal_hop`, `sf_hop`: identical until bad (`post_hop`, from VCVio's until-bad lemma), the
  challenge's two oracle values become fresh uniform values not written in the table, and the
  real key a uniform one. The bad event `badF` is that the final table holds one of the
  challenge's two oracle points. `adv_le_bad` collects the hops.
- `badG_eq`, `cpa_false_le`: the first point is reached with the IND-CPA advantage of `cpaRed B`
  plus `(qG₁ + qG₂) / |Msg|`. `badH_le`: the second is reached with probability at most
  `(qH₁ + qD₁ + qH₂ + qD₂) / |Seed|`, its seed being uniform and unused. Both count the table's
  entries (`run_keys`).

The model is `SaltedFO.lean`'s. Ciphertext-only anonymity (`AnoROM.wanoAdvantageR`) is proved in
`SaltedFOANO.lean` from these hops and the pseudorandomness of the encryption's ciphertexts. Not
covered: the quantum random oracle model, and the correctness of `saltedFO`.
-/
import Privacy.SaltedFODecaps

open OracleComp OracleSpec ENNReal MeasureTheory

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PQSAP

namespace SaltedFO

section Tools

/-- A total variation bound after a common draw, by the probability of an event of a third
continuation after the same draw. -/
theorem tv_bind_le {α β γ : Type} [MeasurableSpace β] (mx : ProbComp α) (f g : α → ProbComp β)
    (k : α → ProbComp γ) (p : γ → Prop)
    (h : ∀ a ∈ support mx, measureETVDist (f a) (g a) ≤ Pr{let y ← k a}[p y]) :
    measureETVDist (mx >>= f) (mx >>= g) ≤ Pr{let y ← mx >>= k}[p y] := by
  let : MeasurableSpace α := ⊤
  refine (measureETVDist_bind_bind_le_lintegral mx f g measurable_from_top measurable_from_top
    (fun a => Pr{let y ← k a}[p y])
    (evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete h)).trans (le_of_eq ?_)
  rw [prEvent_bind_eq_lintegral_of_discrete]

theorem tv_congr_right {β : Type} [MeasurableSpace β] (a : ProbComp β) {b b' : ProbComp β}
    (h : b =ᵈ b') : measureETVDist a b = measureETVDist a b' := by
  unfold measureETVDist
  rw [h.evalDist_eq]

/-- A draw whose continuations all give an event the probability of a fixed one can be
dropped. -/
theorem prEvent_bind_drop {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β) (g : ProbComp γ)
    (E : β → Prop) (E' : γ → Prop)
    (h : ∀ a ∈ support mx, Pr{let y ← f a}[E y] = Pr{let y ← g}[E' y]) :
    Pr{let y ← mx >>= f}[E y] = Pr{let y ← g}[E' y] := by
  rw [prEvent_bind_congr_support' mx f (fun _ => g) E E' h]
  exact (OracleComp.EvalDistEq.bind_const mx g).prEvent_eq _

/-- An event of a draw from `mx` and an independent run of `my` is bounded by its probability
over `mx` alone, at every possible output of `my`. -/
theorem prEvent_indep_le {α β γ : Type} (mx : ProbComp α) (my : ProbComp β) (F : α → β → γ)
    (oc : ProbComp γ) (hoc : oc = mx >>= fun a => my >>= fun b => pure (F a b)) (E : γ → Prop)
    {ε : ℝ≥0∞} (h : ∀ b ∈ support my, Pr{let a ← mx}[E (F a b)] ≤ ε) :
    Pr{let y ← oc}[E y] ≤ ε := by
  subst hoc
  rw [(FOTools.swapD mx my fun a b => pure (F a b)).prEvent_eq]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun b hb => ?_
  rw [bind_pure_comp, prEvent_map]
  exact h b hb

/-- **Counting the entries of a run.** If each step adds at most one entry of interest at a
counted query and none at the others, a run with at most `n` counted queries from a state whose
entries are in `l₀` ends with entries in a list of length at most `n + |l₀|`. -/
theorem run_keys {ι : Type} {spec : OracleSpec ι} {σ X : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (cnt : ι → Bool) (E : σ → X → Prop)
    (hstep : ∀ t S, ∀ z ∈ support ((impl t).run S), ∃ l : List X,
      l.length ≤ (if cnt t = true then 1 else 0) ∧ ∀ x, E z.2 x → x ∈ l ∨ E S x)
    {α : Type} (oa : OracleComp spec α) (n : ℕ)
    (hq : IsQueryBoundP oa (fun t => cnt t = true) n)
    (S : σ) (l₀ : List X) (hS : ∀ x, E S x → x ∈ l₀) (z : α × σ)
    (hz : z ∈ support ((simulateQ impl oa).run S)) :
    ∃ l : List X, l.length ≤ n + l₀.length ∧ ∀ x, E z.2 x → x ∈ l := by
  induction oa using OracleComp.inductionOn generalizing n S l₀ z with
  | pure a =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨l₀, Nat.le_add_left _ _, hS⟩
  | query_bind t mx ih =>
    have hq' := (isQueryBoundP_query_bind_iff _ t mx n).1 hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨l, hl, hlw⟩ := hstep t S w hw
    obtain ⟨l', hl', hl'z⟩ := ih w.1 _ (hq'.2 w.1) w.2 (l ++ l₀)
      (fun x hx => (hlw x hx).elim (fun h => List.mem_append_left _ h)
        (fun h => List.mem_append_right _ (hS x h))) z hz
    refine ⟨l', ?_, hl'z⟩
    rw [List.length_append] at hl'
    by_cases ht : cnt t = true
    · have hpos : 0 < n := hq'.1.resolve_left (not_not.2 ht)
      simp only [ht, ↓reduceIte] at hl hl'
      omega
    · simp only [ht, ↓reduceIte, Bool.false_eq_true] at hl hl'
      omega

end Tools

section CCA

variable {PK SK Msg Coins C Salt Seed Key : Type} [SampleableType Msg] [SampleableType Salt]
  [SampleableType Coins] [SampleableType Seed] [SampleableType Key]
  [DecidableEq PK] [DecidableEq Msg] [DecidableEq Salt] [DecidableEq C] [DecidableEq Seed]

set_option hygiene false in
/-- The lazily sampled random oracle of `saltedFO`. -/
local notation "RO" => (foSpec PK Msg Salt C Seed Coins Key).randomOracle

set_option hygiene false in
/-- The random oracle model's handler. -/
local notation "ROM" => (foSpec PK Msg Salt C Seed Coins Key).romImpl

/-! ## The game as one program over the adversary's oracles -/

/-- The second phase's oracles in front of the decapsulation oracle: the challenge ciphertext's
decapsulation is refused, every other query passes. -/
def refuse (cs : C × Salt) : QueryImpl (advSpec PK Msg Salt C Seed Coins Key)
    (OracleComp (advSpec PK Msg Salt C Seed Coins Key)) :=
  QueryImpl.add (fun t => (query (spec := advSpec PK Msg Salt C Seed Coins Key) (.inl t) :
      OracleComp (advSpec PK Msg Salt C Seed Coins Key) _))
    fun ct => if ct = cs then pure none
      else (query (spec := advSpec PK Msg Salt C Seed Coins Key) (.inr ct) :
        OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)

/-- The IND-CCA game of `saltedFO` with its bit fixed, after key generation, as one program over
the adversary's oracles: the first phase, the challenge encapsulation through the random oracle,
and the second phase with the challenge's decapsulation refused. -/
noncomputable def gameP (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (real : Bool) (pk : PK) : OracleComp (advSpec PK Msg Salt C Seed Coins Key) Bool := do
  let st ← (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) B.State)
  let e ← AnoROM.liftL (C := C × Salt) (K := Key) ((saltedFO kgP enc dec).encaps pk)
  let kR ← AnoROM.liftL (C := C × Salt) (K := Key)
    (liftM ($ᵗ Key) : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) Key)
  simulateQ (refuse e.1) (B.postChallenge st e.1 (if real then e.2 else kR))

/-- Handlers that answer the random oracle model's queries as `ROM` does run a lifted program
as `ROM` does. -/
theorem simulateQ_add_liftL
    (impl : QueryImpl (C × Salt →ₒ Option Key)
      (StateT (Cache PK Msg Salt C Seed Coins Key) ProbComp)) {α : Type}
    (oa : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) α) :
    simulateQ (QueryImpl.add ROM impl) (AnoROM.liftL (C := C × Salt) (K := Key) oa)
      = simulateQ ROM oa := by
  unfold AnoROM.liftL
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro t
  erw [simulateQ_spec_query]
  rfl

/-- `saltedFO`'s decapsulation, as two queries to the random oracle. -/
theorem decaps_eq (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (skP : SK) (pk : PK) (s : Seed) (ct : C × Salt) :
    (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).decaps (skP, pk, s) ct
      = ((do
          let g ← (query (spec := unifSpec + foSpec PK Msg Salt C Seed Coins Key)
            (.inr (.inl (pk, dec skP ct.1, ct.2))) : OracleComp _ (Coins × Seed × Key))
          let h ← (query (spec := unifSpec + foSpec PK Msg Salt C Seed Coins Key)
            (.inr (.inr (ct.1, ct.2, if enc pk (dec skP ct.1) g.1 = ct.1 then g.2.1 else s))) :
              OracleComp _ (Coins × Seed × Key))
          pure (some h.2.2)) : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key)
            (Option Key)) := rfl

/-- `saltedFO`'s decapsulation, run in the random oracle model, is `realImpl`'s. -/
theorem decaps_rom (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (skP : SK) (pk : PK) (s : Seed) (ct : C × Salt) :
    simulateQ ROM ((saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).decaps
      (skP, pk, s) ct) = realImpl enc dec skP pk s (.inr ct) := by
  rw [decaps_eq]
  simp only [simulateQ_bind, simulateQ_pure]
  erw [simulateQ_spec_query]
  refine bind_congr fun g => ?_
  erw [simulateQ_spec_query]
  rfl

theorem pre_compose (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (skP : SK) (pk : PK) (s : Seed) {α : Type}
    (oa : OracleComp (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc
      dec).IND_CCA_oracleSpec α) :
    simulateQ ROM (simulateQ ((saltedFO kgP enc dec).IND_CCA_preChallengeImpl (skP, pk, s)) oa)
      = simulateQ (realImpl enc dec skP pk s) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | ct)
  · dsimp only [KEMScheme.IND_CCA_preChallengeImpl, realImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
  · exact decaps_rom kgP enc dec skP pk s ct

/-- The second phase's oracles with decapsulation by the secret key, the challenge refused. -/
noncomputable def realPost (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (skP : SK) (pk : PK)
    (s : Seed) (cs : C × Salt) : QueryImpl (advSpec PK Msg Salt C Seed Coins Key)
      (StateT (Cache PK Msg Salt C Seed Coins Key) ProbComp) :=
  QueryImpl.add ROM fun ct => if ct = cs then pure none else realImpl enc dec skP pk s (.inr ct)

/-- The second phase's oracles with decapsulation from the table, the challenge refused. -/
noncomputable def postImpl (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (cs : C × Salt) :
    QueryImpl (advSpec PK Msg Salt C Seed Coins Key)
      (StateT (Cache PK Msg Salt C Seed Coins Key) ProbComp) :=
  QueryImpl.add ROM fun ct => if ct = cs then pure none else simImpl enc pk s (.inr ct)

theorem post_compose (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (skP : SK) (pk : PK) (s : Seed) (cs : C × Salt) {α : Type}
    (oa : OracleComp (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc
      dec).IND_CCA_oracleSpec α) :
    simulateQ ROM
        (simulateQ ((saltedFO kgP enc dec).IND_CCA_postChallengeImpl (skP, pk, s) cs) oa)
      = simulateQ (realPost enc dec skP pk s cs) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | ct)
  · dsimp only [KEMScheme.IND_CCA_postChallengeImpl, realPost, QueryImpl.add]
    erw [simulateQ_spec_query]
  · dsimp only [KEMScheme.IND_CCA_postChallengeImpl, realPost, QueryImpl.add]
    by_cases h : ct = cs
    · simp only [h, ↓reduceIte]
      exact simulateQ_pure _ _
    · simp only [h, ↓reduceIte]
      exact decaps_rom kgP enc dec skP pk s ct

theorem refuse_real (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (skP : SK) (pk : PK)
    (s : Seed) (cs : C × Salt) {α : Type}
    (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α) :
    simulateQ (realImpl enc dec skP pk s) (simulateQ (refuse cs) oa)
      = simulateQ (realPost enc dec skP pk s cs) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | ct)
  · dsimp only [refuse, realPost, realImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [refuse, realPost, QueryImpl.add]
    by_cases h : ct = cs
    · simp only [h, ↓reduceIte, simulateQ_pure]
    · simp only [h, ↓reduceIte]
      erw [simulateQ_spec_query]

theorem refuse_sim (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (cs : C × Salt) {α : Type}
    (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α) :
    simulateQ (simImpl enc pk s) (simulateQ (refuse cs) oa)
      = simulateQ (postImpl enc pk s cs) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (t | ct)
  · dsimp only [refuse, postImpl, simImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [refuse, postImpl, QueryImpl.add]
    by_cases h : ct = cs
    · simp only [h, ↓reduceIte, simulateQ_pure]
    · simp only [h, ↓reduceIte]
      erw [simulateQ_spec_query]

theorem realImpl_liftL (enc : PK → Msg → Coins → C) (dec : SK → C → Msg) (skP : SK) (pk : PK)
    (s : Seed) {α : Type} (oa : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) α) :
    simulateQ (realImpl enc dec skP pk s) (AnoROM.liftL (C := C × Salt) (K := Key) oa)
      = simulateQ ROM oa :=
  simulateQ_add_liftL _ oa

theorem simImpl_liftL (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) {α : Type}
    (oa : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) α) :
    simulateQ (simImpl enc pk s) (AnoROM.liftL (C := C × Salt) (K := Key) oa)
      = simulateQ ROM oa :=
  simulateQ_add_liftL _ oa

/-- `saltedFO`'s encapsulation: a message and a salt, and two queries to the random oracle. -/
theorem encaps_eq (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (pk : PK) :
    (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).encaps pk
      = ((do
          let u ← (liftM ($ᵗ Msg) : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) Msg)
          let salt ← (liftM ($ᵗ Salt) :
            OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) Salt)
          let g ← (query (spec := unifSpec + foSpec PK Msg Salt C Seed Coins Key)
            (.inr (.inl (pk, u, salt))) : OracleComp _ (Coins × Seed × Key))
          let h ← (query (spec := unifSpec + foSpec PK Msg Salt C Seed Coins Key)
            (.inr (.inr (enc pk u g.1, salt, g.2.1))) : OracleComp _ (Coins × Seed × Key))
          pure ((enc pk u g.1, salt), h.2.2)) :
            OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) ((C × Salt) × Key)) := rfl

/-- `saltedFO`'s encapsulation, run in the random oracle model from the table `T`. -/
theorem encaps_run (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (pk : PK) (T : Cache PK Msg Salt C Seed Coins Key) :
    (simulateQ ROM ((saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).encaps
      pk)).run T
      = do
        let u ← $ᵗ Msg
        let salt ← $ᵗ Salt
        let z₁ ← (RO (.inl (pk, u, salt))).run T
        let z₂ ← (RO (.inr (enc pk u z₁.1.1, salt, z₁.1.2.1))).run z₁.2
        return (((enc pk u z₁.1.1, salt), z₂.1.2.2), z₂.2) := by
  rw [encaps_eq]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  refine bind_congr fun u => bind_congr fun salt => ?_
  erw [simulateQ_spec_query]
  refine bind_congr fun z₁ => ?_
  erw [simulateQ_spec_query]
  rfl

/-- **The game as one program.** VCVio's IND-CCA game of `saltedFO` with its bit fixed, run in the
random oracle model, is key generation followed by `gameP` with decapsulation by the secret key. -/
theorem indExp_run (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (real : Bool) :
    (simulateQ ROM (AnoROM.indExpR (saltedFO kgP enc dec) B real)).run' ∅
      = (kgP >>= fun kp => ($ᵗ Seed) >>= fun s =>
          (simulateQ (realImpl enc dec kp.2 kp.1 s) (gameP kgP enc dec B real kp.1)).run' ∅ :
            ProbComp Bool) := by
  unfold AnoROM.indExpR
  rw [show (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).keygen = liftM (do
    let kp ← kgP
    let s ← $ᵗ Seed
    return (kp.1, (kp.2, kp.1, s)) : ProbComp _) from rfl, AnoROM.run'_liftM_bind]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun kp => bind_congr fun s => ?_
  congr 1
  simp only [simulateQ_bind, pre_compose, post_compose]
  conv_rhs => unfold gameP; erw [simulateQ_bind]
  simp only [simulateQ_bind, realImpl_liftL]
  refine bind_congr fun st => bind_congr fun e => bind_congr fun kR => ?_
  exact (refuse_real enc dec kp.2 kp.1 s e.1 _).symm

/-! ## The game without the secret key -/

/-- The challenge and the second phase with decapsulation from the table, after a first phase
that ends in the state `st` with the table `T`. -/
noncomputable def chalSF (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (real : Bool) (pk : PK) (s : Seed) (st : B.State) (T : Cache PK Msg Salt C Seed Coins Key) :
    ProbComp Bool := do
  let u ← $ᵗ Msg
  let salt ← $ᵗ Salt
  let z₁ ← (RO (.inl (pk, u, salt))).run T
  let z₂ ← (RO (.inr (enc pk u z₁.1.1, salt, z₁.1.2.1))).run z₁.2
  let kR ← $ᵗ Key
  (simulateQ (postImpl enc pk s (enc pk u z₁.1.1, salt))
    (B.postChallenge st (enc pk u z₁.1.1, salt) (if real then z₂.1.2.2 else kR))).run' z₂.2

theorem sf_run (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (real : Bool) (pk : PK) (s : Seed) :
    (simulateQ (simImpl enc pk s) (gameP kgP enc dec B real pk)).run' ∅
      = (simulateQ (simImpl enc pk s)
          (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) B.State)).run ∅
          >>= fun z => chalSF kgP enc dec B real pk s z.1 z.2 := by
  conv_lhs => unfold gameP; erw [simulateQ_bind]
  simp only [simulateQ_bind, simImpl_liftL, StateT.run'_eq, StateT.run_bind, map_bind]
  refine bind_congr fun z => ?_
  rw [encaps_run]
  simp only [chalSF, bind_assoc, pure_bind, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  refine bind_congr fun u => bind_congr fun salt => bind_congr fun z₁ => bind_congr fun z₂ =>
    bind_congr fun kR => ?_
  rw [StateT.run'_eq]
  exact congrArg (fun m => Prod.fst <$> StateT.run m z₂.2) (refuse_sim enc pk s _ _)

/-! ## The challenge's oracle points, programmed or left out of the table -/

/-- The table with the challenge's two values written in. -/
def progC (P1 : PK × Msg × Salt) (P2 : C × Salt × Seed) (g h : Coins × Seed × Key)
    (T : Cache PK Msg Salt C Seed Coins Key) : Cache PK Msg Salt C Seed Coins Key :=
  (T.cacheQuery (.inl P1) g).cacheQuery (.inr P2) h

/-- The random oracle with the challenge's two points answered by `g` and `h`. -/
noncomputable def progRO (P1 : PK × Msg × Salt) (P2 : C × Salt × Seed)
    (g h : Coins × Seed × Key) : QueryImpl (foSpec PK Msg Salt C Seed Coins Key)
      (StateT (Cache PK Msg Salt C Seed Coins Key) ProbComp) :=
  fun x => if x = .inl P1 then StateT.mk fun T => pure (g, T.cacheQuery x g)
    else if x = .inr P2 then StateT.mk fun T => pure (h, T.cacheQuery x h)
    else RO x

/-- The second phase's oracles on a table that does not hold the challenge's points: the two
points are answered by `g` and `h`, and decapsulation searches the table with the challenge's
first entry added. -/
noncomputable def progImpl (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (u : Msg)
    (salt : Salt) (g h : Coins × Seed × Key) : QueryImpl (advSpec PK Msg Salt C Seed Coins Key)
      (StateT (Cache PK Msg Salt C Seed Coins Key) ProbComp) :=
  QueryImpl.add (unifFwdImpl (foSpec PK Msg Salt C Seed Coins Key)
      + progRO (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h)
    fun ct => if ct = (enc pk u g.1, salt) then pure none else do
      let cache ← get
      let w ← RO (.inr (ct.1, ct.2,
        (search enc pk (tabOf (cache.cacheQuery (.inl (pk, u, salt)) g)) ct.1 ct.2).getD s))
      return some w.2.2

theorem cq_cq_self (T : Cache PK Msg Salt C Seed Coins Key) (x : foDom PK Msg Salt C Seed)
    (a b : Coins × Seed × Key) : (T.cacheQuery x a).cacheQuery x b = T.cacheQuery x b := by
  ext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [QueryCache.cacheQuery_of_ne _ _ hy]

theorem progC_cq {P1 : PK × Msg × Salt} {P2 : C × Salt × Seed} {g h : Coins × Seed × Key}
    {x : foDom PK Msg Salt C Seed} (h1 : x ≠ .inl P1) (h2 : x ≠ .inr P2)
    (T : Cache PK Msg Salt C Seed Coins Key) (v : Coins × Seed × Key) :
    progC P1 P2 g h (T.cacheQuery x v) = (progC P1 P2 g h T).cacheQuery x v := by
  unfold progC
  rw [QueryCache.cacheQuery_comm _ h1, QueryCache.cacheQuery_comm _ h2]

theorem progC_apply {P1 : PK × Msg × Salt} {P2 : C × Salt × Seed} {g h : Coins × Seed × Key}
    {x : foDom PK Msg Salt C Seed} (h1 : x ≠ .inl P1) (h2 : x ≠ .inr P2)
    (T : Cache PK Msg Salt C Seed Coins Key) : progC P1 P2 g h T x = T x := by
  unfold progC
  rw [QueryCache.cacheQuery_of_ne _ _ h2, QueryCache.cacheQuery_of_ne _ _ h1]

/-- Away from the challenge's points, the random oracle commutes with writing them in. -/
theorem ro_progC {P1 : PK × Msg × Salt} {P2 : C × Salt × Seed} {g h : Coins × Seed × Key}
    {x : foDom PK Msg Salt C Seed} (h1 : x ≠ .inl P1) (h2 : x ≠ .inr P2)
    (T : Cache PK Msg Salt C Seed Coins Key) :
    Prod.map id (progC P1 P2 g h) <$> (RO x).run T = (RO x).run (progC P1 P2 g h T) := by
  rw [randomOracle.run_eq, randomOracle.run_eq, progC_apply h1 h2]
  rcases hx : T x with _ | v
  · simp only [map_bind, map_pure, Prod.map, id]
    refine bind_congr fun v => ?_
    rw [progC_cq h1 h2]
  · simp [Prod.map]

theorem tabOf_progC (P1 : PK × Msg × Salt) (P2 : C × Salt × Seed) (g h : Coins × Seed × Key)
    (T : Cache PK Msg Salt C Seed Coins Key) :
    tabOf (progC P1 P2 g h T) = tabOf (T.cacheQuery (.inl P1) g) := by
  funext q
  simp only [tabOf, progC]
  rw [QueryCache.cacheQuery_of_ne _ _ Sum.inl_ne_inr]

theorem simDec_run (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (ct : C × Salt)
    (T : Cache PK Msg Salt C Seed Coins Key) :
    (simImpl (Salt := Salt) (Key := Key) enc pk s (.inr ct)).run T
      = (fun w => (some w.1.2.2, w.2)) <$>
          (RO (.inr (ct.1, ct.2, (search enc pk (tabOf T) ct.1 ct.2).getD s))).run T := by
  simp [simImpl, QueryImpl.add, StateT.run_bind]

theorem progDec_run (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (u : Msg) (salt : Salt)
    (g h : Coins × Seed × Key) (ct : C × Salt) (hct : ct ≠ (enc pk u g.1, salt))
    (T : Cache PK Msg Salt C Seed Coins Key) :
    (progImpl (Key := Key) enc pk s u salt g h (.inr ct)).run T
      = (fun w => (some w.1.2.2, w.2)) <$>
          (RO (.inr (ct.1, ct.2, (search enc pk (tabOf (T.cacheQuery (.inl (pk, u, salt)) g))
            ct.1 ct.2).getD s))).run T := by
  simp [progImpl, QueryImpl.add, StateT.run_bind, hct]

/-- **Writing the challenge's points in.** The second phase with decapsulation from the table,
run from a table with the challenge's two values written in, is `progImpl` run from the table
without them, followed by writing them in. -/
theorem prog_proj (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (u : Msg) (salt : Salt)
    (g h : Coins × Seed × Key) (t : (advSpec PK Msg Salt C Seed Coins Key).Domain)
    (T : Cache PK Msg Salt C Seed Coins Key) :
    Prod.map id (progC (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h) <$>
        (progImpl enc pk s u salt g h t).run T
      = (postImpl enc pk s (enc pk u g.1, salt) t).run
          (progC (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h T) := by
  rcases t with (n | x) | ct
  · change Prod.map id _ <$> ((unifFwdImpl (foSpec PK Msg Salt C Seed Coins Key)
      + progRO (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h) (.inl n)).run T
      = (ROM (.inl n)).run _
    rw [roSim.run_apply_inl, roSim.run_apply_inl, Functor.map_map]
    rfl
  · change Prod.map id _ <$> (progRO (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h x).run T
      = (RO x).run _
    by_cases h1 : x = .inl (pk, u, salt)
    · subst h1
      simp only [progRO, ↓reduceIte, StateT.run_mk, map_pure, Prod.map, id]
      rw [randomOracle.run_eq]
      have e : progC (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h T (.inl (pk, u, salt))
          = some g := by
        unfold progC
        rw [QueryCache.cacheQuery_of_ne _ _ Sum.inl_ne_inr, QueryCache.cacheQuery_self]
      rw [e]
      simp only [progC, cq_cq_self]
    · by_cases h2 : x = .inr (enc pk u g.1, salt, g.2.1)
      · subst h2
        simp only [progRO, h1, ↓reduceIte, StateT.run_mk, map_pure, Prod.map, id]
        rw [randomOracle.run_eq]
        have e : progC (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h T
            (.inr (enc pk u g.1, salt, g.2.1)) = some h := by
          unfold progC
          rw [QueryCache.cacheQuery_self]
        rw [e]
        simp only [progC]
        rw [QueryCache.cacheQuery_comm _ (Sum.inr_ne_inl), cq_cq_self,
          QueryCache.cacheQuery_comm _ (Sum.inl_ne_inr)]
      · simp only [progRO, h1, h2, ↓reduceIte]
        exact ro_progC h1 h2 T
  · change Prod.map id _ <$> (progImpl enc pk s u salt g h (.inr ct)).run T
      = (if ct = (enc pk u g.1, salt) then pure none
          else simImpl enc pk s (.inr ct)).run _
    by_cases hct : ct = (enc pk u g.1, salt)
    · simp [progImpl, QueryImpl.add, hct, Prod.map]
    · simp only [hct, ↓reduceIte]
      rw [progDec_run enc pk s u salt g h ct hct, simDec_run, tabOf_progC,
        ← ro_progC Sum.inr_ne_inl (fun e => hct ?_), Functor.map_map, Functor.map_map]
      · rfl
      · have e' := Sum.inr.inj e
        simp only [Prod.mk.injEq] at e'
        exact Prod.ext e'.1 e'.2.1

/-- Away from the challenge's ciphertext, the table search does not see the challenge's first
entry when the table did not hold that point. -/
theorem search_cq {enc : PK → Msg → Coins → C} {pk : PK} {u : Msg} {salt : Salt}
    {g : Coins × Seed × Key} {T : Cache PK Msg Salt C Seed Coins Key}
    (hT : T (.inl (pk, u, salt)) = none) {c' : C} {salt' : Salt}
    (hne : (c', salt') ≠ (enc pk u g.1, salt)) :
    search enc pk (tabOf (T.cacheQuery (.inl (pk, u, salt)) g)) c' salt'
      = search enc pk (tabOf T) c' salt' := by
  have hP : (fun uv : Msg × (Coins × Seed × Key) =>
        tabOf (T.cacheQuery (.inl (pk, u, salt)) g) (pk, uv.1, salt') = some uv.2 ∧
          enc pk uv.1 uv.2.1 = c')
      = (fun uv => tabOf T (pk, uv.1, salt') = some uv.2 ∧ enc pk uv.1 uv.2.1 = c') := by
    funext uv
    by_cases he : (pk, uv.1, salt') = (pk, u, salt)
    · simp only [Prod.mk.injEq, true_and] at he
      obtain ⟨hu, hs⟩ := he
      subst hu hs
      simp only [tabOf, QueryCache.cacheQuery_self, hT, reduceCtorEq, false_and, eq_iff_iff,
        iff_false, not_and]
      intro hg hc
      cases hg
      exact hne (by rw [hc])
    · have hne' : (Sum.inl (pk, uv.1, salt') : foDom PK Msg Salt C Seed) ≠ .inl (pk, u, salt) :=
        fun e => he (Sum.inl.inj e)
      simp only [tabOf, QueryCache.cacheQuery_of_ne _ _ hne']
  unfold search
  rw [hP]

theorem isSome_cq {T : Cache PK Msg Salt C Seed Coins Key} {y : foDom PK Msg Salt C Seed}
    (hy : (T y).isSome = true) (x : foDom PK Msg Salt C Seed) (v : Coins × Seed × Key) :
    ((T.cacheQuery x v) y).isSome = true := by
  by_cases h : y = x
  · subst h; simp
  · rw [QueryCache.cacheQuery_of_ne _ _ h]; exact hy

theorem ro_isSome {x : foDom PK Msg Salt C Seed} {T : Cache PK Msg Salt C Seed Coins Key}
    {z : (Coins × Seed × Key) × Cache PK Msg Salt C Seed Coins Key}
    (hz : z ∈ support ((RO x).run T)) {y : foDom PK Msg Salt C Seed}
    (hy : (T y).isSome = true) : (z.2 y).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hy
  rw [(ro_support hz).2 y v hv]
  rfl

/-- A step of the second phase only adds entries to the table. -/
theorem post_isSome (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (cs : C × Salt)
    (t : (advSpec PK Msg Salt C Seed Coins Key).Domain) (T : Cache PK Msg Salt C Seed Coins Key)
    (z) (hz : z ∈ support ((postImpl enc pk s cs t).run T)) (y : foDom PK Msg Salt C Seed)
    (hy : (T y).isSome = true) : (z.2 y).isSome = true := by
  rcases t with (n | x) | ct
  · change z ∈ support ((ROM (.inl n)).run T) at hz
    rw [roSim.run_apply_inl, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hy
  · exact ro_isSome (x := x) hz hy
  · change z ∈ support ((if ct = cs then pure none else simImpl enc pk s (.inr ct)).run T) at hz
    by_cases hct : ct = cs
    · simp only [hct, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hy
    · simp only [hct, ↓reduceIte] at hz
      rw [simDec_run, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ro_isSome hw hy

/-- A step of `progImpl` only adds entries to the table. -/
theorem prog_isSome (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (u : Msg) (salt : Salt)
    (g h : Coins × Seed × Key)
    (t : (advSpec PK Msg Salt C Seed Coins Key).Domain) (T : Cache PK Msg Salt C Seed Coins Key)
    (z) (hz : z ∈ support ((progImpl enc pk s u salt g h t).run T))
    (y : foDom PK Msg Salt C Seed) (hy : (T y).isSome = true) : (z.2 y).isSome = true := by
  rcases t with (n | x) | ct
  · change z ∈ support (((unifFwdImpl (foSpec PK Msg Salt C Seed Coins Key)
      + progRO (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h) (.inl n)).run T) at hz
    rw [roSim.run_apply_inl, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hy
  · change z ∈ support ((progRO (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h x).run T) at hz
    unfold progRO at hz
    split_ifs at hz with h1 h2
    · simp only [StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact isSome_cq hy _ _
    · simp only [StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact isSome_cq hy _ _
    · exact ro_isSome hz hy
  · by_cases hct : ct = (enc pk u g.1, salt)
    · simp only [progImpl, QueryImpl.add, hct, ↓reduceIte, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz; exact hy
    · rw [progDec_run enc pk s u salt g h ct hct, support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ro_isSome hw hy

/-- The table holds one of the challenge's two points. -/
def badP (P1 : PK × Msg × Salt) (P2 : C × Salt × Seed) (T : Cache PK Msg Salt C Seed Coins Key) :
    Prop :=
  (T (.inl P1)).isSome = true ∨ (T (.inr P2)).isSome = true

/-- Away from the challenge's points, `progImpl` and the second phase's oracles agree. -/
theorem prog_agree (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (u : Msg) (salt : Salt)
    (g h : Coins × Seed × Key) (t : (advSpec PK Msg Salt C Seed Coins Key).Domain)
    (T : Cache PK Msg Salt C Seed Coins Key)
    (hT : ¬ badP (pk, u, salt) (enc pk u g.1, salt, g.2.1) T)
    (q : (advSpec PK Msg Salt C Seed Coins Key).Range t × Cache PK Msg Salt C Seed Coins Key →
      Prop) :
    Pr{let z ← (postImpl enc pk s (enc pk u g.1, salt) t).run T}[q z ∧
        ¬ badP (pk, u, salt) (enc pk u g.1, salt, g.2.1) z.2]
      = Pr{let z ← (progImpl enc pk s u salt g h t).run T}[q z ∧
        ¬ badP (pk, u, salt) (enc pk u g.1, salt, g.2.1) z.2] := by
  have hT1 : T (.inl (pk, u, salt)) = none := by
    by_contra hc
    exact hT (Or.inl (Option.ne_none_iff_isSome.1 hc))
  rcases t with (n | x) | ct
  · rfl
  · by_cases h1 : x = .inl (pk, u, salt)
    · subst h1
      have hA : Pr{let z ← (postImpl enc pk s (enc pk u g.1, salt)
          (.inl (.inr (.inl (pk, u, salt))))).run T}[q z ∧
            ¬ badP (pk, u, salt) (enc pk u g.1, salt, g.2.1) z.2] = 0 := by
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hc => hc.2 (Or.inl ?_)
        change z ∈ support ((RO (.inl (pk, u, salt))).run T) at hz
        rw [(ro_support hz).1]
        rfl
      have hB : Pr{let z ← (progImpl enc pk s u salt g h
          (.inl (.inr (.inl (pk, u, salt))))).run T}[q z ∧
            ¬ badP (pk, u, salt) (enc pk u g.1, salt, g.2.1) z.2] = 0 := by
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hc => hc.2 (Or.inl ?_)
        change z ∈ support ((progRO (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h
          (.inl (pk, u, salt))).run T) at hz
        simp only [progRO, ↓reduceIte, StateT.run_mk, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        simp
      rw [hA, hB]
    · by_cases h2 : x = .inr (enc pk u g.1, salt, g.2.1)
      · subst h2
        have hA : Pr{let z ← (postImpl enc pk s (enc pk u g.1, salt)
            (.inl (.inr (.inr (enc pk u g.1, salt, g.2.1))))).run T}[q z ∧
              ¬ badP (pk, u, salt) (enc pk u g.1, salt, g.2.1) z.2] = 0 := by
          refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hc => hc.2 (Or.inr ?_)
          change z ∈ support ((RO (.inr (enc pk u g.1, salt, g.2.1))).run T) at hz
          rw [(ro_support hz).1]
          rfl
        have hB : Pr{let z ← (progImpl enc pk s u salt g h
            (.inl (.inr (.inr (enc pk u g.1, salt, g.2.1))))).run T}[q z ∧
              ¬ badP (pk, u, salt) (enc pk u g.1, salt, g.2.1) z.2] = 0 := by
          refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hc => hc.2 (Or.inr ?_)
          change z ∈ support ((progRO (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h
            (.inr (enc pk u g.1, salt, g.2.1))).run T) at hz
          simp only [progRO, h1, ↓reduceIte, StateT.run_mk, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          simp
        rw [hA, hB]
      · change Pr{let z ← (RO x).run T}[_] = Pr{let z ← (progRO (pk, u, salt)
          (enc pk u g.1, salt, g.2.1) g h x).run T}[_]
        simp only [progRO, h1, h2, ↓reduceIte]
  · by_cases hct : ct = (enc pk u g.1, salt)
    · simp [postImpl, progImpl, QueryImpl.add, hct]
    · change Pr{let z ← (if ct = (enc pk u g.1, salt) then pure none
          else simImpl enc pk s (.inr ct)).run T}[_] = _
      simp only [hct, ↓reduceIte]
      rw [progDec_run enc pk s u salt g h ct hct, simDec_run, search_cq hT1 hct]
      rfl

/-- **The challenge's points.** Running the second phase from a table with the challenge's two
values written in, and from the table without them, gives outputs within the probability that
the second run ends with a table holding one of the two points. -/
theorem post_hop (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (u : Msg) (salt : Salt)
    (g h : Coins × Seed × Key) {α : Type} [MeasurableSpace α]
    (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α)
    (T : Cache PK Msg Salt C Seed Coins Key) :
    measureETVDist ((simulateQ (postImpl enc pk s (enc pk u g.1, salt)) oa).run'
        (progC (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h T))
      ((simulateQ (postImpl enc pk s (enc pk u g.1, salt)) oa).run' T)
      ≤ Pr{let z ← (simulateQ (postImpl enc pk s (enc pk u g.1, salt)) oa).run T}[
          badP (pk, u, salt) (enc pk u g.1, salt, g.2.1) z.2] := by
  have hproj := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (progImpl enc pk s u salt g h) (postImpl enc pk s (enc pk u g.1, salt))
    (progC (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h) (prog_proj enc pk s u salt g h) oa T
  have e : (simulateQ (postImpl enc pk s (enc pk u g.1, salt)) oa).run'
      (progC (pk, u, salt) (enc pk u g.1, salt, g.2.1) g h T)
      = (simulateQ (progImpl enc pk s u salt g h) oa).run' T := by
    rw [StateT.run'_eq, ← hproj, Functor.map_map, StateT.run'_eq]
    rfl
  rw [e, measureETVDist_comm]
  exact OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run'_le_prEvent_bad
    (postImpl enc pk s (enc pk u g.1, salt)) (progImpl enc pk s u salt g h)
    (badP (pk, u, salt) (enc pk u g.1, salt, g.2.1))
    (fun t T hT q => prog_agree enc pk s u salt g h t T hT q)
    (fun t T hT z hz => hT.elim (fun h1 => Or.inl (post_isSome enc pk s _ t T z hz _ h1))
      (fun h2 => Or.inr (post_isSome enc pk s _ t T z hz _ h2)))
    (fun t T hT z hz => hT.elim (fun h1 => Or.inl (prog_isSome enc pk s u salt g h t T z hz _ h1))
      (fun h2 => Or.inr (prog_isSome enc pk s u salt g h t T z hz _ h2))) oa T

/-- A run of the second phase only adds entries to the table. -/
theorem post_run_isSome (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (cs : C × Salt)
    {α : Type} (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α)
    (T : Cache PK Msg Salt C Seed Coins Key) (y : foDom PK Msg Salt C Seed)
    (hy : (T y).isSome = true) (z) (hz : z ∈ support ((simulateQ (postImpl enc pk s cs) oa).run T)) :
    (z.2 y).isSome = true :=
  OracleComp.simulateQ_run_preservesInv (postImpl enc pk s cs) (fun T => (T y).isSome = true)
    (fun t T hT z hz => post_isSome enc pk s cs t T z hz y hT) oa T hy z hz

/-! ## The challenge with fresh values -/

/-- The challenge and the second phase with fresh values: a message, a salt and the first
oracle's answer `g` drawn uniformly and not written in the table, and a uniform key. The run
returns the second phase's output and table, and the challenge's values. -/
noncomputable def chalF (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (pk : PK) (s : Seed) (st : B.State) (T : Cache PK Msg Salt C Seed Coins Key) :
    ProbComp ((Bool × Cache PK Msg Salt C Seed Coins Key) × Msg × Salt × (Coins × Seed × Key)) :=
  do
  let u ← $ᵗ Msg
  let salt ← $ᵗ Salt
  let g ← $ᵗ (Coins × Seed × Key)
  let K ← $ᵗ Key
  let z ← (simulateQ (postImpl enc pk s (enc pk u g.1, salt))
    (B.postChallenge st (enc pk u g.1, salt) K)).run T
  return (z, u, salt, g)

/-- The final table of a fresh run holds one of the challenge's two oracle points. -/
def badF (enc : PK → Msg → Coins → C)
    (x : PK × (Bool × Cache PK Msg Salt C Seed Coins Key) × Msg × Salt × (Coins × Seed × Key)) :
    Prop :=
  badP (x.1, x.2.2.1, x.2.2.2.1) (enc x.1 x.2.2.1 x.2.2.2.2.1, x.2.2.2.1, x.2.2.2.2.2.1) x.2.1.2

/-- The challenge key: the second oracle's third component in the real game, a uniform key in
the random one. Either way it is a uniform key. -/
theorem key_unif (real : Bool) {β : Type} (f : Key → ProbComp β) :
    (do
      let h ← $ᵗ (Coins × Seed × Key)
      let kR ← $ᵗ Key
      f (if real then h.2.2 else kR)) =ᵈ ($ᵗ Key >>= f) := by
  cases real
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact OracleComp.EvalDistEq.bind_const _ _
  · simp only [↓reduceIte]
    refine (FOTools.bindD_support _ fun h _ => OracleComp.EvalDistEq.bind_const _ _).trans ?_
    rw [SampleableType.uniformSample_prod_eq_bind, SampleableType.uniformSample_prod_eq_bind]
    simp only [bind_assoc, pure_bind]
    refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
    exact OracleComp.EvalDistEq.bind_const _ _

/-- **The challenge hop.** After a first phase that ends in the state `st` with the table `T`,
the challenge and second phase with decapsulation from the table are within the probability of
`badF` of the fresh run. -/
theorem chal_hop (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (real : Bool) (pk : PK) (s : Seed) (st : B.State) (T : Cache PK Msg Salt C Seed Coins Key) :
    measureETVDist (chalSF kgP enc dec B real pk s st T)
      ((fun w => w.1.1) <$> chalF kgP enc dec B pk s st T)
      ≤ Pr{let w ← chalF kgP enc dec B pk s st T}[badF enc (pk, w)] := by
  unfold chalSF chalF
  conv_lhs => simp only [map_bind, map_pure]
  refine tv_bind_le (β := Bool) _ _ _ _ _ fun u _ => ?_
  refine tv_bind_le (β := Bool) _ _ _ _ _ fun salt _ => ?_
  rcases hT1 : T (.inl (pk, u, salt)) with _ | v
  · rw [ro_run_none hT1]
    simp only [bind_assoc, pure_bind]
    refine tv_bind_le (β := Bool) _ _ _ _ _ fun g _ => ?_
    rcases hT2 : (T.cacheQuery (.inl (pk, u, salt)) g) (.inr (enc pk u g.1, salt, g.2.1))
      with _ | v2
    · rw [ro_run_none hT2]
      simp only [bind_assoc, pure_bind]
      rw [tv_congr_right _ (key_unif (Coins := Coins) (Seed := Seed) real _).symm,
        ((key_unif (Coins := Coins) (Seed := Seed) real _).symm).prEvent_eq]
      refine tv_bind_le (β := Bool) _ _ _ _ _ fun h _ => ?_
      refine tv_bind_le (β := Bool) _ _ _ _ _ fun kR _ => ?_
      refine (le_of_eq ?_).trans ((post_hop enc pk s u salt g h
        (B.postChallenge st (enc pk u g.1, salt) (if real then h.2.2 else kR)) T).trans
          (le_of_eq ?_))
      · simp only [StateT.run'_eq, map_eq_bind_pure_comp]
        rfl
      · rw [bind_pure_comp, prEvent_map]
        rfl
    · have hT2' : (T (.inr (enc pk u g.1, salt, g.2.1))).isSome = true := by
        rw [QueryCache.cacheQuery_of_ne _ _ Sum.inr_ne_inl] at hT2
        rw [hT2]; rfl
      refine (measureETVDist_le_one _ _).trans
        (le_of_eq (prEvent_eq_one_of_forall_mem_support _ _ fun w hw => ?_).symm)
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨K, -, z, hz, rfl⟩ := hw
      exact Or.inr (post_run_isSome enc pk s _ _ T _ hT2' z hz)
  · refine (measureETVDist_le_one _ _).trans
      (le_of_eq (prEvent_eq_one_of_forall_mem_support _ _ fun w hw => ?_).symm)
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨g, -, K, -, z, hz, rfl⟩ := hw
    exact Or.inl (post_run_isSome enc pk s _ _ T _ (by rw [hT1]; rfl) z hz)

/-! ## The whole game with fresh challenge values -/

/-- The first phase with decapsulation from the table, from the empty table. -/
noncomputable def preRun (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (pk : PK) (s : Seed) : ProbComp (B.State × Cache PK Msg Salt C Seed Coins Key) :=
  (simulateQ (simImpl enc pk s)
    (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) B.State)).run ∅

/-- The game with fresh challenge values: key generation, a uniform rejection seed, the first
phase with decapsulation from the table, and `chalF`. It returns the public key and `chalF`'s
output. -/
noncomputable def fGame (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary) :
    ProbComp (PK × (Bool × Cache PK Msg Salt C Seed Coins Key) × Msg × Salt ×
      (Coins × Seed × Key)) := do
  let kp ← kgP
  let s ← $ᵗ Seed
  let z ← preRun kgP enc dec B kp.1 s
  let w ← chalF kgP enc dec B kp.1 s z.1 z.2
  return (kp.1, w)

/-- **The fresh-challenge hop.** The game with decapsulation from the table and either bit is
within the probability of `badF` of the fresh game's output. -/
theorem sf_hop (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (real : Bool) :
    measureETVDist
      (do let kp ← kgP; let s ← $ᵗ Seed
          (simulateQ (simImpl enc kp.1 s) (gameP kgP enc dec B real kp.1)).run' ∅)
      ((fun x => x.2.1.1) <$> fGame kgP enc dec B)
      ≤ Pr{let x ← fGame kgP enc dec B}[badF enc x] := by
  unfold fGame preRun
  conv_lhs => simp only [map_bind, map_pure, sf_run]
  refine tv_bind_le (β := Bool) _ _ _ _ _ fun kp _ => ?_
  refine tv_bind_le (β := Bool) _ _ _ _ _ fun s _ => ?_
  refine tv_bind_le (β := Bool) _ _ _ _ _ fun z _ => ?_
  refine (le_of_eq ?_).trans ((chal_hop kgP enc dec B real kp.1 s z.1 z.2).trans (le_of_eq ?_))
  · rw [bind_pure_comp]
  · rw [bind_pure_comp, prEvent_map]

/-! ## Query bounds of the game as one program -/

theorem isQueryBoundP_false {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp spec α) : IsQueryBoundP oa (fun _ => False) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind t mx ih =>
    exact (isQueryBoundP_query_bind_iff _ t mx 0).2 ⟨Or.inl not_false, fun u => by simp only [ite_false]; exact ih u⟩

theorem liftL_bound (P : (advSpec PK Msg Salt C Seed Coins Key).Domain → Prop) [DecidablePred P]
    {α : Type} (oa : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) α) (n : ℕ)
    (h : IsQueryBoundP oa (fun t => P (.inl t)) n) :
    IsQueryBoundP (AnoROM.liftL (C := C × Salt) (K := Key) oa) P n := by
  have := IsQueryBoundP.simulateQ_of_step_le (cost := 1) (q := P)
    (impl := fun t => (query (spec := advSpec PK Msg Salt C Seed Coins Key) (.inl t) :
      OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)) h
    (fun t _ => (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    (fun t ht => (isQueryBoundP_query_iff _ _ _).2 fun h' => absurd h' ht)
  rw [mul_one] at this
  exact this

theorem refuse_step (cs : C × Salt) (P : (advSpec PK Msg Salt C Seed Coins Key).Domain → Prop)
    [DecidablePred P] (t : (advSpec PK Msg Salt C Seed Coins Key).Domain) :
    IsQueryBoundP (refuse cs t) P (if P t then 1 else 0) := by
  rcases t with t | ct
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [h]
  · dsimp only [refuse, QueryImpl.add]
    split_ifs with h1 h2 h2
    · trivial
    · trivial
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h h2

theorem gameP_bound (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (real : Bool) (pk : PK) (P : (advSpec PK Msg Salt C Seed Coins Key).Domain → Prop)
    [DecidablePred P] (n₁ m n₂ : ℕ)
    (h₁ : IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      P n₁)
    (h₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _) P n₂)
    (hE : IsQueryBoundP ((saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).encaps
      pk) (fun t => P (.inl t)) m)
    (hK : IsQueryBoundP (liftM ($ᵗ Key) : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key)
      Key) (fun t => P (.inl t)) 0) :
    IsQueryBoundP (gameP kgP enc dec B real pk) P (n₁ + m + n₂) := by
  unfold gameP
  refine isQueryBoundP_bind_le h₁ (m := m + n₂) (fun st _ => ?_) (by omega)
  refine isQueryBoundP_bind_le (liftL_bound P _ m hE) (m := n₂) (fun e _ => ?_) le_rfl
  refine isQueryBoundP_bind_le (liftL_bound P _ 0 hK) (m := n₂) (fun kR _ => ?_) (by omega)
  have := IsQueryBoundP.simulateQ_of_step_le (cost := 1) (impl := refuse e.1)
    (h₂ st e.1 (if real then e.2 else kR))
    (fun t ht => by simpa [ht] using refuse_step e.1 P t)
    (fun t ht => by simpa [ht] using refuse_step e.1 P t)
  rw [mul_one] at this
  exact this

theorem liftM_bound_isG {α : Type} (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : OracleComp (unifSpec + foSpec PK Msg Salt C Seed Coins Key) α)
      (fun t => isG (C := C) (.inl t) = true) 0 :=
  (isQueryBoundP_liftM_isRight oa).of_imp fun t ht => by
    rcases t with n | x
    · exact absurd ht (by simp [isG])
    · rfl

theorem encaps_boundG (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg) (pk : PK) :
    IsQueryBoundP ((saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).encaps pk)
      (fun t => isG (C := C) (.inl t) = true) 1 := by
  rw [encaps_eq]
  refine isQueryBoundP_bind_le (liftM_bound_isG _) (m := 1) (fun u _ => ?_) (by omega)
  refine isQueryBoundP_bind_le (liftM_bound_isG _) (m := 1) (fun salt _ => ?_) (by omega)
  refine (isQueryBoundP_query_bind_iff _ _ _ 1).2 ⟨Or.inr Nat.one_pos, fun g => ?_⟩
  simp only [isG, ↓reduceIte]
  exact (isQueryBoundP_query_bind_iff _ _ _ 0).2 ⟨Or.inl (by simp), fun h => trivial⟩

/-- The game as one program makes at most `qG₁ + 1 + qG₂` queries to the first oracle. -/
theorem gameP_boundG (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (real : Bool) (pk : PK) (qG₁ qG₂ : ℕ)
    (hG₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) qG₁)
    (hG₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) qG₂) :
    IsQueryBoundP (gameP kgP enc dec B real pk) (fun t => isG t = true) (qG₁ + 1 + qG₂) :=
  gameP_bound kgP enc dec B real pk _ qG₁ 1 qG₂ (hG₁ pk) hG₂ (encaps_boundG kgP enc dec pk)
    (liftM_bound_isG _)

/-- The game as one program makes at most `qD₁ + qD₂` decapsulation queries. -/
theorem gameP_boundD (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (real : Bool) (pk : PK) (qD₁ qD₂ : ℕ)
    (hD₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isD t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isD t = true) qD₂) :
    IsQueryBoundP (gameP kgP enc dec B real pk) (fun t => isD t = true) (qD₁ + qD₂) := by
  have := gameP_bound kgP enc dec B real pk _ qD₁ 0 qD₂ (hD₁ pk) hD₂
    ((isQueryBoundP_false _).of_imp fun t ht => by simp [isD] at ht)
    ((isQueryBoundP_false _).of_imp fun t ht => by simp [isD] at ht)
  simpa using this

/-! ## IND-CCA up to the fresh game's bad event -/

theorem boolDist_le_tv (mx my : ProbComp Bool) : 𝒟[mx].boolDist 𝒟[my] ≤ measureETVDist mx my :=
  measure_absDiff_apply_le_measureETVDist mx my (measurableSet_singleton true)

/-- **IND-CCA up to the fresh game.** If the encryption is `γ`-spread at every key pair and the
adversary's two phases make at most `qG₁`, `qG₂` queries to the first oracle and `qD₁`, `qD₂`
decapsulation queries, its IND-CCA advantage against `saltedFO` in the random oracle model is
at most twice the decapsulation simulation's term plus twice the probability of `badF` in the
fresh game. -/
theorem adv_le_bad (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (γ : ℝ≥0∞) (hγ : ∀ kp ∈ support kgP, ∀ u c, Pr{let r ← $ᵗ Coins}[enc kp.1 u r = c] ≤ γ)
    (qG₁ qG₂ qD₁ qD₂ : ℕ)
    (hG₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) qG₁)
    (hG₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) qG₂)
    (hD₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isD t = true) qD₁)
    (hD₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isD t = true) qD₂) :
    (saltedFO kgP enc dec).IND_CCA_Advantage (ProbCompRuntime.rom (foSpec PK Msg Salt C Seed Coins Key)) B
      ≤ 2 * (expCorrErr enc dec kgP * ((qG₁ + 1 + qG₂ : ℕ) + (qD₁ + qD₂ : ℕ))
          + γ * (qD₁ + qD₂ : ℕ))
        + 2 * Pr{let x ← fGame kgP enc dec B}[badF enc x] := by
  rw [AnoROM.ind_advantage_eqR, ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist,
    indExp_run, indExp_run]
  have hD := fun real => decaps_sim_kg enc dec kgP γ hγ (gameP kgP enc dec B real)
    (qG₁ + 1 + qG₂) (qD₁ + qD₂)
    (fun pk => gameP_boundG kgP enc dec B real pk qG₁ qG₂ hG₁ hG₂)
    (fun pk => gameP_boundD kgP enc dec B real pk qD₁ qD₂ hD₁ hD₂)
  have hS := sf_hop kgP enc dec B
  let SF : Bool → ProbComp Bool := fun real => do
    let kp ← kgP
    let s ← $ᵗ Seed
    (simulateQ (simImpl enc kp.1 s) (gameP kgP enc dec B real kp.1)).run' ∅
  let Fp := (fun x => x.2.1.1) <$> fGame kgP enc dec B
  refine (boolDist_le_tv _ _).trans ?_
  refine (measureETVDist_triangle _ (SF true) _).trans ?_
  refine (add_le_add (hD true) (measureETVDist_triangle _ Fp _)).trans ?_
  refine (add_le_add le_rfl (add_le_add (hS true) (measureETVDist_triangle _ (SF false) _))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add ((measureETVDist_comm _ _).trans_le (hS false))
      ((measureETVDist_comm _ _).trans_le (hD false))))).trans (le_of_eq ?_)
  push_cast
  ring

/-! ## Counting the table's entries -/

/-- The second oracle's queries. -/
def isH : (ℕ ⊕ foDom PK Msg Salt C Seed) ⊕ (C × Salt) → Bool
  | .inl (.inr (.inr _)) => true
  | _ => false

/-- A run of the oracle at `x` adds no entry other than `x`. -/
theorem ro_new {x : foDom PK Msg Salt C Seed} {T : Cache PK Msg Salt C Seed Coins Key}
    {z : (Coins × Seed × Key) × Cache PK Msg Salt C Seed Coins Key}
    (hz : z ∈ support ((RO x).run T)) (y : foDom PK Msg Salt C Seed)
    (hy : (z.2 y).isSome = true) : (T y).isSome = true ∨ y = x := by
  by_cases h : y = x
  · exact Or.inr h
  · left
    rw [randomOracle.run_eq] at hz
    rcases hx : T x with _ | v
    · rw [hx] at hz
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, -, rfl⟩ := hz
      rwa [QueryCache.cacheQuery_of_ne _ _ h] at hy
    · rw [hx] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hy

/-- A step adds at most one entry: the point of an oracle query, or a point of the second
oracle at a decapsulation query. -/
def AddsOne (t : (advSpec PK Msg Salt C Seed Coins Key).Domain)
    (T T' : Cache PK Msg Salt C Seed Coins Key) : Prop :=
  ∃ l : List (foDom PK Msg Salt C Seed), l.length ≤ 1 ∧ ∀ y, (T' y).isSome = true →
    (T y).isSome = true ∨ (y ∈ l ∧ (t = .inl (.inr y) ∨ (isD t = true ∧ y.isRight = true)))

theorem sim_adds (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed)
    (t : (advSpec PK Msg Salt C Seed Coins Key).Domain) (T : Cache PK Msg Salt C Seed Coins Key)
    (z) (hz : z ∈ support ((simImpl enc pk s t).run T)) : AddsOne t T z.2 := by
  rcases t with (n | x) | ct
  · change z ∈ support ((ROM (.inl n)).run T) at hz
    rw [roSim.run_apply_inl, support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨[], by simp, fun y hy => Or.inl hy⟩
  · change z ∈ support ((RO x).run T) at hz
    refine ⟨[x], by simp, fun y hy => ?_⟩
    rcases ro_new hz y hy with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨List.mem_singleton_self _, Or.inl rfl⟩
  · rw [simDec_run, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨[.inr (ct.1, ct.2, (search enc pk (tabOf T) ct.1 ct.2).getD s)], by simp,
      fun y hy => ?_⟩
    rcases ro_new hw y hy with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨List.mem_singleton_self _, Or.inr ⟨rfl, rfl⟩⟩

theorem post_adds (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (cs : C × Salt)
    (t : (advSpec PK Msg Salt C Seed Coins Key).Domain) (T : Cache PK Msg Salt C Seed Coins Key)
    (z) (hz : z ∈ support ((postImpl enc pk s cs t).run T)) : AddsOne t T z.2 := by
  rcases t with t | ct
  · exact sim_adds enc pk s (.inl t) T z hz
  · change z ∈ support ((if ct = cs then pure none else simImpl enc pk s (.inr ct)).run T) at hz
    by_cases hct : ct = cs
    · simp only [hct, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨[], by simp, fun y hy => Or.inl hy⟩
    · simp only [hct, ↓reduceIte] at hz
      exact sim_adds enc pk s _ T z hz

theorem keysG_step {t : (advSpec PK Msg Salt C Seed Coins Key).Domain}
    {T T' : Cache PK Msg Salt C Seed Coins Key} (h : AddsOne t T T') :
    ∃ l : List (PK × Msg × Salt), l.length ≤ (if isG t = true then 1 else 0) ∧
      ∀ p, (T' (.inl p)).isSome = true → p ∈ l ∨ (T (.inl p)).isSome = true := by
  obtain ⟨l, hl, hy⟩ := h
  by_cases hg : isG t = true
  · refine ⟨l.filterMap Sum.getLeft?, ?_, fun p hp => ?_⟩
    · simp only [hg, ↓reduceIte]
      exact (List.length_filterMap_le _ _).trans hl
    · rcases hy _ hp with h | ⟨hm, -⟩
      · exact Or.inr h
      · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, rfl⟩)
  · refine ⟨[], by simp, fun p hp => ?_⟩
    rcases hy _ hp with h | ⟨-, e | ⟨-, e⟩⟩
    · exact Or.inr h
    · subst e
      exact absurd rfl hg
    · exact absurd e (by simp)

theorem keysH_step {t : (advSpec PK Msg Salt C Seed Coins Key).Domain}
    {T T' : Cache PK Msg Salt C Seed Coins Key} (h : AddsOne t T T') :
    ∃ l : List (C × Salt × Seed), l.length ≤ (if (isH t || isD t) = true then 1 else 0) ∧
      ∀ q, (T' (.inr q)).isSome = true → q ∈ l ∨ (T (.inr q)).isSome = true := by
  obtain ⟨l, hl, hy⟩ := h
  by_cases hg : (isH t || isD t) = true
  · refine ⟨l.filterMap Sum.getRight?, ?_, fun q hq => ?_⟩
    · simp only [hg, ↓reduceIte]
      exact (List.length_filterMap_le _ _).trans hl
    · rcases hy _ hq with h | ⟨hm, -⟩
      · exact Or.inr h
      · exact Or.inl (List.mem_filterMap.2 ⟨_, hm, rfl⟩)
  · refine ⟨[], by simp, fun q hq => ?_⟩
    rcases hy _ hq with h | ⟨-, e | ⟨e, -⟩⟩
    · exact Or.inr h
    · subst e
      exact absurd rfl hg
    · exact absurd (by simp [e]) hg

/-- The first phase's table has at most `n` entries of the first oracle when the first phase
makes at most `n` queries to it. -/
theorem pre_keysG (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (pk : PK) (s : Seed) (n : ℕ)
    (hq : IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) n)
    (z) (hz : z ∈ support (preRun kgP enc dec B pk s)) :
    ∃ l : List (PK × Msg × Salt), l.length ≤ n ∧ ∀ p, (z.2 (.inl p)).isSome = true → p ∈ l := by
  obtain ⟨l, hl, h⟩ := run_keys (simImpl enc pk s) isG (fun T p => (T (.inl p)).isSome = true)
    (fun t S z hz => keysG_step (sim_adds enc pk s t S z hz)) _ n hq ∅ []
    (fun p hp => by simp at hp) z hz
  exact ⟨l, by simpa using hl, h⟩

theorem pre_keysH (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (pk : PK) (s : Seed) (n : ℕ)
    (hq : IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => (isH t || isD t) = true) n)
    (z) (hz : z ∈ support (preRun kgP enc dec B pk s)) :
    ∃ l : List (C × Salt × Seed), l.length ≤ n ∧ ∀ q, (z.2 (.inr q)).isSome = true → q ∈ l := by
  obtain ⟨l, hl, h⟩ := run_keys (simImpl enc pk s) (fun t => isH t || isD t)
    (fun T q => (T (.inr q)).isSome = true)
    (fun t S z hz => keysH_step (sim_adds enc pk s t S z hz)) _ n hq ∅ []
    (fun q hq => by simp at hq) z hz
  exact ⟨l, by simpa using hl, h⟩

theorem post_keysG (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (cs : C × Salt) {α : Type}
    (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α) (n : ℕ)
    (hq : IsQueryBoundP oa (fun t => isG t = true) n) (T : Cache PK Msg Salt C Seed Coins Key)
    (l₀ : List (PK × Msg × Salt)) (hT : ∀ p, (T (.inl p)).isSome = true → p ∈ l₀)
    (z) (hz : z ∈ support ((simulateQ (postImpl enc pk s cs) oa).run T)) :
    ∃ l : List (PK × Msg × Salt), l.length ≤ n + l₀.length ∧
      ∀ p, (z.2 (.inl p)).isSome = true → p ∈ l :=
  run_keys (postImpl enc pk s cs) isG (fun T p => (T (.inl p)).isSome = true)
    (fun t S z hz => keysG_step (post_adds enc pk s cs t S z hz)) oa n hq T l₀ hT z hz

theorem post_keysH (enc : PK → Msg → Coins → C) (pk : PK) (s : Seed) (cs : C × Salt) {α : Type}
    (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α) (n : ℕ)
    (hq : IsQueryBoundP oa (fun t => (isH t || isD t) = true) n)
    (T : Cache PK Msg Salt C Seed Coins Key)
    (l₀ : List (C × Salt × Seed)) (hT : ∀ q, (T (.inr q)).isSome = true → q ∈ l₀)
    (z) (hz : z ∈ support ((simulateQ (postImpl enc pk s cs) oa).run T)) :
    ∃ l : List (C × Salt × Seed), l.length ≤ n + l₀.length ∧
      ∀ q, (z.2 (.inr q)).isSome = true → q ∈ l :=
  run_keys (postImpl enc pk s cs) (fun t => isH t || isD t) (fun T q => (T (.inr q)).isSome = true)
    (fun t S z hz => keysH_step (post_adds enc pk s cs t S z hz)) oa n hq T l₀ hT z hz

theorem boundHD {α : Type} (oa : OracleComp (advSpec PK Msg Salt C Seed Coins Key) α)
    (nH nD : ℕ) (hH : IsQueryBoundP oa (fun t => isH t = true) nH)
    (hD : IsQueryBoundP oa (fun t => isD t = true) nD) :
    IsQueryBoundP oa (fun t => (isH t || isD t) = true) (nH + nD) :=
  (isQueryBoundP_congr_pred fun t => by simp [Bool.or_eq_true]).1 (hH.or hD)

/-! ## The second oracle's challenge point -/

/-- **The second oracle's point is guessed with probability at most `(qH + qD) / |Seed|`.** The
fresh game's table ends with the challenge's second oracle point with probability at most the
number of queries to the second oracle and to decapsulation over `|Seed|`: the point's seed is
uniform and never used. -/
theorem badH_le [Fintype Seed] (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (qH₁ qH₂ qD₁ qD₂ : ℕ)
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
    Pr{let x ← fGame kgP enc dec B}[(x.2.1.2 (.inr (enc x.1 x.2.2.1 x.2.2.2.2.1, x.2.2.2.1,
      x.2.2.2.2.2.1))).isSome = true]
      ≤ ((qH₁ + qD₁ + (qH₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Seed := by
  unfold fGame chalF
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun kp _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun s _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  obtain ⟨l₁, hl₁, hz₁⟩ :=
    pre_keysH kgP enc dec B kp.1 s _ (boundHD _ _ _ (hH₁ kp.1) (hD₁ kp.1)) z hz
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun u _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun salt _ => ?_
  rw [SampleableType.uniformSample_prod_eq_bind Coins (Seed × Key)]
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a _ => ?_
  rw [SampleableType.uniformSample_prod_eq_bind Seed Key]
  simp only [bind_assoc, pure_bind]
  refine prEvent_indep_le ($ᵗ Seed) (do
      let k ← $ᵗ Key
      let K ← $ᵗ Key
      let zf ← (simulateQ (postImpl enc kp.1 s (enc kp.1 u a, salt))
        (B.postChallenge z.1 (enc kp.1 u a, salt) K)).run z.2
      pure (k, zf))
    (fun sd v => (kp.1, v.2, u, salt, (a, sd, v.1))) _ (by simp only [bind_assoc, pure_bind]) _
    fun v hv => ?_
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
  obtain ⟨k, -, K, -, zf, hzf, rfl⟩ := hv
  obtain ⟨l₂, hl₂, hz₂⟩ := post_keysH enc kp.1 s _ _ _
    (boundHD _ _ _ (hH₂ z.1 (enc kp.1 u a, salt) K) (hD₂ z.1 (enc kp.1 u a, salt) K))
    z.2 l₁ hz₁ zf hzf
  calc _ ≤ Pr{let sd ← $ᵗ Seed}[sd ∈ l₂.map fun q => q.2.2] :=
        prEvent_mono_of_support _ _ _ fun sd _ h => List.mem_map.2 ⟨_, hz₂ _ h, rfl⟩
    _ ≤ (l₂.map fun q => q.2.2).length / Fintype.card Seed :=
        SampleableType.prEvent_uniformSample_mem_le _
    _ ≤ _ := by
        rw [List.length_map]
        gcongr
        exact_mod_cast hl₂.trans (by omega)

/-! ## The first oracle's challenge point and the encryption's IND-CPA -/

/-- An adversary against the one-time IND-CPA security of an encryption with explicit coins, in
the shape of VCVio's `IND_CPA_OneTime_Adversary`: it chooses two messages from the public key,
then guesses from the challenge ciphertext. -/
structure CPAAdversary (PK Msg C : Type) where
  /-- The state carried from the first phase to the second. -/
  State : Type
  /-- The two challenge messages and a state, from the public key. -/
  chooseMessages : PK → ProbComp (Msg × Msg × State)
  /-- The guess, from the state and the challenge ciphertext. -/
  distinguish : State → C → ProbComp Bool

/-- The one-time IND-CPA experiment of `(kgP, enc)` with its bit fixed: the first message is
encrypted if `b`, the second otherwise, with uniform coins. It is the body of VCVio's
`IND_CPA_OneTime_Experiment` for the scheme that encrypts with uniform coins. -/
noncomputable def cpaExp (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (A : CPAAdversary PK Msg C) (b : Bool) : ProbComp Bool := do
  let kp ← kgP
  let m ← A.chooseMessages kp.1
  let r ← $ᵗ Coins
  A.distinguish m.2.2 (enc kp.1 (if b then m.1 else m.2.1) r)

/-- The one-time IND-CPA advantage: the distance between the experiments' probabilities of
`true`, the form VCVio's `IND_CPA_OneTime_Advantage_eq_boolDist` gives its advantage at the
`ProbComp` runtime. -/
noncomputable def cpaAdvantage (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (A : CPAAdversary PK Msg C) : ℝ≥0∞ :=
  𝒟[cpaExp kgP enc A true].boolDist 𝒟[cpaExp kgP enc A false]

/-- **The reduction to IND-CPA.** It draws a rejection seed and runs the first phase with the
random oracle simulated and decapsulation from the table, then chooses a uniform message `u`, a
uniform salt and a second uniform message. On the challenge ciphertext `c` it runs the second
phase on `(c, salt)` with a uniform key, the oracle simulated and decapsulation from the table,
and answers whether the table holds the first oracle's point `(pk, u, salt)`. It never uses the
secret key. -/
noncomputable def cpaRed (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary) :
    CPAAdversary PK Msg C where
  State := PK × Seed × B.State × Cache PK Msg Salt C Seed Coins Key × Msg × Salt
  chooseMessages pk := do
    let s ← $ᵗ Seed
    let z ← preRun kgP enc dec B pk s
    let u ← $ᵗ Msg
    let salt ← $ᵗ Salt
    let u' ← $ᵗ Msg
    return (u, u', (pk, s, z.1, z.2, u, salt))
  distinguish st c := do
    let K ← $ᵗ Key
    let zf ← (simulateQ (postImpl enc st.1 st.2.1 (c, st.2.2.2.2.2))
      (B.postChallenge st.2.2.1 (c, st.2.2.2.2.2) K)).run st.2.2.2.1
    return (zf.2 (.inl (st.1, st.2.2.2.2.1, st.2.2.2.2.2))).isSome

/-- With the first message encrypted, the reduction answers `true` with the probability that the
fresh game's table ends with the first oracle's challenge point. -/
theorem badG_eq (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary) :
    Pr{let x ← fGame kgP enc dec B}[(x.2.1.2 (.inl (x.1, x.2.2.1, x.2.2.2.1))).isSome = true]
      = 𝒟[cpaExp kgP enc (cpaRed kgP enc dec B) true] {true} := by
  rw [← prEvent_eq_evalDist_singleton]
  unfold fGame chalF cpaExp cpaRed
  simp only [bind_assoc, pure_bind, ↓reduceIte]
  refine prEvent_bind_congr_support' _ _ _ _ _ fun kp _ => ?_
  refine prEvent_bind_congr_support' _ _ _ _ _ fun s _ => ?_
  refine prEvent_bind_congr_support' _ _ _ _ _ fun z _ => ?_
  refine prEvent_bind_congr_support' _ _ _ _ _ fun u _ => ?_
  refine prEvent_bind_congr_support' _ _ _ _ _ fun salt _ => ?_
  symm
  refine prEvent_bind_drop _ _ _ _ _ fun u' _ => ?_
  rw [SampleableType.uniformSample_prod_eq_bind Coins (Seed × Key)]
  simp only [bind_assoc, pure_bind]
  refine prEvent_bind_congr_support' _ _ _ _ _ fun r _ => ?_
  symm
  refine prEvent_bind_drop _ _ _ _ _ fun b _ => ?_
  refine prEvent_bind_congr_support' _ _ _ _ _ fun K _ => ?_
  refine prEvent_bind_congr_support' _ _ _ _ _ fun zf _ => ?_
  rfl

/-- With the second message encrypted, the reduction answers `true` with probability at most
`(qG₁ + qG₂) / |Msg|`: its message `u` is uniform and never used before the answer. -/
theorem cpa_false_le [Fintype Msg] (kgP : ProbComp (PK × SK)) (enc : PK → Msg → Coins → C)
    (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
    (qG₁ qG₂ : ℕ)
    (hG₁ : ∀ pk, IsQueryBoundP (B.preChallenge pk : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) qG₁)
    (hG₂ : ∀ st cs K, IsQueryBoundP
      (B.postChallenge st cs K : OracleComp (advSpec PK Msg Salt C Seed Coins Key) _)
      (fun t => isG t = true) qG₂) :
    𝒟[cpaExp kgP enc (cpaRed kgP enc dec B) false] {true}
      ≤ ((qG₁ + qG₂ : ℕ) : ℝ≥0∞) / Fintype.card Msg := by
  rw [← prEvent_eq_evalDist_singleton]
  unfold cpaExp cpaRed
  simp only [bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun kp _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun s _ => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  obtain ⟨l₁, hl₁, hz₁⟩ := pre_keysG kgP enc dec B kp.1 s _ (hG₁ kp.1) z hz
  refine prEvent_indep_le ($ᵗ Msg) (do
      let salt ← $ᵗ Salt
      let u' ← $ᵗ Msg
      let r ← $ᵗ Coins
      let K ← $ᵗ Key
      let zf ← (simulateQ (postImpl enc kp.1 s (enc kp.1 u' r, salt))
        (B.postChallenge z.1 (enc kp.1 u' r, salt) K)).run z.2
      pure (salt, zf.2))
    (fun u v => (v.2 (.inl (kp.1, u, v.1))).isSome) _ (by simp only [bind_assoc, pure_bind]) _
    fun v hv => ?_
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
  obtain ⟨salt, -, u', -, r, -, K, -, zf, hzf, rfl⟩ := hv
  obtain ⟨l₂, hl₂, hz₂⟩ := post_keysG enc kp.1 s _ _ _ (hG₂ z.1 (enc kp.1 u' r, salt) K)
    z.2 l₁ hz₁ zf hzf
  calc _ ≤ Pr{let u ← $ᵗ Msg}[u ∈ l₂.map fun p => p.2.1] :=
        prEvent_mono_of_support _ _ _ fun u _ h => List.mem_map.2 ⟨_, hz₂ _ h, rfl⟩
    _ ≤ (l₂.map fun p => p.2.1).length / Fintype.card Msg :=
        SampleableType.prEvent_uniformSample_mem_le _
    _ ≤ _ := by
        rw [List.length_map]
        gcongr
        exact_mod_cast hl₂.trans (by omega)

/-- **The fresh game's bad event.** Its probability is at most the IND-CPA advantage of
`cpaRed B`, plus `(qG₁ + qG₂) / |Msg|` for the first oracle's point, plus
`(qH₁ + qD₁ + qH₂ + qD₂) / |Seed|` for the second's. -/
theorem badF_le [Fintype Msg] [Fintype Seed] (kgP : ProbComp (PK × SK))
    (enc : PK → Msg → Coins → C) (dec : SK → C → Msg)
    (B : (saltedFO (Salt := Salt) (Seed := Seed) (Key := Key) kgP enc dec).IND_CCA_Adversary)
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
    Pr{let x ← fGame kgP enc dec B}[badF enc x]
      ≤ cpaAdvantage kgP enc (cpaRed kgP enc dec B) + ((qG₁ + qG₂ : ℕ) : ℝ≥0∞) / Fintype.card Msg
        + ((qH₁ + qD₁ + (qH₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Seed := by
  unfold badF badP
  refine (prEvent_or_le _ _ _).trans
    (add_le_add ?_ (badH_le kgP enc dec B qH₁ qH₂ qD₁ qD₂ hH₁ hH₂ hD₁ hD₂))
  rw [badG_eq]
  refine (Measure.apply_true_le_add_boolDist _ 𝒟[cpaExp kgP enc (cpaRed kgP enc dec B) false]).trans
    ?_
  rw [add_comm]
  exact add_le_add le_rfl (cpa_false_le kgP enc dec B qG₁ qG₂ hG₁ hG₂)

/-- **IND-CCA of `saltedFO` in the classical random oracle model.** Let the encryption
`(kgP, enc, dec)` be `δ`-correct (`expCorrErr enc dec kgP ≤ δ`) and `γ`-spread at every key pair
`kgP` outputs, and let the adversary's first phase make at most `qG₁`, `qH₁` and `qD₁` queries to
the first oracle, the second oracle and decapsulation, and its second phase at most `qG₂`, `qH₂`
and `qD₂`, whatever its inputs. Its IND-CCA advantage against `saltedFO` with the oracle lazily
sampled is at most
`2 * (δ * (qG₁ + 1 + qG₂ + qD₁ + qD₂) + γ * (qD₁ + qD₂))`
`+ 2 * (cpaAdvantage kgP enc (cpaRed B) + (qG₁ + qG₂) / |Msg| + (qH₁ + qD₁ + qH₂ + qD₂) / |Seed|)`.
The first term is the decapsulation simulation's (`decaps_sim_kg`) for the game as one program,
counted once for each bit. The second is the challenge's two oracle points: the first is reached
with the IND-CPA advantage of `cpaRed B`, a reduction that simulates the oracle and decapsulation
without the secret key, plus a guess of a uniform message; the second only by a guess of a
uniform seed. -/
theorem saltedFO_indcca [Fintype Msg] [Fintype Seed] (kgP : ProbComp (PK × SK))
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
    (saltedFO kgP enc dec).IND_CCA_Advantage (ProbCompRuntime.rom (foSpec PK Msg Salt C Seed Coins Key)) B
      ≤ 2 * (δ * ((qG₁ + 1 + qG₂ : ℕ) + (qD₁ + qD₂ : ℕ)) + γ * (qD₁ + qD₂ : ℕ))
        + 2 * (cpaAdvantage kgP enc (cpaRed kgP enc dec B)
          + ((qG₁ + qG₂ : ℕ) : ℝ≥0∞) / Fintype.card Msg
          + ((qH₁ + qD₁ + (qH₂ + qD₂) : ℕ) : ℝ≥0∞) / Fintype.card Seed) := by
  refine (adv_le_bad kgP enc dec B γ hγ qG₁ qG₂ qD₁ qD₂ hG₁ hG₂ hD₁ hD₂).trans ?_
  gcongr
  exact badF_le kgP enc dec B qG₁ qG₂ qH₁ qH₂ qD₁ qD₂ hG₁ hG₂ hH₁ hH₂ hD₁ hD₂

end CCA

end SaltedFO

end PQSAP
