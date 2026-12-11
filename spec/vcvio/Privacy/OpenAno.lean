/-
Privacy/OpenAno.lean -- a KEM's anonymity with the challenge ciphertext also decapsulated under
both keys (`openAnoAdvantage`, `XWingANO.lean`), from its IND-CCA, its ANO-CCA and its rejection
pseudorandomness.

`openExp` gives the adversary the challenge ciphertext `c*`, encapsulated under key `b`, and a
uniform key, and answers decapsulation queries under both keys at every ciphertext, `c*`
included. Under key `b`, `c*` decapsulates to the encapsulated key; under the other key, to
whatever the KEM's rejection gives. The proof replaces each in turn by a uniform value, after
which only `c*` depends on `b`.

Rejection pseudorandomness (`rpAdvantage`): for two honestly generated key pairs, an
encapsulation `c*` under the first key, decapsulated under the second, is indistinguishable from
a uniform key, for an adversary that has decapsulation oracles under both keys, which refuse
`c*` after the challenge. For a KEM with implicit rejection in the Fujisaki-Okamoto style, where
a rejected ciphertext `c` decapsulates to `J(z, c)` for a secret `z`, the expected route is
that `c*` is rejected under the second key (robustness), that `J(z, ·)` is pseudorandom at `c*`,
and a guessing term for decapsulation queries at `c*` before the challenge. This file does not
prove that: the core KEM here (`PQSAP.KEM`) does not model ML-KEM's structure, and
`rpAdvantage` is a named term. Bao and Pan (ePrint 2026/396, full version, Theorem 6) prove it
for ML-KEM-768 on paper as WCPR-CCA, with `G` a classical random oracle and `J` a PRF: at most a
collision term for `H(pk)` on two honest keys, `J`'s PRF advantage, and `2^-γ` for a γ-spread
K-PKE. Their game has one stage and gives the adversary the bit. `rpExp` has decapsulation
queries before the challenge, so carrying their bound over adds a term for such a query that
hits `c*`, and a factor 2 between the two advantage conventions. Their Theorem 4 bounds
`openAnoAdvantage` itself (`XWingANO.lean`).

PROVED (`openAno_le`): for every KEM `K` of the core model with perfect correctness and every
adversary `A`,

  openAnoAdvantage K A ≤ IND-CCA(redOI true A) + rpAdvantage (redOR true A) + ANO-CCA(redOA A)
                         + rpAdvantage (redOR false A) + IND-CCA(redOI false A),

with IND-CCA and ANO-CCA VCVio's games in the standard model (`KEMScheme.IND_CCA_Advantage`,
the key-revealing `KEMScheme.ANO_CCA_Advantage`), as in `xwingSuite`. For each `b`, three
experiments:

  1. `openExp b`, the open experiment (`XWingANO.lean`);
  2. `h1Exp b`, the challenge ciphertext answered under key `b` by a uniform `u`. The distance is
     the IND-CCA advantage of `redOI b`, whose challenge key plays key `b` and which answers
     `(b, c*)` with its challenge key (`hop1`); perfect correctness makes the real case `openExp`;
  3. `h2Exp b`, the challenge ciphertext answered under the other key by a second uniform value.
     The distance is the rejection pseudorandomness advantage of `redOR b`, whose first key plays
     key `b` (`hop2`).

`h2Exp true` and `h2Exp false` differ only in the key that encapsulated `c*`: their distance is
the ANO-CCA advantage of `redOA`, which ignores its challenge key and answers `c*` under key `j`
with its own uniform `u_j` (`hop3`).

PROVED (`xwing_anocca_std`, `xwingSuite_ano_bound`): with this bound in place of
`openAnoAdvantage`, X-Wing's ANO-CCA in the random oracle model rests on X-Wing's IND-CCA (both
halves' terms, `XWingSuite.lean`), ML-KEM-768's IND-CCA and ANO-CCA in the standard model, and
its rejection pseudorandomness.

NOT PROVED HERE: rejection pseudorandomness for ML-KEM-768, which is a named term, cited above; the
correctness error of ML-KEM (perfect correctness stands in for it, as elsewhere in the package).
-/
import Privacy.XWingSuite

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace OpenAno

variable (K : KEM) [SampleableType K.Coins] [SampleableType K.SS] [DecidableEq K.CT]

/-! ## Rejection pseudorandomness -/

/-- Rejection pseudorandomness with the bit fixed: the challenge `c*` is an encapsulation under
the first key, and the adversary gets its decapsulation under the second key if `real`, a uniform
key otherwise. Its decapsulation oracles answer under both keys and refuse `c*` after the
challenge, as in VCVio's ANO-CCA game. -/
noncomputable def rpExp (A : K.toScheme.ANO_CCA_Adversary) (real : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ K.Coins
  let kc1 ← $ᵗ K.Coins
  let st ← simulateQ (K.toScheme.ANO_CCA_preChallengeImpl (K.keygen kc0).2 (K.keygen kc1).2)
    (A.preChallenge (K.keygen kc0).1 (K.keygen kc1).1)
  let ec ← $ᵗ K.Coins
  let u ← $ᵗ K.SS
  simulateQ (K.toScheme.ANO_CCA_postChallengeImpl (K.keygen kc0).2 (K.keygen kc1).2
      (K.encaps (K.keygen kc0).1 ec).2)
    (A.postChallenge st (K.encaps (K.keygen kc0).1 ec).2
      (if real then K.decaps (K.keygen kc1).2 (K.encaps (K.keygen kc0).1 ec).2 else u))

/-- Rejection pseudorandomness: the distance between the two experiments of `rpExp`. -/
noncomputable def rpAdvantage (A : K.toScheme.ANO_CCA_Adversary) : ℝ≥0∞ :=
  𝒟[rpExp K A true].boolDist 𝒟[rpExp K A false]

/-! ## The hybrid experiments -/

/-- Decapsulation under both keys, with the ciphertext `cS` answered by `v j` under key `j`. -/
noncomputable def patchImpl (sk0 sk1 : K.SK) (cS : K.CT) (v : Bool → K.SS) :
    QueryImpl K.toScheme.ANO_CCA_oracleSpec ProbComp :=
  QueryImpl.add unifSpec.passthrough fun bc =>
    if bc.2 = cS then pure (some (v bc.1))
    else pure (some (K.decaps (if bc.1 then sk1 else sk0) bc.2))

omit [SampleableType K.SS] in
/-- With `cS` answered by its own decapsulations, the patched oracle is the unpatched one. -/
theorem patch_self (sk0 sk1 : K.SK) (cS : K.CT) {α : Type}
    (oa : OracleComp K.toScheme.ANO_CCA_oracleSpec α) :
    simulateQ (patchImpl K sk0 sk1 cS fun j => K.decaps (if j then sk1 else sk0) cS) oa
      = simulateQ (K.toScheme.ANO_CCA_preChallengeImpl sk0 sk1) oa := by
  congr 1
  funext t
  rcases t with n | ⟨j, c⟩
  · rfl
  · dsimp only [patchImpl, KEMScheme.ANO_CCA_preChallengeImpl, QueryImpl.add]
    by_cases hc : c = cS
    · subst hc
      simp only [↓reduceIte]
      cases j <;> rfl
    · simp only [hc, ↓reduceIte]
      cases j <;> rfl

omit [DecidableEq K.CT] in
/-- The open experiment with the bit fixed to `b`, its draws written out. -/
theorem openExp_eq (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) :
    openExp K.toScheme A b = (do
      let kc0 ← $ᵗ K.Coins
      let kc1 ← $ᵗ K.Coins
      let st ← simulateQ (K.toScheme.ANO_CCA_preChallengeImpl (K.keygen kc0).2 (K.keygen kc1).2)
        (A.preChallenge (K.keygen kc0).1 (K.keygen kc1).1)
      let ec ← $ᵗ K.Coins
      let kR ← $ᵗ K.SS
      simulateQ (K.toScheme.ANO_CCA_preChallengeImpl (K.keygen kc0).2 (K.keygen kc1).2)
        (A.postChallenge st
          (K.encaps (if b then (K.keygen kc1).1 else (K.keygen kc0).1) ec).2 kR)) := by
  simp only [openExp, KEM.toScheme, bind_assoc, pure_bind]

/-- `openExp b` with the challenge ciphertext answered under key `b` by a uniform `u`. -/
noncomputable def h1Exp (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ K.Coins
  let kc1 ← $ᵗ K.Coins
  let st ← simulateQ (K.toScheme.ANO_CCA_preChallengeImpl (K.keygen kc0).2 (K.keygen kc1).2)
    (A.preChallenge (K.keygen kc0).1 (K.keygen kc1).1)
  let ec ← $ᵗ K.Coins
  let u ← $ᵗ K.SS
  let kR ← $ᵗ K.SS
  simulateQ (patchImpl K (K.keygen kc0).2 (K.keygen kc1).2
      (K.encaps (if b then (K.keygen kc1).1 else (K.keygen kc0).1) ec).2
      (fun j => if j = b then u else K.decaps (if b then (K.keygen kc0).2 else (K.keygen kc1).2)
        (K.encaps (if b then (K.keygen kc1).1 else (K.keygen kc0).1) ec).2))
    (A.postChallenge st (K.encaps (if b then (K.keygen kc1).1 else (K.keygen kc0).1) ec).2 kR)

/-- `h1Exp b` with the challenge ciphertext answered under the other key by a uniform value too:
under key `j`, by `u j`. Only the ciphertext depends on `b`. -/
noncomputable def h2Exp (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ K.Coins
  let kc1 ← $ᵗ K.Coins
  let st ← simulateQ (K.toScheme.ANO_CCA_preChallengeImpl (K.keygen kc0).2 (K.keygen kc1).2)
    (A.preChallenge (K.keygen kc0).1 (K.keygen kc1).1)
  let ec ← $ᵗ K.Coins
  let u0 ← $ᵗ K.SS
  let u1 ← $ᵗ K.SS
  let kR ← $ᵗ K.SS
  simulateQ (patchImpl K (K.keygen kc0).2 (K.keygen kc1).2
      (K.encaps (if b then (K.keygen kc1).1 else (K.keygen kc0).1) ec).2
      (fun j => if j then u1 else u0))
    (A.postChallenge st (K.encaps (if b then (K.keygen kc1).1 else (K.keygen kc0).1) ec).2 kR)

/-! ## Hop 1: the challenge key under key `b` (IND-CCA) -/

/-- After the challenge `cS`, the IND-CCA reduction whose challenge key plays key `b` answers
`(b, cS)` with its challenge key `k`, other queries for key `b` with its own oracle, and queries
for the other key, `cS` included, with the key pair it generated, `skOther`. -/
noncomputable def openPostImpl (b : Bool) (skOther : K.SK) (cS : K.CT) (k : K.SS) :
    QueryImpl K.toScheme.ANO_CCA_oracleSpec (OracleComp K.toScheme.IND_CCA_oracleSpec) :=
  QueryImpl.add (fun n => (query (spec := unifSpec + (K.CT →ₒ Option K.SS)) (.inl n) :
      OracleComp (unifSpec + (K.CT →ₒ Option K.SS)) _))
    fun bc => if bc.1 = b then
        (if bc.2 = cS then pure (some k)
        else (query (spec := unifSpec + (K.CT →ₒ Option K.SS)) (.inr bc.2) :
          OracleComp (unifSpec + (K.CT →ₒ Option K.SS)) _))
      else (liftM (K.toScheme.decaps skOther bc.2) : OracleComp (unifSpec + (K.CT →ₒ Option K.SS)) _)

/-- The IND-CCA reduction for key `b`: before the challenge it is `redANO b`, which generates
the other key pair; after it, it passes the challenge ciphertext with a uniform key of its own,
and answers the challenge ciphertext under key `b` with its challenge key. -/
noncomputable def redOI (b : Bool) (A : K.toScheme.ANO_CCA_Adversary) :
    K.toScheme.IND_CCA_Adversary where
  State := A.State × (K.PK × K.SK)
  preChallenge := (redANO K.toScheme b A).preChallenge
  postChallenge s c k := do
    let kR ← (liftM ($ᵗ K.SS) : OracleComp (unifSpec + (K.CT →ₒ Option K.SS)) K.SS)
    simulateQ (openPostImpl K b s.2.2 c k) (A.postChallenge s.1 c kR)

omit [SampleableType K.SS] in
/-- The reduction's post-challenge oracle under the IND-CCA game's is the patched oracle, with
the challenge key in position `b`. -/
theorem openPost_compose (b : Bool) (sk skOther : K.SK) (cS : K.CT) (k : K.SS) {α : Type}
    (oa : OracleComp K.toScheme.ANO_CCA_oracleSpec α) :
    simulateQ (K.toScheme.IND_CCA_postChallengeImpl sk cS)
        (simulateQ (openPostImpl K b skOther cS k) oa)
      = simulateQ (patchImpl K (if b then skOther else sk) (if b then sk else skOther) cS
          (fun j => if j = b then k else K.decaps skOther cS)) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | ⟨j, c⟩)
  · dsimp only [openPostImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [openPostImpl, patchImpl, QueryImpl.add]
    by_cases hj : j = b
    · subst hj
      by_cases hc : c = cS
      · simp only [hc, ↓reduceIte]
        erw [simulateQ_pure]
        rfl
      · simp only [hc, ↓reduceIte]
        erw [simulateQ_spec_query]
        dsimp only [KEMScheme.IND_CCA_postChallengeImpl, QueryImpl.add]
        simp only [hc, ↓reduceIte]
        cases j <;> rfl
    · simp only [hj, ↓reduceIte]
      erw [simulateQ_post_liftM]
      by_cases hc : c = cS
      · subst hc
        simp only [↓reduceIte]
        rfl
      · simp only [hc, ↓reduceIte]
        cases j <;> cases b <;> first | exact absurd rfl hj | rfl

/-- The reduction's first phase is `redANO b`'s. -/
theorem redOI_pre_bind (b : Bool) (A : K.toScheme.ANO_CCA_Adversary) (sk : K.SK) (pk : K.PK)
    {β : Type} (f : (redOI K b A).State → ProbComp β) :
    (simulateQ (K.toScheme.IND_CCA_preChallengeImpl sk) ((redOI K b A).preChallenge pk) >>= f)
      = (do
        let kpo ← K.toScheme.keygen
        let st ← simulateQ (K.toScheme.ANO_CCA_preChallengeImpl (if b then kpo.2 else sk)
            (if b then sk else kpo.2))
          (A.preChallenge (if b then kpo.1 else pk) (if b then pk else kpo.1))
        f (st, kpo)) :=
  redANO_pre_bind K.toScheme b A sk pk f

/-- The reduction's second phase under the IND-CCA game's oracle: a uniform key for the
adversary, and the patched oracle. -/
theorem redOI_post (b : Bool) (A : K.toScheme.ANO_CCA_Adversary) (sk : K.SK)
    (st : A.State) (kpo : K.PK × K.SK) (c : K.CT) (k : K.SS) :
    simulateQ (K.toScheme.IND_CCA_postChallengeImpl sk c)
        ((redOI K b A).postChallenge (st, kpo) c k)
      = (do
        let kR ← $ᵗ K.SS
        simulateQ (patchImpl K (if b then kpo.2 else sk) (if b then sk else kpo.2) c
            (fun j => if j = b then k else K.decaps kpo.2 c))
          (A.postChallenge st c kR)) := by
  erw [simulateQ_bind, simulateQ_post_liftM]
  refine bind_congr fun kR => ?_
  exact openPost_compose K b sk kpo.2 c k _

/-- The reduction's IND-CCA experiment, its draws written out, for either key. -/
theorem indExp_redOI (A : K.toScheme.ANO_CCA_Adversary) (b real : Bool) :
    indccaExp K.toScheme (redOI K b A) real = (do
      let kc ← $ᵗ K.Coins
      let kco ← $ᵗ K.Coins
      let st ← simulateQ (K.toScheme.ANO_CCA_preChallengeImpl
          (if b then (K.keygen kco).2 else (K.keygen kc).2)
          (if b then (K.keygen kc).2 else (K.keygen kco).2))
        (A.preChallenge (if b then (K.keygen kco).1 else (K.keygen kc).1)
          (if b then (K.keygen kc).1 else (K.keygen kco).1))
      let ec ← $ᵗ K.Coins
      let u ← $ᵗ K.SS
      let kR ← $ᵗ K.SS
      simulateQ (patchImpl K (if b then (K.keygen kco).2 else (K.keygen kc).2)
          (if b then (K.keygen kc).2 else (K.keygen kco).2) (K.encaps (K.keygen kc).1 ec).2
          (fun j => if j = b then (if real then (K.encaps (K.keygen kc).1 ec).1 else u)
            else K.decaps (K.keygen kco).2 (K.encaps (K.keygen kc).1 ec).2))
        (A.postChallenge st (K.encaps (K.keygen kc).1 ec).2 kR)) := by
  unfold indccaExp
  simp only [redOI_pre_bind, redOI_post]
  simp only [KEM.toScheme, bind_assoc, pure_bind]

omit [SampleableType K.SS] [DecidableEq K.CT] in
/-- A coin flip lifted into the anonymity oracles is itself under the pre-challenge oracle. -/
theorem ano_pre_liftM (sk0 sk1 : K.SK) {α : Type} (oa : ProbComp α) :
    simulateQ (K.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
      (liftM oa : OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) α) = oa := by
  unfold KEMScheme.ANO_CCA_preChallengeImpl KEMScheme.ANO_CCA_oracleSpec
  rw [QueryImpl.add_eq_hAdd, QueryImpl.simulateQ_add_liftM_left]
  simp

omit [SampleableType K.SS] in
/-- The same under the post-challenge oracle. -/
theorem ano_post_liftM (sk0 sk1 : K.SK) (cS : K.CT) {α : Type} (oa : ProbComp α) :
    simulateQ (K.toScheme.ANO_CCA_postChallengeImpl sk0 sk1 cS)
      (liftM oa : OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) α) = oa := by
  unfold KEMScheme.ANO_CCA_postChallengeImpl KEMScheme.ANO_CCA_oracleSpec
  rw [QueryImpl.add_eq_hAdd, QueryImpl.simulateQ_add_liftM_left]
  simp

/-- With the real key, the reduction's IND-CCA experiment answers the challenge ciphertext under
key `b` with the encapsulated key, which perfect correctness makes its decapsulation: the oracle is
the unpatched one. -/
theorem indExp_redOI_true (hK : K.Correct) (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) :
    𝒟[indccaExp K.toScheme (redOI K b A) true] = 𝒟[do
      let kc ← $ᵗ K.Coins
      let kco ← $ᵗ K.Coins
      let st ← simulateQ (K.toScheme.ANO_CCA_preChallengeImpl
          (if b then (K.keygen kco).2 else (K.keygen kc).2)
          (if b then (K.keygen kc).2 else (K.keygen kco).2))
        (A.preChallenge (if b then (K.keygen kco).1 else (K.keygen kc).1)
          (if b then (K.keygen kc).1 else (K.keygen kco).1))
      let ec ← $ᵗ K.Coins
      let kR ← $ᵗ K.SS
      simulateQ (K.toScheme.ANO_CCA_preChallengeImpl
          (if b then (K.keygen kco).2 else (K.keygen kc).2)
          (if b then (K.keygen kc).2 else (K.keygen kco).2))
        (A.postChallenge st (K.encaps (K.keygen kc).1 ec).2 kR)] := by
  rw [indExp_redOI]
  refine evalDist_bind_congr_of_support _ _ _ fun kc _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kco _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
  simp only [↓reduceIte]
  refine (OracleComp.evalDist_bind_const _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kR _ => ?_
  have hv : (fun j => if j = b then (K.encaps (K.keygen kc).1 ec).1
        else K.decaps (K.keygen kco).2 (K.encaps (K.keygen kc).1 ec).2)
      = fun j => K.decaps (if j then (if b then (K.keygen kc).2 else (K.keygen kco).2)
          else (if b then (K.keygen kco).2 else (K.keygen kc).2))
          (K.encaps (K.keygen kc).1 ec).2 := by
    funext j
    cases j <;> cases b <;> simp [hK kc ec]
  rw [hv, patch_self]

/-- Hop 1, real side: the open experiment is the reduction's real IND-CCA experiment. -/
theorem hop1_real (hK : K.Correct) (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) :
    𝒟[openExp K.toScheme A b] = 𝒟[indccaExp K.toScheme (redOI K b A) true] := by
  rw [openExp_eq, indExp_redOI_true K hK]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    exact evalDist_bind_bind_swap_of_uniform _ _ _

/-- Hop 1, random side: the reduction's random IND-CCA experiment is `h1Exp`. -/
theorem hop1_rand (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) :
    𝒟[indccaExp K.toScheme (redOI K b A) false] = 𝒟[h1Exp K A b] := by
  rw [indExp_redOI]
  unfold h1Exp
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    exact evalDist_bind_bind_swap_of_uniform _ _ _

/-- **Hop 1.** The distance between `openExp b` and `h1Exp b` is the IND-CCA advantage of
`redOI b`. -/
theorem hop1 (hK : K.Correct) (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) :
    𝒟[openExp K.toScheme A b].boolDist 𝒟[h1Exp K A b]
      = K.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redOI K b A) := by
  rw [indcca_advantage_eq, hop1_real K hK, hop1_rand]

/-! ## Hop 2: the other key's decapsulation of the challenge (rejection pseudorandomness) -/

/-- Before the challenge, the rejection pseudorandomness reduction for key `b` passes each query
on, with its first key playing key `b`: key `j` becomes key `j != b`. -/
def relabelImpl (b : Bool) :
    QueryImpl K.toScheme.ANO_CCA_oracleSpec (OracleComp K.toScheme.ANO_CCA_oracleSpec) :=
  QueryImpl.add (fun n => (query (spec := unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) (.inl n) :
      OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) _))
    fun bc => (query (spec := unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) (.inr (bc.1 != b, bc.2)) :
      OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) _)

/-- After the challenge `cS`, it answers `cS` under key `b` with its own uniform `u` and under
the other key with its challenge value `v`, and passes every other query on. -/
def rpPostImpl (b : Bool) (cS : K.CT) (u v : K.SS) :
    QueryImpl K.toScheme.ANO_CCA_oracleSpec (OracleComp K.toScheme.ANO_CCA_oracleSpec) :=
  QueryImpl.add (fun n => (query (spec := unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) (.inl n) :
      OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) _))
    fun bc => if bc.2 = cS then pure (some (if bc.1 = b then u else v))
      else (query (spec := unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) (.inr (bc.1 != b, bc.2)) :
        OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) _)

/-- The rejection pseudorandomness reduction for key `b`: its first key plays key `b`, its second
the other key. It passes the challenge ciphertext with a uniform key of its own, and answers the
challenge ciphertext under key `b` with a second uniform value and under the other key with its
challenge value. -/
noncomputable def redOR (b : Bool) (A : K.toScheme.ANO_CCA_Adversary) :
    K.toScheme.ANO_CCA_Adversary where
  State := A.State
  preChallenge pk0 pk1 := simulateQ (relabelImpl K b)
    (A.preChallenge (if b then pk1 else pk0) (if b then pk0 else pk1))
  postChallenge st c v := do
    let u ← (liftM ($ᵗ K.SS) : OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) K.SS)
    let kR ← (liftM ($ᵗ K.SS) : OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) K.SS)
    simulateQ (rpPostImpl K b c u v) (A.postChallenge st c kR)

omit [SampleableType K.SS] [DecidableEq K.CT] in
theorem relabel_compose (b : Bool) (sk0 sk1 : K.SK) {α : Type}
    (oa : OracleComp K.toScheme.ANO_CCA_oracleSpec α) :
    simulateQ (K.toScheme.ANO_CCA_preChallengeImpl sk0 sk1) (simulateQ (relabelImpl K b) oa)
      = simulateQ (K.toScheme.ANO_CCA_preChallengeImpl (if b then sk1 else sk0)
          (if b then sk0 else sk1)) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | ⟨j, c⟩)
  · dsimp only [relabelImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [relabelImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
    cases j <;> cases b <;> rfl

omit [SampleableType K.SS] in
theorem rpPost_compose (b : Bool) (sk0 sk1 : K.SK) (cS : K.CT) (u v : K.SS) {α : Type}
    (oa : OracleComp K.toScheme.ANO_CCA_oracleSpec α) :
    simulateQ (K.toScheme.ANO_CCA_postChallengeImpl sk0 sk1 cS)
        (simulateQ (rpPostImpl K b cS u v) oa)
      = simulateQ (patchImpl K (if b then sk1 else sk0) (if b then sk0 else sk1) cS
          (fun j => if j = b then u else v)) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | ⟨j, c⟩)
  · dsimp only [rpPostImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [rpPostImpl, patchImpl, QueryImpl.add]
    by_cases hc : c = cS
    · simp only [hc, ↓reduceIte]
      erw [simulateQ_pure]
      rfl
    · simp only [hc, ↓reduceIte]
      erw [simulateQ_spec_query]
      dsimp only [KEMScheme.ANO_CCA_postChallengeImpl, QueryImpl.add]
      simp only [hc, ↓reduceIte]
      cases j <;> cases b <;> rfl

/-- The reduction's first phase is the adversary's, with the keys in its order. -/
theorem redOR_pre_bind (b : Bool) (A : K.toScheme.ANO_CCA_Adversary) (sk0 sk1 : K.SK)
    (pk0 pk1 : K.PK) {β : Type} (f : (redOR K b A).State → ProbComp β) :
    (simulateQ (K.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((redOR K b A).preChallenge pk0 pk1) >>= f)
      = (simulateQ (K.toScheme.ANO_CCA_preChallengeImpl (if b then sk1 else sk0)
          (if b then sk0 else sk1)) (A.preChallenge (if b then pk1 else pk0) (if b then pk0 else pk1))
          >>= f) := by
  exact congrArg (fun x => x >>= f) (relabel_compose K b sk0 sk1
    (A.preChallenge (if b then pk1 else pk0) (if b then pk0 else pk1)))

/-- The reduction's rejection pseudorandomness experiment, its draws written out. -/
theorem rpExp_redOR (A : K.toScheme.ANO_CCA_Adversary) (b real : Bool) :
    𝒟[rpExp K (redOR K b A) real] = 𝒟[do
      let kc0 ← $ᵗ K.Coins
      let kc1 ← $ᵗ K.Coins
      let st ← simulateQ (K.toScheme.ANO_CCA_preChallengeImpl
          (if b then (K.keygen kc1).2 else (K.keygen kc0).2)
          (if b then (K.keygen kc0).2 else (K.keygen kc1).2))
        (A.preChallenge (if b then (K.keygen kc1).1 else (K.keygen kc0).1)
          (if b then (K.keygen kc0).1 else (K.keygen kc1).1))
      let ec ← $ᵗ K.Coins
      let w ← $ᵗ K.SS
      let u ← $ᵗ K.SS
      let kR ← $ᵗ K.SS
      simulateQ (patchImpl K (if b then (K.keygen kc1).2 else (K.keygen kc0).2)
          (if b then (K.keygen kc0).2 else (K.keygen kc1).2) (K.encaps (K.keygen kc0).1 ec).2
          (fun j => if j = b then u else
            (if real then K.decaps (K.keygen kc1).2 (K.encaps (K.keygen kc0).1 ec).2 else w)))
        (A.postChallenge st (K.encaps (K.keygen kc0).1 ec).2 kR)] := by
  unfold rpExp
  simp only [redOR_pre_bind]
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun w _ => ?_
  erw [simulateQ_bind, ano_post_liftM]
  refine evalDist_bind_congr_of_support _ _ _ fun u _ => ?_
  erw [simulateQ_bind, ano_post_liftM]
  refine evalDist_bind_congr_of_support _ _ _ fun kR _ => ?_
  rw [rpPost_compose]

/-- Hop 2, real side: the reduction's real experiment is `h1Exp b`. -/
theorem hop2_real (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) :
    𝒟[rpExp K (redOR K b A) true] = 𝒟[h1Exp K A b] := by
  rw [rpExp_redOR]
  unfold h1Exp
  have drop : ∀ (kc0 kc1 : K.Coins) (st : A.State) (ec : K.Coins),
      𝒟[(do
        let w ← $ᵗ K.SS
        let u ← $ᵗ K.SS
        let kR ← $ᵗ K.SS
        simulateQ (patchImpl K (if b then (K.keygen kc1).2 else (K.keygen kc0).2)
            (if b then (K.keygen kc0).2 else (K.keygen kc1).2) (K.encaps (K.keygen kc0).1 ec).2
            (fun j => if j = b then u else
              (if true then K.decaps (K.keygen kc1).2 (K.encaps (K.keygen kc0).1 ec).2 else w)))
          (A.postChallenge st (K.encaps (K.keygen kc0).1 ec).2 kR) : ProbComp Bool)]
      = 𝒟[(do
        let u ← $ᵗ K.SS
        let kR ← $ᵗ K.SS
        simulateQ (patchImpl K (if b then (K.keygen kc1).2 else (K.keygen kc0).2)
            (if b then (K.keygen kc0).2 else (K.keygen kc1).2) (K.encaps (K.keygen kc0).1 ec).2
            (fun j => if j = b then u else K.decaps (K.keygen kc1).2
              (K.encaps (K.keygen kc0).1 ec).2))
          (A.postChallenge st (K.encaps (K.keygen kc0).1 ec).2 kR) : ProbComp Bool)] := by
    intro kc0 kc1 st ec
    simp only [↓reduceIte]
    exact OracleComp.evalDist_bind_const _ _
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at drop ⊢
    refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
    exact drop kc0 kc1 st ec
  · simp only [↓reduceIte] at drop ⊢
    refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
    exact drop kc1 kc0 st ec

/-- Hop 2, random side: the reduction's random experiment is `h2Exp b`. -/
theorem hop2_rand (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) :
    𝒟[rpExp K (redOR K b A) false] = 𝒟[h2Exp K A b] := by
  rw [rpExp_redOR]
  unfold h2Exp
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
    refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
    refine evalDist_bind_congr_of_support _ _ _ fun u0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun u1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kR _ => ?_
    have hv : (fun j => if j = false then u0 else u1) = fun j : Bool => if j then u1 else u0 := by
      funext j
      cases j <;> rfl
    rw [hv]
  · simp only [↓reduceIte, Bool.false_eq_true]
    refine (evalDist_bind_bind_swap_of_uniform _ _ _).trans ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun u0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun u1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kR _ => ?_
    have hv : (fun j => if j = true then u1 else u0) = fun j : Bool => if j then u1 else u0 := by
      funext j
      cases j <;> rfl
    rw [hv]

/-- **Hop 2.** The distance between `h1Exp b` and `h2Exp b` is the rejection pseudorandomness
advantage of `redOR b`. -/
theorem hop2 (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) :
    𝒟[h1Exp K A b].boolDist 𝒟[h2Exp K A b] = rpAdvantage K (redOR K b A) := by
  rw [rpAdvantage, hop2_real, hop2_rand]

/-! ## Hop 3: the key that encapsulated the challenge (ANO-CCA) -/

/-- After the challenge `cS`, the ANO-CCA reduction answers `cS` under key `j` with its own
uniform `u_j`, and passes every other query on. -/
def anoOpenPostImpl (cS : K.CT) (u0 u1 : K.SS) :
    QueryImpl K.toScheme.ANO_CCA_oracleSpec (OracleComp K.toScheme.ANO_CCA_oracleSpec) :=
  QueryImpl.add (fun n => (query (spec := unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) (.inl n) :
      OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) _))
    fun bc => if bc.2 = cS then pure (some (if bc.1 then u1 else u0))
      else (query (spec := unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) (.inr bc) :
        OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) _)

/-- The ANO-CCA reduction: it runs the adversary's first phase on its own oracles, ignores the
encapsulated key, and passes the challenge ciphertext with a uniform key, answering the
challenge ciphertext under key `j` with a uniform `u_j`. -/
noncomputable def redOA (A : K.toScheme.ANO_CCA_Adversary) : K.toScheme.ANO_CCA_Adversary where
  State := A.State
  preChallenge := A.preChallenge
  postChallenge st c _ := do
    let u0 ← (liftM ($ᵗ K.SS) : OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) K.SS)
    let u1 ← (liftM ($ᵗ K.SS) : OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) K.SS)
    let kR ← (liftM ($ᵗ K.SS) : OracleComp (unifSpec + ((Bool × K.CT) →ₒ Option K.SS)) K.SS)
    simulateQ (anoOpenPostImpl K c u0 u1) (A.postChallenge st c kR)

omit [SampleableType K.SS] in
theorem anoOpenPost_compose (sk0 sk1 : K.SK) (cS : K.CT) (u0 u1 : K.SS) {α : Type}
    (oa : OracleComp K.toScheme.ANO_CCA_oracleSpec α) :
    simulateQ (K.toScheme.ANO_CCA_postChallengeImpl sk0 sk1 cS)
        (simulateQ (anoOpenPostImpl K cS u0 u1) oa)
      = simulateQ (patchImpl K sk0 sk1 cS (fun j => if j then u1 else u0)) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | ⟨j, c⟩)
  · dsimp only [anoOpenPostImpl, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [anoOpenPostImpl, patchImpl, QueryImpl.add]
    by_cases hc : c = cS
    · simp only [hc, ↓reduceIte]
      erw [simulateQ_pure]
      rfl
    · simp only [hc, ↓reduceIte]
      erw [simulateQ_spec_query]
      dsimp only [KEMScheme.ANO_CCA_postChallengeImpl, QueryImpl.add]
      simp only [hc, ↓reduceIte]
      cases j <;> rfl

/-- The reduction's fixed-bit ANO-CCA experiment is `h2Exp`. -/
theorem hop3_eq (A : K.toScheme.ANO_CCA_Adversary) (b : Bool) :
    𝒟[anoExp K.toScheme (redOA K A) true b] = 𝒟[h2Exp K A b] := by
  unfold anoExp h2Exp
  simp only [KEM.toScheme, bind_assoc, pure_bind, ↓reduceIte]
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
  refine (OracleComp.evalDist_bind_const _ _).trans ?_
  erw [simulateQ_bind, ano_post_liftM]
  refine evalDist_bind_congr_of_support _ _ _ fun u0 _ => ?_
  erw [simulateQ_bind, ano_post_liftM]
  refine evalDist_bind_congr_of_support _ _ _ fun u1 _ => ?_
  erw [simulateQ_bind, ano_post_liftM]
  refine evalDist_bind_congr_of_support _ _ _ fun kR _ => ?_
  rw [anoOpenPost_compose]

/-- **Hop 3.** The distance between `h2Exp true` and `h2Exp false` is the ANO-CCA advantage of
`redOA`. -/
theorem hop3 (A : K.toScheme.ANO_CCA_Adversary) :
    𝒟[h2Exp K A true].boolDist 𝒟[h2Exp K A false]
      = K.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redOA K A) := by
  rw [ano_advantage_eq, hop3_eq, hop3_eq]

/-! ## The theorem -/

/-- **Open anonymity from IND-CCA, ANO-CCA and rejection pseudorandomness.** For a perfectly
correct KEM of the core model and every adversary `A`,

    openAnoAdvantage A ≤ Adv^{IND-CCA}(redOI true A) + rpAdvantage (redOR true A)
                         + Adv^{ANO-CCA}(redOA A)
                         + rpAdvantage (redOR false A) + Adv^{IND-CCA}(redOI false A). -/
theorem openAno_le (hK : K.Correct) (A : K.toScheme.ANO_CCA_Adversary) :
    openAnoAdvantage K.toScheme A
      ≤ K.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redOI K true A)
        + rpAdvantage K (redOR K true A)
        + K.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redOA K A)
        + rpAdvantage K (redOR K false A)
        + K.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redOI K false A) := by
  unfold openAnoAdvantage
  set oT := 𝒟[openExp K.toScheme A true]
  set oF := 𝒟[openExp K.toScheme A false]
  set aT := 𝒟[h1Exp K A true]
  set aF := 𝒟[h1Exp K A false]
  set cT := 𝒟[h2Exp K A true]
  set cF := 𝒟[h2Exp K A false]
  have e1 : oT.boolDist aT = _ := hop1 K hK A true
  have e2 : aT.boolDist cT = _ := hop2 K A true
  have e3 : cT.boolDist cF = _ := hop3 K A
  have e4 : aF.boolDist cF = _ := hop2 K A false
  have e5 : oF.boolDist aF = _ := hop1 K hK A false
  calc oT.boolDist oF
      ≤ oT.boolDist aT + (aT.boolDist cT + (cT.boolDist cF + (cF.boolDist aF + aF.boolDist oF))) :=
        (Measure.boolDist_triangle oT aT oF).trans (add_le_add le_rfl
          ((Measure.boolDist_triangle aT cT oF).trans (add_le_add le_rfl
            ((Measure.boolDist_triangle cT cF oF).trans (add_le_add le_rfl
              (Measure.boolDist_triangle cF aF oF))))))
    _ = _ := by
      rw [Measure.boolDist_comm cF aF, Measure.boolDist_comm aF oF, e1, e2, e3, e4, e5]
      ring

/-! ## X-Wing's ANO-CCA with the first half's open anonymity bounded -/

section XWing

open XWingROM

variable (M : KEM) [SampleableType M.Coins] [DecidableEq M.CT] [DecidableEq M.SS]
  [SampleableType M.SS] (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G]
  [Module F G] [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]
  (H : M.SS × G × G × G → Key)

/-- The bound of `openAno_le` for the first half, against `redOpen A`. -/
noncomputable def openBound (A : (xwingRO M F g Key).ANO_CCA_Adversary) : ℝ≥0∞ :=
  M.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redOI M true (redOpen M F g Key A))
    + rpAdvantage M (redOR M true (redOpen M F g Key A))
    + M.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redOA M (redOpen M F g Key A))
    + rpAdvantage M (redOR M false (redOpen M F g Key A))
    + M.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redOI M false (redOpen M F g Key A))

/-- **X-Wing's ANO-CCA in the random oracle model, from standard terms of its halves.** With
`openAno_le` for the first half's open anonymity in `xwing_anocca`: X-Wing's IND-CCA against
the two reductions `AnoROM.redANOR`, and ML-KEM-768's IND-CCA (twice), ANO-CCA and rejection
pseudorandomness (twice) in the standard model, against reductions from `redOpen A`. -/
theorem xwing_anocca_std (hM : M.Correct) (A : (xwingRO M F g Key).ANO_CCA_Adversary) :
    (xwingRO M F g Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key)) A
      ≤ (xwingRO M F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
          (AnoROM.redANOR (xwingRO M F g Key) true A)
        + openBound M F g Key A
        + (xwingRO M F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
          (AnoROM.redANOR (xwingRO M F g Key) false A) :=
  (xwing_anocca M F g Key A).trans (add_le_add (add_le_add le_rfl
    (openAno_le M hM (redOpen M F g Key A))) le_rfl)

/-- **The suite record's ANO-CCA field with the open anonymity term bounded.** For every
ANO-CCA adversary against X-Wing's suite, in its random oracle model, the advantage is at most
the IND-CCA field's assumption on the two reductions `AnoROM.redANOR`, the first half's
`openBound` (its IND-CCA, ANO-CCA and rejection pseudorandomness), and the IND-CCA field's
slack on the same two reductions. -/
theorem xwingSuite_ano_bound (hM : M.Correct) (A : (xwingRO M F g Key).ANO_CCA_Adversary) :
    (xwingSuite M F g Key H hM).model.scheme.ANO_CCA_Advantage
        (xwingSuite M F g Key H hM).model.runtime A
      ≤ (xwingIndAdvantage M F g
            (xwingIndReduction M F g Key (AnoROM.redANOR (xwingRO M F g Key) true A))
          + openBound M F g Key A
          + xwingIndAdvantage M F g
            (xwingIndReduction M F g Key (AnoROM.redANOR (xwingRO M F g Key) false A)))
        + (xwingIndSlack M F g Key (AnoROM.redANOR (xwingRO M F g Key) true A)
          + xwingIndSlack M F g Key (AnoROM.redANOR (xwingRO M F g Key) false A)) :=
  ((xwingSuite M F g Key H hM).ano_cca A).trans (add_le_add (add_le_add (add_le_add le_rfl
    (openAno_le M hM (redOpen M F g Key A))) le_rfl) le_rfl)

end XWing

end OpenAno

end PQSAP
