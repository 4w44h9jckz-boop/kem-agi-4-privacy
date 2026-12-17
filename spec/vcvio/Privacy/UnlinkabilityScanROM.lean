/-
Privacy/UnlinkabilityScanROM.lean -- receiver unlinkability for one payment with a scan oracle
(`UnlinkabilityScan.lean`) for a KEM in the random oracle model, whose algorithms query an oracle
`D →ₒ R`, and its instance for X-Wing's suite, whose decapsulation queries the combiner's oracle.

The game (`scanGameR`) is `unlinkGameR` (`UnlinkabilityROM.lean`) with the scan oracle of
`UnlinkabilityScan.lean` in both phases: a scan by a receiver runs the KEM's decapsulation, with
its queries to `D →ₒ R`, rejects if it returns `none`, and otherwise queries the derivation oracle
and applies `scanCheck`. After the challenge, scans of the challenge ciphertext are refused under
either receiver. The derivations are lazily sampled inside (`innerSecond`) and the model's oracle
outside, by `ProbCompRuntime.rom`; the advantage (`scanAdvantageR`) is the game's Boolean bias.

PROVED (`scan_unlinkabilityR`): for a KEM whose key generation makes no oracle query
(`kem.keygen = liftM kg`), a spend scheme whose tweak hides the spending key (`TweakHides`), and
every adversary `A` whose two phases make at most `q₁` and `q₂` derivation queries and at most
`qs₁` and `qs₂` scan queries,

  scanAdvantageR A ≤ IND-CCA(redIndSR true A) + IND-CCA(redIndSR false A)
                     + 2 (q₁ + q₂ + qs₁ + qs₂) / |SS| + ANO-CCA(redAnoSR A),

each advantage VCVio's game in the random oracle model (`ProbCompRuntime.rom (D →ₒ R)`). The hops
are those of `scan_unlinkability`, in the random oracle model as in `unlinkabilityR`:

  1. `realSR b`, the game with the receiver fixed (`scanAdvantageR_eq`);
  2. `randSR b`, the challenge's derivations read at a uniform secret: the IND-CCA advantage of
     `redIndSR b` (`hop_indSR`);
  3. `idealSR b`, the challenge's derivations fresh: at most `(q₁ + q₂ + qs₁ + qs₂) / |SS|` by
     `UnlinkROM.hs_leR`, the scans' derivation queries counted with the adversary's
     (`hop_hitSR`);
  4. `anoTSR b`, the stealth key from receiver 0's spending key (`hop_tweakSR`); the distance
     between the receivers is the ANO-CCA advantage of `redAnoSR` (`hop_anoSR`).

The reductions pass the adversary's queries to `D →ₒ R` through to their own oracle, sample the
derivations themselves, and answer each scan through their decapsulation oracle (whose answers
query `D →ₒ R` in the game) or by running decapsulation under the key they generated, against
their own oracle (`redImplR_run`). The scans they refuse are the game's refused ones.

PROVED (`xwing_scan_unlinkability`, `xwingSuite_scan_unlinkability`): the bound for `xwingRO`, the
scheme of `xwingSuite`'s model, with the combiner's oracle as `D →ₒ R`; and the same with the
IND-CCA and ANO-CCA terms bounded by the suite's fields `ind_cca` and `ano_cca`.

The refused scans are those of `UnlinkabilityScan.lean`: a receiver acting on the payment itself
shows that it is the receiver, which is outside the model.

NOT PROVED: the quantum random oracle model; several payments with a scan oracle. The game runs
X-Wing's combiner as the random oracle, not as SHA3-256.
-/
import Privacy.UnlinkabilityScan
import Privacy.UnlinkabilityROM

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace UnlinkScan

open UnlinkROM

section GameR

variable {D : Type} [DecidableEq D] {R : Type} [SampleableType R] {SS PK SK CT : Type}
  (S : SpendScheme) (Tag : Type)

/-- The adversary's oracles in the random oracle model: coins, the model's oracle `D →ₒ R`, the
derivation oracle and the scan oracle. -/
abbrev ASpecR (D R SS CT : Type) (S : SpendScheme) (Tag : Type) :=
  WSpec D R SS S Tag + ((Bool × CT × Tag × S.Pub) →ₒ Bool)

/-- An unlinkability adversary with a scan oracle in the random oracle model: as
`UnlinkAdversaryR`, with the scan oracle in both phases. -/
structure ScanAdversaryR (D R SS PK CT : Type) (S : SpendScheme) (Tag : Type) where
  State : Type
  pre : PK × S.Pub → PK × S.Pub → OracleComp (ASpecR D R SS CT S Tag) State
  post : State → CT → Tag → S.Pub → OracleComp (ASpecR D R SS CT S Tag) Bool

variable [DecidableEq Tag] [DecidableEq CT]
  (kem : KEMScheme (OracleComp (unifSpec + (D →ₒ R))) SS PK SK CT)

/-- The game's scan oracle in the random oracle model: the receiver runs the KEM's decapsulation,
with its queries to `D →ₒ R`, rejects a `none`, and otherwise queries the derivation oracle at the
secret and applies `scanCheck`. With `cStar = some c`, a query on `c` is refused (answered
`false`) under either receiver. The other oracles pass through. -/
noncomputable def scanImplR (sk0 sk1 : SK) (P0 P1 : S.Pub) (cStar : Option CT) :
    QueryImpl (ASpecR D R SS CT S Tag) (OracleComp (WSpec D R SS S Tag)) :=
  QueryImpl.add (fun t => (query (spec := WSpec D R SS S Tag) t :
      OracleComp (WSpec D R SS S Tag) _))
    fun q => if cStar = some q.2.1 then pure false else
      liftV (kem.decaps (if q.1 then sk1 else sk0) q.2.1) >>= fun ko => match ko with
        | none => pure false
        | some k => (fun d => scanCheck S Tag (if q.1 then P1 else P0) d q.2.2.1 q.2.2.2) <$>
            (query (spec := WSpec D R SS S Tag) (.inr k) :
              OracleComp (WSpec D R SS S Tag) (S.Tweak × Tag))

variable [SampleableType SS] [DecidableEq SS] [SampleableType S.Priv]
  [SampleableType (S.Tweak × Tag)]

/-- Receiver unlinkability for one payment with a scan oracle, for a KEM in the random oracle
model: `unlinkGameR` with the scans answered by `scanImplR`. -/
noncomputable def scanGameR (A : ScanAdversaryR D R SS PK CT S Tag) :
    OracleComp (WSpec D R SS S Tag) Bool := do
  let kp₀ ← liftV kem.keygen
  let kp₁ ← liftV kem.keygen
  let sp₀ ← liftV (liftM ($ᵗ S.Priv))
  let sp₁ ← liftV (liftM ($ᵗ S.Priv))
  let st ← simulateQ (scanImplR S Tag kem kp₀.2 kp₁.2 (S.pub sp₀) (S.pub sp₁) none)
    (A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁))
  let b ← liftV (liftM ($ᵗ Bool))
  let e ← liftV (kem.encaps (if b then kp₁.1 else kp₀.1))
  let d ← (query (spec := WSpec D R SS S Tag) (.inr e.2) : OracleComp _ (S.Tweak × Tag))
  let b' ← simulateQ (scanImplR S Tag kem kp₀.2 kp₁.2 (S.pub sp₀) (S.pub sp₁) (some e.1))
    (A.post st e.1 d.2 (S.tweakPub (S.pub (if b then sp₁ else sp₀)) d.1))
  return (b == b')

/-- The unlinkability advantage with a scan oracle in the random oracle model: the Boolean bias
of the game. -/
noncomputable def scanAdvantageR (A : ScanAdversaryR D R SS PK CT S Tag) : ℝ≥0∞ :=
  ((ProbCompRuntime.rom (D →ₒ R)).evalDist
    ((simulateQ innerSecond (scanGameR S Tag kem A)).run' ∅)).boolBias

/-! ## The game with the receiver fixed -/

/-- The derivation oracle's cache. -/
abbrev DCacheR (SS : Type) (S : SpendScheme) (Tag : Type) := (SS →ₒ (S.Tweak × Tag)).QueryCache

/-- A program of the adversary's, its scans answered by `scanImplR` and its derivations lazily
sampled from `cache`, as a computation of the model. -/
noncomputable def runSR {α : Type} (sk0 sk1 : SK) (P0 P1 : S.Pub) (cStar : Option CT)
    (oa : OracleComp (ASpecR D R SS CT S Tag) α) (cache : DCacheR SS S Tag) :
    OracleComp (unifSpec + (D →ₒ R)) (α × DCacheR SS S Tag) :=
  (simulateQ innerSecond (simulateQ (scanImplR S Tag kem sk0 sk1 P0 P1 cStar) oa)).run cache

/-- The adversary's first phase, from the empty cache. -/
noncomputable def preSR (A : ScanAdversaryR D R SS PK CT S Tag) (kp0 kp1 : PK × SK)
    (sp0 sp1 : S.Priv) : OracleComp (unifSpec + (D →ₒ R)) (A.State × DCacheR SS S Tag) :=
  runSR S Tag kem kp0.2 kp1.2 (S.pub sp0) (S.pub sp1) none
    (A.pre (kp0.1, S.pub sp0) (kp1.1, S.pub sp1)) ∅

/-- The adversary's second phase on the challenge ciphertext `c`, view tag `tag` and stealth key
`P`, scans of `c` refused, from `cache`. -/
noncomputable def postSR (A : ScanAdversaryR D R SS PK CT S Tag) (kp0 kp1 : PK × SK)
    (sp0 sp1 : S.Priv) (st : A.State) (c : CT) (tag : Tag) (P : S.Pub)
    (cache : DCacheR SS S Tag) : OracleComp (unifSpec + (D →ₒ R)) Bool :=
  Prod.fst <$> runSR S Tag kem kp0.2 kp1.2 (S.pub sp0) (S.pub sp1) (some c)
    (A.post st c tag P) cache

/-- The game with receiver `b` paid, the derivations sampled, as a computation of the model. -/
noncomputable def realSR (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    OracleComp (unifSpec + (D →ₒ R)) Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let z ← preSR S Tag kem A kp0 kp1 sp0 sp1
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let d ← deriveR S Tag e.2 z.2
  postSR S Tag kem A kp0 kp1 sp0 sp1 z.1 e.1 d.1.2
    (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2

omit [DecidableEq D] [SampleableType R] [SampleableType SS] in
/-- The game with the bit drawn, as a computation of the model. -/
theorem scan_game_run (A : ScanAdversaryR D R SS PK CT S Tag) :
    (simulateQ innerSecond (scanGameR S Tag kem A)).run' ∅
      = (do
          let kp0 ← kem.keygen
          let kp1 ← kem.keygen
          let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
          let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
          let z ← preSR S Tag kem A kp0 kp1 sp0 sp1
          return (kp0, kp1, sp0, sp1, z)) >>= fun a =>
        (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool) >>= fun b =>
          (do
            let e ← kem.encaps (if b then a.2.1.1 else a.1.1)
            let d ← deriveR S Tag e.2 a.2.2.2.2.2
            postSR S Tag kem A a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 e.1 d.1.2
              (S.tweakPub (S.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1.1) d.2) >>= fun b' =>
            pure (b == b') := by
  simp only [scanGameR, preSR, postSR, runSR, simulateQ_bind, simulateQ_pure, StateT.run'_eq,
    StateT.run_bind, StateT.run_pure, liftV_second, derive_run, map_bind, bind_map_left,
    bind_assoc, pure_bind]
  rfl

omit [SampleableType SS] in
/-- **The advantage is the distance between the two receivers' experiments.** -/
theorem scanAdvantageR_eq (A : ScanAdversaryR D R SS PK CT S Tag) :
    scanAdvantageR S Tag kem A
      = ((ProbCompRuntime.rom (D →ₒ R)).evalDist (realSR S Tag kem A true)).boolDist
          ((ProbCompRuntime.rom (D →ₒ R)).evalDist (realSR S Tag kem A false)) := by
  unfold scanAdvantageR
  rw [scan_game_run, AnoROM.boolBias_coin]
  congr 2 <;> simp only [realSR, bind_assoc, pure_bind]

/-! ## The reductions' handler for the adversary's oracles -/

/-- A reduction's handler for the adversary's oracles in the random oracle model, the reduction's
own oracles being the model's and `C' →ₒ Option SS`: coins and `D →ₒ R` pass through to its own,
derivations are lazily sampled on the state, and a scan by receiver `i` decapsulates through
`dec i`; the scan rejects a `none`. A query on `cStar` is refused. -/
noncomputable def redImplR {C' : Type}
    (dec : Bool → CT → OracleComp ((unifSpec + (D →ₒ R)) + (C' →ₒ Option SS)) (Option SS))
    (P0 P1 : S.Pub) (cStar : Option CT) :
    QueryImpl (ASpecR D R SS CT S Tag)
      (StateT (DCacheR SS S Tag) (OracleComp ((unifSpec + (D →ₒ R)) + (C' →ₒ Option SS)))) :=
  QueryImpl.add (fun t => StateT.mk fun c => AnoROM.liftL ((innerSecond t).run c))
    fun q => StateT.mk fun c => if cStar = some q.2.1 then pure (false, c) else
      dec q.1 q.2.1 >>= fun ko => match ko with
        | none => pure (false, c)
        | some k => (fun z => (scanCheck S Tag (if q.1 then P1 else P0) z.1 q.2.2.1 q.2.2.2, z.2)) <$>
            AnoROM.liftL (deriveR S Tag k c)

omit [DecidableEq D] [SampleableType R] [SampleableType SS] [SampleableType S.Priv] in
/-- **The handler runs as the game's scan oracle.** If the KEM game's oracles pass the model's
through and answer each `dec i c` that is not refused as decapsulation under receiver `i`'s key,
the reduction's run of a program is the game's. -/
theorem redImplR_run {C' : Type}
    (h : QueryImpl ((unifSpec + (D →ₒ R)) + (C' →ₒ Option SS)) (OracleComp (unifSpec + (D →ₒ R))))
    (hlift : ∀ {β : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) β),
      simulateQ h (AnoROM.liftL (C := C') (K := SS) oa) = oa)
    (dec : Bool → CT → OracleComp ((unifSpec + (D →ₒ R)) + (C' →ₒ Option SS)) (Option SS))
    (sk0 sk1 : SK) (P0 P1 : S.Pub) (cStar : Option CT)
    (hdec : ∀ i c, cStar ≠ some c →
      simulateQ h (dec i c) = kem.decaps (if i then sk1 else sk0) c)
    {α : Type} (oa : OracleComp (ASpecR D R SS CT S Tag) α) (cache : DCacheR SS S Tag) :
    simulateQ h ((simulateQ (redImplR S Tag dec P0 P1 cStar) oa).run cache)
      = runSR S Tag kem sk0 sk1 P0 P1 cStar oa cache := by
  unfold runSR
  rw [← QueryImpl.simulateQ_compose]
  refine simulateQ_StateT_compose _ _ _ (fun q c => ?_) oa cache
  rcases q with t | ⟨i, ct, tag, P⟩
  · change simulateQ h (AnoROM.liftL ((innerSecond t).run c)) = (simulateQ innerSecond
      (query (spec := WSpec D R SS S Tag) t : OracleComp (WSpec D R SS S Tag) _)).run c
    rw [hlift]
    erw [simulateQ_spec_query]
  · change simulateQ h (if cStar = some ct then pure (false, c) else _) =
      (simulateQ innerSecond (if cStar = some ct then pure false else _)).run c
    by_cases hc : cStar = some ct
    · simp only [hc, ↓reduceIte, simulateQ_pure, StateT.run_pure]
    · simp only [hc, ↓reduceIte, simulateQ_bind, hdec i ct hc, StateT.run_bind, liftV_second,
        bind_map_left]
      refine bind_congr fun ko => ?_
      rcases ko with _ | k
      · simp only [simulateQ_pure, StateT.run_pure]
      · simp only [simulateQ_map, hlift, StateT.run_map]
        erw [simulateQ_spec_query]
        rfl

/-! ## Hop 1: the challenge secret replaced by a uniform one (IND-CCA) -/

/-- `realSR` with the challenge's derivations read at a uniform secret instead of the
encapsulated one. -/
noncomputable def randSR (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    OracleComp (unifSpec + (D →ₒ R)) Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let z ← preSR S Tag kem A kp0 kp1 sp0 sp1
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let u ← (liftM ($ᵗ SS) : OracleComp (unifSpec + (D →ₒ R)) SS)
  let d ← deriveR S Tag u z.2
  postSR S Tag kem A kp0 kp1 sp0 sp1 z.1 e.1 d.1.2
    (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2

/-- The IND-CCA reduction's decapsulation for receiver `i`, its challenge key playing receiver
`b`: receiver `b`'s through its decapsulation oracle, the other's by running decapsulation under
`sko`, the key it generated, against its own oracle. -/
def decIndR (b : Bool) (sko : SK) (i : Bool) (c : CT) :
    OracleComp ((unifSpec + (D →ₒ R)) + (CT →ₒ Option SS)) (Option SS) :=
  if i = b then (query (spec := (unifSpec + (D →ₒ R)) + (CT →ₒ Option SS)) (.inr c) :
    OracleComp ((unifSpec + (D →ₒ R)) + (CT →ₒ Option SS)) (Option SS))
  else AnoROM.liftL (kem.decaps sko c)

/-- The IND-CCA reduction for receiver `b`, in the random oracle model: its challenge key is
receiver `b`'s, it generates the other receiver's key and both spending keys, runs the adversary
with the model's oracle passed to its own, the derivations lazily sampled and the scans answered
by `redImplR`, and reads the challenge's derivations at its challenge key. -/
noncomputable def redIndSR (b : Bool) (A : ScanAdversaryR D R SS PK CT S Tag) :
    kem.IND_CCA_Adversary where
  State := A.State × DCacheR SS S Tag × SK × S.Priv × S.Priv
  preChallenge pk := do
    let kpo ← AnoROM.liftL (C := CT) (K := SS) kem.keygen
    let sp0 ← AnoROM.liftL (C := CT) (K := SS)
      (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
    let sp1 ← AnoROM.liftL (C := CT) (K := SS)
      (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
    let z ← (simulateQ (redImplR S Tag (decIndR kem b kpo.2) (S.pub sp0) (S.pub sp1) none)
      (A.pre ((if b then kpo.1 else pk), S.pub sp0) ((if b then pk else kpo.1), S.pub sp1))).run ∅
    return (z.1, z.2, kpo.2, sp0, sp1)
  postChallenge st c k := do
    let d ← AnoROM.liftL (C := CT) (K := SS) (deriveR S Tag k st.2.1)
    (simulateQ (redImplR S Tag (decIndR kem b st.2.2.1) (S.pub st.2.2.2.1) (S.pub st.2.2.2.2)
      (some c)) (A.post st.1 c d.1.2
        (S.tweakPub (S.pub (if b then st.2.2.2.2 else st.2.2.2.1)) d.1.1))).run' d.2

omit [DecidableEq D] [SampleableType R] [SampleableType SS] [SampleableType S.Priv] in
/-- Before the challenge, the reduction's handler under the IND-CCA game's oracle runs as the
game's scan oracle, with receiver `b`'s key the challenge key. -/
theorem ind_pre_runR (b : Bool) (sk sko : SK) (P0 P1 : S.Pub) {α : Type}
    (oa : OracleComp (ASpecR D R SS CT S Tag) α) (cache : DCacheR SS S Tag) :
    simulateQ (kem.IND_CCA_preChallengeImpl sk)
        ((simulateQ (redImplR S Tag (decIndR kem b sko) P0 P1 none) oa).run cache)
      = runSR S Tag kem (if b then sko else sk) (if b then sk else sko) P0 P1 none oa cache := by
  refine redImplR_run S Tag kem _ (fun oa => AnoROM.simulateQ_pre_liftMR kem sk oa) _ _ _ _ _ _
    (fun i c _ => ?_) oa cache
  unfold decIndR
  by_cases hi : i = b
  · subst hi
    simp only [↓reduceIte]
    erw [simulateQ_spec_query]
    cases i <;> rfl
  · simp only [hi, ↓reduceIte]
    erw [AnoROM.simulateQ_pre_liftMR]
    cases i <;> cases b <;> first | exact absurd rfl hi | rfl

omit [DecidableEq D] [SampleableType R] [SampleableType SS] [SampleableType S.Priv] in
/-- After the challenge `cStar`, the same with the post-challenge oracle. -/
theorem ind_post_runR (b : Bool) (sk sko : SK) (P0 P1 : S.Pub) (cStar : CT) {α : Type}
    (oa : OracleComp (ASpecR D R SS CT S Tag) α) (cache : DCacheR SS S Tag) :
    simulateQ (kem.IND_CCA_postChallengeImpl sk cStar)
        ((simulateQ (redImplR S Tag (decIndR kem b sko) P0 P1 (some cStar)) oa).run cache)
      = runSR S Tag kem (if b then sko else sk) (if b then sk else sko) P0 P1 (some cStar) oa
          cache := by
  refine redImplR_run S Tag kem _ (fun oa => AnoROM.simulateQ_post_liftMR kem sk cStar oa) _ _ _
    _ _ _ (fun i c hc => ?_) oa cache
  have hc' : c ≠ cStar := fun h => hc (h ▸ rfl)
  unfold decIndR
  by_cases hi : i = b
  · subst hi
    simp only [↓reduceIte]
    erw [simulateQ_spec_query]
    change (if c = cStar then pure none else kem.decaps sk c) = _
    simp only [hc', ↓reduceIte]
    cases i <;> rfl
  · simp only [hi, ↓reduceIte]
    erw [AnoROM.simulateQ_post_liftMR]
    cases i <;> cases b <;> first | exact absurd rfl hi | rfl

omit [DecidableEq D] [SampleableType R] [SampleableType SS] in
/-- The reduction's first phase under the IND-CCA game's oracle. -/
theorem redIndSR_pre (b : Bool) (A : ScanAdversaryR D R SS PK CT S Tag)
    (sk : SK) (pk : PK) :
    simulateQ (kem.IND_CCA_preChallengeImpl sk) ((redIndSR S Tag kem b A).preChallenge pk)
      = (do
        let kpo ← kem.keygen
        let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
        let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
        let z ← runSR S Tag kem (if b then kpo.2 else sk) (if b then sk else kpo.2) (S.pub sp0)
          (S.pub sp1) none
          (A.pre ((if b then kpo.1 else pk), S.pub sp0) ((if b then pk else kpo.1), S.pub sp1)) ∅
        pure ((z.1, z.2, kpo.2, sp0, sp1) : (redIndSR S Tag kem b A).State)) := by
  erw [simulateQ_bind, AnoROM.simulateQ_pre_liftMR]
  refine bind_congr fun kpo => ?_
  erw [simulateQ_bind, AnoROM.simulateQ_pre_liftMR]
  refine bind_congr fun sp0 => ?_
  erw [simulateQ_bind, AnoROM.simulateQ_pre_liftMR]
  refine bind_congr fun sp1 => ?_
  erw [simulateQ_bind, ind_pre_runR]
  refine bind_congr fun z => ?_
  erw [simulateQ_pure]

omit [DecidableEq D] [SampleableType R] [SampleableType SS] in
/-- The reduction's second phase under the IND-CCA game's oracle. -/
theorem redIndSR_post (b : Bool) (A : ScanAdversaryR D R SS PK CT S Tag) (sk : SK)
    (st : (redIndSR S Tag kem b A).State) (c : CT) (k : SS) :
    simulateQ (kem.IND_CCA_postChallengeImpl sk c) ((redIndSR S Tag kem b A).postChallenge st c k)
      = (do
        let d ← deriveR S Tag k st.2.1
        Prod.fst <$> runSR S Tag kem (if b then st.2.2.1 else sk) (if b then sk else st.2.2.1)
          (S.pub st.2.2.2.1) (S.pub st.2.2.2.2) (some c)
          (A.post st.1 c d.1.2 (S.tweakPub (S.pub (if b then st.2.2.2.2 else st.2.2.2.1)) d.1.1))
          d.2) := by
  erw [simulateQ_bind, AnoROM.simulateQ_post_liftMR]
  refine bind_congr fun d => ?_
  rw [StateT.run'_eq]
  erw [simulateQ_map, ind_post_runR]

omit [DecidableEq D] [SampleableType R] in
/-- The reduction's IND-CCA experiment, as a computation of the model. -/
theorem indExpR_redIndSR (A : ScanAdversaryR D R SS PK CT S Tag) (b real : Bool) :
    AnoROM.indExpR kem (redIndSR S Tag kem b A) real = (do
      let kp ← kem.keygen
      let kpo ← kem.keygen
      let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
      let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
      let z ← runSR S Tag kem (if b then kpo.2 else kp.2) (if b then kp.2 else kpo.2) (S.pub sp0)
        (S.pub sp1) none
        (A.pre ((if b then kpo.1 else kp.1), S.pub sp0) ((if b then kp.1 else kpo.1), S.pub sp1)) ∅
      let e ← kem.encaps kp.1
      let kRand ← (liftM ($ᵗ SS) : OracleComp (unifSpec + (D →ₒ R)) SS)
      let d ← deriveR S Tag (if real then e.2 else kRand) z.2
      Prod.fst <$> runSR S Tag kem (if b then kpo.2 else kp.2) (if b then kp.2 else kpo.2)
        (S.pub sp0) (S.pub sp1) (some e.1)
        (A.post z.1 e.1 d.1.2 (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1)) d.2) := by
  unfold AnoROM.indExpR
  simp only [redIndSR_pre, redIndSR_post, bind_assoc]
  rfl

/-- Hop 1, real side: with the real key, the reduction's IND-CCA experiment is `realSR b`. -/
theorem ind_realSR (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    (ProbCompRuntime.rom (D →ₒ R)).evalDist (AnoROM.indExpR kem (redIndSR S Tag kem b A) true)
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist (realSR S Tag kem A b) := by
  rw [indExpR_redIndSR, ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  unfold realSR preSR postSR
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine rom_congr (D := D) (R := R) _ _ _ _ fun kp0 _ =>
      rom_congr (D := D) (R := R) _ _ _ _ fun kp1 _ => ?_
    refine rom_congr (D := D) (R := R) _ _ _ _ fun sp0 _ =>
      rom_congr (D := D) (R := R) _ _ _ _ fun sp1 _ => ?_
    refine rom_congr (D := D) (R := R) _ _ _ _ fun z _ =>
      rom_congr (D := D) (R := R) _ _ _ _ fun e _ => ?_
    exact rom_drop (D := D) (R := R) _ _ _
  · simp only [↓reduceIte, hkg]
    refine (rom_swap _ _ _ _).trans ?_
    refine rom_congr (D := D) (R := R) _ _ _ _ fun kp0 _ =>
      rom_congr (D := D) (R := R) _ _ _ _ fun kp1 _ => ?_
    refine rom_congr (D := D) (R := R) _ _ _ _ fun sp0 _ =>
      rom_congr (D := D) (R := R) _ _ _ _ fun sp1 _ => ?_
    refine rom_congr (D := D) (R := R) _ _ _ _ fun z _ =>
      rom_congr (D := D) (R := R) _ _ _ _ fun e _ => ?_
    exact rom_drop (D := D) (R := R) _ _ _

/-- Hop 1, random side: with a uniform key, the reduction's IND-CCA experiment is `randSR b`. -/
theorem ind_randSR (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    (ProbCompRuntime.rom (D →ₒ R)).evalDist (AnoROM.indExpR kem (redIndSR S Tag kem b A) false)
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist (randSR S Tag kem A b) := by
  rw [indExpR_redIndSR, ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  unfold randSR preSR postSR
  simp only [Bool.false_eq_true, ↓reduceIte, hkg]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    exact rom_swap _ _ _ _

/-- **Hop 1.** For each receiver, the distance is the reduction's IND-CCA advantage in the random
oracle model. -/
theorem hop_indSR (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    ((ProbCompRuntime.rom (D →ₒ R)).evalDist (realSR S Tag kem A b)).boolDist
        ((ProbCompRuntime.rom (D →ₒ R)).evalDist (randSR S Tag kem A b))
      = kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redIndSR S Tag kem b A) := by
  rw [AnoROM.ind_advantage_eqR, ind_realSR S Tag kem kg hkg, ind_randSR S Tag kem kg hkg]

/-! ## Hop 2: the uniform secret's derivations replaced by fresh ones (hidden seed) -/

/-- The game up to the challenge's derivations, receiver `b` paid: the keys, the adversary's first
phase with its scans, and the encapsulation; it returns the adversary's state, the ciphertext and
the keys. -/
noncomputable def preWS (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    OracleComp (WSpec D R SS S Tag) (A.State × CT × (PK × SK) × (PK × SK) × S.Priv × S.Priv) := do
  let kp0 ← liftV kem.keygen
  let kp1 ← liftV kem.keygen
  let sp0 ← liftV (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let sp1 ← liftV (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let st ← simulateQ (scanImplR S Tag kem kp0.2 kp1.2 (S.pub sp0) (S.pub sp1) none)
    (A.pre (kp0.1, S.pub sp0) (kp1.1, S.pub sp1))
  let e ← liftV (kem.encaps (if b then kp1.1 else kp0.1))
  return (st, e.1, kp0, kp1, sp0, sp1)

/-- The adversary's second phase, with its scans, on the challenge's derivations `d`. -/
noncomputable def postWS (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool)
    (z : A.State × CT × (PK × SK) × (PK × SK) × S.Priv × S.Priv) (d : S.Tweak × Tag) :
    OracleComp (WSpec D R SS S Tag) Bool :=
  simulateQ (scanImplR S Tag kem z.2.2.1.2 z.2.2.2.1.2 (S.pub z.2.2.2.2.1) (S.pub z.2.2.2.2.2)
    (some z.2.1))
    (A.post z.1 z.2.1 d.2 (S.tweakPub (S.pub (if b then z.2.2.2.2.2 else z.2.2.2.2.1)) d.1))

/-- `randSR` with the challenge's derivations drawn fresh. -/
noncomputable def idealSR (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    OracleComp (unifSpec + (D →ₒ R)) Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let z ← preSR S Tag kem A kp0 kp1 sp0 sp1
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let d ← (liftM ($ᵗ (S.Tweak × Tag)) : OracleComp (unifSpec + (D →ₒ R)) _)
  postSR S Tag kem A kp0 kp1 sp0 sp1 z.1 e.1 d.2
    (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1) z.2

omit [DecidableEq D] [SampleableType R] [SampleableType SS] in
theorem realU_runS (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) (u : SS) :
    (simulateQ innerSecond (chalReal (preWS S Tag kem A b) (postWS S Tag kem A b) u)).run' ∅
      = (do
          let kp0 ← kem.keygen
          let kp1 ← kem.keygen
          let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
          let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
          let z ← preSR S Tag kem A kp0 kp1 sp0 sp1
          let e ← kem.encaps (if b then kp1.1 else kp0.1)
          return (kp0, kp1, sp0, sp1, z, e)) >>= fun a => (do
        let d ← deriveR S Tag u a.2.2.2.2.1.2
        postSR S Tag kem A a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1.1 a.2.2.2.2.2.1 d.1.2
          (S.tweakPub (S.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1.1) d.2) := by
  simp only [chalReal, preWS, postWS, preSR, postSR, runSR, simulateQ_bind, StateT.run'_eq,
    StateT.run_bind, liftV_second, derive_run, map_bind, bind_map_left, bind_assoc, pure_bind]
  rfl

omit [DecidableEq D] [SampleableType R] [SampleableType SS] in
theorem idealSR_run (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    (simulateQ innerSecond (chalIdeal (preWS S Tag kem A b) (postWS S Tag kem A b))).run' ∅
      = idealSR S Tag kem A b := by
  simp only [chalIdeal, preWS, postWS, idealSR, preSR, postSR, runSR, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind, liftV_second, map_bind, bind_map_left, bind_assoc, pure_bind]

/-- `randSR` with its uniform secret drawn first. -/
theorem randSR_dist (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    𝒟[(simulateQ (D →ₒ R).romImpl (randSR S Tag kem A b)).run' ∅]
      = 𝒟[($ᵗ SS) >>= fun u => runN (chalReal (preWS S Tag kem A b) (postWS S Tag kem A b) u)] := by
  have h : randSR S Tag kem A b = (do
      let kp0 ← kem.keygen
      let kp1 ← kem.keygen
      let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
      let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
      let z ← preSR S Tag kem A kp0 kp1 sp0 sp1
      let e ← kem.encaps (if b then kp1.1 else kp0.1)
      return (kp0, kp1, sp0, sp1, z, e)) >>= fun a =>
        (liftM ($ᵗ SS) : OracleComp (unifSpec + (D →ₒ R)) SS) >>= fun u => (do
          let d ← deriveR S Tag u a.2.2.2.2.1.2
          postSR S Tag kem A a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1.1 a.2.2.2.2.2.1 d.1.2
            (S.tweakPub (S.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1.1) d.2) := by
    simp only [randSR, bind_assoc, pure_bind]
  rw [h, AnoROM.evalDist_run'_bind_liftM_swap]
  simp only [runN, realU_runS]

omit [DecidableEq D] [SampleableType R] [SampleableType SS] [DecidableEq SS] [SampleableType S.Priv]
  [SampleableType (S.Tweak × Tag)] in
/-- The scan oracle passes the adversary's derivation queries through and makes one derivation
query per scan (its decapsulation queries only `D →ₒ R`): a program making at most `q`
derivation queries and `qs` scan queries makes at most `q + qs` derivation queries under it. -/
theorem scanImplR_bound (sk0 sk1 : SK) (P0 P1 : S.Pub) (cStar : Option CT) {α : Type}
    (oa : OracleComp (ASpecR D R SS CT S Tag) α) (q qs : ℕ)
    (hq : IsQueryBoundP oa (fun t => isDeriveQ t = true) q)
    (hs : IsQueryBoundP oa (fun t => isScanQ t = true) qs) :
    IsQueryBoundP (simulateQ (scanImplR S Tag kem sk0 sk1 P0 P1 cStar) oa)
      (fun t => t.isRight = true) (q + qs) := by
  have h := (hq.or hs).simulateQ_of_step_le (cost := 1)
    (impl := scanImplR S Tag kem sk0 sk1 P0 P1 cStar) (q := fun t => t.isRight = true) ?_ ?_
  · simpa using h
  · rintro ((t | k) | ⟨i, c, tag, P⟩) hp
    · simp [isDeriveQ, isScanQ] at hp
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
    · change IsQueryBoundP (if cStar = some c then pure false else _) _ 1
      by_cases hc : cStar = some c
      · simp only [hc, ↓reduceIte]
        exact isQueryBoundP_pure _ _ _
      · simp only [hc, ↓reduceIte]
        refine isQueryBoundP_bind_le (liftV_bound _) (m := 1) (fun ko _ => ?_) (by omega)
        rcases ko with _ | k
        · exact isQueryBoundP_pure _ _ _
        · exact (isQueryBoundP_map_iff _ _ _).2
            ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
  · rintro ((t | k) | q) hp
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp at h
    · simp [isDeriveQ] at hp
    · simp [isScanQ] at hp

/-- **Hop 2.** Replacing the challenge's derivations at the uniform secret by fresh ones moves the
experiment by at most `(q₁ + q₂ + qs₁ + qs₂) / |SS|`: each scan query is one derivation query,
which could hit the uniform secret. -/
theorem hop_hitSR [Fintype SS] (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool)
    (q₁ q₂ qs₁ qs₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDeriveQ t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDeriveQ t = true) q₂)
    (hspre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isScanQ t = true) qs₁)
    (hspost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isScanQ t = true) qs₂) :
    ((ProbCompRuntime.rom (D →ₒ R)).evalDist (randSR S Tag kem A b)).boolDist
        ((ProbCompRuntime.rom (D →ₒ R)).evalDist (idealSR S Tag kem A b))
      ≤ (q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card SS : ℝ≥0∞)⁻¹ := by
  have hideal : (simulateQ (D →ₒ R).romImpl (idealSR S Tag kem A b)).run' ∅
      = runN (chalIdeal (preWS S Tag kem A b) (postWS S Tag kem A b)) := by
    rw [runN, idealSR_run]
  have hb : IsQueryBoundP (preWS S Tag kem A b) (fun t => t.isRight = true) (q₁ + qs₁) := by
    refine (isQueryBoundP_bind (liftV_bound _) fun _ _ => isQueryBoundP_bind (liftV_bound _)
      fun _ _ => isQueryBoundP_bind (liftV_bound _) fun _ _ =>
      isQueryBoundP_bind (liftV_bound _) fun _ _ => isQueryBoundP_bind
        (scanImplR_bound S Tag kem _ _ _ _ _ _ q₁ qs₁ (hpre _ _) (hspre _ _)) fun _ _ =>
      isQueryBoundP_bind (liftV_bound _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
  have hq : (q₁ + qs₁ + (q₂ + qs₂) : ℕ) = q₁ + q₂ + qs₁ + qs₂ := by omega
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist, randSR_dist, hideal, ← hq]
  refine boolDist_le_of_le _ _ _ fun P => ?_
  rw [map_bind]
  exact hs_leR _ _ (q₁ + qs₁) (q₂ + qs₂) hb (fun _ _ => scanImplR_bound S Tag kem _ _ _ _ _ _ q₂
    qs₂ (hpost _ _ _ _) (hspost _ _ _ _)) P

/-! ## Hop 3: the stealth key made independent of the receiver -/

/-- `idealSR` with the stealth key built from receiver 0's spending key, whichever receiver is
paid: only the ciphertext depends on `b`. -/
noncomputable def anoTSR (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    OracleComp (unifSpec + (D →ₒ R)) Bool := do
  let kp0 ← kem.keygen
  let kp1 ← kem.keygen
  let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
  let z ← preSR S Tag kem A kp0 kp1 sp0 sp1
  let e ← kem.encaps (if b then kp1.1 else kp0.1)
  let d ← (liftM ($ᵗ (S.Tweak × Tag)) : OracleComp (unifSpec + (D →ₒ R)) _)
  postSR S Tag kem A kp0 kp1 sp0 sp1 z.1 e.1 d.2 (S.tweakPub (S.pub sp0) d.1) z.2

omit [SampleableType SS] in
/-- **Hop 3.** Under `TweakHides`, the two experiments have one distribution. -/
theorem hop_tweakSR (hT : TweakHides S Tag) (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    (ProbCompRuntime.rom (D →ₒ R)).evalDist (idealSR S Tag kem A b)
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist (anoTSR S Tag kem A b) := by
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  unfold idealSR anoTSR
  refine rom_congr (D := D) (R := R) _ _ _ _ fun kp0 _ => rom_congr (D := D) (R := R) _ _ _ _
    fun kp1 _ => rom_congr (D := D) (R := R) _ _ _ _ fun sp0 _ => rom_congr (D := D) (R := R)
    _ _ _ _ fun sp1 _ => rom_congr (D := D) (R := R) _ _ _ _ fun z _ =>
    rom_congr (D := D) (R := R) _ _ _ _ fun e c => ?_
  rw [AnoROM.run'_liftM_bind, AnoROM.run'_liftM_bind]
  have h := ((hT (S.pub (if b then sp1 else sp0)) (S.pub sp0)).bind_left fun x =>
    (simulateQ (D →ₒ R).romImpl (postSR S Tag kem A kp0 kp1 sp0 sp1 z.1 e.1 x.1 x.2 z.2)).run'
      c).evalDist_eq
  simpa only [bind_map_left] using h

/-! ## Hop 4: the receiver's ciphertext (ANO-CCA) -/

/-- The ANO-CCA reduction's decapsulation for receiver `i`: its decapsulation oracle under key
`i`. -/
def decAnoR (i : Bool) (c : CT) :
    OracleComp ((unifSpec + (D →ₒ R)) + ((Bool × CT) →ₒ Option SS)) (Option SS) :=
  (query (spec := (unifSpec + (D →ₒ R)) + ((Bool × CT) →ₒ Option SS)) (.inr (i, c)) :
    OracleComp ((unifSpec + (D →ₒ R)) + ((Bool × CT) →ₒ Option SS)) (Option SS))

/-- The ANO-CCA reduction in the random oracle model: it draws both spending keys, runs the
adversary on its two challenge keys with the model's oracle passed to its own, the derivations
lazily sampled and every scan answered through its decapsulation oracle under the scanning
receiver's key, and answers the challenge ciphertext with a fresh tag and receiver 0's spending
key under a fresh tweak. It ignores the encapsulated key. -/
noncomputable def redAnoSR (A : ScanAdversaryR D R SS PK CT S Tag) : kem.ANO_CCA_Adversary where
  State := A.State × DCacheR SS S Tag × S.Priv × S.Priv
  preChallenge pk0 pk1 := do
    let sp0 ← AnoROM.liftL (C := Bool × CT) (K := SS)
      (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
    let sp1 ← AnoROM.liftL (C := Bool × CT) (K := SS)
      (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
    let z ← (simulateQ (redImplR S Tag (decAnoR (D := D) (R := R)) (S.pub sp0) (S.pub sp1) none)
      (A.pre (pk0, S.pub sp0) (pk1, S.pub sp1))).run ∅
    return (z.1, z.2, sp0, sp1)
  postChallenge st c _ := do
    let d ← AnoROM.liftL (C := Bool × CT) (K := SS)
      (liftM ($ᵗ (S.Tweak × Tag)) : OracleComp (unifSpec + (D →ₒ R)) _)
    (simulateQ (redImplR S Tag (decAnoR (D := D) (R := R)) (S.pub st.2.2.1) (S.pub st.2.2.2)
      (some c)) (A.post st.1 c d.2 (S.tweakPub (S.pub st.2.2.1) d.1))).run' st.2.1

omit [DecidableEq D] [SampleableType R] [SampleableType SS] [SampleableType S.Priv] in
/-- Before the challenge, the reduction's handler under the ANO-CCA game's oracle runs as the
game's scan oracle. -/
theorem ano_pre_runR (sk0 sk1 : SK) (P0 P1 : S.Pub) {α : Type}
    (oa : OracleComp (ASpecR D R SS CT S Tag) α) (cache : DCacheR SS S Tag) :
    simulateQ (kem.ANO_CCA_preChallengeImpl sk0 sk1)
        ((simulateQ (redImplR S Tag (decAnoR (D := D) (R := R)) P0 P1 none) oa).run cache)
      = runSR S Tag kem sk0 sk1 P0 P1 none oa cache := by
  refine redImplR_run S Tag kem _ (fun oa => simulateQ_anoPre_liftL kem sk0 sk1 oa) _ _ _ _ _ _
    (fun i c _ => ?_) oa cache
  unfold decAnoR
  erw [simulateQ_spec_query]
  cases i <;> rfl

omit [DecidableEq D] [SampleableType R] [SampleableType SS] [SampleableType S.Priv] in
/-- After the challenge `cStar`, the same with the post-challenge oracle. -/
theorem ano_post_runR (sk0 sk1 : SK) (P0 P1 : S.Pub) (cStar : CT) {α : Type}
    (oa : OracleComp (ASpecR D R SS CT S Tag) α) (cache : DCacheR SS S Tag) :
    simulateQ (kem.ANO_CCA_postChallengeImpl sk0 sk1 cStar)
        ((simulateQ (redImplR S Tag (decAnoR (D := D) (R := R)) P0 P1 (some cStar)) oa).run cache)
      = runSR S Tag kem sk0 sk1 P0 P1 (some cStar) oa cache := by
  refine redImplR_run S Tag kem _ (fun oa => simulateQ_anoPost_liftL kem sk0 sk1 cStar oa) _ _ _
    _ _ _ (fun i c hc => ?_) oa cache
  have hc' : c ≠ cStar := fun h => hc (h ▸ rfl)
  unfold decAnoR
  erw [simulateQ_spec_query]
  change (if c = cStar then pure none else
    if i then kem.decaps sk1 c else kem.decaps sk0 c) = _
  simp only [hc', ↓reduceIte]
  cases i <;> rfl

omit [DecidableEq D] [SampleableType R] [SampleableType SS] in
/-- The reduction's first phase under the ANO-CCA game's oracle. -/
theorem redAnoSR_pre (A : ScanAdversaryR D R SS PK CT S Tag)
    (sk0 sk1 : SK) (pk0 pk1 : PK) :
    simulateQ (kem.ANO_CCA_preChallengeImpl sk0 sk1) ((redAnoSR S Tag kem A).preChallenge pk0 pk1)
      = (do
        let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
        let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
        let z ← runSR S Tag kem sk0 sk1 (S.pub sp0) (S.pub sp1) none
          (A.pre (pk0, S.pub sp0) (pk1, S.pub sp1)) ∅
        pure ((z.1, z.2, sp0, sp1) : (redAnoSR S Tag kem A).State)) := by
  erw [simulateQ_bind, simulateQ_anoPre_liftL]
  refine bind_congr fun sp0 => ?_
  erw [simulateQ_bind, simulateQ_anoPre_liftL]
  refine bind_congr fun sp1 => ?_
  erw [simulateQ_bind, ano_pre_runR]
  refine bind_congr fun z => ?_
  erw [simulateQ_pure]

omit [DecidableEq D] [SampleableType R] [SampleableType SS] in
/-- The reduction's second phase under the ANO-CCA game's oracle. -/
theorem redAnoSR_post (A : ScanAdversaryR D R SS PK CT S Tag) (sk0 sk1 : SK)
    (st : (redAnoSR S Tag kem A).State) (c : CT) (k : SS) :
    simulateQ (kem.ANO_CCA_postChallengeImpl sk0 sk1 c) ((redAnoSR S Tag kem A).postChallenge st c k)
      = (do
        let d ← (liftM ($ᵗ (S.Tweak × Tag)) : OracleComp (unifSpec + (D →ₒ R)) _)
        Prod.fst <$> runSR S Tag kem sk0 sk1 (S.pub st.2.2.1) (S.pub st.2.2.2) (some c)
          (A.post st.1 c d.2 (S.tweakPub (S.pub st.2.2.1) d.1)) st.2.1) := by
  erw [simulateQ_bind, simulateQ_anoPost_liftL]
  refine bind_congr fun d => ?_
  rw [StateT.run'_eq]
  erw [simulateQ_map, ano_post_runR]

omit [DecidableEq D] [SampleableType R] in
/-- The reduction's fixed-bit ANO-CCA experiment with the real key, as a computation of the
model. -/
theorem anoExpR_redAnoSR (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    AnoROM.anoExpR kem (redAnoSR S Tag kem A) true b = (do
      let kp0 ← kem.keygen
      let kp1 ← kem.keygen
      let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
      let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (D →ₒ R)) S.Priv)
      let z ← runSR S Tag kem kp0.2 kp1.2 (S.pub sp0) (S.pub sp1) none
        (A.pre (kp0.1, S.pub sp0) (kp1.1, S.pub sp1)) ∅
      let e ← kem.encaps (if b then kp1.1 else kp0.1)
      let _ ← (liftM ($ᵗ SS) : OracleComp (unifSpec + (D →ₒ R)) SS)
      let d ← (liftM ($ᵗ (S.Tweak × Tag)) : OracleComp (unifSpec + (D →ₒ R)) _)
      Prod.fst <$> runSR S Tag kem kp0.2 kp1.2 (S.pub sp0) (S.pub sp1) (some e.1)
        (A.post z.1 e.1 d.2 (S.tweakPub (S.pub sp0) d.1)) z.2) := by
  unfold AnoROM.anoExpR
  simp only [redAnoSR_pre, redAnoSR_post, bind_assoc]
  rfl

/-- The reduction's fixed-bit ANO-CCA experiment is `anoTSR`. -/
theorem ano_eqSR (A : ScanAdversaryR D R SS PK CT S Tag) (b : Bool) :
    (ProbCompRuntime.rom (D →ₒ R)).evalDist (AnoROM.anoExpR kem (redAnoSR S Tag kem A) true b)
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist (anoTSR S Tag kem A b) := by
  rw [anoExpR_redAnoSR, ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  unfold anoTSR preSR postSR
  refine rom_congr (D := D) (R := R) _ _ _ _ fun kp0 _ => rom_congr (D := D) (R := R) _ _ _ _
    fun kp1 _ => rom_congr (D := D) (R := R) _ _ _ _ fun sp0 _ => rom_congr (D := D) (R := R)
    _ _ _ _ fun sp1 _ => rom_congr (D := D) (R := R) _ _ _ _ fun z _ =>
    rom_congr (D := D) (R := R) _ _ _ _ fun e c => ?_
  exact rom_drop (D := D) (R := R) _ _ _

/-- **Hop 4.** The distance is the reduction's ANO-CCA advantage in the random oracle model. -/
theorem hop_anoSR (A : ScanAdversaryR D R SS PK CT S Tag) :
    ((ProbCompRuntime.rom (D →ₒ R)).evalDist (anoTSR S Tag kem A true)).boolDist
        ((ProbCompRuntime.rom (D →ₒ R)).evalDist (anoTSR S Tag kem A false))
      = kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redAnoSR S Tag kem A) := by
  rw [AnoROM.ano_advantage_eqR, ano_eqSR, ano_eqSR]

/-! ## The theorem -/

/-- **Receiver unlinkability, one payment, with a scan oracle, in the random oracle model.** For
a KEM whose key generation makes no oracle query (`hkg`), an adversary whose two phases make at
most `q₁` and `q₂` derivation queries and at most `qs₁` and `qs₂` scan queries, and a spend
scheme whose tweak hides the spending key,

    scanAdvantageR A ≤ Adv^{IND-CCA}(redIndSR true A) + Adv^{IND-CCA}(redIndSR false A)
                       + 2 (q₁ + q₂ + qs₁ + qs₂) / |SS| + Adv^{ANO-CCA}(redAnoSR A),

all advantages in the random oracle model. The reductions answer the scans through their
decapsulation oracles or with the key they generated. -/
theorem scan_unlinkabilityR [Fintype SS] (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg)
    (hT : TweakHides S Tag) (A : ScanAdversaryR D R SS PK CT S Tag) (q₁ q₂ qs₁ qs₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDeriveQ t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDeriveQ t = true) q₂)
    (hspre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isScanQ t = true) qs₁)
    (hspost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isScanQ t = true) qs₂) :
    scanAdvantageR S Tag kem A
      ≤ kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redIndSR S Tag kem true A)
        + kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redIndSR S Tag kem false A)
        + 2 * ((q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card SS : ℝ≥0∞)⁻¹)
        + kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redAnoSR S Tag kem A) := by
  rw [scanAdvantageR_eq]
  have h3 : ((ProbCompRuntime.rom (D →ₒ R)).evalDist (idealSR S Tag kem A true)).boolDist
      ((ProbCompRuntime.rom (D →ₒ R)).evalDist (idealSR S Tag kem A false))
      = kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redAnoSR S Tag kem A) := by
    rw [hop_tweakSR S Tag kem hT A true, hop_tweakSR S Tag kem hT A false, hop_anoSR]
  set eT := (ProbCompRuntime.rom (D →ₒ R)).evalDist (realSR S Tag kem A true)
  set eF := (ProbCompRuntime.rom (D →ₒ R)).evalDist (realSR S Tag kem A false)
  set rT := (ProbCompRuntime.rom (D →ₒ R)).evalDist (randSR S Tag kem A true)
  set rF := (ProbCompRuntime.rom (D →ₒ R)).evalDist (randSR S Tag kem A false)
  set iT := (ProbCompRuntime.rom (D →ₒ R)).evalDist (idealSR S Tag kem A true)
  set iF := (ProbCompRuntime.rom (D →ₒ R)).evalDist (idealSR S Tag kem A false)
  set δ := ((q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card SS : ℝ≥0∞)⁻¹)
  have h1 : eT.boolDist rT = _ := hop_indSR S Tag kem kg hkg A true
  have h2 : rT.boolDist iT ≤ δ :=
    hop_hitSR S Tag kem A true q₁ q₂ qs₁ qs₂ hpre hpost hspre hspost
  have h4 : rF.boolDist iF ≤ δ :=
    hop_hitSR S Tag kem A false q₁ q₂ qs₁ qs₂ hpre hpost hspre hspost
  have h5 : eF.boolDist rF = _ := hop_indSR S Tag kem kg hkg A false
  calc eT.boolDist eF
      ≤ eT.boolDist rT + (rT.boolDist iT + (iT.boolDist iF + (iF.boolDist rF + rF.boolDist eF))) :=
        (Measure.boolDist_triangle eT rT eF).trans (add_le_add le_rfl
          ((Measure.boolDist_triangle rT iT eF).trans (add_le_add le_rfl
            ((Measure.boolDist_triangle iT iF eF).trans (add_le_add le_rfl
              (Measure.boolDist_triangle iF rF eF))))))
    _ ≤ _ := by
      rw [Measure.boolDist_comm iF rF, Measure.boolDist_comm rF eF, h1, h3, h5]
      calc _ ≤ kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redIndSR S Tag kem true A)
            + (δ + (kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R)) (redAnoSR S Tag kem A)
              + (δ + kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R))
                (redIndSR S Tag kem false A)))) :=
            add_le_add le_rfl (add_le_add h2 (add_le_add le_rfl (add_le_add h4 le_rfl)))
        _ = _ := by ring

end GameR

/-! ## X-Wing's suite -/

section XWing

open XWingROM

variable (M : KEM) [SampleableType M.Coins] [DecidableEq M.CT] [DecidableEq M.SS]
  [SampleableType M.SS] (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G]
  [Module F G] [DecidableEq G] (g : G) (Key : Type) [SampleableType Key] [DecidableEq Key]
  [Fintype Key] (H : M.SS × G × G × G → Key)
  (S : SpendScheme) (Tag : Type) [DecidableEq Tag] [SampleableType S.Priv]
  [SampleableType (S.Tweak × Tag)]

omit [SampleableType M.SS] in
/-- **Receiver unlinkability with a scan oracle for X-Wing**, in the random oracle model:
`scan_unlinkabilityR` for `xwingRO`, the scheme of `xwingSuite`'s model, whose combiner is the
oracle. A scan decapsulates with X-Wing's decapsulation, which queries the combiner's oracle. -/
theorem xwing_scan_unlinkability (hT : TweakHides S Tag)
    (A : ScanAdversaryR (M.SS × G × G × G) Key Key (M.PK × G) (M.CT × G) S Tag)
    (q₁ q₂ qs₁ qs₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDeriveQ t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDeriveQ t = true) q₂)
    (hspre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isScanQ t = true) qs₁)
    (hspost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isScanQ t = true) qs₂) :
    scanAdvantageR S Tag (xwingRO M F g Key) A
      ≤ (xwingRO M F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
          (redIndSR S Tag (xwingRO M F g Key) true A)
        + (xwingRO M F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
          (redIndSR S Tag (xwingRO M F g Key) false A)
        + 2 * ((q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card Key : ℝ≥0∞)⁻¹)
        + (xwingRO M F g Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
          (redAnoSR S Tag (xwingRO M F g Key) A) :=
  scan_unlinkabilityR S Tag (xwingRO M F g Key) _ (keygen_lift M F g Key) hT A q₁ q₂ qs₁ qs₂ hpre
    hpost hspre hspost

/-- **The bound on `xwingSuite`'s own terms.** The IND-CCA and ANO-CCA advantages above are
bounded by the suite's fields `ind_cca` and `ano_cca`. -/
theorem xwingSuite_scan_unlinkability (hM : M.Correct) (hT : TweakHides S Tag)
    (A : ScanAdversaryR (M.SS × G × G × G) Key Key (M.PK × G) (M.CT × G) S Tag)
    (q₁ q₂ qs₁ qs₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDeriveQ t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDeriveQ t = true) q₂)
    (hspre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isScanQ t = true) qs₁)
    (hspost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isScanQ t = true) qs₂) :
    scanAdvantageR S Tag (xwingRO M F g Key) A
      ≤ ((xwingSuite M F g Key H hM).indAdvantage ((xwingSuite M F g Key H hM).indReduction
            (redIndSR S Tag (xwingRO M F g Key) true A))
          + (xwingSuite M F g Key H hM).indSlack (redIndSR S Tag (xwingRO M F g Key) true A))
        + ((xwingSuite M F g Key H hM).indAdvantage ((xwingSuite M F g Key H hM).indReduction
            (redIndSR S Tag (xwingRO M F g Key) false A))
          + (xwingSuite M F g Key H hM).indSlack (redIndSR S Tag (xwingRO M F g Key) false A))
        + 2 * ((q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card Key : ℝ≥0∞)⁻¹)
        + ((xwingSuite M F g Key H hM).anoAdvantage ((xwingSuite M F g Key H hM).anoReduction
            (redAnoSR S Tag (xwingRO M F g Key) A))
          + (xwingSuite M F g Key H hM).anoSlack (redAnoSR S Tag (xwingRO M F g Key) A)) :=
  (xwing_scan_unlinkability M F g Key S Tag hT A q₁ q₂ qs₁ qs₂ hpre hpost hspre hspost).trans
    (add_le_add (add_le_add (add_le_add ((xwingSuite M F g Key H hM).ind_cca _)
      ((xwingSuite M F g Key H hM).ind_cca _)) le_rfl) ((xwingSuite M F g Key H hM).ano_cca _))

end XWing

end UnlinkScan

end PQSAP
