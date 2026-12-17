/-
Privacy/UnlinkabilityScan.lean -- receiver unlinkability for one payment under an `ERCSuite`
(`Unlinkability.lean`), against an adversary that may also ask whether either receiver's scan
accepts an announcement of its choice.

The game (`scanGame`) is `unlinkGame` with a scan oracle beside the derivation oracle in both
phases. A scan query names a receiver and an announcement (ciphertext, view tag, stealth key); the
receiver decapsulates the ciphertext with its viewing key, queries the derivation oracle at the
secret for the tweak and the view tag, and accepts if the view tag matches and the stealth key is
its spending key tweaked (`scanImpl`, `scanCheck`), as `scan` in `spec/lean/PQSAP.lean` and the
ERC's scanning. After the challenge, a scan query whose ciphertext is the challenge ciphertext is
refused (answered `false`) under either receiver, as decapsulation of the challenge is in a CCA
game. The advantage (`scanAdvantage`) is the game's Boolean bias under VCVio's random-oracle
runtime.

PROVED (`scan_unlinkability`): for a spend scheme whose tweak hides the spending key
(`TweakHides`) and every adversary `A` whose two phases make at most `q₁` and `q₂` derivation
queries and at most `qs₁` and `qs₂` scan queries,

  scanAdvantage A ≤ IND-CCA(redIndS true A) + IND-CCA(redIndS false A)
                    + 2 (q₁ + q₂ + qs₁ + qs₂) / |SS| + ANO-CCA(redAnoS A),

each advantage against the suite's KEM (`s.kem.toScheme`). The proof goes through the four
experiments of `unlinkability`, with the scan oracle in each:

  1. `realS b`, the game with the receiver fixed (`scanAdvantage_eq`);
  2. `randS b`, the challenge's derivations read at a uniform secret. The distance is the IND-CCA
     advantage of `redIndS b`, which answers receiver `b`'s scans through its decapsulation oracle
     and the other receiver's with the key it generated (`hop_indS`);
  3. `idealS b`, the challenge's derivations fresh. The two differ only if a derivation query hits
     the uniform secret; each scan makes one derivation query, so the scans count in VCVio's
     hidden-seed lemma beside the adversary's own queries (`hop_hitS`);
  4. `anoTS b`, the stealth key built from receiver 0's spending key (`hop_tweakS`). The distance
     between the two receivers is the ANO-CCA advantage of `redAnoS`, which answers every scan
     through its decapsulation oracle under the receiver's key (`hop_anoS`).

Every scan query the reductions receive is answered through the KEM games' decapsulation oracles
or with a key the reduction holds; none needs the challenge key's secret on the challenge
ciphertext, because those queries are the refused ones (`ind_pre_run`, `ind_post_run`,
`ano_pre_run`, `ano_post_run`). The bound is `unlinkability`'s with the scan queries added to the
guessing term.

On the suite's own terms (`ScanUnlinkabilityBound`), the bound holds for every suite cited in the
standard model (`scanUnlinkabilityBound_ofCited`).

The refused queries. A scan of the challenge ciphertext by either receiver would tell which
receiver was paid, so the game refuses it after the challenge, as the CCA games refuse
decapsulation of the challenge ciphertext. In a deployment, this is the case of a receiver that
acts on the payment itself, for example by spending from the stealth address: that shows that it
is the receiver, and is outside this model. Scans of every other announcement, including ones that
reuse the challenge's view tag or stealth key with another ciphertext, are answered.

`UnlinkabilityScanROM.lean` proves the same bound in the random oracle model, and for X-Wing's
suite, whose decapsulation queries the combiner's oracle.

NOT PROVED: the quantum random oracle model; several payments with a scan oracle.
-/
import Privacy.Unlinkability

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace UnlinkScan

/-! ## The query kinds -/

/-- The adversary's derivation queries. -/
def isDeriveQ {α ι₁ ι₂ : Type} : (α ⊕ ι₁) ⊕ ι₂ → Bool
  | .inl (.inr _) => true
  | _ => false

/-- The adversary's scan queries. -/
def isScanQ {α ι₁ ι₂ : Type} : (α ⊕ ι₁) ⊕ ι₂ → Bool
  | .inr _ => true
  | _ => false

section Scan

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type)

/-- The scan oracle: a receiver (`false` for receiver 0, `true` for receiver 1) and an
announcement (ciphertext, view tag, stealth key); the answer is whether that receiver's scan
accepts it. -/
abbrev scanSpec := (Bool × s.kem.CT × Tag × S.Pub) →ₒ Bool

/-- The adversary's oracles: coins, the derivation oracle and the scan oracle. -/
abbrev ASpec := (unifSpec + deriveSpec s S Tag) + scanSpec s S Tag

/-- An unlinkability adversary with a scan oracle: as `UnlinkAdversary`, with the scan oracle
beside the derivation oracle in both phases. -/
structure ScanAdversary where
  State : Type
  pre : s.kem.PK × S.Pub → s.kem.PK × S.Pub → OracleComp (ASpec s S Tag) State
  post : State → s.kem.CT → Tag → S.Pub → OracleComp (ASpec s S Tag) Bool

variable [DecidableEq Tag]

/-- The scan's test, as `scan` in `spec/lean/PQSAP.lean`, on the derivations `d` (tweak and view
tag) of the decapsulated secret: the view tag matches and the stealth key is the spending key `P`
tweaked. -/
def scanCheck (P : S.Pub) (d : S.Tweak × Tag) (tag : Tag) (stealth : S.Pub) : Bool :=
  d.2 == tag && decide (S.tweakPub P d.1 = stealth)

/-- The game's scan oracle, for receivers with viewing keys `sk0`, `sk1` and spending keys `P0`,
`P1`: the receiver decapsulates the ciphertext, queries the derivation oracle at the secret, and
accepts if `scanCheck` holds. With `cStar = some c` (after the challenge `c`), a query on `c` is
refused: it is answered `false` under either receiver. Coins and derivation queries pass through.
The core model's decapsulation never rejects. -/
def scanImpl (sk0 sk1 : s.kem.SK) (P0 P1 : S.Pub) (cStar : Option s.kem.CT) :
    QueryImpl (ASpec s S Tag) (OracleComp (unifSpec + deriveSpec s S Tag)) :=
  QueryImpl.add (fun t => (query (spec := unifSpec + deriveSpec s S Tag) t :
      OracleComp (unifSpec + deriveSpec s S Tag) _))
    fun q => if cStar = some q.2.1 then pure false else
      (fun d => scanCheck S Tag (if q.1 then P1 else P0) d q.2.2.1 q.2.2.2) <$>
        (query (spec := unifSpec + deriveSpec s S Tag)
          (.inr (s.kem.decaps (if q.1 then sk1 else sk0) q.2.1)) :
            OracleComp (unifSpec + deriveSpec s S Tag) (S.Tweak × Tag))

variable [SampleableType S.Priv]

/-- Receiver unlinkability for one payment with a scan oracle: `unlinkGame`, the adversary's
scan queries answered by both receivers' keys, and those on the challenge ciphertext refused
after the challenge. -/
noncomputable def scanGame (A : ScanAdversary s S Tag) :
    OracleComp (unifSpec + deriveSpec s S Tag) Bool := do
  let kp₀ ← liftM s.kem.toScheme.keygen
  let kp₁ ← liftM s.kem.toScheme.keygen
  let sp₀ ← liftM ($ᵗ S.Priv)
  let sp₁ ← liftM ($ᵗ S.Priv)
  let st ← simulateQ (scanImpl s S Tag kp₀.2 kp₁.2 (S.pub sp₀) (S.pub sp₁) none)
    (A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁))
  let b ← liftM ($ᵗ Bool)
  let e ← liftM (s.kem.toScheme.encaps (if b then kp₁.1 else kp₀.1))
  let d ← (query (spec := unifSpec + deriveSpec s S Tag) (.inr e.2) : OracleComp _ (S.Tweak × Tag))
  let b' ← simulateQ (scanImpl s S Tag kp₀.2 kp₁.2 (S.pub sp₀) (S.pub sp₁) (some e.1))
    (A.post st e.1 d.2 (S.tweakPub (S.pub (if b then sp₁ else sp₀)) d.1))
  return (b == b')

variable [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)]

/-- The unlinkability advantage with a scan oracle, the Boolean bias of the game under VCVio's
random-oracle runtime. -/
noncomputable def scanAdvantage (A : ScanAdversary s S Tag) : ℝ≥0∞ :=
  ((ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist (scanGame s S Tag A)).boolBias

/-! ## The game with the receiver fixed -/

/-- A program of the adversary's, its scans answered by `scanImpl` and its derivations lazily
sampled from `cache`. -/
noncomputable def runS {α : Type} (sk0 sk1 : s.kem.SK) (P0 P1 : S.Pub) (cStar : Option s.kem.CT)
    (oa : OracleComp (ASpec s S Tag) α) (cache : DCache s S Tag) :
    ProbComp (α × DCache s S Tag) :=
  (simulateQ (deriveSpec s S Tag).romImpl
    (simulateQ (scanImpl s S Tag sk0 sk1 P0 P1 cStar) oa)).run cache

/-- The adversary's first phase, for the receivers with key coins `kc0`, `kc1` and spending keys
`sp0`, `sp1`, from the empty cache. -/
noncomputable def preS (A : ScanAdversary s S Tag) (kc0 kc1 : s.kem.Coins) (sp0 sp1 : S.Priv) :
    ProbComp (A.State × DCache s S Tag) :=
  runS s S Tag (s.kem.keygen kc0).2 (s.kem.keygen kc1).2 (S.pub sp0) (S.pub sp1) none
    (A.pre ((s.kem.keygen kc0).1, S.pub sp0) ((s.kem.keygen kc1).1, S.pub sp1)) ∅

/-- The adversary's second phase on the challenge ciphertext `c`, view tag `tag` and stealth key
`P`, scans of `c` refused, from `cache`. -/
noncomputable def postS (A : ScanAdversary s S Tag) (kc0 kc1 : s.kem.Coins) (sp0 sp1 : S.Priv)
    (st : A.State) (c : s.kem.CT) (tag : Tag) (P : S.Pub) (cache : DCache s S Tag) :
    ProbComp Bool :=
  Prod.fst <$> runS s S Tag (s.kem.keygen kc0).2 (s.kem.keygen kc1).2 (S.pub sp0) (S.pub sp1)
    (some c) (A.post st c tag P) cache

/-- The game with receiver `b` paid: the derivations of the encapsulated secret give the tag and
the stealth key. -/
noncomputable def realS (A : ScanAdversary s S Tag) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ s.kem.Coins
  let kc1 ← $ᵗ s.kem.Coins
  let sp0 ← $ᵗ S.Priv
  let sp1 ← $ᵗ S.Priv
  let z ← preS s S Tag A kc0 kc1 sp0 sp1
  let ec ← $ᵗ s.kem.Coins
  let d ← ((deriveSpec s S Tag).randomOracle
    (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).1).run z.2
  postS s S Tag A kc0 kc1 sp0 sp1 z.1
    (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2 d.1.2
    (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2

/-- The game's run with the receiver fixed is `realS`. -/
theorem rom_realS (A : ScanAdversary s S Tag) (b : Bool) :
    (ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist ((do
      let kp₀ ← liftM s.kem.toScheme.keygen
      let kp₁ ← liftM s.kem.toScheme.keygen
      let sp₀ ← liftM ($ᵗ S.Priv)
      let sp₁ ← liftM ($ᵗ S.Priv)
      let st ← simulateQ (scanImpl s S Tag kp₀.2 kp₁.2 (S.pub sp₀) (S.pub sp₁) none)
        (A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁))
      return (kp₀, kp₁, sp₀, sp₁, st)) >>= fun a => do
        let e ← liftM (s.kem.toScheme.encaps (if b then a.2.1.1 else a.1.1))
        let d ← (query (spec := unifSpec + deriveSpec s S Tag) (.inr e.2) :
          OracleComp _ (S.Tweak × Tag))
        simulateQ (scanImpl s S Tag a.1.2 a.2.1.2 (S.pub a.2.2.1) (S.pub a.2.2.2.1) (some e.1))
          (A.post a.2.2.2.2 e.1 d.2 (S.tweakPub (S.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1)))
      = 𝒟[realS s S Tag A b] := by
  rw [ProbCompRuntime.rom_evalDist]
  congr 1
  simp only [realS, preS, postS, runS, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    OracleSpec.simulateQ_romImpl_liftM_run, map_bind, bind_map_left, bind_assoc, pure_bind,
    liftM_bind, liftM_pure, run_deriveQuery]
  rfl

/-- **The advantage is the distance between the two receivers' experiments.** -/
theorem scanAdvantage_eq (A : ScanAdversary s S Tag) :
    scanAdvantage s S Tag A = 𝒟[realS s S Tag A true].boolDist 𝒟[realS s S Tag A false] := by
  unfold scanAdvantage
  have hg : scanGame s S Tag A = (do
      let kp₀ ← liftM s.kem.toScheme.keygen
      let kp₁ ← liftM s.kem.toScheme.keygen
      let sp₀ ← liftM ($ᵗ S.Priv)
      let sp₁ ← liftM ($ᵗ S.Priv)
      let st ← simulateQ (scanImpl s S Tag kp₀.2 kp₁.2 (S.pub sp₀) (S.pub sp₁) none)
        (A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁))
      return (kp₀, kp₁, sp₀, sp₁, st)) >>= fun a =>
        (liftM ($ᵗ Bool) : OracleComp (unifSpec + deriveSpec s S Tag) Bool) >>= fun b =>
          (do
            let e ← liftM (s.kem.toScheme.encaps (if b then a.2.1.1 else a.1.1))
            let d ← (query (spec := unifSpec + deriveSpec s S Tag) (.inr e.2) :
              OracleComp _ (S.Tweak × Tag))
            simulateQ (scanImpl s S Tag a.1.2 a.2.1.2 (S.pub a.2.2.1) (S.pub a.2.2.2.1) (some e.1))
              (A.post a.2.2.2.2 e.1 d.2
                (S.tweakPub (S.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1)))
            >>= fun b' => pure (b == b') := by
    simp only [scanGame, bind_assoc, pure_bind]
  rw [hg, AnoROM.boolBias_coin, rom_realS, rom_realS]

/-! ## The reductions' handler for the adversary's oracles -/

/-- A reduction's handler for the adversary's oracles: coins pass through, derivations are lazily
sampled on the state, and a scan by receiver `i` decapsulates through `dec i`; the scan rejects
a `none`. As in `scanImpl`, a query on `cStar` is refused. -/
noncomputable def redImpl {ι : Type} {X : OracleSpec ι}
    (dec : Bool → s.kem.CT → OracleComp (unifSpec + X) (Option s.kem.SS)) (P0 P1 : S.Pub)
    (cStar : Option s.kem.CT) :
    QueryImpl (ASpec s S Tag) (StateT (DCache s S Tag) (OracleComp (unifSpec + X))) :=
  QueryImpl.add (fun t => StateT.mk fun c =>
      (liftM (((deriveSpec s S Tag).romImpl t).run c) : OracleComp (unifSpec + X) _))
    fun q => StateT.mk fun c => if cStar = some q.2.1 then pure (false, c) else
      dec q.1 q.2.1 >>= fun ko => match ko with
        | none => pure (false, c)
        | some k => (fun z => (scanCheck S Tag (if q.1 then P1 else P0) z.1 q.2.2.1 q.2.2.2, z.2)) <$>
            (liftM (((deriveSpec s S Tag).randomOracle k).run c) : OracleComp (unifSpec + X) _)

omit [SampleableType S.Priv] in
/-- **The handler runs as the game's scan oracle.** If the KEM game's oracles pass coins through
and answer each `dec i c` that is not refused with the decapsulation under receiver `i`'s key,
the reduction's run of a program is the game's. -/
theorem redImpl_run {ι : Type} {X : OracleSpec ι} (h : QueryImpl (unifSpec + X) ProbComp)
    (hlift : ∀ {β : Type} (p : ProbComp β),
      simulateQ h (liftM p : OracleComp (unifSpec + X) β) = p)
    (dec : Bool → s.kem.CT → OracleComp (unifSpec + X) (Option s.kem.SS))
    (sk0 sk1 : s.kem.SK) (P0 P1 : S.Pub) (cStar : Option s.kem.CT)
    (hdec : ∀ i c, cStar ≠ some c →
      simulateQ h (dec i c) = pure (some (s.kem.decaps (if i then sk1 else sk0) c)))
    {α : Type} (oa : OracleComp (ASpec s S Tag) α) (cache : DCache s S Tag) :
    simulateQ h ((simulateQ (redImpl s S Tag dec P0 P1 cStar) oa).run cache)
      = runS s S Tag sk0 sk1 P0 P1 cStar oa cache := by
  unfold runS
  rw [← QueryImpl.simulateQ_compose]
  refine simulateQ_StateT_compose _ _ _ (fun q c => ?_) oa cache
  rcases q with t | ⟨i, ct, tag, P⟩
  · change simulateQ h (liftM (((deriveSpec s S Tag).romImpl t).run c) :
        OracleComp (unifSpec + X) _) = (simulateQ (deriveSpec s S Tag).romImpl
          (query (spec := unifSpec + deriveSpec s S Tag) t :
            OracleComp (unifSpec + deriveSpec s S Tag) _)).run c
    rw [hlift]
    erw [simulateQ_spec_query]
  · by_cases hc : cStar = some ct
    · change simulateQ h (if cStar = some ct then pure (false, c) else _) =
        (simulateQ (deriveSpec s S Tag).romImpl
          (if cStar = some ct then pure false else _)).run c
      simp only [hc, ↓reduceIte, simulateQ_pure, StateT.run_pure]
    · change simulateQ h (if cStar = some ct then pure (false, c) else _) =
        (simulateQ (deriveSpec s S Tag).romImpl
          (if cStar = some ct then pure false else _)).run c
      simp only [hc, ↓reduceIte, simulateQ_bind, hdec i ct hc, pure_bind, simulateQ_map, hlift,
        StateT.run_map]
      erw [simulateQ_spec_query]
      rfl

/-! ## Hop 1: the challenge secret replaced by a uniform one (IND-CCA) -/

/-- `realS` with the challenge's derivations read at a uniform secret instead of the encapsulated
one. -/
noncomputable def randS (A : ScanAdversary s S Tag) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ s.kem.Coins
  let kc1 ← $ᵗ s.kem.Coins
  let sp0 ← $ᵗ S.Priv
  let sp1 ← $ᵗ S.Priv
  let z ← preS s S Tag A kc0 kc1 sp0 sp1
  let ec ← $ᵗ s.kem.Coins
  let u ← $ᵗ s.kem.SS
  let d ← ((deriveSpec s S Tag).randomOracle u).run z.2
  postS s S Tag A kc0 kc1 sp0 sp1 z.1
    (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2 d.1.2
    (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2

/-- The IND-CCA reduction's decapsulation for receiver `i`, its challenge key playing receiver
`b`: receiver `b`'s through its decapsulation oracle, the other's with `sko`, the key it
generated. -/
def decInd (b : Bool) (sko : s.kem.SK) (i : Bool) (c : s.kem.CT) :
    OracleComp (unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) (Option s.kem.SS) :=
  if i = b then (query (spec := unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) (.inr c) :
    OracleComp (unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) (Option s.kem.SS))
  else pure (some (s.kem.decaps sko c))

/-- The IND-CCA reduction for receiver `b`: its challenge key is receiver `b`'s, it generates the
other receiver's key and both spending keys, runs the adversary with the derivation oracle lazily
sampled and the scans answered by `redImpl` (receiver `b`'s through its decapsulation oracle),
and reads the challenge's derivations at its challenge key. After the challenge it refuses the
scans the game refuses, so it never asks its oracle for the challenge ciphertext. -/
noncomputable def redIndS (b : Bool) (A : ScanAdversary s S Tag) :
    s.kem.toScheme.IND_CCA_Adversary where
  State := A.State × DCache s S Tag × s.kem.SK × S.Priv × S.Priv
  preChallenge pk := do
    let kco ← (liftM ($ᵗ s.kem.Coins) : OracleComp (unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) _)
    let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) _)
    let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) _)
    let z ← (simulateQ (redImpl s S Tag (decInd s b (s.kem.keygen kco).2) (S.pub sp0) (S.pub sp1)
      none) (A.pre ((if b then (s.kem.keygen kco).1 else pk), S.pub sp0)
        ((if b then pk else (s.kem.keygen kco).1), S.pub sp1))).run ∅
    return (z.1, z.2, (s.kem.keygen kco).2, sp0, sp1)
  postChallenge st c k := do
    let d ← (liftM (((deriveSpec s S Tag).randomOracle k).run st.2.1) :
      OracleComp (unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) _)
    (simulateQ (redImpl s S Tag (decInd s b st.2.2.1) (S.pub st.2.2.2.1) (S.pub st.2.2.2.2)
      (some c)) (A.post st.1 c d.1.2
        (S.tweakPub (S.pub (if b then st.2.2.2.2 else st.2.2.2.1)) d.1.1))).run' d.2

omit [SampleableType S.Priv] in
/-- Before the challenge, the reduction's handler under the IND-CCA game's oracle runs as the
game's scan oracle, with receiver `b`'s key the challenge key. -/
theorem ind_pre_run (b : Bool) (sk sko : s.kem.SK) (P0 P1 : S.Pub) {α : Type}
    (oa : OracleComp (ASpec s S Tag) α) (cache : DCache s S Tag) :
    simulateQ (s.kem.toScheme.IND_CCA_preChallengeImpl sk)
        ((simulateQ (redImpl s S Tag (decInd s b sko) P0 P1 none) oa).run cache)
      = runS s S Tag (if b then sko else sk) (if b then sk else sko) P0 P1 none oa cache := by
  refine redImpl_run s S Tag _ (fun p => simulateQ_pre_liftM _ _ p) _ _ _ _ _ _
    (fun i c _ => ?_) oa cache
  unfold decInd
  by_cases hi : i = b
  · subst hi
    simp only [↓reduceIte]
    erw [simulateQ_spec_query]
    cases i <;> rfl
  · simp only [hi, ↓reduceIte]
    cases i <;> cases b <;> first | exact absurd rfl hi | rfl

omit [SampleableType S.Priv] in
/-- After the challenge `cStar`, the same with the post-challenge oracle. -/
theorem ind_post_run (b : Bool) (sk sko : s.kem.SK) (P0 P1 : S.Pub) (cStar : s.kem.CT)
    {α : Type} (oa : OracleComp (ASpec s S Tag) α) (cache : DCache s S Tag) :
    simulateQ (s.kem.toScheme.IND_CCA_postChallengeImpl sk cStar)
        ((simulateQ (redImpl s S Tag (decInd s b sko) P0 P1 (some cStar)) oa).run cache)
      = runS s S Tag (if b then sko else sk) (if b then sk else sko) P0 P1 (some cStar) oa
          cache := by
  refine redImpl_run s S Tag _ (fun p => simulateQ_post_liftM _ _ _ p) _ _ _ _ _ _
    (fun i c hc => ?_) oa cache
  have hc' : c ≠ cStar := fun h => hc (h ▸ rfl)
  unfold decInd
  by_cases hi : i = b
  · subst hi
    simp only [↓reduceIte]
    erw [simulateQ_spec_query]
    change (if c = cStar then pure none else s.kem.toScheme.decaps sk c) = _
    rw [ite_eq_right_iff.2 fun h => absurd h hc']
    cases i <;> rfl
  · simp only [hi, ↓reduceIte]
    cases i <;> cases b <;> first | exact absurd rfl hi | rfl

/-- The reduction's first phase under the IND-CCA game's oracle. -/
theorem redIndS_pre (b : Bool) (A : ScanAdversary s S Tag)
    (sk : s.kem.SK) (pk : s.kem.PK) :
    simulateQ (s.kem.toScheme.IND_CCA_preChallengeImpl sk) ((redIndS s S Tag b A).preChallenge pk)
      = (do
        let kco ← $ᵗ s.kem.Coins
        let sp0 ← $ᵗ S.Priv
        let sp1 ← $ᵗ S.Priv
        let z ← runS s S Tag (if b then (s.kem.keygen kco).2 else sk)
          (if b then sk else (s.kem.keygen kco).2) (S.pub sp0) (S.pub sp1) none
          (A.pre ((if b then (s.kem.keygen kco).1 else pk), S.pub sp0)
            ((if b then pk else (s.kem.keygen kco).1), S.pub sp1)) ∅
        pure ((z.1, z.2, (s.kem.keygen kco).2, sp0, sp1) : (redIndS s S Tag b A).State)) := by
  erw [simulateQ_bind, simulateQ_pre_liftM]
  refine bind_congr fun kco => ?_
  erw [simulateQ_bind, simulateQ_pre_liftM]
  refine bind_congr fun sp0 => ?_
  erw [simulateQ_bind, simulateQ_pre_liftM]
  refine bind_congr fun sp1 => ?_
  erw [simulateQ_bind, ind_pre_run]
  refine bind_congr fun z => ?_
  erw [simulateQ_pure]

/-- The reduction's second phase under the IND-CCA game's oracle. -/
theorem redIndS_post (b : Bool) (A : ScanAdversary s S Tag) (sk : s.kem.SK)
    (st : (redIndS s S Tag b A).State) (c : s.kem.CT) (k : s.kem.SS) :
    simulateQ (s.kem.toScheme.IND_CCA_postChallengeImpl sk c)
        ((redIndS s S Tag b A).postChallenge st c k)
      = (do
        let d ← ((deriveSpec s S Tag).randomOracle k).run st.2.1
        Prod.fst <$> runS s S Tag (if b then st.2.2.1 else sk) (if b then sk else st.2.2.1)
          (S.pub st.2.2.2.1) (S.pub st.2.2.2.2) (some c)
          (A.post st.1 c d.1.2 (S.tweakPub (S.pub (if b then st.2.2.2.2 else st.2.2.2.1)) d.1.1))
          d.2) := by
  erw [simulateQ_bind, simulateQ_post_liftM]
  refine bind_congr fun d => ?_
  rw [StateT.run'_eq]
  erw [simulateQ_map, ind_post_run]

/-- The reduction's IND-CCA experiment with the real key. -/
theorem indccaExp_redIndS_true (A : ScanAdversary s S Tag) (b : Bool) :
    indccaExp s.kem.toScheme (redIndS s S Tag b A) true = (do
      let kc ← $ᵗ s.kem.Coins
      let kco ← $ᵗ s.kem.Coins
      let sp0 ← $ᵗ S.Priv
      let sp1 ← $ᵗ S.Priv
      let z ← runS s S Tag (if b then (s.kem.keygen kco).2 else (s.kem.keygen kc).2)
        (if b then (s.kem.keygen kc).2 else (s.kem.keygen kco).2) (S.pub sp0) (S.pub sp1) none
        (A.pre ((if b then (s.kem.keygen kco).1 else (s.kem.keygen kc).1), S.pub sp0)
          ((if b then (s.kem.keygen kc).1 else (s.kem.keygen kco).1), S.pub sp1)) ∅
      let ec ← $ᵗ s.kem.Coins
      let _ ← $ᵗ s.kem.SS
      let d ← ((deriveSpec s S Tag).randomOracle (s.kem.encaps (s.kem.keygen kc).1 ec).1).run z.2
      Prod.fst <$> runS s S Tag (if b then (s.kem.keygen kco).2 else (s.kem.keygen kc).2)
        (if b then (s.kem.keygen kc).2 else (s.kem.keygen kco).2) (S.pub sp0) (S.pub sp1)
        (some (s.kem.encaps (s.kem.keygen kc).1 ec).2)
        (A.post z.1 (s.kem.encaps (s.kem.keygen kc).1 ec).2 d.1.2
          (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1)) d.2) := by
  unfold indccaExp
  simp only [↓reduceIte]
  simp only [redIndS_pre, redIndS_post, bind_assoc, pure_bind]
  rfl

/-- The reduction's IND-CCA experiment with a uniform key. -/
theorem indccaExp_redIndS_false (A : ScanAdversary s S Tag) (b : Bool) :
    indccaExp s.kem.toScheme (redIndS s S Tag b A) false = (do
      let kc ← $ᵗ s.kem.Coins
      let kco ← $ᵗ s.kem.Coins
      let sp0 ← $ᵗ S.Priv
      let sp1 ← $ᵗ S.Priv
      let z ← runS s S Tag (if b then (s.kem.keygen kco).2 else (s.kem.keygen kc).2)
        (if b then (s.kem.keygen kc).2 else (s.kem.keygen kco).2) (S.pub sp0) (S.pub sp1) none
        (A.pre ((if b then (s.kem.keygen kco).1 else (s.kem.keygen kc).1), S.pub sp0)
          ((if b then (s.kem.keygen kc).1 else (s.kem.keygen kco).1), S.pub sp1)) ∅
      let ec ← $ᵗ s.kem.Coins
      let u ← $ᵗ s.kem.SS
      let d ← ((deriveSpec s S Tag).randomOracle u).run z.2
      Prod.fst <$> runS s S Tag (if b then (s.kem.keygen kco).2 else (s.kem.keygen kc).2)
        (if b then (s.kem.keygen kc).2 else (s.kem.keygen kco).2) (S.pub sp0) (S.pub sp1)
        (some (s.kem.encaps (s.kem.keygen kc).1 ec).2)
        (A.post z.1 (s.kem.encaps (s.kem.keygen kc).1 ec).2 d.1.2
          (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1)) d.2) := by
  unfold indccaExp
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [redIndS_pre, redIndS_post, bind_assoc, pure_bind]
  rfl

/-- With the real key, the reduction's IND-CCA experiment is `realS`. -/
theorem ind_realS (A : ScanAdversary s S Tag) (b : Bool) :
    𝒟[indccaExp s.kem.toScheme (redIndS s S Tag b A) true] = 𝒟[realS s S Tag A b] := by
  rw [indccaExp_redIndS_true]
  unfold realS preS postS
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun sp0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun sp1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
    exact OracleComp.evalDist_bind_const _ _
  · simp only [↓reduceIte]
    refine (evalDist_bind_bind_swap_of_uniform (γ := Bool) _ _ _).trans ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun sp0 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun sp1 _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
    exact OracleComp.evalDist_bind_const _ _

/-- With a uniform key, the reduction's IND-CCA experiment is `randS`. -/
theorem ind_randS (A : ScanAdversary s S Tag) (b : Bool) :
    𝒟[indccaExp s.kem.toScheme (redIndS s S Tag b A) false] = 𝒟[randS s S Tag A b] := by
  rw [indccaExp_redIndS_false]
  unfold randS preS postS
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    exact evalDist_bind_bind_swap_of_uniform (γ := Bool) _ _ _

/-- **Hop 1**, for each receiver: the distance is the reduction's IND-CCA advantage. -/
theorem hop_indS (A : ScanAdversary s S Tag) (b : Bool) :
    𝒟[realS s S Tag A b].boolDist 𝒟[randS s S Tag A b]
      = s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redIndS s S Tag b A) := by
  rw [indcca_advantage_eq, ind_realS, ind_randS]

/-! ## Hop 2: the uniform secret's derivations replaced by fresh ones (hidden seed) -/

/-- `randS` with the challenge's derivations fresh, independent of the oracle. -/
noncomputable def idealS (A : ScanAdversary s S Tag) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ s.kem.Coins
  let kc1 ← $ᵗ s.kem.Coins
  let sp0 ← $ᵗ S.Priv
  let sp1 ← $ᵗ S.Priv
  let z ← preS s S Tag A kc0 kc1 sp0 sp1
  let ec ← $ᵗ s.kem.Coins
  let d ← $ᵗ (S.Tweak × Tag)
  postS s S Tag A kc0 kc1 sp0 sp1 z.1
    (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2 d.2
    (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1) z.2

/-- `randS` and `idealS` as one program in the derivation world: the adversary's derivation
queries and the scans' go to the public oracle, and the challenge's derivations are the one
derivation query. -/
noncomputable def hsS (A : ScanAdversary s S Tag) (b : Bool) :
    OracleComp (uSpec s S Tag) Bool := do
  let kc0 ← (liftM ($ᵗ s.kem.Coins) : OracleComp (uSpec s S Tag) _)
  let kc1 ← (liftM ($ᵗ s.kem.Coins) : OracleComp (uSpec s S Tag) _)
  let sp0 ← (liftM ($ᵗ S.Priv) : OracleComp (uSpec s S Tag) _)
  let sp1 ← (liftM ($ᵗ S.Priv) : OracleComp (uSpec s S Tag) _)
  let st ← liftU s S Tag (simulateQ (scanImpl s S Tag (s.kem.keygen kc0).2 (s.kem.keygen kc1).2
    (S.pub sp0) (S.pub sp1) none)
      (A.pre ((s.kem.keygen kc0).1, S.pub sp0) ((s.kem.keygen kc1).1, S.pub sp1)))
  let ec ← (liftM ($ᵗ s.kem.Coins) : OracleComp (uSpec s S Tag) _)
  let d ← (query (spec := uSpec s S Tag) (.inr ()) : OracleComp (uSpec s S Tag) (S.Tweak × Tag))
  liftU s S Tag (simulateQ (scanImpl s S Tag (s.kem.keygen kc0).2 (s.kem.keygen kc1).2
    (S.pub sp0) (S.pub sp1)
      (some (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2))
    (A.post st (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2 d.2
      (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1)))

/-- `randS` with the uniform secret fixed to `u`. -/
noncomputable def randSU (A : ScanAdversary s S Tag) (b : Bool) (u : s.kem.SS) :
    ProbComp Bool := do
  let kc0 ← $ᵗ s.kem.Coins
  let kc1 ← $ᵗ s.kem.Coins
  let sp0 ← $ᵗ S.Priv
  let sp1 ← $ᵗ S.Priv
  let z ← preS s S Tag A kc0 kc1 sp0 sp1
  let ec ← $ᵗ s.kem.Coins
  let d ← ((deriveSpec s S Tag).randomOracle u).run z.2
  postS s S Tag A kc0 kc1 sp0 sp1 z.1
    (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2 d.1.2
    (S.tweakPub (S.pub (if b then sp1 else sp0)) d.1.1) d.2

/-- In the real game with seed `u`, the program is `randSU u`. -/
theorem hs_realS (A : ScanAdversary s S Tag) (b : Bool) (u : s.kem.SS) :
    (fun z => z.1) <$> (simulateQ ((seedU s S Tag).realImpl u) (hsS s S Tag A b)).run ∅
      = randSU s S Tag A b u := by
  simp only [hsS, randSU, simulateQ_bind, StateT.run_bind, real_liftM_U, real_liftU, real_derive,
    map_bind, bind_map_left, preS, postS, runS]
  rfl

/-- In the ideal game, the program is `idealS`. -/
theorem hs_idealS (A : ScanAdversary s S Tag) (b : Bool) :
    (fun z => z.1) <$> (simulateQ (SecretEncoding.idealImpl (deriveSpec s S Tag) Unit
      (S.Tweak × Tag)) (hsS s S Tag A b)).run (∅, ∅) = idealS s S Tag A b := by
  simp only [hsS, idealS, simulateQ_bind, StateT.run_bind,
    SecretEncoding.run_simulateQ_idealImpl_liftM, ideal_liftU, ideal_derive, map_bind,
    bind_map_left, preS, postS, runS, Functor.map_map]

omit [SampleableType S.Priv] [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
/-- The scan oracle passes the adversary's derivation queries through and makes one derivation
query per scan: a program making at most `q` derivation queries and `qs` scan queries makes at
most `q + qs` derivation queries under it. -/
theorem scanImpl_bound (sk0 sk1 : s.kem.SK) (P0 P1 : S.Pub) (cStar : Option s.kem.CT) {α : Type}
    (oa : OracleComp (ASpec s S Tag) α) (q qs : ℕ)
    (hq : IsQueryBoundP oa (fun t => isDeriveQ t = true) q)
    (hs : IsQueryBoundP oa (fun t => isScanQ t = true) qs) :
    IsQueryBoundP (simulateQ (scanImpl s S Tag sk0 sk1 P0 P1 cStar) oa)
      (fun t => isDerive t = true) (q + qs) := by
  have h := (hq.or hs).simulateQ_of_step_le (cost := 1)
    (impl := scanImpl s S Tag sk0 sk1 P0 P1 cStar) (q := fun t => isDerive t = true) ?_ ?_
  · simpa using h
  · rintro ((n | k) | ⟨i, c, tag, P⟩) hp
    · simp [isDeriveQ, isScanQ] at hp
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
    · change IsQueryBoundP (if cStar = some c then pure false else _) _ 1
      by_cases hc : cStar = some c
      · simp only [hc, ↓reduceIte]
        exact isQueryBoundP_pure _ _ _
      · simp only [hc, ↓reduceIte]
        rw [isQueryBoundP_map_iff]
        exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rintro ((n | k) | q) hp
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => by simp [isDerive] at h
    · simp [isDeriveQ] at hp
    · simp [isScanQ] at hp

omit [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
/-- If the adversary's phases make at most `q₁` and `q₂` derivation queries and `qs₁` and `qs₂`
scan queries, the program asks the public oracle at most `q₁ + q₂ + qs₁ + qs₂` times; the
challenge's derivation query is not charged. -/
theorem hsS_bound (A : ScanAdversary s S Tag) (b : Bool) (q₁ q₂ qs₁ qs₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDeriveQ t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDeriveQ t = true) q₂)
    (hspre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isScanQ t = true) qs₁)
    (hspost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isScanQ t = true) qs₂) :
    IsQueryBoundP (hsS s S Tag A b) (fun t => XWingROM.pubQ t = true) (q₁ + q₂ + qs₁ + qs₂) := by
  have hl : ∀ {β : Type} (m : ProbComp β), IsQueryBoundP
      (liftM m : OracleComp (uSpec s S Tag) β) (fun t => XWingROM.pubQ t = true) 0 :=
    fun m => isQueryBoundP_liftM_withDerivations (fun n => by simp [XWingROM.pubQ]) m
  refine (isQueryBoundP_bind (hl _) fun kc0 _ => isQueryBoundP_bind (hl _) fun kc1 _ =>
    isQueryBoundP_bind (hl _) fun sp0 _ => isQueryBoundP_bind (hl _) fun sp1 _ =>
    isQueryBoundP_bind (liftU_bound s S Tag _ _
      (scanImpl_bound s S Tag _ _ _ _ _ _ q₁ qs₁ (hpre _ _) (hspre _ _))) fun st _ =>
    isQueryBoundP_bind (hl _) fun ec _ =>
    isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 fun h => by simp [XWingROM.pubQ] at h)
      fun d _ => liftU_bound s S Tag _ _
        (scanImpl_bound s S Tag _ _ _ _ _ _ q₂ qs₂ (hpost _ _ _ _) (hspost _ _ _ _))).mono
    (by omega)

/-- An event of `randS` is at most the same event of `idealS` plus
`(q₁ + q₂ + qs₁ + qs₂) / |SS|`, by VCVio's hidden-seed lemma. -/
theorem hit_leS [Fintype s.kem.SS] (A : ScanAdversary s S Tag) (b : Bool) (q₁ q₂ qs₁ qs₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDeriveQ t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDeriveQ t = true) q₂)
    (hspre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isScanQ t = true) qs₁)
    (hspost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isScanQ t = true) qs₂)
    (P : Bool → Prop) :
    Pr{let x ← randS s S Tag A b}[P x]
      ≤ Pr{let x ← idealS s S Tag A b}[P x]
        + (q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹ := by
  have hε : ∀ t : s.kem.SS,
      Pr{let u ← $ᵗ s.kem.SS}[t ∈ Set.range ((seedU s S Tag).enc u)]
        ≤ (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹ := by
    intro t
    refine le_of_eq_of_le (prEvent_congr _ _ (fun u => u ∈ [t]) fun u => ?_)
      ((SampleableType.prEvent_uniformSample_mem_le [t]).trans_eq (by simp))
    constructor
    · rintro ⟨_, hp⟩
      exact List.mem_singleton.2 hp
    · intro hu
      exact ⟨(), (List.mem_singleton.1 hu)⟩
  have hseed := (seedU s S Tag).prEvent_realImpl_le_add_mul hε
    (p := fun t => XWingROM.pubQ t = true) (fun _ _ => rfl)
    (hsS_bound s S Tag A b q₁ q₂ qs₁ qs₂ hpre hpost hspre hspost) (fun _ z => P z.1)
  have hreal : Pr{let x ← randS s S Tag A b}[P x]
      = Pr{let u ← $ᵗ s.kem.SS; let z ← (simulateQ ((seedU s S Tag).realImpl u)
          (hsS s S Tag A b)).run ∅}[P z.1] := by
    have key : ∀ u, (fun z => P z.1) <$> (simulateQ ((seedU s S Tag).realImpl u)
        (hsS s S Tag A b)).run ∅ = P <$> randSU s S Tag A b u := fun u => by
      rw [← hs_realS, Functor.map_map]
    simp only [key]
    unfold randS randSU
    simp only [map_bind]
    symm
    exact (prEvent_bind_congr_of_support _ _ _ fun kc0 _ =>
      (prEvent_bind_congr_of_support _ _ _ fun kc1 _ =>
        (prEvent_bind_congr_of_support _ _ _ fun sp0 _ =>
          (prEvent_bind_congr_of_support _ _ _ fun sp1 _ =>
            (prEvent_bind_congr_of_support _ _ _ fun z _ =>
              prEvent_bind_bind_swap_of_uniform _ _ _).trans
            (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
          (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
        (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
      (prEvent_bind_bind_swap_of_uniform _ _ _)).trans
      (prEvent_bind_bind_swap_of_uniform _ _ _) |>.symm
  have hideal : Pr{let u ← $ᵗ s.kem.SS; let z ← (simulateQ (SecretEncoding.idealImpl
      (deriveSpec s S Tag) Unit (S.Tweak × Tag)) (hsS s S Tag A b)).run (∅, ∅)}[P z.1]
        = Pr{let x ← idealS s S Tag A b}[P x] := by
    rw [OracleComp.prEvent_bind_const, ← hs_idealS, Functor.map_map]
  rw [hreal, ← hideal]
  exact hseed

/-- **Hop 2.** Replacing the challenge's derivations at the uniform secret by fresh ones moves the
experiment by at most `(q₁ + q₂ + qs₁ + qs₂) / |SS|`: each scan query is one derivation query,
which could hit the uniform secret. -/
theorem hop_hitS [Fintype s.kem.SS] (A : ScanAdversary s S Tag) (b : Bool) (q₁ q₂ qs₁ qs₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDeriveQ t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDeriveQ t = true) q₂)
    (hspre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isScanQ t = true) qs₁)
    (hspost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isScanQ t = true) qs₂) :
    𝒟[randS s S Tag A b].boolDist 𝒟[idealS s S Tag A b]
      ≤ (q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹ :=
  boolDist_le_of_le _ _ _ (hit_leS s S Tag A b q₁ q₂ qs₁ qs₂ hpre hpost hspre hspost)

/-! ## Hop 3: the stealth key made independent of the receiver -/

/-- `idealS` with the stealth key built from receiver 0's spending key, whichever receiver is
paid: only the ciphertext depends on `b`. -/
noncomputable def anoTS (A : ScanAdversary s S Tag) (b : Bool) : ProbComp Bool := do
  let kc0 ← $ᵗ s.kem.Coins
  let kc1 ← $ᵗ s.kem.Coins
  let sp0 ← $ᵗ S.Priv
  let sp1 ← $ᵗ S.Priv
  let z ← preS s S Tag A kc0 kc1 sp0 sp1
  let ec ← $ᵗ s.kem.Coins
  let d ← $ᵗ (S.Tweak × Tag)
  postS s S Tag A kc0 kc1 sp0 sp1 z.1
    (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2 d.2
    (S.tweakPub (S.pub sp0) d.1) z.2

/-- **Hop 3.** Under `TweakHides`, the two experiments have one distribution. -/
theorem hop_tweakS (hT : TweakHides S Tag) (A : ScanAdversary s S Tag) (b : Bool) :
    𝒟[idealS s S Tag A b] = 𝒟[anoTS s S Tag A b] := by
  unfold idealS anoTS
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
  have h := ((hT (S.pub (if b then sp1 else sp0)) (S.pub sp0)).bind_left fun x =>
    postS s S Tag A kc0 kc1 sp0 sp1 z.1
      (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2 x.1 x.2
        z.2).evalDist_eq
  simpa only [bind_map_left] using h

/-! ## Hop 4: the receiver's ciphertext (ANO-CCA) -/

/-- The ANO-CCA reduction's decapsulation for receiver `i`: its decapsulation oracle under key
`i`. -/
def decAno (i : Bool) (c : s.kem.CT) :
    OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) (Option s.kem.SS) :=
  (query (spec := unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) (.inr (i, c)) :
    OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) (Option s.kem.SS))

/-- The ANO-CCA reduction: it draws both spending keys, runs the adversary on its two challenge
keys with the derivation oracle lazily sampled and every scan answered through its decapsulation
oracle under the scanning receiver's key, and answers the challenge ciphertext with a fresh tag
and receiver 0's spending key under a fresh tweak. It ignores the encapsulated key. After the
challenge it refuses the scans the game refuses. -/
noncomputable def redAnoS (A : ScanAdversary s S Tag) : s.kem.toScheme.ANO_CCA_Adversary where
  State := A.State × DCache s S Tag × S.Priv × S.Priv
  preChallenge pk0 pk1 := do
    let sp0 ← (liftM ($ᵗ S.Priv) :
      OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) _)
    let sp1 ← (liftM ($ᵗ S.Priv) :
      OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) _)
    let z ← (simulateQ (redImpl s S Tag (decAno s) (S.pub sp0) (S.pub sp1) none)
      (A.pre (pk0, S.pub sp0) (pk1, S.pub sp1))).run ∅
    return (z.1, z.2, sp0, sp1)
  postChallenge st c _ := do
    let d ← (liftM ($ᵗ (S.Tweak × Tag)) :
      OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) _)
    (simulateQ (redImpl s S Tag (decAno s) (S.pub st.2.2.1) (S.pub st.2.2.2) (some c))
      (A.post st.1 c d.2 (S.tweakPub (S.pub st.2.2.1) d.1))).run' st.2.1

omit [SampleableType S.Priv] in
/-- Before the challenge, the reduction's handler under the ANO-CCA game's oracle runs as the
game's scan oracle. -/
theorem ano_pre_run (sk0 sk1 : s.kem.SK) (P0 P1 : S.Pub) {α : Type}
    (oa : OracleComp (ASpec s S Tag) α) (cache : DCache s S Tag) :
    simulateQ (s.kem.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((simulateQ (redImpl s S Tag (decAno s) P0 P1 none) oa).run cache)
      = runS s S Tag sk0 sk1 P0 P1 none oa cache := by
  refine redImpl_run s S Tag _ (fun p => simulateQ_anoPre_liftM s _ _ p) _ _ _ _ _ _
    (fun i c _ => ?_) oa cache
  unfold decAno
  erw [simulateQ_spec_query]
  cases i <;> rfl

omit [SampleableType S.Priv] in
/-- After the challenge `cStar`, the same with the post-challenge oracle. -/
theorem ano_post_run (sk0 sk1 : s.kem.SK) (P0 P1 : S.Pub) (cStar : s.kem.CT) {α : Type}
    (oa : OracleComp (ASpec s S Tag) α) (cache : DCache s S Tag) :
    simulateQ (s.kem.toScheme.ANO_CCA_postChallengeImpl sk0 sk1 cStar)
        ((simulateQ (redImpl s S Tag (decAno s) P0 P1 (some cStar)) oa).run cache)
      = runS s S Tag sk0 sk1 P0 P1 (some cStar) oa cache := by
  refine redImpl_run s S Tag _ (fun p => simulateQ_anoPost_liftM s _ _ _ p) _ _ _ _ _ _
    (fun i c hc => ?_) oa cache
  have hc' : c ≠ cStar := fun h => hc (h ▸ rfl)
  unfold decAno
  erw [simulateQ_spec_query]
  change (if c = cStar then pure none else
    if i then s.kem.toScheme.decaps sk1 c else s.kem.toScheme.decaps sk0 c) = _
  simp only [hc', ↓reduceIte]
  cases i <;> rfl

/-- The reduction's first phase under the ANO-CCA game's oracle. -/
theorem redAnoS_pre (A : ScanAdversary s S Tag) (sk0 sk1 : s.kem.SK)
    (pk0 pk1 : s.kem.PK) :
    simulateQ (s.kem.toScheme.ANO_CCA_preChallengeImpl sk0 sk1)
        ((redAnoS s S Tag A).preChallenge pk0 pk1)
      = (do
        let sp0 ← $ᵗ S.Priv
        let sp1 ← $ᵗ S.Priv
        let z ← runS s S Tag sk0 sk1 (S.pub sp0) (S.pub sp1) none
          (A.pre (pk0, S.pub sp0) (pk1, S.pub sp1)) ∅
        pure ((z.1, z.2, sp0, sp1) : (redAnoS s S Tag A).State)) := by
  erw [simulateQ_bind, simulateQ_anoPre_liftM]
  refine bind_congr fun sp0 => ?_
  erw [simulateQ_bind, simulateQ_anoPre_liftM]
  refine bind_congr fun sp1 => ?_
  erw [simulateQ_bind, ano_pre_run]
  refine bind_congr fun z => ?_
  erw [simulateQ_pure]

/-- The reduction's second phase under the ANO-CCA game's oracle. -/
theorem redAnoS_post (A : ScanAdversary s S Tag) (sk0 sk1 : s.kem.SK)
    (st : (redAnoS s S Tag A).State) (c : s.kem.CT) (k : s.kem.SS) :
    simulateQ (s.kem.toScheme.ANO_CCA_postChallengeImpl sk0 sk1 c)
        ((redAnoS s S Tag A).postChallenge st c k)
      = (do
        let d ← $ᵗ (S.Tweak × Tag)
        Prod.fst <$> runS s S Tag sk0 sk1 (S.pub st.2.2.1) (S.pub st.2.2.2) (some c)
          (A.post st.1 c d.2 (S.tweakPub (S.pub st.2.2.1) d.1)) st.2.1) := by
  erw [simulateQ_bind, simulateQ_anoPost_liftM]
  refine bind_congr fun d => ?_
  rw [StateT.run'_eq]
  erw [simulateQ_map, ano_post_run]

/-- The reduction's fixed-bit ANO-CCA experiment with the real key. -/
theorem anoExp_redAnoS (A : ScanAdversary s S Tag) (b : Bool) :
    anoExp s.kem.toScheme (redAnoS s S Tag A) true b = (do
      let kc0 ← $ᵗ s.kem.Coins
      let kc1 ← $ᵗ s.kem.Coins
      let sp0 ← $ᵗ S.Priv
      let sp1 ← $ᵗ S.Priv
      let z ← runS s S Tag (s.kem.keygen kc0).2 (s.kem.keygen kc1).2 (S.pub sp0) (S.pub sp1) none
        (A.pre ((s.kem.keygen kc0).1, S.pub sp0) ((s.kem.keygen kc1).1, S.pub sp1)) ∅
      let ec ← $ᵗ s.kem.Coins
      let _ ← $ᵗ s.kem.SS
      let d ← $ᵗ (S.Tweak × Tag)
      Prod.fst <$> runS s S Tag (s.kem.keygen kc0).2 (s.kem.keygen kc1).2 (S.pub sp0) (S.pub sp1)
        (some (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2)
        (A.post z.1 (s.kem.encaps (if b then (s.kem.keygen kc1).1 else (s.kem.keygen kc0).1) ec).2
          d.2 (S.tweakPub (S.pub sp0) d.1)) z.2) := by
  unfold anoExp
  simp only [↓reduceIte]
  simp only [redAnoS_pre, redAnoS_post, bind_assoc, pure_bind]
  rfl

/-- The reduction's fixed-bit ANO-CCA experiment is `anoTS`. -/
theorem ano_eqS (A : ScanAdversary s S Tag) (b : Bool) :
    𝒟[anoExp s.kem.toScheme (redAnoS s S Tag A) true b] = 𝒟[anoTS s S Tag A b] := by
  rw [anoExp_redAnoS]
  unfold anoTS preS postS
  refine evalDist_bind_congr_of_support _ _ _ fun kc0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp0 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp1 _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun ec _ => ?_
  exact OracleComp.evalDist_bind_const _ _

/-- **Hop 4.** The distance is the reduction's ANO-CCA advantage. -/
theorem hop_anoS (A : ScanAdversary s S Tag) :
    𝒟[anoTS s S Tag A true].boolDist 𝒟[anoTS s S Tag A false]
      = s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAnoS s S Tag A) := by
  rw [ano_advantage_eq, ano_eqS, ano_eqS]

/-! ## The theorem -/

/-- **Receiver unlinkability, one payment, with a scan oracle.** For a suite in the standard
model, an adversary whose two phases make at most `q₁` and `q₂` derivation queries and at most
`qs₁` and `qs₂` scan queries, and a spend scheme whose tweak hides the spending key,

    scanAdvantage A ≤ Adv^{IND-CCA}(redIndS true A) + Adv^{IND-CCA}(redIndS false A)
                      + 2 (q₁ + q₂ + qs₁ + qs₂) / |SS| + Adv^{ANO-CCA}(redAnoS A).

The reductions answer the scans through their decapsulation oracles or with the key they
generated, and make no decapsulation query on their challenge ciphertext. -/
theorem scan_unlinkability [Fintype s.kem.SS] (hT : TweakHides S Tag) (A : ScanAdversary s S Tag)
    (q₁ q₂ qs₁ qs₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDeriveQ t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDeriveQ t = true) q₂)
    (hspre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isScanQ t = true) qs₁)
    (hspost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isScanQ t = true) qs₂) :
    scanAdvantage s S Tag A
      ≤ s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redIndS s S Tag true A)
        + s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redIndS s S Tag false A)
        + 2 * ((q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
        + s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAnoS s S Tag A) := by
  rw [scanAdvantage_eq]
  have h3 : 𝒟[idealS s S Tag A true].boolDist 𝒟[idealS s S Tag A false]
      = s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAnoS s S Tag A) := by
    rw [hop_tweakS s S Tag hT A true, hop_tweakS s S Tag hT A false, hop_anoS]
  set eT := 𝒟[realS s S Tag A true]
  set eF := 𝒟[realS s S Tag A false]
  set rT := 𝒟[randS s S Tag A true]
  set rF := 𝒟[randS s S Tag A false]
  set iT := 𝒟[idealS s S Tag A true]
  set iF := 𝒟[idealS s S Tag A false]
  set δ := ((q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
  have h1 : eT.boolDist rT = _ := hop_indS s S Tag A true
  have h2 : rT.boolDist iT ≤ δ := hop_hitS s S Tag A true q₁ q₂ qs₁ qs₂ hpre hpost hspre hspost
  have h4 : rF.boolDist iF ≤ δ := hop_hitS s S Tag A false q₁ q₂ qs₁ qs₂ hpre hpost hspre hspost
  have h5 : eF.boolDist rF = _ := hop_indS s S Tag A false
  calc eT.boolDist eF
      ≤ eT.boolDist rT + (rT.boolDist iT + (iT.boolDist iF + (iF.boolDist rF + rF.boolDist eF))) :=
        (Measure.boolDist_triangle eT rT eF).trans (add_le_add le_rfl
          ((Measure.boolDist_triangle rT iT eF).trans (add_le_add le_rfl
            ((Measure.boolDist_triangle iT iF eF).trans (add_le_add le_rfl
              (Measure.boolDist_triangle iF rF eF))))))
    _ ≤ _ := by
      rw [Measure.boolDist_comm iF rF, Measure.boolDist_comm rF eF, h1, h3, h5]
      calc _ ≤ s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redIndS s S Tag true A)
            + (δ + (s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAnoS s S Tag A)
              + (δ + s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
                (redIndS s S Tag false A)))) :=
            add_le_add le_rfl (add_le_add h2 (add_le_add le_rfl (add_le_add h4 le_rfl)))
        _ = _ := by ring

/-! ## The bound on the suite's own terms -/

/-- The bound in the suite's own terms: for every adversary whose phases make at most `q₁` and
`q₂` derivation queries and `qs₁` and `qs₂` scan queries, the advantage is at most the suite's
IND-CCA term on two named reductions, twice `(q₁ + q₂ + qs₁ + qs₂) / |SS|`, and its ANO-CCA term
on a third. -/
def ScanUnlinkabilityBound [Fintype s.kem.SS]
    (indRed : Bool → ScanAdversary s S Tag → s.model.scheme.IND_CCA_Adversary)
    (anoRed : ScanAdversary s S Tag → s.model.scheme.ANO_CCA_Adversary) : Prop :=
  ∀ (A : ScanAdversary s S Tag) (q₁ q₂ qs₁ qs₂ : ℕ),
    (∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDeriveQ t = true) q₁) →
    (∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDeriveQ t = true) q₂) →
    (∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isScanQ t = true) qs₁) →
    (∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isScanQ t = true) qs₂) →
    scanAdvantage s S Tag A
      ≤ (s.indAdvantage (s.indReduction (indRed true A)) + s.indSlack (indRed true A))
        + (s.indAdvantage (s.indReduction (indRed false A)) + s.indSlack (indRed false A))
        + 2 * ((q₁ + q₂ + qs₁ + qs₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
        + (s.anoAdvantage (s.anoReduction (anoRed A)) + s.anoSlack (anoRed A))

/-- **The bound holds for every suite cited in the standard model** (`ERCSuite.ofCited`:
ML-KEM-1024's suite and the toy suites), with the reductions `redIndS` and `redAnoS`, when the
tweak hides the spending key. -/
theorem scanUnlinkabilityBound_ofCited (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] [DecidableEq K.SS] [Fintype K.SS] (h : K.Correct) (ic ac : String)
    (hT : TweakHides S Tag) :
    ScanUnlinkabilityBound (ERCSuite.ofCited K h ic ac) S Tag
      (fun b A => redIndS (ERCSuite.ofCited K h ic ac) S Tag b A)
      (redAnoS (ERCSuite.ofCited K h ic ac) S Tag) := by
  intro A q₁ q₂ qs₁ qs₂ hpre hpost hspre hspost
  refine (scan_unlinkability (ERCSuite.ofCited K h ic ac) S Tag hT A q₁ q₂ qs₁ qs₂ hpre hpost
    hspre hspost).trans (le_of_eq ?_)
  change _ = (_ + 0) + (_ + 0) + _ + (_ + 0)
  simp only [add_zero]
  rfl

end Scan

end UnlinkScan

end PQSAP
