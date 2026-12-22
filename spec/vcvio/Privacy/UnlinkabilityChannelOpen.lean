/-
Privacy/UnlinkabilityChannelOpen.lean -- receiver unlinkability for an opening payment and the
`n` payments on the pairwise channel whose key the opening derives (PLAN 11.7).

The construction. In the pairwise channels of the public repository pq-stealth-scheme5-public
("Pairwise seeds" in background/pq-privacy-kit.md) the first payment to a receiver, the opening,
is an ordinary payment with a KEM ciphertext. Its hybrid combiner gives the payment secret, from
which the opening's tweak and view tag are derived, and, under "pq-stealth/pairwise/v1", the
channel key `k`. The later payments on the channel take their stream secrets from `k` and derive
their tweaks and view tags as `UnlinkabilityChannel.lean` describes. Here the opening runs the
suite's KEM (`s.kem`) in the standard model, and one random oracle on the KEM's shared secret
gives the opening's tweak and view tag and the channel key (`openSpec`,
`s.kem.SS →ₒ ((S.Tweak × Tag) × K)`). The channel's stream secret is `F k x` for an abstract PRF
`F : K → X → SS`, and the channel's two derivations are a second random oracle
`SS →ₒ (S.Tweak × Tag)` (`chanSpec`), as in `UnlinkabilityChannel.lean`. The adversary's oracles
(`OSpec`) are coins, the channel's derivation oracle and the opening's oracle, in that order.

Two oracles where the drafts have one hash. In the drafts the opening's tweak and view tag and
those of every channel payment come from the same hash under the same labels
("pq-stealth/offset/v1" and "pq-stealth/view-tag/v1"), applied to the opening's payment secret
and to the stream secrets. This model keeps the opening's oracle and the channel's derivation
oracle apart, on the KEM's shared secrets and on the stream secrets. That is a modeling
simplification. With one oracle for both, the proof would also have to bound the chance that one
of the channel's stream secrets equals the opening's secret, and `q_O` and `Q` below would count
the same queries.

The game (`openChanGame`). Both receivers' KEM keys and spending keys are generated, and the
adversary sees both meta-addresses (`pre`). A hidden bit picks the receiver. The opening
encapsulates to that receiver's KEM key and reads the opening's oracle at the shared secret for
its tweak, its view tag and the channel key `k`; the adversary sees the ciphertext, view tag and
stealth key (`post`). Then come `n` payments on the channel to the same receiver at inputs the
adversary names (`pick`, `step`), a payment at an input already used refused as in
`UnlinkabilityChannel.lean`, and the adversary's guess (`guess`). The adversary may query both
oracles in every phase. The advantage (`openChanAdvantage`) is the game's Boolean bias with both
oracles lazily sampled from empty caches.

The proof, for the game paying receiver `b` (`expO b`), has five hops.

1. The opening's oracle is read at a uniform secret instead of the encapsulated one (`randO b`).
   The distance is the IND-CCA advantage of `redIndO b` (`hop_indO`). The reduction takes
   receiver `b`'s KEM key as its challenge key, generates the other keys, runs the rest of the
   game with both oracles lazily sampled, and makes no decapsulation query.
2. The opening's tweak, view tag and channel key are made fresh (`UnlinkROM.chalIdeal`). The
   games differ only if the adversary queries the opening's oracle at the uniform secret, at
   most `q_O / |SS_kem|` by VCVio's hidden-seed lemma (`hop_hitO`), where
   `q_O = qO₀ + qO₁ + ∑_{j < n} qOs j + qOg` counts the adversary's queries to that oracle over
   its four phases.
3. The game with the opening's derivations fresh is, in distribution, the channel game of
   `UnlinkabilityChannel.lean` with a uniform channel key, played by the channel adversary
   `chanOf A b b` (`ideal_chan`). Its first phase generates the KEM keys, runs the adversary's
   first phase, encapsulates to receiver `b`, draws the opening's tweak and view tag, and runs
   the adversary's second phase on the opening; it samples the opening's oracle itself, on a
   cache in its state. `UnlinkChannel.chan_real_or_fresh` then gives the PRF term and the
   guessing term `(n Q + n (n - 1) / 2) / |SS|` of fresh channel derivations, where
   `Q = qD₀ + qD₁ + ∑_{j < n} qDs j + qDg` counts the adversary's channel derivation queries
   (`chanOf_pre_bound`, `chanOf_step_bound`, `chanOf_guess_bound`).
4. With every derivation fresh, `TweakHides` moves the opening's stealth key and every channel
   stealth key to receiver 0's spending key (`tweak_open`, `hop_tweakO`). Only the opening's
   ciphertext still depends on `b`.
5. The distance between the two receivers is the ANO-CCA advantage of `redAnoO` (`ano_eqO`,
   `hop_anoO`). The reduction ignores the encapsulated key, needs neither the channel key nor
   `F`, and makes no decapsulation query.

PROVED (`open_chan_unlinkability`), with `TweakHides` and the adversary's query bounds, and
nothing else:

  openChanAdvantage F A n ≤ IND-CCA(redIndO F A n true) + IND-CCA(redIndO F A n false)
                              + 2 q_O / |SS_kem|
                              + PRF(redPRF (chanOf A true true) n true)
                              + PRF(redPRF (chanOf A false false) n false)
                              + (2 n Q + n (n - 1)) / |SS| + ANO-CCA(redAnoO A n)

where `PRF` is `UnlinkChannel.prfAdvantage F`, `|SS_kem|` is the number of the KEM's shared
secrets, and each IND-CCA and ANO-CCA advantage is against the suite's KEM (`s.kem.toScheme`).
The KEM terms appear once, whatever `n` is. For either receiver, the opening and the `n`
payments are within `IND-CCA + q_O / |SS_kem| + PRF + (n Q + n (n - 1) / 2) / |SS|` of the
opening and `n` payments with fresh uniform tweaks and view tags to the same spending key
(`open_real_or_fresh`), and the receiver then drops out by `TweakHides` and ANO-CCA.

The bookkeeping. `q_O` counts the adversary's queries to the opening's oracle in all four of its
phases, where the one-payment bound of `Unlinkability.lean` counts the two phases it has. `Q`
counts the adversary's channel derivation queries in all its phases, the opening's two included,
since the channel adversary `chanOf A b b` runs both in its first phase. The reductions take `F`
and `n` as arguments, and the PRF reductions are `UnlinkChannel.redPRF` for `chanOf A b b`.

NOT PROVED: the opening with a KEM that queries the combiner as a random oracle, as
`UnlinkabilityROM.lean` does for one payment, which X-Wing's suite needs; the opening's and the
channel's derivations as one oracle, as in the drafts; the deployed tweak range `[1, N - 1]`,
which would add at most `(n + 1) / (N - 1)`; the adversary given the hash behind `F`, as
`UnlinkabilityChannel.lean` leaves open; an adversary with a scanning oracle; and the quantum
random oracle model.
-/
import Privacy.UnlinkabilityChannel

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace UnlinkChannelOpen

open UnlinkChannel UnlinkROM

/-! ## The game -/

section Spec

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) (K X SS : Type)

/-- The opening's oracle on the KEM's shared secret: the opening's tweak and view tag, and the
channel key. -/
abbrev openSpec := s.kem.SS →ₒ ((S.Tweak × Tag) × K)

/-- The adversary's oracles: coins, the channel's derivation oracle on stream secrets, and the
opening's oracle on the KEM's shared secret. -/
abbrev OSpec := VSpec SS (S.Tweak × Tag) s.kem.SS ((S.Tweak × Tag) × K)

/-- An adversary against an opening payment and the channel it opens. It sees both receivers'
meta-addresses (`pre`), the opening's ciphertext, view tag and stealth key (`post`), names the
input of each channel payment from its state (`pick`), sees each accepted payment's view tag and
stealth key in turn, told its index (`step`), and guesses the receiver (`guess`). Every phase may
query both oracles. -/
structure OpenChanAdversary where
  State : Type
  pre : s.kem.PK × S.Pub → s.kem.PK × S.Pub → OracleComp (OSpec s S Tag K SS) State
  post : State → s.kem.CT → Tag → S.Pub → OracleComp (OSpec s S Tag K SS) State
  pick : ℕ → State → X
  step : ℕ → State → Tag → S.Pub → OracleComp (OSpec s S Tag K SS) State
  guess : State → OracleComp (OSpec s S Tag K SS) Bool

end Spec

section Game

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) {K X SS : Type}

/-- The channel's derivations in the game: payment `i` at input `x` reads the channel's
derivation oracle at the stream secret `F k x`. -/
def derO (F : K → X → SS) (k : K) (_ : ℕ) (x : X) :
    OracleComp (OSpec s S Tag K SS) (S.Tweak × Tag) :=
  query (spec := OSpec s S Tag K SS) (.inl (.inr (F k x)))

variable [DecidableEq X] [SampleableType S.Priv]

/-- The game after the opening's derivation `o = ((t₀, tag₀), k)`, with the adversary's state,
the opening's ciphertext and the paid receiver's spending key in `z`: the adversary sees the
opening's view tag and stealth key, then `n` payments on the channel with key `k`, and guesses. -/
def postO (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (z : A.State × s.kem.CT × S.Pub) (o : (S.Tweak × Tag) × K) :
    OracleComp (OSpec s S Tag K SS) Bool := do
  let st ← A.post z.1 z.2.1 o.1.2 (S.tweakPub z.2.2 o.1.1)
  let w ← loop (UnlinkChannel.pay S Tag A.pick A.step (derO s S Tag F o.2) z.2.2) 0 n (st, [])
  A.guess w.1

/-- The game up to the opening's derivation, receiver `b` paid: the spending keys, the KEM keys,
the adversary's first phase and the encapsulation. It returns the adversary's state, the
ciphertext and the paid receiver's spending key, and the encapsulated secret. -/
noncomputable def preK (A : OpenChanAdversary s S Tag K X SS) (b : Bool) :
    OracleComp (OSpec s S Tag K SS) ((A.State × s.kem.CT × S.Pub) × s.kem.SS) := do
  let sp₀ ← liftV (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let sp₁ ← liftV (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let kp₀ ← liftV (liftM s.kem.toScheme.keygen : OracleComp (advSpec SS S Tag) _)
  let kp₁ ← liftV (liftM s.kem.toScheme.keygen : OracleComp (advSpec SS S Tag) _)
  let st ← A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)
  let e ← liftV (liftM (s.kem.toScheme.encaps (if b then kp₁.1 else kp₀.1)) :
    OracleComp (advSpec SS S Tag) _)
  return ((st, e.1, S.pub (if b then sp₁ else sp₀)), e.2)

/-- Unlinkability of an opening payment and the channel it opens: two receivers, a hidden bit
picking the one paid, the opening (a ciphertext to that receiver's KEM key, its view tag and
stealth key from the opening's oracle at the shared secret, which also gives the channel key `k`),
then `n` payments on the channel at inputs the adversary names, and the adversary's guess. -/
noncomputable def openChanGame (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) :
    OracleComp (OSpec s S Tag K SS) Bool := do
  let sp₀ ← liftV (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let sp₁ ← liftV (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let kp₀ ← liftV (liftM s.kem.toScheme.keygen : OracleComp (advSpec SS S Tag) _)
  let kp₁ ← liftV (liftM s.kem.toScheme.keygen : OracleComp (advSpec SS S Tag) _)
  let st ← A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)
  let b ← liftV (liftM ($ᵗ Bool) : OracleComp (advSpec SS S Tag) Bool)
  let e ← liftV (liftM (s.kem.toScheme.encaps (if b then kp₁.1 else kp₀.1)) :
    OracleComp (advSpec SS S Tag) _)
  let o ← (query (spec := OSpec s S Tag K SS) (.inr e.2) :
    OracleComp (OSpec s S Tag K SS) ((S.Tweak × Tag) × K))
  let st ← A.post st e.1 o.1.2 (S.tweakPub (S.pub (if b then sp₁ else sp₀)) o.1.1)
  let w ← loop (UnlinkChannel.pay S Tag A.pick A.step (derO s S Tag F o.2)
    (S.pub (if b then sp₁ else sp₀))) 0 n (st, [])
  let b' ← A.guess w.1
  return (b == b')

/-- The game with receiver `b` paid. -/
noncomputable def expO (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (b : Bool) : OracleComp (OSpec s S Tag K SS) Bool :=
  preK s S Tag A b >>= fun z => (query (spec := OSpec s S Tag K SS) (.inr z.2) :
    OracleComp (OSpec s S Tag K SS) ((S.Tweak × Tag) × K)) >>= postO s S Tag F A n z.1

variable [DecidableEq SS] [SampleableType (S.Tweak × Tag)] [DecidableEq s.kem.SS]
  [SampleableType K]

/-- The advantage: the game's Boolean bias with both oracles lazily sampled from empty caches. -/
noncomputable def openChanAdvantage (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS)
    (n : ℕ) : ℝ≥0∞ :=
  𝒟[runN (openChanGame s S Tag F A n)].boolBias

end Game

/-! ## Running both oracles -/

section Run

variable {D R SS T : Type} [DecidableEq D] [SampleableType R] [DecidableEq SS] [SampleableType T]

/-- A program run with `SS →ₒ T` sampled inside from cache `c` and `D →ₒ R` outside from cache
`d`, returning both caches. -/
noncomputable def runO {α : Type} (Y : OracleComp (VSpec D R SS T) α) (c : (SS →ₒ T).QueryCache)
    (d : (D →ₒ R).QueryCache) : ProbComp ((α × (SS →ₒ T).QueryCache) × (D →ₒ R).QueryCache) :=
  (simulateQ (D →ₒ R).romImpl ((simulateQ innerSecond Y).run c)).run d

/-- `runN` is `runO` from empty caches, the caches dropped. -/
theorem runN_eq {α : Type} (Y : OracleComp (VSpec D R SS T) α) :
    runN Y = (fun z => z.1.1) <$> runO Y ∅ ∅ := by
  simp only [runN, runO, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map]

/-- `runO` of a bind runs the continuation on the caches the first part returns. -/
theorem runO_bind {α β : Type} (Y : OracleComp (VSpec D R SS T) α)
    (f : α → OracleComp (VSpec D R SS T) β) (c : (SS →ₒ T).QueryCache) (d : (D →ₒ R).QueryCache) :
    runO (Y >>= f) c d = runO Y c d >>= fun z => runO (f z.1.1) z.1.2 z.2 := by
  simp only [runO, simulateQ_bind, StateT.run_bind]

/-- A program on coins and `D →ₒ R` alone leaves the cache of `SS →ₒ T` unchanged. -/
theorem runO_liftV {α : Type} (oa : OracleComp (unifSpec + (D →ₒ R)) α) (c : (SS →ₒ T).QueryCache)
    (d : (D →ₒ R).QueryCache) :
    runO (liftV (SS := SS) (T := T) oa) c d
      = (fun z => ((z.1, c), z.2)) <$> (simulateQ (D →ₒ R).romImpl oa).run d := by
  simp only [runO, liftV_second, simulateQ_map, StateT.run_map]

/-- A probabilistic program leaves both caches unchanged. -/
theorem runO_liftM {α : Type} (p : ProbComp α) (c : (SS →ₒ T).QueryCache)
    (d : (D →ₒ R).QueryCache) :
    runO (liftV (SS := SS) (T := T) (liftM p : OracleComp (unifSpec + (D →ₒ R)) α)) c d
      = (fun a => ((a, c), d)) <$> p := by
  simp only [runO_liftV, OracleSpec.simulateQ_romImpl_liftM_run, Functor.map_map]

/-- A game that draws a fair bit after a first phase, run with both oracles lazily sampled, has the
distance between its two fixed-bit runs as its bias. -/
theorem boolBias_coinN {α : Type} (pre : OracleComp (VSpec D R SS T) α)
    (rest : α → Bool → OracleComp (VSpec D R SS T) Bool) :
    𝒟[runN (pre >>= fun a => (liftV (SS := SS) (T := T)
        (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool)) >>= fun b =>
          rest a b >>= fun b' => pure (b == b'))].boolBias
      = 𝒟[runN (pre >>= fun a => rest a true)].boolDist
          𝒟[runN (pre >>= fun a => rest a false)] := by
  have hrun : ∀ {β : Type} (x : OracleComp (VSpec D R SS T) β)
      (f : β → OracleComp (VSpec D R SS T) Bool),
      (simulateQ innerSecond (x >>= f)).run' ∅
        = (simulateQ innerSecond x).run ∅ >>= fun z =>
            (simulateQ innerSecond (f z.1)).run' z.2 := by
    intro β x f
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  have hc : ∀ z : α × (SS →ₒ T).QueryCache,
      (simulateQ innerSecond ((liftV (SS := SS) (T := T)
          (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool)) >>= fun b =>
          rest z.1 b >>= fun b' => pure (b == b'))).run' z.2
        = (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool) >>= fun b =>
            (simulateQ innerSecond (rest z.1 b)).run' z.2 >>= fun b' => pure (b == b') := by
    intro z
    simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      liftV_second, map_bind, bind_map_left, map_pure]
  have e : ∀ Y : OracleComp (VSpec D R SS T) Bool, 𝒟[runN Y]
      = (ProbCompRuntime.rom (D →ₒ R)).evalDist ((simulateQ innerSecond Y).run' ∅) := fun Y => rfl
  rw [e, e, e, hrun, hrun, hrun]
  simp only [hc]
  exact AnoROM.boolBias_coin (D := D) (R := R) ((simulateQ innerSecond pre).run ∅)
    (fun z b => (simulateQ innerSecond (rest z.1 b)).run' z.2)

end Run

/-! ## Counting queries -/

/-- The queries to the channel's derivation oracle, in a world of coins, that oracle, and a second
oracle. -/
def isChan {ι ι' : Type} : (ℕ ⊕ ι) ⊕ ι' → Bool
  | .inl (.inr _) => true
  | _ => false

section Count

variable {D R SS T : Type} [DecidableEq D] [SampleableType R] [DecidableEq SS] [SampleableType T]

omit [DecidableEq D] [SampleableType R] in
/-- Sampling `SS →ₒ T` inside turns the queries to `D →ₒ R` into the queries to the outer
oracle, one for one. -/
theorem innerSecond_bound {α : Type} (Y : OracleComp (VSpec D R SS T) α) (m : ℕ)
    (h : IsQueryBoundP Y (fun t => isChan t = true) m) (c : (SS →ₒ T).QueryCache) :
    IsQueryBoundP ((simulateQ (innerSecond (D₁ := D) (R₁ := R)) Y).run c)
      (fun t => t.isRight = true) m := by
  refine h.simulateQ_run_of_step ?_ ?_ c
  · rintro ((k | x) | y) ht s
    · simp [isChan] at ht
    · change IsQueryBoundP ((StateT.lift (query (spec := unifSpec + (D →ₒ R)) (.inr x) :
        OracleComp (unifSpec + (D →ₒ R)) _)).run s) _ 1
      rw [StateT.run_lift]
      exact isQueryBoundP_bind (p := fun t : ℕ ⊕ D => t.isRight = true) (n := 1) (m := 0)
        ((isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos) fun _ _ => isQueryBoundP_pure _ _ _
    · simp [isChan] at ht
  · rintro ((k | x) | y) ht s
    · change IsQueryBoundP ((StateT.lift (query (spec := unifSpec + (D →ₒ R)) (.inl k) :
        OracleComp (unifSpec + (D →ₒ R)) _)).run s) _ 0
      rw [StateT.run_lift]
      exact isQueryBoundP_bind (p := fun t : ℕ ⊕ D => t.isRight = true) (n := 0) (m := 0)
        ((isQueryBoundP_query_iff _ _ 0).2 fun h => by simp at h)
        fun _ _ => isQueryBoundP_pure _ _ _
    · simp [isChan] at ht
    · change IsQueryBoundP (liftM (((SS →ₒ T).randomOracle y).run s) :
        OracleComp (unifSpec + (D →ₒ R)) _) _ 0
      exact isQueryBoundP_liftM_isRight _

end Count

/-! ## Moving independent draws -/

section Swap

/-- A draw moved past two independent draws. -/
theorem swap_1_2 {α β γ : Type} (p : ProbComp α) (q₁ : ProbComp β) (q₂ : ProbComp γ)
    (M : α → β → γ → ProbComp Bool) :
    𝒟[p >>= fun a => q₁ >>= fun b => q₂ >>= fun c => M a b c]
      = 𝒟[q₁ >>= fun b => q₂ >>= fun c => p >>= fun a => M a b c] := by
  have h1 : (p >>= fun a => q₁ >>= fun b => q₂ >>= fun c => M a b c)
      = p >>= fun a =>
          (q₁ >>= fun b => q₂ >>= fun c => pure (b, c)) >>= fun bc => M a bc.1 bc.2 := by
    simp only [bind_assoc, pure_bind]
  have h2 : (q₁ >>= fun b => q₂ >>= fun c => p >>= fun a => M a b c)
      = (q₁ >>= fun b => q₂ >>= fun c => pure (b, c)) >>= fun bc =>
          p >>= fun a => M a bc.1 bc.2 := by
    simp only [bind_assoc, pure_bind]
  rw [h1, h2]
  exact evalDist_bind_bind_swap_of_uniform _ _ _

/-- A draw moved past three independent draws. -/
theorem swap_1_3 {α β γ δ : Type} (p : ProbComp α) (q₁ : ProbComp β) (q₂ : ProbComp γ)
    (q₃ : ProbComp δ) (M : α → β → γ → δ → ProbComp Bool) :
    𝒟[p >>= fun a => q₁ >>= fun b => q₂ >>= fun c => q₃ >>= fun d => M a b c d]
      = 𝒟[q₁ >>= fun b => q₂ >>= fun c => q₃ >>= fun d => p >>= fun a => M a b c d] := by
  have h1 : (p >>= fun a => q₁ >>= fun b => q₂ >>= fun c => q₃ >>= fun d => M a b c d)
      = p >>= fun a => (q₁ >>= fun b => q₂ >>= fun c => q₃ >>= fun d => pure (b, c, d)) >>=
          fun bcd => M a bcd.1 bcd.2.1 bcd.2.2 := by
    simp only [bind_assoc, pure_bind]
  have h2 : (q₁ >>= fun b => q₂ >>= fun c => q₃ >>= fun d => p >>= fun a => M a b c d)
      = (q₁ >>= fun b => q₂ >>= fun c => q₃ >>= fun d => pure (b, c, d)) >>=
          fun bcd => p >>= fun a => M a bcd.1 bcd.2.1 bcd.2.2 := by
    simp only [bind_assoc, pure_bind]
  rw [h1, h2]
  exact evalDist_bind_bind_swap_of_uniform _ _ _

/-- Two draws moved past two independent draws. -/
theorem swap_2_2 {α β γ δ : Type} (p₁ : ProbComp α) (p₂ : ProbComp β) (q₁ : ProbComp γ)
    (q₂ : ProbComp δ) (M : α → β → γ → δ → ProbComp Bool) :
    𝒟[p₁ >>= fun a => p₂ >>= fun b => q₁ >>= fun c => q₂ >>= fun d => M a b c d]
      = 𝒟[q₁ >>= fun c => q₂ >>= fun d => p₁ >>= fun a => p₂ >>= fun b => M a b c d] := by
  have h1 : (p₁ >>= fun a => p₂ >>= fun b => q₁ >>= fun c => q₂ >>= fun d => M a b c d)
      = (p₁ >>= fun a => p₂ >>= fun b => pure (a, b)) >>= fun ab =>
          (q₁ >>= fun c => q₂ >>= fun d => pure (c, d)) >>= fun cd => M ab.1 ab.2 cd.1 cd.2 := by
    simp only [bind_assoc, pure_bind]
  have h2 : (q₁ >>= fun c => q₂ >>= fun d => p₁ >>= fun a => p₂ >>= fun b => M a b c d)
      = (q₁ >>= fun c => q₂ >>= fun d => pure (c, d)) >>= fun cd =>
          (p₁ >>= fun a => p₂ >>= fun b => pure (a, b)) >>= fun ab => M ab.1 ab.2 cd.1 cd.2 := by
    simp only [bind_assoc, pure_bind]
  rw [h1, h2]
  exact evalDist_bind_bind_swap_of_uniform _ _ _

end Swap

/-! ## The game with the receiver fixed -/

section Fixed

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) {K X SS : Type} [DecidableEq X]
  [SampleableType S.Priv] [DecidableEq SS] [SampleableType (S.Tweak × Tag)]
  [DecidableEq s.kem.SS] [SampleableType K]

/-- The advantage is the distance between the games paying the two receivers. -/
theorem openChanAdvantage_eq (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) :
    openChanAdvantage s S Tag F A n
      = 𝒟[runN (expO s S Tag F A n true)].boolDist 𝒟[runN (expO s S Tag F A n false)] := by
  unfold openChanAdvantage
  have hg : openChanGame s S Tag F A n = (do
      let sp₀ ← liftV (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
      let sp₁ ← liftV (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
      let kp₀ ← liftV (liftM s.kem.toScheme.keygen : OracleComp (advSpec SS S Tag) _)
      let kp₁ ← liftV (liftM s.kem.toScheme.keygen : OracleComp (advSpec SS S Tag) _)
      let st ← A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)
      return (sp₀, sp₁, kp₀, kp₁, st)) >>= fun a =>
        (liftV (SS := s.kem.SS) (T := (S.Tweak × Tag) × K)
          (liftM ($ᵗ Bool) : OracleComp (advSpec SS S Tag) Bool)) >>= fun b =>
          (do
            let e ← liftV (liftM (s.kem.toScheme.encaps (if b then a.2.2.2.1.1 else a.2.2.1.1)) :
              OracleComp (advSpec SS S Tag) _)
            let o ← (query (spec := OSpec s S Tag K SS) (.inr e.2) :
              OracleComp (OSpec s S Tag K SS) ((S.Tweak × Tag) × K))
            postO s S Tag F A n (a.2.2.2.2, e.1, S.pub (if b then a.2.1 else a.1)) o) >>= fun b' =>
            pure (b == b') := by
    simp only [openChanGame, postO, bind_assoc, pure_bind]
  have hr : ∀ b : Bool, expO s S Tag F A n b = (do
      let sp₀ ← liftV (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
      let sp₁ ← liftV (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
      let kp₀ ← liftV (liftM s.kem.toScheme.keygen : OracleComp (advSpec SS S Tag) _)
      let kp₁ ← liftV (liftM s.kem.toScheme.keygen : OracleComp (advSpec SS S Tag) _)
      let st ← A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)
      return (sp₀, sp₁, kp₀, kp₁, st)) >>= fun a => (do
            let e ← liftV (liftM (s.kem.toScheme.encaps (if b then a.2.2.2.1.1 else a.2.2.1.1)) :
              OracleComp (advSpec SS S Tag) _)
            let o ← (query (spec := OSpec s S Tag K SS) (.inr e.2) :
              OracleComp (OSpec s S Tag K SS) ((S.Tweak × Tag) × K))
            postO s S Tag F A n (a.2.2.2.2, e.1, S.pub (if b then a.2.1 else a.1)) o) := by
    intro b
    simp only [expO, preK, bind_assoc, pure_bind]
  rw [hg, boolBias_coinN, ← hr, ← hr]

/-- The game paying receiver `b`, after its first phase and encapsulation, as a probabilistic
program: the spending keys, the KEM keys, the adversary's first phase with both oracles lazily
sampled, the encapsulation, and the rest `G` of the game on the state and caches, the ciphertext,
the encapsulated secret and the paid receiver's spending key. -/
noncomputable def skel (A : OpenChanAdversary s S Tag K X SS) (b : Bool)
    (G : (A.State × (openSpec s S Tag K).QueryCache) × (chanSpec SS S Tag).QueryCache →
      s.kem.CT → s.kem.SS → S.Pub → ProbComp Bool) : ProbComp Bool := do
  let sp₀ ← $ᵗ S.Priv
  let sp₁ ← $ᵗ S.Priv
  let kp₀ ← s.kem.toScheme.keygen
  let kp₁ ← s.kem.toScheme.keygen
  let z ← runO (A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)) ∅ ∅
  let e ← s.kem.toScheme.encaps (if b then kp₁.1 else kp₀.1)
  G z e.1 e.2 (S.pub (if b then sp₁ else sp₀))

/-- The game after the encapsulation, with the opening's oracle read at `k`. -/
noncomputable def restO (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (z : (A.State × (openSpec s S Tag K).QueryCache) × (chanSpec SS S Tag).QueryCache)
    (c : s.kem.CT) (k : s.kem.SS) (P : S.Pub) : ProbComp Bool :=
  (fun y => y.1.1) <$> runO ((query (spec := OSpec s S Tag K SS) (.inr k) :
    OracleComp (OSpec s S Tag K SS) ((S.Tweak × Tag) × K)) >>=
      postO s S Tag F A n (z.1.1, c, P)) z.1.2 z.2

omit [DecidableEq X] in
/-- `skel` with rests equal in distribution. -/
theorem skel_congr (A : OpenChanAdversary s S Tag K X SS) (b : Bool)
    (G G' : (A.State × (openSpec s S Tag K).QueryCache) × (chanSpec SS S Tag).QueryCache →
      s.kem.CT → s.kem.SS → S.Pub → ProbComp Bool)
    (h : ∀ z c k P, 𝒟[G z c k P] = 𝒟[G' z c k P]) :
    𝒟[skel s S Tag A b G] = 𝒟[skel s S Tag A b G'] := by
  unfold skel
  refine evalDist_bind_congr_of_support _ _ _ fun sp₀ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kp₀ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kp₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
  exact h _ _ _ _

omit [DecidableEq X] in
/-- A draw at the end of `skel` can be drawn first. -/
theorem skel_swap {γ : Type} (A : OpenChanAdversary s S Tag K X SS) (b : Bool) (p : ProbComp γ)
    (H : γ → (A.State × (openSpec s S Tag K).QueryCache) × (chanSpec SS S Tag).QueryCache →
      s.kem.CT → s.kem.SS → S.Pub → ProbComp Bool) :
    𝒟[skel s S Tag A b (fun z c k P => p >>= fun u => H u z c k P)]
      = 𝒟[p >>= fun u => skel s S Tag A b (H u)] := by
  have h1 : skel s S Tag A b (fun z c k P => p >>= fun u => H u z c k P) = (do
      let sp₀ ← $ᵗ S.Priv
      let sp₁ ← $ᵗ S.Priv
      let kp₀ ← s.kem.toScheme.keygen
      let kp₁ ← s.kem.toScheme.keygen
      let z ← runO (A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)) ∅ ∅
      let e ← s.kem.toScheme.encaps (if b then kp₁.1 else kp₀.1)
      return (z, e, S.pub (if b then sp₁ else sp₀))) >>= fun a =>
        p >>= fun u => H u a.1 a.2.1.1 a.2.1.2 a.2.2 := by
    simp only [skel, bind_assoc, pure_bind]
  have h2 : ∀ u, skel s S Tag A b (H u) = (do
      let sp₀ ← $ᵗ S.Priv
      let sp₁ ← $ᵗ S.Priv
      let kp₀ ← s.kem.toScheme.keygen
      let kp₁ ← s.kem.toScheme.keygen
      let z ← runO (A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)) ∅ ∅
      let e ← s.kem.toScheme.encaps (if b then kp₁.1 else kp₀.1)
      return (z, e, S.pub (if b then sp₁ else sp₀))) >>= fun a =>
        H u a.1 a.2.1.1 a.2.1.2 a.2.2 := by
    intro u
    simp only [skel, bind_assoc, pure_bind]
  rw [h1]
  simp only [h2]
  exact evalDist_bind_bind_swap_of_uniform _ _ _

/-- The game paying receiver `b` is `skel` with the opening's oracle read at the encapsulated
secret. -/
theorem runN_expO (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) (b : Bool) :
    runN (expO s S Tag F A n b) = skel s S Tag A b (restO s S Tag F A n) := by
  simp only [runN_eq, expO, preK, skel, restO, runO_bind, runO_liftM, bind_map_left, map_bind,
    bind_assoc, pure_bind]

end Fixed

/-! ## Hop 1: the encapsulated secret replaced by a uniform one (IND-CCA) -/

section Ind

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) {K X SS : Type} [DecidableEq X]
  [SampleableType S.Priv] [DecidableEq SS] [SampleableType (S.Tweak × Tag)]
  [DecidableEq s.kem.SS] [SampleableType K]

/-- The IND-CCA reduction for receiver `b`. Its challenge key is receiver `b`'s KEM key; it
generates the other receiver's KEM key and both spending keys, runs the adversary's first phase
with both oracles lazily sampled, and reads the opening's oracle at its challenge key. With the
derivations so obtained it runs the rest of the game: the opening's announcement, the `n` channel
payments with the channel key from the opening's oracle, and the guess. It makes no decapsulation
query. -/
noncomputable def redIndO (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (b : Bool) : s.kem.toScheme.IND_CCA_Adversary where
  State := ((A.State × (openSpec s S Tag K).QueryCache) × (chanSpec SS S Tag).QueryCache) × S.Pub
  preChallenge pk := (liftM (do
    let sp₀ ← $ᵗ S.Priv
    let sp₁ ← $ᵗ S.Priv
    let kp ← s.kem.toScheme.keygen
    let z ← runO (A.pre (if b then kp.1 else pk, S.pub sp₀) (if b then pk else kp.1, S.pub sp₁))
      ∅ ∅
    return (z, S.pub (if b then sp₁ else sp₀))) :
      OracleComp (unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) _)
  postChallenge st c k := (liftM (restO s S Tag F A n st.1 c k st.2) :
      OracleComp (unifSpec + (s.kem.CT →ₒ Option s.kem.SS)) Bool)

/-- The game paying receiver `b` with the opening's oracle read at a uniform secret instead of the
encapsulated one. -/
noncomputable def randO (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (b : Bool) : ProbComp Bool :=
  skel s S Tag A b (fun z c _ P => $ᵗ s.kem.SS >>= fun u => restO s S Tag F A n z c u P)

/-- The reduction's IND-CCA experiment with the hidden bit fixed. -/
theorem ind_eq (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) (b real : Bool) :
    𝒟[indccaExp s.kem.toScheme (redIndO s S Tag F A n b) real]
      = 𝒟[skel s S Tag A b (fun z c k P => $ᵗ s.kem.SS >>= fun kR =>
          restO s S Tag F A n z c (if real then k else kR) P)] := by
  unfold indccaExp skel
  simp only [redIndO, simulateQ_pre_liftM, simulateQ_post_liftM, bind_assoc, pure_bind]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact swap_1_2 _ _ _ _
  · simp only [↓reduceIte]
    exact swap_1_3 _ _ _ _ _

/-- **Hop 1.** For each receiver, the distance is the reduction's IND-CCA advantage. -/
theorem hop_indO (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) (b : Bool) :
    𝒟[runN (expO s S Tag F A n b)].boolDist 𝒟[randO s S Tag F A n b]
      = s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redIndO s S Tag F A n b) := by
  have h1 : 𝒟[skel s S Tag A b (fun z c k P => $ᵗ s.kem.SS >>= fun kR =>
      restO s S Tag F A n z c (if true then k else kR) P)]
        = 𝒟[runN (expO s S Tag F A n b)] := by
    rw [runN_expO]
    exact skel_congr s S Tag A b _ _ fun z c k P => by
      simp only [↓reduceIte]
      exact OracleComp.evalDist_bind_const _ _
  have h0 : skel s S Tag A b (fun z c k P => $ᵗ s.kem.SS >>= fun kR =>
      restO s S Tag F A n z c (if false then k else kR) P) = randO s S Tag F A n b := rfl
  rw [indcca_advantage_eq, ind_eq, ind_eq, h1, h0]

end Ind

/-! ## Hop 2: the opening's derivations at the uniform secret replaced by fresh ones -/

section Hit

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) {K X SS : Type} [DecidableEq X]
  [SampleableType S.Priv] [DecidableEq SS] [SampleableType (S.Tweak × Tag)]
  [DecidableEq s.kem.SS] [SampleableType K]

/-- `randO` with its uniform secret drawn first: the game read at a uniform `u`, averaged over
`u`, in the form VCVio's hidden-seed lemma takes (`UnlinkROM.chalReal`). -/
theorem rand_dist (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) (b : Bool) :
    𝒟[randO s S Tag F A n b] = 𝒟[$ᵗ s.kem.SS >>= fun u =>
      runN (chalReal (preK s S Tag A b) (fun z => postO s S Tag F A n z.1) u)] := by
  have h : ∀ u, runN (chalReal (preK s S Tag A b) (fun z => postO s S Tag F A n z.1) u)
      = skel s S Tag A b (fun z c _ P => restO s S Tag F A n z c u P) := by
    intro u
    simp only [runN_eq, chalReal, preK, skel, restO, runO_bind, runO_liftM, bind_map_left,
      map_bind, bind_assoc, pure_bind]
  simp only [h]
  exact skel_swap s S Tag A b ($ᵗ s.kem.SS) (fun u z c _ P => restO s S Tag F A n z c u P)

omit [DecidableEq X] [DecidableEq SS] [SampleableType (S.Tweak × Tag)] [DecidableEq s.kem.SS]
  [SampleableType K] in
/-- The game's part before the opening's derivation asks the opening's oracle only through the
adversary's first phase. -/
theorem preK_bound (A : OpenChanAdversary s S Tag K X SS) (b : Bool) (qO₀ : ℕ)
    (hpre : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => t.isRight = true) qO₀) :
    IsQueryBoundP (preK s S Tag A b) (fun t => t.isRight = true) qO₀ := by
  unfold preK
  refine (isQueryBoundP_bind (liftV_bound _) fun _ _ => isQueryBoundP_bind (liftV_bound _)
    fun _ _ => isQueryBoundP_bind (liftV_bound _) fun _ _ =>
    isQueryBoundP_bind (liftV_bound _) fun _ _ => isQueryBoundP_bind (hpre _ _) fun _ _ =>
    isQueryBoundP_bind (liftV_bound _) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

omit [SampleableType S.Priv] [DecidableEq SS] [SampleableType (S.Tweak × Tag)]
  [DecidableEq s.kem.SS] [SampleableType K] in
/-- The game's part after the opening's derivation asks the opening's oracle only through the
adversary's later phases; the channel's derivations ask the other oracle. -/
theorem postO_bound (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n qO₁ qOg : ℕ)
    (qOs : ℕ → ℕ)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => t.isRight = true) qO₁)
    (hstep : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => t.isRight = true) (qOs i))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qOg)
    (z : A.State × s.kem.CT × S.Pub) (o : (S.Tweak × Tag) × K) :
    IsQueryBoundP (postO s S Tag F A n z o) (fun t => t.isRight = true)
      (qO₁ + ∑ t ∈ Finset.range n, qOs t + qOg) := by
  unfold postO
  refine (isQueryBoundP_bind (hpost _ _ _ _) fun st _ =>
    isQueryBoundP_bind (loop_bound _ (fun i => 0 + qOs i) (fun i w => pay_bound S Tag _ _ _ _ i 0
      (qOs i) (fun x => (isQueryBoundP_query_iff _ _ 0).2 fun h => by simp at h)
      (fun st tag P => hstep i st tag P) w) n 0 _) fun w _ => hguess _).mono (le_of_eq ?_)
  simp only [zero_add, add_assoc]

/-- **Hop 2.** Replacing the opening's derivations at the uniform secret by fresh ones moves the
game by at most `q_O / |SS_kem|`, where `q_O` counts the adversary's queries to the opening's
oracle over all its phases, by VCVio's hidden-seed lemma. -/
theorem hop_hitO [Fintype s.kem.SS] (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS)
    (n : ℕ) (b : Bool) (qO₀ qO₁ qOg : ℕ) (qOs : ℕ → ℕ)
    (hpre : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => t.isRight = true) qO₀)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => t.isRight = true) qO₁)
    (hstep : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => t.isRight = true) (qOs i))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qOg) :
    𝒟[randO s S Tag F A n b].boolDist
        𝒟[runN (chalIdeal (preK s S Tag A b) (fun z => postO s S Tag F A n z.1))]
      ≤ (qO₀ + (qO₁ + ∑ t ∈ Finset.range n, qOs t + qOg) : ℕ)
          * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹ := by
  rw [rand_dist]
  refine boolDist_le_of_le _ _ _ fun P => ?_
  rw [map_bind]
  exact hs_leR _ _ qO₀ _ (preK_bound s S Tag A b qO₀ hpre)
    (fun z o => postO_bound s S Tag F A n qO₁ qOg qOs hpost hstep hguess z.1 o) P

end Hit

/-! ## The ideal game as a channel game -/

section Chan

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) {K X SS : Type}
  [SampleableType (S.Tweak × Tag)] [DecidableEq s.kem.SS] [SampleableType K]

/-- The channel adversary's input for payment `i`: the adversary's own, from its state. -/
def chanPick (A : OpenChanAdversary s S Tag K X SS) (i : ℕ)
    (st : A.State × (openSpec s S Tag K).QueryCache) : X :=
  A.pick i st.1

/-- The channel adversary's step `i`: the adversary's step with the opening's oracle sampled on the
cache it keeps in its state. -/
noncomputable def chanStep (A : OpenChanAdversary s S Tag K X SS) (i : ℕ)
    (st : A.State × (openSpec s S Tag K).QueryCache) (tag : Tag) (P : S.Pub) :
    OracleComp (advSpec SS S Tag) (A.State × (openSpec s S Tag K).QueryCache) :=
  (simulateQ innerSecond (A.step i st.1 tag P)).run st.2

/-- The channel adversary's guess: the adversary's guess with the opening's oracle sampled on the
cache it keeps in its state. -/
noncomputable def chanGuess (A : OpenChanAdversary s S Tag K X SS)
    (st : A.State × (openSpec s S Tag K).QueryCache) : OracleComp (advSpec SS S Tag) Bool :=
  (simulateQ innerSecond (A.guess st.1)).run' st.2

/-- The opening with fresh derivations, given both receivers' spending keys: the KEM keys, the
adversary's first phase with the opening's oracle sampled from the empty cache, the encapsulation
to receiver `b`, and a fresh tweak and view tag. It returns the adversary's state with the cache,
the ciphertext, and the tweak and view tag. -/
noncomputable def openPre (A : OpenChanAdversary s S Tag K X SS) (b : Bool) (P₀ P₁ : S.Pub) :
    OracleComp (advSpec SS S Tag)
      ((A.State × (openSpec s S Tag K).QueryCache) × s.kem.CT × (S.Tweak × Tag)) := do
  let kp₀ ← (liftM s.kem.toScheme.keygen : OracleComp (advSpec SS S Tag) _)
  let kp₁ ← (liftM s.kem.toScheme.keygen : OracleComp (advSpec SS S Tag) _)
  let z ← (simulateQ innerSecond (A.pre (kp₀.1, P₀) (kp₁.1, P₁))).run ∅
  let e ← (liftM (s.kem.toScheme.encaps (if b then kp₁.1 else kp₀.1)) :
    OracleComp (advSpec SS S Tag) _)
  let d ← (liftM ($ᵗ (S.Tweak × Tag)) : OracleComp (advSpec SS S Tag) _)
  return (z, e.1, d)

/-- **The adversary against the channel alone.** Its state is the adversary's state and the
opening's oracle's cache. Its first phase generates both receivers' KEM keys, runs the adversary's
first phase, encapsulates to receiver `b`, draws a fresh tweak and view tag for the opening, and
runs the adversary's second phase on the opening's ciphertext, view tag and stealth key, built from
receiver `c`'s spending key. Its later phases are the adversary's, the opening's oracle sampled on
the cache it keeps. -/
noncomputable def chanOf (A : OpenChanAdversary s S Tag K X SS) (b c : Bool) :
    ChanAdversary X SS S Tag where
  State := A.State × (openSpec s S Tag K).QueryCache
  pre P₀ P₁ := openPre s S Tag A b P₀ P₁ >>= fun y =>
    (simulateQ innerSecond (A.post y.1.1 y.2.1 y.2.2.2
      (S.tweakPub (if c then P₁ else P₀) y.2.2.1))).run y.1.2
  pick := chanPick s S Tag A
  step := chanStep s S Tag A
  guess := chanGuess s S Tag A

variable [DecidableEq X]

/-- The channel game after the opening, with the payments' derivations given by `der`, the
channel paying `P`, and the opening's stealth key built from `Q`. -/
noncomputable def tailC (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (der : ℕ → X → OracleComp (advSpec SS S Tag) (S.Tweak × Tag)) (P Q : S.Pub)
    (y : (A.State × (openSpec s S Tag K).QueryCache) × s.kem.CT × (S.Tweak × Tag)) :
    OracleComp (advSpec SS S Tag) Bool :=
  (simulateQ innerSecond (A.post y.1.1 y.2.1 y.2.2.2 (S.tweakPub Q y.2.2.1))).run y.1.2 >>=
    fun st => loop (UnlinkChannel.pay S Tag (chanPick s S Tag A) (chanStep s S Tag A) der P) 0 n
      (st, []) >>= fun w => chanGuess s S Tag A w.1

variable [SampleableType S.Priv]

/-- The channel game played by `chanOf A b c`. -/
theorem exp_chanOf (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) (b c b' : Bool)
    (der : ℕ → X → OracleComp (advSpec SS S Tag) (S.Tweak × Tag)) :
    exp S Tag (chanOf s S Tag A b c) n der b'
      = (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv) >>= fun sp₀ =>
        (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv) >>= fun sp₁ =>
          openPre s S Tag A b (S.pub sp₀) (S.pub sp₁) >>= fun y =>
            tailC s S Tag A n der (S.pub (if b' then sp₁ else sp₀))
              (if c then S.pub sp₁ else S.pub sp₀) y := by
  simp only [exp, chanOf, tailC, bind_assoc]

variable [DecidableEq SS]

omit [DecidableEq X] [SampleableType S.Priv] [DecidableEq SS] in
/-- A channel derivation query passes through when the opening's oracle is sampled inside. -/
theorem inner_derO (F : K → X → SS) (k : K) (i : ℕ) (x : X)
    (c : (openSpec s S Tag K).QueryCache) :
    (simulateQ (innerSecond (D₁ := SS) (R₁ := S.Tweak × Tag)) (derO s S Tag F k i x)).run c
      = (fun d => (d, c)) <$> derReal S Tag F k i x := by
  unfold derO derReal
  erw [simulateQ_spec_query]
  simp [innerSecond, QueryImpl.add, StateT.run_lift, bind_pure_comp]

omit [SampleableType S.Priv] [DecidableEq SS] in
/-- **The payments with the opening's oracle sampled inside.** The loop of the game, run with the
opening's oracle on a cache, is the loop of the channel adversary, whose state carries that
cache. -/
theorem inner_loop (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (k : K) (P : S.Pub)
    (g : A.State × List X → OracleComp (OSpec s S Tag K SS) Bool) (m : ℕ) :
    ∀ (j : ℕ) (st : A.State) (L : List X) (c : (openSpec s S Tag K).QueryCache),
      (simulateQ innerSecond (loop (UnlinkChannel.pay S Tag A.pick A.step (derO s S Tag F k) P)
          j m (st, L) >>= g)).run' c
        = loop (UnlinkChannel.pay S Tag (chanPick s S Tag A) (chanStep s S Tag A)
            (derReal S Tag F k) P) j m ((st, c), L) >>= fun w =>
              (simulateQ innerSecond (g (w.1.1, w.2))).run' w.1.2 := by
  induction m with
  | zero => intro j st L c; simp only [loop_zero, pure_bind]
  | succ m ih =>
    intro j st L c
    rw [loop_succ, loop_succ, bind_assoc, bind_assoc]
    by_cases hx : A.pick j st ∈ L
    · simp only [UnlinkChannel.pay, chanPick, hx, ↓reduceIte, pure_bind]
      exact ih (j + 1) st L c
    · simp only [UnlinkChannel.pay, chanPick, hx, ↓reduceIte, bind_assoc, pure_bind]
      rw [run'_bind, inner_derO, bind_map_left]
      refine bind_congr fun d => ?_
      rw [run'_bind]
      exact bind_congr fun st' => ih (j + 1) st'.1 _ st'.2

omit [SampleableType S.Priv] [DecidableEq SS] in
/-- The game after the opening's derivation `(d, k)`, run with the opening's oracle on a cache, is
the channel game after the opening with fresh derivation `d` and channel key `k`. -/
theorem inner_postO (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (w : A.State × (openSpec s S Tag K).QueryCache) (ct : s.kem.CT) (P : S.Pub)
    (d : S.Tweak × Tag) (k : K) :
    Prod.fst <$> (simulateQ innerSecond (postO s S Tag F A n (w.1, ct, P) (d, k))).run w.2
      = tailC s S Tag A n (derReal S Tag F k) P P (w, ct, d) := by
  rw [← StateT.run'_eq]
  unfold postO tailC
  rw [run'_bind]
  refine bind_congr fun st' => ?_
  exact inner_loop s S Tag F A k P (fun w => A.guess w.1) n 0 st'.1 [] st'.2

end Chan

section Ideal

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) {K X SS : Type} [DecidableEq X]
  [SampleableType S.Priv] [DecidableEq SS] [SampleableType (S.Tweak × Tag)]
  [DecidableEq s.kem.SS] [SampleableType K]

omit [DecidableEq X] [SampleableType S.Priv] [DecidableEq s.kem.SS] [SampleableType K] in
/-- A draw after a prefix of a channel program, drawn first. -/
theorem runD_swap {α β γ δ : Type} (p₁ : ProbComp α) (p₂ : ProbComp β)
    (m : α → β → OracleComp (advSpec SS S Tag) γ) (q : ProbComp δ)
    (f : α → β → γ → δ → OracleComp (advSpec SS S Tag) Bool) :
    𝒟[runD S Tag ((liftM p₁ : OracleComp (advSpec SS S Tag) α) >>= fun a =>
        (liftM p₂ : OracleComp (advSpec SS S Tag) β) >>= fun b => m a b >>= fun y =>
          (liftM q : OracleComp (advSpec SS S Tag) δ) >>= fun k => f a b y k)]
      = 𝒟[q >>= fun k => runD S Tag ((liftM p₁ : OracleComp (advSpec SS S Tag) α) >>= fun a =>
          (liftM p₂ : OracleComp (advSpec SS S Tag) β) >>= fun b => m a b >>= fun y =>
            f a b y k)] := by
  have h1 : ((liftM p₁ : OracleComp (advSpec SS S Tag) α) >>= fun a =>
      (liftM p₂ : OracleComp (advSpec SS S Tag) β) >>= fun b => m a b >>= fun y =>
        (liftM q : OracleComp (advSpec SS S Tag) δ) >>= fun k => f a b y k)
      = ((liftM p₁ : OracleComp (advSpec SS S Tag) α) >>= fun a =>
          (liftM p₂ : OracleComp (advSpec SS S Tag) β) >>= fun b => m a b >>= fun y =>
            pure (a, b, y)) >>= fun t =>
          (liftM q : OracleComp (advSpec SS S Tag) δ) >>= fun k => f t.1 t.2.1 t.2.2 k := by
    simp only [bind_assoc, pure_bind]
  have h2 : ∀ k, ((liftM p₁ : OracleComp (advSpec SS S Tag) α) >>= fun a =>
      (liftM p₂ : OracleComp (advSpec SS S Tag) β) >>= fun b => m a b >>= fun y => f a b y k)
      = ((liftM p₁ : OracleComp (advSpec SS S Tag) α) >>= fun a =>
          (liftM p₂ : OracleComp (advSpec SS S Tag) β) >>= fun b => m a b >>= fun y =>
            pure (a, b, y)) >>= fun t => f t.1 t.2.1 t.2.2 k := by
    intro k
    simp only [bind_assoc, pure_bind]
  unfold runD
  rw [h1]
  simp only [h2]
  exact AnoROM.evalDist_run'_bind_liftM_swap _ _ _ _

omit [DecidableEq SS] in
/-- The ideal game paying receiver `b`, with the opening's oracle sampled inside: the opening's
fresh tweak and view tag and the channel key are independent draws. -/
theorem ideal_prog (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) (b : Bool) :
    (simulateQ innerSecond (chalIdeal (preK s S Tag A b) (fun z => postO s S Tag F A n z.1))).run' ∅
      = (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv) >>= fun sp₀ =>
        (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv) >>= fun sp₁ =>
          openPre s S Tag A b (S.pub sp₀) (S.pub sp₁) >>= fun y =>
            (liftM ($ᵗ K) : OracleComp (advSpec SS S Tag) K) >>= fun k =>
              tailC s S Tag A n (derReal S Tag F k) (S.pub (if b then sp₁ else sp₀))
                (if b then S.pub sp₁ else S.pub sp₀) y := by
  rw [StateT.run'_eq]
  cases b <;>
  simp only [chalIdeal, preK, openPre, simulateQ_bind, StateT.run_bind, liftV_second,
    bind_map_left, map_bind, bind_assoc, pure_bind,
    SampleableType.uniformSample_prod_eq_bind, liftM_bind, liftM_pure, inner_postO, ↓reduceIte,
    Bool.false_eq_true]

/-- **The ideal game is a channel game.** The game paying receiver `b` with the opening's
derivations fresh is, in distribution, the channel game of `chanOf A b b` on a uniform channel key
`k`: the channel key is drawn with the opening's fresh tweak and view tag, independent of the rest,
and can be drawn first. -/
theorem ideal_chan (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) (b : Bool) :
    𝒟[runN (chalIdeal (preK s S Tag A b) (fun z => postO s S Tag F A n z.1))]
      = 𝒟[UnlinkChannel.realExp S Tag F (chanOf s S Tag A b b) n b] := by
  have h : runN (chalIdeal (preK s S Tag A b) (fun z => postO s S Tag F A n z.1))
      = runD S Tag ((simulateQ innerSecond
          (chalIdeal (preK s S Tag A b) (fun z => postO s S Tag F A n z.1))).run' ∅) := rfl
  rw [h, ideal_prog, runD_swap]
  unfold UnlinkChannel.realExp
  simp only [exp_chanOf]

end Ideal

/-! ## The channel adversary's derivation queries -/

section ChanBound

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) {K X SS : Type}
  [SampleableType (S.Tweak × Tag)] [DecidableEq s.kem.SS] [SampleableType K]

/-- `chanOf A b c`'s first phase asks the derivation oracle as often as the adversary's first two
phases ask it. -/
theorem chanOf_pre_bound (A : OpenChanAdversary s S Tag K X SS) (b c : Bool) (qD₀ qD₁ : ℕ)
    (hpre : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => isChan t = true) qD₀)
    (hpost : ∀ st ct tag P, IsQueryBoundP (A.post st ct tag P) (fun t => isChan t = true) qD₁)
    (P₀ P₁ : S.Pub) :
    IsQueryBoundP ((chanOf s S Tag A b c).pre P₀ P₁) (fun t => isDerive t = true) (qD₀ + qD₁) := by
  refine (isQueryBoundP_congr_pred isDerive_iff).mpr ?_
  refine isQueryBoundP_bind (n := qD₀) (m := qD₁) ?_ fun y _ =>
    innerSecond_bound _ qD₁ (hpost _ _ _ _) _
  unfold openPre
  exact (isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun _ _ =>
    isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun _ _ =>
    isQueryBoundP_bind (innerSecond_bound _ qD₀ (hpre _ _) _) fun _ _ =>
    isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun _ _ =>
    isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by omega)

/-- `chanOf A b c`'s step `i` asks the derivation oracle as often as the adversary's step `i`. -/
theorem chanOf_step_bound (A : OpenChanAdversary s S Tag K X SS) (b c : Bool) (qDs : ℕ → ℕ)
    (hstep : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => isChan t = true) (qDs i))
    (i : ℕ) (st : (chanOf s S Tag A b c).State) (tag : Tag) (P : S.Pub) :
    IsQueryBoundP ((chanOf s S Tag A b c).step i st tag P) (fun t => isDerive t = true) (qDs i) :=
  (isQueryBoundP_congr_pred isDerive_iff).mpr (innerSecond_bound _ _ (hstep _ _ _ _) _)

/-- `chanOf A b c`'s guess asks the derivation oracle as often as the adversary's guess. -/
theorem chanOf_guess_bound (A : OpenChanAdversary s S Tag K X SS) (b c : Bool) (qDg : ℕ)
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isChan t = true) qDg)
    (st : (chanOf s S Tag A b c).State) :
    IsQueryBoundP ((chanOf s S Tag A b c).guess st) (fun t => isDerive t = true) qDg := by
  refine (isQueryBoundP_congr_pred isDerive_iff).mpr ?_
  change IsQueryBoundP ((simulateQ innerSecond (A.guess st.1)).run' st.2) _ qDg
  rw [StateT.run'_eq]
  exact (isQueryBoundP_map_iff _ _ _).2 (innerSecond_bound _ _ (hguess _) _)

end ChanBound

/-! ## Hop 4: the spending keys hidden by the tweak -/

section Tweak

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) {K X SS : Type} [DecidableEq X]
  [SampleableType S.Priv] [DecidableEq SS] [SampleableType (S.Tweak × Tag)]
  [DecidableEq s.kem.SS] [SampleableType K]

omit [SampleableType S.Priv] in
/-- Under `TweakHides`, the channel game after an opening with a fresh tweak and view tag has one
distribution whichever spending key the opening's stealth key is built from. -/
theorem tailC_tweak (hT : TweakHides S Tag) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (der : ℕ → X → OracleComp (advSpec SS S Tag) (S.Tweak × Tag)) (P Q Q' : S.Pub)
    (z : A.State × (openSpec s S Tag K).QueryCache) (ct : s.kem.CT)
    (c : (chanSpec SS S Tag).QueryCache) :
    𝒟[$ᵗ (S.Tweak × Tag) >>= fun d =>
        (simulateQ (chanSpec SS S Tag).romImpl (tailC s S Tag A n der P Q (z, ct, d))).run' c]
      = 𝒟[$ᵗ (S.Tweak × Tag) >>= fun d =>
        (simulateQ (chanSpec SS S Tag).romImpl
          (tailC s S Tag A n der P Q' (z, ct, d))).run' c] := by
  have h := ((hT Q Q').bind_left fun e : Tag × S.Pub =>
    (simulateQ (chanSpec SS S Tag).romImpl ((simulateQ innerSecond (A.post z.1 ct e.1 e.2)).run z.2
      >>= fun st => loop (UnlinkChannel.pay S Tag (chanPick s S Tag A) (chanStep s S Tag A) der P)
        0 n (st, []) >>= fun w => chanGuess s S Tag A w.1)).run' c).evalDist_eq
  simpa only [bind_map_left, tailC] using h

/-- The opening's stealth key moved to receiver 0's spending key: equal in distribution under
`TweakHides`. -/
theorem tweak_open (hT : TweakHides S Tag) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (b c b' : Bool) (der : ℕ → X → OracleComp (advSpec SS S Tag) (S.Tweak × Tag)) :
    𝒟[runD S Tag (exp S Tag (chanOf s S Tag A b c) n der b')]
      = 𝒟[runD S Tag (exp S Tag (chanOf s S Tag A b false) n der b')] := by
  rw [exp_chanOf, exp_chanOf]
  unfold runD openPre
  simp only [bind_assoc, pure_bind]
  refine UnlinkROM.rom_congr _ _ _ _ fun sp₀ c₁ => UnlinkROM.rom_congr _ _ _ _ fun sp₁ c₂ =>
    UnlinkROM.rom_congr _ _ _ _ fun kp₀ c₃ => UnlinkROM.rom_congr _ _ _ _ fun kp₁ c₄ =>
    UnlinkROM.rom_congr _ _ _ _ fun z c₅ => UnlinkROM.rom_congr _ _ _ _ fun e c₆ => ?_
  rw [AnoROM.run'_liftM_bind, AnoROM.run'_liftM_bind]
  exact tailC_tweak s S Tag hT A n der _ _ _ z e.1 c₆

/-- **Hop 4.** With fresh derivations throughout, the game paying receiver `b` is, in
distribution, the game with the opening's stealth key and every channel stealth key built from
receiver 0's spending key: only the opening's ciphertext still depends on `b`. -/
theorem hop_tweakO (hT : TweakHides S Tag) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (b : Bool) :
    𝒟[runD S Tag (exp S Tag (chanOf s S Tag A b b) n (derFD S Tag) b)]
      = 𝒟[runD S Tag (exp S Tag (chanOf s S Tag A b false) n (derFD S Tag) false)] := by
  rw [tweak_open s S Tag hT A n b b b]
  cases b
  · rfl
  · exact UnlinkChannel.hop_tweak S Tag hT (chanOf s S Tag A true false) n

end Tweak

/-! ## Hop 5: the receiver's ciphertext (ANO-CCA) -/

section Ano

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) {K X SS : Type} [DecidableEq X]
  [SampleableType S.Priv] [DecidableEq SS] [SampleableType (S.Tweak × Tag)]
  [DecidableEq s.kem.SS] [SampleableType K]

/-- The ANO-CCA reduction. It draws both spending keys, runs the adversary's first phase on its two
challenge keys with both oracles lazily sampled, and answers the challenge ciphertext with a fresh
view tag and receiver 0's spending key under a fresh tweak. It then runs the `n` channel payments
to receiver 0 with fresh tweaks and view tags, and the guess. It ignores the encapsulated key,
needs neither the channel key nor `F`, and makes no decapsulation query. -/
noncomputable def redAnoO (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) :
    s.kem.toScheme.ANO_CCA_Adversary where
  State := ((A.State × (openSpec s S Tag K).QueryCache) × (chanSpec SS S Tag).QueryCache) × S.Pub
  preChallenge pk₀ pk₁ := (liftM (do
    let sp₀ ← $ᵗ S.Priv
    let sp₁ ← $ᵗ S.Priv
    let z ← runO (A.pre (pk₀, S.pub sp₀) (pk₁, S.pub sp₁)) ∅ ∅
    return (z, S.pub sp₀)) :
      OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) _)
  postChallenge st ct _ := (liftM (do
    let d ← $ᵗ (S.Tweak × Tag)
    (simulateQ (chanSpec SS S Tag).romImpl
      (tailC s S Tag A n (derFD S Tag) st.2 st.2 (st.1.1, ct, d))).run' st.1.2) :
      OracleComp (unifSpec + ((Bool × s.kem.CT) →ₒ Option s.kem.SS)) Bool)

/-- The reduction's fixed-bit ANO-CCA experiment is the game with fresh derivations and every
stealth key built from receiver 0's spending key, its opening encapsulated to receiver `b`. -/
theorem ano_eqO (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) (b : Bool) :
    𝒟[anoExp s.kem.toScheme (redAnoO s S Tag A n) true b]
      = 𝒟[runD S Tag (exp S Tag (chanOf s S Tag A b false) n (derFD S Tag) false)] := by
  rw [exp_chanOf]
  unfold anoExp runD openPre
  simp only [redAnoO, runO, simulateQ_anoPre_liftM, simulateQ_anoPost_liftM, bind_assoc,
    pure_bind, run'_bind, OracleSpec.simulateQ_romImpl_liftM_run,
    bind_map_left, Bool.false_eq_true, ↓reduceIte]
  refine (swap_2_2 _ _ _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp₀ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun sp₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kp₀ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kp₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun z _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e _ => ?_
  exact OracleComp.evalDist_bind_const _ _

/-- **Hop 5.** The distance between the two receivers is the reduction's ANO-CCA advantage. -/
theorem hop_anoO (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) :
    𝒟[runD S Tag (exp S Tag (chanOf s S Tag A true false) n (derFD S Tag) false)].boolDist
        𝒟[runD S Tag (exp S Tag (chanOf s S Tag A false false) n (derFD S Tag) false)]
      = s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAnoO s S Tag A n) := by
  rw [ano_advantage_eq, ano_eqO, ano_eqO]

end Ano

/-! ## The bound -/

section Main

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) {K X SS : Type} [DecidableEq X]
  [SampleableType S.Priv] [DecidableEq SS] [SampleableType SS] [SampleableType (S.Tweak × Tag)]
  [DecidableEq s.kem.SS] [SampleableType K]

/-- **Real or fresh.** For either receiver, the opening and the `n` channel payments it keys are
within the IND-CCA advantage, the hidden-seed term `q_O / |SS_kem|`, the PRF term, and the
guessing term of the opening followed by `n` payments with fresh uniform tweaks and view tags.
Here `q_O = qO₀ + qO₁ + ∑ qOs + qOg` counts the adversary's opening-oracle queries and
`qD₀ + qD₁ + ∑ qDs + qDg` its channel derivation queries. -/
theorem open_real_or_fresh [Fintype s.kem.SS] [Fintype SS] (F : K → X → SS)
    (A : OpenChanAdversary s S Tag K X SS) (n : ℕ) (b : Bool)
    (qO₀ qO₁ qOg : ℕ) (qOs : ℕ → ℕ) (qD₀ qD₁ qDg : ℕ) (qDs : ℕ → ℕ)
    (hpreO : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => t.isRight = true) qO₀)
    (hpostO : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => t.isRight = true) qO₁)
    (hstepO : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => t.isRight = true) (qOs i))
    (hguessO : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qOg)
    (hpreD : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => isChan t = true) qD₀)
    (hpostD : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isChan t = true) qD₁)
    (hstepD : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => isChan t = true) (qDs i))
    (hguessD : ∀ st, IsQueryBoundP (A.guess st) (fun t => isChan t = true) qDg) :
    𝒟[runN (expO s S Tag F A n b)].boolDist
        𝒟[runD S Tag (exp S Tag (chanOf s S Tag A b b) n (derFD S Tag) b)]
      ≤ s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redIndO s S Tag F A n b)
        + ((qO₀ + qO₁ + ∑ t ∈ Finset.range n, qOs t + qOg : ℕ) : ℝ≥0∞)
            * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹
        + UnlinkChannel.prfAdvantage F (UnlinkChannel.redPRF S Tag (chanOf s S Tag A b b) n b)
        + ((∑ j ∈ Finset.range n,
            (qD₀ + qD₁ + ∑ t ∈ Finset.range n, qDs t + qDg + (n - (j + 1))) : ℕ) : ℝ≥0∞)
            * (Fintype.card SS : ℝ≥0∞)⁻¹ := by
  have h3 := chan_real_or_fresh S Tag F (chanOf s S Tag A b b) n (qD₀ + qD₁) qDg qDs
    (chanOf_pre_bound s S Tag A b b qD₀ qD₁ hpreD hpostD)
    (chanOf_step_bound s S Tag A b b qDs hstepD)
    (chanOf_guess_bound s S Tag A b b qDg hguessD) b
  have h2 := hop_hitO s S Tag F A n b qO₀ qO₁ qOg qOs hpreO hpostO hstepO hguessO
  have e : qO₀ + (qO₁ + ∑ t ∈ Finset.range n, qOs t + qOg)
      = qO₀ + qO₁ + ∑ t ∈ Finset.range n, qOs t + qOg := by omega
  rw [e, ideal_chan] at h2
  refine (Measure.boolDist_triangle _ 𝒟[randO s S Tag F A n b] _).trans ?_
  rw [hop_indO]
  refine (add_le_add le_rfl ((Measure.boolDist_triangle _ _ _).trans (add_le_add h2 h3))).trans
    (le_of_eq ?_)
  simp only [add_assoc]

/-- **Unlinkability of channel payments keyed by an opening.** The adversary sees both
receivers' KEM keys and spending keys, then one opening payment to the receiver a hidden bit
picks, then `n` payments on the channel whose key the opening's KEM shared secret derives, at
(label, counter) inputs of its choice. With `TweakHides`, at most
`q_O = qO₀ + qO₁ + ∑ qOs + qOg` opening-oracle queries and at most
`Q = qD₀ + qD₁ + ∑ qDs + qDg` channel derivation queries from the adversary, its advantage is
at most two IND-CCA advantages, `2 q_O / |SS_kem|`, two PRF advantages,
`(2 n Q + n (n - 1)) / |SS|`, and one ANO-CCA advantage. -/
theorem open_chan_unlinkability [Fintype s.kem.SS] [Fintype SS] (hT : TweakHides S Tag)
    (F : K → X → SS) (A : OpenChanAdversary s S Tag K X SS) (n : ℕ)
    (qO₀ qO₁ qOg : ℕ) (qOs : ℕ → ℕ) (qD₀ qD₁ qDg : ℕ) (qDs : ℕ → ℕ)
    (hpreO : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => t.isRight = true) qO₀)
    (hpostO : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => t.isRight = true) qO₁)
    (hstepO : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => t.isRight = true) (qOs i))
    (hguessO : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qOg)
    (hpreD : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => isChan t = true) qD₀)
    (hpostD : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isChan t = true) qD₁)
    (hstepD : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => isChan t = true) (qDs i))
    (hguessD : ∀ st, IsQueryBoundP (A.guess st) (fun t => isChan t = true) qDg) :
    openChanAdvantage s S Tag F A n
      ≤ s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redIndO s S Tag F A n true)
        + s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redIndO s S Tag F A n false)
        + 2 * (((qO₀ + qO₁ + ∑ t ∈ Finset.range n, qOs t + qOg : ℕ) : ℝ≥0∞)
            * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
        + UnlinkChannel.prfAdvantage F
            (UnlinkChannel.redPRF S Tag (chanOf s S Tag A true true) n true)
        + UnlinkChannel.prfAdvantage F
            (UnlinkChannel.redPRF S Tag (chanOf s S Tag A false false) n false)
        + ((2 * (n * (qD₀ + qD₁ + ∑ t ∈ Finset.range n, qDs t + qDg)) + n * (n - 1) : ℕ) :
            ℝ≥0∞) * (Fintype.card SS : ℝ≥0∞)⁻¹
        + s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAnoO s S Tag A n) := by
  set Q := qD₀ + qD₁ + ∑ t ∈ Finset.range n, qDs t + qDg
  have h1 := open_real_or_fresh s S Tag F A n true qO₀ qO₁ qOg qOs qD₀ qD₁ qDg qDs
    hpreO hpostO hstepO hguessO hpreD hpostD hstepD hguessD
  have h0 := open_real_or_fresh s S Tag F A n false qO₀ qO₁ qOg qOs qD₀ qD₁ qDg qDs
    hpreO hpostO hstepO hguessO hpreD hpostD hstepD hguessD
  have hs : ∑ j ∈ Finset.range n,
      (qD₀ + qD₁ + ∑ t ∈ Finset.range n, qDs t + qDg + (n - (j + 1)))
        = ∑ j ∈ Finset.range n, (Q + (n - (j + 1))) := rfl
  rw [hs, hop_tweakO s S Tag hT A n true] at h1
  rw [hs, hop_tweakO s S Tag hT A n false] at h0
  have ha := hop_anoO s S Tag A n
  rw [openChanAdvantage_eq, ← guess_sum Q n, Nat.cast_mul, Nat.cast_ofNat]
  refine (Measure.boolDist_triangle _
    𝒟[runD S Tag (exp S Tag (chanOf s S Tag A true false) n (derFD S Tag) false)] _).trans ?_
  refine (add_le_add h1 ((Measure.boolDist_triangle _
    𝒟[runD S Tag (exp S Tag (chanOf s S Tag A false false) n (derFD S Tag) false)] _).trans
      (add_le_add ha.le ((Measure.boolDist_comm _ _).trans_le h0)))).trans (le_of_eq ?_)
  ring

end Main

end UnlinkChannelOpen

end PQSAP
