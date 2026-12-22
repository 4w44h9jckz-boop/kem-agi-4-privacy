/-
Privacy/UnlinkabilityChannel.lean -- receiver unlinkability for `n` payments on a pairwise
channel whose key is already established (PLAN 11.6).

The construction. A sender and a receiver who share a channel key `k` pay each other without a
KEM ciphertext (the pairwise channels of the public repository pq-stealth-scheme5-public, and
"Pairwise seeds" in background/pq-privacy-kit.md). In those drafts the key is a second output of
the opening payment's hybrid combiner, SHA3-256 under "pq-stealth/pairwise/v1" over the same six
inputs as the opening's payment secret. Memo number `c` on the channel (counters start at 1;
counter 0 is the opening payment's slot) takes the stream secret `ss`, SHA-256 under the stream
label "pq-stealth/pairwise-payment/v1" over `k` and `c`. From `ss` it derives the tweak,
SHA-256 under "pq-stealth/offset/v1", and a one-byte view tag, a separate digest under
"pq-stealth/view-tag/v1". The stealth key is the receiver's spending key tweaked. Here the
stream secret is `F k x` for an abstract PRF `F : K → X → SS`, `x` standing for the label and
counter, and the two derivations are one random oracle `SS →ₒ (S.Tweak × Tag)` (`chanSpec`), as
`deriveSpec` models them for a payment with a KEM.

The game (`chanGame`). The channel key `k` is uniform and independent of the rest. The adversary
sees both receivers' spending keys, then `n` payments on the channel to the receiver a hidden bit
picks. Each payment is at an input `x` (label and counter) the adversary names from its state
(`pick`); a payment at an input already used is refused and leaves the state unchanged, as a
sender never reuses a counter. The adversary sees each accepted payment's view tag and stealth
key in turn (`step`, told the payment's index), may query the derivation oracle in every phase,
and guesses the bit. The advantage is the game's Boolean bias (`chanAdvantage`).

The proof, for the game paying receiver `b` (`realExp b`), has three hops.

1. `F k` is replaced by a lazily sampled random function (`hop_prf`, the PRF term). The reduction
   `redPRF b` draws both spending keys, runs the adversary with the derivation oracle lazily
   sampled, and reads each payment's stream secret from its own oracle. The inputs are distinct,
   so the random function gives each payment a fresh uniform secret (`rf_loop`), and the game
   becomes `exp derFS b` (`chan_real_or_random`).
2. The payments' derivations are made fresh one payment at a time. Hybrid `j` (`hyb`) draws the
   tweak and view tag of the payments before `j` uniformly (`derFD`). Step `j` (`hs_le`) is
   VCVio's hidden-seed lemma with payment `j`'s secret as the seed. Hybrid `j` averaged over that
   secret is the real game of the program `hsJ` (`hyb_avg`, `hs_real`), and hybrid `j + 1` is its
   ideal game (`hs_ideal`, `hyb_succ`). `hsJ` asks the derivation oracle at most
   `Q + (n - (j + 1))` times (`hsJ_bound`), the adversary's `Q = q₀ + ∑_{j < n} qs j + qg` and
   one for each later payment, whose secret is part of the program. The steps sum to
   `(n Q + n (n - 1) / 2) / |SS|` for each bit (`hop_fresh`, `guess_sum`).
3. With fresh tweaks and view tags, `TweakHides` makes the games paying the two receivers equal
   in distribution (`hop_tweak`).

PROVED (`chan_unlinkability`), with `TweakHides` and the adversary's query bounds, and nothing
else:

  chanAdvantage F A n ≤ PRF(redPRF A n true) + PRF(redPRF A n false)
                          + (2 n Q + n (n - 1)) / |SS|

where `PRF` is `prfAdvantage F`, the distance between a distinguisher with the oracle `F k` for a
uniform `k` and the same distinguisher with a lazily sampled random function. The PRF term
appears once for the channel, whatever `n` is, and there is no KEM term. With `q = Q + n`, the
adversary's derivation queries and the game's own `n`, the bound is at most
`PRF + PRF + 2 n q / |SS|` (`chan_unlinkability_le`). For either receiver, the `n` payments are
within the PRF term and `(n Q + n (n - 1) / 2) / |SS|` of `n` payments with fresh uniform tweaks
and view tags to the same spending key (`chan_real_or_fresh`), and the receiver drops out by
`TweakHides`.

How the bound differs from the claim. The claim's guessing term is `2 n q / |S|` for `q`
derivation queries. Read with `q` counting the adversary's derivation queries alone, the proof
here gives `n (n - 1) / |SS|` more. Step `j` of the hybrid charges the derivation queries of the
later payments too, because their secrets are drawn inside the program to which the step
applies VCVio's hidden-seed lemma, and that lemma takes one seed, encoded injectively. The extra
term is the chance that two of the channel's own secrets collide. Read with `q` counting the
game's `n` derivations as well, as `UnlinkabilityMulti.lean` counts the payments its reductions
compute, the claim's bound holds as stated (`chan_unlinkability_le`). Whether `2 n Q / |SS|`
alone suffices is not settled here.

The tweak's range. The drafts accept the tweak's digest only if `0 < t < N` and otherwise skip
the counter, so a deployed tweak is uniform on `[1, N - 1]`. `TweakHides` holds for a tweak
uniform on `ZMod N` (`tweakHides_of_transitive`) and fails by statistical distance `1 / (N - 1)`
for a tweak uniform on `[1, N - 1]`. For a deployed channel the last hop would cost at most
`n / (N - 1)` more, `1 / (N - 1)` per payment; that variant is not proved here.

PROVED (`romPrf_le`) for the PRF term with SHA-256 as a random oracle. With the hash a random
oracle `(K × X) →ₒ SS`, `H(k, ·)` for a uniform `k` is a PRF against a distinguisher that also
queries the hash, with advantage (`romPrfAdvantage`) at most `qH / |K|` for `qH` hash queries.
This is VCVio's hidden-seed lemma with `k` as the seed and `(k, x)` as the encoding of `x`.

NOT PROVED: the channel game in the random oracle model, with the adversary given the hash beside
the derivation oracle. There the reduction `redPRF` would pass the adversary's hash queries
through and `romPrf_le` would bound each PRF term by `qH / |K|`, but hops 2 and 3 are proved here
for an adversary without the hash, and moving the hash into the adversary's state is not done.
The channel key derived from the opening payment by the suite's KEM, with the opening's
one-payment unlinkability terms added, is proved in `UnlinkabilityChannelOpen.lean`
(`UnlinkChannelOpen.open_chan_unlinkability`), with the opening's and the channel's derivations
as two separate oracles. Also not proved: the deployed tweak range; an adversary with a scanning
oracle; and the quantum random oracle model.
-/
import Privacy.UnlinkabilityMulti

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace UnlinkChannel

/-! ## A loop over the payments -/

section Loop

variable {m : Type → Type} [Monad m] {σ : Type}

/-- Steps `j, ..., j + k - 1` of `f`, from the state `w`. -/
def loop (f : ℕ → σ → m σ) : ℕ → ℕ → σ → m σ
  | _, 0, w => pure w
  | j, k + 1, w => f j w >>= loop f (j + 1) k

theorem loop_zero (f : ℕ → σ → m σ) (j : ℕ) (w : σ) : loop f j 0 w = pure w := rfl

theorem loop_succ (f : ℕ → σ → m σ) (j k : ℕ) (w : σ) :
    loop f j (k + 1) w = f j w >>= loop f (j + 1) k := rfl

/-- The loop depends on the steps only at the indices it runs. -/
theorem loop_congr (f g : ℕ → σ → m σ) (k : ℕ) : ∀ (j : ℕ),
    (∀ t, j ≤ t → t < j + k → f t = g t) → ∀ w, loop f j k w = loop g j k w := by
  induction k with
  | zero => intro j _ w; rfl
  | succ k ih =>
    intro j h w
    rw [loop_succ, loop_succ, h j le_rfl (by omega)]
    exact bind_congr fun w' => ih (j + 1) (fun t h1 h2 => h t (by omega) (by omega)) w'

variable [LawfulMonad m]

/-- The loop over `k₁ + k₂` steps is the loop over the first `k₁`, then over the rest. -/
theorem loop_add (f : ℕ → σ → m σ) (k₁ k₂ : ℕ) : ∀ (j : ℕ) (w : σ),
    loop f j (k₁ + k₂) w = loop f j k₁ w >>= loop f (j + k₁) k₂ := by
  induction k₁ with
  | zero => intro j w; simp [loop_zero]
  | succ k ih =>
    intro j w
    rw [show k + 1 + k₂ = (k + k₂) + 1 by omega, loop_succ, loop_succ, bind_assoc]
    refine bind_congr fun w' => ?_
    rw [ih, show j + 1 + k = j + (k + 1) by omega]

/-- The loop over `n` steps split at step `i < n`. -/
theorem loop_split (f : ℕ → σ → m σ) {n i : ℕ} (h : i < n) (w : σ) :
    loop f 0 n w = loop f 0 i w >>= fun w => f i w >>= loop f (i + 1) (n - (i + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + (k + 1) := ⟨n - (i + 1), by omega⟩
  rw [loop_add, show i + (k + 1) - (i + 1) = k by omega, zero_add]
  rfl

end Loop

/-- Simulating a loop simulates each step. -/
theorem simulateQ_loop {ι : Type} {spec : OracleSpec ι} {r : Type → Type} [Monad r]
    [LawfulMonad r] (impl : QueryImpl spec r) {σ : Type} (f : ℕ → σ → OracleComp spec σ)
    (k : ℕ) : ∀ (j : ℕ) (w : σ),
    simulateQ impl (loop f j k w) = loop (fun i w => simulateQ impl (f i w)) j k w := by
  induction k with
  | zero => intro j w; simp [loop_zero]
  | succ k ih => intro j w; simp [loop_succ, simulateQ_bind, ih]

/-- A loop whose step `i` makes at most `c i` counted queries makes at most the sum over the
steps it runs. -/
theorem loop_bound {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p] {σ : Type}
    (f : ℕ → σ → OracleComp spec σ) (c : ℕ → ℕ) (h : ∀ i w, IsQueryBoundP (f i w) p (c i))
    (k : ℕ) : ∀ (j : ℕ) (w : σ),
    IsQueryBoundP (loop f j k w) p (∑ t ∈ Finset.range k, c (j + t)) := by
  induction k with
  | zero => intro j w; exact isQueryBoundP_pure _ _ _
  | succ k ih =>
    intro j w
    rw [loop_succ, Finset.sum_range_succ']
    refine (isQueryBoundP_bind (h j w) fun w' _ => ih (j + 1) w').mono (le_of_eq ?_)
    rw [add_zero, add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun t _ => by
      rw [show j + 1 + t = j + (t + 1) by omega])

/-! ## A payment on the channel -/

section Pay

variable (S : SpendScheme) (Tag : Type) {X : Type} [DecidableEq X] {σ : Type}

/-- Payment `i` to the receiver with spending key `P`. The adversary's state names the payment's
input `x`, a stream label and counter (`pick`). An input already used is refused: the state is
unchanged. Otherwise `der i x` gives the payment's tweak and view tag, the adversary sees the view
tag and the stealth key `S.tweakPub P tweak` (`step`), and `x` joins the used inputs. -/
def pay {m : Type → Type} [Monad m] (pick : ℕ → σ → X) (step : ℕ → σ → Tag → S.Pub → m σ)
    (der : ℕ → X → m (S.Tweak × Tag)) (P : S.Pub) (i : ℕ) (w : σ × List X) : m (σ × List X) :=
  if pick i w.1 ∈ w.2 then pure w else do
    let d ← der i (pick i w.1)
    let st ← step i w.1 d.2 (S.tweakPub P d.1)
    pure (st, pick i w.1 :: w.2)

/-- Simulating a payment simulates its derivation and the adversary's step. -/
theorem simulateQ_pay {ι : Type} {spec : OracleSpec ι} {r : Type → Type} [Monad r]
    [LawfulMonad r] (impl : QueryImpl spec r) (pick : ℕ → σ → X)
    (step : ℕ → σ → Tag → S.Pub → OracleComp spec σ)
    (der : ℕ → X → OracleComp spec (S.Tweak × Tag)) (P : S.Pub) (i : ℕ) (w : σ × List X) :
    simulateQ impl (pay S Tag pick step der P i w)
      = pay S Tag pick (fun i st tag P => simulateQ impl (step i st tag P))
          (fun i x => simulateQ impl (der i x)) P i w := by
  unfold pay
  split_ifs <;> simp [simulateQ_bind]

/-- A payment reads its derivations only at its own index. -/
theorem pay_congr {m : Type → Type} [Monad m] (pick : ℕ → σ → X)
    (step : ℕ → σ → Tag → S.Pub → m σ) (der der' : ℕ → X → m (S.Tweak × Tag)) (P : S.Pub)
    (i : ℕ) (h : ∀ x, der i x = der' i x) (w : σ × List X) :
    pay S Tag pick step der P i w = pay S Tag pick step der' P i w := by
  unfold pay
  rw [h]

/-- A payment whose derivations make at most `cd` counted queries and whose step makes at most
`cs` makes at most `cd + cs`. -/
theorem pay_bound {ι : Type} {spec : OracleSpec ι} {p : ι → Prop} [DecidablePred p]
    (pick : ℕ → σ → X) (step : ℕ → σ → Tag → S.Pub → OracleComp spec σ)
    (der : ℕ → X → OracleComp spec (S.Tweak × Tag)) (P : S.Pub) (i cd cs : ℕ)
    (hd : ∀ x, IsQueryBoundP (der i x) p cd) (hs : ∀ st tag P, IsQueryBoundP (step i st tag P) p cs)
    (w : σ × List X) : IsQueryBoundP (pay S Tag pick step der P i w) p (cd + cs) := by
  unfold pay
  split_ifs
  · exact isQueryBoundP_pure _ _ _
  · exact (isQueryBoundP_bind (hd _) fun d _ => isQueryBoundP_bind (hs _ _ _) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono le_rfl

end Pay

/-! ## The game -/

section Game

variable (S : SpendScheme) (Tag : Type)

/-- The derivations as one random oracle on the stream secrets: the tweak and the view tag,
read at a payment's secret as `deriveSpec` reads them at a KEM's shared secret. -/
abbrev chanSpec (SS : Type) (S : SpendScheme) (Tag : Type) := SS →ₒ (S.Tweak × Tag)

/-- The adversary's oracles: coins and the derivation oracle. -/
abbrev advSpec (SS : Type) (S : SpendScheme) (Tag : Type) := unifSpec + chanSpec SS S Tag

/-- An adversary against a channel: it sees both receivers' spending keys (`pre`), names the
input of each payment from its state (`pick`), sees each accepted payment's view tag and stealth
key in turn, told its index (`step`), and guesses the receiver (`guess`). Every phase may query
the derivation oracle. Naming the input from the state loses nothing: the adversary computes its
next input at the end of the previous phase and keeps it in the state. -/
structure ChanAdversary (X SS : Type) (S : SpendScheme) (Tag : Type) where
  State : Type
  pre : S.Pub → S.Pub → OracleComp (advSpec SS S Tag) State
  pick : ℕ → State → X
  step : ℕ → State → Tag → S.Pub → OracleComp (advSpec SS S Tag) State
  guess : State → OracleComp (advSpec SS S Tag) Bool

variable {K X SS : Type} [DecidableEq X] [SampleableType K] [SampleableType S.Priv]

/-- The channel's derivations: payment `i` at input `x` reads the derivation oracle at the stream
secret `F k x`. -/
def derReal (F : K → X → SS) (k : K) (_ : ℕ) (x : X) :
    OracleComp (advSpec SS S Tag) (S.Tweak × Tag) :=
  query (spec := advSpec SS S Tag) (.inr (F k x))

/-- Unlinkability on a channel: a uniform channel key `k`, two receivers, a hidden bit picking
the one paid, `n` payments to it at inputs the adversary names, each refused if its input was
used, and the adversary's guess. -/
noncomputable def chanGame (F : K → X → SS) (A : ChanAdversary X SS S Tag) (n : ℕ) :
    OracleComp (advSpec SS S Tag) Bool := do
  let k ← (liftM ($ᵗ K) : OracleComp (advSpec SS S Tag) K)
  let sp₀ ← (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let sp₁ ← (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let st ← A.pre (S.pub sp₀) (S.pub sp₁)
  let b ← (liftM ($ᵗ Bool) : OracleComp (advSpec SS S Tag) Bool)
  let w ← loop (pay S Tag A.pick A.step (derReal S Tag F k) (S.pub (if b then sp₁ else sp₀))) 0 n
    (st, [])
  let b' ← A.guess w.1
  return (b == b')

/-- The game with receiver `b` paid and the payments' derivations given by `der`. -/
noncomputable def exp (A : ChanAdversary X SS S Tag) (n : ℕ)
    (der : ℕ → X → OracleComp (advSpec SS S Tag) (S.Tweak × Tag)) (b : Bool) :
    OracleComp (advSpec SS S Tag) Bool := do
  let sp₀ ← (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let sp₁ ← (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let st ← A.pre (S.pub sp₀) (S.pub sp₁)
  let w ← loop (pay S Tag A.pick A.step der (S.pub (if b then sp₁ else sp₀))) 0 n (st, [])
  A.guess w.1

variable [DecidableEq SS] [SampleableType (S.Tweak × Tag)]

/-- The channel advantage, the Boolean bias of the game under VCVio's random-oracle runtime. -/
noncomputable def chanAdvantage (F : K → X → SS) (A : ChanAdversary X SS S Tag) (n : ℕ) :
    ℝ≥0∞ :=
  ((ProbCompRuntime.rom (chanSpec SS S Tag)).evalDist (chanGame S Tag F A n)).boolBias

/-- A program run with the derivation oracle lazily sampled from the empty cache. -/
noncomputable def runD {α : Type} (oa : OracleComp (advSpec SS S Tag) α) : ProbComp α :=
  (simulateQ (chanSpec SS S Tag).romImpl oa).run' ∅

/-- The game with receiver `b` paid on a uniform channel key. -/
noncomputable def realExp (F : K → X → SS) (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    ProbComp Bool := do
  let k ← $ᵗ K
  runD S Tag (exp S Tag A n (derReal S Tag F k) b)

theorem chanAdvantage_eq (F : K → X → SS) (A : ChanAdversary X SS S Tag) (n : ℕ) :
    chanAdvantage S Tag F A n
      = 𝒟[realExp S Tag F A n true].boolDist 𝒟[realExp S Tag F A n false] := by
  unfold chanAdvantage
  have hg : chanGame S Tag F A n = (do
      let k ← (liftM ($ᵗ K) : OracleComp (advSpec SS S Tag) K)
      let sp₀ ← (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
      let sp₁ ← (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
      let st ← A.pre (S.pub sp₀) (S.pub sp₁)
      return (k, sp₀, sp₁, st)) >>= fun a =>
        (liftM ($ᵗ Bool) : OracleComp (advSpec SS S Tag) Bool) >>= fun b =>
          (do
            let w ← loop (pay S Tag A.pick A.step (derReal S Tag F a.1)
              (S.pub (if b then a.2.2.1 else a.2.1))) 0 n (a.2.2.2, [])
            A.guess w.1) >>= fun b' => pure (b == b') := by
    simp only [chanGame, bind_assoc, pure_bind]
  have hr : ∀ b : Bool, (ProbCompRuntime.rom (chanSpec SS S Tag)).evalDist ((do
      let k ← (liftM ($ᵗ K) : OracleComp (advSpec SS S Tag) K)
      let sp₀ ← (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
      let sp₁ ← (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
      let st ← A.pre (S.pub sp₀) (S.pub sp₁)
      return (k, sp₀, sp₁, st)) >>= fun a => do
        let w ← loop (pay S Tag A.pick A.step (derReal S Tag F a.1)
          (S.pub (if b then a.2.2.1 else a.2.1))) 0 n (a.2.2.2, [])
        A.guess w.1) = 𝒟[realExp S Tag F A n b] := by
    intro b
    rw [ProbCompRuntime.rom_evalDist]
    simp only [bind_assoc, pure_bind]
    rw [AnoROM.run'_liftM_bind]
    rfl
  rw [hg, AnoROM.boolBias_coin, hr, hr]

end Game

/-! ## Hop 1: the channel's secrets replaced by a random function (PRF) -/

section PRF

variable (S : SpendScheme) (Tag : Type) {K X SS : Type} [DecidableEq X] [SampleableType K]
  [SampleableType S.Priv] [DecidableEq SS] [SampleableType SS] [SampleableType (S.Tweak × Tag)]

/-- The PRF's real oracle on key `k`: coins pass through, and an input `x` is answered by
`F k x`. -/
def prfImpl (F : K → X → SS) (k : K) : QueryImpl (unifSpec + (X →ₒ SS)) ProbComp :=
  QueryImpl.id' unifSpec + (fun x => (pure (F k x) : ProbComp SS) : QueryImpl (X →ₒ SS) ProbComp)

/-- The PRF advantage of a distinguisher `B` with coins and an oracle `X →ₒ SS`: the distance
between `B` with the oracle `F k` for a uniform key `k` and `B` with a uniform random function,
sampled lazily. This is VCVio's `PRFScheme.prfAdvantage` for the scheme with uniform keys and
evaluation `F`. -/
noncomputable def prfAdvantage (F : K → X → SS)
    (B : OracleComp (unifSpec + (X →ₒ SS)) Bool) : ℝ≥0∞ :=
  𝒟[do let k ← $ᵗ K; simulateQ (prfImpl F k) B].boolDist
    𝒟[(simulateQ (X →ₒ SS).romImpl B).run' ∅]

omit [SampleableType K] [DecidableEq X] [DecidableEq SS] [SampleableType SS] in
theorem prfImpl_liftM (F : K → X → SS) (k : K) {α : Type} (p : ProbComp α) :
    simulateQ (prfImpl F k) (liftM p : OracleComp (unifSpec + (X →ₒ SS)) α) = p := by
  rw [prfImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_id']

/-- The game's world with the channel's secrets as an oracle: coins, the derivation oracle, and
the oracle `X →ₒ SS` that gives a payment's stream secret. -/
abbrev bodySpec (X SS : Type) (S : SpendScheme) (Tag : Type) :=
  UnlinkROM.VSpec SS (S.Tweak × Tag) X SS

/-- A payment's derivations in the body: its stream secret from the oracle `X →ₒ SS`, then the
derivation oracle at that secret. -/
def derB (_ : ℕ) (x : X) : OracleComp (bodySpec X SS S Tag) (S.Tweak × Tag) := do
  let s ← (query (spec := bodySpec X SS S Tag) (.inr x) : OracleComp (bodySpec X SS S Tag) SS)
  query (spec := bodySpec X SS S Tag) (.inl (.inr s))

/-- The game with receiver `b` paid, the stream secrets read from the oracle `X →ₒ SS`. -/
noncomputable def body (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    OracleComp (bodySpec X SS S Tag) Bool := do
  let sp₀ ← UnlinkROM.liftV (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let sp₁ ← UnlinkROM.liftV (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let st ← UnlinkROM.liftV (A.pre (S.pub sp₀) (S.pub sp₁))
  let w ← loop (pay S Tag A.pick (fun i st tag P => UnlinkROM.liftV (A.step i st tag P))
    (derB S Tag) (S.pub (if b then sp₁ else sp₀))) 0 n (st, [])
  UnlinkROM.liftV (A.guess w.1)

/-- The reduction to the PRF for receiver `b`: it draws both spending keys, runs the adversary
with the derivation oracle lazily sampled, and pays receiver `b` with each payment's stream secret
read from its own oracle. -/
noncomputable def redPRF (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    OracleComp (unifSpec + (X →ₒ SS)) Bool :=
  (simulateQ UnlinkROM.innerFirst (body S Tag A n b)).run' ∅

/-- The body's stream secrets answered by `F k`. -/
def derF (F : K → X → SS) (k : K) :
    QueryImpl (bodySpec X SS S Tag) (OracleComp (advSpec SS S Tag)) := fun
  | .inl t => query (spec := advSpec SS S Tag) t
  | .inr x => pure (F k x)

omit [SampleableType K] [SampleableType S.Priv] [SampleableType SS] [DecidableEq X] in
/-- Answering the secrets by `F k` outside the derivation oracle's simulation is answering them
inside it. -/
theorem prfReal_run (F : K → X → SS) (k : K) {α : Type} (Y : OracleComp (bodySpec X SS S Tag) α)
    (c : (chanSpec SS S Tag).QueryCache) :
    simulateQ (prfImpl F k) ((simulateQ UnlinkROM.innerFirst Y).run c)
      = (simulateQ (chanSpec SS S Tag).romImpl (simulateQ (derF S Tag F k) Y)).run c := by
  induction Y using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t f ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind] at ih ⊢
    rcases t with (n | s) | x
    · have h1 : (simulateQ (UnlinkROM.innerFirst (D₁ := SS) (R₁ := S.Tweak × Tag))
          (query (spec := bodySpec X SS S Tag) (.inl (.inl n)) :
            OracleComp (bodySpec X SS S Tag) _)).run c
          = (fun u => (u, c)) <$> (query (spec := unifSpec + (X →ₒ SS)) (.inl n) :
            OracleComp (unifSpec + (X →ₒ SS)) _) := by
        erw [simulateQ_spec_query]
        simp [UnlinkROM.innerFirst, QueryImpl.add, StateT.run_lift, bind_pure_comp]
      have h2 : simulateQ (prfImpl F k) ((fun u => (u, c)) <$>
          (query (spec := unifSpec + (X →ₒ SS)) (.inl n) : OracleComp (unifSpec + (X →ₒ SS)) _))
          = (fun u => (u, c)) <$> (unifSpec.query n : ProbComp _) := by
        rw [simulateQ_map]
        erw [simulateQ_spec_query]
        rfl
      have h3 : (simulateQ (chanSpec SS S Tag).romImpl (derF S Tag F k (.inl (.inl n)))).run c
          = (fun u => (u, c)) <$> (unifSpec.query n : ProbComp _) := by
        change (simulateQ (chanSpec SS S Tag).romImpl
          (query (spec := advSpec SS S Tag) (.inl n))).run c = _
        erw [simulateQ_spec_query]
        change (unifFwdImpl (chanSpec SS S Tag) n).run c = _
        rw [unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM, bind_pure_comp]
        rfl
      erw [h1]
      rw [h2, h3, bind_map_left, bind_map_left]
      exact bind_congr fun u => ih u c
    · have h1 : (UnlinkROM.innerFirst (D₂ := X) (R₂ := SS)
          (Sum.inl (Sum.inr s) : (bodySpec X SS S Tag).Domain)).run c
          = (liftM (((chanSpec SS S Tag).randomOracle s).run c) :
            OracleComp (unifSpec + (X →ₒ SS)) _) := rfl
      have h3 : (simulateQ (chanSpec SS S Tag).romImpl (derF S Tag F k (.inl (.inr s)))).run c
          = ((chanSpec SS S Tag).randomOracle s).run c := by
        change (simulateQ (chanSpec SS S Tag).romImpl
          (query (spec := advSpec SS S Tag) (.inr s))).run c = _
        erw [simulateQ_spec_query]
        rfl
      erw [h1]
      rw [prfImpl_liftM, h3]
      exact bind_congr fun z => ih z.1 z.2
    · have h1 : (simulateQ (UnlinkROM.innerFirst (D₁ := SS) (R₁ := S.Tweak × Tag))
          (query (spec := bodySpec X SS S Tag) (.inr x) :
            OracleComp (bodySpec X SS S Tag) _)).run c
          = (fun u => (u, c)) <$> (query (spec := unifSpec + (X →ₒ SS)) (.inr x) :
            OracleComp (unifSpec + (X →ₒ SS)) _) := by
        erw [simulateQ_spec_query]
        simp [UnlinkROM.innerFirst, QueryImpl.add, StateT.run_lift, bind_pure_comp]
      have h2 : simulateQ (prfImpl F k) ((fun u => (u, c)) <$>
          (query (spec := unifSpec + (X →ₒ SS)) (.inr x) : OracleComp (unifSpec + (X →ₒ SS)) _))
          = pure (F k x, c) := by
        rw [simulateQ_map]
        erw [simulateQ_spec_query]
        simp [prfImpl]
      have h3 : (simulateQ (chanSpec SS S Tag).romImpl (derF S Tag F k (.inr x))).run c
          = pure (F k x, c) := by
        simp [derF]
      erw [h1]
      rw [h2, h3, pure_bind, pure_bind]
      exact ih _ c

omit [SampleableType K] [SampleableType S.Priv] [DecidableEq SS] [SampleableType SS]
  [SampleableType (S.Tweak × Tag)] [DecidableEq X] in
theorem derF_liftV (F : K → X → SS) (k : K) {α : Type} (oa : OracleComp (advSpec SS S Tag) α) :
    simulateQ (derF S Tag F k) (UnlinkROM.liftV oa) = oa := by
  have h : (derF S Tag F k ∘ₛ fun t => (query (spec := bodySpec X SS S Tag) (.inl t) :
      OracleComp (bodySpec X SS S Tag) _)) = QueryImpl.id' (advSpec SS S Tag) := by
    funext t
    rcases t with n | t <;> rfl
  rw [UnlinkROM.liftV, ← QueryImpl.simulateQ_compose, h]
  exact simulateQ_id' oa

omit [SampleableType K] [SampleableType S.Priv] [DecidableEq SS] [SampleableType SS]
  [SampleableType (S.Tweak × Tag)] [DecidableEq X] in
theorem derF_derB (F : K → X → SS) (k : K) (i : ℕ) (x : X) :
    simulateQ (derF S Tag F k) (derB S Tag i x) = derReal S Tag F k i x := by
  simp only [derB, simulateQ_bind]
  erw [simulateQ_spec_query]
  simp [derF, derReal]

omit [SampleableType K] [DecidableEq SS] [SampleableType SS] [SampleableType (S.Tweak × Tag)] in
/-- With the secrets answered by `F k`, the body is the game with receiver `b` on key `k`. -/
theorem body_derF (F : K → X → SS) (k : K) (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    simulateQ (derF S Tag F k) (body S Tag A n b) = exp S Tag A n (derReal S Tag F k) b := by
  simp only [body, exp, simulateQ_bind, derF_liftV, simulateQ_loop, simulateQ_pay, derF_derB]

omit [SampleableType SS] in
/-- The reduction's real PRF experiment is the game on a uniform channel key. -/
theorem prf_real (F : K → X → SS) (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    (do let k ← $ᵗ K; simulateQ (prfImpl F k) (redPRF S Tag A n b)) = realExp S Tag F A n b := by
  simp only [redPRF, realExp, runD, StateT.run'_eq, simulateQ_map, prfReal_run, body_derF]


/-- Fresh stream secrets: each payment reads the derivation oracle at a uniform secret. -/
noncomputable def derFS (_ : ℕ) (_ : X) : OracleComp (advSpec SS S Tag) (S.Tweak × Tag) := do
  let s ← (liftM ($ᵗ SS) : OracleComp (advSpec SS S Tag) SS)
  query (spec := advSpec SS S Tag) (.inr s)

omit [SampleableType K] [SampleableType S.Priv] [DecidableEq X] [DecidableEq SS]
  [SampleableType SS] [SampleableType (S.Tweak × Tag)] in
theorem run'_bind {ι : Type} {spec : OracleSpec ι} {σ' : Type} {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (StateT σ' (OracleComp spec'))) {α β : Type} (oa : OracleComp spec α)
    (f : α → OracleComp spec β) (c : σ') :
    (simulateQ impl (oa >>= f)).run' c
      = (simulateQ impl oa).run c >>= fun z => (simulateQ impl (f z.1)).run' z.2 := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]

omit [SampleableType K] [SampleableType S.Priv] [DecidableEq SS]
  [SampleableType (S.Tweak × Tag)] in
/-- A fresh input to the random function, sampled inside: a uniform secret, cached. -/
theorem inner_fresh {x : X} {c : (X →ₒ SS).QueryCache} (hc : c x = none) :
    (simulateQ (UnlinkROM.innerSecond (D₁ := SS) (R₁ := S.Tweak × Tag))
      (query (spec := bodySpec X SS S Tag) (.inr x) : OracleComp (bodySpec X SS S Tag) SS)).run c
      = (fun u => (u, c.cacheQuery x u)) <$>
          (liftM ($ᵗ SS) : OracleComp (advSpec SS S Tag) SS) := by
  erw [simulateQ_spec_query]
  change (liftM (((X →ₒ SS).randomOracle x).run c) : OracleComp (advSpec SS S Tag) _) = _
  rw [randomOracle.run_eq]
  simp only [hc, liftM_bind, liftM_pure, map_eq_bind_pure_comp]
  rfl

omit [SampleableType K] [SampleableType S.Priv] [DecidableEq SS]
  [SampleableType (S.Tweak × Tag)] in
/-- A derivation query passes through when the random function is sampled inside. -/
theorem inner_chan (s : SS) (c : (X →ₒ SS).QueryCache) :
    (simulateQ (UnlinkROM.innerSecond (D₁ := SS) (R₁ := S.Tweak × Tag))
      (query (spec := bodySpec X SS S Tag) (.inl (.inr s)) :
        OracleComp (bodySpec X SS S Tag) (S.Tweak × Tag))).run c
      = (fun d => (d, c)) <$> (query (spec := advSpec SS S Tag) (.inr s) :
          OracleComp (advSpec SS S Tag) (S.Tweak × Tag)) := by
  erw [simulateQ_spec_query]
  simp [UnlinkROM.innerSecond, QueryImpl.add, StateT.run_lift, bind_pure_comp]

omit [SampleableType K] [SampleableType S.Priv] [DecidableEq SS]
  [SampleableType (S.Tweak × Tag)] in
/-- **The random function on distinct inputs.** While the inputs the loop has not used are
missing from the random function's cache, every accepted payment reads it at a fresh input, so
its secret is uniform and independent: the loop with the random function sampled inside is the
loop with fresh secrets. -/
theorem rf_loop (A : ChanAdversary X SS S Tag) (P : S.Pub) (m : ℕ) : ∀ (j : ℕ)
    (w : A.State × List X) (c : (X →ₒ SS).QueryCache), (∀ x, x ∉ w.2 → c x = none) →
    (simulateQ UnlinkROM.innerSecond (loop (pay S Tag A.pick
        (fun i st tag P => UnlinkROM.liftV (A.step i st tag P)) (derB S Tag) P) j m w >>=
          fun w => UnlinkROM.liftV (A.guess w.1))).run' c
      = loop (pay S Tag A.pick A.step (derFS S Tag) P) j m w >>= fun w => A.guess w.1 := by
  induction m with
  | zero =>
    intro j w c _
    simp only [loop_zero, pure_bind, StateT.run'_eq, UnlinkROM.liftV_second, Functor.map_map,
      id_map']
  | succ m ih =>
    intro j w c hc
    rw [loop_succ, loop_succ, bind_assoc, bind_assoc]
    by_cases hx : A.pick j w.1 ∈ w.2
    · simp only [pay, hx, ↓reduceIte, pure_bind]
      exact ih (j + 1) w c hc
    · simp only [pay, hx, ↓reduceIte, bind_assoc, pure_bind, derB, derFS]
      rw [run'_bind, inner_fresh S Tag (hc _ hx), bind_map_left]
      refine bind_congr fun u => ?_
      rw [run'_bind, inner_chan, bind_map_left]
      refine bind_congr fun d => ?_
      rw [run'_bind, UnlinkROM.liftV_second, bind_map_left]
      refine bind_congr fun st => ?_
      refine ih (j + 1) _ _ fun y hy => ?_
      have hne : y ≠ A.pick j w.1 := fun h => hy (h ▸ List.mem_cons_self ..)
      change (c.cacheQuery (A.pick j w.1) u) y = none
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hc y fun h => hy (List.mem_cons_of_mem _ h)

omit [SampleableType K] [DecidableEq SS] [SampleableType (S.Tweak × Tag)] in
/-- With the random function sampled inside, the body is the game with fresh secrets. -/
theorem rf_body (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    (simulateQ UnlinkROM.innerSecond (body S Tag A n b)).run' ∅
      = exp S Tag A n (derFS S Tag) b := by
  simp only [body, exp]
  rw [run'_bind, UnlinkROM.liftV_second, bind_map_left]
  refine bind_congr fun sp₀ => ?_
  rw [run'_bind, UnlinkROM.liftV_second, bind_map_left]
  refine bind_congr fun sp₁ => ?_
  rw [run'_bind, UnlinkROM.liftV_second, bind_map_left]
  refine bind_congr fun st => ?_
  exact rf_loop S Tag A _ n 0 (st, []) ∅ fun _ _ => rfl

/-- The reduction's ideal PRF experiment is the game with fresh secrets. -/
theorem prf_ideal (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    (simulateQ (X →ₒ SS).romImpl (redPRF S Tag A n b)).run' ∅
      = runD S Tag (exp S Tag A n (derFS S Tag) b) := by
  rw [← rf_body]
  unfold redPRF runD
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, UnlinkROM.nest_swap, Functor.map_map]

/-- **Hop 1.** The distance between the game on a uniform channel key and the game with fresh
secrets is the PRF advantage of the reduction. -/
theorem hop_prf (F : K → X → SS) (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    𝒟[realExp S Tag F A n b].boolDist 𝒟[runD S Tag (exp S Tag A n (derFS S Tag) b)]
      = prfAdvantage F (redPRF S Tag A n b) := by
  rw [prfAdvantage, prf_real, prf_ideal]

end PRF

/-! ## Hop 2: fresh secrets replaced by fresh derivations, one payment at a time -/

section Hybrid

variable (S : SpendScheme) (Tag : Type) {X SS : Type} [DecidableEq X] [SampleableType S.Priv]
  [DecidableEq SS] [SampleableType SS] [SampleableType (S.Tweak × Tag)]

/-- Fresh derivations: each payment draws its tweak and view tag uniformly. -/
noncomputable def derFD (_ : ℕ) (_ : X) : OracleComp (advSpec SS S Tag) (S.Tweak × Tag) :=
  (liftM ($ᵗ (S.Tweak × Tag)) : OracleComp (advSpec SS S Tag) _)

/-- Hybrid `j`'s derivations: fresh for the payments before `j`, at fresh secrets from `j` on. -/
noncomputable def derHyb (j i : ℕ) (x : X) : OracleComp (advSpec SS S Tag) (S.Tweak × Tag) :=
  if i < j then derFD S Tag i x else derFS S Tag i x

/-- Hybrid `j`: the game with receiver `b`, fresh derivations for the payments before `j` and
fresh secrets from `j` on. Hybrid `0` has fresh secrets throughout, hybrid `n` fresh
derivations. -/
noncomputable def hyb (A : ChanAdversary X SS S Tag) (n j : ℕ) (b : Bool) : ProbComp Bool :=
  runD S Tag (exp S Tag A n (derHyb S Tag j) b)

/-- The spending keys, the adversary's first phase and the payments before `j` of hybrid `j`,
returning the paid receiver's spending key and the loop's state. -/
noncomputable def prefixJ (A : ChanAdversary X SS S Tag) (j : ℕ) (b : Bool) :
    OracleComp (advSpec SS S Tag) (S.Pub × (A.State × List X)) := do
  let sp₀ ← (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let sp₁ ← (liftM ($ᵗ S.Priv) : OracleComp (advSpec SS S Tag) S.Priv)
  let st ← A.pre (S.pub sp₀) (S.pub sp₁)
  let w ← loop (pay S Tag A.pick A.step (derHyb S Tag j) (S.pub (if b then sp₁ else sp₀))) 0 j
    (st, [])
  pure (S.pub (if b then sp₁ else sp₀), w)

/-- The payments after `j` of hybrid `j` and the guess. -/
noncomputable def suffixJ (A : ChanAdversary X SS S Tag) (n j : ℕ) (P : S.Pub)
    (w : A.State × List X) : OracleComp (advSpec SS S Tag) Bool := do
  let w ← loop (pay S Tag A.pick A.step (derHyb S Tag j) P) (j + 1) (n - (j + 1)) w
  A.guess w.1

omit [DecidableEq SS] in
/-- The game split at payment `j < n`, the payments around it as in hybrid `j`. -/
theorem exp_split (A : ChanAdversary X SS S Tag) {n j : ℕ} (h : j < n) (b : Bool)
    (der : ℕ → X → OracleComp (advSpec SS S Tag) (S.Tweak × Tag))
    (hlo : ∀ i, i < j → der i = derHyb S Tag j i)
    (hhi : ∀ i, j < i → der i = derHyb S Tag j i) :
    exp S Tag A n der b = prefixJ S Tag A j b >>= fun z =>
      pay S Tag A.pick A.step der z.1 j z.2 >>= suffixJ S Tag A n j z.1 := by
  have e1 : ∀ P w, loop (pay S Tag A.pick A.step der P) 0 j w
      = loop (pay S Tag A.pick A.step (derHyb S Tag j) P) 0 j w := fun P w =>
    loop_congr _ _ j 0 (fun t _ ht => funext fun w =>
      pay_congr S Tag _ _ _ _ _ _ (fun x => by rw [hlo t (by omega)]) w) w
  have e2 : ∀ P w, loop (pay S Tag A.pick A.step der P) (j + 1) (n - (j + 1)) w
      = loop (pay S Tag A.pick A.step (derHyb S Tag j) P) (j + 1) (n - (j + 1)) w := fun P w =>
    loop_congr _ _ _ (j + 1) (fun t ht _ => funext fun w =>
      pay_congr S Tag _ _ _ _ _ _ (fun x => by rw [hhi t (by omega)]) w) w
  simp only [exp, prefixJ, bind_assoc, pure_bind, loop_split _ h, e1, e2]
  rfl

/-- Hybrid `j` and hybrid `j + 1` as one program in the derivation world: payment `j`'s
derivations are its one derivation query. -/
noncomputable def hsJ (A : ChanAdversary X SS S Tag) (n j : ℕ) (b : Bool) :
    OracleComp (UnlinkROM.uSpecR SS (S.Tweak × Tag)) Bool := do
  let z ← UnlinkROM.liftUR (prefixJ S Tag A j b)
  let w ← pay S Tag A.pick (fun i st tag P => UnlinkROM.liftUR (A.step i st tag P))
    (fun _ _ => (query (spec := UnlinkROM.uSpecR SS (S.Tweak × Tag)) (.inr ()) :
      OracleComp (UnlinkROM.uSpecR SS (S.Tweak × Tag)) (S.Tweak × Tag))) z.1 j z.2
  UnlinkROM.liftUR (suffixJ S Tag A n j z.1 w)

/-- Hybrid `j` with payment `j`'s secret fixed to `u`. -/
noncomputable def hybU (A : ChanAdversary X SS S Tag) (n j : ℕ) (b : Bool) (u : SS) :
    OracleComp (advSpec SS S Tag) Bool :=
  prefixJ S Tag A j b >>= fun z =>
    pay S Tag A.pick A.step (fun _ _ => query (spec := advSpec SS S Tag) (.inr u)) z.1 j z.2 >>=
      suffixJ S Tag A n j z.1

omit [SampleableType S.Priv] [DecidableEq SS] [SampleableType SS]
  [SampleableType (S.Tweak × Tag)] in
theorem derive_liftUR (u : SS) {α : Type} (oa : OracleComp (advSpec SS S Tag) α) :
    simulateQ ((UnlinkROM.seedR (SS := SS) (T := S.Tweak × Tag)).deriveImpl u)
      (UnlinkROM.liftUR oa) = oa := by
  rw [UnlinkROM.liftUR, ← QueryImpl.simulateQ_compose,
    SecretEncoding.deriveImpl_comp_withDerivationsLift]
  exact simulateQ_id' oa

/-- In the real game with seed `u`, the program is hybrid `j` with payment `j`'s secret `u`. -/
theorem hs_real (A : ChanAdversary X SS S Tag) (n j : ℕ) (b : Bool) (u : SS) :
    simulateQ ((UnlinkROM.seedR (SS := SS) (T := S.Tweak × Tag)).realImpl u) (hsJ S Tag A n j b)
      = simulateQ (chanSpec SS S Tag).romImpl (hybU S Tag A n j b u) := by
  rw [SecretEncoding.realImpl, QueryImpl.simulateQ_compose]
  congr 1
  simp only [hsJ, hybU, simulateQ_bind, derive_liftUR, simulateQ_pay]
  refine bind_congr fun z => ?_
  have hq : (fun (_ : ℕ) (_ : X) =>
      simulateQ ((UnlinkROM.seedR (SS := SS) (T := S.Tweak × Tag)).deriveImpl u)
        (query (spec := UnlinkROM.uSpecR SS (S.Tweak × Tag)) (.inr ()))) =
      fun _ _ => query (spec := advSpec SS S Tag) (.inr u) := by
    funext i x
    erw [simulateQ_spec_query]
    rfl
  rw [hq]

omit [DecidableEq X] [SampleableType S.Priv] [DecidableEq SS] in
theorem derHyb_zero : derHyb S Tag (X := X) (SS := SS) 0 = derFS S Tag := by
  funext i x
  simp [derHyb]

/-- Hybrid `0` is the game with fresh secrets. -/
theorem hyb_zero (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    hyb S Tag A n 0 b = runD S Tag (exp S Tag A n (derFS S Tag) b) := by
  rw [hyb, derHyb_zero]

/-- Hybrid `n` is the game with fresh derivations. -/
theorem hyb_last (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    hyb S Tag A n n b = runD S Tag (exp S Tag A n (derFD S Tag) b) := by
  unfold hyb exp
  congr 1
  refine bind_congr fun sp₀ => bind_congr fun sp₁ => bind_congr fun st => ?_
  rw [loop_congr _ (pay S Tag A.pick A.step (derFD S Tag) _) n 0 (fun t _ ht => funext fun w =>
    pay_congr S Tag _ _ _ _ _ _ (fun x => by simp [derHyb, show t < n by omega]) w)]

/-- Hybrid `j` is hybrid `j` with payment `j`'s secret fixed to a uniform `u`, averaged over
`u`. -/
theorem hyb_avg (A : ChanAdversary X SS S Tag) {n j : ℕ} (h : j < n) (b : Bool) :
    𝒟[($ᵗ SS) >>= fun u => runD S Tag (hybU S Tag A n j b u)] = 𝒟[hyb S Tag A n j b] := by
  rw [hyb, exp_split S Tag A h b (derHyb S Tag j) (fun _ _ => rfl) (fun _ _ => rfl)]
  unfold runD hybU
  rw [← AnoROM.evalDist_run'_bind_liftM_swap (prefixJ S Tag A j b) ($ᵗ SS)
    (fun z u => pay S Tag A.pick A.step (fun _ _ => query (spec := advSpec SS S Tag) (.inr u))
      z.1 j z.2 >>= suffixJ S Tag A n j z.1)]
  refine UnlinkROM.rom_congr _ _ _ _ fun z s' => ?_
  by_cases hz : A.pick j z.2.1 ∈ z.2.2
  · simp only [pay, hz, ↓reduceIte, pure_bind]
    exact UnlinkROM.rom_drop _ _ _
  · simp only [pay, hz, ↓reduceIte, derHyb, lt_self_iff_false, derFS, bind_assoc, pure_bind]

omit [SampleableType S.Priv] [SampleableType SS] in
/-- Payment `j` with its derivation drawn by the ideal game is payment `j` with a fresh
derivation. -/
theorem ideal_pay (A : ChanAdversary X SS S Tag) (j : ℕ) (P : S.Pub) (w : A.State × List X)
    (g : A.State × List X → OracleComp (advSpec SS S Tag) Bool)
    (C : (SS →ₒ (S.Tweak × Tag)).QueryCache) :
    Prod.fst <$> (simulateQ (SecretEncoding.idealImpl (SS →ₒ (S.Tweak × Tag)) Unit (S.Tweak × Tag))
      (pay S Tag A.pick (fun i st tag P => UnlinkROM.liftUR (A.step i st tag P))
        (fun _ _ => (query (spec := UnlinkROM.uSpecR SS (S.Tweak × Tag)) (.inr ()) :
          OracleComp (UnlinkROM.uSpecR SS (S.Tweak × Tag)) (S.Tweak × Tag))) P j w >>=
        fun w' => UnlinkROM.liftUR (g w'))).run (C, ∅)
      = Prod.fst <$> (simulateQ (chanSpec SS S Tag).romImpl
          (pay S Tag A.pick A.step (derFD S Tag) P j w >>= g)).run C := by
  unfold pay
  split_ifs with hw
  · simp only [pure_bind, UnlinkROM.ideal_liftUR, Functor.map_map]
  · simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind, derFD,
      OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, map_bind]
    erw [UnlinkROM.ideal_deriveUR]
    simp only [bind_map_left, UnlinkROM.ideal_liftUR, Functor.map_map]

/-- In the ideal game the program is hybrid `j` with payment `j`'s derivation fresh. -/
theorem hs_ideal (A : ChanAdversary X SS S Tag) (n j : ℕ) (b : Bool) :
    (fun z => z.1) <$> (simulateQ (SecretEncoding.idealImpl (SS →ₒ (S.Tweak × Tag)) Unit
        (S.Tweak × Tag)) (hsJ S Tag A n j b)).run (∅, ∅)
      = runD S Tag (prefixJ S Tag A j b >>= fun z =>
          pay S Tag A.pick A.step (derFD S Tag) z.1 j z.2 >>= suffixJ S Tag A n j z.1) := by
  rw [hsJ, runD, StateT.run'_eq, simulateQ_bind, simulateQ_bind, StateT.run_bind,
    StateT.run_bind, UnlinkROM.ideal_liftUR, bind_map_left, map_bind, map_bind]
  refine bind_congr fun z => ?_
  exact ideal_pay S Tag A j z.1.1 z.1.2 _ z.2

/-- Hybrid `j + 1` is hybrid `j` with payment `j`'s derivation fresh. -/
theorem hyb_succ (A : ChanAdversary X SS S Tag) {n j : ℕ} (h : j < n) (b : Bool) :
    hyb S Tag A n (j + 1) b = runD S Tag (prefixJ S Tag A j b >>= fun z =>
      pay S Tag A.pick A.step (derFD S Tag) z.1 j z.2 >>= suffixJ S Tag A n j z.1) := by
  rw [hyb, exp_split S Tag A h b (derHyb S Tag (j + 1))
    (fun i hi => by funext x; simp [derHyb, hi, show i < j + 1 by omega])
    (fun i hi => by funext x; simp [derHyb, show ¬ i < j by omega, show ¬ i < j + 1 by omega])]
  congr 1
  refine bind_congr fun z => ?_
  rw [pay_congr S Tag _ _ _ (derFD S Tag) _ _ (fun x => by simp [derHyb])]

/-! ### Counting the queries to the channel oracle -/

omit [DecidableEq X] [SampleableType S.Priv] [DecidableEq SS] in
theorem derHyb_bound (j i : ℕ) (x : X) :
    IsQueryBoundP (derHyb S Tag (SS := SS) j i x) (fun t => t.isRight = true)
      (if i < j then 0 else 1) := by
  by_cases hij : i < j
  · simp only [derHyb, hij, ↓reduceIte, derFD]
    exact isQueryBoundP_liftM_isRight _
  · simp only [derHyb, hij, ↓reduceIte, derFS]
    refine (isQueryBoundP_bind (n := 0) (m := 1) (isQueryBoundP_liftM_isRight _) fun s _ =>
      (isQueryBoundP_query_iff _ (Sum.inr s) 1).2 fun _ => Nat.one_pos).mono ?_
    omega

omit [DecidableEq SS] in
/-- Hybrid `j`'s payments before `j` derive nothing from the channel oracle. -/
theorem prefixJ_bound (A : ChanAdversary X SS S Tag) (q₀ : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => t.isRight = true) q₀)
    (hstep : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => t.isRight = true) (qs i))
    (j : ℕ) (b : Bool) :
    IsQueryBoundP (prefixJ S Tag A j b) (fun t => t.isRight = true)
      (q₀ + ∑ t ∈ Finset.range j, qs t) := by
  unfold prefixJ
  refine (isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun sp₀ _ =>
    isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun sp₁ _ =>
      isQueryBoundP_bind (hpre _ _) fun st _ =>
        isQueryBoundP_bind (loop_bound _ (fun i => (if i < j then 0 else 1) + qs i)
          (fun i w => pay_bound S Tag _ _ _ _ i _ _ (fun x => derHyb_bound S Tag j i x)
            (fun st tag P => hstep i st tag P) w) j 0 _) fun w _ =>
          isQueryBoundP_pure _ _ 0).mono (le_of_eq ?_)
  have e : ∑ t ∈ Finset.range j, ((if 0 + t < j then 0 else 1) + qs (0 + t))
      = ∑ t ∈ Finset.range j, qs t :=
    Finset.sum_congr rfl fun t ht => by simp [Finset.mem_range.1 ht]
  rw [e]
  omega

omit [SampleableType S.Priv] [DecidableEq SS] in
/-- Hybrid `j`'s payments after `j` derive once each. -/
theorem suffixJ_bound (A : ChanAdversary X SS S Tag) (qs : ℕ → ℕ) (qg : ℕ)
    (hstep : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => t.isRight = true) (qs i))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qg)
    (n j : ℕ) (P : S.Pub) (w : A.State × List X) :
    IsQueryBoundP (suffixJ S Tag A n j P w) (fun t => t.isRight = true)
      ((n - (j + 1)) + ∑ t ∈ Finset.range (n - (j + 1)), qs (j + 1 + t) + qg) := by
  unfold suffixJ
  refine (isQueryBoundP_bind (loop_bound _ (fun i => (if i < j then 0 else 1) + qs i)
    (fun i w => pay_bound S Tag _ _ _ _ i _ _ (fun x => derHyb_bound S Tag j i x)
      (fun st tag P => hstep i st tag P) w) _ (j + 1) w) fun w _ => hguess _).mono (le_of_eq ?_)
  have e : ∑ t ∈ Finset.range (n - (j + 1)), ((if j + 1 + t < j then 0 else 1) + qs (j + 1 + t))
      = ∑ t ∈ Finset.range (n - (j + 1)), (1 + qs (j + 1 + t)) :=
    Finset.sum_congr rfl fun t _ => by simp [show ¬ j + 1 + t < j by omega]
  rw [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- The step program's budget: the adversary's queries and the payments after `j`. -/
theorem chan_budget (q₀ qg : ℕ) (qs : ℕ → ℕ) {n j : ℕ} (h : j < n) :
    q₀ + ∑ t ∈ Finset.range j, qs t + (0 + qs j)
        + ((n - (j + 1)) + ∑ t ∈ Finset.range (n - (j + 1)), qs (j + 1 + t) + qg)
      = q₀ + ∑ t ∈ Finset.range n, qs t + qg + (n - (j + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + (m + 1) := ⟨n - (j + 1), by omega⟩
  rw [show j + (m + 1) - (j + 1) = m by omega, Finset.sum_range_add, Finset.sum_range_succ']
  have e : ∑ t ∈ Finset.range m, qs (j + (t + 1)) = ∑ t ∈ Finset.range m, qs (j + 1 + t) :=
    Finset.sum_congr rfl fun t _ => by rw [show j + (t + 1) = j + 1 + t by omega]
  rw [e, add_zero]
  omega

omit [DecidableEq SS] in
/-- The step program asks the channel oracle at most `Q + (n - (j + 1))` times, where `Q` is the
adversary's budget; payment `j`'s derivation is the hidden one and is not charged. -/
theorem hsJ_bound (A : ChanAdversary X SS S Tag) (q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => t.isRight = true) q₀)
    (hstep : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => t.isRight = true) (qs i))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qg)
    {n j : ℕ} (h : j < n) (b : Bool) :
    IsQueryBoundP (hsJ S Tag A n j b) (fun t => XWingROM.pubQ t = true)
      (q₀ + ∑ t ∈ Finset.range n, qs t + qg + (n - (j + 1))) := by
  rw [← chan_budget q₀ qg qs h]
  unfold hsJ
  exact (isQueryBoundP_bind
    (UnlinkROM.liftUR_bound _ _ (prefixJ_bound S Tag A q₀ qs hpre hstep j b))
    fun z _ => isQueryBoundP_bind (pay_bound S Tag _ _ _ _ j 0 (qs j)
      (fun x => (isQueryBoundP_query_iff _ _ 0).2 fun h => by simp [XWingROM.pubQ] at h)
      (fun st tag P => UnlinkROM.liftUR_bound _ _ (hstep j st tag P)) z.2) fun w _ =>
        UnlinkROM.liftUR_bound _ _ (suffixJ_bound S Tag A qs qg hstep hguess n j z.1 w)).mono
    (le_of_eq (add_assoc _ _ _).symm)

/-- **One hybrid step.** Making payment `j`'s derivation fresh moves an event by at most
`(Q + (n - (j + 1))) / |SS|`, by VCVio's hidden-seed lemma. -/
theorem hs_le [Fintype SS] (A : ChanAdversary X SS S Tag) {n j : ℕ} (h : j < n) (b : Bool)
    (q : ℕ) (hq : IsQueryBoundP (hsJ S Tag A n j b) (fun t => XWingROM.pubQ t = true) q)
    (P : Bool → Prop) :
    Pr{let x ← hyb S Tag A n j b}[P x]
      ≤ Pr{let x ← hyb S Tag A n (j + 1) b}[P x] + q * (Fintype.card SS : ℝ≥0∞)⁻¹ := by
  have hε : ∀ t : SS, Pr{let u ← $ᵗ SS}[t ∈ Set.range
      ((UnlinkROM.seedR (SS := SS) (T := S.Tweak × Tag)).enc u)] ≤ (Fintype.card SS : ℝ≥0∞)⁻¹ := by
    intro t
    refine le_of_eq_of_le (prEvent_congr _ _ (fun u => u ∈ [t]) fun u => ?_)
      ((SampleableType.prEvent_uniformSample_mem_le [t]).trans_eq (by simp))
    constructor
    · rintro ⟨_, hp⟩
      exact List.mem_singleton.2 hp
    · intro hu
      exact ⟨(), (List.mem_singleton.1 hu)⟩
  have hseed := (UnlinkROM.seedR (SS := SS) (T := S.Tweak × Tag)).prEvent_realImpl_le_add_mul hε
    (p := fun t => XWingROM.pubQ t = true) (fun _ _ => rfl) hq (fun _ z => P z.1)
  have hreal : Pr{let x ← hyb S Tag A n j b}[P x]
      = Pr{let u ← $ᵗ SS; let z ← (simulateQ ((UnlinkROM.seedR (SS := SS)
          (T := S.Tweak × Tag)).realImpl u) (hsJ S Tag A n j b)).run ∅}[P z.1] := by
    rw [← (EvalDistEq.of_evalDist_eq (hyb_avg S Tag A h b)).prEvent_eq]
    simp only [runD, StateT.run'_eq, hs_real, map_bind, Functor.map_map]
  have hideal : Pr{let u ← $ᵗ SS; let z ← (simulateQ (SecretEncoding.idealImpl
      (SS →ₒ (S.Tweak × Tag)) Unit (S.Tweak × Tag)) (hsJ S Tag A n j b)).run (∅, ∅)}[P z.1]
        = Pr{let x ← hyb S Tag A n (j + 1) b}[P x] := by
    rw [OracleComp.prEvent_bind_const, hyb_succ S Tag A h b, ← hs_ideal, Functor.map_map]
  rw [hreal, ← hideal]
  exact hseed

end Hybrid

/-! ## Hop 3: the spending key hidden by the tweak -/

section Tweak

variable (S : SpendScheme) (Tag : Type) {X SS : Type} [DecidableEq X] [SampleableType S.Priv]
  [DecidableEq SS] [SampleableType (S.Tweak × Tag)]

omit [SampleableType S.Priv] in
/-- Under `TweakHides`, payments with fresh derivations to one spending key and to another have
one distribution, whatever follows them. -/
theorem tweak_loop (hT : TweakHides S Tag) (A : ChanAdversary X SS S Tag) (P P' : S.Pub)
    (g : A.State × List X → OracleComp (advSpec SS S Tag) Bool) (k : ℕ) :
    ∀ (j : ℕ) (w : A.State × List X) (c : (SS →ₒ (S.Tweak × Tag)).QueryCache),
      𝒟[(simulateQ (chanSpec SS S Tag).romImpl
          (loop (pay S Tag A.pick A.step (derFD S Tag) P) j k w >>= g)).run' c]
        = 𝒟[(simulateQ (chanSpec SS S Tag).romImpl
          (loop (pay S Tag A.pick A.step (derFD S Tag) P') j k w >>= g)).run' c] := by
  induction k with
  | zero => intro j w c; rfl
  | succ k ih =>
    intro j w c
    simp only [loop_succ, bind_assoc]
    rw [UnlinkROM.rom_congr _ _ _ c fun w' c' => ih (j + 1) w' c']
    by_cases hw : A.pick j w.1 ∈ w.2
    · simp only [pay, hw, ↓reduceIte]
    · simp only [pay, hw, ↓reduceIte, derFD, bind_assoc, pure_bind, AnoROM.run'_liftM_bind]
      have h := ((hT P P').bind_left fun e : Tag × S.Pub =>
        (simulateQ (chanSpec SS S Tag).romImpl (A.step j w.1 e.1 e.2 >>= fun st =>
          loop (pay S Tag A.pick A.step (derFD S Tag) P') (j + 1) k (st, A.pick j w.1 :: w.2)
            >>= g)).run' c).evalDist_eq
      simpa only [bind_map_left] using h

/-- Hop 3: with fresh derivations, the game paying receiver 1 and the game paying receiver 0
have one distribution. -/
theorem hop_tweak (hT : TweakHides S Tag) (A : ChanAdversary X SS S Tag)
    (n : ℕ) :
    𝒟[runD S Tag (exp S Tag A n (derFD S Tag) true)]
      = 𝒟[runD S Tag (exp S Tag A n (derFD S Tag) false)] := by
  unfold runD exp
  refine UnlinkROM.rom_congr _ _ _ _ fun sp₀ c₁ => UnlinkROM.rom_congr _ _ _ _ fun sp₁ c₂ =>
    UnlinkROM.rom_congr _ _ _ _ fun st c₃ => ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  exact tweak_loop S Tag hT A _ _ _ n 0 _ c₃

end Tweak

/-! ## The theorem -/

section Main

variable (S : SpendScheme) (Tag : Type) {K X SS : Type} [DecidableEq X] [SampleableType K]
  [SampleableType S.Priv] [DecidableEq SS] [SampleableType SS] [SampleableType (S.Tweak × Tag)]

omit [DecidableEq X] [SampleableType K] [SampleableType S.Priv] [DecidableEq SS]
  [SampleableType SS] [SampleableType (S.Tweak × Tag)] in
theorem isDerive_iff (t : ℕ ⊕ SS) : isDerive t = true ↔ t.isRight = true := by
  cases t <;> simp [isDerive]

/-- **Hop 2.** With fresh secrets at distinct inputs, making the `n` derivations fresh moves the
game by at most `∑_{j < n} (Q + (n - (j + 1))) / |SS|`, where `Q = q₀ + ∑ qs + qg` counts the
adversary's derivation queries. -/
theorem hop_fresh [Fintype SS] (A : ChanAdversary X SS S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => isDerive t = true) q₀)
    (hstep : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => isDerive t = true) (qs i))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) (b : Bool) :
    𝒟[runD S Tag (exp S Tag A n (derFS S Tag) b)].boolDist
        𝒟[runD S Tag (exp S Tag A n (derFD S Tag) b)]
      ≤ ∑ j ∈ Finset.range n, ((q₀ + ∑ t ∈ Finset.range n, qs t + qg + (n - (j + 1)) : ℕ) *
          (Fintype.card SS : ℝ≥0∞)⁻¹) := by
  have hpre' := fun P₀ P₁ => (isQueryBoundP_congr_pred isDerive_iff).mp (hpre P₀ P₁)
  have hstep' := fun i st tag P => (isQueryBoundP_congr_pred isDerive_iff).mp (hstep i st tag P)
  have hguess' := fun st => (isQueryBoundP_congr_pred isDerive_iff).mp (hguess st)
  rw [← hyb_zero, ← hyb_last]
  refine (Measure.boolDist_le_sum_range (fun k => 𝒟[hyb S Tag A n k b]) n).trans
    (Finset.sum_le_sum fun j hj => ?_)
  have h := Finset.mem_range.1 hj
  exact boolDist_le_of_le _ _ _ (hs_le S Tag A h b _
    (hsJ_bound S Tag A q₀ qg qs hpre' hstep' hguess' h b))

/-- The guessing terms summed over the `n` steps, counted for both values of the hidden bit. -/
theorem guess_sum (Q n : ℕ) :
    2 * ∑ j ∈ Finset.range n, (Q + (n - (j + 1))) = 2 * (n * Q) + n * (n - 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have e : ∑ j ∈ Finset.range n, (n - (j + 1)) = ∑ j ∈ Finset.range n, j :=
    calc ∑ j ∈ Finset.range n, (n - (j + 1))
        = ∑ j ∈ Finset.range n, (fun j => j) (n - 1 - j) :=
          Finset.sum_congr rfl fun j _ => by simp only; omega
      _ = ∑ j ∈ Finset.range n, j := Finset.sum_range_reflect (fun j => j) n
  rw [e, mul_add, mul_comm 2 (∑ j ∈ Finset.range n, j), Finset.sum_range_id_mul_two]

/-- **Real or random.** For either receiver, the `n` payments on a channel whose key is uniform
and hidden are within the PRF term of the `n` payments made with fresh uniform secrets to the
same spending key. -/
theorem chan_real_or_random (F : K → X → SS) (A : ChanAdversary X SS S Tag) (n : ℕ) (b : Bool) :
    𝒟[realExp S Tag F A n b].boolDist 𝒟[runD S Tag (exp S Tag A n (derFS S Tag) b)]
      = prfAdvantage F (redPRF S Tag A n b) :=
  hop_prf S Tag F A n b

/-- **Real or fresh.** For either receiver, the `n` payments on the channel are within the PRF
term and the guessing term of `n` payments with fresh uniform tweaks and view tags. -/
theorem chan_real_or_fresh [Fintype SS] (F : K → X → SS) (A : ChanAdversary X SS S Tag)
    (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => isDerive t = true) q₀)
    (hstep : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => isDerive t = true) (qs i))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) (b : Bool) :
    𝒟[realExp S Tag F A n b].boolDist 𝒟[runD S Tag (exp S Tag A n (derFD S Tag) b)]
      ≤ prfAdvantage F (redPRF S Tag A n b)
        + ((∑ j ∈ Finset.range n, (q₀ + ∑ t ∈ Finset.range n, qs t + qg + (n - (j + 1))) : ℕ) :
            ℝ≥0∞) * (Fintype.card SS : ℝ≥0∞)⁻¹ := by
  refine (Measure.boolDist_triangle _ _ _).trans (add_le_add (le_of_eq (hop_prf S Tag F A n b)) ?_)
  rw [Nat.cast_sum, Finset.sum_mul]
  exact hop_fresh S Tag A n q₀ qg qs hpre hstep hguess b

/-- **Unlinkability of payments on a pairwise channel.** The adversary sees both receivers'
spending keys, then `n` payments on a channel to the receiver a hidden bit picks, at
(label, counter) inputs of its choice (a repeated input is skipped), each payment's view tag and
tweaked key handed to it. With the channel key uniform and independent, `TweakHides`, and at most
`Q = q₀ + ∑_{j < n} qs j + qg` derivation queries from the adversary, its advantage is at most the
PRF advantages of two reductions plus `(2 n Q + n (n - 1)) / |SS|`. -/
theorem chan_unlinkability [Fintype SS] (hT : TweakHides S Tag) (F : K → X → SS)
    (A : ChanAdversary X SS S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => isDerive t = true) q₀)
    (hstep : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => isDerive t = true) (qs i))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    chanAdvantage S Tag F A n
      ≤ prfAdvantage F (redPRF S Tag A n true) + prfAdvantage F (redPRF S Tag A n false)
        + ((2 * (n * (q₀ + ∑ t ∈ Finset.range n, qs t + qg)) + n * (n - 1) : ℕ) : ℝ≥0∞)
          * (Fintype.card SS : ℝ≥0∞)⁻¹ := by
  set Q := q₀ + ∑ t ∈ Finset.range n, qs t + qg
  have h1 := chan_real_or_fresh S Tag F A n q₀ qg qs hpre hstep hguess true
  have h0 := chan_real_or_fresh S Tag F A n q₀ qg qs hpre hstep hguess false
  have hs : ∑ j ∈ Finset.range n, (q₀ + ∑ t ∈ Finset.range n, qs t + qg + (n - (j + 1)))
      = ∑ j ∈ Finset.range n, (Q + (n - (j + 1))) := rfl
  rw [hs] at h1 h0
  have e : 𝒟[runD S Tag (exp S Tag A n (derFD S Tag) true)].boolDist 𝒟[realExp S Tag F A n false]
      = 𝒟[realExp S Tag F A n false].boolDist
          𝒟[runD S Tag (exp S Tag A n (derFD S Tag) false)] := by
    rw [hop_tweak S Tag hT A n, Measure.boolDist_comm]
  rw [chanAdvantage_eq, ← guess_sum, Nat.cast_mul, Nat.cast_ofNat, two_mul, add_mul]
  refine (Measure.boolDist_triangle _ 𝒟[runD S Tag (exp S Tag A n (derFD S Tag) true)] _).trans ?_
  rw [e]
  exact (add_le_add h1 h0).trans (le_of_eq (add_add_add_comm _ _ _ _))

/-- The bound in the claim's form: with `q = Q + n` counting the adversary's derivation queries
and the game's own `n`, the guessing term is at most `2 n q / |SS|`. -/
theorem chan_unlinkability_le [Fintype SS] (hT : TweakHides S Tag) (F : K → X → SS)
    (A : ChanAdversary X SS S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P₀ P₁, IsQueryBoundP (A.pre P₀ P₁) (fun t => isDerive t = true) q₀)
    (hstep : ∀ i st tag P, IsQueryBoundP (A.step i st tag P) (fun t => isDerive t = true) (qs i))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    chanAdvantage S Tag F A n
      ≤ prfAdvantage F (redPRF S Tag A n true) + prfAdvantage F (redPRF S Tag A n false)
        + ((2 * n * (q₀ + ∑ t ∈ Finset.range n, qs t + qg + n) : ℕ) : ℝ≥0∞)
          * (Fintype.card SS : ℝ≥0∞)⁻¹ := by
  refine (chan_unlinkability S Tag hT F A n q₀ qg qs hpre hstep hguess).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) zero_le))
  have : n * (n - 1) ≤ 2 * n * n := by
    calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ ≤ 2 * n * n := by nlinarith
  nlinarith

end Main

/-! ## The PRF term with the hash as a random oracle -/

section ROM

variable {K X SS : Type} [DecidableEq K] [DecidableEq X] [SampleableType SS]

/-- The hash as a random oracle on a key and an input. -/
abbrev hashSpec (K X SS : Type) := (K × X) →ₒ SS

/-- The channel key as VCVio's hidden seed for the hash: the secret at input `x` is the hash at
`(k, x)`. -/
def seedH : SecretEncoding (hashSpec K X SS) K X SS where
  enc k x := (k, x)
  range_eq _ _ := rfl
  injective _ _ _ h := (Prod.mk.inj h).2

variable [SampleableType K]

/-- The PRF advantage of `H(k, ·)` with the hash `H` a random oracle, for a distinguisher `B` with
coins, the hash and an oracle `X →ₒ SS`: the distance between `B` with that oracle answered by
the hash at `(k, x)` for a uniform `k`, and `B` with it a lazily sampled random function beside
the hash. -/
noncomputable def romPrfAdvantage
    (B : OracleComp ((hashSpec K X SS).withDerivations X SS) Bool) : ℝ≥0∞ :=
  𝒟[(($ᵗ K) >>= fun k =>
      (simulateQ ((seedH (K := K) (X := X) (SS := SS)).realImpl k) B).run' ∅)].boolDist
    𝒟[(simulateQ (SecretEncoding.idealImpl (hashSpec K X SS) X SS) B).run' (∅, ∅)]

/-- **The PRF term with a random oracle.** A distinguisher that makes at most `qH` queries to the
hash, beside any number to its oracle `X →ₒ SS`, tells `H(k, ·)` for a uniform `k` from a random
function with advantage at most `qH / |K|`, by VCVio's hidden-seed lemma with `k` as the seed. -/
theorem romPrf_le [Fintype K] (B : OracleComp ((hashSpec K X SS).withDerivations X SS) Bool)
    (qH : ℕ) (hB : IsQueryBoundP B (fun t => XWingROM.pubQ t = true) qH) :
    romPrfAdvantage B ≤ qH * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  have hε : ∀ t : K × X, Pr{let k ← $ᵗ K}[t ∈ Set.range
      ((seedH (K := K) (X := X) (SS := SS)).enc k)] ≤ (Fintype.card K : ℝ≥0∞)⁻¹ := by
    intro t
    refine le_of_eq_of_le (prEvent_congr _ _ (fun k => k ∈ [t.1]) fun k => ?_)
      ((SampleableType.prEvent_uniformSample_mem_le [t.1]).trans_eq (by simp))
    constructor
    · rintro ⟨x, hx⟩
      exact List.mem_singleton.2 (congrArg Prod.fst hx)
    · intro hk
      exact ⟨t.2, by simp [seedH, List.mem_singleton.1 hk]⟩
  unfold romPrfAdvantage
  refine boolDist_le_of_le _ _ _ fun P => ?_
  have h := (seedH (K := K) (X := X) (SS := SS)).prEvent_realImpl_le_add_mul hε
    (p := fun t => XWingROM.pubQ t = true) (fun _ _ => rfl) hB (fun _ z => P z.1)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · simp [StateT.run'_eq]
  · congr 1
    dsimp only
    rw [OracleComp.prEvent_bind_const]
    simp [StateT.run'_eq]

end ROM

end UnlinkChannel

end PQSAP
