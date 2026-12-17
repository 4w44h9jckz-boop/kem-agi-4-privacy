/-
Privacy/UnlinkabilityMulti.lean -- receiver unlinkability for `n` payments to one of two
receivers, from the one-payment theorems of `Unlinkability.lean` and `UnlinkabilityROM.lean` by a
hybrid over the payments.

The game (`multiGame`): the adversary sees both receivers' meta-addresses, a hidden bit picks one
receiver, and the sender pays that receiver `n` times. The adversary sees each payment's
ciphertext, view tag and stealth key in turn (`MultiAdversary.step`, told the payment's index),
then guesses the bit. It may query the derivation oracle in every phase, and in the random oracle
model the model's oracle too. It has no scanning or decapsulation oracle. The advantage is the
game's Boolean bias: `multiUnlinkAdvantage` for a suite in the standard model,
`multiUnlinkAdvantageR` for a KEM in the random oracle model.

The hybrid (`multi_le_sum`), for any oracle world given by `Ops`: hybrid `k` (`hyb`) pays
receiver 1 for payments `0, ..., k - 1` and receiver 0 for the rest, so hybrid `n` is the game
with receiver 1 and hybrid `0` with receiver 0. For `i < n`, the one-payment reduction for
hybrid `i` (`redPre i`, `redPost n i`) runs the adversary, computes payments `0, ..., i - 1` to
receiver 1 from the public keys before the challenge, passes the challenge on as payment `i`, and
computes payments `i + 1, ..., n - 1` to receiver 0 after it. With receiver 1 paid its game is
hybrid `i + 1`, with receiver 0 hybrid `i`, as programs (`oneFixed_red`). The triangle inequality
over the `n` steps (VCVio's `Measure.boolDist_le_sum_range`) gives

  Adv_n(A) ≤ ∑_{i < n} Adv_1(redHyb A n i).

Each reduction's derivation queries are the adversary's, `q₀` in its first phase, `qs j` in
step `j` and `qg` in its guess, plus one for each payment it computes (`redPre_bound`,
`redPost_bound`). Its two phases together make at most `Q + n - 1` with
`Q = q₀ + ∑_{j < n} qs j + qg` (`budget_sum`), whatever `i` is.

PROVED, for a suite in the standard model (`multi_unlinkability`), with `TweakHides` and the
query bounds as `unlinkability` takes them, and nothing else:

  multiUnlinkAdvantage A n
    ≤ ∑_{i < n} (IND-CCA(redInd true (redHyb A n i)) + IND-CCA(redInd false (redHyb A n i))
                 + 2 (Q + n - 1) / |SS| + ANO-CCA(redAno (redHyb A n i))),

`n` copies of `unlinkability`'s bound, one per hybrid, each with the derivation queries of all
`n` payments. `multi_le_mul` states it as `n` times a one-payment bound: if every one-payment
adversary making `q` derivation queries in all has advantage at most `δ q`, every adversary
against `n` payments has advantage at most `n * δ (Q + n - 1)`. `multi_unlinkability_of_bound`
lifts any bound of the form `UnlinkabilityBound`, and `multi_unlinkability_ofCited` gives the
bound on the suite's own terms for every suite cited in the standard model (ML-KEM-1024's and the
toys').

PROVED, in the random oracle model (`multi_unlinkabilityR`, `multi_le_mulR`): the same, from
`UnlinkROM.unlinkabilityR`, for a KEM whose key generation makes no oracle query; the reductions
also pass the adversary's queries to the model's oracle through, and their encapsulations query
it. For X-Wing's suite with the combiner as the oracle (`xwing_multi_unlinkability`), and with
each hybrid's IND-CCA and ANO-CCA terms bounded by the suite's fields `ind_cca` and `ano_cca`
(`xwingSuite_multi_unlinkability`).

For one payment the game is `unlinkGame` played by `redHyb A 1 0`, which runs `A`'s first phase,
then its step on the challenge and its guess (`multiUnlinkAdvantage_one`).

NOT PROVED: an adversary that sees the receivers' scans over `n` payments (one payment is in
`UnlinkabilityScan.lean`), and the quantum random oracle model, as in `Unlinkability.lean`.
-/
import Privacy.UnlinkabilityROM

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace UnlinkMulti

/-! ## The hybrid over the payments, for any oracle world -/

section Generic

variable {ι : Type} {W : OracleSpec ι} {PK SK CT SS Priv Pub Tw Tag : Type}

/-- An adversary against `n` payments: it sees both receivers' meta-addresses, then each
payment's announcement (ciphertext, view tag, stealth key) in turn, told its index, and guesses
the receiver. Every phase may query the oracles of `W`. -/
structure MultiAdversary (W : OracleSpec ι) (PK CT Pub Tag : Type) where
  State : Type
  pre : PK × Pub → PK × Pub → OracleComp W State
  step : ℕ → State → CT → Tag → Pub → OracleComp W State
  guess : State → OracleComp W Bool

/-- What a game needs from its world: key generation, a spending key and its public key, a coin,
encapsulation, the derivations of a shared secret (the tweak and the view tag), and the tweaked
spending key. -/
structure Ops (W : OracleSpec ι) (PK SK CT SS Priv Pub Tw Tag : Type) where
  kg : OracleComp W (PK × SK)
  spk : OracleComp W Priv
  pub : Priv → Pub
  coin : OracleComp W Bool
  enc : PK → OracleComp W (CT × SS)
  der : SS → OracleComp W (Tw × Tag)
  tw : Pub → Tw → Pub

variable (O : Ops W PK SK CT SS Priv Pub Tw Tag)

/-- Payment `j` to the receiver with KEM key `pk` and spending key `P`, then the adversary's step
on its announcement. -/
def payOne (A : MultiAdversary W PK CT Pub Tag) (j : ℕ) (pk : PK) (P : Pub) (st : A.State) :
    OracleComp W A.State := do
  let e ← O.enc pk
  let d ← O.der e.2
  A.step j st e.1 d.2 (O.tw P d.1)

/-- Payments `j, ..., j + m - 1`, payment `t` to receiver `r t`. -/
def payLoop (A : MultiAdversary W PK CT Pub Tag) (pk0 pk1 : PK) (P0 P1 : Pub) (r : ℕ → Bool) :
    ℕ → ℕ → A.State → OracleComp W A.State
  | _, 0, st => pure st
  | j, m + 1, st => payOne O A j (if r j then pk1 else pk0) (if r j then P1 else P0) st >>=
      payLoop A pk0 pk1 P0 P1 r (j + 1) m

/-- The game for `n` payments with payment `t` to receiver `r t`, returning the guess. -/
def hybGame (A : MultiAdversary W PK CT Pub Tag) (n : ℕ) (r : ℕ → Bool) : OracleComp W Bool := do
  let kp₀ ← O.kg
  let kp₁ ← O.kg
  let sp₀ ← O.spk
  let sp₁ ← O.spk
  let st ← A.pre (kp₀.1, O.pub sp₀) (kp₁.1, O.pub sp₁)
  let st ← payLoop O A kp₀.1 kp₁.1 (O.pub sp₀) (O.pub sp₁) r 0 n st
  A.guess st

/-- Unlinkability for `n` payments: two receivers, a hidden bit picking the one paid all `n`
times, and the adversary's guess. -/
def multiGame (A : MultiAdversary W PK CT Pub Tag) (n : ℕ) : OracleComp W Bool := do
  let kp₀ ← O.kg
  let kp₁ ← O.kg
  let sp₀ ← O.spk
  let sp₁ ← O.spk
  let st ← A.pre (kp₀.1, O.pub sp₀) (kp₁.1, O.pub sp₁)
  let b ← O.coin
  let st ← payLoop O A kp₀.1 kp₁.1 (O.pub sp₀) (O.pub sp₁) (fun _ => b) 0 n st
  let b' ← A.guess st
  return (b == b')

/-- Unlinkability for one payment, with the adversary's two phases given as functions: the shape
of `unlinkGame` and `UnlinkROM.unlinkGameR`. -/
def oneGame {σ : Type} (pre : PK × Pub → PK × Pub → OracleComp W σ)
    (post : σ → CT → Tag → Pub → OracleComp W Bool) : OracleComp W Bool := do
  let kp₀ ← O.kg
  let kp₁ ← O.kg
  let sp₀ ← O.spk
  let sp₁ ← O.spk
  let st ← pre (kp₀.1, O.pub sp₀) (kp₁.1, O.pub sp₁)
  let b ← O.coin
  let e ← O.enc (if b then kp₁.1 else kp₀.1)
  let d ← O.der e.2
  let b' ← post st e.1 d.2 (O.tw (O.pub (if b then sp₁ else sp₀)) d.1)
  return (b == b')

/-- `oneGame` with the receiver fixed. -/
def oneFixed {σ : Type} (pre : PK × Pub → PK × Pub → OracleComp W σ)
    (post : σ → CT → Tag → Pub → OracleComp W Bool) (b : Bool) : OracleComp W Bool := do
  let kp₀ ← O.kg
  let kp₁ ← O.kg
  let sp₀ ← O.spk
  let sp₁ ← O.spk
  let st ← pre (kp₀.1, O.pub sp₀) (kp₁.1, O.pub sp₁)
  let e ← O.enc (if b then kp₁.1 else kp₀.1)
  let d ← O.der e.2
  post st e.1 d.2 (O.tw (O.pub (if b then sp₁ else sp₀)) d.1)

/-- The reduction's first phase for hybrid `i`: the adversary's first phase, then payments
`0, ..., i - 1` to receiver 1, which it computes from the public keys. -/
def redPre (A : MultiAdversary W PK CT Pub Tag) (i : ℕ) (Q0 Q1 : PK × Pub) :
    OracleComp W (A.State × (PK × Pub) × (PK × Pub)) := do
  let st ← A.pre Q0 Q1
  let st ← payLoop O A Q0.1 Q1.1 Q0.2 Q1.2 (fun _ => true) 0 i st
  return (st, Q0, Q1)

/-- The reduction's second phase for hybrid `i` of `n`: the challenge as payment `i`, then
payments `i + 1, ..., n - 1` to receiver 0, and the adversary's guess. -/
def redPost (A : MultiAdversary W PK CT Pub Tag) (n i : ℕ)
    (z : A.State × (PK × Pub) × (PK × Pub)) (c : CT) (tag : Tag) (P : Pub) : OracleComp W Bool := do
  let st ← A.step i z.1 c tag P
  let st ← payLoop O A z.2.1.1 z.2.2.1 z.2.1.2 z.2.2.2 (fun _ => false) (i + 1) (n - (i + 1)) st
  A.guess st

/-! ### The loop -/

theorem payLoop_zero (A : MultiAdversary W PK CT Pub Tag) (pk0 pk1 : PK) (P0 P1 : Pub)
    (r : ℕ → Bool) (j : ℕ) (st : A.State) :
    payLoop O A pk0 pk1 P0 P1 r j 0 st = pure st := rfl

theorem payLoop_succ (A : MultiAdversary W PK CT Pub Tag) (pk0 pk1 : PK) (P0 P1 : Pub)
    (r : ℕ → Bool) (j m : ℕ) (st : A.State) :
    payLoop O A pk0 pk1 P0 P1 r j (m + 1) st
      = payOne O A j (if r j then pk1 else pk0) (if r j then P1 else P0) st >>=
          payLoop O A pk0 pk1 P0 P1 r (j + 1) m := rfl

/-- The loop over `m₁ + m₂` payments is the loop over the first `m₁`, then over the rest. -/
theorem payLoop_add (A : MultiAdversary W PK CT Pub Tag) (pk0 pk1 : PK) (P0 P1 : Pub)
    (r : ℕ → Bool) (m₁ m₂ : ℕ) : ∀ (j : ℕ) (st : A.State),
    payLoop O A pk0 pk1 P0 P1 r j (m₁ + m₂) st
      = payLoop O A pk0 pk1 P0 P1 r j m₁ st >>= payLoop O A pk0 pk1 P0 P1 r (j + m₁) m₂ := by
  induction m₁ with
  | zero => intro j st; simp [payLoop_zero]
  | succ m ih =>
    intro j st
    rw [show m + 1 + m₂ = (m + m₂) + 1 by omega, payLoop_succ, payLoop_succ, bind_assoc]
    refine bind_congr fun st' => ?_
    rw [ih, show j + 1 + m = j + (m + 1) by omega]

/-- The loop depends on the receivers only at the payments it makes. -/
theorem payLoop_congr (A : MultiAdversary W PK CT Pub Tag) (pk0 pk1 : PK) (P0 P1 : Pub)
    (r r' : ℕ → Bool) (m : ℕ) : ∀ (j : ℕ), (∀ t, j ≤ t → t < j + m → r t = r' t) →
    ∀ st : A.State, payLoop O A pk0 pk1 P0 P1 r j m st = payLoop O A pk0 pk1 P0 P1 r' j m st := by
  induction m with
  | zero => intro j _ st; rfl
  | succ m ih =>
    intro j h st
    rw [payLoop_succ, payLoop_succ, h j le_rfl (by omega)]
    refine bind_congr fun st' => ih (j + 1) (fun t h1 h2 => h t (by omega) (by omega)) st'

/-- The loop over `n` payments split at payment `i < n`. -/
theorem payLoop_split (A : MultiAdversary W PK CT Pub Tag) (pk0 pk1 : PK) (P0 P1 : Pub)
    (r : ℕ → Bool) {n i : ℕ} (h : i < n) (st : A.State) :
    payLoop O A pk0 pk1 P0 P1 r 0 n st
      = payLoop O A pk0 pk1 P0 P1 r 0 i st >>= fun st =>
          payOne O A i (if r i then pk1 else pk0) (if r i then P1 else P0) st >>=
            payLoop O A pk0 pk1 P0 P1 r (i + 1) (n - (i + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + (m + 1) := ⟨n - (i + 1), by omega⟩
  rw [payLoop_add, show i + (m + 1) - (i + 1) = m by omega, zero_add]
  rfl

/-! ### The hybrids -/

/-- Hybrid `k`: payments `0, ..., k - 1` to receiver 1, the rest to receiver 0. -/
def hyb (A : MultiAdversary W PK CT Pub Tag) (n k : ℕ) : OracleComp W Bool :=
  hybGame O A n (fun j => decide (j < k))

/-- With the bit drawn, the game is the coin over the two fixed-receiver games. -/
theorem multiGame_eq (A : MultiAdversary W PK CT Pub Tag) (n : ℕ) :
    multiGame O A n = (do
      let kp₀ ← O.kg
      let kp₁ ← O.kg
      let sp₀ ← O.spk
      let sp₁ ← O.spk
      let st ← A.pre (kp₀.1, O.pub sp₀) (kp₁.1, O.pub sp₁)
      return (kp₀, kp₁, sp₀, sp₁, st)) >>= fun a => O.coin >>= fun b =>
        (payLoop O A a.1.1 a.2.1.1 (O.pub a.2.2.1) (O.pub a.2.2.2.1) (fun _ => b) 0 n a.2.2.2.2
          >>= A.guess) >>= fun b' => pure (b == b') := by
  simp only [multiGame, bind_assoc, pure_bind]

theorem hybGame_eq (A : MultiAdversary W PK CT Pub Tag) (n : ℕ) (b : Bool) :
    ((do
      let kp₀ ← O.kg
      let kp₁ ← O.kg
      let sp₀ ← O.spk
      let sp₁ ← O.spk
      let st ← A.pre (kp₀.1, O.pub sp₀) (kp₁.1, O.pub sp₁)
      return (kp₀, kp₁, sp₀, sp₁, st)) >>= fun a =>
        payLoop O A a.1.1 a.2.1.1 (O.pub a.2.2.1) (O.pub a.2.2.2.1) (fun _ => b) 0 n a.2.2.2.2
          >>= A.guess) = hyb O A n (if b then n else 0) := by
  simp only [hyb, hybGame, bind_assoc, pure_bind]
  refine bind_congr fun kp₀ => bind_congr fun kp₁ => bind_congr fun sp₀ => bind_congr fun sp₁ =>
    bind_congr fun st => ?_
  rw [payLoop_congr O A _ _ _ _ _ (fun j => decide (j < if b then n else 0)) n 0
    (fun t _ h => by cases b <;> simp_all)]

theorem oneGame_eq {σ : Type} (pre : PK × Pub → PK × Pub → OracleComp W σ)
    (post : σ → CT → Tag → Pub → OracleComp W Bool) :
    oneGame O pre post = (do
      let kp₀ ← O.kg
      let kp₁ ← O.kg
      let sp₀ ← O.spk
      let sp₁ ← O.spk
      let st ← pre (kp₀.1, O.pub sp₀) (kp₁.1, O.pub sp₁)
      return (kp₀, kp₁, sp₀, sp₁, st)) >>= fun a => O.coin >>= fun b =>
        (do
          let e ← O.enc (if b then a.2.1.1 else a.1.1)
          let d ← O.der e.2
          post a.2.2.2.2 e.1 d.2 (O.tw (O.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1))
          >>= fun b' => pure (b == b') := by
  simp only [oneGame, bind_assoc, pure_bind]

theorem oneFixed_eq {σ : Type} (pre : PK × Pub → PK × Pub → OracleComp W σ)
    (post : σ → CT → Tag → Pub → OracleComp W Bool) (b : Bool) :
    ((do
      let kp₀ ← O.kg
      let kp₁ ← O.kg
      let sp₀ ← O.spk
      let sp₁ ← O.spk
      let st ← pre (kp₀.1, O.pub sp₀) (kp₁.1, O.pub sp₁)
      return (kp₀, kp₁, sp₀, sp₁, st)) >>= fun a => (do
          let e ← O.enc (if b then a.2.1.1 else a.1.1)
          let d ← O.der e.2
          post a.2.2.2.2 e.1 d.2 (O.tw (O.pub (if b then a.2.2.2.1 else a.2.2.1)) d.1)))
      = oneFixed O pre post b := by
  simp only [oneFixed, bind_assoc, pure_bind]

/-- **The reduction's game is two adjacent hybrids.** With receiver 1 paid it is hybrid `i + 1`,
with receiver 0 hybrid `i`. -/
theorem oneFixed_red (A : MultiAdversary W PK CT Pub Tag) {n i : ℕ} (h : i < n) (b : Bool) :
    oneFixed O (redPre O A i) (redPost O A n i) b = hyb O A n (if b then i + 1 else i) := by
  simp only [oneFixed, redPre, redPost, hyb, hybGame, bind_assoc, pure_bind]
  refine bind_congr fun kp₀ => bind_congr fun kp₁ => bind_congr fun sp₀ => bind_congr fun sp₁ =>
    bind_congr fun st => ?_
  rw [payLoop_split O A _ _ _ _ _ h, bind_assoc,
    payLoop_congr O A _ _ _ _ (fun j => decide (j < if b then i + 1 else i)) (fun _ => true) i 0
      (fun t _ ht => by cases b <;> simp <;> omega)]
  refine bind_congr fun st' => ?_
  rw [bind_assoc]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, lt_self_iff_false, decide_false, payOne, bind_assoc]
    refine bind_congr fun e => bind_congr fun d => bind_congr fun st'' => ?_
    rw [payLoop_congr O A _ _ _ _ (fun j => decide (j < i)) (fun _ => false) _ (i + 1)
      (fun t ht _ => by simp; omega)]
  · simp only [↓reduceIte, Nat.lt_add_one, decide_true, payOne, bind_assoc]
    refine bind_congr fun e => bind_congr fun d => bind_congr fun st'' => ?_
    rw [payLoop_congr O A _ _ _ _ (fun j => decide (j < i + 1)) (fun _ => false) _ (i + 1)
      (fun t ht _ => by simp; omega)]

/-- For one payment, the game is the one-payment game played by the reduction for hybrid `0`
of `1`, which is the adversary's first phase, then its step on the challenge and its guess. -/
theorem multiGame_one (A : MultiAdversary W PK CT Pub Tag) :
    multiGame O A 1 = oneGame O (redPre O A 0) (redPost O A 1 0) := by
  simp only [multiGame, oneGame, redPre, redPost, payLoop_succ, payLoop_zero, payOne, bind_assoc,
    pure_bind, zero_add, Nat.sub_self]
  refine bind_congr fun kp₀ => bind_congr fun kp₁ => bind_congr fun sp₀ => bind_congr fun sp₁ =>
    bind_congr fun st => bind_congr fun b => ?_
  cases b <;> rfl

/-- **The hybrid argument.** For any semantics `ev` under which a game that draws a fair bit
after a first phase has the distance between its two fixed-bit runs as its bias, the bias of the
game for `n` payments is at most the sum of the biases of the `n` one-payment games played by the
reductions `redPre i` and `redPost n i`. -/
theorem multi_le_sum (ev : OracleComp W Bool → Measure Bool)
    (hcoin : ∀ {α : Type} (pre : OracleComp W α) (rest : α → Bool → OracleComp W Bool),
      (ev (pre >>= fun a => O.coin >>= fun b => rest a b >>= fun b' => pure (b == b'))).boolBias
        = (ev (pre >>= fun a => rest a true)).boolDist (ev (pre >>= fun a => rest a false)))
    (A : MultiAdversary W PK CT Pub Tag) (n : ℕ) :
    (ev (multiGame O A n)).boolBias
      ≤ ∑ i ∈ Finset.range n, (ev (oneGame O (redPre O A i) (redPost O A n i))).boolBias := by
  rw [multiGame_eq, hcoin, hybGame_eq, hybGame_eq]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [Measure.boolDist_comm]
  refine (Measure.boolDist_le_sum_range (fun k => ev (hyb O A n k)) n).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Finset.mem_range.1 hi
  rw [oneGame_eq, hcoin, oneFixed_eq, oneFixed_eq, oneFixed_red O A h, oneFixed_red O A h,
    Measure.boolDist_comm]
  simp only [↓reduceIte, Bool.false_eq_true]

/-! ### Counting the derivation queries -/

section Bounds

variable {p : ι → Prop} [DecidablePred p]

/-- If encapsulation makes no counted query, a derivation one, and the adversary's step `t` at
most `qs t`, the loop over payments `j, ..., j + m - 1` makes at most `∑ (qs (j + t) + 1)`. -/
theorem payLoop_bound (A : MultiAdversary W PK CT Pub Tag) (qs : ℕ → ℕ)
    (henc : ∀ pk, IsQueryBoundP (O.enc pk) p 0) (hder : ∀ k, IsQueryBoundP (O.der k) p 1)
    (hstep : ∀ j st c tag P, IsQueryBoundP (A.step j st c tag P) p (qs j))
    (pk0 pk1 : PK) (P0 P1 : Pub) (r : ℕ → Bool) (m : ℕ) : ∀ (j : ℕ) (st : A.State),
    IsQueryBoundP (payLoop O A pk0 pk1 P0 P1 r j m st) p
      (∑ t ∈ Finset.range m, (qs (j + t) + 1)) := by
  induction m with
  | zero => intro j st; exact isQueryBoundP_pure _ _ _
  | succ m ih =>
    intro j st
    rw [payLoop_succ, Finset.sum_range_succ']
    have hone : IsQueryBoundP (payOne O A j (if r j then pk1 else pk0) (if r j then P1 else P0) st)
        p (qs j + 1) :=
      (isQueryBoundP_bind (henc _) fun e _ => isQueryBoundP_bind (hder _) fun d _ =>
        hstep _ _ _ _ _).mono (by omega)
    refine (isQueryBoundP_bind hone fun st' _ => ih (j + 1) st').mono (le_of_eq ?_)
    rw [add_zero, add_comm]
    exact congrArg (· + _)
      (Finset.sum_congr rfl fun t _ => by rw [show j + 1 + t = j + (t + 1) by omega])

/-- The reduction's first phase makes at most `q₀ + ∑_{t < i} (qs t + 1)` counted queries. -/
theorem redPre_bound (A : MultiAdversary W PK CT Pub Tag) (q₀ : ℕ) (qs : ℕ → ℕ)
    (henc : ∀ pk, IsQueryBoundP (O.enc pk) p 0) (hder : ∀ k, IsQueryBoundP (O.der k) p 1)
    (hpre : ∀ Q0 Q1, IsQueryBoundP (A.pre Q0 Q1) p q₀)
    (hstep : ∀ j st c tag P, IsQueryBoundP (A.step j st c tag P) p (qs j)) (i : ℕ)
    (Q0 Q1 : PK × Pub) :
    IsQueryBoundP (redPre O A i Q0 Q1) p (q₀ + ∑ t ∈ Finset.range i, (qs t + 1)) :=
  (isQueryBoundP_bind (hpre _ _) fun st _ =>
    isQueryBoundP_bind (payLoop_bound O A qs henc hder hstep _ _ _ _ _ i 0 st) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (le_of_eq (by simp))

/-- The reduction's second phase makes at most
`qs i + ∑_{t < n - (i + 1)} (qs (i + 1 + t) + 1) + qg` counted queries. -/
theorem redPost_bound (A : MultiAdversary W PK CT Pub Tag) (qs : ℕ → ℕ) (qg : ℕ)
    (henc : ∀ pk, IsQueryBoundP (O.enc pk) p 0) (hder : ∀ k, IsQueryBoundP (O.der k) p 1)
    (hstep : ∀ j st c tag P, IsQueryBoundP (A.step j st c tag P) p (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) p qg) (n i : ℕ)
    (z : A.State × (PK × Pub) × (PK × Pub)) (c : CT) (tag : Tag) (P : Pub) :
    IsQueryBoundP (redPost O A n i z c tag P) p
      (qs i + ∑ t ∈ Finset.range (n - (i + 1)), (qs (i + 1 + t) + 1) + qg) :=
  (isQueryBoundP_bind (hstep _ _ _ _ _) fun st _ => isQueryBoundP_bind
    (payLoop_bound O A qs henc hder hstep _ _ _ _ _ _ (i + 1) st) fun st _ => hguess st).mono
      (le_of_eq (add_assoc _ _ _).symm)

end Bounds

/-- The two phases' budgets add up to the adversary's total plus the `n - 1` payments the
reduction computes. -/
theorem budget_sum (q₀ qg : ℕ) (qs : ℕ → ℕ) {n i : ℕ} (h : i < n) :
    (q₀ + ∑ t ∈ Finset.range i, (qs t + 1))
        + (qs i + ∑ t ∈ Finset.range (n - (i + 1)), (qs (i + 1 + t) + 1) + qg)
      = q₀ + ∑ t ∈ Finset.range n, qs t + qg + (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + (m + 1) := ⟨n - (i + 1), by omega⟩
  rw [show i + (m + 1) - (i + 1) = m by omega, Finset.sum_range_add, Finset.sum_range_succ']
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    add_zero]
  have e : ∑ t ∈ Finset.range m, qs (i + (t + 1)) = ∑ t ∈ Finset.range m, qs (i + 1 + t) :=
    Finset.sum_congr rfl fun t _ => by rw [show i + (t + 1) = i + 1 + t by omega]
  rw [e]
  omega

end Generic

/-! ## Suites in the standard model -/

section Standard

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type) [SampleableType S.Priv]

/-- The world of `unlinkGame`: the suite's KEM over coins, and the derivation oracle. -/
noncomputable def stdOps : Ops (unifSpec + deriveSpec s S Tag) s.kem.PK s.kem.SK s.kem.CT
    s.kem.SS S.Priv S.Pub S.Tweak Tag where
  kg := liftM s.kem.toScheme.keygen
  spk := liftM ($ᵗ S.Priv)
  pub := S.pub
  coin := liftM ($ᵗ Bool)
  enc pk := liftM (s.kem.toScheme.encaps pk)
  der k := (query (spec := unifSpec + deriveSpec s S Tag) (.inr k) : OracleComp _ (S.Tweak × Tag))
  tw := S.tweakPub

/-- An adversary against `n` payments under suite `s`, with the derivation oracle throughout. -/
abbrev MultiUnlinkAdversary :=
  MultiAdversary (unifSpec + deriveSpec s S Tag) s.kem.PK s.kem.CT S.Pub Tag

/-- Receiver unlinkability for `n` payments under suite `s`: two receivers, a hidden bit picking
the one paid all `n` times, the adversary told each announcement in turn, and its guess. -/
noncomputable def multiUnlinkGame (A : MultiUnlinkAdversary s S Tag) (n : ℕ) :
    OracleComp (unifSpec + deriveSpec s S Tag) Bool :=
  multiGame (stdOps s S Tag) A n

/-- The reduction to one payment for hybrid `i` of `n`: payments before `i` to receiver 1, the
challenge as payment `i`, payments after `i` to receiver 0, each computed from the public keys
with the reduction's own derivation queries. -/
noncomputable def redHyb (A : MultiUnlinkAdversary s S Tag) (n i : ℕ) : UnlinkAdversary s S Tag where
  State := A.State × (s.kem.PK × S.Pub) × (s.kem.PK × S.Pub)
  pre := redPre (stdOps s S Tag) A i
  post := redPost (stdOps s S Tag) A n i

variable [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)]

/-- The unlinkability advantage for `n` payments, the Boolean bias of the game under VCVio's
random-oracle runtime. -/
noncomputable def multiUnlinkAdvantage (A : MultiUnlinkAdversary s S Tag) (n : ℕ) : ℝ≥0∞ :=
  ((ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist (multiUnlinkGame s S Tag A n)).boolBias

/-- For one payment, the advantage is the one-payment advantage of `redHyb A 1 0`, which plays
`A`'s first phase, then its step on the challenge and its guess. -/
theorem multiUnlinkAdvantage_one (A : MultiUnlinkAdversary s S Tag) :
    multiUnlinkAdvantage s S Tag A 1 = unlinkAdvantage s S Tag (redHyb s S Tag A 1 0) := by
  unfold multiUnlinkAdvantage multiUnlinkGame
  rw [multiGame_one]
  rfl

/-- **The hybrid, standard model.** The advantage for `n` payments is at most the sum of the
one-payment advantages of the `n` reductions. -/
theorem multi_le_sum_std (A : MultiUnlinkAdversary s S Tag) (n : ℕ) :
    multiUnlinkAdvantage s S Tag A n
      ≤ ∑ i ∈ Finset.range n, unlinkAdvantage s S Tag (redHyb s S Tag A n i) :=
  multi_le_sum (stdOps s S Tag) (fun X => (ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist X)
    (fun pre rest => AnoROM.boolBias_coin pre rest) A n

omit [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
theorem stdOps_enc (pk : s.kem.PK) :
    IsQueryBoundP ((stdOps s S Tag).enc pk) (fun t => isDerive t = true) 0 :=
  (isQueryBoundP_congr_pred fun t => by rcases t with n | x <;> rfl).1
    (isQueryBoundP_liftM_isRight _)

omit [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)] in
theorem stdOps_der (k : s.kem.SS) :
    IsQueryBoundP ((stdOps s S Tag).der k) (fun t => isDerive t = true) 1 :=
  (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos

/-- **Receiver unlinkability, `n` payments, standard model.** For a suite in the standard model,
a spend scheme whose tweak hides the spending key, and an adversary whose first phase, step `j`
and guess make at most `q₀`, `qs j` and `qg` derivation queries, `n` times the one-payment bound
of `unlinkability`, one term per hybrid, each with the derivation queries of all `n` payments:
the adversary's `Q = q₀ + ∑_{j < n} qs j + qg` and the `n - 1` payments the reduction computes.

    multiUnlinkAdvantage A n ≤ ∑_{i < n} (Adv^{IND-CCA}(redInd true (redHyb A n i))
                                         + Adv^{IND-CCA}(redInd false (redHyb A n i))
                                         + 2 (Q + n - 1) / |SS|
                                         + Adv^{ANO-CCA}(redAno (redHyb A n i))). -/
theorem multi_unlinkability [Fintype s.kem.SS] (hT : TweakHides S Tag)
    (A : MultiUnlinkAdversary s S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => isDerive t = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    multiUnlinkAdvantage s S Tag A n
      ≤ ∑ i ∈ Finset.range n,
          (s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
              (redInd s S Tag true (redHyb s S Tag A n i))
            + s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
              (redInd s S Tag false (redHyb s S Tag A n i))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
            + s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp
              (redAno s S Tag (redHyb s S Tag A n i))) := by
  refine (multi_le_sum_std s S Tag A n).trans (Finset.sum_le_sum fun i hi => ?_)
  have h := Finset.mem_range.1 hi
  rw [← budget_sum q₀ qg qs h]
  exact unlinkability s S Tag hT (redHyb s S Tag A n i) _ _
    (redPre_bound (stdOps s S Tag) A q₀ qs (stdOps_enc s S Tag) (stdOps_der s S Tag) hpre hstep i)
    (redPost_bound (stdOps s S Tag) A qs qg (stdOps_enc s S Tag) (stdOps_der s S Tag) hstep hguess
      n i)

/-- **`n` times the one-payment bound, standard model.** If every one-payment adversary whose
phases make at most `q₁` and `q₂` derivation queries has advantage at most `δ (q₁ + q₂)`, then
every adversary against `n` payments whose phases make at most `q₀`, `qs j` and `qg` has advantage
at most `n * δ (Q + n - 1)`, with `Q = q₀ + ∑_{j < n} qs j + qg`. -/
theorem multi_le_mul (δ : ℕ → ℝ≥0∞)
    (hone : ∀ (B : UnlinkAdversary s S Tag) (q₁ q₂ : ℕ),
      (∀ P0 P1, IsQueryBoundP (B.pre P0 P1) (fun t => isDerive t = true) q₁) →
      (∀ st c tag P, IsQueryBoundP (B.post st c tag P) (fun t => isDerive t = true) q₂) →
      unlinkAdvantage s S Tag B ≤ δ (q₁ + q₂))
    (A : MultiUnlinkAdversary s S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => isDerive t = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    multiUnlinkAdvantage s S Tag A n ≤ n * δ (q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1)) := by
  refine (multi_le_sum_std s S Tag A n).trans ?_
  calc _ ≤ ∑ _i ∈ Finset.range n, δ (q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1)) :=
        Finset.sum_le_sum fun i hi => by
          rw [← budget_sum q₀ qg qs (Finset.mem_range.1 hi)]
          exact hone (redHyb s S Tag A n i) _ _
            (redPre_bound (stdOps s S Tag) A q₀ qs (stdOps_enc s S Tag) (stdOps_der s S Tag) hpre
              hstep i)
            (redPost_bound (stdOps s S Tag) A qs qg (stdOps_enc s S Tag) (stdOps_der s S Tag) hstep
              hguess n i)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **The suite's own terms.** Any one-payment bound in the form of `UnlinkabilityBound` gives
the bound for `n` payments: one term per hybrid, with the reductions applied to `redHyb A n i`
and the derivation queries of all `n` payments. -/
theorem multi_unlinkability_of_bound [Fintype s.kem.SS]
    (indRed : Bool → UnlinkAdversary s S Tag → s.model.scheme.IND_CCA_Adversary)
    (anoRed : UnlinkAdversary s S Tag → s.model.scheme.ANO_CCA_Adversary)
    (hB : UnlinkabilityBound s S Tag indRed anoRed)
    (A : MultiUnlinkAdversary s S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => isDerive t = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    multiUnlinkAdvantage s S Tag A n
      ≤ ∑ i ∈ Finset.range n,
          ((s.indAdvantage (s.indReduction (indRed true (redHyb s S Tag A n i)))
              + s.indSlack (indRed true (redHyb s S Tag A n i)))
            + (s.indAdvantage (s.indReduction (indRed false (redHyb s S Tag A n i)))
              + s.indSlack (indRed false (redHyb s S Tag A n i)))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
            + (s.anoAdvantage (s.anoReduction (anoRed (redHyb s S Tag A n i)))
              + s.anoSlack (anoRed (redHyb s S Tag A n i)))) := by
  refine (multi_le_sum_std s S Tag A n).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← budget_sum q₀ qg qs (Finset.mem_range.1 hi)]
  exact hB (redHyb s S Tag A n i) _ _
    (redPre_bound (stdOps s S Tag) A q₀ qs (stdOps_enc s S Tag) (stdOps_der s S Tag) hpre hstep i)
    (redPost_bound (stdOps s S Tag) A qs qg (stdOps_enc s S Tag) (stdOps_der s S Tag) hstep hguess
      n i)

end Standard

/-- **Every suite cited in the standard model** (`ERCSuite.ofCited`: ML-KEM-1024's suite and the
toy suites), when the tweak hides the spending key: the bound for `n` payments on the suite's own
terms, through `unlinkabilityBound_ofCited`. -/
theorem multi_unlinkability_ofCited (S : SpendScheme) (Tag : Type) [SampleableType S.Priv]
    [SampleableType (S.Tweak × Tag)] (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] [DecidableEq K.SS] [Fintype K.SS] (h : K.Correct) (ic ac : String)
    (hT : TweakHides S Tag) (A : MultiUnlinkAdversary (ERCSuite.ofCited K h ic ac) S Tag)
    (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => isDerive t = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => isDerive t = true) qg) :
    multiUnlinkAdvantage (ERCSuite.ofCited K h ic ac) S Tag A n
      ≤ ∑ i ∈ Finset.range n,
          (((ERCSuite.ofCited K h ic ac).indAdvantage ((ERCSuite.ofCited K h ic ac).indReduction
                (redInd (ERCSuite.ofCited K h ic ac) S Tag true
                  (redHyb (ERCSuite.ofCited K h ic ac) S Tag A n i)))
              + (ERCSuite.ofCited K h ic ac).indSlack (redInd (ERCSuite.ofCited K h ic ac) S Tag true
                  (redHyb (ERCSuite.ofCited K h ic ac) S Tag A n i)))
            + ((ERCSuite.ofCited K h ic ac).indAdvantage ((ERCSuite.ofCited K h ic ac).indReduction
                (redInd (ERCSuite.ofCited K h ic ac) S Tag false
                  (redHyb (ERCSuite.ofCited K h ic ac) S Tag A n i)))
              + (ERCSuite.ofCited K h ic ac).indSlack (redInd (ERCSuite.ofCited K h ic ac) S Tag false
                  (redHyb (ERCSuite.ofCited K h ic ac) S Tag A n i)))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card (ERCSuite.ofCited K h ic ac).kem.SS : ℝ≥0∞)⁻¹)
            + ((ERCSuite.ofCited K h ic ac).anoAdvantage ((ERCSuite.ofCited K h ic ac).anoReduction
                (redAno (ERCSuite.ofCited K h ic ac) S Tag
                  (redHyb (ERCSuite.ofCited K h ic ac) S Tag A n i)))
              + (ERCSuite.ofCited K h ic ac).anoSlack (redAno (ERCSuite.ofCited K h ic ac) S Tag
                  (redHyb (ERCSuite.ofCited K h ic ac) S Tag A n i)))) :=
  multi_unlinkability_of_bound (ERCSuite.ofCited K h ic ac) S Tag
    (fun b B => redInd (ERCSuite.ofCited K h ic ac) S Tag b B)
    (redAno (ERCSuite.ofCited K h ic ac) S Tag)
    (unlinkabilityBound_ofCited S Tag K h ic ac hT) A n q₀ qg qs hpre hstep hguess

/-! ## A KEM in the random oracle model, and X-Wing's suite -/

section ROM

open UnlinkROM

variable {D : Type} [DecidableEq D] {R : Type} [SampleableType R] {SS PK SK CT : Type}
  (S : SpendScheme) (Tag : Type) [SampleableType S.Priv]
  (kem : KEMScheme (OracleComp (unifSpec + (D →ₒ R))) SS PK SK CT)

/-- The world of `UnlinkROM.unlinkGameR`: the KEM over coins and the model's oracle `D →ₒ R`,
and the derivation oracle beside them. -/
noncomputable def romOps : Ops (WSpec D R SS S Tag) PK SK CT SS S.Priv S.Pub S.Tweak Tag where
  kg := liftV kem.keygen
  spk := liftV (liftM ($ᵗ S.Priv))
  pub := S.pub
  coin := liftV (liftM ($ᵗ Bool))
  enc pk := liftV (kem.encaps pk)
  der k := (query (spec := WSpec D R SS S Tag) (.inr k) : OracleComp _ (S.Tweak × Tag))
  tw := S.tweakPub

/-- An adversary against `n` payments in the random oracle model, with the model's oracle beside
the derivations. -/
abbrev MultiUnlinkAdversaryR (D R SS PK CT : Type) (S : SpendScheme) (Tag : Type) :=
  MultiAdversary (WSpec D R SS S Tag) PK CT S.Pub Tag

/-- Receiver unlinkability for `n` payments, for a KEM in the random oracle model. -/
noncomputable def multiUnlinkGameR (A : MultiUnlinkAdversaryR D R SS PK CT S Tag) (n : ℕ) :
    OracleComp (WSpec D R SS S Tag) Bool :=
  multiGame (romOps S Tag kem) A n

/-- The reduction to one payment for hybrid `i` of `n`, in the random oracle model. It passes
the adversary's queries to the model's oracle through to its own, and its encapsulations query
that oracle too. -/
noncomputable def redHybR (A : MultiUnlinkAdversaryR D R SS PK CT S Tag) (n i : ℕ) :
    UnlinkAdversaryR D R SS PK CT S Tag where
  State := A.State × (PK × S.Pub) × (PK × S.Pub)
  pre := redPre (romOps S Tag kem) A i
  post := redPost (romOps S Tag kem) A n i

variable [DecidableEq SS] [SampleableType (S.Tweak × Tag)]

/-- The unlinkability advantage for `n` payments in the random oracle model: the derivations
sampled inside, the model's oracle outside, as in `UnlinkROM.unlinkAdvantageR`. -/
noncomputable def multiUnlinkAdvantageR (A : MultiUnlinkAdversaryR D R SS PK CT S Tag) (n : ℕ) :
    ℝ≥0∞ :=
  ((ProbCompRuntime.rom (D →ₒ R)).evalDist
    ((simulateQ innerSecond (multiUnlinkGameR S Tag kem A n)).run' ∅)).boolBias

omit [SampleableType S.Priv] in
/-- A game that draws a fair bit after a first phase, with the derivations sampled inside and the
model's oracle outside, has the distance between its two fixed-bit runs as its bias. -/
theorem boolBias_coinW {α : Type} (pre : OracleComp (WSpec D R SS S Tag) α)
    (rest : α → Bool → OracleComp (WSpec D R SS S Tag) Bool) :
    ((ProbCompRuntime.rom (D →ₒ R)).evalDist ((simulateQ innerSecond (pre >>= fun a =>
        (liftV (SS := SS) (T := S.Tweak × Tag)
          (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool)) >>= fun b =>
          rest a b >>= fun b' => pure (b == b'))).run' ∅)).boolBias
      = ((ProbCompRuntime.rom (D →ₒ R)).evalDist
            ((simulateQ innerSecond (pre >>= fun a => rest a true)).run' ∅)).boolDist
          ((ProbCompRuntime.rom (D →ₒ R)).evalDist
            ((simulateQ innerSecond (pre >>= fun a => rest a false)).run' ∅)) := by
  have hrun : ∀ {β : Type} (x : OracleComp (WSpec D R SS S Tag) β)
      (f : β → OracleComp (WSpec D R SS S Tag) Bool),
      (simulateQ innerSecond (x >>= f)).run' ∅
        = (simulateQ innerSecond x).run ∅ >>= fun z => (simulateQ innerSecond (f z.1)).run' z.2 := by
    intro β x f
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  have hc : ∀ z : α × (SS →ₒ (S.Tweak × Tag)).QueryCache,
      (simulateQ innerSecond ((liftV (SS := SS) (T := S.Tweak × Tag)
          (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool)) >>= fun b =>
          rest z.1 b >>= fun b' => pure (b == b'))).run' z.2
        = (liftM ($ᵗ Bool) : OracleComp (unifSpec + (D →ₒ R)) Bool) >>= fun b =>
            (simulateQ innerSecond (rest z.1 b)).run' z.2 >>= fun b' => pure (b == b') := by
    intro z
    simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure,
      liftV_second, map_bind, bind_map_left, map_pure]
  rw [hrun, hrun, hrun]
  simp only [hc]
  exact AnoROM.boolBias_coin (D := D) (R := R) ((simulateQ innerSecond pre).run ∅)
    (fun z b => (simulateQ innerSecond (rest z.1 b)).run' z.2)

/-- **The hybrid, random oracle model.** The advantage for `n` payments is at most the sum of the
one-payment advantages of the `n` reductions. -/
theorem multi_le_sumR (A : MultiUnlinkAdversaryR D R SS PK CT S Tag) (n : ℕ) :
    multiUnlinkAdvantageR S Tag kem A n
      ≤ ∑ i ∈ Finset.range n, unlinkAdvantageR S Tag kem (redHybR S Tag kem A n i) :=
  multi_le_sum (romOps S Tag kem)
    (fun X => (ProbCompRuntime.rom (D →ₒ R)).evalDist ((simulateQ innerSecond X).run' ∅))
    (fun pre rest => boolBias_coinW S Tag pre rest) A n

omit [DecidableEq D] [SampleableType R] [DecidableEq SS] [SampleableType (S.Tweak × Tag)] in
theorem romOps_enc (pk : PK) :
    IsQueryBoundP ((romOps S Tag kem).enc pk) (fun t => t.isRight = true) 0 :=
  liftV_bound _

omit [DecidableEq D] [SampleableType R] [DecidableEq SS] [SampleableType (S.Tweak × Tag)] in
theorem romOps_der (k : SS) :
    IsQueryBoundP ((romOps S Tag kem).der k) (fun t => t.isRight = true) 1 :=
  (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos

/-- **Receiver unlinkability, `n` payments, random oracle model.** For a KEM whose key generation
makes no oracle query (`hkg`), a spend scheme whose tweak hides the spending key, and an adversary
whose first phase, step `j` and guess make at most `q₀`, `qs j` and `qg` derivation queries, `n`
times the one-payment bound of `UnlinkROM.unlinkabilityR`, each term with the derivation queries
of all `n` payments, `Q + n - 1` for `Q = q₀ + ∑_{j < n} qs j + qg`. -/
theorem multi_unlinkabilityR [DecidableEq CT] [SampleableType SS] [Fintype SS]
    (kg : ProbComp (PK × SK)) (hkg : kem.keygen = liftM kg) (hT : TweakHides S Tag)
    (A : MultiUnlinkAdversaryR D R SS PK CT S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => t.isRight = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => t.isRight = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qg) :
    multiUnlinkAdvantageR S Tag kem A n
      ≤ ∑ i ∈ Finset.range n,
          (kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R))
              (redIndR S Tag kem true (redHybR S Tag kem A n i))
            + kem.IND_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R))
              (redIndR S Tag kem false (redHybR S Tag kem A n i))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card SS : ℝ≥0∞)⁻¹)
            + kem.ANO_CCA_Advantage (ProbCompRuntime.rom (D →ₒ R))
              (redAnoR S Tag kem (redHybR S Tag kem A n i))) := by
  refine (multi_le_sumR S Tag kem A n).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← budget_sum q₀ qg qs (Finset.mem_range.1 hi)]
  exact unlinkabilityR S Tag kem kg hkg hT (redHybR S Tag kem A n i) _ _
    (redPre_bound (romOps S Tag kem) A q₀ qs (romOps_enc S Tag kem) (romOps_der S Tag kem) hpre
      hstep i)
    (redPost_bound (romOps S Tag kem) A qs qg (romOps_enc S Tag kem) (romOps_der S Tag kem) hstep
      hguess n i)

/-- **`n` times the one-payment bound, random oracle model.** If every one-payment adversary
whose phases make at most `q₁` and `q₂` derivation queries has advantage at most `δ (q₁ + q₂)`,
every adversary against `n` payments has advantage at most `n * δ (Q + n - 1)`. -/
theorem multi_le_mulR (δ : ℕ → ℝ≥0∞)
    (hone : ∀ (B : UnlinkAdversaryR D R SS PK CT S Tag) (q₁ q₂ : ℕ),
      (∀ P0 P1, IsQueryBoundP (B.pre P0 P1) (fun t => t.isRight = true) q₁) →
      (∀ st c tag P, IsQueryBoundP (B.post st c tag P) (fun t => t.isRight = true) q₂) →
      unlinkAdvantageR S Tag kem B ≤ δ (q₁ + q₂))
    (A : MultiUnlinkAdversaryR D R SS PK CT S Tag) (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => t.isRight = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => t.isRight = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qg) :
    multiUnlinkAdvantageR S Tag kem A n
      ≤ n * δ (q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1)) := by
  refine (multi_le_sumR S Tag kem A n).trans ?_
  calc _ ≤ ∑ _i ∈ Finset.range n, δ (q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1)) :=
        Finset.sum_le_sum fun i hi => by
          rw [← budget_sum q₀ qg qs (Finset.mem_range.1 hi)]
          exact hone (redHybR S Tag kem A n i) _ _
            (redPre_bound (romOps S Tag kem) A q₀ qs (romOps_enc S Tag kem) (romOps_der S Tag kem)
              hpre hstep i)
            (redPost_bound (romOps S Tag kem) A qs qg (romOps_enc S Tag kem)
              (romOps_der S Tag kem) hstep hguess n i)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end ROM

section XWing

open XWingROM UnlinkROM

variable (M : KEM) [SampleableType M.Coins] [DecidableEq M.CT] [DecidableEq M.SS]
  [SampleableType M.SS] (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G]
  [Module F G] [DecidableEq G] (g : G) (Key : Type) [SampleableType Key] [DecidableEq Key]
  [Fintype Key] (H : M.SS × G × G × G → Key)
  (S : SpendScheme) (Tag : Type) [SampleableType S.Priv] [SampleableType (S.Tweak × Tag)]

omit [SampleableType M.SS] in
/-- **Receiver unlinkability for X-Wing, `n` payments**, in the random oracle model:
`multi_unlinkabilityR` for `xwingRO`, the scheme of `xwingSuite`'s model, whose combiner is the
oracle. -/
theorem xwing_multi_unlinkability (hT : TweakHides S Tag)
    (A : MultiUnlinkAdversaryR (M.SS × G × G × G) Key Key (M.PK × G) (M.CT × G) S Tag)
    (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => t.isRight = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => t.isRight = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qg) :
    multiUnlinkAdvantageR S Tag (xwingRO M F g Key) A n
      ≤ ∑ i ∈ Finset.range n,
          ((xwingRO M F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
              (redIndR S Tag (xwingRO M F g Key) true (redHybR S Tag (xwingRO M F g Key) A n i))
            + (xwingRO M F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
              (redIndR S Tag (xwingRO M F g Key) false (redHybR S Tag (xwingRO M F g Key) A n i))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card Key : ℝ≥0∞)⁻¹)
            + (xwingRO M F g Key).ANO_CCA_Advantage (ProbCompRuntime.rom (roSpec M (G := G) Key))
              (redAnoR S Tag (xwingRO M F g Key) (redHybR S Tag (xwingRO M F g Key) A n i))) :=
  multi_unlinkabilityR S Tag (xwingRO M F g Key) _ (keygen_lift M F g Key) hT A n q₀ qg qs hpre
    hstep hguess

/-- **The bound for `n` payments on `xwingSuite`'s own terms.** Each hybrid's IND-CCA and ANO-CCA
terms are bounded by the suite's fields `ind_cca` and `ano_cca`, as in
`UnlinkROM.xwingSuite_unlinkability`. -/
theorem xwingSuite_multi_unlinkability (hM : M.Correct) (hT : TweakHides S Tag)
    (A : MultiUnlinkAdversaryR (M.SS × G × G × G) Key Key (M.PK × G) (M.CT × G) S Tag)
    (n q₀ qg : ℕ) (qs : ℕ → ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => t.isRight = true) q₀)
    (hstep : ∀ j st c tag P,
      IsQueryBoundP (A.step j st c tag P) (fun t => t.isRight = true) (qs j))
    (hguess : ∀ st, IsQueryBoundP (A.guess st) (fun t => t.isRight = true) qg) :
    multiUnlinkAdvantageR S Tag (xwingRO M F g Key) A n
      ≤ ∑ i ∈ Finset.range n,
          (((xwingSuite M F g Key H hM).indAdvantage ((xwingSuite M F g Key H hM).indReduction
                (redIndR S Tag (xwingRO M F g Key) true (redHybR S Tag (xwingRO M F g Key) A n i)))
              + (xwingSuite M F g Key H hM).indSlack
                (redIndR S Tag (xwingRO M F g Key) true (redHybR S Tag (xwingRO M F g Key) A n i)))
            + ((xwingSuite M F g Key H hM).indAdvantage ((xwingSuite M F g Key H hM).indReduction
                (redIndR S Tag (xwingRO M F g Key) false (redHybR S Tag (xwingRO M F g Key) A n i)))
              + (xwingSuite M F g Key H hM).indSlack
                (redIndR S Tag (xwingRO M F g Key) false (redHybR S Tag (xwingRO M F g Key) A n i)))
            + 2 * ((q₀ + ∑ j ∈ Finset.range n, qs j + qg + (n - 1) : ℕ)
              * (Fintype.card Key : ℝ≥0∞)⁻¹)
            + ((xwingSuite M F g Key H hM).anoAdvantage ((xwingSuite M F g Key H hM).anoReduction
                (redAnoR S Tag (xwingRO M F g Key) (redHybR S Tag (xwingRO M F g Key) A n i)))
              + (xwingSuite M F g Key H hM).anoSlack
                (redAnoR S Tag (xwingRO M F g Key) (redHybR S Tag (xwingRO M F g Key) A n i)))) := by
  refine (multi_le_sumR S Tag (xwingRO M F g Key) A n).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← budget_sum q₀ qg qs (Finset.mem_range.1 hi)]
  exact xwingSuite_unlinkability M F g Key H S Tag hM hT _ _ _
    (redPre_bound (romOps S Tag (xwingRO M F g Key)) A q₀ qs (romOps_enc S Tag _)
      (romOps_der S Tag _) hpre hstep i)
    (redPost_bound (romOps S Tag (xwingRO M F g Key)) A qs qg (romOps_enc S Tag _)
      (romOps_der S Tag _) hstep hguess n i)

end XWing

end UnlinkMulti

end PQSAP
