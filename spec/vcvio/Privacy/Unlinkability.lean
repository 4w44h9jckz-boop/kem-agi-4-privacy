/-
Privacy/Unlinkability.lean -- the generic privacy statement: a payment under an `ERCSuite`
does not reveal which of two receivers it is for (receiver unlinkability, one payment), with
the ERC's derivations (the view tag of Section 3 and the tweak of Section 10.4) as a random
oracle.

DEFINED: the game (`unlinkGame`), its advantage under VCVio's random-oracle runtime
(`unlinkAdvantage`), and the bound the theorem asserts (`UnlinkabilityBound`).

THE THEOREM, STATED, NOT PROVED. For an adversary `A` that makes at most `q` derivation
queries, with `B_ind A` and `B_ano A` the reductions described below,

  unlinkAdvantage A ≤ 2 * (IND-CCA advantage of B_ind A + q / |SS|)
                     + ANO-CCA advantage of B_ano A,

and by the suite's fields (`ERCSuite.ind_cca`, `ERCSuite.ano_cca`) each advantage is at most
the suite's stated assumption on its named reduction plus its slack. So the bound reaches the
listed suite's IND-CCA and ANO-CCA terms and nothing else, and with the list-level
non-interference of `Lists.lean`, only the chosen suite's terms. The proof hops through:

  1. the real game;
  2. the derivation oracle answering the challenge secret with fresh randomness, which differs
     only if `A` queries that secret: bounded by `B_ind A`, which embeds its IND-CCA challenge
     and watches `A`'s queries for the challenge key, plus `q / |SS|` for a random key;
  3. the stealth key `spend_pk + t * G` with `t` uniform, which no longer depends on the
     receiver when the tweak acts transitively (true for secp256k1's scalars, an assumption on
     the abstract spend scheme here);
  4. only the ciphertext left depending on the receiver: bounded by `B_ano A`, which runs `A`
     on its ANO-CCA challenge ciphertext with a random tag and stealth key.

What remains: `B_ind` and `B_ano` as VCVio programs (each simulates the derivation oracle
lazily), the hops as distributional equalities and the bad-event bound of hop 2, and the
transitivity hypothesis of hop 3. With them `UnlinkabilityBound` becomes a theorem for a suite
in the standard model; for arbitrary reductions it is not one, since an adversary type carries
no resource bound. For a suite whose terms are in the random oracle model (X-Wing, whose
combiner is the oracle), the game below runs the suite's KEM with its combiner as a function
(`s.kem`); a proof must first run it with the model's scheme and oracle (`s.model`) beside the
derivation oracle, which this file does not do yet.
-/
import VCVio.CryptoFoundations.KeyEncapMech.ANO
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import Privacy.Suite

open OracleComp OracleSpec ENNReal

namespace PQSAP

section Unlinkability

variable (s : ERCSuite) (S : SpendScheme) (Tag : Type)

/-- The derivations as one random oracle on the suite's shared secret: the tweak and the view
tag (Sections 10.4 and 3). -/
abbrev deriveSpec : OracleSpec s.kem.SS := s.kem.SS →ₒ (S.Tweak × Tag)

/-- An unlinkability adversary: it sees both receivers' meta-addresses (viewing key and
spending key), then one announcement (ciphertext, view tag, stealth key), and guesses the
receiver. It may query the derivation oracle throughout. -/
structure UnlinkAdversary where
  State : Type
  pre : s.kem.PK × S.Pub → s.kem.PK × S.Pub →
    OracleComp (unifSpec + deriveSpec s S Tag) State
  post : State → s.kem.CT → Tag → S.Pub → OracleComp (unifSpec + deriveSpec s S Tag) Bool

variable [SampleableType S.Priv]

/-- Receiver unlinkability for one payment under suite `s`: two receivers, a hidden bit
picking the one paid, and the adversary's guess. -/
noncomputable def unlinkGame (A : UnlinkAdversary s S Tag) :
    OracleComp (unifSpec + deriveSpec s S Tag) Bool := do
  let kp₀ ← liftM s.kem.toScheme.keygen
  let kp₁ ← liftM s.kem.toScheme.keygen
  let sp₀ ← liftM ($ᵗ S.Priv)
  let sp₁ ← liftM ($ᵗ S.Priv)
  let st ← A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)
  let b ← liftM ($ᵗ Bool)
  let e ← liftM (s.kem.toScheme.encaps (if b then kp₁.1 else kp₀.1))
  let d ← (query (spec := unifSpec + deriveSpec s S Tag) (.inr e.2) : OracleComp _ (S.Tweak × Tag))
  let b' ← A.post st e.1 d.2 (S.tweakPub (S.pub (if b then sp₁ else sp₀)) d.1)
  return (b == b')

variable [DecidableEq s.kem.SS] [SampleableType (S.Tweak × Tag)]

/-- The unlinkability advantage, the Boolean bias of the game under VCVio's random-oracle
runtime. -/
noncomputable def unlinkAdvantage (A : UnlinkAdversary s S Tag) : ℝ≥0∞ :=
  ((ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist (unlinkGame s S Tag A)).boolBias

/-- The bound the theorem asserts, for the reductions `indRed` and `anoRed` and a query bound
`q`. It is a theorem once `indRed` and `anoRed` are the programs described above; for
arbitrary maps it is not one. -/
def UnlinkabilityBound (indRed : UnlinkAdversary s S Tag → s.model.scheme.IND_CCA_Adversary)
    (anoRed : UnlinkAdversary s S Tag → s.model.scheme.ANO_CCA_Adversary)
    (queryTerm : UnlinkAdversary s S Tag → ℝ≥0∞) : Prop :=
  ∀ A, unlinkAdvantage s S Tag A
    ≤ 2 * (s.indAdvantage (s.indReduction (indRed A)) + s.indSlack (indRed A) + queryTerm A)
      + (s.anoAdvantage (s.anoReduction (anoRed A)) + s.anoSlack (anoRed A))

end Unlinkability

end PQSAP
