/-
Privacy/XWing.lean -- X-Wing as the first suite with privacy terms (ERC `c43bf11`, suite `0x01`).

X-Wing is ML-KEM-768 with X25519, combined by SHA3-256 over both shared secrets, the X25519
ciphertext and the X25519 public key (draft-connolly-cfrg-xwing-kem). Here:

* X25519 is a Diffie-Hellman KEM over a group `G` with commutative scalars `F` (a prime field
  for X25519's subgroup) and a generator `g`
  (`dhKEM`; the curve, its clamping and its encodings are not modelled). Its correctness is
  proved (`dhKEM_correct`).
* PROVED, with no hardness assumption: the DH half's ciphertext does not depend on the
  receiver's key (`dhKEM_ciphertext_eq`, `dhKEM_ciphertext_indep`), so for an anonymity
  adversary that sees only ciphertexts, the two branches of VCVio's ANO-CPA experiment are the
  same computation (`dhKEM_ano_experiment_ciphertextOnly`): weak anonymity.
* DEFINED: the hybrid with the combiner as a random oracle (`hybridRO`), as a VCVio
  `KEMScheme` over `unifSpec + combinerSpec`, to run under `ProbCompRuntime.rom`.
* PROVED, in `Privacy/HybridINDCCA.lean`, in the standard model: a hybrid in this shape
  (`hybridKEM`, the combiner a function `F` keyed by the first half's secret) is IND-CCA if its
  first half is perfectly correct and IND-CCA and `F` is a one-point PRF:
  `Adv(A) ≤ Adv₁(redFirst true A) + prfAdvantage F (redPRF A) + Adv₁(redFirst false A)`
  (`hybrid_indcca_of_first`).
* PROVED, in `Privacy/HybridINDCCASecond.lean`, in the standard model: the same hybrid is
  IND-CCA if its second half is IND-CCA, its first half is C2PRI, both are correct, and `F`
  keyed by the second half's secret is a one-point PRF (`hybrid_indcca_of_second`). This does
  not cover X-Wing's X25519, which as a raw Diffie-Hellman KEM (`dhKEM`) is not IND-CCA:
  decapsulating `2 • c*` returns `2 • ss*`.
* PROVED, in `Privacy/XWingROM.lean`, in the random oracle model: X-Wing's X25519 side.
  `hybridRO` with a correct first half `K₁` and `dhKEM` is IND-CCA, with the combiner VCVio's
  random oracle: `Adv(A) ≤ preHit A + strongDHAdvantage (redSDH A) + c2priAdvantage K₁
  (redC2PRIrom A)` (`XWingROM.xwing_indcca_of_x25519`). `preHit A` is the probability that the
  adversary's phase before the challenge caches the challenge's combiner input. It is at most
  `q / |F|` when that phase makes `q` oracle and decapsulation queries and `r ↦ r • g` is
  injective (`XWingROM.preHit_le`, `XWingROM.xwing_indcca_of_x25519_bound`). Without the C2PRI
  term the statement is false:
  the combiner does not read the first half's ciphertext, so a second ciphertext `c₁'` that
  decapsulates to the same secret turns the query `(c₁', c₂*)` into the challenge key. X-Wing's
  proof from X25519 makes the same assumption of ML-KEM-768.
* PROVED, in `Privacy/XWingMLKEM.lean`, in the random oracle model: X-Wing's ML-KEM side, the
  direction that holds against a quantum adversary when ML-KEM-768 does. `hybridRO` with a
  correct first half `K₁` and `dhKEM` is IND-CCA if `K₁` is:
  `Adv(A) ≤ Adv₁(redMLKEM A) + mlHit A` (`XWingROM.xwing_indcca_of_mlkem`), with no assumption
  on X25519. `mlHit A` is the probability that the run caches the challenge's combiner input
  when `K₁`'s secret in it is replaced by an independent uniform one, at most `(q₁ + q₂) / |SS|`
  for `q₁` and `q₂` oracle and decapsulation queries before and after the challenge
  (`XWingROM.mlHit_le`, `XWingROM.xwing_indcca_of_mlkem_bound`). The oracle is classical: a
  quantum adversary's queries to SHA3-256 in superposition are the QROM, not modelled here.
* PROVED, in `Privacy/XWingANO.lean`, in the random oracle model: X-Wing's ANO-CCA,
  `Adv(A) ≤ IND-CCA(redANOR true A) + openAnoAdvantage (redOpen A) + IND-CCA(redANOR false A)`
  (`XWingROM.xwing_anocca`), from `Privacy/AnoROM.lean`'s split of key-revealing ANO-CCA into
  IND-CCA and ciphertext-only anonymity. The ciphertext-only term is the first half's
  anonymity with the challenge ciphertext also decapsulated under both keys
  (`openAnoAdvantage`), which plain anonymity of the halves does not give: a first half that
  rejects with a fixed secret makes X-Wing linkable. Nothing is assumed of X25519, whose
  ciphertext does not depend on the key. `Privacy/OpenAno.lean` bounds `openAnoAdvantage` by the
  first half's IND-CCA, ANO-CCA and rejection pseudorandomness, the last a named term.
* PROVED, in `Privacy/XWingPCA.lean` and `Privacy/MLKEMCollision.lean`, in the random oracle
  model: X-Wing's ANO-CCA from its IND-CCA, the first half's anonymity with a plaintext-checking
  oracle (wANO-PCA) and a decapsulation-collision term (`XWingROM.xwing_anocca_pca`), and, for
  VCVio's model of FIPS 203's internal algorithms as the first half, that term from the collision
  resistance of ML-KEM's shared-secret derivation (`MLKEMColl.xwing_anocca_mlkem`).
* ML-KEM-768 and ML-KEM-1024 are KEMs of the core model taken as parameters, with their
  correctness as a hypothesis and their IND-CCA and anonymity as cited assumptions
  (`ERCSuite.ofCited`): Maram and Xagawa (ePrint 2022/1696) for round-3 Kyber's anonymity, and
  for FIPS 203 the conditions the ERC's Security Considerations state (CRYPTREC-EX-3502-2025,
  Section 4).
* DEFINED: `hybridFn`, the same hybrid with the combiner a function `H` on X-Wing's input, a KEM
  of the core model, correct if both halves are (`hybridFn_correct`). PROVED: `hybridRO` with
  its oracle answered by `H` is `hybridFn` with `H`, step for step (`fn_keygen`, `fn_encaps`,
  `fn_decaps`). X-Wing's suite record, in `Privacy/XWingSuite.lean`, is `hybridFn` with its
  security in the random oracle model through these equations, and its IND-CCA field takes the
  better of `XWingROM.xwing_indcca_of_x25519` and `XWingROM.xwing_indcca_of_mlkem`, so it holds
  if either half does. Its ANO-CCA field is `XWingROM.xwing_anocca` with those IND-CCA bounds.
-/
import VCVio.CryptoFoundations.KeyEncapMech.ANO
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import Privacy.Suite

open OracleComp OracleSpec ENNReal

namespace PQSAP

/-! ## X25519 as a Diffie-Hellman KEM -/

section DH

variable (F : Type) [CommRing F] {G : Type} [AddCommGroup G] [Module F G] (g : G)

/-- X-Wing's X25519 half as a Diffie-Hellman KEM: the secret key is a scalar, the public key
and the ciphertext are multiples of the generator, and the shared secret is the DH value. -/
@[reducible] def dhKEM : KEM where
  PK := G
  SK := F
  CT := G
  SS := G
  Coins := F
  keygen c := (c • g, c)
  encaps pk r := (r • pk, r • g)
  decaps sk ct := sk • ct

theorem dhKEM_correct : (dhKEM F g).Correct := by
  intro kc ec
  show kc • (ec • g) = ec • (kc • g)
  rw [smul_smul, smul_smul, mul_comm]

variable [SampleableType F]

/-- The DH half's ciphertext is `r • g` for a uniform `r`, whatever the public key. -/
theorem dhKEM_ciphertext_eq (pk : G) :
    Prod.fst <$> (dhKEM F g).toScheme.encaps pk = (fun r : F => r • g) <$> ($ᵗ F) := by
  simp

/-- Weak anonymity, with no hardness assumption: the DH half's ciphertext does not depend on
the receiver's key. -/
theorem dhKEM_ciphertext_indep (pk pk' : G) :
    Prod.fst <$> (dhKEM F g).toScheme.encaps pk = Prod.fst <$> (dhKEM F g).toScheme.encaps pk' := by
  rw [dhKEM_ciphertext_eq, dhKEM_ciphertext_eq]

/-- An anonymity adversary that sees the challenge ciphertext but not the encapsulated key. -/
def ciphertextOnly {ι : Type} {spec : OracleSpec ι} {K PK SK C : Type}
    {kem : KEMScheme (OracleComp spec) K PK SK C} (State : Type) (pre : PK → PK → OracleComp spec State)
    (post : State → C → OracleComp spec Bool) : kem.ANO_CPA_Adversary where
  State := State
  preChallenge := pre
  postChallenge st c _ := post st c

/-- Weak anonymity in game form: for an adversary that sees only ciphertexts, VCVio's
ANO-CPA experiment is the same computation whichever key the challenge is encapsulated
under. -/
theorem dhKEM_ano_experiment_ciphertextOnly (State : Type) (pre : G → G → ProbComp State)
    (post : State → G → ProbComp Bool) :
    KEMScheme.ANO_CPA_Experiment (kem := (dhKEM F g).toScheme)
        (ciphertextOnly (kem := (dhKEM F g).toScheme) State pre post) false
      = KEMScheme.ANO_CPA_Experiment (kem := (dhKEM F g).toScheme)
        (ciphertextOnly (kem := (dhKEM F g).toScheme) State pre post) true := by
  simp only [KEMScheme.ANO_CPA_Experiment, ciphertextOnly, KEM.toScheme, bind_assoc, pure_bind]

end DH

/-! ## The hybrid with the combiner as a random oracle -/

section Hybrid

variable {K₁ PK₁ SK₁ C₁ K₂ PK₂ SK₂ C₂ Key : Type}

/-- X-Wing's combiner input, both shared secrets, the second half's ciphertext and public
key, answered by a random oracle with keys in `Key`. -/
abbrev combinerSpec (K₁ K₂ C₂ PK₂ Key : Type) : OracleSpec (K₁ × K₂ × C₂ × PK₂) :=
  (K₁ × K₂ × C₂ × PK₂) →ₒ Key

/-- The hybrid of two KEMs whose shared key is the random oracle on X-Wing's combiner input.
Decapsulation rejects when either half does. -/
noncomputable def hybridRO (A : KEMScheme ProbComp K₁ PK₁ SK₁ C₁)
    (B : KEMScheme ProbComp K₂ PK₂ SK₂ C₂) :
    KEMScheme (OracleComp (unifSpec + combinerSpec K₁ K₂ C₂ PK₂ Key)) Key (PK₁ × PK₂)
      (SK₁ × SK₂ × PK₂) (C₁ × C₂) where
  keygen := do
    let kp₁ ← liftM A.keygen
    let kp₂ ← liftM B.keygen
    return ((kp₁.1, kp₂.1), (kp₁.2, kp₂.2, kp₂.1))
  encaps pk := do
    let e₁ ← liftM (A.encaps pk.1)
    let e₂ ← liftM (B.encaps pk.2)
    let k ← (query (spec := unifSpec + combinerSpec K₁ K₂ C₂ PK₂ Key)
      (.inr (e₁.2, e₂.2, e₂.1, pk.2)) : OracleComp _ Key)
    return ((e₁.1, e₂.1), k)
  decaps sk c := do
    let k₁ ← liftM (A.decaps sk.1 c.1)
    let k₂ ← liftM (B.decaps sk.2.1 c.2)
    match k₁, k₂ with
    | some k₁, some k₂ =>
      some <$> (query (spec := unifSpec + combinerSpec K₁ K₂ C₂ PK₂ Key)
        (.inr (k₁, k₂, c.2, sk.2.2)) : OracleComp _ Key)
    | _, _ => return none

end Hybrid

/-! ## The same hybrid with the combiner a function -/

section Fn

variable (K₁ K₂ : KEM) (Key : Type)

/-- The hybrid in X-Wing's shape with the combiner a function `H` (SHA3-256's role) on X-Wing's
combiner input `(ss₁, ss₂, c₂, pk₂)`. The secret key keeps the second half's public key, as
X-Wing's does. It is the KEM that `hybridRO` is when its oracle answers with `H`
(`fn_keygen`, `fn_encaps`, `fn_decaps`). -/
@[reducible] def hybridFn (H : K₁.SS × K₂.SS × K₂.CT × K₂.PK → Key) : KEM where
  PK := K₁.PK × K₂.PK
  SK := K₁.SK × K₂.SK × K₂.PK
  CT := K₁.CT × K₂.CT
  SS := Key
  Coins := K₁.Coins × K₂.Coins
  keygen c := (((K₁.keygen c.1).1, (K₂.keygen c.2).1),
    ((K₁.keygen c.1).2, (K₂.keygen c.2).2, (K₂.keygen c.2).1))
  encaps pk c := (H ((K₁.encaps pk.1 c.1).1, (K₂.encaps pk.2 c.2).1, (K₂.encaps pk.2 c.2).2, pk.2),
    ((K₁.encaps pk.1 c.1).2, (K₂.encaps pk.2 c.2).2))
  decaps sk ct := H (K₁.decaps sk.1 ct.1, K₂.decaps sk.2.1 ct.2, ct.2, sk.2.2)

/-- The hybrid is correct if both halves are, whatever the combiner. -/
theorem hybridFn_correct (H : K₁.SS × K₂.SS × K₂.CT × K₂.PK → Key) (h₁ : K₁.Correct)
    (h₂ : K₂.Correct) : (hybridFn K₁ K₂ Key H).Correct := by
  intro kc ec
  simp only [hybridFn, h₁ kc.1 ec.1, h₂ kc.2 ec.2]

/-- A random oracle's interface answered by a function `H`, coins passed through. -/
noncomputable def fnImpl {D : Type} (H : D → Key) : QueryImpl (unifSpec + (D →ₒ Key)) ProbComp :=
  QueryImpl.id' unifSpec + (fun t => (pure (H t) : ProbComp Key) : QueryImpl (D →ₒ Key) ProbComp)

omit K₁ K₂ in
theorem fn_liftM {D : Type} (H : D → Key) {α : Type} (oa : ProbComp α) :
    simulateQ (fnImpl Key H) (liftM oa : OracleComp (unifSpec + (D →ₒ Key)) α) = oa :=
  (QueryImpl.simulateQ_add_liftM_left _ _ oa).trans (simulateQ_id' oa)

variable [SampleableType K₁.Coins] [SampleableType K₂.Coins]
  (H : K₁.SS × K₂.SS × K₂.CT × K₂.PK → Key)

/-- With the oracle answered by `H`, `hybridRO`'s key generation is `hybridFn`'s. -/
theorem fn_keygen :
    simulateQ (fnImpl Key H) (hybridRO (Key := Key) K₁.toScheme K₂.toScheme).keygen
      = (hybridFn K₁ K₂ Key H).toScheme.keygen := by
  simp [hybridRO, fn_liftM, SampleableType.uniformSample_prod_eq_bind]

/-- With the oracle answered by `H`, `hybridRO`'s encapsulation is `hybridFn`'s. -/
theorem fn_encaps (pk : K₁.PK × K₂.PK) :
    simulateQ (fnImpl Key H) ((hybridRO (Key := Key) K₁.toScheme K₂.toScheme).encaps pk)
      = (hybridFn K₁ K₂ Key H).toScheme.encaps pk := by
  simp only [hybridRO, simulateQ_bind, fn_liftM, simulateQ_pure]
  simp [fnImpl, SampleableType.uniformSample_prod_eq_bind]

/-- With the oracle answered by `H`, `hybridRO`'s decapsulation is `hybridFn`'s. -/
theorem fn_decaps (sk : K₁.SK × K₂.SK × K₂.PK) (c : K₁.CT × K₂.CT) :
    simulateQ (fnImpl Key H) ((hybridRO (Key := Key) K₁.toScheme K₂.toScheme).decaps sk c)
      = (hybridFn K₁ K₂ Key H).toScheme.decaps sk c := by
  simp [hybridRO, fnImpl]

end Fn

/-! ## The ERC's suites as `ERCSuite`s

`0x03` is ML-KEM-1024, here. `0x01` is X-Wing, ML-KEM-768 with the DH KEM above, built in
`Privacy/XWingSuite.lean` as `hybridFn` with its security in the random oracle model, where its
IND-CCA is proved from either half. The ML-KEM KEMs are parameters with their correctness as a hypothesis;
ML-KEM-1024's IND-CCA and anonymity are cited. -/

/-- Where the suites' proofs are (the ERC's Section 2.2 and Security Considerations). -/
def mlkemIndCited : String :=
  "FIPS 203 (ML-KEM is IND-CCA2 secure, Section 3.2); the Fujisaki-Okamoto analysis of \
HHK17 in the (Q)ROM"
def mlkemAnoCited : String :=
  "Round-3 Kyber: Maram and Xagawa, ePrint 2022/1696. FIPS 203: anonymity in the QROM with a \
symmetric scheme, if ML-KEM is strongly collision-free under chosen-ciphertext attack and its \
K-PKE is strongly disjoint-simulatable and correct (CRYPTREC-EX-3502-2025, Section 4, as \
ERC-8441 reports)"
def xwingIndCited : String :=
  "X-Wing (Barbosa, Connolly, Duarte, Kaiser, Schwabe, Varner, Westerbaan, ePrint 2024/039): \
IND-CCA if ML-KEM-768 is and SHA3-256 is a PRF (standard model) or a random oracle, or if \
X25519's strong Diffie-Hellman holds and ML-KEM-768 is C2PRI (random oracle); both random-oracle \
directions are machine-checked for this suite (XWingSuite.lean, from XWingMLKEM.lean and \
XWingROM.lean), in the classical random oracle model, not the quantum one"
def xwingAnoCited : String :=
  "ANO-CCA of a hybrid from both halves' (Bao and Pan, ePrint 2026/396). Machine-checked for this \
suite in the classical random oracle model (XWingANO.lean): from X-Wing's IND-CCA and ML-KEM-768's \
anonymity with the challenge ciphertext also decapsulated under both keys, which this repository \
neither proves nor cites"

/-- ML-KEM-1024, suite `0x03`, as an `ERCSuite`. -/
noncomputable def mlkem1024Suite (M : KEM) [SampleableType M.Coins] [SampleableType M.SS]
    [DecidableEq M.CT] (hM : M.Correct) : ERCSuite :=
  ERCSuite.ofCited M hM mlkemIndCited mlkemAnoCited

end PQSAP
