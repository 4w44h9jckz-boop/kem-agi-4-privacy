/-
Privacy/LinkXWing.lean -- X-Wing's specification and its programs as core KEMs, the programs'
IND-CCA, ANO-CCA and correctness error within `xwingEpsDom` of the specification's, and the
specification as the hybrid `hybridFn` of `Privacy/XWing.lean` over byte strings.

* `xwingSpecKEM` is draft-06's `GenerateKeyPairDerand`, `EncapsulateDerand` and `Decapsulate`
  over FIPS 203's ML-KEM-768 and RFC 7748's X25519 (`KemSpec.XWing.det`, `spec/kem`) as a core
  KEM: 32-byte seeds as key-generation coins and decapsulation keys, 1216-byte encapsulation
  keys, 64-byte encapsulation coins, 1120-byte ciphertexts, 32-byte shared secrets.
  `xwingProgKEM` is the constant-time programs read as the same functions
  (`KemImpl.Correct.progXWing`).
* PROVED: the specification's outputs have these lengths on every input of the right lengths
  (`xwingSpecLengths`), so no adapter fixes them; the programs' have them by construction
  (`xwingProgLengths`).
* PROVED: a key pair generated from a seed in `KemSpec.XWing.domain nb` puts every later
  encapsulation and decapsulation under it in that domain (`xwingClosed`).
* PROVED, from `Link.lean`'s transfer and `KemImpl.Correct.xwing_refines`, for every adversary:
      |IND-CCA(xwingProgKEM, A) - IND-CCA(xwingSpecKEM, A)| ≤ 2 xwingEpsDom   (`xwing_ind`)
      |ANO-CCA(xwingProgKEM, A) - ANO-CCA(xwingSpecKEM, A)| ≤ 4 xwingEpsDom   (`xwing_ano`)
      |corrErr(xwingProgKEM) - corrErr(xwingSpecKEM)| ≤ xwingEpsDom          (`xwing_corr`)
  in VCVio's terms as in `Privacy/LinkMLKEM.lean`.
* PROVED, the factorization: `KemSpec.XWing.det` is `xwingHybrid`, the hybrid `hybridFn` with
  first half `specKEM mlkem768` (`Privacy/LinkMLKEM.lean`), second half `x25519KEM` (X25519 on
  byte strings: the key pair of the scalar `x` is `(X25519(x, 9), x)`, encapsulation with the
  scalar `e` to `pk` returns the secret `X25519(e, pk)` and the ciphertext `X25519(e, 9)`,
  decapsulation is `X25519(sk, ct)`), and combiner SHA3-256 of `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖
  label` (`xwingCombiner`, draft-06 section 5.3):
    - the encapsulation key of the seed `sk` is the hybrid's, ML-KEM-768's key followed by
      X25519's, at the key-generation coins `SHAKE256(sk, 96)` split into the ML-KEM-768 coins
      `d ‖ z` and the X25519 scalar (`expandSeed`); the decapsulation key is `sk`
      (`xwing_keyGen_eq_hybrid`);
    - encapsulation to `pk_M ‖ pk_X` with coins `e_M ‖ e_X` returns the hybrid's shared secret
      and its two ciphertexts concatenated (`xwing_encaps_eq_hybrid`);
    - decapsulation of `ct_M ‖ ct_X` with the seed `sk` is the hybrid's decapsulation with the
      key the hybrid generates from the expanded seed (`xwing_decaps_eq_hybrid`).
  Every input of the right length is such a concatenation (`append_extract`), and every byte of
  X-Wing's outputs is one of the hybrid's.

NAMED TERM, not proved: `xwingEpsDom`, the probability that a uniform 32-byte seed expands to
ML-KEM-768 coins whose matrix seed `ρ` needs more than `sampleBound = 1029` SHAKE128 blocks in
SampleNTT for some entry of `Â`. As `mlkemEpsDom`, it is cited from FIPS 203, Appendix B, with
SHAKE128 modeled as a random oracle; this file does not prove it.

NOT PROVED: any IND-CCA, ANO-CCA or correctness bound for `xwingSpecKEM` itself from the
factorization. The privacy theorems of `Privacy/XWing*.lean` are about `hybridRO`, whose X25519
is the abstract Diffie-Hellman KEM `dhKEM`, whose combiner is a random oracle, and whose two
key-generation coins are independent and uniform. `xwingHybrid` has X25519 on bytes and
SHA3-256, and X-Wing derives both of its key-generation coins from one seed by SHAKE256.
-/
import Privacy.LinkMLKEM
import Privacy.XWing

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace Link

open KemSpec KemSpec.MLKEM KemImpl.Correct.XWingProof

/-! ## X-Wing's three functions, unfolded -/

theorem size_x25519 (k u : Bytes) : (X25519.x25519 k u).size = 32 := by
  simp [X25519.x25519, X25519.encodeUCoordinate, ByteArray.size, X25519.bits]

theorem xwingDet_keyGen (sk : Bytes) : XWing.det.keyGen sk =
    ((keyGenInternal mlkem768 ((Keccak.shake256 sk 96).extract 0 32)
        ((Keccak.shake256 sk 96).extract 32 64)).1 ++
      X25519.x25519 ((Keccak.shake256 sk 96).extract 64 96) XWing.base, sk) := rfl

theorem xwingDet_encaps (pk e : Bytes) : XWing.det.encaps pk e =
    (XWing.combiner (encapsInternal mlkem768 (pk.extract 0 1184) (e.extract 0 32)).1
        (X25519.x25519 (e.extract 32 64) (pk.extract 1184 1216))
        (X25519.x25519 (e.extract 32 64) XWing.base) (pk.extract 1184 1216),
      (encapsInternal mlkem768 (pk.extract 0 1184) (e.extract 0 32)).2 ++
        X25519.x25519 (e.extract 32 64) XWing.base) := rfl

theorem xwingDet_decaps (sk ct : Bytes) : XWing.det.decaps sk ct =
    XWing.combiner
      (decapsInternal mlkem768 (keyGenInternal mlkem768 ((Keccak.shake256 sk 96).extract 0 32)
        ((Keccak.shake256 sk 96).extract 32 64)).2 (ct.extract 0 1088))
      (X25519.x25519 ((Keccak.shake256 sk 96).extract 64 96) (ct.extract 1088 1120))
      (ct.extract 1088 1120)
      (X25519.x25519 ((Keccak.shake256 sk 96).extract 64 96) XWing.base) := rfl

theorem size_shake_extract (sk : Bytes) {i j : Nat} (hj : j ≤ 96) :
    ((Keccak.shake256 sk 96).extract i j).size = j - i := by
  rw [ByteArray.size_extract, size_shake256, Nat.min_eq_left hj]

/-! ## Lengths -/

/-- X-Wing's outputs have its lengths on every input of the right lengths. -/
theorem xwingSpecLengths : Lengths XWing.sizes 32 XWing.det where
  keyGen sk hsk := by
    rw [xwingDet_keyGen]
    refine ⟨?_, hsk⟩
    rw [ByteArray.size_append,
      (size_keyGenInternal _ _ _ (size_shake_extract sk (by omega))).1, size_x25519]
    rfl
  encaps pk e _ _ := by
    rw [xwingDet_encaps]
    refine ⟨size_sha3_256 _, ?_⟩
    rw [ByteArray.size_append, (size_encapsInternal _ _ _).2, size_x25519]
    rfl
  decaps _ _ _ _ := by
    rw [xwingDet_decaps]
    exact size_sha3_256 _

/-- The programs' outputs have X-Wing's lengths. -/
theorem xwingProgLengths : Lengths XWing.sizes 32 KemImpl.Correct.progXWing where
  keyGen _ hsk := ⟨size_progOutput _ _ _, hsk⟩
  encaps _ _ _ _ := ⟨size_progOutput _ _ _, size_progOutput _ _ _⟩
  decaps _ _ _ _ := size_progOutput _ _ _

/-- X-Wing's specification as a core KEM. -/
@[reducible] def xwingSpecKEM : KEM := core XWing.det XWing.sizes 32 xwingSpecLengths

/-- X-Wing's constant-time programs as a core KEM. -/
@[reducible] def xwingProgKEM : KEM :=
  core KemImpl.Correct.progXWing XWing.sizes 32 xwingProgLengths

/-! ## Key generation keeps the domain -/

/-- A key pair generated from a seed in `XWing.domain nb` puts every later encapsulation and
decapsulation under it in the domain. -/
theorem xwingClosed (nb : Nat) : Closed XWing.sizes (XWing.domain nb) XWing.det := by
  intro sk _ hk
  refine ⟨fun e _ => ?_, fun ct _ => hk⟩
  show MatrixWithin nb 3 ((XWing.det.keyGen sk).1.extract 1152 1184)
  have hρ : keyGenRho mlkem768 (XWing.mlkemCoins sk) =
      (G (((Keccak.shake256 sk 96).extract 0 32).push mlkem768.k.toUInt8)).1 := by
    show (G ((((Keccak.shake256 sk 96).extract 0 64).extract 0 32).push _)).1 = _
    rw [ByteArray.extract_extract]
    rfl
  have hek := ek_rho mlkem768 ((Keccak.shake256 sk 96).extract 0 32)
    ((Keccak.shake256 sk 96).extract 32 64)
  rw [xwingDet_keyGen, extract_append_of_le _ _ (by
    rw [(size_keyGenInternal _ _ _ (size_shake_extract sk (by omega))).1]; rfl)]
  have hk' : MatrixWithin nb 3 (keyGenRho mlkem768 (XWing.mlkemCoins sk)) := hk
  rw [hρ, ← hek] at hk'
  exact hk'

/-! ## The transfer -/

/-- `eps_dom` for X-Wing: the probability that a uniform 32-byte seed lies outside the domain of
`KemImpl.Correct.xwing_refines`, that is, that the ML-KEM-768 coins it expands to give a matrix
seed `ρ` for which SampleNTT needs more than `sampleBound` SHAKE128 blocks for some entry of
the matrix. Its value is cited from FIPS 203, Appendix B, not proved. -/
noncomputable def xwingEpsDom : ℝ≥0∞ := epsDom XWing.sizes (XWing.domain sampleBound)

/-- **X-Wing, IND-CCA.** For every adversary, the programs' and the specification's IND-CCA
advantages differ by at most `2 * xwingEpsDom`. -/
theorem xwing_ind (A : xwingProgKEM.toScheme.IND_CCA_Adversary) :
    ENNReal.absDiff (xwingProgKEM.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp A)
      (xwingSpecKEM.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (coreInd A))
      ≤ 2 * xwingEpsDom :=
  refines_ind KemImpl.Correct.progXWing XWing.det XWing.sizes 32 (XWing.domain sampleBound)
    xwingProgLengths xwingSpecLengths KemImpl.Correct.xwing_refines (xwingClosed sampleBound) A

theorem xwing_ind_le (A : xwingProgKEM.toScheme.IND_CCA_Adversary) :
    xwingProgKEM.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp A
      ≤ xwingSpecKEM.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (coreInd A)
        + 2 * xwingEpsDom :=
  refines_ind_le KemImpl.Correct.progXWing XWing.det XWing.sizes 32 (XWing.domain sampleBound)
    xwingProgLengths xwingSpecLengths KemImpl.Correct.xwing_refines (xwingClosed sampleBound) A

/-- **X-Wing, ANO-CCA.** For every adversary, the programs' and the specification's ANO-CCA
advantages differ by at most `4 * xwingEpsDom`. -/
theorem xwing_ano (A : xwingProgKEM.toScheme.ANO_CCA_Adversary) :
    ENNReal.absDiff (xwingProgKEM.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp A)
      (xwingSpecKEM.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (coreAno A))
      ≤ 4 * xwingEpsDom :=
  refines_ano KemImpl.Correct.progXWing XWing.det XWing.sizes 32 (XWing.domain sampleBound)
    xwingProgLengths xwingSpecLengths KemImpl.Correct.xwing_refines (xwingClosed sampleBound) A

theorem xwing_ano_le (A : xwingProgKEM.toScheme.ANO_CCA_Adversary) :
    xwingProgKEM.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp A
      ≤ xwingSpecKEM.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (coreAno A)
        + 4 * xwingEpsDom :=
  refines_ano_le KemImpl.Correct.progXWing XWing.det XWing.sizes 32 (XWing.domain sampleBound)
    xwingProgLengths xwingSpecLengths KemImpl.Correct.xwing_refines (xwingClosed sampleBound) A

/-- **X-Wing, correctness error.** The probabilities that VCVio's correctness experiment
outputs `false` for the programs and for the specification differ by at most `xwingEpsDom`. -/
theorem xwing_corr :
    ENNReal.absDiff (𝒟[xwingProgKEM.toScheme.correctnessExperiment] {false})
      (𝒟[xwingSpecKEM.toScheme.correctnessExperiment] {false}) ≤ xwingEpsDom := by
  have h := refines_corr _ _ _ _ _ xwingProgLengths xwingSpecLengths
    KemImpl.Correct.xwing_refines (xwingClosed sampleBound)
  unfold xwingEpsDom
  with_reducible exact h

/-! ## X-Wing as the hybrid -/

/-- X25519 on byte strings as a KEM: the key pair of the scalar `x` is `(X25519(x, 9), x)`,
encapsulation with the scalar `e` to `pk` returns `(X25519(e, pk), X25519(e, 9))`, and
decapsulation is `X25519(sk, ct)`. -/
def x25519Det : DetKEM where
  keyGen x := (X25519.x25519 x XWing.base, x)
  encaps pk e := (X25519.x25519 e pk, X25519.x25519 e XWing.base)
  decaps sk ct := X25519.x25519 sk ct

/-- All of X25519's inputs and outputs are 32 bytes. -/
def x25519Sizes : KemSizes := ⟨32, 32, 32, 32, 32⟩

theorem x25519Lengths : Lengths x25519Sizes 32 x25519Det where
  keyGen _ hx := ⟨size_x25519 _ _, hx⟩
  encaps _ _ _ _ := ⟨size_x25519 _ _, size_x25519 _ _⟩
  decaps _ _ _ _ := size_x25519 _ _

/-- X25519 on byte strings as a core KEM. -/
@[reducible] def x25519KEM : KEM := core x25519Det x25519Sizes 32 x25519Lengths

/-- X-Wing's combiner, SHA3-256 of `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ label`, on the hybrid's
combiner input `(ss_M, ss_X, ct_X, pk_X)`. -/
def xwingCombiner (x : (specKEM mlkem768).SS × x25519KEM.SS × x25519KEM.CT × x25519KEM.PK) :
    BytesN 32 :=
  ⟨XWing.combiner x.1.1 x.2.1.1 x.2.2.1.1 x.2.2.2.1, size_sha3_256 _⟩

/-- The hybrid of `Privacy/XWing.lean` with ML-KEM-768's specification, X25519 on byte strings
and X-Wing's combiner. -/
@[reducible] def xwingHybrid : KEM :=
  hybridFn (specKEM mlkem768) x25519KEM (BytesN 32) xwingCombiner

/-- Key generation's expansion of the seed `sk`: `SHAKE256(sk, 96)` split into the ML-KEM-768
coins `d ‖ z` and the X25519 scalar, the hybrid's two key-generation coins. -/
def expandSeed (sk : Bytes) : BytesN 64 × BytesN 32 :=
  (⟨(Keccak.shake256 sk 96).extract 0 64, size_shake_extract sk (by omega)⟩,
    ⟨(Keccak.shake256 sk 96).extract 64 96, size_shake_extract sk (by omega)⟩)

/-- Every byte string of length `m + n` is its first `m` bytes followed by the next `n`. -/
theorem append_extract (b : Bytes) (m n : Nat) (h : b.size = m + n) :
    b.extract 0 m ++ b.extract m (m + n) = b := by
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract]
  rw [← h, Array.extract_append_extract]
  simp [show m ≤ b.size by omega]

/-- **X-Wing's key generation is the hybrid's.** With key-generation coins the expanded seed,
the hybrid's key pair gives X-Wing's encapsulation key as ML-KEM-768's key followed by X25519's;
X-Wing's decapsulation key is the seed. -/
theorem xwing_keyGen_eq_hybrid (sk : Bytes) (c : xwingHybrid.Coins)
    (hc : (c.1.1, c.2.1) = expandSeed sk) :
    XWing.det.keyGen sk = ((xwingHybrid.keygen c).1.1.1 ++ (xwingHybrid.keygen c).1.2.1, sk) := by
  obtain ⟨⟨d, m⟩, ⟨x, e⟩⟩ := c
  simp only [expandSeed] at hc
  obtain ⟨rfl, rfl⟩ := hc
  rw [xwingDet_keyGen]
  show _ = ((keyGenInternal mlkem768 (((Keccak.shake256 sk 96).extract 0 64).extract 0 32)
    (((Keccak.shake256 sk 96).extract 0 64).extract 32 64)).1 ++
      X25519.x25519 ((Keccak.shake256 sk 96).extract 64 96) XWing.base, sk)
  rw [ByteArray.extract_extract, ByteArray.extract_extract]
  rfl

/-- **X-Wing's encapsulation is the hybrid's.** Encapsulation to `pk_M ‖ pk_X` with coins
`e_M ‖ e_X` returns the hybrid's shared secret for the key `(pk_M, pk_X)` and coins `e_M` and
`e_X`, and its two ciphertexts concatenated. -/
theorem xwing_encaps_eq_hybrid (pk : xwingHybrid.PK) (c : xwingHybrid.Coins) :
    XWing.det.encaps (pk.1.1 ++ pk.2.1) (c.1.2.1 ++ c.2.2.1) =
      ((xwingHybrid.encaps pk c).1.1,
        (xwingHybrid.encaps pk c).2.1.1 ++ (xwingHybrid.encaps pk c).2.2.1) := by
  obtain ⟨⟨pkM, hpkM⟩, ⟨pkX, hpkX⟩⟩ := pk
  obtain ⟨⟨d, ⟨eM, heM⟩⟩, ⟨x, ⟨eX, heX⟩⟩⟩ := c
  have hpkM' : pkM.size = 1184 := hpkM
  have hpkX' : pkX.size = 32 := hpkX
  have heM' : eM.size = 32 := heM
  have heX' : eX.size = 32 := heX
  rw [xwingDet_encaps,
    ByteArray.extract_append_eq_left (b := pkX) hpkM'.symm,
    ByteArray.extract_append_eq_right (b := pkX) hpkM'.symm (by rw [hpkM', hpkX']),
    ByteArray.extract_append_eq_left (b := eX) heM'.symm,
    ByteArray.extract_append_eq_right (b := eX) heM'.symm (by rw [heM', heX'])]
  rfl

/-- **X-Wing's decapsulation is the hybrid's.** Decapsulation of `ct_M ‖ ct_X` with the seed
`sk` is the hybrid's decapsulation of `(ct_M, ct_X)` with the key the hybrid generates from the
expanded seed. -/
theorem xwing_decaps_eq_hybrid (sk : Bytes) (c : xwingHybrid.Coins)
    (hc : (c.1.1, c.2.1) = expandSeed sk) (ct : xwingHybrid.CT) :
    XWing.det.decaps sk (ct.1.1 ++ ct.2.1) =
      (xwingHybrid.decaps (xwingHybrid.keygen c).2 ct).1 := by
  obtain ⟨⟨d, m⟩, ⟨x, e⟩⟩ := c
  simp only [expandSeed] at hc
  obtain ⟨rfl, rfl⟩ := hc
  obtain ⟨⟨ctM, hctM⟩, ⟨ctX, hctX⟩⟩ := ct
  have hctM' : ctM.size = 1088 := hctM
  have hctX' : ctX.size = 32 := hctX
  rw [xwingDet_decaps,
    ByteArray.extract_append_eq_left (b := ctX) hctM'.symm,
    ByteArray.extract_append_eq_right (b := ctX) hctM'.symm (by rw [hctM', hctX'])]
  show _ = XWing.combiner (decapsInternal mlkem768
      (keyGenInternal mlkem768 (((Keccak.shake256 sk 96).extract 0 64).extract 0 32)
        (((Keccak.shake256 sk 96).extract 0 64).extract 32 64)).2 ctM)
    (X25519.x25519 ((Keccak.shake256 sk 96).extract 64 96) ctX) ctX
    (X25519.x25519 ((Keccak.shake256 sk 96).extract 64 96) XWing.base)
  rw [ByteArray.extract_extract, ByteArray.extract_extract]
  rfl

end Link

end PQSAP
