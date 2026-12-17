/-
Privacy/LinkMLKEM.lean -- ML-KEM's specification and its programs as core KEMs, and the
programs' IND-CCA, ANO-CCA and correctness error within `epsDom` of the specification's.

* `specKEM p` is FIPS 203's `ML-KEM.KeyGen_internal`, `ML-KEM.Encaps_internal` and
  `ML-KEM.Decaps_internal` (`KemSpec.MLKEM.det p`, `spec/kem`) as a core KEM over byte strings of
  the lengths of parameter set `p`; `progKEM p` is the constant-time programs read as the same
  functions (`KemImpl.Correct.progMLKEM p`). Key generation reads 64 coins `d ‖ z`, encapsulation
  32 coins `m`.
* PROVED: the specification's outputs have these lengths on every input of the right lengths, for
  every parameter set (`specLengths`): the encapsulation key has `384 k + 32` bytes, the
  decapsulation key `768 k + 96`, the ciphertext `32 (du k + dv)`, the shared secret 32. So no
  adapter fixes the lengths. The programs' outputs have them by construction (`progLengths`).
* PROVED: a key pair generated from coins in `KemSpec.MLKEM.domain p nb` puts every later
  encapsulation and decapsulation under it in that domain (`mlkemClosed`): the matrix seed `ρ`
  that encapsulation reads from `ek[384 k : 384 k + 32]`, and decapsulation from the copy of
  `ek` in `dk`, is the `ρ` of key generation (`ek_rho`, `dk_rho`).
* PROVED, from `Link.lean`'s transfer and `KemImpl.Correct.mlkem_refines`, for ML-KEM-512, -768
  and -1024 and every adversary `A`:
      |IND-CCA(progKEM p, A) - IND-CCA(specKEM p, A)| ≤ 2 epsDom p   (`mlkem_ind`)
      |ANO-CCA(progKEM p, A) - ANO-CCA(specKEM p, A)| ≤ 4 epsDom p   (`mlkem_ano`)
      |corrErr(progKEM p) - corrErr(specKEM p)| ≤ epsDom p          (`mlkem_corr`)
  with the advantages VCVio's (`KEMScheme.IND_CCA_Advantage`, `ANO_CCA_Advantage` under
  `ProbCompRuntime.probComp`) and `corrErr` the probability that VCVio's correctness experiment
  outputs `false`. So every bound proved for `specKEM p` holds for `progKEM p` with
  `2 epsDom p`, `4 epsDom p` or `epsDom p` added (`mlkem_ind_le`, `mlkem_ano_le`).

NAMED TERM, not proved: `mlkemEpsDom p`, the probability that uniform key-generation coins
`d ‖ z` give a matrix seed `ρ` for which SampleNTT needs more than
`sampleBlocks + sampleFuel = 1029` SHAKE128 blocks for some entry of `Â`. FIPS 203, Appendix B
(Table 4) bounds the probability that one entry needs more than 5 blocks by `2^-261`, so with
SHAKE128 modeled as a random oracle a union bound gives `mlkemEpsDom p ≤ k^2 * 2^-261`; this
file does not prove it.

NOT PROVED: any IND-CCA, ANO-CCA or correctness bound for `specKEM p` itself. ML-KEM's IND-CCA
and anonymity remain cited (`Privacy/XWing.lean`), and its correctness error `delta` is cited
from FIPS 203.
-/
import Privacy.Link
import KemImpl.Correct.Main
import KemImpl.Correct.XWingLayout
import KemImpl.Correct.KpkeSpec
import KemImpl.Correct.Codec

open OracleComp OracleSpec ENNReal MeasureTheory

namespace PQSAP

namespace Link

open KemSpec KemSpec.MLKEM

/-! ## Byte lemmas -/

theorem extract_append_of_le (a b : Bytes) {i j : Nat} (hj : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append, show j - a.size = 0 by omega]
  have : b.extract (i - a.size) 0 = ByteArray.empty :=
    ByteArray.extract_eq_empty_iff.2 (Nat.le_trans (Nat.min_le_left _ _) (Nat.zero_le _))
  rw [this, ByteArray.append_empty]

theorem extract_append_of_ge (a b : Bytes) {i j : Nat} (hi : a.size ≤ i) :
    (a ++ b).extract i j = b.extract (i - a.size) (j - a.size) := by
  rw [ByteArray.extract_append]
  have : a.extract i j = ByteArray.empty :=
    ByteArray.extract_eq_empty_iff.2 (Nat.le_trans (Nat.min_le_right _ _) hi)
  rw [this, ByteArray.empty_append]

/-! ## The lengths of the specification's outputs -/

theorem size_encodeVec (d : Nat) (v : Array Poly) : (encodeVec d v).size = v.size * (32 * d) := by
  unfold encodeVec
  refine Array.foldl_induction (motive := fun i (acc : Bytes) => acc.size = i * (32 * d)) ?_ ?_
  · simp
  · intro i acc h
    rw [ByteArray.size_append, h, (KemImpl.Correct.Codec.byteEncode_spec d _).1]
    ring

theorem size_kgVecs (p : Params) (ρ σ : Bytes) :
    (KemImpl.Correct.KPKE.kgVecs p ρ σ).1.size = p.k ∧
      (KemImpl.Correct.KPKE.kgVecs p ρ σ).2.size = p.k := by
  simp [KemImpl.Correct.KPKE.kgVecs, matVec, genMatrix]

theorem size_kpkeKeyGen (p : Params) (d : Bytes) :
    (kpkeKeyGen p d).1.size = 384 * p.k + 32 ∧ (kpkeKeyGen p d).2.size = 384 * p.k := by
  rw [KemImpl.Correct.KPKE.kpkeKeyGen_eq]
  unfold KemImpl.Correct.KPKE.kpkeKeyGenRS
  simp only [ByteArray.size_append, size_encodeVec, (size_kgVecs _ _ _).1, (size_kgVecs _ _ _).2,
    KemImpl.Correct.XWingProof.size_G1]
  constructor <;> ring

theorem size_kpkeEncrypt (p : Params) (ek m r : Bytes) :
    (kpkeEncrypt p ek m r).size = p.ctLen := by
  rw [KemImpl.Correct.KPKE.kpkeEncrypt_eq]
  unfold KemImpl.Correct.KPKE.kpkeEncF Params.ctLen
  simp only [ByteArray.size_append, size_encodeVec, (KemImpl.Correct.Codec.byteEncode_spec _ _).1]
  simp [matTVec, genMatrix]
  ring

theorem size_keyGenInternal (p : Params) (d z : Bytes) (hz : z.size = 32) :
    (keyGenInternal p d z).1.size = p.ekLen ∧ (keyGenInternal p d z).2.size = p.dkLen := by
  refine ⟨(size_kpkeKeyGen p d).1, ?_⟩
  show ((kpkeKeyGen p d).2 ++ (kpkeKeyGen p d).1 ++ H (kpkeKeyGen p d).1 ++ z).size = _
  rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, (size_kpkeKeyGen p d).1,
    (size_kpkeKeyGen p d).2, KemImpl.Correct.XWingProof.size_sha3_256', hz, Params.dkLen]
  ring

theorem size_encapsInternal (p : Params) (ek m : Bytes) :
    (encapsInternal p ek m).1.size = 32 ∧ (encapsInternal p ek m).2.size = p.ctLen :=
  ⟨KemImpl.Correct.XWingProof.size_G1 _, size_kpkeEncrypt _ _ _ _⟩

theorem size_decapsInternal (p : Params) (dk c : Bytes) : (decapsInternal p dk c).size = 32 := by
  unfold decapsInternal
  dsimp only
  split
  · exact KemImpl.Correct.XWingProof.size_shake256 _ _
  · exact KemImpl.Correct.XWingProof.size_G1 _

/-- The specification's outputs have the lengths of parameter set `p` on every input of the
right lengths, for every parameter set. -/
theorem specLengths (p : Params) : Lengths (MLKEM.sizes p) 32 (MLKEM.det p) where
  keyGen c hc := size_keyGenInternal p _ _ (by
    rw [ByteArray.size_extract, hc]; rfl)
  encaps ek m _ _ := size_encapsInternal p ek m
  decaps dk c _ _ := size_decapsInternal p dk c

theorem size_progOutput (σ : CT.State) (a : CT.Arr) (n : Nat) :
    (KemImpl.Correct.progOutput σ a n).size = n := by
  rw [KemImpl.Correct.progOutput_eq]
  exact KemImpl.Correct.size_bytesOf _ _ _ _

/-- The programs' outputs have the lengths of parameter set `p`: each is read off its array
with that length. -/
theorem progLengths (p : Params) : Lengths (MLKEM.sizes p) 32 (KemImpl.Correct.progMLKEM p) where
  keyGen _ _ := ⟨size_progOutput _ _ _, size_progOutput _ _ _⟩
  encaps _ _ _ _ := ⟨size_progOutput _ _ _, size_progOutput _ _ _⟩
  decaps _ _ _ _ := size_progOutput _ _ _

/-! ## The two KEMs -/

/-- FIPS 203's internal algorithms for parameter set `p` as a core KEM. -/
@[reducible] def specKEM (p : Params) : KEM := core (MLKEM.det p) (MLKEM.sizes p) 32 (specLengths p)

/-- The constant-time programs for parameter set `p` as a core KEM. -/
@[reducible] def progKEM (p : Params) : KEM :=
  core (KemImpl.Correct.progMLKEM p) (MLKEM.sizes p) 32 (progLengths p)

/-! ## Key generation keeps the domain -/

/-- The matrix seed in the encapsulation key is key generation's `ρ`. -/
theorem ek_rho (p : Params) (d z : Bytes) :
    (keyGenInternal p d z).1.extract (384 * p.k) (384 * p.k + 32) = (G (d.push p.k.toUInt8)).1 := by
  show (kpkeKeyGen p d).1.extract _ _ = _
  rw [KemImpl.Correct.KPKE.kpkeKeyGen_eq]
  unfold KemImpl.Correct.KPKE.kpkeKeyGenRS
  have h1 := size_encodeVec 12 (KemImpl.Correct.KPKE.kgVecs p (G (d.push p.k.toUInt8)).1
    (G (d.push p.k.toUInt8)).2).1
  rw [(size_kgVecs _ _ _).1] at h1
  refine ByteArray.extract_append_eq_right (by rw [h1]; ring) ?_
  rw [h1, KemImpl.Correct.XWingProof.size_G1]; ring

/-- The matrix seed in the copy of the encapsulation key inside the decapsulation key is key
generation's `ρ`. -/
theorem dk_rho (p : Params) (d z : Bytes) :
    (keyGenInternal p d z).2.extract (768 * p.k) (768 * p.k + 32) = (G (d.push p.k.toUInt8)).1 := by
  have hdk : (keyGenInternal p d z).2 = (kpkeKeyGen p d).2 ++ (keyGenInternal p d z).1 ++
      H (keyGenInternal p d z).1 ++ z := rfl
  have hek := (size_kpkeKeyGen p d).1
  have hdkP := (size_kpkeKeyGen p d).2
  have hek' : (keyGenInternal p d z).1.size = 384 * p.k + 32 := hek
  rw [hdk, extract_append_of_le _ _ (by
      rw [ByteArray.size_append, ByteArray.size_append, hdkP, hek']; omega),
    extract_append_of_le _ _ (by rw [ByteArray.size_append, hdkP, hek']; omega),
    extract_append_of_ge _ _ (by rw [hdkP]; omega), hdkP,
    show 768 * p.k - 384 * p.k = 384 * p.k by omega,
    show 768 * p.k + 32 - 384 * p.k = 384 * p.k + 32 by omega]
  exact ek_rho p d z

/-- A key pair generated from coins in `MLKEM.domain p nb` puts every later encapsulation and
decapsulation under it in the domain. -/
theorem mlkemClosed (p : Params) (nb : Nat) :
    Closed (MLKEM.sizes p) (MLKEM.domain p nb) (MLKEM.det p) := by
  intro c _ hc
  have hρ : keyGenRho p c = (G ((c.extract 0 32).push p.k.toUInt8)).1 := rfl
  refine ⟨fun e _ => ?_, fun ct _ => ?_⟩
  · show MatrixWithin nb p.k ((keyGenInternal p _ _).1.extract (384 * p.k) (384 * p.k + 32))
    rw [ek_rho, ← hρ]; exact hc
  · show MatrixWithin nb p.k ((keyGenInternal p _ _).2.extract (768 * p.k) (768 * p.k + 32))
    rw [dk_rho, ← hρ]; exact hc

/-! ## The transfer -/

/-- SampleNTT's block bound in the programs, `sampleBlocks + sampleFuel = 1029`. -/
abbrev sampleBound : Nat := KemImpl.MLKEM.sampleBlocks + KemImpl.MLKEM.sampleFuel

/-- `eps_dom` for ML-KEM: the probability that uniform key-generation coins `d ‖ z` lie outside
the domain of `KemImpl.Correct.mlkem_refines`, that is, that SampleNTT needs more than
`sampleBound` SHAKE128 blocks for some entry of the matrix generated from key generation's
`ρ`. Its value is cited from FIPS 203, Appendix B, not proved. -/
noncomputable def mlkemEpsDom (p : Params) : ℝ≥0∞ :=
  epsDom (MLKEM.sizes p) (MLKEM.domain p sampleBound)

variable (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
include hp

/-- **ML-KEM, IND-CCA.** For ML-KEM-512, -768 and -1024 and every adversary, the programs' and
the specification's IND-CCA advantages differ by at most `2 * mlkemEpsDom p`. -/
theorem mlkem_ind (A : (progKEM p).toScheme.IND_CCA_Adversary) :
    ENNReal.absDiff ((progKEM p).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp A)
      ((specKEM p).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (coreInd A))
      ≤ 2 * mlkemEpsDom p :=
  refines_ind _ _ _ _ _ _ _ (KemImpl.Correct.mlkem_refines p hp)
    (mlkemClosed p sampleBound) A

theorem mlkem_ind_le (A : (progKEM p).toScheme.IND_CCA_Adversary) :
    (progKEM p).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp A
      ≤ (specKEM p).toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (coreInd A)
        + 2 * mlkemEpsDom p :=
  refines_ind_le _ _ _ _ _ _ _ (KemImpl.Correct.mlkem_refines p hp)
    (mlkemClosed p sampleBound) A

/-- **ML-KEM, ANO-CCA.** For ML-KEM-512, -768 and -1024 and every adversary, the programs' and
the specification's ANO-CCA advantages differ by at most `4 * mlkemEpsDom p`. -/
theorem mlkem_ano (A : (progKEM p).toScheme.ANO_CCA_Adversary) :
    ENNReal.absDiff ((progKEM p).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp A)
      ((specKEM p).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (coreAno A))
      ≤ 4 * mlkemEpsDom p :=
  refines_ano _ _ _ _ _ _ _ (KemImpl.Correct.mlkem_refines p hp)
    (mlkemClosed p sampleBound) A

theorem mlkem_ano_le (A : (progKEM p).toScheme.ANO_CCA_Adversary) :
    (progKEM p).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp A
      ≤ (specKEM p).toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (coreAno A)
        + 4 * mlkemEpsDom p :=
  refines_ano_le _ _ _ _ _ _ _ (KemImpl.Correct.mlkem_refines p hp)
    (mlkemClosed p sampleBound) A

/-- **ML-KEM, correctness error.** For ML-KEM-512, -768 and -1024, the probabilities that
VCVio's correctness experiment outputs `false` for the programs and for the specification differ
by at most `mlkemEpsDom p`. -/
theorem mlkem_corr :
    ENNReal.absDiff (𝒟[(progKEM p).toScheme.correctnessExperiment] {false})
      (𝒟[(specKEM p).toScheme.correctnessExperiment] {false}) ≤ mlkemEpsDom p := by
  have h := refines_corr _ _ _ _ _ (progLengths p) (specLengths p)
    (KemImpl.Correct.mlkem_refines p hp) (mlkemClosed p sampleBound)
  unfold mlkemEpsDom
  with_reducible exact h

end Link

end PQSAP
