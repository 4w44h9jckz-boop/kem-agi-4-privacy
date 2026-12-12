/-
Privacy/MLKEMCollision.lean -- ML-KEM's decapsulation-collision term, which `XWingPCA.lean` leaves
open, bounded by the collision resistance of ML-KEM's shared-secret derivation.

`mlkem` is VCVio's model of FIPS 203's internal algorithms (`LatticeCrypto/MLKEM/Internal.lean`:
ML-KEM.KeyGen_internal, ML-KEM.Encaps_internal and ML-KEM.Decaps_internal) as a KEM, for any
parameter set, with the encoding and the primitives `G`, `H`, `J`, the PRF and the XOF left
abstract. Its coins are the seeds `d` and `z` and the message `m`, drawn uniformly.

Decapsulation is one function of one input (`decaps_eq`). `keyFn` maps `(m', H(ek))` to the first
half of `G(m' ‖ H(ek))` and `(z, c)` to `J(z ‖ c)`; `kin` gives `(m', H(ek))` when re-encryption
returns the ciphertext and `(z, c)` otherwise. Under one key `kin` is injective (`kin_inj`): two
accepted ciphertexts with one `m'` are the same re-encryption, and two rejected ones carry the
same `c`. Under two keys equal inputs need equal `H(ek)` or equal `z` (`kin_cross`). So two pairs
with one decapsulation give two distinct inputs with one `keyFn` value, or two keys that share
`H(ek)` or `z` (`collides_imp`). Neither step uses ML-KEM's correctness.

PROVED (`dc_bound`): for every collision adversary `B` against `mlkem`,

  DC(B) ≤ CR_keyFn(redCR B) + CR_hk(redKey) + 2 / 2^256,

with CR VCVio's `crAdvantage` and `|Seed32| = 2^256` (`card_seed`). `redCR B` generates two key
pairs, runs `B` with the plaintext checks answered by the secret keys, and returns the first pair
of distinct inputs in `B`'s list with one `keyFn` value (`findPair`). `hk d` is `H(ek)` for the key
generated from `d`, and `redKey` returns the seeds `d` of two fresh key pairs, so `CR_hk(redKey)`
is the probability that two honest keys with different `d` hash alike. With `xwing_anocca_pca`
this gives X-Wing's ANO-CCA with ML-KEM as its first half (`xwing_anocca_mlkem`):

  ANO-CCA(A) ≤ IND-CCA(redANOR true A) + IND-CCA(redANOR false A) + wANO-PCA(redPCA A)
    + CR_keyFn(redCR (redDC A true)) + CR_keyFn(redCR (redDC A false))
    + 2 CR_hk(redKey) + 4 / 2^256.

ASSUMED: that `keyFn` and `hk` resist these named collision finders. Both are fixed functions, and
a fixed function always has collisions, so the assumption is about these programs and not about
every adversary. In FIPS 203, `G` is SHA3-512, `J` is SHAKE256 with a 32-byte output and `H` is
SHA3-256; `keyFn`'s output has 256 bits, so its collision resistance is at most about 128 bits by
the birthday bound. ML-KEM's wANO-PCA and X-Wing's IND-CCA are the other terms, as in
`XWingPCA.lean`.

NOT PROVED: that the model matches an implementation. The primitives are abstract here. FIPS 203's
input checks (Section 7) are outside the internal algorithms, and the types fix the lengths. X-Wing
derives ML-KEM's seeds from its own secret key; the model draws them uniformly. The oracle is
classical.
-/
import Privacy.XWingPCA
import LatticeCrypto.MLKEM.Internal
import VCVio.CryptoFoundations.HardnessAssumptions.CollisionResistance

open OracleComp OracleSpec ENNReal MeasureTheory MLKEM CollisionResistance

namespace PQSAP

/-- A bound on every continuation event survives a common draw. -/
theorem prEvent_bind_prop_le {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) {ε : ℝ≥0∞}
    (h : ∀ a, prEvent (f a) ≤ ε) : prEvent (mx >>= f) ≤ ε := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_of_discrete]
  calc ∫⁻ a, prEvent (f a) ∂𝒟[mx] ≤ ∫⁻ _, ε ∂𝒟[mx] := lintegral_mono h
    _ = ε * 𝒟[mx] Set.univ := lintegral_const ε
    _ ≤ ε := mul_le_of_le_one_right' (evalDist_apply_univ_le_one mx)

/-- A collision advantage is the probability of the event it counts. -/
theorem crAdvantage_eq {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (A : ProbComp (X × X)) : crAdvantage f A = Pr{let p ← A}[p.1 ≠ p.2 ∧ f p.1 = f p.2] := by
  unfold crAdvantage crExperiment
  rw [← prEvent_eq_evalDist_singleton]
  simp only [prEvent_norm]
  exact prEvent_congr _ _ _ fun _ => decide_eq_true_iff

/-- Two distinct entries of `l` with one image under `f`. -/
def CollIn {α β : Type} (f : α → β) (l : List α) : Prop :=
  ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ f x = f y

/-- The first entry of `l` that collides under `f` with a later one, paired with the first such
later entry; `(d, d)` when there is none. -/
def findPair {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (d : α) : List α → α × α
  | [] => (d, d)
  | x :: l =>
    match l.find? (fun y => decide (x ≠ y ∧ f x = f y)) with
    | some y => (x, y)
    | none => findPair f d l

theorem findPair_spec {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (d : α)
    (l : List α) (h : CollIn f l) :
    (findPair f d l).1 ≠ (findPair f d l).2 ∧ f (findPair f d l).1 = f (findPair f d l).2 := by
  induction l with
  | nil => obtain ⟨x, hx, _⟩ := h; cases hx
  | cons x l ih =>
    simp only [findPair]
    split
    next y hy => simpa using List.find?_some hy
    next hn =>
      apply ih
      obtain ⟨a, ha', b, hb', hab, hf⟩ := h
      rw [List.find?_eq_none] at hn
      rcases List.mem_cons.mp ha' with rfl | ha <;> rcases List.mem_cons.mp hb' with rfl | hb
      · exact absurd rfl hab
      · exact absurd (by simp [hab, hf]) (hn b hb)
      · exact absurd (by simp [Ne.symm hab, hf.symm]) (hn a ha)
      · exact ⟨a, ha, b, hb, hab, hf⟩

namespace MLKEMColl

variable {params : Params} (ring : NTTRingOps) (encoding : Encoding params)
  [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV]
  (prims : Primitives params encoding)

/-- ML-KEM's internal algorithms (FIPS 203, Algorithms 16 to 18) as a KEM. The coins are the
key-generation seeds `d` and `z` and the encapsulation message `m`. -/
@[reducible] def mlkem : KEM where
  PK := EncapsulationKey params encoding
  SK := DecapsulationKey params encoding
  CT := Ciphertext params encoding
  SS := SharedSecret
  Coins := Seed32 × Seed32 × Message
  keygen kc := keygenInternal ring encoding prims kc.1 kc.2.1
  encaps ek kc := encapsInternal ring encoding prims ek kc.2.2
  decaps := decapsInternal ring encoding prims

/-- The inputs of ML-KEM's shared-secret derivation: `(m, H(ek))` for `G`, or `(z, c)` for
`J`. -/
abbrev KIn := (Message × PublicKeyHash) ⊕ (Seed32 × encoding.EncodedU × encoding.EncodedV)

/-- ML-KEM's shared-secret derivation: the first half of `G(m ‖ H(ek))`, or `J(z ‖ c)`. -/
def keyFn : KIn encoding → SharedSecret
  | .inl x => (prims.gEncaps x.1 x.2).1
  | .inr y => prims.jReject y.1 y.2.1 y.2.2

/-- The input decapsulation hands to `keyFn`: `(m', H(ek))` when re-encryption gives the
ciphertext back, `(z, c)` otherwise. -/
def kin (dk : DecapsulationKey params encoding) (c : Ciphertext params encoding) : KIn encoding :=
  if c = KPKE.encrypt ring encoding prims dk.ekPKE (KPKE.decrypt ring encoding prims dk.dkPKE c)
      (prims.gEncaps (KPKE.decrypt ring encoding prims dk.dkPKE c) dk.ekHash).2 then
    .inl (KPKE.decrypt ring encoding prims dk.dkPKE c, dk.ekHash)
  else .inr (dk.z, c.uEncoded, c.vEncoded)

theorem decaps_eq (dk : DecapsulationKey params encoding) (c : Ciphertext params encoding) :
    decapsInternal ring encoding prims dk c
      = keyFn encoding prims (kin ring encoding prims dk c) := by
  show (if c = KPKE.encrypt ring encoding prims dk.ekPKE
      (KPKE.decrypt ring encoding prims dk.dkPKE c)
      (prims.gEncaps (KPKE.decrypt ring encoding prims dk.dkPKE c) dk.ekHash).2
    then (prims.gEncaps (KPKE.decrypt ring encoding prims dk.dkPKE c) dk.ekHash).1
    else prims.jReject dk.z c.uEncoded c.vEncoded) = _
  unfold kin
  split_ifs <;> rfl

theorem kin_inj (dk : DecapsulationKey params encoding) {c c' : Ciphertext params encoding}
    (h : kin ring encoding prims dk c = kin ring encoding prims dk c') : c = c' := by
  unfold kin at h
  split_ifs at h with h1 h2 h2 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
  · rw [h1, h2, h.1]
  · calc c = ⟨c.uEncoded, c.vEncoded⟩ := rfl
      _ = ⟨c'.uEncoded, c'.vEncoded⟩ := by rw [h.2.1, h.2.2]
      _ = c' := rfl

theorem kin_cross (dk0 dk1 : DecapsulationKey params encoding) {c c' : Ciphertext params encoding}
    (h : kin ring encoding prims dk0 c = kin ring encoding prims dk1 c') :
    dk0.ekHash = dk1.ekHash ∨ dk0.z = dk1.z := by
  unfold kin at h
  split_ifs at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
  · exact .inl h.2
  · exact .inr h.1

/-- The derivation input of every pair of the list, each under the key it names. -/
def kins (sk0 sk1 : DecapsulationKey params encoding)
    (l : List (Bool × Ciphertext params encoding)) :
    List (KIn encoding) :=
  l.map fun u => kin ring encoding prims (if u.1 then sk1 else sk0) u.2

/-- A decapsulation collision is a collision of `keyFn`, unless the two keys share `H(ek)` or
`z`. -/
theorem collides_imp (sk0 sk1 : DecapsulationKey params encoding)
    (l : List (Bool × Ciphertext params encoding))
    (h : Collides (mlkem ring encoding prims) sk0 sk1 l) :
    CollIn (keyFn encoding prims) (kins ring encoding prims sk0 sk1 l)
      ∨ sk0.ekHash = sk1.ekHash ∨ sk0.z = sk1.z := by
  obtain ⟨⟨bu, cu⟩, hu, ⟨bv, cv⟩, hv, huv, he⟩ := h
  by_cases hk : kin ring encoding prims (if bu then sk1 else sk0) cu
      = kin ring encoding prims (if bv then sk1 else sk0) cv
  · right
    cases bu <;> cases bv <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hk
    · exact absurd (by rw [kin_inj ring encoding prims sk0 hk]) huv
    · exact kin_cross ring encoding prims sk0 sk1 hk
    · exact (kin_cross ring encoding prims sk1 sk0 hk).imp Eq.symm Eq.symm
    · exact absurd (by rw [kin_inj ring encoding prims sk1 hk]) huv
  · left
    refine ⟨_, List.mem_map_of_mem hu, _, List.mem_map_of_mem hv, hk, ?_⟩
    rw [← decaps_eq, ← decaps_eq]
    exact he

/-- The collision finder for `keyFn` built from a collision adversary `B`: it generates both key
pairs, runs `B` with the plaintext checks answered by the secret keys, and returns the first two
distinct derivation inputs in `B`'s list with one image. -/
noncomputable def redCR (B : DCAdversary (mlkem ring encoding prims)) :
    ProbComp (KIn encoding × KIn encoding) := do
  let kc0 ← $ᵗ (Seed32 × Seed32 × Message)
  let kc1 ← $ᵗ (Seed32 × Seed32 × Message)
  let l ← simulateQ (pcoImpl (mlkem ring encoding prims)
      (keygenInternal ring encoding prims kc0.1 kc0.2.1).2
      (keygenInternal ring encoding prims kc1.1 kc1.2.1).2)
    (B.run (keygenInternal ring encoding prims kc0.1 kc0.2.1).1
      (keygenInternal ring encoding prims kc1.1 kc1.2.1).1)
  return findPair (keyFn encoding prims) (.inl (kc0.2.2, kc0.2.2))
    (kins ring encoding prims (keygenInternal ring encoding prims kc0.1 kc0.2.1).2
      (keygenInternal ring encoding prims kc1.1 kc1.2.1).2 l)

/-- `H(ek)` for the encapsulation key generated from the seed `d`. -/
def hk (d : Seed32) : PublicKeyHash :=
  encapsulationKeyHash encoding prims (KPKE.keygenFromSeed ring encoding prims d).1

theorem dc_le (B : DCAdversary (mlkem ring encoding prims)) :
    dcAdvantage (mlkem ring encoding prims) B
      ≤ crAdvantage (keyFn encoding prims) (redCR ring encoding prims B)
        + Pr{let kc0 ← $ᵗ (Seed32 × Seed32 × Message)
             let kc1 ← $ᵗ (Seed32 × Seed32 × Message)}[
            hk ring encoding prims kc0.1 = hk ring encoding prims kc1.1 ∨ kc0.2.1 = kc1.2.1] := by
  classical
  rw [crAdvantage_eq]
  unfold dcAdvantage redCR
  simp only [prEvent_norm]
  refine prEvent_bind_prop_le_add _ _ _ _ fun kc0 => ?_
  rw [map_eq_bind_pure_comp]
  refine prEvent_bind_prop_le_add _ _ _ _ fun kc1 => ?_
  by_cases hK : hk ring encoding prims kc0.1 = hk ring encoding prims kc1.1 ∨ kc0.2.1 = kc1.2.1
  · refine (prEvent_le_one _).trans ?_
    simp only [Function.comp_apply, prEvent_pure_prop, hK, ↓reduceIte]
    exact le_add_self
  · simp only [Function.comp_apply, prEvent_pure_prop, hK, ↓reduceIte, add_zero]
    refine prEvent_mono _ _ _ fun l hl => ?_
    rcases collides_imp ring encoding prims _ _ l hl with hc | hc
    · exact findPair_spec _ _ _ hc
    · exact absurd hc hK

/-- The collision finder for `hk`: it draws two key-generation coins and returns their seeds
`d`. -/
noncomputable def redKey : ProbComp (Seed32 × Seed32) := do
  let kc0 ← $ᵗ (Seed32 × Seed32 × Message)
  let kc1 ← $ᵗ (Seed32 × Seed32 × Message)
  return (kc0.1, kc1.1)

omit [DecidableEq encoding.EncodedU] [DecidableEq encoding.EncodedV] in
/-- Two key pairs share `H(ek)` only if their seeds `d` give a collision of `hk` or are equal,
and they share `z` only if their seeds `z` are equal; each seed equality has probability
`1/|Seed32|`. -/
theorem key_le :
    Pr{let kc0 ← $ᵗ (Seed32 × Seed32 × Message)
       let kc1 ← $ᵗ (Seed32 × Seed32 × Message)}[
      hk ring encoding prims kc0.1 = hk ring encoding prims kc1.1 ∨ kc0.2.1 = kc1.2.1]
      ≤ crAdvantage (hk ring encoding prims) redKey + 2 * (Fintype.card Seed32 : ℝ≥0∞)⁻¹ := by
  classical
  have hsplit :
      Pr{let kc0 ← $ᵗ (Seed32 × Seed32 × Message); let kc1 ← $ᵗ (Seed32 × Seed32 × Message)}[
        hk ring encoding prims kc0.1 = hk ring encoding prims kc1.1 ∨ kc0.2.1 = kc1.2.1]
      ≤ Pr{let kc0 ← $ᵗ (Seed32 × Seed32 × Message); let kc1 ← $ᵗ (Seed32 × Seed32 × Message)}[
          kc0.1 ≠ kc1.1 ∧ hk ring encoding prims kc0.1 = hk ring encoding prims kc1.1]
        + Pr{let kc0 ← $ᵗ (Seed32 × Seed32 × Message); let kc1 ← $ᵗ (Seed32 × Seed32 × Message)}[
          kc0.1 = kc1.1 ∨ kc0.2.1 = kc1.2.1] := by
    refine prEvent_bind_prop_le_add _ _ _ _ fun kc0 => ?_
    have h := prEvent_or_le ($ᵗ (Seed32 × Seed32 × Message) : ProbComp _)
      (fun kc1 => kc0.1 ≠ kc1.1 ∧ hk ring encoding prims kc0.1 = hk ring encoding prims kc1.1)
      (fun kc1 => kc0.1 = kc1.1 ∨ kc0.2.1 = kc1.2.1)
    refine le_trans (prEvent_mono ($ᵗ (Seed32 × Seed32 × Message) : ProbComp _) _ _
      fun kc1 h => ?_) h
    by_cases hd : kc0.1 = kc1.1
    · exact .inr (.inl hd)
    · rcases h with h | h
      · exact .inl ⟨hd, h⟩
      · exact .inr (.inr h)
  refine hsplit.trans (add_le_add (le_of_eq ?_) ?_)
  · rw [crAdvantage_eq]
    unfold redKey
    simp only [prEvent_norm]
  · refine prEvent_bind_prop_le _ _ fun kc0 => ?_
    refine (prEvent_or_le ($ᵗ (Seed32 × Seed32 × Message) : ProbComp _) (fun kc1 => kc0.1 = kc1.1)
      (fun kc1 => kc0.2.1 = kc1.2.1)).trans ?_
    rw [two_mul]
    refine add_le_add (le_of_eq ?_) ?_
    · exact (SampleableType.prEvent_uniformSample_fst (β := Seed32 × Message)
        (fun d => kc0.1 = d)).trans (SampleableType.prEvent_uniformSample_eq_singleton' kc0.1)
    · refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst
        (fun kc1 : Seed32 × Seed32 × Message => kc0.2.1 = kc1.2.1) fun _ => le_of_eq ?_
      exact (SampleableType.prEvent_uniformSample_fst (β := Message) (fun z => kc0.2.1 = z)).trans
        (SampleableType.prEvent_uniformSample_eq_singleton' kc0.2.1)

/-- ML-KEM's decapsulation-collision term: a collision of `keyFn` found by `redCR B`, a collision
of `hk` between two honestly generated keys, or equal seeds. -/
theorem dc_bound (B : DCAdversary (mlkem ring encoding prims)) :
    dcAdvantage (mlkem ring encoding prims) B
      ≤ crAdvantage (keyFn encoding prims) (redCR ring encoding prims B)
        + (crAdvantage (hk ring encoding prims) redKey + 2 * (Fintype.card Seed32 : ℝ≥0∞)⁻¹) :=
  (dc_le ring encoding prims B).trans (add_le_add le_rfl (key_le ring encoding prims))

/-- `Seed32` has `2^256` elements. -/
theorem card_seed : Fintype.card Seed32 = 2 ^ 256 := by
  rw [show Fintype.card Seed32 = Fintype.card (Fin 32 → UInt8) from Fintype.ofEquiv_card _,
    Fintype.card_fun, Fintype.card_fin, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  norm_num

section XWing

variable (F : Type) [CommRing F] [SampleableType F] {G : Type} [AddCommGroup G] [Module F G]
  [DecidableEq G] (g : G) (Key : Type) [SampleableType Key]

open XWingROM in
/-- X-Wing's ANO-CCA with ML-KEM's internal algorithms as its first half, in the random oracle
model, from its IND-CCA, ML-KEM's wANO-PCA, and the collision resistance of `keyFn` and `hk`. -/
theorem xwing_anocca_mlkem
    (A : (xwingRO (mlkem ring encoding prims) F g Key).ANO_CCA_Adversary) :
    (xwingRO (mlkem ring encoding prims) F g Key).ANO_CCA_Advantage
        (ProbCompRuntime.rom (roSpec (mlkem ring encoding prims) (G := G) Key)) A
      ≤ (xwingRO (mlkem ring encoding prims) F g Key).IND_CCA_Advantage
          (ProbCompRuntime.rom (roSpec (mlkem ring encoding prims) (G := G) Key))
          (AnoROM.redANOR (xwingRO (mlkem ring encoding prims) F g Key) true A)
        + ((crAdvantage (keyFn encoding prims)
              (redCR ring encoding prims (redDC (mlkem ring encoding prims) F g Key A true))
            + (crAdvantage (hk ring encoding prims) redKey
              + 2 * (Fintype.card Seed32 : ℝ≥0∞)⁻¹))
          + pcaAdvantage (mlkem ring encoding prims) (redPCA (mlkem ring encoding prims) F g Key A)
          + (crAdvantage (keyFn encoding prims)
              (redCR ring encoding prims (redDC (mlkem ring encoding prims) F g Key A false))
            + (crAdvantage (hk ring encoding prims) redKey
              + 2 * (Fintype.card Seed32 : ℝ≥0∞)⁻¹)))
        + (xwingRO (mlkem ring encoding prims) F g Key).IND_CCA_Advantage
          (ProbCompRuntime.rom (roSpec (mlkem ring encoding prims) (G := G) Key))
          (AnoROM.redANOR (xwingRO (mlkem ring encoding prims) F g Key) false A) := by
  refine (xwing_anocca_pca (mlkem ring encoding prims) F g Key A).trans ?_
  gcongr
  · exact dc_bound ring encoding prims _
  · exact dc_bound ring encoding prims _

end XWing

end MLKEMColl

end PQSAP
