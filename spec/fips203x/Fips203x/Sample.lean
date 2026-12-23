import Fips203x.Hash
import KemImpl.Correct.GenMatrix

/-!
# SampleNTT and the matrix `Â`

The note's SampleNTT is a `partial_fixpoint`: it returns `none` when its loop never ends. Ours is an
unbounded `while`, and `KemSpec.Refine.SampleWithin nb B` says that it accepts 256 coefficients within
the first `nb` blocks of SHAKE128 output. Here the note's SampleNTT returns our result whenever
`SampleWithin nb B` holds for some `nb` (`SampleNTT_eq`), and returns `none` when it holds for none
(`SampleNTT_eq_none`). The same holds for the whole matrix (`expand_eq`, `expand_eq_none`). The note's
version of Algorithm 7 with the iteration limit of Appendix B, `bounded`, agrees with `SampleWithin`
when the limit is `56 nb` (`bounded_eq_some`, `bounded_eq_none`).
-/

namespace Fips203x
open Standards Standards.Fips203
open KemSpec.MLKEM (sampleNTT genMatrix SampleWithin MatrixWithin)
open KemImpl.Correct.GenMat (strm candF accF accF_succ accF_mono exists_acc sampleNTT_spec
  sampleWithin_acc accepted_eq)

/-- An array of naturals as the note's array of 256 integers modulo `m`. -/
def pm (m : Nat) [NeZero m] (a : Array Nat) : Vector (Z m) 256 := .ofFn fun i => Fin.ofNat m a[i.val]!

/-- An array of naturals as the note's array of 256 integers modulo `q`. -/
abbrev pq (a : Array Nat) : Vector (Z q) 256 := pm q a

theorem getElem_pm (m : Nat) [NeZero m] (a : Array Nat) (i : Nat) (h : i < 256) :
    (pm m a)[i] = Fin.ofNat m a[i]! := by simp [pm]

theorem rate168 : Rate 168 := Or.inr (Or.inr rfl)
theorem rate136 : Rate 136 := Or.inr (Or.inl rfl)
theorem rate72 : Rate 72 := Or.inl rfl

theorem q_eq : KemSpec.MLKEM.q = q := rfl

theorem toBitVec_toUInt8 (n : Nat) : n.toUInt8.toBitVec = BitVec.ofNat 8 n := rfl

/-- Byte `i` of the note's SHAKE128 stream is byte `i` of ours. -/
theorem stream_eq (B : ByteArray) (i : Nat) :
    stream (bl B) i = (strm (KemSpec.Keccak.absorb 168 0x1F B) i).toBitVec := by
  unfold stream
  have h := shake128_eq B (i + 1) (8 * (i + 1))
    (show (KemSpec.Keccak.shake128 B (i + 1)).size = i + 1 from size_sponge 168 rate168 _ _ _) rfl
  rw [← h, getElem_bv, KemImpl.Correct.GenMat.shake128_get B _ _ (by omega)]

section
variable (f : Nat → UInt8)

/-- The accepted candidates among the first `n`, as the note's integers modulo `q`. -/
def accL (n : Nat) : List (Z q) := (List.range n).filterMap fun c => accept (candF f c)

theorem accL_succ (n : Nat) : accL f (n + 1) = accL f n ++ (accept (candF f n)).toList := by
  simp only [accL, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases accept (candF f n) <;> rfl

theorem length_accL (n : Nat) : (accL f n).length = accF f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accL_succ, List.length_append, ih, accF_succ, q_eq]
    unfold accept; split <;> simp_all

theorem getElem_accL (n c : Nat) (hc : c < n) (hq : candF f c < q) :
    (accL f n)[accF f c]'(by rw [length_accL]; exact KemImpl.Correct.GenMat.accF_lt_of_acc f hq hc) =
      ⟨candF f c, hq⟩ := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [accL_succ]
    by_cases hcn : c < n
    · rw [List.getElem_append_left (by rw [length_accL]; exact KemImpl.Correct.GenMat.accF_lt_of_acc f hq hcn)]
      exact ih hcn
    · obtain rfl : c = n := by omega
      rw [List.getElem_append_right (by rw [length_accL]; omega)]
      simp [accept, hq, length_accL]

end

/-- The note's accepted coefficients after `t` iterations are the accepted ones among our first `2t`
candidates. -/
theorem accepted_eq_accL (B : ByteArray) (t : Nat) :
    accepted (bl B) t = accL (strm (KemSpec.Keccak.absorb 168 0x1F B)) (2 * t) := by
  have hc : ∀ s, candidates (bl B) s =
      [candF (strm (KemSpec.Keccak.absorb 168 0x1F B)) (2 * s),
        candF (strm (KemSpec.Keccak.absorb 168 0x1F B)) (2 * s + 1)] := by
    intro s
    simp only [candidates, candF, stream_eq, Nat.add_zero]
    rw [show 2 * s % 2 = 0 by omega, show (2 * s + 1) % 2 = 1 by omega, show 2 * s / 2 = s by omega,
      show (2 * s + 1) / 2 = s by omega]
    rfl
  unfold accepted accL
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.filterMap_append, ih,
      show 2 * (t + 1) = 2 * t + 1 + 1 by omega, List.range_succ, List.range_succ, List.append_assoc,
      List.filterMap_append]
    simp [hc] <;> rfl

theorem bv_index (ρ : ByteArray) (hρ : ρ.size = 32) (i j : Nat)
    (h : ((ρ.push j.toUInt8).push i.toUInt8).size = 34) :
    bv ((ρ.push j.toUInt8).push i.toUInt8) h = bv ρ hρ ++ #v[BitVec.ofNat 8 j, BitVec.ofNat 8 i] := by
  apply bv_eq_of_bl
  rw [bl_push, bl_push, Vector.toList_append, toList_bv]
  simp [toBitVec_toUInt8]

/-- When our SampleNTT finishes within `nb` blocks, the note's returns its result. -/
theorem SampleNTT_eq (B : ByteArray) (hB : B.size = 34) (nb : Nat) (hw : SampleWithin nb B) :
    SampleNTT (bv B hB) = some (pq (sampleNTT B)) := by
  generalize hf : strm (KemSpec.Keccak.absorb 168 0x1F B) = f
  have hacc := sampleWithin_acc B nb hw
  obtain ⟨-, hget⟩ := sampleNTT_spec B _ hacc
  rw [hf] at hacc hget
  rw [SampleNTT_eq_some]
  refine ⟨56 * nb, ?_⟩
  rw [toList_bv, accepted_eq_accL, hf, show 2 * (56 * nb) = 112 * nb by omega, List.prefix_iff_eq_take]
  have hl : 256 ≤ (accL f (112 * nb)).length := by rw [length_accL]; exact hacc
  apply List.ext_getElem (by simp; omega)
  intro s h1 h2
  simp only [Vector.length_toList] at h1
  obtain ⟨c, hc, hq, hs⟩ := exists_acc f (112 * nb) s (by omega)
  rw [Vector.getElem_toList, getElem_pm, List.getElem_take]
  have := getElem_accL f (112 * nb) c hc hq
  simp only [hs] at this
  rw [this]
  have := hget c hq (by omega)
  rw [hs] at this
  rw [this]
  exact Fin.ext (Nat.mod_eq_of_lt hq)

/-- When the note's SampleNTT returns, ours finishes within some number of blocks. -/
theorem sampleWithin_of_SampleNTT (B : ByteArray) (hB : B.size = 34) (a : Tq)
    (h : SampleNTT (bv B hB) = some a) : ∃ nb, SampleWithin nb B := by
  rw [SampleNTT_eq_some] at h
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  have hl := ht.length_le
  rw [toList_bv, accepted_eq_accL, length_accL] at hl
  unfold SampleWithin
  rw [accepted_eq B t _ (Nat.le_refl _)]
  have := accF_mono (strm (KemSpec.Keccak.absorb 168 0x1F B)) (show 2 * t ≤ 112 * t by omega)
  simp at hl
  omega

theorem SampleNTT_eq_none (B : ByteArray) (hB : B.size = 34) (h : ∀ nb, ¬ SampleWithin nb B) :
    SampleNTT (bv B hB) = none := by
  cases e : SampleNTT (bv B hB) with
  | none => rfl
  | some a => obtain ⟨nb, hw⟩ := sampleWithin_of_SampleNTT B hB a e; exact absurd hw (h nb)

theorem sampleWithin_iff (B : ByteArray) (nb : Nat) :
    SampleWithin nb B ↔ 256 ≤ accF (strm (KemSpec.Keccak.absorb 168 0x1F B)) (112 * nb) := by
  unfold SampleWithin; rw [accepted_eq B nb _ (Nat.le_refl _)]

theorem sampleWithin_mono (B : ByteArray) {nb nb' : Nat} (h : nb ≤ nb') (hw : SampleWithin nb B) :
    SampleWithin nb' B := by
  rw [sampleWithin_iff] at hw ⊢
  have := accF_mono (strm (KemSpec.Keccak.absorb 168 0x1F B)) (show 112 * nb ≤ 112 * nb' by omega)
  omega

/-- Appendix B: an iteration of Algorithm 7 reads three bytes, so `nb` blocks of 168 bytes are `56 nb`
iterations. -/
theorem sampleWithin_iff_accepted (B : ByteArray) (hB : B.size = 34) (nb : Nat) :
    SampleWithin nb B ↔ 256 ≤ (accepted (bv B hB).toList (56 * nb)).length := by
  rw [sampleWithin_iff, toList_bv, accepted_eq_accL, length_accL, show 2 * (56 * nb) = 112 * nb by omega]

/-- The note's Algorithm 7 with the limit `56 nb` of Appendix B returns our result when `SampleWithin nb B`
holds. -/
theorem bounded_eq_some (B : ByteArray) (hB : B.size = 34) (nb : Nat) (hw : SampleWithin nb B) :
    bounded (56 * nb) (bv B hB) = some (pq (sampleNTT B)) := by
  rw [bounded_eq, ite_no (by have := (sampleWithin_iff_accepted B hB nb).1 hw; omega), SampleNTT_eq B hB nb hw]

/-- The note's Algorithm 7 with the limit `56 nb` returns `none` when `SampleWithin nb B` fails. -/
theorem bounded_eq_none (B : ByteArray) (hB : B.size = 34) (nb : Nat) (hw : ¬ SampleWithin nb B) :
    bounded (56 * nb) (bv B hB) = none := by
  rw [bounded_eq, ite_yes (by rw [sampleWithin_iff_accepted B hB nb] at hw; omega)]

theorem exists_bound (Q : Nat → Nat → Prop) (mono : ∀ n n' x, n ≤ n' → Q n x → Q n' x) (m : Nat)
    (h : ∀ x < m, ∃ n, Q n x) : ∃ n, ∀ x < m, Q n x := by
  induction m with
  | zero => exact ⟨0, fun x hx => absurd hx (by omega)⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := ih fun x hx => h x (by omega)
    obtain ⟨n', hn'⟩ := h m (by omega)
    refine ⟨max n n', fun x hx => ?_⟩
    by_cases hxm : x < m
    · exact mono _ _ _ (Nat.le_max_left _ _) (hn x hxm)
    · obtain rfl : x = m := by omega
      exact mono _ _ _ (Nat.le_max_right _ _) hn'

/-- Our matrix of polynomials as the note's. -/
def pmat (k : Nat) (A : Array (Array (Array Nat))) : Vector (Vector Tq k) k :=
  .ofFn fun i => .ofFn fun j => pq A[i.val]![j.val]!

theorem genMatrix_get (k : Nat) (ρ : ByteArray) (i j : Nat) (hi : i < k) (hj : j < k) :
    (genMatrix k ρ)[i]![j]! = sampleNTT ((ρ.push j.toUInt8).push i.toUInt8) := by
  simp [genMatrix, getElem!_pos, hi, hj]

section
variable [P : ParameterSet]

/-- When every entry of our matrix finishes within `nb` blocks, the note's matrix is ours. -/
theorem expand_eq (ρ : ByteArray) (hρ : ρ.size = 32) (nb : Nat) (hw : MatrixWithin nb k ρ) :
    expand (bv ρ hρ) = some (pmat k (genMatrix k ρ)) := by
  rw [expand_eq_some]
  intro i j
  rw [← bv_index ρ hρ i j (by simp [hρ]), SampleNTT_eq _ _ nb (hw i i.isLt j j.isLt)]
  simp [pmat, genMatrix_get k ρ i j i.isLt j.isLt]

/-- When the note's matrix exists, our matrix finishes within some number of blocks. -/
theorem matrixWithin_of_expand (ρ : ByteArray) (hρ : ρ.size = 32) (A : Vector (Vector Tq k) k)
    (h : expand (bv ρ hρ) = some A) : ∃ nb, MatrixWithin nb k ρ := by
  rw [expand_eq_some] at h
  have hij : ∀ i < k, ∀ j < k, ∃ nb, SampleWithin nb ((ρ.push j.toUInt8).push i.toUInt8) := by
    intro i hi j hj
    have := h ⟨i, hi⟩ ⟨j, hj⟩
    rw [← bv_index ρ hρ i j (by simp [hρ])] at this
    exact sampleWithin_of_SampleNTT _ _ _ this
  obtain ⟨nb, hnb⟩ := exists_bound (fun nb i => ∀ j < k, SampleWithin nb ((ρ.push j.toUInt8).push i.toUInt8))
    (fun n n' i hn h j hj => sampleWithin_mono _ hn (h j hj)) k (fun i hi =>
      exists_bound (fun nb j => SampleWithin nb ((ρ.push j.toUInt8).push i.toUInt8))
        (fun n n' j hn h => sampleWithin_mono _ hn h) k (hij i hi))
  exact ⟨nb, hnb⟩

theorem expand_eq_none (ρ : ByteArray) (hρ : ρ.size = 32) (h : ∀ nb, ¬ MatrixWithin nb k ρ) :
    expand (bv ρ hρ) = none := by
  cases e : expand (bv ρ hρ) with
  | none => rfl
  | some A => obtain ⟨nb, hw⟩ := matrixWithin_of_expand ρ hρ A e; exact absurd hw (h nb)

end

end Fips203x
