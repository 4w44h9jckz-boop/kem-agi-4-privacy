import KemImpl.Correct.SpongeSpec
import KemSpec.Refine
import Init.Internal.Order.While
import KemImpl.Correct.Sponge
import KemImpl.Correct.Xof
import KemImpl.Correct.Codec
import KemImpl.Correct.Refine

/-!
# `genMatrixS` meets `GenMatrixOK`

`KemImpl.Correct.genMatrixOK`: for every prefix and output array satisfying the decidable name
facts `GenMatrixNames`, `genMatrixS pfx k rho A` computes `Â[i, j] = SampleNTT(ρ ‖ j ‖ i)`.
Stages: the SampleNTT bridge (`sampleNTT_spec`), the slot phase (`run_slots`), the ten
compaction rounds (`run_comp`), the copy-out (`run_copyOut`), the rare loop (`run_whl`), one
entry (`run_entry`) and the two loops (`run_entries`).
-/

-- ===== GSpec =====
/-!
# SampleNTT as "the first 256 accepted candidates of the SHAKE128 stream"
-/

namespace KemImpl.Correct.GenMat
open KemSpec KemSpec.Keccak KemSpec.MLKEM

theorem if_pos' {c : Prop} [Decidable c] (h : c) {α : Sort _} {t e : α} : (if c then t else e) = t :=
  ite_eq_left_iff.mpr (fun h' => absurd h h')
theorem if_neg' {c : Prop} [Decidable c] (h : ¬c) {α : Sort _} {t e : α} : (if c then t else e) = e :=
  ite_eq_right_iff.mpr (fun h' => absurd h' h)
open KemImpl.Correct.Sponge (byteAt iterF keccakF_iterF sqOut squeeze_eq)

/-- Byte `p` of the XOF stream from the absorbed state `s0`. -/
def strm (s0 : Lanes) (p : Nat) : UInt8 := byteAt (iterF (p / 168) s0) (p % 168)

/-- Candidate `c` of SampleNTT on the byte stream `f`. -/
def candF (f : Nat → UInt8) (c : Nat) : Nat :=
  if c % 2 = 0 then (f (3 * (c / 2))).toNat + 256 * ((f (3 * (c / 2) + 1)).toNat % 16)
  else (f (3 * (c / 2) + 1)).toNat / 16 + 16 * (f (3 * (c / 2) + 2)).toNat

/-- How many of the first `n` candidates are below `q`. -/
def accF (f : Nat → UInt8) : Nat → Nat
  | 0 => 0
  | n + 1 => accF f n + if candF f n < q then 1 else 0

theorem accF_succ (f : Nat → UInt8) (n : Nat) :
    accF f (n + 1) = accF f n + if candF f n < q then 1 else 0 := rfl

theorem accF_le_succ (f : Nat → UInt8) (n : Nat) : accF f n ≤ accF f (n + 1) ∧ accF f (n + 1) ≤ accF f n + 1 := by
  rw [accF_succ]; split <;> omega

theorem accF_mono (f : Nat → UInt8) {m n : Nat} (h : m ≤ n) : accF f m ≤ accF f n := by
  induction n with
  | zero => rw [show m = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    by_cases hm : m = n + 1
    · rw [hm]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (accF_le_succ f n).1

theorem accF_le (f : Nat → UInt8) (n : Nat) : accF f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := (accF_le_succ f n).2; omega

theorem accF_sub (f : Nat → UInt8) {m n : Nat} (h : m ≤ n) : accF f n ≤ accF f m + (n - m) := by
  induction n with
  | zero => rw [show m = 0 by omega]; omega
  | succ n ih =>
    by_cases hm : m = n + 1
    · rw [hm]; omega
    · have := ih (by omega); have := (accF_le_succ f n).2; omega

/-- An accepted candidate before `n` has a smaller count than `n`. -/
theorem accF_lt_of_acc (f : Nat → UInt8) {c n : Nat} (hc : candF f c < q) (h : c < n) :
    accF f c < accF f n := by
  have h1 : accF f (c + 1) = accF f c + 1 := by rw [accF_succ, if_pos' hc]
  have := accF_mono f (show c + 1 ≤ n by omega)
  omega

/-- Every count below `accF f M` is the count of an accepted candidate before `M`. -/
theorem exists_acc (f : Nat → UInt8) (M s : Nat) (h : s < accF f M) :
    ∃ c < M, candF f c < q ∧ accF f c = s := by
  induction M with
  | zero => simp [accF] at h
  | succ M ih =>
    by_cases hs : s < accF f M
    · obtain ⟨c, hc, h1, h2⟩ := ih hs
      exact ⟨c, by omega, h1, h2⟩
    · rw [accF_succ] at h
      by_cases hq : candF f M < q
      · exact ⟨M, by omega, hq, by rw [if_pos' hq] at h; omega⟩
      · rw [if_neg' hq] at h; omega

/-! ## The XOF stream -/

theorem forIn_id_congr {α β : Type} (l : List α) (init : β) (f g : α → β → Id (ForInStep β))
    (h : ∀ a b, f a b = g a b) : forIn l init f = forIn l init g := by
  rw [show f = g from funext fun a => funext fun b => h a b]

def sqStep (st : Lanes × Nat × ByteArray) : Lanes × Nat × ByteArray :=
  let s := if st.2.1 = 168 then keccakF st.1 else st.1
  let pos := if st.2.1 = 168 then 0 else st.2.1
  (s, pos + 1, st.2.2.push (byteAt s pos))

theorem squeeze_fold (ctx : XOF) (l : Nat) :
    ctx.squeeze l =
      (⟨((List.range l).foldl (fun st _ => sqStep st) (ctx.s, ctx.pos, ByteArray.emptyWithCapacity l)).1,
        ((List.range l).foldl (fun st _ => sqStep st) (ctx.s, ctx.pos, ByteArray.emptyWithCapacity l)).2.1⟩,
       ((List.range l).foldl (fun st _ => sqStep st) (ctx.s, ctx.pos, ByteArray.emptyWithCapacity l)).2.2) := by
  unfold XOF.squeeze
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [forIn_id_congr _ _ _ (fun _ st => pure (ForInStep.yield (sqStep st))) (by
    intro a b
    simp only [sqStep]
    split <;> rfl)]
  rw [List.forIn_pure_yield_eq_foldl]
  simp [Std.Legacy.Range.size, List.range_eq_range']

/-- The XOF context is at stream position `p`. -/
def AtPos (s0 : Lanes) (p : Nat) (s : Lanes) (pos : Nat) : Prop :=
  ∃ t, s = iterF t s0 ∧ pos ≤ 168 ∧ 168 * t + pos = p

theorem sqStep_at (s0 : Lanes) (p : Nat) (s : Lanes) (pos : Nat) (out : ByteArray)
    (h : AtPos s0 p s pos) :
    AtPos s0 (p + 1) (sqStep (s, pos, out)).1 (sqStep (s, pos, out)).2.1 ∧
    (sqStep (s, pos, out)).2.2 = out.push (strm s0 p) := by
  obtain ⟨t, hs, hp, ht⟩ := h
  subst hs
  unfold sqStep strm
  dsimp only
  by_cases h168 : pos = 168
  · rw [if_pos' h168, if_pos' h168, keccakF_iterF]
    refine ⟨⟨t + 1, rfl, by omega, by omega⟩, ?_⟩
    rw [show p / 168 = t + 1 by omega, show p % 168 = 0 by omega]
  · rw [if_neg' h168, if_neg' h168]
    refine ⟨⟨t, rfl, by omega, by omega⟩, ?_⟩
    rw [show p / 168 = t by omega, show p % 168 = pos by omega]

theorem squeeze3 (s0 : Lanes) (p : Nat) (ctx : XOF) (h : AtPos s0 p ctx.s ctx.pos) :
    AtPos s0 (p + 3) (ctx.squeeze 3).1.s (ctx.squeeze 3).1.pos ∧
    (ctx.squeeze 3).2[0]! = strm s0 p ∧ (ctx.squeeze 3).2[1]! = strm s0 (p + 1) ∧
    (ctx.squeeze 3).2[2]! = strm s0 (p + 2) := by
  rw [squeeze_fold]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  obtain ⟨a1, b1⟩ := sqStep_at s0 p ctx.s ctx.pos (ByteArray.emptyWithCapacity 3) h
  generalize sqStep (ctx.s, ctx.pos, ByteArray.emptyWithCapacity 3) = st1 at a1 b1
  obtain ⟨s1, pos1, out1⟩ := st1
  obtain ⟨a2, b2⟩ := sqStep_at s0 (p + 1) s1 pos1 out1 a1
  generalize sqStep (s1, pos1, out1) = st2 at a2 b2
  obtain ⟨s2, pos2, out2⟩ := st2
  obtain ⟨a3, b3⟩ := sqStep_at s0 (p + 1 + 1) s2 pos2 out2 a2
  generalize sqStep (s2, pos2, out2) = st3 at a3 b3
  obtain ⟨s3, pos3, out3⟩ := st3
  simp only at a3 b3 b2 b1 ⊢
  subst b1 b2 b3
  rw [show p + 1 + 1 = p + 2 by omega] at a3 ⊢
  refine ⟨by rw [show p + 3 = p + 2 + 1 by omega]; exact a3, ?_, ?_, ?_⟩ <;>
  · rw [KemImpl.Correct.Sponge.bget!]; rfl

/-! ## SampleNTT's loop -/

def ntBody (_ : Unit) (st : XOF × Poly × Nat) : Id (ForInStep (XOF × Poly × Nat)) :=
  if st.2.2 < 256 then
    let C := (st.1.squeeze 3).2
    let d₁ := C[0]!.toNat + 256 * (C[1]!.toNat % 16)
    let d₂ := C[1]!.toNat / 16 + 16 * C[2]!.toNat
    let a1 := if d₁ < q then st.2.1.set! st.2.2 d₁ else st.2.1
    let j1 := if d₁ < q then st.2.2 + 1 else st.2.2
    if d₂ < q ∧ j1 < 256 then pure (.yield ((st.1.squeeze 3).1, a1.set! j1 d₂, j1 + 1))
    else pure (.yield ((st.1.squeeze 3).1, a1, j1))
  else pure (.done st)

theorem forIn_loop_congr {β : Type} (init : β) (f g : Unit → β → Id (ForInStep β))
    (h : ∀ a b, f a b = g a b) : forIn Lean.Loop.mk init f = forIn Lean.Loop.mk init g := by
  rw [show f = g from funext fun a => funext fun b => h a b]

theorem sampleNTT_loop (B : Bytes) :
    sampleNTT B = (Id.run (forIn Lean.Loop.mk (XOF.absorb B, Array.replicate 256 0, 0) ntBody)).2.1 := by
  unfold sampleNTT
  dsimp only
  rw [forIn_loop_congr _ _ ntBody]
  · rfl
  intro a st
  obtain ⟨ctx, a, j⟩ := st
  simp only [ntBody]
  split
  · split <;> split <;> rfl
  · rfl

theorem loop_step {β : Type} (st : β) (f : Unit → β → Id (ForInStep β)) :
    Id.run (forIn Lean.Loop.mk st f) =
      match Id.run (f () st) with
      | .done v => v
      | .yield v => Id.run (forIn Lean.Loop.mk v f) := by
  rw [show forIn Lean.Loop.mk st f = Lean.Loop.forIn Lean.Loop.mk st f from rfl,
    Lean.Loop.forIn_eq_of_monadTail]
  simp only [Id.run, bind]
  generalize f () st = x
  cases x <;> rfl

/-- The loop invariant after `g` three-byte groups. -/
def NtInv (s0 : Lanes) (g : Nat) (st : XOF × Poly × Nat) : Prop :=
  AtPos s0 (3 * g) st.1.s st.1.pos ∧ st.2.1.size = 256 ∧ st.2.2 = min 256 (accF (strm s0) (2 * g)) ∧
  ∀ c < 2 * g, candF (strm s0) c < q → accF (strm s0) c < 256 →
    st.2.1[accF (strm s0) c]! = candF (strm s0) c

theorem getElem!_set!_poly (a : Poly) (i j : Nat) (w : Nat) :
    (a.set! i w)[j]! = if i = j ∧ i < a.size then w else a[j]! := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; by_cases h2 : i < a.size <;> simp [h2]
  · simp [h]

theorem cand_even (f : Nat → UInt8) (g : Nat) :
    candF f (2 * g) = (f (3 * g)).toNat + 256 * ((f (3 * g + 1)).toNat % 16) := by
  unfold candF
  rw [if_pos' (by omega), show 2 * g / 2 = g by omega]

theorem cand_odd (f : Nat → UInt8) (g : Nat) :
    candF f (2 * g + 1) = (f (3 * g + 1)).toNat / 16 + 16 * (f (3 * g + 2)).toNat := by
  unfold candF
  rw [if_neg' (by omega), show (2 * g + 1) / 2 = g by omega]

def stepA (f : Nat → UInt8) (g : Nat) (a : Poly) : Poly :=
  let j := accF f (2 * g); let d1 := candF f (2 * g); let d2 := candF f (2 * g + 1)
  let a1 := if d1 < q then a.set! j d1 else a
  let j1 := if d1 < q then j + 1 else j
  if d2 < q ∧ j1 < 256 then a1.set! j1 d2 else a1

def stepJ (f : Nat → UInt8) (g : Nat) : Nat :=
  let j := accF f (2 * g); let d1 := candF f (2 * g); let d2 := candF f (2 * g + 1)
  let j1 := if d1 < q then j + 1 else j
  if d2 < q ∧ j1 < 256 then j1 + 1 else j1

theorem step_arr (f : Nat → UInt8) (g : Nat) (a : Poly) (hsz : a.size = 256)
    (hj : accF f (2 * g) < 256)
    (hgood : ∀ c < 2 * g, candF f c < q → accF f c < 256 → a[accF f c]! = candF f c) :
    (stepA f g a).size = 256 ∧ stepJ f g = min 256 (accF f (2 * g + 2)) ∧
    ∀ c < 2 * g + 2, candF f c < q → accF f c < 256 → (stepA f g a)[accF f c]! = candF f c := by
  unfold stepA stepJ
  dsimp only
  generalize ha1 : (if candF f (2 * g) < q then a.set! (accF f (2 * g)) (candF f (2 * g)) else a) = a1
  generalize hj1d : (if candF f (2 * g) < q then accF f (2 * g) + 1 else accF f (2 * g)) = j1
  have hacc1 := accF_succ f (2 * g)
  have hacc2 := accF_succ f (2 * g + 1)
  have hmono : ∀ c < 2 * g, candF f c < q → accF f c < accF f (2 * g) :=
    fun c hc hq => accF_lt_of_acc f hq hc
  have ha1' : a1.size = 256 := by
    rw [← ha1]; split <;> simp [hsz]
  have hj1 : j1 = accF f (2 * g + 1) := by
    rw [← hj1d, hacc1]; split <;> simp
  have ha1g : ∀ c < 2 * g + 1, candF f c < q → accF f c < 256 → a1[accF f c]! = candF f c := by
    intro c hc hq hlt
    rw [← ha1]
    by_cases hc2 : c = 2 * g
    · subst hc2
      rw [if_pos' hq, getElem!_set!_poly, if_pos' ⟨rfl, by rw [hsz]; exact hj⟩]
    · have := hmono c (by omega) hq
      split
      · rw [getElem!_set!_poly, if_neg' (by omega)]; exact hgood c (by omega) hq hlt
      · exact hgood c (by omega) hq hlt
  have ha1 := ha1'
  refine ⟨?_, ?_, ?_⟩
  · split <;> simp [ha1]
  · rw [show 2 * g + 2 = 2 * g + 1 + 1 by omega, hacc2, ← hj1]
    have : j1 ≤ 256 := by rw [hj1, hacc1]; split <;> omega
    by_cases h2 : candF f (2 * g + 1) < q
    · rw [if_pos' h2]
      by_cases h3 : j1 < 256
      · rw [if_pos' (show candF f (2 * g + 1) < q ∧ j1 < 256 from ⟨h2, h3⟩)]; omega
      · rw [if_neg' (show ¬(candF f (2 * g + 1) < q ∧ j1 < 256) from fun h => h3 h.2)]; omega
    · rw [if_neg' (show ¬(candF f (2 * g + 1) < q ∧ j1 < 256) from fun h => h2 h.1), if_neg' h2]
      omega
  · intro c hc hq hlt
    by_cases hc2 : c = 2 * g + 1
    · subst hc2
      rw [← hj1] at hlt
      rw [if_pos' (show candF f (2 * g + 1) < q ∧ j1 < 256 from ⟨hq, hlt⟩), getElem!_set!_poly,
        if_pos' ⟨hj1, by rw [ha1]; exact hlt⟩]
    · have := accF_lt_of_acc f hq (show c < 2 * g + 1 by omega)
      split
      · rw [getElem!_set!_poly, if_neg' (by omega)]; exact ha1g c (by omega) hq hlt
      · exact ha1g c (by omega) hq hlt

theorem ntBody_step (s0 : Lanes) (g : Nat) (st : XOF × Poly × Nat) (h : NtInv s0 g st)
    (hj : st.2.2 < 256) :
    ∃ st', Id.run (ntBody () st) = .yield st' ∧ NtInv s0 (g + 1) st' := by
  obtain ⟨hpos, hsz, hjv, hgood⟩ := h
  obtain ⟨ctx, a, j⟩ := st
  simp only at hpos hsz hjv hgood hj
  have hj' : j = accF (strm s0) (2 * g) := by omega
  subst hj'
  obtain ⟨r1, r2, r3⟩ := step_arr (strm s0) g a hsz hj hgood
  unfold ntBody
  dsimp only
  rw [if_pos' hj]
  obtain ⟨p1, c0, c1, c2⟩ := squeeze3 s0 (3 * g) ctx hpos
  generalize ctx.squeeze 3 = r at p1 c0 c1 c2 ⊢
  obtain ⟨ctx', C⟩ := r
  dsimp only at p1 c0 c1 c2 ⊢
  have he := cand_even (strm s0) g
  have ho := cand_odd (strm s0) g
  rw [← c0, ← c1] at he
  rw [← c1, ← c2] at ho
  rw [← he, ← ho]
  refine ⟨(ctx', stepA (strm s0) g a, stepJ (strm s0) g), ?_,
    ⟨by rw [show 3 * (g + 1) = 3 * g + 3 by omega]; exact p1, r1, ?_, ?_⟩⟩
  · unfold stepA stepJ; dsimp only
    by_cases h1 : candF (strm s0) (2 * g) < q <;> simp only [h1, ↓reduceIte] <;> split <;> rfl
  · simp only; rw [r2, show 2 * (g + 1) = 2 * g + 2 by omega]
  · intro c hc hq hlt; exact r3 c (by omega) hq hlt

/-- What SampleNTT returns: candidate number `c`, if accepted and among the first 256 accepted,
at index `accF c`. -/
theorem sampleNTT_spec (B : Bytes) (M : Nat)
    (hM : 256 ≤ accF (strm (absorb 168 0x1F B)) M) :
    (sampleNTT B).size = 256 ∧
    ∀ c, candF (strm (absorb 168 0x1F B)) c < q → accF (strm (absorb 168 0x1F B)) c < 256 →
      (sampleNTT B)[accF (strm (absorb 168 0x1F B)) c]! = candF (strm (absorb 168 0x1F B)) c := by
  generalize hs0 : absorb 168 0x1F B = s0 at hM ⊢
  have key : ∀ m g st, NtInv s0 g st → 256 ≤ accF (strm s0) (2 * (g + m)) →
      (Id.run (forIn Lean.Loop.mk st ntBody)).2.1.size = 256 ∧
      ∀ c, candF (strm s0) c < q → accF (strm s0) c < 256 →
        (Id.run (forIn Lean.Loop.mk st ntBody)).2.1[accF (strm s0) c]! = candF (strm s0) c := by
    intro m
    induction m with
    | zero =>
      intro g st hinv hacc
      obtain ⟨_, hsz, hjv, hgood⟩ := hinv
      have h2 : 256 ≤ accF (strm s0) (2 * g) := by simpa using hacc
      rw [loop_step]
      have hdone : Id.run (ntBody () st) = .done st := by
        unfold ntBody; rw [if_neg' (by omega)]; rfl
      rw [hdone]
      refine ⟨hsz, fun c hq hlt => hgood c (Nat.lt_of_not_le fun hc => ?_) hq hlt⟩
      have := accF_mono (strm s0) (show 2 * g ≤ c by omega)
      omega
    | succ m ih =>
      intro g st hinv hacc
      by_cases hj : st.2.2 < 256
      · obtain ⟨st', h1, h2⟩ := ntBody_step s0 g st hinv hj
        rw [loop_step, h1]
        exact ih (g + 1) st' h2 (by rw [show g + 1 + m = g + (m + 1) by omega]; exact hacc)
      · obtain ⟨_, hsz, hjv, hgood⟩ := hinv
        rw [loop_step]
        have hdone : Id.run (ntBody () st) = .done st := by
          unfold ntBody; rw [if_neg' hj]; rfl
        rw [hdone]
        refine ⟨hsz, fun c hq hlt => hgood c (Nat.lt_of_not_le fun hc => ?_) hq hlt⟩
        have := accF_mono (strm s0) (show 2 * g ≤ c by omega)
        omega
  have hinit : NtInv s0 0 (XOF.absorb B, Array.replicate 256 0, 0) :=
    ⟨⟨0, by rw [← hs0]; rfl, Nat.zero_le _, rfl⟩, by simp, by simp [accF], fun c hc => absurd hc (by omega)⟩
  rw [sampleNTT_loop]
  exact key M 0 _ hinit (by
    have := accF_mono (strm s0) (show M ≤ 2 * (0 + M) by omega); omega)

/-! ## The stream is SHAKE128's output -/

theorem shake128_get (B : Bytes) (n p : Nat) (hp : p < n) :
    (shake128 B n)[p]! = strm (absorb 168 0x1F B) p := by
  unfold shake128 sponge
  rw [squeeze_eq 168 _ n (by decide), KemImpl.Correct.Sponge.bget!]
  unfold sqOut strm
  rw [getElem!_pos _ p (by simpa using hp)]
  simp

theorem candidate_eq (B : Bytes) (N c : Nat) (hc : c < 112 * N) :
    candidate (shake128 B (168 * N)) c = candF (strm (absorb 168 0x1F B)) c := by
  unfold candidate candF
  dsimp only
  rw [shake128_get B _ _ (by omega), shake128_get B _ _ (by omega), shake128_get B _ _ (by omega)]

theorem accepted_eq (B : Bytes) (N n : Nat) (hn : n ≤ 112 * N) :
    accepted (shake128 B (168 * N)) n = accF (strm (absorb 168 0x1F B)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold accepted at ih ⊢
    rw [List.range_succ, List.filter_append, List.length_append, ih (by omega), accF_succ]
    simp only [List.filter_cons, List.filter_nil, candidate_eq B N n (by omega)]
    split <;> simp_all

theorem sampleWithin_acc (B : Bytes) (N : Nat) (h : SampleWithin N B) :
    256 ≤ accF (strm (absorb 168 0x1F B)) (112 * N) := by
  unfold SampleWithin at h
  rwa [accepted_eq B N _ (Nat.le_refl _)] at h

end KemImpl.Correct.GenMat

-- ===== GWord =====
/-!
# Slot words of the oblivious compaction
-/

namespace KemImpl.Correct.GenMat

theorem tn (m : Nat) (h : m < 2 ^ 64) : (m.toUInt64).toNat = m := UInt64.toNat_ofNat_of_lt' h

theorem and_max (X : UInt64) : X &&& ((0 : UInt64) - 1) = X := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, show ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (UInt64.toNat_lt X)

theorem max_and (X : UInt64) : ((0 : UInt64) - 1) &&& X = X := by
  rw [UInt64.and_comm, and_max]

/-- The slot word of an accepted candidate with displacement `d` and value `e`. -/
def word (d e : Nat) : UInt64 := (2 ^ 31 + d * 2 ^ 16 + e).toUInt64

theorem toNat_word (d e : Nat) (hd : d < 2 ^ 15) (he : e < 2 ^ 16) :
    (word d e).toNat = 2 ^ 31 + d * 2 ^ 16 + e := tn _ (by omega)

theorem or_word (d e : Nat) (hd : d < 2 ^ 15) (he : e < 2 ^ 16) (dW eW : UInt64)
    (hdW : dW.toNat = d) (heW : eW.toNat = e) :
    ((1 : UInt64) <<< 31 ||| dW <<< 16 ||| eW) = word d e := by
  apply UInt64.toNat_inj.mp
  rw [toNat_word d e hd he, UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_shiftLeft,
    UInt64.toNat_shiftLeft, hdW, heW]
  rw [show (1 : UInt64).toNat = 1 from rfl, show (31 : UInt64).toNat % 64 = 31 from rfl,
    show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show 1 * 2 ^ 31 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show d * 2 ^ 16 < 2 ^ 64 by omega)]
  have h1 : 1 * 2 ^ 31 ||| d * 2 ^ 16 = 2 ^ 31 + d * 2 ^ 16 := by
    have := Nat.two_pow_add_eq_or_of_lt (i := 31) (b := d * 2 ^ 16) (by omega) 1
    rw [Nat.mul_one] at this
    rw [Nat.one_mul, ← this]
  have h2 : (2 ^ 31 + d * 2 ^ 16) ||| e = 2 ^ 31 + d * 2 ^ 16 + e := by
    have := Nat.two_pow_add_eq_or_of_lt (i := 16) (b := e) he (2 ^ 15 + d)
    rw [show 2 ^ 16 * (2 ^ 15 + d) = 2 ^ 31 + d * 2 ^ 16 by omega] at this
    exact this.symm
  rw [h1, h2]

theorem word_and_fff (d e : Nat) (hd : d < 2 ^ 15) (he : e < 4096) :
    (word d e &&& 0xFFF) = e.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, toNat_word d e hd (by omega), show (0xFFF : UInt64).toNat = 2 ^ 12 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, tn e (by omega)]
  omega

def movesW (R z : UInt64) : UInt64 := (z >>> 31) &&& (z >>> (R + 16)) &&& 1
def staysW (R z : UInt64) : UInt64 := (z >>> 31) &&& ((z >>> (R + 16)) ^^^ 1) &&& 1
/-- What round `R` keeps of the slot `s + 2^R` at `s`, and of slot `s` itself. -/
def gW (R y : UInt64) : UInt64 := y &&& ((0 : UInt64) - movesW R y)
def hW (R x : UInt64) : UInt64 := x &&& ((0 : UInt64) - staysW R x)

theorem gW_zero (R : UInt64) : gW R 0 = 0 := by simp [gW]
theorem hW_zero (R : UInt64) : hW R 0 = 0 := by simp [hW]

theorem shr_word (r d e : Nat) (hr : r < 10) (hd : d < 1024) (he : e < 4096) :
    (word d e >>> 31).toNat = 1 ∧
    (word d e >>> (r.toUInt64 + 16)).toNat % 2 = d / 2 ^ r % 2 := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, toNat_word d e (by omega) (by omega),
    show (31 : UInt64).toNat % 64 = 31 from rfl,
    show (r.toUInt64 + 16).toNat % 64 = r + 16 by
      rw [UInt64.toNat_add, tn r (by omega), show (16 : UInt64).toNat = 16 from rfl]; omega]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  refine ⟨by omega, ?_⟩
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.reducePow, Nat.reduceAdd] <;> omega

theorem bit01 (w : Nat) : w % 2 = 0 ∨ w % 2 = 1 := by omega

theorem movesW_word (r d e : Nat) (hr : r < 10) (hd : d < 1024) (he : e < 4096) :
    movesW r.toUInt64 (word d e) = (d / 2 ^ r % 2).toUInt64 := by
  obtain ⟨h1, h2⟩ := shr_word r d e hr hd he
  apply UInt64.toNat_inj.mp
  unfold movesW
  rw [UInt64.toNat_and, UInt64.toNat_and, h1, tn _ (by omega), show (1 : UInt64).toNat = 1 from rfl,
    Nat.one_and_eq_mod_two, Nat.and_one_is_mod, Nat.mod_mod, h2]

theorem xor1_mod2 (w : Nat) : (w ^^^ 1) % 2 = 1 - w % 2 := by
  have := Nat.xor_mod_two_pow (a := w) (b := 1) (n := 1)
  rw [Nat.pow_one] at this
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one w with h | h <;> rw [h] <;> decide

theorem staysW_word (r d e : Nat) (hr : r < 10) (hd : d < 1024) (he : e < 4096) :
    staysW r.toUInt64 (word d e) = (1 - d / 2 ^ r % 2).toUInt64 := by
  obtain ⟨h1, h2⟩ := shr_word r d e hr hd he
  apply UInt64.toNat_inj.mp
  unfold staysW
  rw [UInt64.toNat_and, UInt64.toNat_and, h1, tn _ (by omega), show (1 : UInt64).toNat = 1 from rfl,
    Nat.one_and_eq_mod_two, Nat.and_one_is_mod, Nat.mod_mod, UInt64.toNat_xor,
    show (1 : UInt64).toNat = 1 from rfl, xor1_mod2, h2]

theorem gW_word (r d e : Nat) (hr : r < 10) (hd : d < 1024) (he : e < 4096) :
    gW r.toUInt64 (word d e) = if d / 2 ^ r % 2 = 1 then word d e else 0 := by
  unfold gW
  rw [movesW_word r d e hr hd he]
  rcases bit01 (d / 2 ^ r) with h | h <;> rw [h]
  · simp
  · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]; exact and_max _

theorem hW_word (r d e : Nat) (hr : r < 10) (hd : d < 1024) (he : e < 4096) :
    hW r.toUInt64 (word d e) = if d / 2 ^ r % 2 = 1 then 0 else word d e := by
  unfold hW
  rw [staysW_word r d e hr hd he]
  rcases bit01 (d / 2 ^ r) with h | h <;> rw [h]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]; exact and_max _
  · simp

end KemImpl.Correct.GenMat

-- ===== GComb =====
/-!
# The oblivious compaction moves each accepted candidate to its rank
-/

namespace KemImpl.Correct.GenMat
open KemSpec KemSpec.MLKEM

variable (f : Nat → UInt8)

/-- Displacement of candidate `c`: the number of rejected candidates before it. -/
def dsp (c : Nat) : Nat := c - accF f c

/-- Position of candidate `c` after `r` rounds. -/
def posR (r c : Nat) : Nat := c - dsp f c % 2 ^ r

/-- Slot word of candidate `c`. -/
def slotW (c : Nat) : UInt64 := if candF f c < q then word (dsp f c) (candF f c) else 0

theorem dsp_le (c : Nat) : dsp f c ≤ c := Nat.sub_le _ _

theorem posR_le (r c : Nat) : posR f r c ≤ c := Nat.sub_le _ _

theorem posR_lt (r c1 c2 : Nat) (h12 : c1 < c2) (h1 : candF f c1 < q) :
    posR f r c1 < posR f r c2 := by
  have hA := accF_lt_of_acc f h1 h12
  have hB := accF_sub f (Nat.le_of_lt h12)
  have hl1 := accF_le f c1
  have hl2 := accF_le f c2
  unfold posR dsp
  generalize hM : 2 ^ r = M
  have hM0 : 0 < M := by rw [← hM]; exact Nat.two_pow_pos r
  generalize accF f c1 = A1 at *
  generalize accF f c2 = A2 at *
  have hd : c1 - A1 ≤ c2 - A2 := by omega
  have e1 := Nat.div_add_mod (c1 - A1) M
  have e2 := Nat.div_add_mod (c2 - A2) M
  have hq : M * ((c1 - A1) / M) ≤ M * ((c2 - A2) / M) :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right hd)
  have m1 := Nat.mod_le (c1 - A1) M
  have m2 := Nat.mod_le (c2 - A2) M
  generalize M * ((c1 - A1) / M) = X1 at *
  generalize M * ((c2 - A2) / M) = X2 at *
  generalize (c1 - A1) % M = R1 at *
  generalize (c2 - A2) % M = R2 at *
  omega

theorem posR_inj (r c1 c2 : Nat) (h1 : candF f c1 < q) (h2 : candF f c2 < q)
    (h : posR f r c1 = posR f r c2) : c1 = c2 := by
  rcases Nat.lt_trichotomy c1 c2 with h12 | h12 | h12
  · have := posR_lt f r c1 c2 h12 h1; omega
  · exact h12
  · have := posR_lt f r c2 c1 h12 h2; omega

/-- Bit `r` of the displacement. -/
def bitR (r c : Nat) : Nat := dsp f c / 2 ^ r % 2

theorem bitR_01 (r c : Nat) : bitR f r c = 0 ∨ bitR f r c = 1 := by unfold bitR; omega

theorem posR_succ (r c : Nat) : posR f r c = posR f (r + 1) c + 2 ^ r * bitR f r c := by
  unfold posR bitR
  have hm := Nat.mod_mul (x := dsp f c) (a := 2 ^ r) (b := 2)
  rw [← Nat.pow_succ] at hm
  have h1 := Nat.mod_le (dsp f c) (2 ^ (r + 1))
  have h2 := dsp_le f c
  generalize 2 ^ r * (dsp f c / 2 ^ r % 2) = X at *
  generalize dsp f c % 2 ^ (r + 1) = M1 at *
  generalize dsp f c % 2 ^ r = M0 at *
  omega

theorem posR_zero (c : Nat) : posR f 0 c = c := by
  unfold posR; rw [Nat.pow_zero, Nat.mod_one, Nat.sub_zero]

theorem posR_ten (c : Nat) (hc : c < 1024) : posR f 10 c = accF f c := by
  unfold posR dsp
  have := accF_le f c
  rw [Nat.mod_eq_of_lt (show c - accF f c < 2 ^ 10 by omega)]
  omega

/-- The contents of the 560 slots after round `r`: the slot word of each accepted candidate at
its position, zeros elsewhere. -/
def CompInv (r : Nat) (W : Nat → UInt64) : Prop :=
  ∀ p < 560, (∀ c < 560, candF f c < q → posR f r c = p → W p = slotW f c) ∧
    ((∀ c < 560, candF f c < q → posR f r c ≠ p) → W p = 0)

theorem compInv_zero (W : Nat → UInt64) (h : ∀ p < 560, W p = slotW f p) : CompInv f 0 W := by
  intro p hp
  refine ⟨fun c hc hq hpc => ?_, fun hn => ?_⟩
  · rw [posR_zero] at hpc; subst hpc; exact h c hc
  · rw [h p hp]
    unfold slotW
    rw [ite_eq_right_iff.mpr (fun hq => absurd (posR_zero f p) (hn p hp hq))]

theorem slotW_acc (c : Nat) (hq : candF f c < q) (hc : c < 560) :
    slotW f c = word (dsp f c) (candF f c) ∧ dsp f c < 1024 ∧ candF f c < 4096 := by
  refine ⟨by unfold slotW; rw [ite_eq_left_iff.mpr (fun h => absurd hq h)], ?_, ?_⟩
  · have := dsp_le f c; omega
  · unfold q at hq; omega

theorem gW_slot (r c : Nat) (hr : r < 10) (hq : candF f c < q) (hc : c < 560) :
    gW r.toUInt64 (slotW f c) = if bitR f r c = 1 then slotW f c else 0 := by
  obtain ⟨h1, h2, h3⟩ := slotW_acc f c hq hc
  rw [h1, gW_word r _ _ hr h2 h3]; rfl

theorem hW_slot (r c : Nat) (hr : r < 10) (hq : candF f c < q) (hc : c < 560) :
    hW r.toUInt64 (slotW f c) = if bitR f r c = 1 then 0 else slotW f c := by
  obtain ⟨h1, h2, h3⟩ := slotW_acc f c hq hc
  rw [h1, hW_word r _ _ hr h2 h3]; rfl

/-- Classify a slot: it holds the word of an accepted candidate at that position, or 0. -/
theorem classify (r : Nat) (W : Nat → UInt64) (hinv : CompInv f r W) (p : Nat) (hp : p < 560) :
    (∃ c < 560, candF f c < q ∧ posR f r c = p ∧ W p = slotW f c) ∨ W p = 0 := by
  by_cases h : ∃ c < 560, candF f c < q ∧ posR f r c = p
  · obtain ⟨c, hc, hq, hpc⟩ := h
    exact Or.inl ⟨c, hc, hq, hpc, (hinv p hp).1 c hc hq hpc⟩
  · exact Or.inr ((hinv p hp).2 (fun c hc hq hpc => h ⟨c, hc, hq, hpc⟩))

/-- One round of the compaction. -/
theorem comp_step (r : Nat) (hr : r < 10) (W W' : Nat → UInt64) (hinv : CompInv f r W)
    (hW' : ∀ p < 560, W' p = (if p + 2 ^ r < 560 then gW r.toUInt64 (W (p + 2 ^ r)) else 0) |||
      hW r.toUInt64 (W p)) :
    CompInv f (r + 1) W' := by
  -- what the two halves contribute
  have hH : ∀ p < 560, (∀ c < 560, candF f c < q → posR f (r + 1) c = p → bitR f r c = 1) →
      hW r.toUInt64 (W p) = 0 := by
    intro p hp hno
    rcases classify f r W hinv p hp with ⟨c, hc, hq, hpc, hw⟩ | hw
    · rw [hw, hW_slot f r c hr hq hc]
      rcases bitR_01 f r c with hb | hb
      · have := posR_succ f r c; rw [hb] at this
        have := hno c hc hq (by omega); omega
      · rw [if_pos' hb]
    · rw [hw, hW_zero]
  have hG : ∀ p < 560, (∀ c < 560, candF f c < q → posR f (r + 1) c = p → bitR f r c = 0) →
      (if p + 2 ^ r < 560 then gW r.toUInt64 (W (p + 2 ^ r)) else 0) = 0 := by
    intro p hp hno
    split
    · rename_i hlt
      rcases classify f r W hinv (p + 2 ^ r) hlt with ⟨c, hc, hq, hpc, hw⟩ | hw
      · rw [hw, gW_slot f r c hr hq hc]
        rcases bitR_01 f r c with hb | hb
        · rw [if_neg' (by omega)]
        · have := posR_succ f r c; rw [hb] at this
          have := hno c hc hq (by omega); omega
      · rw [hw, gW_zero]
    · rfl
  intro p hp
  refine ⟨fun c hc hq hpc => ?_, fun hn => ?_⟩
  · have hs := posR_succ f r c
    rw [hW' p hp]
    rcases bitR_01 f r c with hb | hb
    · -- c stays at p
      rw [hb, Nat.mul_zero, Nat.add_zero, hpc] at hs
      rw [hG p hp (fun c' hc' hq' hpc' => by
        have := posR_inj f (r + 1) c' c hq' hq (by rw [hpc', hpc]); subst this; exact hb)]
      rw [(hinv p hp).1 c hc hq hs, hW_slot f r c hr hq hc, if_neg' (by omega), UInt64.zero_or]
    · -- c moves from p + 2^r
      rw [hb, Nat.mul_one, hpc] at hs
      have hlt : p + 2 ^ r < 560 := by have := posR_le f r c; omega
      rw [hH p hp (fun c' hc' hq' hpc' => by
        have := posR_inj f (r + 1) c' c hq' hq (by rw [hpc', hpc]); subst this; exact hb)]
      rw [if_pos' hlt, (hinv (p + 2 ^ r) hlt).1 c hc hq hs, gW_slot f r c hr hq hc, if_pos' hb,
        UInt64.or_zero]
  · rw [hW' p hp, hH p hp (fun c hc hq hpc => absurd hpc (hn c hc hq)),
      hG p hp (fun c hc hq hpc => absurd hpc (hn c hc hq)), UInt64.zero_or]

/-- After the ten rounds, slot `p` holds the word of the accepted candidate of rank `p`. -/
theorem compInv_ten (W : Nat → UInt64) (h : CompInv f 10 W) (p : Nat) (hp : p < 560) :
    (∀ c < 560, candF f c < q → accF f c = p → W p = slotW f c) ∧
    ((∀ c < 560, candF f c < q → accF f c ≠ p) → W p = 0) := by
  refine ⟨fun c hc hq hpc => (h p hp).1 c hc hq (by rw [posR_ten f c (by omega)]; exact hpc),
    fun hn => (h p hp).2 (fun c hc hq => by rw [posR_ten f c (by omega)]; exact hn c hc hq)⟩

end KemImpl.Correct.GenMat

-- ===== GDefs =====
/-!
# `genMatrixS` in stages
-/

namespace KemImpl.Correct.GenMat
open CT
open KemImpl.MLKEM (cst qE xofAbsorbS xofBlockS keccakTablesS copyS Loc genMatrixS sampleFuel
  sampleBlocks)

def cand1E (pfx : String) : Exp := v (pfx ++ "b0") ||| ((v (pfx ++ "b1") &&& 15) <<< 8)
def cand2E (pfx : String) : Exp := (v (pfx ++ "b1") >>> 4) ||| (v (pfx ++ "b2") <<< 4)

def slotS (pfx : String) (ci d : Exp) : Stmt := block [
  (pfx ++ "e") ::= d,
  (pfx ++ "a") ::= ltBit (v (pfx ++ "e")) qE,
  st (pfx ++ "W") ci (((0 : Exp) - v (pfx ++ "a")) &&&
    (((1 : Exp) <<< 31) ||| ((ci - v (pfx ++ "c")) <<< 16) ||| v (pfx ++ "e"))),
  (pfx ++ "c") ::= v (pfx ++ "c") + v (pfx ++ "a")]

def groupS (pfx : String) : Stmt := block [
  ld (pfx ++ "b0") (pfx ++ "C") (v (pfx ++ "t") * 3),
  ld (pfx ++ "b1") (pfx ++ "C") (v (pfx ++ "t") * 3 + 1),
  ld (pfx ++ "b2") (pfx ++ "C") (v (pfx ++ "t") * 3 + 2),
  slotS pfx (v (pfx ++ "k") * 112 + v (pfx ++ "t") * 2) (cand1E pfx),
  slotS pfx (v (pfx ++ "k") * 112 + v (pfx ++ "t") * 2 + 1) (cand2E pfx)]

def blkS (pfx : String) : Stmt := block [
  xofBlockS (pfx ++ "h") (pfx ++ "S") (pfx ++ "C"),
  forR (pfx ++ "t") 0 56 (groupS pfx)]

def slotsS (pfx : String) : Stmt := forR (pfx ++ "k") 0 (cst 5) (blkS pfx)

def shE (pfx : String) : Exp := (1 : Exp) <<< v (pfx ++ "r")
def staysE (pfx : String) (z : Exp) : Exp :=
  (z >>> 31) &&& ((z >>> (v (pfx ++ "r") + 16)) ^^^ 1) &&& 1
def movesE (pfx : String) (z : Exp) : Exp := (z >>> 31) &&& (z >>> (v (pfx ++ "r") + 16)) &&& 1

def comp1S (pfx : String) : Stmt := block [
  ld (pfx ++ "x") (pfx ++ "W") (v (pfx ++ "s")),
  ld (pfx ++ "y") (pfx ++ "W") (v (pfx ++ "s") + shE pfx),
  st (pfx ++ "W") (v (pfx ++ "s"))
    ((v (pfx ++ "y") &&& ((0 : Exp) - movesE pfx (v (pfx ++ "y")))) |||
      (v (pfx ++ "x") &&& ((0 : Exp) - staysE pfx (v (pfx ++ "x")))))]

def comp2S (pfx : String) : Stmt := block [
  ld (pfx ++ "x") (pfx ++ "W") (v (pfx ++ "s")),
  st (pfx ++ "W") (v (pfx ++ "s")) (v (pfx ++ "x") &&& ((0 : Exp) - staysE pfx (v (pfx ++ "x"))))]

def roundS (pfx : String) : Stmt := block [
  forR (pfx ++ "s") 0 (cst 560 - shE pfx) (comp1S pfx),
  forR (pfx ++ "s") (cst 560 - shE pfx) (cst 560) (comp2S pfx)]

def compS (pfx : String) : Stmt := forR (pfx ++ "r") 0 (cst 10) (roundS pfx)

def copyBody (pfx : String) (A : Arr) : Stmt :=
  block [ld (pfx ++ "x") (pfx ++ "W") (v (pfx ++ "s")),
    st A (v (pfx ++ "o") + v (pfx ++ "s")) (v (pfx ++ "x") &&& 0xFFF)]

def copyOutS (pfx : String) (A : Arr) : Stmt := forR (pfx ++ "s") 0 (cst 256) (copyBody pfx A)

def keepS (pfx : String) (A : Arr) (d : Var) : Stmt :=
  ifNZ (ltBit (v d) qE &&& ltBit (v (pfx ++ "n")) 256)
    (block [st A (v (pfx ++ "o") + v (pfx ++ "n")) (v d), (pfx ++ "n") ::= v (pfx ++ "n") + 1]) .skip

def rgroupS (pfx : String) (A : Arr) : Stmt := block [
  ld (pfx ++ "b0") (pfx ++ "C") (v (pfx ++ "t") * 3),
  ld (pfx ++ "b1") (pfx ++ "C") (v (pfx ++ "t") * 3 + 1),
  ld (pfx ++ "b2") (pfx ++ "C") (v (pfx ++ "t") * 3 + 2),
  .declassify (pfx ++ "d1") (cand1E pfx),
  .declassify (pfx ++ "d2") (cand2E pfx),
  keepS pfx A (pfx ++ "d1"),
  keepS pfx A (pfx ++ "d2")]

def rbodyS (pfx : String) (A : Arr) : Stmt := block [
  xofBlockS (pfx ++ "h") (pfx ++ "S") (pfx ++ "C"),
  forR (pfx ++ "t") 0 56 (rgroupS pfx A)]

def whlS (pfx : String) (A : Arr) : Stmt :=
  .whl (ltBit (v (pfx ++ "n")) 256) sampleFuel (rbodyS pfx A)

def rareS (pfx : String) (A : Arr) : Stmt :=
  ifNZ (v (pfx ++ "f")) (block [.declassify (pfx ++ "n") (v (pfx ++ "c")), whlS pfx A]) .skip

def entryS (pfx : String) (k : Nat) (A : Arr) : Stmt := block [
  st (pfx ++ "B") 32 (v (pfx ++ "j")),
  st (pfx ++ "B") 33 (v (pfx ++ "i")),
  xofAbsorbS (pfx ++ "h") (pfx ++ "S") (pfx ++ "B") 0 34,
  (pfx ++ "o") ::= ((v (pfx ++ "i") * cst k) + v (pfx ++ "j")) <<< 8,
  (pfx ++ "c") ::= 0,
  slotsS pfx,
  compS pfx,
  copyOutS pfx A,
  .declassify (pfx ++ "f") (ltBit (v (pfx ++ "c")) 256),
  rareS pfx A]

theorem genMatrixS_eq (pfx : String) (k : Nat) (rho : Loc) (A : Arr) :
    genMatrixS pfx k rho A = block [
      keccakTablesS (pfx ++ "h" ++ "f"),
      copyS (pfx ++ "p") ⟨pfx ++ "B", 0⟩ rho 32,
      forR (pfx ++ "i") 0 (cst k) (forR (pfx ++ "j") 0 (cst k) (entryS pfx k A))] := rfl

end KemImpl.Correct.GenMat

-- ===== GSlot =====
set_option linter.unusedSimpArgs false

namespace KemImpl.Correct.GenMat
open CT KemSpec.MLKEM
open KemImpl.MLKEM (cst qE xofBlockS)

macro "ix" : tactic => `(tactic| (simp [UInt64.toNat_add, UInt64.toNat_mul] <;> omega))
macro "nm" : tactic => `(tactic| (simp only [ne_eq, String.append_assoc, String.append_right_inj]; decide))

theorem candF_lt (f : Nat → UInt8) (c : Nat) : candF f c < 4096 := by
  unfold candF
  have := UInt8.toNat_lt (f (3 * (c / 2)))
  have := UInt8.toNat_lt (f (3 * (c / 2) + 1))
  have := UInt8.toNat_lt (f (3 * (c / 2) + 2))
  split <;> omega

theorem eval_cand1 (τ : State) (pfx : String) (x y : UInt8) (h0 : τ.get (pfx ++ "b0") = x.toUInt64)
    (h1 : τ.get (pfx ++ "b1") = y.toUInt64) :
    eval τ (cand1E pfx) = (x.toNat + 256 * (y.toNat % 16)).toUInt64 := by
  have hx := UInt8.toNat_lt x
  have hy := UInt8.toNat_lt y
  unfold cand1E
  simp only [Exp.or_def, Exp.and_def, Exp.shl_def, Exp.ofNat_def, v_def, eval, BinOp.apply, h0, h1]
  apply UInt64.toNat_inj.mp
  rw [tn _ (by omega), UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_and,
    UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show y.toNat % 2 ^ 4 * 2 ^ 8 < 2 ^ 64 by omega), Nat.or_comm,
    show y.toNat % 2 ^ 4 * 2 ^ 8 = 2 ^ 8 * (y.toNat % 2 ^ 4) by omega,
    ← Nat.two_pow_add_eq_or_of_lt (show x.toNat < 2 ^ 8 by omega)]
  omega

theorem eval_cand2 (τ : State) (pfx : String) (y z : UInt8) (h1 : τ.get (pfx ++ "b1") = y.toUInt64)
    (h2 : τ.get (pfx ++ "b2") = z.toUInt64) :
    eval τ (cand2E pfx) = (y.toNat / 16 + 16 * z.toNat).toUInt64 := by
  have hy := UInt8.toNat_lt y
  have hz := UInt8.toNat_lt z
  unfold cand2E
  simp only [Exp.or_def, Exp.shr_def, Exp.shl_def, Exp.ofNat_def, v_def, eval, BinOp.apply, h1, h2]
  apply UInt64.toNat_inj.mp
  rw [tn _ (by omega), UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
    UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, show (4 : UInt64).toNat % 64 = 4 from rfl,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show z.toNat * 2 ^ 4 < 2 ^ 64 by omega), Nat.or_comm,
    show z.toNat * 2 ^ 4 = 2 ^ 4 * z.toNat by omega,
    ← Nat.two_pow_add_eq_or_of_lt (show y.toNat / 2 ^ 4 < 2 ^ 4 by omega)]
  omega

theorem eval_ltq (τ : State) (e : Exp) (n : Nat) (he : eval τ e = n.toUInt64) (hn : n < 4096) :
    eval τ (ltBit e qE) = if n < q then 1 else 0 := by
  rw [KemImpl.Correct.Sponge.eval_ltBit _ _ _ (by rw [he, tn n (by omega)]; omega)
    (show (eval τ qE).toNat < 2 ^ 63 from (by decide : (3329 : UInt64).toNat < 2 ^ 63)),
    he, tn n (by omega)]
  rfl

theorem sub_toUInt64 (a b : Nat) (hab : b ≤ a) (ha : a < 2 ^ 64) :
    a.toUInt64 - b.toUInt64 = (a - b).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, tn a ha, tn b (by omega)]; exact hab),
    tn a ha, tn b (by omega), tn _ (by omega)]

theorem add_toUInt64 (a b : Nat) (h : a + b < 2 ^ 64) : a.toUInt64 + b.toUInt64 = (a + b).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, tn a (by omega), tn b (by omega), tn _ h, Nat.mod_eq_of_lt h]

/-- One slot: candidate `c`'s word goes to `W[c]`, the count of accepted candidates grows. -/
theorem run_slot (pfx : String) (f : Nat → UInt8) (ci d : Exp) (τ : State) (c : Nat) (hc : c < 560)
    (hci : eval τ ci = c.toUInt64) (hd : eval τ d = (candF f c).toUInt64)
    (hcn : τ.get (pfx ++ "c") = (accF f c).toUInt64)
    (hciv : ∀ y ∈ ci.vars, y ≠ pfx ++ "e" ∧ y ≠ pfx ++ "a") :
    (run (slotS pfx ci d) τ).get (pfx ++ "c") = (accF f (c + 1)).toUInt64 ∧
    (∀ p, (run (slotS pfx ci d) τ).cell (pfx ++ "W") p =
      if p = c then slotW f c else τ.cell (pfx ++ "W") p) ∧
    (∀ a, a ≠ pfx ++ "W" → (run (slotS pfx ci d) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "e" → y ≠ pfx ++ "a" → y ≠ pfx ++ "c" →
      (run (slotS pfx ci d) τ).get y = τ.get y) := by
  have hlt := candF_lt f c
  have hea : pfx ++ "e" ≠ pfx ++ "a" := by nm
  have hec : pfx ++ "e" ≠ pfx ++ "c" := by nm
  have hac : pfx ++ "a" ≠ pfx ++ "c" := by nm
  have hacc := accF_le f c
  generalize hτ1 : τ.set (pfx ++ "e") (eval τ d) = τ1
  generalize hτ2 : τ1.set (pfx ++ "a") (eval τ1 (ltBit (v (pfx ++ "e")) qE)) = τ2
  generalize hX : (((0 : Exp) - v (pfx ++ "a")) &&&
    (((1 : Exp) <<< 31) ||| ((ci - v (pfx ++ "c")) <<< 16) ||| v (pfx ++ "e"))) = X
  generalize hτ3 : τ2.store (pfx ++ "W") (eval τ2 ci) (eval τ2 X) = τ3
  have hrun : run (slotS pfx ci d) τ =
      τ3.set (pfx ++ "c") (eval τ3 (v (pfx ++ "c") + v (pfx ++ "a"))) := by
    rw [← hτ3, ← hτ2, ← hτ1, ← hX]; rfl
  rw [hrun]
  -- values
  have g1e : τ1.get (pfx ++ "e") = (candF f c).toUInt64 := by rw [← hτ1, State.get_set_self, hd]
  have g1 : ∀ y, y ≠ pfx ++ "e" → τ1.get y = τ.get y := fun y hy => by
    rw [← hτ1, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have g2a : τ2.get (pfx ++ "a") = if candF f c < q then 1 else 0 := by
    rw [← hτ2, State.get_set_self, eval_ltq τ1 _ (candF f c) (by simp only [v_def, eval]; exact g1e) hlt]
  have g2 : ∀ y, y ≠ pfx ++ "a" → τ2.get y = τ1.get y := fun y hy => by
    rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have hci2 : eval τ2 ci = c.toUInt64 := by
    rw [← hci]
    exact eval_congr _ _ _ (fun y hy => by rw [g2 y (hciv y hy).2, g1 y (hciv y hy).1])
  have hval : eval τ2 X = slotW f c := by
    rw [← hX]
    simp only [Exp.and_def, Exp.or_def, Exp.shl_def, Exp.sub_def, Exp.ofNat_def, v_def, eval,
      BinOp.apply]
    rw [g2a, hci2, g2 _ (Ne.symm hac), g1 _ (Ne.symm hec), hcn, g2 _ hea, g1e,
      sub_toUInt64 c (accF f c) hacc (by omega)]
    rw [or_word (c - accF f c) (candF f c) (by omega) (by omega) _ _
      (tn _ (by omega)) (tn _ (by omega))]
    unfold slotW dsp
    split
    · exact max_and _
    · simp
  have g3 : ∀ y, τ3.get y = τ2.get y := fun y => by rw [← hτ3]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [State.get_set_self]
    simp only [v_def, eval, BinOp.apply]
    rw [g3, g3, g2 _ (Ne.symm hac), g1 _ (Ne.symm hec), hcn, g2a, accF_succ]
    split
    · rw [show (1 : UInt64) = (1 : Nat).toUInt64 from rfl]; exact add_toUInt64 _ _ (by omega)
    · simp
  · intro p
    rw [State.cell_set, ← hτ3, State.cell_store_self, hci2, hval, tn c (by omega)]
    rw [show τ2.cell (pfx ++ "W") p = τ.cell (pfx ++ "W") p by rw [← hτ2, ← hτ1]; rfl]
  · intro a ha
    rw [State.arr_set, ← hτ3, State.arr_store, if_neg' (Ne.symm ha)]
    rw [← hτ2, ← hτ1]; rfl
  · intro y h1 h2 h3
    rw [State.get_set_ne _ _ _ _ (Ne.symm h3), g3, g2 _ h2, g1 _ h1]

theorem toNat_add' (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem get_ctr (τ : State) (x : Var) (m : Nat) : (τ.set x (0 + m.toUInt64)).get x = m.toUInt64 := by
  rw [State.get_set_self, UInt64.zero_add]

/-- One three-byte group of the slot phase: candidates `112 blk + 2t` and `112 blk + 2t + 1`. -/
theorem run_group (pfx : String) (f : Nat → UInt8) (τ : State) (blk t : Nat) (hblk : blk < 5) (ht : t < 56)
    (hkv : τ.get (pfx ++ "k") = blk.toUInt64) (htv : τ.get (pfx ++ "t") = t.toUInt64)
    (hC : ∀ i < 168, τ.cell (pfx ++ "C") i = (f (168 * blk + i)).toUInt64)
    (hcn : τ.get (pfx ++ "c") = (accF f (112 * blk + 2 * t)).toUInt64) :
    (run (groupS pfx) τ).get (pfx ++ "c") = (accF f (112 * blk + 2 * t + 2)).toUInt64 ∧
    (∀ p, (run (groupS pfx) τ).cell (pfx ++ "W") p =
      if p = 112 * blk + 2 * t then slotW f p
      else if p = 112 * blk + 2 * t + 1 then slotW f p else τ.cell (pfx ++ "W") p) ∧
    (∀ a, a ≠ pfx ++ "W" → (run (groupS pfx) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "b0" → y ≠ pfx ++ "b1" → y ≠ pfx ++ "b2" → y ≠ pfx ++ "e" → y ≠ pfx ++ "a" →
      y ≠ pfx ++ "c" → (run (groupS pfx) τ).get y = τ.get y) := by
  -- the three loads
  generalize hτ1 : τ.set (pfx ++ "b0") (τ.load (pfx ++ "C") (eval τ (v (pfx ++ "t") * 3))) = τ1
  generalize hτ2 : τ1.set (pfx ++ "b1") (τ1.load (pfx ++ "C") (eval τ1 (v (pfx ++ "t") * 3 + 1))) = τ2
  generalize hτ3 : τ2.set (pfx ++ "b2") (τ2.load (pfx ++ "C") (eval τ2 (v (pfx ++ "t") * 3 + 2))) = τ3
  have hrun : run (groupS pfx) τ =
      run (slotS pfx (v (pfx ++ "k") * 112 + v (pfx ++ "t") * 2 + 1) (cand2E pfx))
        (run (slotS pfx (v (pfx ++ "k") * 112 + v (pfx ++ "t") * 2) (cand1E pfx)) τ3) := by
    rw [← hτ3, ← hτ2, ← hτ1]; rfl
  rw [hrun]
  have n01 : pfx ++ "b0" ≠ pfx ++ "b1" := by nm
  have n02 : pfx ++ "b0" ≠ pfx ++ "b2" := by nm
  have n12 : pfx ++ "b1" ≠ pfx ++ "b2" := by nm
  have nt0 : pfx ++ "t" ≠ pfx ++ "b0" := by nm
  have nt1 : pfx ++ "t" ≠ pfx ++ "b1" := by nm
  have g1 : ∀ y, y ≠ pfx ++ "b0" → τ1.get y = τ.get y := fun y hy => by
    rw [← hτ1, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have g2 : ∀ y, y ≠ pfx ++ "b1" → τ2.get y = τ1.get y := fun y hy => by
    rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have g3 : ∀ y, y ≠ pfx ++ "b2" → τ3.get y = τ2.get y := fun y hy => by
    rw [← hτ3, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have c3 : ∀ a j, τ3.cell a j = τ.cell a j := fun a j => by rw [← hτ3, ← hτ2, ← hτ1]; rfl
  have a3 : ∀ a, τ3.arr a = τ.arr a := fun a => by rw [← hτ3, ← hτ2, ← hτ1]; rfl
  have ht1 : τ1.get (pfx ++ "t") = t.toUInt64 := by rw [g1 _ nt0, htv]
  have ht2 : τ2.get (pfx ++ "t") = t.toUInt64 := by rw [g2 _ nt1, ht1]
  have i0 : (eval τ (v (pfx ++ "t") * 3)).toNat = 3 * t := by
    simp only [v_def, Exp.mul_def, eval, BinOp.apply, htv]; ix
  have i1 : (eval τ1 (v (pfx ++ "t") * 3 + 1)).toNat = 3 * t + 1 := by
    simp only [v_def, Exp.add_def, Exp.mul_def, eval, BinOp.apply, ht1]; ix
  have i2 : (eval τ2 (v (pfx ++ "t") * 3 + 2)).toNat = 3 * t + 2 := by
    simp only [v_def, Exp.add_def, Exp.mul_def, eval, BinOp.apply, ht2]; ix
  have hb0 : τ3.get (pfx ++ "b0") = (f (168 * blk + 3 * t)).toUInt64 := by
    rw [g3 _ n02, g2 _ n01, ← hτ1, State.get_set_self, State.load_eq_cell, i0, hC _ (by omega)]
  have hb1 : τ3.get (pfx ++ "b1") = (f (168 * blk + 3 * t + 1)).toUInt64 := by
    rw [g3 _ n12, ← hτ2, State.get_set_self, State.load_eq_cell, i1,
      show τ1.cell (pfx ++ "C") (3 * t + 1) = τ.cell (pfx ++ "C") (3 * t + 1) by rw [← hτ1]; rfl,
      hC _ (by omega), Nat.add_assoc]
  have hb2 : τ3.get (pfx ++ "b2") = (f (168 * blk + 3 * t + 2)).toUInt64 := by
    rw [← hτ3, State.get_set_self, State.load_eq_cell, i2,
      show τ2.cell (pfx ++ "C") (3 * t + 2) = τ.cell (pfx ++ "C") (3 * t + 2) by rw [← hτ2, ← hτ1]; rfl,
      hC _ (by omega), Nat.add_assoc]
  have nb : ∀ y, y = pfx ++ "b0" ∨ y = pfx ++ "b1" ∨ y = pfx ++ "b2" → τ3.get y = τ.get y → True :=
    fun _ _ _ => trivial
  have g3' : ∀ y, y ≠ pfx ++ "b0" → y ≠ pfx ++ "b1" → y ≠ pfx ++ "b2" → τ3.get y = τ.get y :=
    fun y h0 h1 h2 => by rw [g3 _ h2, g2 _ h1, g1 _ h0]
  have hk3 : τ3.get (pfx ++ "k") = blk.toUInt64 := by rw [g3' _ (by nm) (by nm) (by nm), hkv]
  have ht3 : τ3.get (pfx ++ "t") = t.toUInt64 := by rw [g3' _ (by nm) (by nm) (by nm), htv]
  have hc3 : τ3.get (pfx ++ "c") = (accF f (112 * blk + 2 * t)).toUInt64 := by
    rw [g3' _ (by nm) (by nm) (by nm), hcn]
  -- the first slot
  have hg : 3 * (56 * blk + t) = 168 * blk + 3 * t := by omega
  have hce := cand_even f (56 * blk + t)
  have hco := cand_odd f (56 * blk + t)
  rw [hg, show 2 * (56 * blk + t) = 112 * blk + 2 * t by omega] at hce
  rw [hg, show 2 * (56 * blk + t) + 1 = 112 * blk + 2 * t + 1 by omega] at hco
  obtain ⟨s1c, s1W, s1a, s1v⟩ := run_slot pfx f (v (pfx ++ "k") * 112 + v (pfx ++ "t") * 2) (cand1E pfx)
    τ3 (112 * blk + 2 * t) (by omega)
    (by apply UInt64.toNat_inj.mp
        simp only [v_def, Exp.add_def, Exp.mul_def, eval, BinOp.apply, hk3, ht3]; ix)
    (by rw [eval_cand1 τ3 pfx _ _ hb0 hb1, hce])
    hc3
    (by intro y hy
        simp only [v_def, Exp.add_def, Exp.mul_def, Exp.ofNat_def, Exp.vars, List.mem_append,
          List.mem_singleton, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact ⟨by nm, by nm⟩)
  generalize run (slotS pfx (v (pfx ++ "k") * 112 + v (pfx ++ "t") * 2) (cand1E pfx)) τ3 = τ4
    at s1c s1W s1a s1v ⊢
  have g4 : ∀ y, y ≠ pfx ++ "e" → y ≠ pfx ++ "a" → y ≠ pfx ++ "c" → τ4.get y = τ3.get y := s1v
  have hk4 : τ4.get (pfx ++ "k") = blk.toUInt64 := by rw [g4 (pfx ++ "k") (by nm) (by nm) (by nm), hk3]
  have ht4 : τ4.get (pfx ++ "t") = t.toUInt64 := by rw [g4 (pfx ++ "t") (by nm) (by nm) (by nm), ht3]
  obtain ⟨s2c, s2W, s2a, s2v⟩ := run_slot pfx f (v (pfx ++ "k") * 112 + v (pfx ++ "t") * 2 + 1)
    (cand2E pfx) τ4 (112 * blk + 2 * t + 1) (by omega)
    (by apply UInt64.toNat_inj.mp
        simp only [v_def, Exp.add_def, Exp.mul_def, eval, BinOp.apply, hk4, ht4]; ix)
    (by rw [eval_cand2 τ4 pfx _ _ (by rw [g4 _ (by nm) (by nm) (by nm), hb1])
          (by rw [g4 _ (by nm) (by nm) (by nm), hb2]), hco])
    s1c
    (by intro y hy
        simp only [v_def, Exp.add_def, Exp.mul_def, Exp.ofNat_def, Exp.vars, List.mem_append,
          List.mem_singleton, List.not_mem_nil, or_false] at hy
        rcases hy with (rfl | rfl) <;> exact ⟨by nm, by nm⟩)
  refine ⟨s2c, fun p => ?_, fun a ha => ?_, fun y h0 h1 h2 he ha hc => ?_⟩
  · rw [s2W, s1W, show τ3.cell (pfx ++ "W") p = τ.cell (pfx ++ "W") p from c3 _ _]
    by_cases hp1 : p = 112 * blk + 2 * t
    · subst hp1; rw [if_neg' (by omega), if_pos' rfl, if_pos' rfl]
    · by_cases hp2 : p = 112 * blk + 2 * t + 1
      · subst hp2; rw [if_pos' rfl, if_neg' hp1, if_pos' rfl]
      · rw [if_neg' hp2, if_neg' hp1, if_neg' hp1, if_neg' hp2]
  · rw [s2a a ha, s1a a ha, a3]
  · rw [s2v y he ha hc, s1v y he ha hc, g3' y h0 h1 h2]

open KemImpl.Correct.Keccak (lanesOf)
open KemImpl.Correct.Sponge (iterF byteAt keccakF_iterF)
open KemImpl.Correct.Xof (xofPre)
open KemImpl.MLKEM (xofVars)
open KemSpec.Keccak (keccakF roundConstant absorb)

theorem ne_of_not_mem {y x : String} {l : List String} (hy : y ∉ l) (hx : x ∈ l) : y ≠ x :=
  fun h => hy (h ▸ hx)

/-- The round-constant table is in place. -/
def KTab (pfx : String) (τ : State) : Prop :=
  ∀ r < 24, τ.cell (pfx ++ "h" ++ "f" ++ "K") r = roundConstant r

def slotVars (pfx : String) : List Var :=
  ["k", "t", "b0", "b1", "b2", "e", "a", "c"].map (pfx ++ ·) ++ xofVars (pfx ++ "h")

theorem strm_block (X : KemSpec.Keccak.Lanes) (blk i : Nat) (hi : i < 168) :
    byteAt (keccakF (iterF blk X)) i = strm (keccakF X) (168 * blk + i) := by
  unfold strm
  rw [keccakF_iterF, show (168 * blk + i) / 168 = blk by omega,
    show (168 * blk + i) % 168 = i by omega]
  rfl

/-- One squeezed block and its 56 groups. -/
theorem run_blk (pfx : String) (X : KemSpec.Keccak.Lanes) (τ : State) (blk : Nat) (hblk : blk < 5)
    (hS : lanesOf τ (pfx ++ "S") = iterF blk X) (hK : KTab pfx τ)
    (hkv : τ.get (pfx ++ "k") = blk.toUInt64)
    (hcn : τ.get (pfx ++ "c") = (accF (strm (keccakF X)) (112 * blk)).toUInt64)
    (hW : ∀ c < 112 * blk, τ.cell (pfx ++ "W") c = slotW (strm (keccakF X)) c) :
    lanesOf (run (blkS pfx) τ) (pfx ++ "S") = iterF (blk + 1) X ∧ KTab pfx (run (blkS pfx) τ) ∧
    (run (blkS pfx) τ).get (pfx ++ "c") = (accF (strm (keccakF X)) (112 * (blk + 1))).toUInt64 ∧
    (∀ c < 112 * (blk + 1), (run (blkS pfx) τ).cell (pfx ++ "W") c = slotW (strm (keccakF X)) c) ∧
    (∀ a, a ≠ pfx ++ "S" → a ≠ pfx ++ "C" → a ≠ pfx ++ "W" → a ≠ pfx ++ "h" ++ "f" ++ "C" →
      a ≠ pfx ++ "h" ++ "f" ++ "B" → (run (blkS pfx) τ).arr a = τ.arr a) ∧
    (∀ y, y ∉ slotVars pfx → (run (blkS pfx) τ).get y = τ.get y) := by
  have hn := KemImpl.Correct.Xof.genMatrix_xofNames pfx
  obtain ⟨x1, x2, -, -, x5, x6⟩ := KemImpl.Correct.Xof.run_xofBlockS (pfx ++ "h") (pfx ++ "S")
    (pfx ++ "C") hn τ hK
  have hrun : run (blkS pfx) τ = run (forR (pfx ++ "t") 0 56 (groupS pfx))
      (run (xofBlockS (pfx ++ "h") (pfx ++ "S") (pfx ++ "C")) τ) := by
    rw [show blkS pfx = block [xofBlockS (pfx ++ "h") (pfx ++ "S") (pfx ++ "C"),
      forR (pfx ++ "t") 0 56 (groupS pfx)] from rfl, run_block_cons]
    rfl
  rw [hrun]
  generalize run (xofBlockS (pfx ++ "h") (pfx ++ "S") (pfx ++ "C")) τ = τ1 at x1 x2 x5 x6 ⊢
  rw [hS] at x1 x2
  have hC : ∀ i < 168, τ1.cell (pfx ++ "C") i = (strm (keccakF X) (168 * blk + i)).toUInt64 :=
    fun i hi => by rw [x2 i hi, strm_block X blk i hi]
  have xv : ∀ y, y ∉ xofVars (pfx ++ "h") → τ1.get y = τ.get y := x6
  have hkv1 : τ1.get (pfx ++ "k") = blk.toUInt64 := by
    rw [xv _ (KemImpl.Correct.Xof.not_mem_xofVars_h pfx _ (by decide +kernel)), hkv]
  have hcn1 : τ1.get (pfx ++ "c") = (accF (strm (keccakF X)) (112 * blk)).toUInt64 := by
    rw [xv _ (KemImpl.Correct.Xof.not_mem_xofVars_h pfx _ (by decide +kernel)), hcn]
  have hKC : pfx ++ "h" ++ "f" ++ "K" ≠ pfx ++ "C" := by nm
  have hKS : pfx ++ "h" ++ "f" ++ "K" ≠ pfx ++ "S" := by nm
  have hW1 : ∀ c, τ1.cell (pfx ++ "W") c = τ.cell (pfx ++ "W") c := fun c => by
    unfold State.cell; rw [x5 _ (by nm) (by nm) (by nm) (by nm)]
  have hK1 : KTab pfx τ1 := fun r hr => by
    unfold State.cell; rw [x5 _ hKS hKC (by nm) (by nm)]; exact hK r hr
  -- the loop over groups
  simp only [forR, run_loop]
  rw [show eval τ1 (0 : Exp) = 0 from rfl, show eval τ1 (56 : Exp) = (56 : Nat).toUInt64 from rfl,
    iters_const 56 (by decide)]
  let P : Nat → State → Prop := fun m ρ =>
    ρ.get (pfx ++ "k") = blk.toUInt64 ∧
    ρ.get (pfx ++ "c") = (accF (strm (keccakF X)) (112 * blk + 2 * m)).toUInt64 ∧
    (∀ c < 112 * blk + 2 * m, ρ.cell (pfx ++ "W") c = slotW (strm (keccakF X)) c) ∧
    (∀ a, a ≠ pfx ++ "W" → ρ.arr a = τ1.arr a) ∧
    (∀ y, y ≠ pfx ++ "t" → y ≠ pfx ++ "b0" → y ≠ pfx ++ "b1" → y ≠ pfx ++ "b2" → y ≠ pfx ++ "e" →
      y ≠ pfx ++ "a" → y ≠ pfx ++ "c" → ρ.get y = τ1.get y)
  have := runLoop_inv0 (run (groupS pfx)) (pfx ++ "t") 0 P 56 τ1
    ⟨hkv1, by rw [hcn1, Nat.mul_zero, Nat.add_zero], fun c hc => by rw [hW1]; exact hW c hc, fun _ _ => rfl,
      fun _ _ _ _ _ _ _ _ => rfl⟩ (by
      intro m hm ρ ⟨p1, p2, p3, p4, p5⟩
      have hρC : ∀ i < 168, (ρ.set (pfx ++ "t") (0 + m.toUInt64)).cell (pfx ++ "C") i =
          (strm (keccakF X) (168 * blk + i)).toUInt64 := fun i hi => by
        rw [State.cell_set]; unfold State.cell; rw [p4 _ (by nm)]; exact hC i hi
      obtain ⟨r1, r2, r3, r4⟩ := run_group pfx (strm (keccakF X)) (ρ.set (pfx ++ "t") (0 + m.toUInt64))
        blk m hblk hm (by rw [State.get_set_ne _ _ _ _ (by nm), p1]) (get_ctr _ _ _) hρC
        (by rw [State.get_set_ne _ _ _ _ (by nm), p2])
      refine ⟨by rw [r4 _ (by nm) (by nm) (by nm) (by nm) (by nm) (by nm),
          State.get_set_ne _ _ _ _ (by nm), p1],
        by rw [r1, show 112 * blk + 2 * (m + 1) = 112 * blk + 2 * m + 2 by omega], fun c hc => ?_, fun a ha => by rw [r3 a ha, State.arr_set, p4 a ha],
        fun y h1 h2 h3 h4 h5 h6 h7 => by
          rw [r4 y h2 h3 h4 h5 h6 h7, State.get_set_ne _ _ _ _ (Ne.symm h1), p5 y h1 h2 h3 h4 h5 h6 h7]⟩
      rw [r2, State.cell_set]
      split
      · rename_i h; rw [h]
      · split
        · rename_i h; rw [h]
        · exact p3 c (by omega))
  obtain ⟨q1, q2, q3, q4, q5⟩ := this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lanesOf State.cell; rw [q4 _ (by nm)]
    unfold lanesOf State.cell at x1; rw [x1, keccakF_iterF]
  · intro r hr; unfold State.cell; rw [q4 _ (by nm)]; exact hK1 r hr
  · rw [q2, show 112 * blk + 2 * 56 = 112 * (blk + 1) by omega]
  · intro c hc; exact q3 c (by omega)
  · intro a h1 h2 h3 h4 h5
    rw [q4 a h3, x5 a h1 h2 h4 h5]
  · intro y hy
    have hy' : ∀ x ∈ ["k", "t", "b0", "b1", "b2", "e", "a", "c"], y ≠ pfx ++ x := fun x hx =>
      ne_of_not_mem hy (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    rw [q5 y (hy' "t" (by simp)) (hy' "b0" (by simp)) (hy' "b1" (by simp)) (hy' "b2" (by simp))
      (hy' "e" (by simp)) (hy' "a" (by simp)) (hy' "c" (by simp))]
    exact xv y (fun h => hy (List.mem_append_right _ h))

/-- The slot phase: five blocks, 560 candidates. -/
theorem run_slots (pfx : String) (X : KemSpec.Keccak.Lanes) (τ : State)
    (hS : lanesOf τ (pfx ++ "S") = X) (hK : KTab pfx τ) (hcn : τ.get (pfx ++ "c") = 0) :
    lanesOf (run (slotsS pfx) τ) (pfx ++ "S") = iterF 5 X ∧ KTab pfx (run (slotsS pfx) τ) ∧
    (run (slotsS pfx) τ).get (pfx ++ "c") = (accF (strm (keccakF X)) 560).toUInt64 ∧
    (∀ c < 560, (run (slotsS pfx) τ).cell (pfx ++ "W") c = slotW (strm (keccakF X)) c) ∧
    (∀ a, a ≠ pfx ++ "S" → a ≠ pfx ++ "C" → a ≠ pfx ++ "W" → a ≠ pfx ++ "h" ++ "f" ++ "C" →
      a ≠ pfx ++ "h" ++ "f" ++ "B" → (run (slotsS pfx) τ).arr a = τ.arr a) ∧
    (∀ y, y ∉ slotVars pfx → (run (slotsS pfx) τ).get y = τ.get y) := by
  simp only [slotsS, forR, run_loop]
  rw [show eval τ (0 : Exp) = 0 from rfl, show eval τ (cst 5) = (5 : Nat).toUInt64 from rfl,
    iters_const 5 (by decide)]
  let P : Nat → State → Prop := fun b ρ =>
    lanesOf ρ (pfx ++ "S") = iterF b X ∧ KTab pfx ρ ∧
    ρ.get (pfx ++ "c") = (accF (strm (keccakF X)) (112 * b)).toUInt64 ∧
    (∀ c < 112 * b, ρ.cell (pfx ++ "W") c = slotW (strm (keccakF X)) c) ∧
    (∀ a, a ≠ pfx ++ "S" → a ≠ pfx ++ "C" → a ≠ pfx ++ "W" → a ≠ pfx ++ "h" ++ "f" ++ "C" →
      a ≠ pfx ++ "h" ++ "f" ++ "B" → ρ.arr a = τ.arr a) ∧
    (∀ y, y ∉ slotVars pfx → ρ.get y = τ.get y)
  have hkS : pfx ++ "k" ∈ slotVars pfx := by simp [slotVars]
  have := runLoop_inv0 (run (blkS pfx)) (pfx ++ "k") 0 P 5 τ
    ⟨hS, hK, by rw [hcn]; rfl, fun c hc => absurd hc (by omega), fun _ _ _ _ _ _ => rfl,
      fun _ _ => rfl⟩ (by
      intro b hb ρ ⟨p1, p2, p3, p4, p5, p6⟩
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := run_blk pfx X (ρ.set (pfx ++ "k") (0 + b.toUInt64)) b hb
        p1 p2 (get_ctr _ _ _) (by rw [State.get_set_ne _ _ _ _ (by nm), p3]) p4
      refine ⟨r1, r2, r3, r4, fun a h1 h2 h3 h4 h5 => by rw [r5 a h1 h2 h3 h4 h5, State.arr_set,
        p5 a h1 h2 h3 h4 h5], fun y hy => ?_⟩
      rw [r6 y hy, State.get_set_ne _ _ _ _ (Ne.symm (ne_of_not_mem hy hkS)), p6 y hy])
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := this
  exact ⟨q1, q2, by rw [q3], q4, q5, q6⟩

end KemImpl.Correct.GenMat

-- ===== GComp =====
set_option linter.unusedSimpArgs false

namespace KemImpl.Correct.GenMat
open CT KemSpec.MLKEM
open KemImpl.MLKEM (cst qE)

theorem shl_one (r : Nat) (hr : r < 10) : ((1 : UInt64) <<< r.toUInt64).toNat = 2 ^ r := by
  rw [UInt64.toNat_shiftLeft, tn r (by omega), Nat.mod_eq_of_lt (show r < 64 by omega),
    show (1 : UInt64).toNat = 1 from rfl, Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hr) (by decide))

theorem pow_le_512 (r : Nat) (hr : r < 10) : 1 ≤ 2 ^ r ∧ 2 ^ r ≤ 512 :=
  ⟨Nat.one_le_two_pow, Nat.le_trans (Nat.pow_le_pow_right (by decide) (show r ≤ 9 by omega)) (by decide)⟩

theorem eval_shE (pfx : String) (τ : State) (r : Nat) (hr : r < 10)
    (hrv : τ.get (pfx ++ "r") = r.toUInt64) : (eval τ (shE pfx)).toNat = 2 ^ r := by
  simp only [shE, Exp.shl_def, Exp.ofNat_def, v_def, eval, BinOp.apply, hrv]
  exact shl_one r hr

/-- First half of a round: slot `s` takes the candidate at `s + 2^r` if it moves, else keeps its
own if that stays. -/
theorem run_comp1 (pfx : String) (ρ : State) (r : Nat) (hr : r < 10)
    (hrv : ρ.get (pfx ++ "r") = r.toUInt64) :
    (∀ p < 560 - 2 ^ r, (run (forR (pfx ++ "s") 0 (cst 560 - shE pfx) (comp1S pfx)) ρ).cell
      (pfx ++ "W") p = gW r.toUInt64 (ρ.cell (pfx ++ "W") (p + 2 ^ r)) ||| hW r.toUInt64 (ρ.cell (pfx ++ "W") p)) ∧
    (∀ p, 560 - 2 ^ r ≤ p → (run (forR (pfx ++ "s") 0 (cst 560 - shE pfx) (comp1S pfx)) ρ).cell
      (pfx ++ "W") p = ρ.cell (pfx ++ "W") p) ∧
    (∀ a, a ≠ pfx ++ "W" → (run (forR (pfx ++ "s") 0 (cst 560 - shE pfx) (comp1S pfx)) ρ).arr a = ρ.arr a) ∧
    (∀ y, y ≠ pfx ++ "s" → y ≠ pfx ++ "x" → y ≠ pfx ++ "y" →
      (run (forR (pfx ++ "s") 0 (cst 560 - shE pfx) (comp1S pfx)) ρ).get y = ρ.get y) := by
  obtain ⟨hp1, hp2⟩ := pow_le_512 r hr
  have hsh := eval_shE pfx ρ r hr hrv
  simp only [forR, run_loop]
  have hhi : iters (eval ρ (0 : Exp)) (eval ρ (cst 560 - shE pfx)) = 560 - 2 ^ r := by
    simp only [iters, Exp.sub_def, eval, BinOp.apply, cst]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsh, tn 560 (by decide)]; omega),
      hsh, tn 560 (by decide)]
    rfl
  rw [hhi, show eval ρ (0 : Exp) = 0 from rfl]
  let P : Nat → State → Prop := fun m τ =>
    τ.get (pfx ++ "r") = r.toUInt64 ∧
    (∀ p < m, τ.cell (pfx ++ "W") p =
      gW r.toUInt64 (ρ.cell (pfx ++ "W") (p + 2 ^ r)) ||| hW r.toUInt64 (ρ.cell (pfx ++ "W") p)) ∧
    (∀ p, m ≤ p → τ.cell (pfx ++ "W") p = ρ.cell (pfx ++ "W") p) ∧
    (∀ a, a ≠ pfx ++ "W" → τ.arr a = ρ.arr a) ∧
    (∀ y, y ≠ pfx ++ "s" → y ≠ pfx ++ "x" → y ≠ pfx ++ "y" → τ.get y = ρ.get y)
  have := runLoop_inv0 (run (comp1S pfx)) (pfx ++ "s") 0 P (560 - 2 ^ r) ρ
    ⟨hrv, fun p hp => absurd hp (by omega), fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ (by
      intro m hm τ ⟨p1, p2, p3, p4, p5⟩
      generalize hτ1 : τ.set (pfx ++ "s") (0 + m.toUInt64) = τ1
      have g1s : τ1.get (pfx ++ "s") = m.toUInt64 := by rw [← hτ1]; exact get_ctr _ _ _
      have g1r : τ1.get (pfx ++ "r") = r.toUInt64 := by
        rw [← hτ1, State.get_set_ne _ _ _ _ (by nm), p1]
      generalize hτ2 : τ1.set (pfx ++ "x") (τ1.load (pfx ++ "W") (eval τ1 (v (pfx ++ "s")))) = τ2
      generalize hτ3 : τ2.set (pfx ++ "y") (τ2.load (pfx ++ "W") (eval τ2 (v (pfx ++ "s") + shE pfx))) = τ3
      have hrun : run (comp1S pfx) τ1 = τ3.store (pfx ++ "W") (eval τ3 (v (pfx ++ "s")))
          (gW (τ3.get (pfx ++ "r")) (τ3.get (pfx ++ "y")) ||| hW (τ3.get (pfx ++ "r")) (τ3.get (pfx ++ "x"))) := by
        rw [← hτ3, ← hτ2]; rfl
      rw [hrun]
      have g2 : ∀ y, y ≠ pfx ++ "x" → τ2.get y = τ1.get y := fun y hy => by
        rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hy)]
      have g3 : ∀ y, y ≠ pfx ++ "y" → τ3.get y = τ2.get y := fun y hy => by
        rw [← hτ3, State.get_set_ne _ _ _ _ (Ne.symm hy)]
      have c3 : ∀ j, τ3.cell (pfx ++ "W") j = τ.cell (pfx ++ "W") j := fun j => by
        rw [← hτ3, ← hτ2, ← hτ1]; rfl
      have e3s : (eval τ3 (v (pfx ++ "s"))).toNat = m := by
        simp only [v_def, eval]; rw [g3 _ (by nm), g2 _ (by nm), g1s, tn m (by omega)]
      have e3r : τ3.get (pfx ++ "r") = r.toUInt64 := by rw [g3 _ (by nm), g2 _ (by nm), g1r]
      have e3x : τ3.get (pfx ++ "x") = ρ.cell (pfx ++ "W") m := by
        rw [g3 _ (by nm), ← hτ2, State.get_set_self, State.load_eq_cell]
        simp only [v_def, eval]
        rw [g1s, tn m (by omega), show τ1.cell (pfx ++ "W") m = τ.cell (pfx ++ "W") m by rw [← hτ1]; rfl,
          p3 m (Nat.le_refl _)]
      have e3y : τ3.get (pfx ++ "y") = ρ.cell (pfx ++ "W") (m + 2 ^ r) := by
        rw [← hτ3, State.get_set_self, State.load_eq_cell]
        have hsh2 := eval_shE pfx τ2 r hr (by rw [g2 _ (by nm), g1r])
        have : (eval τ2 (v (pfx ++ "s") + shE pfx)).toNat = m + 2 ^ r := by
          simp only [Exp.add_def, eval, BinOp.apply]
          rw [toNat_add' _ _ (by rw [hsh2]; simp only [v_def, eval]; rw [g2 _ (by nm), g1s, tn m (by omega)]; omega),
            hsh2]
          simp only [v_def, eval]; rw [g2 _ (by nm), g1s, tn m (by omega)]
        rw [this, show τ2.cell (pfx ++ "W") (m + 2 ^ r) = τ.cell (pfx ++ "W") (m + 2 ^ r) by
          rw [← hτ2, ← hτ1]; rfl, p3 _ (by omega)]
      refine ⟨by rw [State.get_store, e3r], fun p hp => ?_, fun p hp => ?_, fun a ha => ?_,
        fun y h1 h2 h3 => ?_⟩
      · rw [State.cell_store_self, e3s, e3r, e3x, e3y]
        by_cases hpm : p = m
        · rw [if_pos' hpm, hpm]
        · rw [if_neg' hpm, c3, p2 p (by omega)]
      · rw [State.cell_store_self, e3s, if_neg' (by omega), c3, p3 p (by omega)]
      · rw [State.arr_store, if_neg' (Ne.symm ha), ← hτ3, ← hτ2, ← hτ1]
        exact p4 a ha
      · rw [State.get_store, g3 _ h3, g2 _ h2, ← hτ1, State.get_set_ne _ _ _ _ (Ne.symm h1), p5 y h1 h2 h3])
  obtain ⟨q1, q2, q3, q4, q5⟩ := this
  exact ⟨q2, q3, q4, q5⟩

/-- Second half of a round: the last `2^r` slots keep their candidate if it stays. -/
theorem run_comp2 (pfx : String) (ρ : State) (r : Nat) (hr : r < 10)
    (hrv : ρ.get (pfx ++ "r") = r.toUInt64) :
    (∀ p, 560 - 2 ^ r ≤ p → p < 560 →
      (run (forR (pfx ++ "s") (cst 560 - shE pfx) (cst 560) (comp2S pfx)) ρ).cell (pfx ++ "W") p =
        hW r.toUInt64 (ρ.cell (pfx ++ "W") p)) ∧
    (∀ p, p < 560 - 2 ^ r →
      (run (forR (pfx ++ "s") (cst 560 - shE pfx) (cst 560) (comp2S pfx)) ρ).cell (pfx ++ "W") p =
        ρ.cell (pfx ++ "W") p) ∧
    (∀ a, a ≠ pfx ++ "W" →
      (run (forR (pfx ++ "s") (cst 560 - shE pfx) (cst 560) (comp2S pfx)) ρ).arr a = ρ.arr a) ∧
    (∀ y, y ≠ pfx ++ "s" → y ≠ pfx ++ "x" →
      (run (forR (pfx ++ "s") (cst 560 - shE pfx) (cst 560) (comp2S pfx)) ρ).get y = ρ.get y) := by
  obtain ⟨hp1, hp2⟩ := pow_le_512 r hr
  have hsh := eval_shE pfx ρ r hr hrv
  simp only [forR, run_loop]
  have hlo : eval ρ (cst 560 - shE pfx) = (560 - 2 ^ r : Nat).toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [Exp.sub_def, eval, BinOp.apply, cst]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsh, tn 560 (by decide)]; omega),
      hsh, tn 560 (by decide), tn _ (by omega)]
  have hhi : iters (eval ρ (cst 560 - shE pfx)) (eval ρ (cst 560)) = 2 ^ r := by
    rw [hlo]; simp only [iters, eval, cst]; rw [tn (560 - 2 ^ r) (by omega)]
    show (560 : Nat) - _ = _
    omega
  rw [hhi, hlo]
  let L := 560 - 2 ^ r
  let P : Nat → State → Prop := fun m τ =>
    τ.get (pfx ++ "r") = r.toUInt64 ∧
    (∀ p, L ≤ p → p < L + m → τ.cell (pfx ++ "W") p = hW r.toUInt64 (ρ.cell (pfx ++ "W") p)) ∧
    (∀ p, (p < L ∨ L + m ≤ p) → τ.cell (pfx ++ "W") p = ρ.cell (pfx ++ "W") p) ∧
    (∀ a, a ≠ pfx ++ "W" → τ.arr a = ρ.arr a) ∧
    (∀ y, y ≠ pfx ++ "s" → y ≠ pfx ++ "x" → τ.get y = ρ.get y)
  have := runLoop_inv0 (run (comp2S pfx)) (pfx ++ "s") (560 - 2 ^ r : Nat).toUInt64 P (2 ^ r) ρ
    ⟨hrv, fun p h1 h2 => absurd h2 (by omega), fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ (by
      intro m hm τ ⟨p1, p2, p3, p4, p5⟩
      generalize hτ1 : τ.set (pfx ++ "s") ((560 - 2 ^ r : Nat).toUInt64 + m.toUInt64) = τ1
      have g1s : (τ1.get (pfx ++ "s")).toNat = L + m := by
        rw [← hτ1, State.get_set_self, toNat_add' _ _ (by rw [tn _ (by omega), tn _ (by omega)]; omega),
          tn _ (by omega), tn _ (by omega)]
      generalize hτ2 : τ1.set (pfx ++ "x") (τ1.load (pfx ++ "W") (eval τ1 (v (pfx ++ "s")))) = τ2
      have hrun : run (comp2S pfx) τ1 = τ2.store (pfx ++ "W") (eval τ2 (v (pfx ++ "s")))
          (hW (τ2.get (pfx ++ "r")) (τ2.get (pfx ++ "x"))) := by
        rw [← hτ2]; rfl
      rw [hrun]
      have g2 : ∀ y, y ≠ pfx ++ "x" → τ2.get y = τ1.get y := fun y hy => by
        rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hy)]
      have c2 : ∀ j, τ2.cell (pfx ++ "W") j = τ.cell (pfx ++ "W") j := fun j => by
        rw [← hτ2, ← hτ1]; rfl
      have e2s : (eval τ2 (v (pfx ++ "s"))).toNat = L + m := by
        simp only [v_def, eval]; rw [g2 _ (by nm), g1s]
      have e2r : τ2.get (pfx ++ "r") = r.toUInt64 := by
        rw [g2 _ (by nm), ← hτ1, State.get_set_ne _ _ _ _ (by nm), p1]
      have e2x : τ2.get (pfx ++ "x") = ρ.cell (pfx ++ "W") (L + m) := by
        rw [← hτ2, State.get_set_self, State.load_eq_cell]
        simp only [v_def, eval]
        rw [g1s, show τ1.cell (pfx ++ "W") (L + m) = τ.cell (pfx ++ "W") (L + m) by rw [← hτ1]; rfl,
          p3 _ (Or.inr (Nat.le_refl _))]
      refine ⟨by rw [State.get_store, e2r], fun p h1 h2 => ?_, fun p hp => ?_, fun a ha => ?_,
        fun y h1 h2 => ?_⟩
      · rw [State.cell_store_self, e2s, e2r, e2x]
        by_cases hpm : p = L + m
        · rw [if_pos' hpm, hpm]
        · rw [if_neg' hpm, c2, p2 p h1 (by omega)]
      · rw [State.cell_store_self, e2s, if_neg' (by omega), c2, p3 p (by omega)]
      · rw [State.arr_store, if_neg' (Ne.symm ha), ← hτ2, ← hτ1]
        exact p4 a ha
      · rw [State.get_store, g2 _ h2, ← hτ1, State.get_set_ne _ _ _ _ (Ne.symm h1), p5 y h1 h2])
  obtain ⟨q1, q2, q3, q4, q5⟩ := this
  exact ⟨fun p h1 h2 => q2 p h1 (by omega), fun p hp => q3 p (Or.inl hp), q4, q5⟩

/-- One round. -/
theorem run_round (pfx : String) (ρ : State) (r : Nat) (hr : r < 10)
    (hrv : ρ.get (pfx ++ "r") = r.toUInt64) :
    (∀ p < 560, (run (roundS pfx) ρ).cell (pfx ++ "W") p =
      (if p + 2 ^ r < 560 then gW r.toUInt64 (ρ.cell (pfx ++ "W") (p + 2 ^ r)) else 0) |||
        hW r.toUInt64 (ρ.cell (pfx ++ "W") p)) ∧
    (∀ a, a ≠ pfx ++ "W" → (run (roundS pfx) ρ).arr a = ρ.arr a) ∧
    (∀ y, y ≠ pfx ++ "s" → y ≠ pfx ++ "x" → y ≠ pfx ++ "y" → (run (roundS pfx) ρ).get y = ρ.get y) := by
  obtain ⟨hp1, hp2⟩ := pow_le_512 r hr
  have hrun : run (roundS pfx) ρ = run (forR (pfx ++ "s") (cst 560 - shE pfx) (cst 560) (comp2S pfx))
      (run (forR (pfx ++ "s") 0 (cst 560 - shE pfx) (comp1S pfx)) ρ) := by
    rw [show roundS pfx = block [forR (pfx ++ "s") 0 (cst 560 - shE pfx) (comp1S pfx),
      forR (pfx ++ "s") (cst 560 - shE pfx) (cst 560) (comp2S pfx)] from rfl, run_block_cons]; rfl
  rw [hrun]
  obtain ⟨a1, a2, a3, a4⟩ := run_comp1 pfx ρ r hr hrv
  generalize run (forR (pfx ++ "s") 0 (cst 560 - shE pfx) (comp1S pfx)) ρ = ρ1 at a1 a2 a3 a4 ⊢
  obtain ⟨b1, b2, b3, b4⟩ := run_comp2 pfx ρ1 r hr (by rw [a4 _ (by nm) (by nm) (by nm), hrv])
  refine ⟨fun p hp => ?_, fun a ha => by rw [b3 a ha, a3 a ha],
    fun y h1 h2 h3 => by rw [b4 y h1 h2, a4 y h1 h2 h3]⟩
  by_cases hpl : p < 560 - 2 ^ r
  · rw [b2 p hpl, a1 p hpl, if_pos' (by omega)]
  · rw [b1 p (by omega) hp, a2 p (by omega), if_neg' (by omega), UInt64.zero_or]

/-- The ten rounds of the compaction. -/
theorem run_comp (pfx : String) (f : Nat → UInt8) (ρ : State)
    (hW : ∀ c < 560, ρ.cell (pfx ++ "W") c = slotW f c) :
    CompInv f 10 (fun p => (run (compS pfx) ρ).cell (pfx ++ "W") p) ∧
    (∀ a, a ≠ pfx ++ "W" → (run (compS pfx) ρ).arr a = ρ.arr a) ∧
    (∀ y, y ≠ pfx ++ "r" → y ≠ pfx ++ "s" → y ≠ pfx ++ "x" → y ≠ pfx ++ "y" →
      (run (compS pfx) ρ).get y = ρ.get y) := by
  simp only [compS, forR, run_loop]
  rw [show eval ρ (0 : Exp) = 0 from rfl, show eval ρ (cst 10) = (10 : Nat).toUInt64 from rfl,
    iters_const 10 (by decide)]
  let P : Nat → State → Prop := fun r τ =>
    CompInv f r (fun p => τ.cell (pfx ++ "W") p) ∧
    (∀ a, a ≠ pfx ++ "W" → τ.arr a = ρ.arr a) ∧
    (∀ y, y ≠ pfx ++ "r" → y ≠ pfx ++ "s" → y ≠ pfx ++ "x" → y ≠ pfx ++ "y" → τ.get y = ρ.get y)
  have := runLoop_inv0 (run (roundS pfx)) (pfx ++ "r") 0 P 10 ρ
    ⟨compInv_zero f _ hW, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩ (by
      intro r hr τ ⟨p1, p2, p3⟩
      obtain ⟨r1, r2, r3⟩ := run_round pfx (τ.set (pfx ++ "r") (0 + r.toUInt64)) r hr (get_ctr _ _ _)
      refine ⟨comp_step f r hr _ _ p1 (fun p hp => by rw [r1 p hp]; rfl),
        fun a ha => by rw [r2 a ha, State.arr_set, p2 a ha], fun y h1 h2 h3 h4 => ?_⟩
      rw [r3 y h2 h3 h4, State.get_set_ne _ _ _ _ (Ne.symm h1), p3 y h1 h2 h3 h4])
  exact this

end KemImpl.Correct.GenMat

-- ===== GRare =====
set_option linter.unusedSimpArgs false

namespace KemImpl.Correct.GenMat
open CT KemSpec.MLKEM
open KemImpl.MLKEM (cst qE xofVars xofBlockS)
open KemImpl.Correct.Keccak (lanesOf)
open KemImpl.Correct.Sponge (iterF byteAt keccakF_iterF run_ifNZ_pos run_ifNZ_neg)
open KemSpec.Keccak (keccakF roundConstant)

/-- The accepted candidates before `c` that are among the first 256 are in place. -/
def AGood (f : Nat → UInt8) (A : Arr) (O : Nat) (τ : State) (c : Nat) : Prop :=
  ∀ c' < c, candF f c' < q → accF f c' < 256 → τ.cell A (O + accF f c') = (candF f c').toUInt64

theorem eval_ltBit_nat (τ : State) (e : Exp) (n k : Nat) (he : eval τ e = n.toUInt64) (hn : n < 2 ^ 63)
    (hk : k < 2 ^ 63) : eval τ (ltBit e (.const k.toUInt64)) = if n < k then 1 else 0 := by
  rw [KemImpl.Correct.Sponge.eval_ltBit _ _ _ (by rw [he, tn n (by omega)]; exact hn)
    (by show (k.toUInt64).toNat < 2 ^ 63; rw [tn k (by omega)]; exact hk), he, tn n (by omega)]
  show (if n < (k.toUInt64).toNat then (1 : UInt64) else 0) = _
  rw [tn k (by omega)]

/-- One `keep`: candidate `c` with value `d` is appended if accepted and fewer than 256 are. -/
theorem run_keep (pfx : String) (A : Arr) (f : Nat → UInt8) (d : Var) (τ : State) (c O : Nat)
    (hO : O + 256 < 2 ^ 64)
    (hd : τ.get d = (candF f c).toUInt64) (hc : c < 2 ^ 62)
    (hn : τ.get (pfx ++ "n") = (min 256 (accF f c)).toUInt64)
    (ho : τ.get (pfx ++ "o") = O.toUInt64) (hg : AGood f A O τ c)
    :
    (run (keepS pfx A d) τ).get (pfx ++ "n") = (min 256 (accF f (c + 1))).toUInt64 ∧
    AGood f A O (run (keepS pfx A d) τ) (c + 1) ∧
    (∀ p, (p < O ∨ O + 256 ≤ p) → (run (keepS pfx A d) τ).cell A p = τ.cell A p) ∧
    (∀ a, a ≠ A → (run (keepS pfx A d) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "n" → (run (keepS pfx A d) τ).get y = τ.get y) := by
  have hlt := candF_lt f c
  have hacc := accF_le f c
  have hs := accF_succ f c
  have hc1 : eval τ (ltBit (v d) qE) = if candF f c < q then 1 else 0 :=
    eval_ltq τ _ _ (by simp only [v_def, eval]; exact hd) hlt
  have hc2 : eval τ (ltBit (v (pfx ++ "n")) 256) = if min 256 (accF f c) < 256 then 1 else 0 :=
    eval_ltBit_nat τ _ _ 256 (by simp only [v_def, eval]; exact hn) (by omega) (by decide)
  unfold keepS
  by_cases hq : candF f c < q ∧ accF f c < 256
  · have hcond : eval τ (ltBit (v d) qE &&& ltBit (v (pfx ++ "n")) 256) = 1 := by
      simp only [Exp.and_def, eval, BinOp.apply]
      rw [hc1, hc2, if_pos' hq.1, if_pos' (by omega)]; rfl
    rw [run_ifNZ_pos _ _ _ _ (by rw [hcond]; decide)]
    have hidx : (eval τ (v (pfx ++ "o") + v (pfx ++ "n"))).toNat = O + accF f c := by
      simp only [v_def, Exp.add_def, eval, BinOp.apply, ho, hn]
      rw [toNat_add' _ _ (by rw [tn _ (by omega), tn _ (by omega)]; omega), tn _ (by omega),
        tn _ (by omega)]; omega
    generalize hτ1 : τ.store A (eval τ (v (pfx ++ "o") + v (pfx ++ "n"))) (eval τ (v d)) = τ1
    have hrun : run (block [st A (v (pfx ++ "o") + v (pfx ++ "n")) (v d),
        (pfx ++ "n") ::= v (pfx ++ "n") + 1]) τ = τ1.set (pfx ++ "n") (eval τ1 (v (pfx ++ "n") + 1)) := by
      rw [← hτ1]; rfl
    rw [hrun]
    have c1 : ∀ p, τ1.cell A p = if p = O + accF f c then (candF f c).toUInt64 else τ.cell A p := by
      intro p; rw [← hτ1, State.cell_store_self, hidx]; simp only [v_def, eval, hd]
    refine ⟨?_, fun c' hc' hq' hl' => ?_, fun p hp => ?_, fun a ha => ?_, fun y hy => ?_⟩
    · rw [State.get_set_self]
      simp only [v_def, Exp.add_def, Exp.ofNat_def, eval, BinOp.apply]
      rw [show τ1.get (pfx ++ "n") = τ.get (pfx ++ "n") by rw [← hτ1]; rfl, hn, hs, if_pos' hq.1]
      apply UInt64.toNat_inj.mp
      rw [toNat_add' _ _ (by rw [tn _ (by omega), show (1 : UInt64).toNat = 1 from rfl]; omega),
        tn _ (by omega), tn _ (by omega), show (1 : UInt64).toNat = 1 from rfl]
      omega
    · rw [State.cell_set, c1]
      by_cases hcc : c' = c
      · subst hcc; rw [if_pos' rfl]
      · have := accF_lt_of_acc f hq' (show c' < c by omega)
        rw [if_neg' (by omega)]; exact hg c' (by omega) hq' hl'
    · rw [State.cell_set, c1, if_neg' (by omega)]
    · rw [State.arr_set, ← hτ1, State.arr_store, if_neg' (Ne.symm ha)]
    · rw [State.get_set_ne _ _ _ _ (Ne.symm hy)]; rw [← hτ1]; rfl
  · have hcond : eval τ (ltBit (v d) qE &&& ltBit (v (pfx ++ "n")) 256) = 0 := by
      simp only [Exp.and_def, eval, BinOp.apply]
      rw [hc1, hc2]
      by_cases h1 : candF f c < q
      · rw [if_pos' h1, if_neg' (by omega)]; rfl
      · rw [if_neg' h1]; split <;> rfl
    rw [run_ifNZ_neg _ _ _ _ hcond]
    refine ⟨?_, fun c' hc' hq' hl' => ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · show τ.get (pfx ++ "n") = _
      rw [hn, hs]
      by_cases h1 : candF f c < q
      · rw [if_pos' h1, show min 256 (accF f c) = 256 by omega, show min 256 (accF f c + 1) = 256 by omega]
      · rw [if_neg' h1, Nat.add_zero]
    · by_cases hcc : c' = c
      · subst hcc; exfalso; exact hq ⟨hq', hl'⟩
      · exact hg c' (by omega) hq' hl'

def loads3 (pfx : String) : Stmt := block [
  ld (pfx ++ "b0") (pfx ++ "C") (v (pfx ++ "t") * 3),
  ld (pfx ++ "b1") (pfx ++ "C") (v (pfx ++ "t") * 3 + 1),
  ld (pfx ++ "b2") (pfx ++ "C") (v (pfx ++ "t") * 3 + 2)]

theorem run_loads3 (pfx : String) (f : Nat → UInt8) (τ : State) (b t : Nat) (ht : t < 56)
    (htv : τ.get (pfx ++ "t") = t.toUInt64)
    (hC : ∀ i < 168, τ.cell (pfx ++ "C") i = (f (168 * b + i)).toUInt64) :
    (run (loads3 pfx) τ).get (pfx ++ "b0") = (f (168 * b + 3 * t)).toUInt64 ∧
    (run (loads3 pfx) τ).get (pfx ++ "b1") = (f (168 * b + 3 * t + 1)).toUInt64 ∧
    (run (loads3 pfx) τ).get (pfx ++ "b2") = (f (168 * b + 3 * t + 2)).toUInt64 ∧
    (∀ a, (run (loads3 pfx) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "b0" → y ≠ pfx ++ "b1" → y ≠ pfx ++ "b2" → (run (loads3 pfx) τ).get y = τ.get y) := by
  generalize hτ1 : τ.set (pfx ++ "b0") (τ.load (pfx ++ "C") (eval τ (v (pfx ++ "t") * 3))) = τ1
  generalize hτ2 : τ1.set (pfx ++ "b1") (τ1.load (pfx ++ "C") (eval τ1 (v (pfx ++ "t") * 3 + 1))) = τ2
  generalize hτ3 : τ2.set (pfx ++ "b2") (τ2.load (pfx ++ "C") (eval τ2 (v (pfx ++ "t") * 3 + 2))) = τ3
  have hrun : run (loads3 pfx) τ = τ3 := by rw [← hτ3, ← hτ2, ← hτ1]; rfl
  rw [hrun]
  have n01 : pfx ++ "b0" ≠ pfx ++ "b1" := by nm
  have n02 : pfx ++ "b0" ≠ pfx ++ "b2" := by nm
  have n12 : pfx ++ "b1" ≠ pfx ++ "b2" := by nm
  have g1 : ∀ y, y ≠ pfx ++ "b0" → τ1.get y = τ.get y := fun y hy => by
    rw [← hτ1, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have g2 : ∀ y, y ≠ pfx ++ "b1" → τ2.get y = τ1.get y := fun y hy => by
    rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have g3 : ∀ y, y ≠ pfx ++ "b2" → τ3.get y = τ2.get y := fun y hy => by
    rw [← hτ3, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have ht1 : τ1.get (pfx ++ "t") = t.toUInt64 := by rw [g1 _ (by nm), htv]
  have ht2 : τ2.get (pfx ++ "t") = t.toUInt64 := by rw [g2 _ (by nm), ht1]
  have i0 : (eval τ (v (pfx ++ "t") * 3)).toNat = 3 * t := by
    simp only [v_def, Exp.mul_def, eval, BinOp.apply, htv]; ix
  have i1 : (eval τ1 (v (pfx ++ "t") * 3 + 1)).toNat = 3 * t + 1 := by
    simp only [v_def, Exp.add_def, Exp.mul_def, eval, BinOp.apply, ht1]; ix
  have i2 : (eval τ2 (v (pfx ++ "t") * 3 + 2)).toNat = 3 * t + 2 := by
    simp only [v_def, Exp.add_def, Exp.mul_def, eval, BinOp.apply, ht2]; ix
  refine ⟨?_, ?_, ?_, fun a => by rw [← hτ3, ← hτ2, ← hτ1]; rfl, fun y h0 h1 h2 => by
    rw [g3 _ h2, g2 _ h1, g1 _ h0]⟩
  · rw [g3 _ n02, g2 _ n01, ← hτ1, State.get_set_self, State.load_eq_cell, i0, hC _ (by omega)]
  · rw [g3 _ n12, ← hτ2, State.get_set_self, State.load_eq_cell, i1,
      show τ1.cell (pfx ++ "C") (3 * t + 1) = τ.cell (pfx ++ "C") (3 * t + 1) by rw [← hτ1]; rfl,
      hC _ (by omega), Nat.add_assoc]
  · rw [← hτ3, State.get_set_self, State.load_eq_cell, i2,
      show τ2.cell (pfx ++ "C") (3 * t + 2) = τ.cell (pfx ++ "C") (3 * t + 2) by rw [← hτ2, ← hτ1]; rfl,
      hC _ (by omega), Nat.add_assoc]

/-- One group of the rare branch: candidates `112 b + 2t` and `112 b + 2t + 1`. -/
theorem run_rgroup (pfx : String) (A : Arr) (f : Nat → UInt8) (τ : State) (b t O : Nat)
    (hb : b < 2 ^ 40) (ht : t < 56) (hO : O + 256 < 2 ^ 64)
    (htv : τ.get (pfx ++ "t") = t.toUInt64)
    (hC : ∀ i < 168, τ.cell (pfx ++ "C") i = (f (168 * b + i)).toUInt64)
    (hn : τ.get (pfx ++ "n") = (min 256 (accF f (112 * b + 2 * t))).toUInt64)
    (ho : τ.get (pfx ++ "o") = O.toUInt64) (hg : AGood f A O τ (112 * b + 2 * t)) :
    (run (rgroupS pfx A) τ).get (pfx ++ "n") = (min 256 (accF f (112 * b + 2 * t + 2))).toUInt64 ∧
    AGood f A O (run (rgroupS pfx A) τ) (112 * b + 2 * t + 2) ∧
    (∀ p, (p < O ∨ O + 256 ≤ p) → (run (rgroupS pfx A) τ).cell A p = τ.cell A p) ∧
    (∀ a, a ≠ A → (run (rgroupS pfx A) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "b0" → y ≠ pfx ++ "b1" → y ≠ pfx ++ "b2" → y ≠ pfx ++ "d1" → y ≠ pfx ++ "d2" →
      y ≠ pfx ++ "n" → (run (rgroupS pfx A) τ).get y = τ.get y) := by
  have hrun : run (rgroupS pfx A) τ = run (keepS pfx A (pfx ++ "d2")) (run (keepS pfx A (pfx ++ "d1"))
      (run (.declassify (pfx ++ "d2") (cand2E pfx)) (run (.declassify (pfx ++ "d1") (cand1E pfx))
        (run (loads3 pfx) τ)))) := rfl
  rw [hrun]
  obtain ⟨l0, l1, l2, la, lv⟩ := run_loads3 pfx f τ b t ht htv hC
  generalize run (loads3 pfx) τ = τ3 at l0 l1 l2 la lv
  have h3 : 3 * (56 * b + t) = 168 * b + 3 * t := by omega
  have hce := cand_even f (56 * b + t)
  have hco := cand_odd f (56 * b + t)
  rw [h3, show 2 * (56 * b + t) = 112 * b + 2 * t by omega] at hce
  rw [h3, show 2 * (56 * b + t) + 1 = 112 * b + 2 * t + 1 by omega] at hco
  generalize hτ4 : τ3.set (pfx ++ "d1") (eval τ3 (cand1E pfx)) = τ4
  generalize hτ5 : τ4.set (pfx ++ "d2") (eval τ4 (cand2E pfx)) = τ5
  have hr5 : run (.declassify (pfx ++ "d2") (cand2E pfx)) (run (.declassify (pfx ++ "d1") (cand1E pfx)) τ3)
      = τ5 := by rw [← hτ5, ← hτ4]; rfl
  rw [hr5]
  have g4 : ∀ y, y ≠ pfx ++ "d1" → τ4.get y = τ3.get y := fun y hy => by
    rw [← hτ4, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have g5 : ∀ y, y ≠ pfx ++ "d2" → τ5.get y = τ4.get y := fun y hy => by
    rw [← hτ5, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have g35 : ∀ y, y ≠ pfx ++ "d1" → y ≠ pfx ++ "d2" → τ5.get y = τ3.get y := fun y h1 h2 => by
    rw [g5 _ h2, g4 _ h1]
  have a5 : ∀ a, τ5.arr a = τ.arr a := fun a => by rw [← hτ5, ← hτ4]; exact la a
  have c5 : ∀ a p, τ5.cell a p = τ.cell a p := fun a p => by unfold State.cell; rw [a5]
  have hd1 : τ5.get (pfx ++ "d1") = (candF f (112 * b + 2 * t)).toUInt64 := by
    rw [g5 _ (by nm), ← hτ4, State.get_set_self, eval_cand1 τ3 pfx _ _ l0 l1, hce]
  have hd2 : τ5.get (pfx ++ "d2") = (candF f (112 * b + 2 * t + 1)).toUInt64 := by
    rw [← hτ5, State.get_set_self,
      eval_cand2 τ4 pfx _ _ (by rw [g4 _ (by nm), l1]) (by rw [g4 _ (by nm), l2]), hco]
  have hn5 : τ5.get (pfx ++ "n") = (min 256 (accF f (112 * b + 2 * t))).toUInt64 := by
    rw [g35 _ (by nm) (by nm), lv _ (by nm) (by nm) (by nm), hn]
  have ho5 : τ5.get (pfx ++ "o") = O.toUInt64 := by
    rw [g35 _ (by nm) (by nm), lv _ (by nm) (by nm) (by nm), ho]
  have hg5 : AGood f A O τ5 (112 * b + 2 * t) := fun c hc hq hl => by rw [c5]; exact hg c hc hq hl
  obtain ⟨k1, k2, k3, k4, k5⟩ := run_keep pfx A f (pfx ++ "d1") τ5 (112 * b + 2 * t) O hO hd1
    (by omega) hn5 ho5 hg5
  generalize run (keepS pfx A (pfx ++ "d1")) τ5 = τ6 at k1 k2 k3 k4 k5
  obtain ⟨m1, m2, m3, m4, m5⟩ := run_keep pfx A f (pfx ++ "d2") τ6 (112 * b + 2 * t + 1) O hO
    (by rw [k5 _ (by nm), hd2]) (by omega) k1 (by rw [k5 _ (by nm), ho5]) k2
  refine ⟨m1, m2, fun p hp => by rw [m3 p hp, k3 p hp, c5], fun a ha => by rw [m4 a ha, k4 a ha, a5],
    fun y h0 h1 h2 h3 h4 h5 => by rw [m5 y h5, k5 y h5, g35 y h3 h4, lv y h0 h1 h2]⟩

end KemImpl.Correct.GenMat

-- ===== GWhl =====
set_option linter.unusedSimpArgs false

namespace KemImpl.Correct

/-- Name facts about `genMatrixS pfx k rho A` (decidable string facts). -/
structure GenMatrixNames (pfx : String) (A : CT.Arr) : Prop where
  nS : A ≠ pfx ++ "S"
  nC : A ≠ pfx ++ "C"
  nW : A ≠ pfx ++ "W"
  nB : A ≠ pfx ++ "B"
  nfC : A ≠ pfx ++ "h" ++ "f" ++ "C"
  nfB : A ≠ pfx ++ "h" ++ "f" ++ "B"
  nfK : A ≠ pfx ++ "h" ++ "f" ++ "K"

end KemImpl.Correct

namespace KemImpl.Correct.GenMat
open CT KemSpec.MLKEM
open KemImpl.MLKEM (cst qE xofVars xofBlockS)
open KemImpl.Correct.Keccak (lanesOf)
open KemImpl.Correct.Sponge (iterF byteAt keccakF_iterF run_ifNZ_pos run_ifNZ_neg)
open KemSpec.Keccak (keccakF roundConstant)

def rareVars (pfx : String) : List Var :=
  ["t", "b0", "b1", "b2", "d1", "d2", "n"].map (pfx ++ ·) ++ xofVars (pfx ++ "h")

/-- One iteration of the rare loop: a squeezed block and its 56 groups. -/
theorem run_rbody (pfx : String) (A : Arr) (X : KemSpec.Keccak.Lanes) (τ : State) (b O : Nat)
    (hN : GenMatrixNames pfx A) (hb : b < 2 ^ 40) (hO : O + 256 < 2 ^ 64)
    (hS : lanesOf τ (pfx ++ "S") = iterF b X) (hK : KTab pfx τ)
    (hn : τ.get (pfx ++ "n") = (min 256 (accF (strm (keccakF X)) (112 * b))).toUInt64)
    (ho : τ.get (pfx ++ "o") = O.toUInt64) (hg : AGood (strm (keccakF X)) A O τ (112 * b)) :
    lanesOf (run (rbodyS pfx A) τ) (pfx ++ "S") = iterF (b + 1) X ∧ KTab pfx (run (rbodyS pfx A) τ) ∧
    (run (rbodyS pfx A) τ).get (pfx ++ "n") =
      (min 256 (accF (strm (keccakF X)) (112 * (b + 1)))).toUInt64 ∧
    AGood (strm (keccakF X)) A O (run (rbodyS pfx A) τ) (112 * (b + 1)) ∧
    (∀ p, (p < O ∨ O + 256 ≤ p) → (run (rbodyS pfx A) τ).cell A p = τ.cell A p) ∧
    (∀ a, a ≠ A → a ≠ pfx ++ "S" → a ≠ pfx ++ "C" → a ≠ pfx ++ "h" ++ "f" ++ "C" →
      a ≠ pfx ++ "h" ++ "f" ++ "B" → (run (rbodyS pfx A) τ).arr a = τ.arr a) ∧
    (∀ y, y ∉ rareVars pfx → (run (rbodyS pfx A) τ).get y = τ.get y) := by
  have hxn := KemImpl.Correct.Xof.genMatrix_xofNames pfx
  obtain ⟨x1, x2, -, -, x5, x6⟩ := KemImpl.Correct.Xof.run_xofBlockS (pfx ++ "h") (pfx ++ "S")
    (pfx ++ "C") hxn τ hK
  have hrun : run (rbodyS pfx A) τ = run (forR (pfx ++ "t") 0 56 (rgroupS pfx A))
      (run (xofBlockS (pfx ++ "h") (pfx ++ "S") (pfx ++ "C")) τ) := by
    rw [show rbodyS pfx A = block [xofBlockS (pfx ++ "h") (pfx ++ "S") (pfx ++ "C"),
      forR (pfx ++ "t") 0 56 (rgroupS pfx A)] from rfl, run_block_cons]
    rfl
  rw [hrun]
  generalize run (xofBlockS (pfx ++ "h") (pfx ++ "S") (pfx ++ "C")) τ = τ1 at x1 x2 x5 x6 ⊢
  rw [hS] at x1 x2
  have hC : ∀ i < 168, τ1.cell (pfx ++ "C") i = (strm (keccakF X) (168 * b + i)).toUInt64 :=
    fun i hi => by rw [x2 i hi, strm_block X b i hi]
  have xv : ∀ y, y ∉ xofVars (pfx ++ "h") → τ1.get y = τ.get y := x6
  have hn1 : τ1.get (pfx ++ "n") = (min 256 (accF (strm (keccakF X)) (112 * b))).toUInt64 := by
    rw [xv _ (KemImpl.Correct.Xof.not_mem_xofVars_h pfx _ (by decide +kernel)), hn]
  have ho1 : τ1.get (pfx ++ "o") = O.toUInt64 := by
    rw [xv _ (KemImpl.Correct.Xof.not_mem_xofVars_h pfx _ (by decide +kernel)), ho]
  have hA1 : ∀ p, τ1.cell A p = τ.cell A p := fun p => by
    unfold State.cell; rw [x5 _ hN.nS hN.nC hN.nfC hN.nfB]
  have hg1 : AGood (strm (keccakF X)) A O τ1 (112 * b) := fun c hc hq hl => by
    rw [hA1]; exact hg c hc hq hl
  have hK1 : KTab pfx τ1 := fun r hr => by
    unfold State.cell; rw [x5 _ (by nm) (by nm) (by nm) (by nm)]; exact hK r hr
  have hCA : pfx ++ "C" ≠ A := Ne.symm hN.nC
  simp only [forR, run_loop]
  rw [show eval τ1 (0 : Exp) = 0 from rfl, show eval τ1 (56 : Exp) = (56 : Nat).toUInt64 from rfl,
    iters_const 56 (by decide)]
  let P : Nat → State → Prop := fun m ρ =>
    ρ.get (pfx ++ "n") = (min 256 (accF (strm (keccakF X)) (112 * b + 2 * m))).toUInt64 ∧
    AGood (strm (keccakF X)) A O ρ (112 * b + 2 * m) ∧
    (∀ p, (p < O ∨ O + 256 ≤ p) → ρ.cell A p = τ1.cell A p) ∧
    (∀ a, a ≠ A → ρ.arr a = τ1.arr a) ∧
    (∀ y, y ≠ pfx ++ "t" → y ≠ pfx ++ "b0" → y ≠ pfx ++ "b1" → y ≠ pfx ++ "b2" → y ≠ pfx ++ "d1" →
      y ≠ pfx ++ "d2" → y ≠ pfx ++ "n" → ρ.get y = τ1.get y)
  have := runLoop_inv0 (run (rgroupS pfx A)) (pfx ++ "t") 0 P 56 τ1
    ⟨by rw [hn1, Nat.mul_zero, Nat.add_zero], by rw [Nat.mul_zero, Nat.add_zero]; exact hg1,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩ (by
      intro m hm ρ ⟨p1, p2, p3, p4, p5⟩
      have hρC : ∀ i < 168, (ρ.set (pfx ++ "t") (0 + m.toUInt64)).cell (pfx ++ "C") i =
          (strm (keccakF X) (168 * b + i)).toUInt64 := fun i hi => by
        rw [State.cell_set]; unfold State.cell; rw [p4 _ hCA]; exact hC i hi
      obtain ⟨r1, r2, r3, r4, r5⟩ := run_rgroup pfx A (strm (keccakF X))
        (ρ.set (pfx ++ "t") (0 + m.toUInt64)) b m O hb hm hO (get_ctr _ _ _) hρC
        (by rw [State.get_set_ne _ _ _ _ (by nm), p1])
        (by rw [State.get_set_ne _ _ _ _ (by nm),
          p5 _ (by nm) (by nm) (by nm) (by nm) (by nm) (by nm) (by nm), ho1])
        (fun c hc hq hl => by rw [State.cell_set]; exact p2 c hc hq hl)
      refine ⟨by rw [r1, show 112 * b + 2 * (m + 1) = 112 * b + 2 * m + 2 by omega],
        by rw [show 112 * b + 2 * (m + 1) = 112 * b + 2 * m + 2 by omega]; exact r2,
        fun p hp => by rw [r3 p hp, State.cell_set, p3 p hp],
        fun a ha => by rw [r4 a ha, State.arr_set, p4 a ha],
        fun y h1 h2 h3 h4 h5 h6 h7 => by
          rw [r5 y h2 h3 h4 h5 h6 h7, State.get_set_ne _ _ _ _ (Ne.symm h1),
            p5 y h1 h2 h3 h4 h5 h6 h7]⟩)
  obtain ⟨q1, q2, q3, q4, q5⟩ := this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lanesOf State.cell; rw [q4 _ (Ne.symm hN.nS)]
    unfold lanesOf State.cell at x1; rw [x1, keccakF_iterF]
  · intro r hr; unfold State.cell; rw [q4 _ (Ne.symm hN.nfK)]; exact hK1 r hr
  · rw [q1, show 112 * b + 2 * 56 = 112 * (b + 1) by omega]
  · rw [show 112 * (b + 1) = 112 * b + 2 * 56 by omega]; exact q2
  · intro p hp; rw [q3 p hp, hA1]
  · intro a h0 h1 h2 h3 h4
    rw [q4 a h0, x5 a h1 h2 h3 h4]
  · intro y hy
    have hy' : ∀ x ∈ ["t", "b0", "b1", "b2", "d1", "d2", "n"], y ≠ pfx ++ x := fun x hx =>
      ne_of_not_mem hy (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    rw [q5 y (hy' "t" (by simp)) (hy' "b0" (by simp)) (hy' "b1" (by simp)) (hy' "b2" (by simp))
      (hy' "d1" (by simp)) (hy' "d2" (by simp)) (hy' "n" (by simp))]
    exact xv y (fun h => hy (List.mem_append_right _ h))

/-- All accepted candidates among the first 256 are in place. -/
def AFull (f : Nat → UInt8) (A : Arr) (O : Nat) (τ : State) : Prop :=
  ∀ c, candF f c < q → accF f c < 256 → τ.cell A (O + accF f c) = (candF f c).toUInt64

theorem aFull_of (f : Nat → UInt8) (A : Arr) (O : Nat) (τ : State) (M : Nat) (h : 256 ≤ accF f M)
    (hg : AGood f A O τ M) : AFull f A O τ :=
  fun c hq hl => hg c (Nat.lt_of_not_le fun hc => by have := accF_mono f hc; omega) hq hl

/-- The rare loop, by induction on the fuel. -/
theorem run_whl (pfx : String) (A : Arr) (X : KemSpec.Keccak.Lanes) (O : Nat)
    (hN : GenMatrixNames pfx A) (hO : O + 256 < 2 ^ 64) :
    ∀ fuel b τ, b + fuel < 2 ^ 40 → 256 ≤ accF (strm (keccakF X)) (112 * (b + fuel)) →
    lanesOf τ (pfx ++ "S") = iterF b X → KTab pfx τ →
    τ.get (pfx ++ "n") = (min 256 (accF (strm (keccakF X)) (112 * b))).toUInt64 →
    τ.get (pfx ++ "o") = O.toUInt64 → AGood (strm (keccakF X)) A O τ (112 * b) →
    AFull (strm (keccakF X)) A O (runWhile (ltBit (v (pfx ++ "n")) 256) (run (rbodyS pfx A)) fuel τ) ∧
    (∀ p, (p < O ∨ O + 256 ≤ p) →
      (runWhile (ltBit (v (pfx ++ "n")) 256) (run (rbodyS pfx A)) fuel τ).cell A p = τ.cell A p) ∧
    (∀ a, a ≠ A → a ≠ pfx ++ "S" → a ≠ pfx ++ "C" → a ≠ pfx ++ "h" ++ "f" ++ "C" →
      a ≠ pfx ++ "h" ++ "f" ++ "B" →
      (runWhile (ltBit (v (pfx ++ "n")) 256) (run (rbodyS pfx A)) fuel τ).arr a = τ.arr a) ∧
    (∀ y, y ∉ rareVars pfx →
      (runWhile (ltBit (v (pfx ++ "n")) 256) (run (rbodyS pfx A)) fuel τ).get y = τ.get y) := by
  intro fuel
  induction fuel with
  | zero =>
    intro b τ _ hacc _ _ _ _ hg
    exact ⟨aFull_of _ A O τ _ hacc hg, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
    intro b τ hb hacc hS hK hn ho hg
    have hc2 : eval τ (ltBit (v (pfx ++ "n")) 256) =
        if min 256 (accF (strm (keccakF X)) (112 * b)) < 256 then 1 else 0 :=
      eval_ltBit_nat τ _ _ 256 (by simp only [v_def, eval]; exact hn) (by omega) (by decide)
    by_cases hlt : min 256 (accF (strm (keccakF X)) (112 * b)) < 256
    · have hw : runWhile (ltBit (v (pfx ++ "n")) 256) (run (rbodyS pfx A)) (fuel + 1) τ =
          runWhile (ltBit (v (pfx ++ "n")) 256) (run (rbodyS pfx A)) fuel (run (rbodyS pfx A) τ) := by
        rw [runWhile, hc2, if_pos' hlt, if_pos' (by decide)]
      rw [hw]
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run_rbody pfx A X τ b O hN (by omega) hO hS hK hn ho hg
      obtain ⟨s1, s2, s3, s4⟩ := ih (b + 1) (run (rbodyS pfx A) τ) (by omega)
        (by rw [show b + 1 + fuel = b + (fuel + 1) by omega]; exact hacc) r1 r2 r3
        (by rw [r7 _ (by simp [rareVars, KemImpl.Correct.Xof.xofVars_pre, String.append_assoc] <;> decide +kernel), ho]) r4
      exact ⟨s1, fun p hp => by rw [s2 p hp, r5 p hp],
        fun a h0 h1 h2 h3 h4 => by rw [s3 a h0 h1 h2 h3 h4, r6 a h0 h1 h2 h3 h4],
        fun y hy => by rw [s4 y hy, r7 y hy]⟩
    · have hw : runWhile (ltBit (v (pfx ++ "n")) 256) (run (rbodyS pfx A)) (fuel + 1) τ = τ := by
        rw [runWhile, hc2, if_neg' hlt, if_neg' (by decide)]
      rw [hw]
      exact ⟨aFull_of _ A O τ _ (by omega) hg, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩

end KemImpl.Correct.GenMat

-- ===== GEntry =====
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace KemImpl.Correct.GenMat
open CT KemSpec.MLKEM
open KemImpl.MLKEM (cst qE xofVars xofBlockS)
open KemImpl.Correct.Keccak (lanesOf)
open KemImpl.Correct.Sponge (iterF byteAt keccakF_iterF run_ifNZ_pos run_ifNZ_neg)
open KemSpec.Keccak (keccakF roundConstant absorb)
open KemImpl.Correct.Xof (cell_eq_of_arr)

/-- Copy-out: `A[O + s] := W[s] & 0xFFF` for `s < 256`. -/
theorem run_copyOut (pfx : String) (A : Arr) (ρ : State) (O : Nat) (hAW : A ≠ pfx ++ "W")
    (hO : O + 256 < 2 ^ 64) (ho : ρ.get (pfx ++ "o") = O.toUInt64) :
    (∀ k < 256, (run (copyOutS pfx A) ρ).cell A (O + k) = ρ.cell (pfx ++ "W") k &&& 0xFFF) ∧
    (∀ p, (p < O ∨ O + 256 ≤ p) → (run (copyOutS pfx A) ρ).cell A p = ρ.cell A p) ∧
    (∀ a, a ≠ A → (run (copyOutS pfx A) ρ).arr a = ρ.arr a) ∧
    (∀ y, y ≠ pfx ++ "s" → y ≠ pfx ++ "x" → (run (copyOutS pfx A) ρ).get y = ρ.get y) := by
  simp only [copyOutS, forR, run_loop]
  rw [show eval ρ (0 : Exp) = 0 from rfl, show eval ρ (cst 256) = (256 : Nat).toUInt64 from rfl,
    iters_const 256 (by decide)]
  let P : Nat → State → Prop := fun m τ =>
    (∀ k < m, τ.cell A (O + k) = ρ.cell (pfx ++ "W") k &&& 0xFFF) ∧
    (∀ p, (p < O ∨ O + m ≤ p) → τ.cell A p = ρ.cell A p) ∧
    (∀ a, a ≠ A → τ.arr a = ρ.arr a) ∧
    (∀ y, y ≠ pfx ++ "s" → y ≠ pfx ++ "x" → τ.get y = ρ.get y)
  have := runLoop_inv0 (run (copyBody pfx A)) (pfx ++ "s") 0 P 256 ρ
    ⟨fun k hk => absurd hk (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩ (by
      intro m hm τ ⟨p1, p2, p3, p4⟩
      generalize hτ1 : τ.set (pfx ++ "s") (0 + m.toUInt64) = τ1
      have hs1 : τ1.get (pfx ++ "s") = m.toUInt64 := by rw [← hτ1]; exact get_ctr _ _ _
      have ho1 : τ1.get (pfx ++ "o") = O.toUInt64 := by
        rw [← hτ1, State.get_set_ne _ _ _ _ (by nm), p4 _ (by nm) (by nm), ho]
      generalize hτ2 : τ1.set (pfx ++ "x") (τ1.load (pfx ++ "W") (eval τ1 (v (pfx ++ "s")))) = τ2
      generalize hτ3 : τ2.store A (eval τ2 (v (pfx ++ "o") + v (pfx ++ "s")))
        (eval τ2 (v (pfx ++ "x") &&& 0xFFF)) = τ3
      have hrun : run (copyBody pfx A) τ1 = τ3 := by rw [← hτ3, ← hτ2]; rfl
      rw [hrun]
      have g2 : ∀ y, y ≠ pfx ++ "x" → τ2.get y = τ1.get y := fun y hy => by
        rw [← hτ2, State.get_set_ne _ _ _ _ (Ne.symm hy)]
      have hx2 : τ2.get (pfx ++ "x") = ρ.cell (pfx ++ "W") m := by
        rw [← hτ2, State.get_set_self, State.load_eq_cell]
        simp only [v_def, eval]; rw [hs1, tn m (by omega), ← hτ1, State.cell_set]
        unfold State.cell; rw [p3 _ (Ne.symm hAW)]
      have hidx : (eval τ2 (v (pfx ++ "o") + v (pfx ++ "s"))).toNat = O + m := by
        simp only [v_def, Exp.add_def, eval, BinOp.apply]
        rw [g2 _ (by nm), g2 _ (by nm), ho1, hs1,
          toNat_add' _ _ (by rw [tn _ (by omega), tn _ (by omega)]; omega), tn _ (by omega),
          tn _ (by omega)]
      have hval : eval τ2 (v (pfx ++ "x") &&& 0xFFF) = ρ.cell (pfx ++ "W") m &&& 0xFFF := by
        simp only [v_def, Exp.and_def, eval, BinOp.apply]; rw [hx2]
      have c3 : ∀ p, τ3.cell A p =
          if p = O + m then ρ.cell (pfx ++ "W") m &&& 0xFFF else τ.cell A p := by
        intro p
        rw [← hτ3, State.cell_store_self, hidx, hval, ← hτ2, State.cell_set, ← hτ1, State.cell_set]
      refine ⟨fun k hk => ?_, fun p hp => ?_, fun a ha => ?_, fun y h1 h2 => ?_⟩
      · rw [c3]
        by_cases hkm : k = m
        · rw [if_pos' (by omega), hkm]
        · rw [if_neg' (by omega)]; exact p1 k (by omega)
      · rw [c3, if_neg' (by omega)]; exact p2 p (by omega)
      · rw [← hτ3, State.arr_store, if_neg' (Ne.symm ha), ← hτ2, State.arr_set, ← hτ1,
          State.arr_set]
        exact p3 a ha
      · rw [← hτ3, State.get_store, g2 y h2, ← hτ1, State.get_set_ne _ _ _ _ (Ne.symm h1)]
        exact p4 y h1 h2)
  exact this

theorem agood_copy (f : Nat → UInt8) (pfx : String) (A : Arr) (O : Nat) (ρc ρ : State)
    (hinv : CompInv f 10 (fun p => ρc.cell (pfx ++ "W") p))
    (hcp : ∀ k < 256, ρ.cell A (O + k) = ρc.cell (pfx ++ "W") k &&& 0xFFF) :
    AGood f A O ρ 560 := by
  intro c hc hq hl
  have hle := accF_le f c
  rw [hcp _ hl, (compInv_ten f _ hinv (accF f c) (by omega)).1 c hc hq rfl]
  obtain ⟨h1, h2, h3⟩ := slotW_acc f c hq hc
  rw [h1, word_and_fff _ _ (by omega) h3]

theorem bytesOf_push (σ σ2 : State) (B : Arr) (I J : Nat) (hI : I < 256) (hJ : J < 256)
    (h : ∀ p < 32, σ2.cell B p = σ.cell B p) (h32 : σ2.cell B 32 = J.toUInt64)
    (h33 : σ2.cell B 33 = I.toUInt64) :
    bytesOf σ2 B 0 34 = ((bytesOf σ B 0 32).push J.toUInt8).push I.toUInt8 := by
  apply ByteArray.ext
  apply Array.ext
  · simp [bytesOf, ByteArray.push]
  · intro p h1 h2
    simp only [bytesOf, ByteArray.push, Array.getElem_ofFn, Array.getElem_push, Nat.zero_add]
    simp only [Array.size_push, Array.size_ofFn]
    have hp : p < 34 := by simpa [bytesOf] using h1
    have t8 : ∀ n < 256, n.toUInt64.toUInt8 = n.toUInt8 := by decide +kernel
    by_cases hp32 : p < 32
    · rw [dif_pos (by omega), dif_pos hp32, h p hp32]
    · by_cases hp33 : p = 32
      · subst hp33; rw [dif_pos (by omega), dif_neg (by omega), h32, t8 J hJ]
      · rw [show p = 33 by omega, dif_neg (by omega), h33, t8 I hI]

theorem poly_of_full (m : KemSpec.Bytes) (A : Arr) (O : Nat) (ρ : State) (M : Nat)
    (hacc : 256 ≤ accF (strm (absorb 168 0x1F m)) M)
    (hfull : AFull (strm (absorb 168 0x1F m)) A O ρ) :
    polyOf ρ A O = sampleNTT m ∧ IsCoeffs ρ A O := by
  obtain ⟨hsz, hspec⟩ := sampleNTT_spec m M hacc
  have key : ∀ s < 256, (ρ.cell A (O + s)).toNat = (sampleNTT m)[s]! ∧
      (ρ.cell A (O + s)).toNat < q := by
    intro s hs
    obtain ⟨c, _, hq, hcs⟩ := exists_acc (strm (absorb 168 0x1F m)) M s (by omega)
    have h1 := hfull c hq (by omega)
    rw [hcs] at h1
    rw [h1, tn _ (by have := candF_lt (strm (absorb 168 0x1F m)) c; omega)]
    refine ⟨?_, hq⟩
    rw [← hcs, hspec c hq (by omega)]
  refine ⟨?_, fun i hi => (key i hi).2⟩
  apply Array.ext
  · rw [size_polyOf, hsz]
  · intro i h1 h2
    have hi : i < 256 := by rw [size_polyOf] at h1; exact h1
    rw [← getElem!_pos (sampleNTT m) i h2, ← (key i hi).1]
    simp [polyOf]

theorem lanesOf_congr {τ σ : State} {S : Arr} (h : τ.arr S = σ.arr S) : lanesOf τ S = lanesOf σ S := by
  unfold lanesOf State.cell; rw [h]

def entryVars (pfx : String) : List Var :=
  slotVars pfx ++ rareVars pfx ++ ["o", "c", "f", "n", "r", "s", "x", "y"].map (pfx ++ ·)

theorem o_eval : ∀ I < 4, ∀ J < 4, ∀ k ≤ 4,
    ((I.toUInt64 * k.toUInt64 + J.toUInt64) <<< (8 : UInt64) : UInt64) =
      (256 * (k * I + J)).toUInt64 := by decide +kernel

theorem run_entryS_eq (pfx : String) (k : Nat) (A : Arr) (σ : State) : run (entryS pfx k A) σ =
    run (rareS pfx A) (run (.declassify (pfx ++ "f") (ltBit (v (pfx ++ "c")) 256))
      (run (copyOutS pfx A) (run (compS pfx) (run (slotsS pfx) (run ((pfx ++ "c") ::= 0)
        (run ((pfx ++ "o") ::= ((v (pfx ++ "i") * cst k) + v (pfx ++ "j")) <<< 8)
          (run (KemImpl.MLKEM.xofAbsorbS (pfx ++ "h") (pfx ++ "S") (pfx ++ "B") 0 34)
            (run (st (pfx ++ "B") 33 (v (pfx ++ "i")))
              (run (st (pfx ++ "B") 32 (v (pfx ++ "j"))) σ))))))))) := by
  rw [show entryS pfx k A = block [st (pfx ++ "B") 32 (v (pfx ++ "j")),
    st (pfx ++ "B") 33 (v (pfx ++ "i")),
    KemImpl.MLKEM.xofAbsorbS (pfx ++ "h") (pfx ++ "S") (pfx ++ "B") 0 34,
    (pfx ++ "o") ::= ((v (pfx ++ "i") * cst k) + v (pfx ++ "j")) <<< 8,
    (pfx ++ "c") ::= 0, slotsS pfx, compS pfx, copyOutS pfx A,
    .declassify (pfx ++ "f") (ltBit (v (pfx ++ "c")) 256), rareS pfx A] from rfl]
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_nil]

/-- The rare branch, entered when fewer than 256 candidates were accepted among the first 560. -/
theorem run_rare (pfx : String) (A : Arr) (X : KemSpec.Keccak.Lanes) (O : Nat) (σ9 : State)
    (hN : GenMatrixNames pfx A) (hO1 : O + 256 < 2 ^ 64)
    (hacc : 256 ≤ accF (strm (keccakF X)) (112 * (5 + KemImpl.MLKEM.sampleFuel)))
    (hS : lanesOf σ9 (pfx ++ "S") = iterF 5 X) (hK : KTab pfx σ9)
    (hc : σ9.get (pfx ++ "c") = (accF (strm (keccakF X)) 560).toUInt64)
    (ho : σ9.get (pfx ++ "o") = O.toUInt64)
    (hf9 : σ9.get (pfx ++ "f") = if accF (strm (keccakF X)) 560 < 256 then 1 else 0)
    (hg9 : AGood (strm (keccakF X)) A O σ9 560) :
    AFull (strm (keccakF X)) A O (run (rareS pfx A) σ9) ∧
      (∀ p, (p < O ∨ O + 256 ≤ p) → (run (rareS pfx A) σ9).cell A p = σ9.cell A p) ∧
      (∀ a, a ≠ A → a ≠ pfx ++ "S" → a ≠ pfx ++ "C" → a ≠ pfx ++ "h" ++ "f" ++ "C" →
        a ≠ pfx ++ "h" ++ "f" ++ "B" → (run (rareS pfx A) σ9).arr a = σ9.arr a) ∧
      (∀ y, y ∉ rareVars pfx → (run (rareS pfx A) σ9).get y = σ9.get y) := by
  have hle := accF_le (strm (keccakF X)) 560
  unfold rareS
  by_cases hlt : accF (strm (keccakF X)) 560 < 256
  · rw [run_ifNZ_pos _ _ _ _ (by simp only [v_def, eval]; rw [hf9, if_pos' hlt]; decide)]
    rw [run_block_cons, run_block_cons, run_block_nil]
    generalize hσ10 : run (.declassify (pfx ++ "n") (v (pfx ++ "c"))) σ9 = σ10
    have e10 : σ10 = σ9.set (pfx ++ "n") (σ9.get (pfx ++ "c")) := by rw [← hσ10]; rfl
    have a10 : ∀ a, σ10.arr a = σ9.arr a := fun a => by rw [e10, State.arr_set]
    rw [show run (whlS pfx A) σ10 = runWhile (ltBit (v (pfx ++ "n")) 256) (run (rbodyS pfx A))
      KemImpl.MLKEM.sampleFuel σ10 from rfl]
    have hnR : pfx ++ "n" ∈ rareVars pfx := by simp [rareVars]
    obtain ⟨w1, w2, w3, w4⟩ := run_whl pfx A X O hN hO1
      KemImpl.MLKEM.sampleFuel 5 σ10 (by rw [show KemImpl.MLKEM.sampleFuel = 1024 from rfl]; omega)
      hacc (by rw [lanesOf_congr (a10 _), hS])
      (fun r hr => by rw [cell_eq_of_arr (a10 _)]; exact hK r hr)
      (by rw [e10, State.get_set_self, hc, show (112 * 5 : Nat) = 560 from rfl,
        Nat.min_eq_right (by omega)])
      (by rw [e10, State.get_set_ne _ _ _ _ (by nm), ho])
      (by
        rw [show (112 * 5 : Nat) = 560 from rfl]
        intro c hc hq hl; rw [cell_eq_of_arr (a10 _)]; exact hg9 c hc hq hl)
    refine ⟨w1, fun p hp => by rw [w2 p hp, cell_eq_of_arr (a10 _)],
      fun a h0 h1 h2 h3 h4 => by rw [w3 a h0 h1 h2 h3 h4, a10],
      fun y hy => by rw [w4 y hy, e10, State.get_set_ne _ _ _ _ (Ne.symm (ne_of_not_mem hy hnR))]⟩
  · rw [run_ifNZ_neg _ _ _ _ (by simp only [v_def, eval]; rw [hf9, if_neg' hlt])]
    exact ⟨aFull_of _ A O σ9 560 (by omega) hg9, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl,
      fun _ _ => rfl⟩

/-- One entry `Â[i, j]`. -/
theorem run_entry (pfx : String) (k : Nat) (A : Arr) (σ : State) (I J : Nat)
    (hN : GenMatrixNames pfx A) (hk : k ≤ 4) (hI : I < k) (hJ : J < k)
    (hi : σ.get (pfx ++ "i") = I.toUInt64) (hj : σ.get (pfx ++ "j") = J.toUInt64)
    (hK : KTab pfx σ) (hB : IsBytes σ (pfx ++ "B") 0 32)
    (hW : SampleWithin (KemImpl.MLKEM.sampleBlocks + KemImpl.MLKEM.sampleFuel)
      (((bytesOf σ (pfx ++ "B") 0 32).push J.toUInt8).push I.toUInt8)) :
    polyOf (run (entryS pfx k A) σ) A (256 * (k * I + J)) =
      sampleNTT (((bytesOf σ (pfx ++ "B") 0 32).push J.toUInt8).push I.toUInt8) ∧
    IsCoeffs (run (entryS pfx k A) σ) A (256 * (k * I + J)) ∧
    (∀ p, (p < 256 * (k * I + J) ∨ 256 * (k * I + J) + 256 ≤ p) →
      (run (entryS pfx k A) σ).cell A p = σ.cell A p) ∧
    (∀ a, a ≠ A → a ≠ pfx ++ "B" → a ≠ pfx ++ "S" → a ≠ pfx ++ "C" → a ≠ pfx ++ "W" →
      a ≠ pfx ++ "h" ++ "f" ++ "C" → a ≠ pfx ++ "h" ++ "f" ++ "B" →
      (run (entryS pfx k A) σ).arr a = σ.arr a) ∧
    (∀ p < 32, (run (entryS pfx k A) σ).cell (pfx ++ "B") p = σ.cell (pfx ++ "B") p) ∧
    KTab pfx (run (entryS pfx k A) σ) ∧
    (∀ y, y ∉ entryVars pfx → (run (entryS pfx k A) σ).get y = σ.get y) := by
  have hKI : k * I ≤ 4 * 3 := Nat.mul_le_mul hk (by omega)
  have hOv := o_eval I (by omega) J (by omega) k hk
  generalize hO : 256 * (k * I + J) = O at hOv ⊢
  have hO1 : O + 256 < 2 ^ 64 := by omega
  generalize hm : ((bytesOf σ (pfx ++ "B") 0 32).push J.toUInt8).push I.toUInt8 = m at hW ⊢
  have hsz : m.size = 34 := by rw [← hm]; simp [bytesOf, ByteArray.push, ByteArray.size]
  have hab := KemImpl.Correct.Xof.absorb_xofPre m (by omega)
  have hacc := sampleWithin_acc m _ hW
  rw [hab, show KemImpl.MLKEM.sampleBlocks = 5 from rfl] at hacc
  rw [run_entryS_eq]
  -- the two stores of `j, i` after `ρ`
  generalize hσ1 : run (st (pfx ++ "B") 32 (v (pfx ++ "j"))) σ = σ1
  generalize hσ2 : run (st (pfx ++ "B") 33 (v (pfx ++ "i"))) σ1 = σ2
  have e1 : σ1 = σ.store (pfx ++ "B") (eval σ (32 : Exp)) (σ.get (pfx ++ "j")) := by rw [← hσ1]; rfl
  have e2 : σ2 = σ1.store (pfx ++ "B") (eval σ1 (33 : Exp)) (σ1.get (pfx ++ "i")) := by
    rw [← hσ2]; rfl
  have g12 : ∀ y, σ2.get y = σ.get y := fun y => by rw [e2, e1, State.get_store, State.get_store]
  have a12 : ∀ a, a ≠ pfx ++ "B" → σ2.arr a = σ.arr a := fun a ha => by
    rw [e2, State.arr_store, if_neg' (Ne.symm ha), e1, State.arr_store, if_neg' (Ne.symm ha)]
  have cB1 : ∀ p, σ1.cell (pfx ++ "B") p = if p = 32 then J.toUInt64 else σ.cell (pfx ++ "B") p := by
    intro p; rw [e1, State.cell_store_self, show (eval σ (32 : Exp)).toNat = 32 from rfl, hj]
  have cB2 : ∀ p, σ2.cell (pfx ++ "B") p = if p = 33 then I.toUInt64 else σ1.cell (pfx ++ "B") p := by
    intro p
    rw [e2, State.cell_store_self, show (eval σ1 (33 : Exp)).toNat = 33 from rfl,
      show σ1.get (pfx ++ "i") = σ.get (pfx ++ "i") by rw [e1]; rfl, hi]
  have hB32 : ∀ p < 32, σ2.cell (pfx ++ "B") p = σ.cell (pfx ++ "B") p := fun p hp => by
    rw [cB2, if_neg' (by omega), cB1, if_neg' (by omega)]
  have hbm : bytesOf σ2 (pfx ++ "B") 0 34 = m := by
    rw [← hm]
    exact bytesOf_push σ σ2 _ I J (by omega) (by omega) hB32
      (by rw [cB2, if_neg' (by omega), cB1, if_pos' rfl])
      (by rw [cB2, if_pos' rfl])
  have hb2 : IsBytes σ2 (pfx ++ "B") 0 34 := by
    intro p hp
    rw [Nat.zero_add]
    by_cases hp32 : p < 32
    · rw [hB32 p hp32]; have := hB p hp32; rw [Nat.zero_add] at this; exact this
    · by_cases hp33 : p = 32
      · rw [cB2, if_neg' (by omega), cB1, if_pos' hp33, tn J (by omega)]; omega
      · rw [cB2, if_pos' (by omega), tn I (by omega)]; omega
  -- absorb
  obtain ⟨b1, b2, b3⟩ := KemImpl.Correct.Xof.run_xofAbsorbS (pfx ++ "h") (pfx ++ "S") (pfx ++ "B")
    0 34 σ2 (by intro y hy; simp [Exp.vars] at hy) (by decide)
    (by rw [show eval σ2 (0 : Exp) = 0 from rfl]; decide)
    (by rw [show (eval σ2 (0 : Exp)).toNat = 0 from rfl]; exact hb2)
  rw [show (eval σ2 (0 : Exp)).toNat = 0 from rfl, hbm] at b1
  generalize run (KemImpl.MLKEM.xofAbsorbS (pfx ++ "h") (pfx ++ "S") (pfx ++ "B") 0 34) σ2 = σ3
    at b1 b2 b3 ⊢
  -- `o` and `c`
  generalize hσ4 : run ((pfx ++ "o") ::= ((v (pfx ++ "i") * cst k) + v (pfx ++ "j")) <<< 8) σ3 = σ4
  generalize hσ5 : run ((pfx ++ "c") ::= 0) σ4 = σ5
  have ho4 : σ4.get (pfx ++ "o") = O.toUInt64 := by
    rw [← hσ4]
    show (σ3.set _ (eval σ3 _)).get _ = _
    rw [State.get_set_self]
    simp only [v_def, Exp.add_def, Exp.mul_def, Exp.shl_def, Exp.ofNat_def, cst, eval, BinOp.apply]
    rw [b3 _ (KemImpl.Correct.Xof.not_mem_xofVars_h pfx _ (by decide +kernel)),
      b3 _ (KemImpl.Correct.Xof.not_mem_xofVars_h pfx _ (by decide +kernel)), g12, g12, hi, hj]
    exact hOv
  have g45 : ∀ y, y ≠ pfx ++ "c" → y ≠ pfx ++ "o" → σ5.get y = σ3.get y := fun y h1 h2 => by
    rw [← hσ5, ← hσ4]
    show ((σ3.set _ _).set _ _).get _ = _
    rw [State.get_set_ne _ _ _ _ (Ne.symm h1), State.get_set_ne _ _ _ _ (Ne.symm h2)]
  have a35 : ∀ a, σ5.arr a = σ3.arr a := fun a => by
    rw [← hσ5, ← hσ4]; exact (State.arr_set _ _ _ _).trans (State.arr_set _ _ _ _)
  have ho5 : σ5.get (pfx ++ "o") = O.toUInt64 := by
    rw [← hσ5]; show (σ4.set _ _).get _ = _; rw [State.get_set_ne _ _ _ _ (by nm), ho4]
  have hc5 : σ5.get (pfx ++ "c") = 0 := by
    rw [← hσ5]; show (σ4.set _ _).get _ = _; rw [State.get_set_self]; rfl
  have hS5 : lanesOf σ5 (pfx ++ "S") = KemImpl.Correct.Xof.xofPre m := by
    rw [lanesOf_congr (a35 _), b1]
  have hK5 : KTab pfx σ5 := fun r hr => by
    rw [cell_eq_of_arr (a35 _), cell_eq_of_arr (b2 _ (by nm)), cell_eq_of_arr (a12 _ (by nm))]
    exact hK r hr
  clear hσ4 hσ5
  -- slots
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := run_slots pfx (KemImpl.Correct.Xof.xofPre m) σ5 hS5 hK5 hc5
  generalize run (slotsS pfx) σ5 = σ6 at s1 s2 s3 s4 s5 s6 ⊢
  -- compaction
  obtain ⟨m1, m2, m3⟩ := run_comp pfx _ σ6 s4
  generalize run (compS pfx) σ6 = σ7 at m1 m2 m3 ⊢
  have ho7 : σ7.get (pfx ++ "o") = O.toUInt64 := by
    rw [m3 _ (by nm) (by nm) (by nm) (by nm),
      s6 _ (by simp [slotVars, KemImpl.Correct.Xof.xofVars_pre, String.append_assoc] <;> decide +kernel), ho5]
  -- copy-out
  obtain ⟨k1, k2, k3, k4⟩ := run_copyOut pfx A σ7 O hN.nW hO1 ho7
  have hg8 := agood_copy _ pfx A O σ7 _ m1 k1
  generalize run (copyOutS pfx A) σ7 = σ8 at k1 k2 k3 k4 hg8 ⊢
  have hc8 : σ8.get (pfx ++ "c") = (accF (strm (keccakF (KemImpl.Correct.Xof.xofPre m))) 560).toUInt64 := by
    rw [k4 _ (by nm) (by nm), m3 _ (by nm) (by nm) (by nm) (by nm), s3]
  have hle := accF_le (strm (keccakF (KemImpl.Correct.Xof.xofPre m))) 560
  -- the flag
  generalize hσ9 : run (.declassify (pfx ++ "f") (ltBit (v (pfx ++ "c")) 256)) σ8 = σ9
  have e9 : σ9 = σ8.set (pfx ++ "f") (eval σ8 (ltBit (v (pfx ++ "c")) 256)) := by rw [← hσ9]; rfl
  have hf9 : σ9.get (pfx ++ "f") =
      if accF (strm (keccakF (KemImpl.Correct.Xof.xofPre m))) 560 < 256 then 1 else 0 := by
    rw [e9, State.get_set_self]
    exact eval_ltBit_nat σ8 _ _ 256 (by simp only [v_def, eval]; exact hc8) (by omega) (by decide)
  have a89 : ∀ a, σ9.arr a = σ8.arr a := fun a => by rw [e9, State.arr_set]
  have g89 : ∀ y, y ≠ pfx ++ "f" → σ9.get y = σ8.get y := fun y hy => by
    rw [e9, State.get_set_ne _ _ _ _ (Ne.symm hy)]
  have hg9 : AGood (strm (keccakF (KemImpl.Correct.Xof.xofPre m))) A O σ9 560 := fun c hc hq hl => by
    rw [cell_eq_of_arr (a89 _)]; exact hg8 c hc hq hl
  -- the rare branch
  have hfin := run_rare pfx A (KemImpl.Correct.Xof.xofPre m) O σ9 hN hO1 hacc
    (by rw [lanesOf_congr (a89 _), lanesOf_congr (k3 _ (Ne.symm hN.nS)),
      lanesOf_congr (m2 _ (by nm)), s1])
    (fun r hr => by
      rw [cell_eq_of_arr (a89 _), cell_eq_of_arr (k3 _ (Ne.symm hN.nfK)),
        cell_eq_of_arr (m2 _ (by nm))]
      exact s2 r hr)
    (by rw [g89 _ (by nm), hc8]) (by rw [g89 _ (by nm), k4 _ (by nm) (by nm), ho7]) hf9 hg9
  obtain ⟨f1, f2, f3, f4⟩ := hfin
  generalize run (rareS pfx A) σ9 = ρ at f1 f2 f3 f4 ⊢
  rw [← hab] at f1 hacc
  have hP := poly_of_full m A O ρ _ hacc f1
  -- arrays unchanged from σ to σ7, except the work arrays
  have hA7 : σ7.arr A = σ.arr A := by
    rw [m2 _ hN.nW, s5 _ hN.nS hN.nC hN.nW hN.nfC hN.nfB, a35, b2 _ hN.nS, a12 _ hN.nB]
  refine ⟨hP.1, hP.2, fun p hp => ?_, fun a h0 h1 h2 h3 h4 h5 h6 => ?_, fun p hp => ?_, fun r hr => ?_,
    fun y hy => ?_⟩
  · rw [f2 p hp, cell_eq_of_arr (a89 _), k2 p hp, cell_eq_of_arr hA7]
  · rw [f3 a h0 h2 h3 h5 h6, a89, k3 a h0, m2 a h4, s5 a h2 h3 h4 h5 h6, a35, b2 a h2, a12 a h1]
  · rw [cell_eq_of_arr (f3 _ (Ne.symm hN.nB) (by nm) (by nm) (by nm) (by nm)), cell_eq_of_arr (a89 _),
      cell_eq_of_arr (k3 _ (Ne.symm hN.nB)), cell_eq_of_arr (m2 _ (by nm)),
      cell_eq_of_arr (s5 _ (by nm) (by nm) (by nm) (by nm) (by nm)), cell_eq_of_arr (a35 _),
      cell_eq_of_arr (b2 _ (by nm)), hB32 p hp]
  · rw [cell_eq_of_arr (f3 _ (Ne.symm hN.nfK) (by nm) (by nm) (by nm) (by nm)), cell_eq_of_arr (a89 _),
      cell_eq_of_arr (k3 _ (Ne.symm hN.nfK)), cell_eq_of_arr (m2 _ (by nm))]
    exact s2 r hr
  · have hyS : y ∉ slotVars pfx := fun h => hy (List.mem_append_left _ (List.mem_append_left _ h))
    have hyR : y ∉ rareVars pfx := fun h => hy (List.mem_append_left _ (List.mem_append_right _ h))
    have hyX : y ∉ xofVars (pfx ++ "h") := fun h => hyS (List.mem_append_right _ h)
    have hy' : ∀ x ∈ ["o", "c", "f", "n", "r", "s", "x", "y"], y ≠ pfx ++ x := fun x hx =>
      ne_of_not_mem hy (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    rw [f4 y hyR, g89 y (hy' "f" (by simp)), k4 y (hy' "s" (by simp)) (hy' "x" (by simp)),
      m3 y (hy' "r" (by simp)) (hy' "s" (by simp)) (hy' "x" (by simp)) (hy' "y" (by simp)),
      s6 y hyS, g45 y (hy' "c" (by simp)) (hy' "o" (by simp)), b3 y hyX, g12]

end KemImpl.Correct.GenMat

-- ===== GMain =====
set_option linter.unusedSimpArgs false

namespace KemImpl.Correct.GenMat
open CT KemSpec.MLKEM
open KemImpl.MLKEM (cst xofVars keccakTablesS copyS Loc genMatrixS sampleFuel
  sampleBlocks)
open KemSpec.Keccak (roundConstant)
open KemImpl.Correct.Xof (cell_eq_of_arr)

theorem mem_wa_head {a : Arr} {s : Stmt} (ss : List Stmt) (h : a ∈ s.wa) :
    a ∈ (block (s :: ss)).wa := by
  cases ss with
  | nil => exact h
  | cons t ts => exact List.mem_append_left _ h

theorem mem_wa_tail {a : Arr} (s t : Stmt) (ts : List Stmt) (h : a ∈ (block (t :: ts)).wa) :
    a ∈ (block (s :: t :: ts)).wa := List.mem_append_right _ h

theorem mem_wv_head {x : Var} {s : Stmt} (ss : List Stmt) (h : x ∈ s.wv) :
    x ∈ (block (s :: ss)).wv := by
  cases ss with
  | nil => exact h
  | cons t ts => exact List.mem_append_left _ h

theorem mem_wv_tail {x : Var} (s t : Stmt) (ts : List Stmt) (h : x ∈ (block (t :: ts)).wv) :
    x ∈ (block (s :: t :: ts)).wv := List.mem_append_right _ h

theorem hfK_mem (pfx : String) (k : Nat) (rho : Loc) (A : Arr) :
    pfx ++ "h" ++ "f" ++ "K" ∈ (genMatrixS pfx k rho A).wa := by
  rw [genMatrixS_eq]
  apply mem_wa_head
  unfold keccakTablesS KemImpl.MLKEM.tableS
  rw [show List.range 24 = 0 :: List.range' 1 23 from rfl, List.map_cons]
  apply mem_wa_head
  simp [st, Stmt.wa]

theorem B_mem (pfx : String) (k : Nat) (rho : Loc) (A : Arr) :
    pfx ++ "B" ∈ (genMatrixS pfx k rho A).wa := by
  rw [genMatrixS_eq]
  apply mem_wa_tail
  apply mem_wa_head
  simp [copyS, forR, block, Stmt.wa, st, ld]

theorem pi_mem (pfx : String) (k : Nat) (rho : Loc) (A : Arr) :
    pfx ++ "p" ++ "i" ∈ (genMatrixS pfx k rho A).wv := by
  rw [genMatrixS_eq]
  apply mem_wv_tail
  apply mem_wv_head
  simp [copyS, forR, block, Stmt.wv, st, ld]

theorem px_mem (pfx : String) (k : Nat) (rho : Loc) (A : Arr) :
    pfx ++ "p" ++ "x" ∈ (genMatrixS pfx k rho A).wv := by
  rw [genMatrixS_eq]
  apply mem_wv_tail
  apply mem_wv_head
  simp [copyS, forR, block, Stmt.wv, st, ld]

theorem polyOf_congr {τ σ : State} {A : Arr} {O : Nat}
    (h : ∀ i < 256, τ.cell A (O + i) = σ.cell A (O + i)) : polyOf τ A O = polyOf σ A O := by
  unfold polyOf; congr 1; funext i; rw [h i.val i.isLt]

theorem isCoeffs_congr {τ σ : State} {A : Arr} {O : Nat}
    (h : ∀ i < 256, τ.cell A (O + i) = σ.cell A (O + i)) (hc : IsCoeffs σ A O) : IsCoeffs τ A O :=
  fun i hi => by rw [h i hi]; exact hc i hi

theorem bytesOf_congr {τ σ : State} {A : Arr} {o n : Nat}
    (h : ∀ i < n, τ.cell A (o + i) = σ.cell A (o + i)) : bytesOf τ A o n = bytesOf σ A o n := by
  unfold bytesOf; congr 2; funext i; rw [h i.val i.isLt]

theorem ij_not_mem (pfx : String) : pfx ++ "i" ∉ entryVars pfx ∧ pfx ++ "j" ∉ entryVars pfx := by
  constructor <;> simp [entryVars, slotVars, rareVars, KemImpl.Correct.Xof.xofVars_pre,
    String.append_assoc] <;> decide +kernel

/-- `Â[I, J]` is in place in `τ`. -/
def Good (k : Nat) (A : Arr) (R : KemSpec.Bytes) (I J : Nat) (τ : State) : Prop :=
  polyOf τ A (256 * (k * I + J)) = sampleNTT ((R.push J.toUInt8).push I.toUInt8) ∧
    IsCoeffs τ A (256 * (k * I + J))

theorem good_frame (k : Nat) (A : Arr) (R : KemSpec.Bytes) (I J : Nat) (τ τ' : State) (O : Nat)
    (hd : 256 * (k * I + J) + 256 ≤ O)
    (hf : ∀ p, (p < O ∨ O + 256 ≤ p) → τ'.cell A p = τ.cell A p) (hg : Good k A R I J τ) :
    Good k A R I J τ' := by
  have h : ∀ i < 256, τ'.cell A (256 * (k * I + J) + i) = τ.cell A (256 * (k * I + J) + i) :=
    fun i hi => hf _ (Or.inl (by omega))
  exact ⟨by rw [polyOf_congr h]; exact hg.1, isCoeffs_congr h hg.2⟩

theorem good_set (k : Nat) (A : Arr) (R : KemSpec.Bytes) (I J : Nat) (τ : State) (x : Var) (w : Word)
    (hg : Good k A R I J τ) : Good k A R I J (τ.set x w) := by
  have h : ∀ i < 256, (τ.set x w).cell A (256 * (k * I + J) + i) = τ.cell A (256 * (k * I + J) + i) :=
    fun i _ => State.cell_set _ _ _ _ _
  exact ⟨by rw [polyOf_congr h]; exact hg.1, isCoeffs_congr h hg.2⟩

/-- The two loops over the entries. -/
theorem run_entries (pfx : String) (k : Nat) (A : Arr) (ρ0 : State) (R : KemSpec.Bytes)
    (hN : GenMatrixNames pfx A) (hk : k ≤ 4)
    (hR : bytesOf ρ0 (pfx ++ "B") 0 32 = R) (hB : IsBytes ρ0 (pfx ++ "B") 0 32) (hK : KTab pfx ρ0)
    (hW : MatrixWithin (sampleBlocks + sampleFuel) k R) :
    ∀ I < k, ∀ J < k,
      Good k A R I J (run (forR (pfx ++ "i") 0 (cst k) (forR (pfx ++ "j") 0 (cst k) (entryS pfx k A))) ρ0) := by
  have hij := ij_not_mem pfx
  let Inv : State → Prop := fun τ => (∀ p < 32, τ.cell (pfx ++ "B") p = ρ0.cell (pfx ++ "B") p) ∧ KTab pfx τ
  have hloop : ∀ (b : Stmt) (x : Var) (τ : State),
      run (forR x 0 (cst k) b) τ = runLoop (run b) x 0 k 0 τ := fun b x τ => by
    rw [show forR x 0 (cst k) b = .loop x 0 (cst k) b from rfl, run_loop,
      show eval τ (0 : Exp) = 0 from rfl, show eval τ (cst k) = k.toUInt64 from rfl,
      iters_const k (by omega)]
  rw [hloop]
  let P : Nat → State → Prop := fun m τ => (∀ I < m, ∀ J < k, Good k A R I J τ) ∧ Inv τ
  have := runLoop_inv0 (run (forR (pfx ++ "j") 0 (cst k) (entryS pfx k A))) (pfx ++ "i") 0 P k ρ0
    ⟨fun I hI => absurd hI (Nat.not_lt_zero _), fun _ _ => rfl, hK⟩ (by
      intro m hm τ ⟨p1, p2, p3⟩
      rw [hloop]
      let Q : Nat → State → Prop := fun m' ρ =>
        (∀ I < m, ∀ J < k, Good k A R I J ρ) ∧ (∀ J < m', Good k A R m J ρ) ∧ Inv ρ ∧
          ρ.get (pfx ++ "i") = m.toUInt64
      have := runLoop_inv0 (run (entryS pfx k A)) (pfx ++ "j") 0 Q k
        (τ.set (pfx ++ "i") (0 + m.toUInt64))
        ⟨fun I hI J hJ => good_set _ _ _ _ _ _ _ _ (p1 I hI J hJ), fun J hJ => absurd hJ (Nat.not_lt_zero _),
          ⟨fun p hp => by rw [State.cell_set]; exact p2 p hp,
            fun r hr => by rw [State.cell_set]; exact p3 r hr⟩, get_ctr _ _ _⟩ (by
          intro m' hm' ρ ⟨q1, q2, ⟨q3, q4⟩, q5⟩
          have hBρ : ∀ p < 32, (ρ.set (pfx ++ "j") (0 + m'.toUInt64)).cell (pfx ++ "B") p =
              ρ0.cell (pfx ++ "B") p := fun p hp => by rw [State.cell_set]; exact q3 p hp
          have hR' : bytesOf (ρ.set (pfx ++ "j") (0 + m'.toUInt64)) (pfx ++ "B") 0 32 = R := by
            rw [← hR]; exact bytesOf_congr (fun i hi => by rw [Nat.zero_add]; exact hBρ i hi)
          obtain ⟨e1, e2, e3, -, e5, e6, e7⟩ := run_entry pfx k A (ρ.set (pfx ++ "j") (0 + m'.toUInt64))
            m m' hN hk hm hm' (by rw [State.get_set_ne _ _ _ _ (by nm), q5]) (get_ctr _ _ _)
            (fun r hr => by rw [State.cell_set]; exact q4 r hr)
            (fun p hp => by rw [Nat.zero_add, hBρ p hp]; have := hB p hp; rw [Nat.zero_add] at this; exact this)
            (by rw [hR']; exact hW m hm m' hm')
          rw [hR'] at e1
          have hKm : k * (m + 1) ≤ k * k := Nat.mul_le_mul_left k hm
          rw [Nat.mul_succ] at hKm
          refine ⟨fun I hI J hJ => ?_, fun J hJ => ?_, ⟨fun p hp => by rw [e5 p hp]; exact hBρ p hp, e6⟩, ?_⟩
          · have hIm : k * (I + 1) ≤ k * m := Nat.mul_le_mul_left k hI
            rw [Nat.mul_succ] at hIm
            refine good_frame k A R I J _ _ (256 * (k * m + m')) (by omega) e3 ?_
            exact good_set _ _ _ _ _ _ _ _ (q1 I hI J hJ)
          · by_cases hJm : J = m'
            · subst hJm; exact ⟨e1, e2⟩
            · refine good_frame k A R m J _ _ (256 * (k * m + m')) (by omega) e3 ?_
              exact good_set _ _ _ _ _ _ _ _ (q2 J (by omega))
          · rw [e7 _ hij.1, State.get_set_ne _ _ _ _ (by nm), q5])
      obtain ⟨r1, r2, r3, -⟩ := this
      refine ⟨fun I hI J hJ => ?_, r3⟩
      by_cases hIm : I = m
      · subst hIm; exact r2 J hJ
      · exact r1 I (by omega) J hJ)
  exact this.1

end KemImpl.Correct.GenMat

namespace KemImpl.Correct
open CT KemSpec.MLKEM GenMat
open KemImpl.MLKEM (cst keccakTablesS copyS Loc genMatrixS sampleFuel sampleBlocks)
open KemImpl.Correct.Xof (cell_eq_of_arr)

/-- The contract of `genMatrixS`. -/
theorem genMatrixOK (pfx : String) (k : Nat) (A : Arr) (hk : 1 ≤ k ∧ k ≤ 4)
    (hn : GenMatrixNames pfx A) : GenMatrixOK pfx k A := by
  intro rho σ hwa hwv hbase hbytes hmw i hi j hj
  have nK : rho.arr ≠ pfx ++ "h" ++ "f" ++ "K" := fun h => hwa (h ▸ hfK_mem pfx k rho A)
  have nB : rho.arr ≠ pfx ++ "B" := fun h => hwa (h ▸ B_mem pfx k rho A)
  have hcn : Codec.CopyNames (pfx ++ "p") ⟨pfx ++ "B", 0⟩ rho :=
    ⟨Ne.symm nB, fun h => hwv _ h (pi_mem pfx k rho A), by simp [Exp.vars],
      fun h => hwv _ h (px_mem pfx k rho A), by simp [Exp.vars]⟩
  rw [genMatrixS_eq, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  obtain ⟨t1, -, t3, t4⟩ := Xof.run_keccakTablesS (pfx ++ "h" ++ "f") σ
  generalize run (keccakTablesS (pfx ++ "h" ++ "f")) σ = σa at t1 t3 t4 ⊢
  have hba : Loc.base σa rho = Loc.base σ rho := by
    unfold Loc.base; rw [eval_congr σ σa _ (fun y _ => t4 y)]
  have hra : ∀ p, σa.cell rho.arr p = σ.cell rho.arr p := fun p => cell_eq_of_arr (t3 _ nK) p
  obtain ⟨c1, c2, -, c4⟩ := Codec.run_copyS (pfx ++ "p") ⟨pfx ++ "B", 0⟩ rho 32 hcn σa
    (by rw [hba]; exact hbase)
    (by rw [show Loc.base σa ⟨pfx ++ "B", 0⟩ = 0 from rfl]; decide)
  rw [show Loc.base σa ⟨pfx ++ "B", 0⟩ = 0 from rfl, hba,
    GenMat.bytesOf_congr (fun i _ => hra _)] at c2
  rw [show Loc.base σa ⟨pfx ++ "B", 0⟩ = 0 from rfl, hba] at c1
  generalize run (copyS (pfx ++ "p") ⟨pfx ++ "B", 0⟩ rho 32) σa = ρ0 at c1 c2 c4 ⊢
  exact run_entries pfx k A ρ0 _ hn hk.2 c2
    (fun p hp => by rw [c1 p hp, hra]; exact hbytes p hp)
    (fun r hr => by rw [cell_eq_of_arr (c4 _ (by nm))]; exact t1 r hr) hmw i hi j hj

end KemImpl.Correct

/-! ## The name facts at the five call sites -/

example : KemImpl.Correct.GenMatrixNames ("MK" ++ "a") ("MK" ++ "A") := by
  (repeat' constructor) <;> decide +kernel
example : KemImpl.Correct.GenMatrixNames ("ME" ++ "a") ("ME" ++ "A") := by
  (repeat' constructor) <;> decide +kernel
example : KemImpl.Correct.GenMatrixNames ("MkK" ++ "a") ("MkK" ++ "A") := by
  (repeat' constructor) <;> decide +kernel
example : KemImpl.Correct.GenMatrixNames ("MeE" ++ "a") ("MeE" ++ "A") := by
  (repeat' constructor) <;> decide +kernel
example : KemImpl.Correct.GenMatrixNames ("MdE" ++ "a") ("MdE" ++ "A") := by
  (repeat' constructor) <;> decide +kernel
