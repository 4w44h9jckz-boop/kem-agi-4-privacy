import Fips203x.Poly

/-!
# The NTT and its inverse

Our Algorithms 9 and 10 are seven layers of butterflies (`KemImpl.Correct.PolyProof.ntt_eq_layers`,
`nttInv_eq_layers`); the note's are seven `layer`s (`NTT_eq`, `NTTinv_eq`). A layer of either computes
each entry from two entries of its input, so the two are compared entry by entry.
-/

namespace Fips203x
open Standards Standards.Fips203
open KemSpec.MLKEM (ntt nttInv zetaPow bitRev7)
open KemImpl.Correct.PolyProof (bfF blockF layerF nttL ibfF iblockF ilayerF invL)

/-- A butterfly on entries `j` and `j + len` with the maps `lo` and `hi`. -/
def bfG (len : Nat) (lo hi : Nat → Nat → Nat) (f : Array Nat) (j : Nat) : Array Nat :=
  (f.set! j (lo f[j]! f[j + len]!)).set! (j + len) (hi f[j]! f[j + len]!)

def blockG (len : Nat) (lo hi : Nat → Nat → Nat) (start : Nat) (f : Array Nat) : Array Nat :=
  (List.range' start len).foldl (bfG len lo hi) f

def layerG (len : Nat) (lo hi : Nat → Nat → Nat → Nat) (f : Array Nat) : Array Nat :=
  (List.range (128 / len)).foldl (fun g b => blockG len (lo b) (hi b) (2 * len * b) g) f

theorem getElem!_set! (f : Array Nat) (i x c : Nat) (hc : c < f.size) :
    (f.set! i x)[c]! = if i = c then x else f[c]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos _ c (by simpa using hc), Array.getElem_setIfInBounds hc,
    getElem!_pos f c hc]

theorem size_set! (f : Array Nat) (i x : Nat) : (f.set! i x).size = f.size := by
  simp [Array.set!_eq_setIfInBounds]

theorem size_bfG (len : Nat) (lo hi : Nat → Nat → Nat) (f : Array Nat) (j : Nat) :
    (bfG len lo hi f j).size = f.size := by simp [bfG]

theorem size_blockG (len : Nat) (lo hi : Nat → Nat → Nat) (start : Nat) (f : Array Nat) :
    (blockG len lo hi start f).size = f.size := by
  unfold blockG
  induction (List.range' start len) generalizing f with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; rw [ih, size_bfG]

theorem size_layerG (len : Nat) (lo hi : Nat → Nat → Nat → Nat) (f : Array Nat) :
    (layerG len lo hi f).size = f.size := by
  unfold layerG
  induction (List.range (128 / len)) generalizing f with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; rw [ih, size_blockG]

theorem getElem_bfG (len : Nat) (lo hi : Nat → Nat → Nat) (f : Array Nat) (j c : Nat) (hl : 0 < len)
    (hs : f.size = 256) (hc : c < 256) (_hj : j + len < 256) :
    (bfG len lo hi f j)[c]! = if c = j then lo f[j]! f[j + len]!
      else if c = j + len then hi f[j]! f[j + len]! else f[c]! := by
  unfold bfG
  rw [getElem!_set! _ _ _ _ (by rw [size_set!]; omega), getElem!_set! _ _ _ _ (by omega)]
  by_cases h1 : c = j
  · rw [ite_no (show ¬(j + len = c) by omega), ite_yes (show j = c by omega), ite_yes h1]
  · by_cases h2 : c = j + len
    · rw [ite_yes (show j + len = c by omega), ite_no h1, ite_yes h2]
    · rw [ite_no (show ¬(j + len = c) by omega), ite_no (show ¬(j = c) by omega), ite_no h1, ite_no h2]

/-- The entries of a block of butterflies. -/
theorem getElem_blockG (len : Nat) (lo hi : Nat → Nat → Nat) (start : Nat) (f : Array Nat) (c : Nat)
    (hl : 0 < len) (hs : f.size = 256) (hb : start + 2 * len ≤ 256) (hc : c < 256) :
    (blockG len lo hi start f)[c]! =
      if start ≤ c ∧ c < start + len then lo f[c]! f[c + len]!
      else if start + len ≤ c ∧ c < start + 2 * len then hi f[c - len]! f[c]! else f[c]! := by
  have key : ∀ n ≤ len, ((List.range' start n).foldl (bfG len lo hi) f).size = 256 ∧
      ∀ c < 256, ((List.range' start n).foldl (bfG len lo hi) f)[c]! =
        if start ≤ c ∧ c < start + n then lo f[c]! f[c + len]!
        else if start + len ≤ c ∧ c < start + len + n then hi f[c - len]! f[c]! else f[c]! := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨hs, fun c _ => ?_⟩
      simp only [List.range'_zero, List.foldl_nil]
      rw [ite_no (by omega), ite_no (by omega)]
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
      refine ⟨by rw [size_bfG, ih1], fun c hc => ?_⟩
      rw [getElem_bfG _ _ _ _ _ _ hl ih1 hc (by omega), ih2 _ (by omega), ih2 _ (by omega), ih2 _ hc]
      rw [ite_no (show ¬(start ≤ start + n ∧ start + n < start + n) by omega),
        ite_no (show ¬(start + len ≤ start + n ∧ start + n < start + len + n) by omega),
        ite_no (show ¬(start ≤ start + n + len ∧ start + n + len < start + n) by omega),
        ite_no (show ¬(start + len ≤ start + n + len ∧ start + n + len < start + len + n) by omega)]
      have A : (start ≤ c ∧ c < start + (n + 1)) ↔ (c = start + n ∨ (start ≤ c ∧ c < start + n)) := by omega
      have B : (start + len ≤ c ∧ c < start + len + (n + 1)) ↔
          (c = start + n + len ∨ (start + len ≤ c ∧ c < start + len + n)) := by omega
      by_cases h1 : c = start + n
      · subst h1; rw [ite_yes rfl, ite_yes (A.2 (Or.inl rfl))]
      · rw [ite_no h1]
        by_cases h2 : c = start + n + len
        · subst h2
          rw [ite_yes rfl, ite_no (show ¬(start ≤ start + n + len ∧ start + n + len < start + (n + 1)) by omega),
            ite_yes (B.2 (Or.inl rfl)), show start + n + len - len = start + n by omega]
        · rw [ite_no h2]
          by_cases h3 : start ≤ c ∧ c < start + n
          · rw [ite_yes h3, ite_yes (A.2 (Or.inr h3))]
          · rw [ite_no h3, ite_no (show ¬(start ≤ c ∧ c < start + (n + 1)) by omega)]
            by_cases h4 : start + len ≤ c ∧ c < start + len + n
            · rw [ite_yes h4, ite_yes (B.2 (Or.inr h4))]
            · rw [ite_no h4, ite_no (show ¬(start + len ≤ c ∧ c < start + len + (n + 1)) by omega)]
  rw [blockG, (key len (Nat.le_refl _)).2 c hc, Nat.two_mul, Nat.add_assoc]

theorem two_len_mul_div (len b c : Nat) (hl : 0 < len) (h1 : 2 * len * b ≤ c) (h2 : c < 2 * len * b + 2 * len) :
    c / (2 * len) = b ∧ c % (2 * len) = c - 2 * len * b := by
  have hp : 0 < 2 * len := by omega
  have e : c = (c - 2 * len * b) + 2 * len * b := by omega
  have hlt : c - 2 * len * b < 2 * len := by omega
  constructor
  · rw [e, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    omega

/-- The entries of a layer: block `c / (2 len)` computes entry `c`. -/
theorem getElem_layerG (len : Nat) (lo hi : Nat → Nat → Nat → Nat) (f : Array Nat) (c : Nat)
    (hl : 0 < len) (hd : 2 * len * (128 / len) = 256) (hs : f.size = 256) (hc : c < 256) :
    (layerG len lo hi f)[c]! =
      if c % (2 * len) < len then lo (c / (2 * len)) f[c]! f[c + len]!
      else hi (c / (2 * len)) f[c - len]! f[c]! := by
  have key : ∀ n ≤ 128 / len,
      ((List.range n).foldl (fun g b => blockG len (lo b) (hi b) (2 * len * b) g) f).size = 256 ∧
      ∀ c < 256, ((List.range n).foldl (fun g b => blockG len (lo b) (hi b) (2 * len * b) g) f)[c]! =
        if c < 2 * len * n then
          (if c % (2 * len) < len then lo (c / (2 * len)) f[c]! f[c + len]!
            else hi (c / (2 * len)) f[c - len]! f[c]!)
        else f[c]! := by
    intro n
    induction n with
    | zero => intro _; exact ⟨hs, fun c _ => by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hn2 : 2 * len * (n + 1) ≤ 256 := by
        rw [← hd]; exact Nat.mul_le_mul_left _ hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [size_blockG, ih1], fun c hc => ?_⟩
      have e : 2 * len * (n + 1) = 2 * len * n + 2 * len := by rw [Nat.mul_add, Nat.mul_one]
      rw [getElem_blockG _ _ _ _ _ _ hl ih1 (by omega) hc]
      by_cases h1 : 2 * len * n ≤ c ∧ c < 2 * len * n + len
      · obtain ⟨e1, e2⟩ := two_len_mul_div len n c hl (by omega) (by omega)
        rw [ite_yes h1, ih2 _ hc, ih2 _ (by omega), ite_no (show ¬(c < 2 * len * n) by omega),
          ite_no (show ¬(c + len < 2 * len * n) by omega), ite_yes (show c < 2 * len * (n + 1) by omega),
          ite_yes (show c % (2 * len) < len by omega), e1]
      · rw [ite_no h1]
        by_cases h2 : 2 * len * n + len ≤ c ∧ c < 2 * len * n + 2 * len
        · obtain ⟨e1, e2⟩ := two_len_mul_div len n c hl (by omega) (by omega)
          rw [ite_yes h2, ih2 _ hc, ih2 _ (by omega), ite_no (show ¬(c - len < 2 * len * n) by omega),
            ite_no (show ¬(c < 2 * len * n) by omega), ite_yes (show c < 2 * len * (n + 1) by omega),
            ite_no (show ¬(c % (2 * len) < len) by omega), e1]
        · rw [ite_no h2, ih2 _ hc]
          by_cases h3 : c < 2 * len * n
          · rw [ite_yes h3, ite_yes (show c < 2 * len * (n + 1) by omega)]
          · rw [ite_no h3, ite_no (show ¬(c < 2 * len * (n + 1)) by omega)]
  rw [layerG, (key _ (Nat.le_refl _)).2 c hc, hd, ite_yes hc]

theorem getElem!_set!_ne (f : Array Nat) (i x c : Nat) (h : i ≠ c) : (f.set! i x)[c]! = f[c]! := by
  by_cases hc : c < f.size
  · rw [getElem!_set! _ _ _ _ hc, ite_no h]
  · rw [getElem!_neg (f.set! i x) c (by rw [size_set!]; exact hc), getElem!_neg f c hc]

theorem bfF_eq (z len : Nat) (hl : 0 < len) :
    bfF z len = bfG len (fun x y => (x + z * y % KemSpec.MLKEM.q) % KemSpec.MLKEM.q)
      (fun x y => (x + KemSpec.MLKEM.q - z * y % KemSpec.MLKEM.q) % KemSpec.MLKEM.q) := by
  funext f j
  unfold bfF bfG
  rw [getElem!_set!_ne _ _ _ _ (by omega)]
  simp only [Array.set!_eq_setIfInBounds]
  exact Array.setIfInBounds_comm _ _ (by omega)

theorem ibfF_eq (z len : Nat) (hl : 0 < len) :
    ibfF z len = bfG len (fun x y => (x + y) % KemSpec.MLKEM.q)
      (fun x y => z * (y + KemSpec.MLKEM.q - x) % KemSpec.MLKEM.q) := by
  funext f j
  unfold ibfF bfG
  rw [getElem!_set!_ne _ _ _ _ (by omega)]

theorem layerF_eq (len i0 : Nat) (hl : 0 < len) :
    layerF len i0 = layerG len
      (fun b x y => (x + zetaPow (bitRev7 (i0 + b)) * y % KemSpec.MLKEM.q) % KemSpec.MLKEM.q)
      (fun b x y => (x + KemSpec.MLKEM.q - zetaPow (bitRev7 (i0 + b)) * y % KemSpec.MLKEM.q) % KemSpec.MLKEM.q) := by
  funext f
  unfold layerF layerG blockF blockG
  simp only [bfF_eq _ _ hl]

theorem ilayerF_eq (len i0 : Nat) (hl : 0 < len) :
    ilayerF len i0 = layerG len (fun _ x y => (x + y) % KemSpec.MLKEM.q)
      (fun b x y => zetaPow (bitRev7 (i0 - b)) * (y + KemSpec.MLKEM.q - x) % KemSpec.MLKEM.q) := by
  funext f
  unfold ilayerF layerG iblockF blockG
  simp only [ibfF_eq _ _ hl]

/-- The lengths of the layers. -/
def Len (len : Nat) : Prop := len = 2 ∨ len = 4 ∨ len = 8 ∨ len = 16 ∨ len = 32 ∨ len = 64 ∨ len = 128

theorem len_facts (len : Nat) (hl : Len len) : 0 < len ∧ 2 * len * (128 / len) = 256 ∧
    256 / len = 2 * (128 / len) ∧ 2 * (128 / len) ≤ 128 ∧
    ∀ c < 256, c / (2 * len) < 128 / len ∧ (c % (2 * len) < len → c + len < 256) ∧
      (¬ c % (2 * len) < len → len ≤ c) := by
  unfold Len at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, fun c hc => ⟨by omega, fun h => by omega, fun h => by omega⟩⟩

/-- One layer of Algorithm 9 is the note's `forward`. -/
theorem pq_layerF (len i0 : Nat) (hl : Len len) (hi : i0 = 128 / len) (f : Array Nat) (hs : f.size = 256) :
    pq (layerF len i0 f) = forward (pq f) len := by
  obtain ⟨hl0, hd, h1, h2, hc⟩ := len_facts len hl
  ext c hc' : 1
  rw [getElem_pm, layerF_eq _ _ hl0, getElem_layerG _ _ _ _ _ hl0 hd hs hc', forward, layer,
    Vector.getElem_ofFn]
  subst hi
  obtain ⟨h3, h4, h5⟩ := hc c hc'
  split
  · rename_i h
    rw [entry_eq (pq f) c hc', entry_eq (pq f) (c + len) (h4 h), getElem_pm, getElem_pm, q_eq, ofNat_mod,
      ofNat_add, ofNat_mod, ofNat_mul, zetaPow_zeta ⟨_, by omega⟩]
  · rename_i h
    rw [entry_eq (pq f) (c - len) (by omega), entry_eq (pq f) c hc', getElem_pm, getElem_pm, q_eq, ofNat_mod,
      ofNat_sub _ _ (Nat.le_of_lt (Nat.mod_lt _ (by decide))), ofNat_mod, ofNat_mul, zetaPow_zeta ⟨_, by omega⟩]

theorem size_layerF (len i0 : Nat) (hl : 0 < len) (f : Array Nat) : (layerF len i0 f).size = f.size := by
  rw [layerF_eq _ _ hl, size_layerG]

/-- Algorithm 9 is the note's. -/
theorem pq_ntt (f : Array Nat) (hs : f.size = 256) : pq (ntt f) = NTT (pq f) := by
  rw [KemImpl.Correct.PolyProof.ntt_eq_layers, KemImpl.Correct.PolyProof.nttL7, NTT_eq]
  simp only [List.foldl_cons, List.foldl_nil]
  have L : ∀ len, Len len → 0 < len := fun len hl => (len_facts len hl).1
  rw [pq_layerF 2 64 (by unfold Len; omega) rfl _ (by simp (disch := decide) only [size_layerF, hs]),
    pq_layerF 4 32 (by unfold Len; omega) rfl _ (by simp (disch := decide) only [size_layerF, hs]),
    pq_layerF 8 16 (by unfold Len; omega) rfl _ (by simp (disch := decide) only [size_layerF, hs]),
    pq_layerF 16 8 (by unfold Len; omega) rfl _ (by simp (disch := decide) only [size_layerF, hs]),
    pq_layerF 32 4 (by unfold Len; omega) rfl _ (by simp (disch := decide) only [size_layerF, hs]),
    pq_layerF 64 2 (by unfold Len; omega) rfl _ (by simp (disch := decide) only [size_layerF, hs]),
    pq_layerF 128 1 (by unfold Len; omega) rfl _ hs]

/-- Our polynomial has 256 entries, each below `q`. -/
def Canon (f : Array Nat) : Prop := f.size = 256 ∧ ∀ c < 256, f[c]! < q

/-- One layer of Algorithm 10 is the note's `backward`, on a canonical input. -/
theorem pq_ilayerF (len i0 : Nat) (hl : Len len) (hi : i0 = 256 / len - 1) (f : Array Nat) (hf : Canon f) :
    pq (ilayerF len i0 f) = backward (pq f) len ∧ Canon (ilayerF len i0 f) := by
  obtain ⟨hl0, hd, h1, h2, hc⟩ := len_facts len hl
  obtain ⟨hs, hlt⟩ := hf
  refine ⟨?_, ⟨by rw [ilayerF_eq _ _ hl0, size_layerG, hs], fun c hc' => ?_⟩⟩
  · ext c hc' : 1
    rw [getElem_pm, ilayerF_eq _ _ hl0, getElem_layerG _ _ _ _ _ hl0 hd hs hc', backward, layer,
      Vector.getElem_ofFn]
    subst hi
    obtain ⟨h3, h4, h5⟩ := hc c hc'
    split
    · rename_i h
      rw [entry_eq (pq f) c hc', entry_eq (pq f) (c + len) (h4 h), getElem_pm, getElem_pm, q_eq, ofNat_mod,
        ofNat_add]
    · rename_i h
      have h6 : 256 / len - 1 - c / (2 * len) < 128 := by
        have := Nat.sub_le (256 / len - 1) (c / (2 * len)); omega
      rw [entry_eq (pq f) (c - len) (by omega), entry_eq (pq f) c hc', getElem_pm, getElem_pm, q_eq,
        ofNat_mod, ofNat_mul, ofNat_sub _ _ (Nat.le_of_lt (hlt _ (by omega))), zetaPow_zeta ⟨_, h6⟩]
  · rw [ilayerF_eq _ _ hl0, getElem_layerG _ _ _ _ _ hl0 hd hs hc']
    split <;> exact Nat.mod_lt _ (by decide)

theorem getElem!_map (f : Array Nat) (g : Nat → Nat) (c : Nat) (hc : c < f.size) :
    (f.map g)[c]! = g (f[c]!) := by
  rw [getElem!_pos (f.map g) c (by simpa using hc), Array.getElem_map, getElem!_pos f c hc]

/-- Algorithm 10 is the note's, on a canonical input; its output is canonical. -/
theorem pq_nttInv (f : Array Nat) (hf : Canon f) : pq (nttInv f) = NTTinv (pq f) ∧ Canon (nttInv f) := by
  rw [KemImpl.Correct.PolyProof.nttInv_eq_layers, KemImpl.Correct.PolyProof.invL7, NTTinv_eq]
  simp only [List.foldl_cons, List.foldl_nil]
  obtain ⟨e1, c1⟩ := pq_ilayerF 2 127 (by unfold Len; omega) rfl f hf
  obtain ⟨e2, c2⟩ := pq_ilayerF 4 63 (by unfold Len; omega) rfl _ c1
  obtain ⟨e3, c3⟩ := pq_ilayerF 8 31 (by unfold Len; omega) rfl _ c2
  obtain ⟨e4, c4⟩ := pq_ilayerF 16 15 (by unfold Len; omega) rfl _ c3
  obtain ⟨e5, c5⟩ := pq_ilayerF 32 7 (by unfold Len; omega) rfl _ c4
  obtain ⟨e6, c6⟩ := pq_ilayerF 64 3 (by unfold Len; omega) rfl _ c5
  obtain ⟨e7, c7⟩ := pq_ilayerF 128 1 (by unfold Len; omega) rfl _ c6
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
  generalize ilayerF 128 1 _ = g at c7 ⊢
  obtain ⟨hs, -⟩ := c7
  refine ⟨?_, ⟨by simp [hs], fun c hc => ?_⟩⟩
  · ext c hc : 1
    rw [getElem_pm, Vector.getElem_smul, getElem_pm, getElem!_map _ _ _ (by omega), q_eq, ofNat_mod, ofNat_mul,
      Fin.mul_comm]
    rfl
  · rw [getElem!_map _ _ _ (by omega)]; exact Nat.mod_lt _ (by decide)

end Fips203x
