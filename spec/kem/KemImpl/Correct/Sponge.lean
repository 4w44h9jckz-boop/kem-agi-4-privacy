import KemImpl.Correct.SpongeLanes

/-!
# The sponge program computes SHA-3 and SHAKE

`run_spongeS`: when its names pass `SpongeNames` (decidable, settled by `names_ok` at concrete
names), the rate is at most 200 bytes, the domain bits are below `0x80`, the output is not empty
and the offsets do not wrap around, `KemImpl.MLKEM.spongeS` writes at the output offset the
bytes `KemSpec.Keccak.sponge` computes from the input bytes, and changes no array but its
round-constant table and the output, and no variable but its own. `run_sha3_256S`,
`run_sha3_512S` and `run_shake256S` are the three instances the ML-KEM and X-Wing programs call,
stated as `SpongeResult`.

The program keeps the state in the 25 lane variables `lane (pfx ++ "f") i` and runs one loop
over `full + nOut` blocks, with every branch taken on a public counter. The loop invariant
`SpInv` says the lanes hold `stAt c` (the spec's absorbed state, then permuted once per output
block), the table holds the round constants and the output blocks written so far hold the
spec's bytes; `sponge_step` proves one iteration from the five statements of the body
(`step_in`, `step_last`, `run_permuteS`, `step_out`, `step_outLast`). The lane pieces are in
`KemImpl.Correct.SpongeLanes` and the spec side in `KemImpl.Correct.SpongeSpec`.
-/

namespace KemImpl.Correct.Sponge
open CT KemSpec KemSpec.Keccak
open KemImpl.Keccak (lane)
open KemImpl.Correct.Keccak (lanesOf lanes_ext toNat_toUInt64_lt getElem!_ofFn25 RoundNames)
open KemImpl.MLKEM (spongeS tableS zeroLanesS permuteS xorLanesS xorConstS extractLanesS
  permuteVars addOff cst)

theorem mem_vars_addOff {o i : Exp} {y : Var} (h : y ∈ (addOff o i).vars) :
    y ∈ o.vars ∨ y ∈ i.vars := by
  unfold addOff at h
  split at h
  · exact Or.inr h
  · simpa [Exp.vars] using h

theorem eval_cst (σ : State) (n : Nat) (h : n < 2 ^ 64) : (eval σ (cst n)).toNat = n :=
  toNat_toUInt64_lt n h

theorem run_ifNZ_pos (σ : State) (c : Exp) (s t : Stmt) (h : eval σ c ≠ 0) :
    run (ifNZ c s t) σ = run s σ := by simp [ifNZ, run, h]

theorem run_ifNZ_neg (σ : State) (c : Exp) (s t : Stmt) (h : eval σ c = 0) :
    run (ifNZ c s t) σ = run t σ := by simp [ifNZ, run, h]

theorem eval_vb (τ : State) (b : Var) (m : Nat) (hb : τ.get b = m.toUInt64) (hm : m < 2 ^ 64) :
    (eval τ (v b)).toNat = m := by
  simp only [v_def, eval, hb]; exact toNat_toUInt64_lt m hm

theorem eval_vb_mul (τ : State) (b : Var) (m rate : Nat) (hb : τ.get b = m.toUInt64)
    (h : m * rate < 2 ^ 64) (hm : m < 2 ^ 64) (hr : rate < 2 ^ 64) :
    (eval τ (v b * cst rate)).toNat = m * rate := by
  simp only [v_def, eval, BinOp.apply, hb, cst]
  rw [UInt64.toNat_mul, toNat_toUInt64_lt m hm, toNat_toUInt64_lt rate hr]
  exact Nat.mod_eq_of_lt h

theorem eval_ltBit_v (τ : State) (b : Var) (m k : Nat) (hb : τ.get b = m.toUInt64)
    (hm : m < 2 ^ 63) (hk : k < 2 ^ 63) :
    eval τ (ltBit (v b) (cst k)) = if m < k then 1 else 0 := by
  rw [eval_ltBit _ _ _ (by rw [eval_vb τ b m hb (by omega)]; exact hm)
    (by rw [eval_cst _ _ (by omega)]; exact hk), eval_vb τ b m hb (by omega), eval_cst _ _ (by omega)]

theorem eval_eqBit_v (τ : State) (b : Var) (m k : Nat) (hb : τ.get b = m.toUInt64)
    (hm : m < 2 ^ 64) (hk : k < 2 ^ 64) :
    eval τ (eqBit (v b) (cst k)) = if m = k then 1 else 0 := by
  rw [eval_eqBit]
  simp only [v_def, eval, hb, cst]
  by_cases h : m = k
  · subst h; simp
  · rw [ite_eq_right, ite_eq_right h]
    intro h'
    apply h
    have := congrArg UInt64.toNat h'
    rwa [toNat_toUInt64_lt m hm, toNat_toUInt64_lt k hk] at this

/-! ## The loop body of `spongeS`, statement by statement -/

/-- Input block `b` when `b < full`. -/
def inBlkS (pfx : String) (inA : Arr) (inOff : Exp) (rate full : Nat) : Stmt :=
  ifNZ (ltBit (v (pfx ++ "b")) (cst full))
    (xorLanesS pfx (pfx ++ "f") inA (addOff inOff (v (pfx ++ "b") * cst rate)) rate) .skip

/-- The last input block and the padding when `b = full`. -/
def lastBlkS (pfx : String) (inA : Arr) (inOff : Exp) (rate full rest : Nat) (ds : UInt64) :
    Stmt :=
  ifNZ (eqBit (v (pfx ++ "b")) (cst full)) (block [
    xorLanesS pfx (pfx ++ "f") inA (addOff inOff (cst (full * rate))) rest,
    xorConstS (pfx ++ "f") rest ds,
    xorConstS (pfx ++ "f") (rate - 1) 0x80]) .skip

/-- Output block `b - full` when `full ≤ b < full + nOut - 1`. -/
def outBlkS (pfx : String) (outA : Arr) (outOff : Exp) (rate full nOut : Nat) : Stmt :=
  ifNZ (((1 : Exp) - ltBit (v (pfx ++ "b")) (cst full)) &&&
      ltBit (v (pfx ++ "b")) (cst (full + nOut - 1)))
    (extractLanesS pfx (pfx ++ "f") outA (addOff outOff
      ((if full = 0 then v (pfx ++ "b") else v (pfx ++ "b") - cst full) * cst rate)) rate) .skip

/-- The last output block when `b = full + nOut - 1`. -/
def outLastS (pfx : String) (outA : Arr) (outOff : Exp) (rate full nOut lastOut : Nat) : Stmt :=
  ifNZ (eqBit (v (pfx ++ "b")) (cst (full + nOut - 1)))
    (extractLanesS pfx (pfx ++ "f") outA (addOff outOff (cst ((nOut - 1) * rate))) lastOut) .skip

def spongeBody (pfx : String) (T : Arr) (rate : Nat) (ds : UInt64) (inA : Arr) (inOff : Exp)
    (outA : Arr) (outOff : Exp) (full rest nOut lastOut : Nat) : Stmt := block [
  inBlkS pfx inA inOff rate full,
  lastBlkS pfx inA inOff rate full rest ds,
  permuteS (pfx ++ "f") T,
  outBlkS pfx outA outOff rate full nOut,
  outLastS pfx outA outOff rate full nOut lastOut]

theorem spongeS_eq (pfx : String) (T : Arr) (rate : Nat) (ds : UInt64) (inA : Arr) (inOff : Exp)
    (inLen : Nat) (outA : Arr) (outOff : Exp) (outLen : Nat) :
    spongeS pfx T rate ds inA inOff inLen outA outOff outLen = block [
      tableS T,
      zeroLanesS (pfx ++ "f"),
      forR (pfx ++ "b") 0 (cst (inLen / rate + (outLen + rate - 1) / rate))
        (spongeBody pfx T rate ds inA inOff outA outOff (inLen / rate) (inLen % rate)
          ((outLen + rate - 1) / rate) (outLen - ((outLen + rate - 1) / rate - 1) * rate))] :=
  rfl

theorem step_in (pfx : String) (inA : Arr) (inOff : Exp) (rate full : Nat) (τ : State)
    (m io : Nat) (hb : τ.get (pfx ++ "b") = m.toUInt64)
    (hio : (eval τ inOff).toNat = io)
    (hjL : ∀ k < 25, lane (pfx ++ "f") k ≠ pfx ++ "j")
    (hxL : ∀ k < 25, lane (pfx ++ "f") k ≠ pfx ++ "x")
    (hbL : ∀ k < 25, pfx ++ "b" ≠ lane (pfx ++ "f") k)
    (hoffV : ∀ y ∈ inOff.vars,
      y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ ∀ k < 25, y ≠ lane (pfx ++ "f") k)
    (hr : rate ≤ 200) (hm63 : m < 2 ^ 63) (hf63 : full < 2 ^ 63)
    (hblk : m < full → io + m * rate + rate < 2 ^ 64 ∧ IsBytes τ inA (io + m * rate) rate) :
    lanesV (run (inBlkS pfx inA inOff rate full) τ) (pfx ++ "f") =
      (if m < full then
        xorPrefix (lanesV τ (pfx ++ "f")) (fun i => (τ.cell inA (io + m * rate + i)).toUInt8) rate
       else lanesV τ (pfx ++ "f")) ∧
    (∀ a, (run (inBlkS pfx inA inOff rate full) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "j" → y ≠ pfx ++ "x" → (∀ k < 25, y ≠ lane (pfx ++ "f") k) →
      (run (inBlkS pfx inA inOff rate full) τ).get y = τ.get y) := by
  have hlt := eval_ltBit_v τ (pfx ++ "b") m full hb hm63 hf63
  unfold inBlkS
  by_cases hmf : m < full
  · rw [run_ifNZ_pos _ _ _ _ (by rw [hlt, ite_eq_left hmf]; decide), ite_eq_left hmf]
    obtain ⟨h64, hbytes⟩ := hblk hmf
    have hmr := eval_vb_mul τ (pfx ++ "b") m rate hb (by omega) (by omega) (by omega)
    have hoff : (eval τ (addOff inOff (v (pfx ++ "b") * cst rate))).toNat = io + m * rate := by
      rw [toNat_eval_addOff _ _ _ (by rw [hio, hmr]; omega), hio, hmr]
    have := run_xorLanesS pfx (pfx ++ "f") inA (addOff inOff (v (pfx ++ "b") * cst rate)) rate τ
      hr hjL hxL
      (fun y hy => by
        rcases mem_vars_addOff hy with h | h
        · exact hoffV y h
        · simp [Exp.vars, v_def, cst] at h; subst h; exact ⟨by simp, by simp, hbL⟩)
      (by rw [hoff]; omega) (by rw [hoff]; exact hbytes)
    rw [hoff] at this
    exact this
  · rw [run_ifNZ_neg _ _ _ _ (by rw [hlt, ite_eq_right hmf]), ite_eq_right hmf]
    exact ⟨rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem step_last (pfx : String) (inA : Arr) (inOff : Exp) (rate full rest : Nat) (ds : UInt64)
    (τ : State) (m io : Nat) (hb : τ.get (pfx ++ "b") = m.toUInt64)
    (hio : (eval τ inOff).toNat = io)
    (hjL : ∀ k < 25, lane (pfx ++ "f") k ≠ pfx ++ "j")
    (hxL : ∀ k < 25, lane (pfx ++ "f") k ≠ pfx ++ "x")
    (hoffV : ∀ y ∈ inOff.vars,
      y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ ∀ k < 25, y ≠ lane (pfx ++ "f") k)
    (hr0 : 0 < rate) (hr : rate ≤ 200) (hrest : rest < rate) (hds : ds.toNat < 256)
    (hm : m < 2 ^ 64) (hf : full < 2 ^ 64) (hfr : full * rate < 2 ^ 64)
    (hblk : m = full → io + full * rate + rest < 2 ^ 64 ∧ IsBytes τ inA (io + full * rate) rest) :
    lanesV (run (lastBlkS pfx inA inOff rate full rest ds) τ) (pfx ++ "f") =
      (if m = full then stepX (stepX (xorPrefix (lanesV τ (pfx ++ "f"))
          (fun i => (τ.cell inA (io + full * rate + i)).toUInt8) rest) ds.toUInt8 rest) 0x80 (rate - 1)
       else lanesV τ (pfx ++ "f")) ∧
    (∀ a, (run (lastBlkS pfx inA inOff rate full rest ds) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "j" → y ≠ pfx ++ "x" → (∀ k < 25, y ≠ lane (pfx ++ "f") k) →
      (run (lastBlkS pfx inA inOff rate full rest ds) τ).get y = τ.get y) := by
  have heq := eval_eqBit_v τ (pfx ++ "b") m full hb hm hf
  unfold lastBlkS
  by_cases hmf : m = full
  · rw [run_ifNZ_pos _ _ _ _ (by rw [heq, ite_eq_left hmf]; decide), ite_eq_left hmf]
    obtain ⟨h64, hbytes⟩ := hblk hmf
    rw [run_block_cons, run_block_cons]
    simp only [block]
    have hoff : (eval τ (addOff inOff (cst (full * rate)))).toNat = io + full * rate := by
      rw [toNat_eval_addOff _ _ _ (by rw [hio, eval_cst _ _ hfr]; omega), hio, eval_cst _ _ hfr]
    obtain ⟨x1, x2, x3⟩ := run_xorLanesS pfx (pfx ++ "f") inA (addOff inOff (cst (full * rate)))
      rest τ (by omega) hjL hxL
      (fun y hy => by
        rcases mem_vars_addOff hy with h | h
        · exact hoffV y h
        · simp [Exp.vars, cst] at h)
      (by rw [hoff]; omega) (by rw [hoff]; exact hbytes)
    rw [hoff] at x1
    generalize run (xorLanesS pfx (pfx ++ "f") inA (addOff inOff (cst (full * rate))) rest) τ = τ2
      at x1 x2 x3 ⊢
    obtain ⟨y1, y2, y3⟩ := run_xorConstS (pfx ++ "f") rest ds τ2 (by omega) hds
    rw [x1] at y1
    generalize run (xorConstS (pfx ++ "f") rest ds) τ2 = τ3 at y1 y2 y3 ⊢
    obtain ⟨z1, z2, z3⟩ := run_xorConstS (pfx ++ "f") (rate - 1) 0x80 τ3 (by omega) (by decide)
    rw [y1, show (0x80 : UInt64).toUInt8 = 0x80 by decide] at z1
    refine ⟨z1, fun a => by rw [z3, y3, x2], fun y hj hx hl => ?_⟩
    rw [z2 y (hl _ (by omega)), y2 y (hl _ (by omega)), x3 y hj hx hl]
  · rw [run_ifNZ_neg _ _ _ _ (by rw [heq, ite_eq_right hmf]), ite_eq_right hmf]
    exact ⟨rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem step_out (pfx : String) (outA : Arr) (outOff : Exp) (rate full nOut : Nat) (τ : State)
    (m oo : Nat) (hb : τ.get (pfx ++ "b") = m.toUInt64)
    (hoo : (eval τ outOff).toNat = oo)
    (hjL : ∀ k < 25, lane (pfx ++ "f") k ≠ pfx ++ "j")
    (hoffV : ∀ y ∈ outOff.vars, y ≠ pfx ++ "j")
    (hr : rate ≤ 200) (hm63 : m < 2 ^ 63) (hN : full + nOut < 2 ^ 63)
    (hfit : full ≤ m → m < full + nOut - 1 → oo + (m - full) * rate + rate < 2 ^ 64) :
    (full ≤ m → m < full + nOut - 1 → ∀ i < rate,
      (run (outBlkS pfx outA outOff rate full nOut) τ).cell outA (oo + (m - full) * rate + i) =
        (byteAt (lanesV τ (pfx ++ "f")) i).toUInt64) ∧
    (∀ c, (¬(full ≤ m ∧ m < full + nOut - 1) ∨ c < oo + (m - full) * rate ∨
        oo + (m - full) * rate + rate ≤ c) →
      (run (outBlkS pfx outA outOff rate full nOut) τ).cell outA c = τ.cell outA c) ∧
    (∀ a, a ≠ outA → (run (outBlkS pfx outA outOff rate full nOut) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "j" → (run (outBlkS pfx outA outOff rate full nOut) τ).get y = τ.get y) := by
  have h1 := eval_ltBit_v τ (pfx ++ "b") m full hb hm63 (by omega)
  have h2 := eval_ltBit_v τ (pfx ++ "b") m (full + nOut - 1) hb hm63 (by omega)
  have hc : eval τ (((1 : Exp) - ltBit (v (pfx ++ "b")) (cst full)) &&&
      ltBit (v (pfx ++ "b")) (cst (full + nOut - 1))) =
      if full ≤ m ∧ m < full + nOut - 1 then 1 else 0 := by
    simp only [Exp.and_def, Exp.sub_def, Exp.ofNat_def, eval, BinOp.apply]
    rw [h1, h2]
    by_cases ha : m < full
    · rw [ite_eq_left ha, ite_eq_right (show ¬(full ≤ m ∧ m < full + nOut - 1) by omega)]
      split <;> decide
    · rw [ite_eq_right ha]
      by_cases hb' : m < full + nOut - 1
      · rw [ite_eq_left hb', ite_eq_left ⟨by omega, hb'⟩]; decide
      · rw [ite_eq_right hb', ite_eq_right (by omega)]; decide
  unfold outBlkS
  by_cases hact : full ≤ m ∧ m < full + nOut - 1
  · rw [run_ifNZ_pos _ _ _ _ (by rw [hc, ite_eq_left hact]; decide)]
    have hfit' := hfit hact.1 hact.2
    have hoffb : (eval τ ((if full = 0 then v (pfx ++ "b") else v (pfx ++ "b") - cst full) *
        cst rate)).toNat = (m - full) * rate := by
      split
      · rename_i h0
        rw [h0, Nat.sub_zero] at hfit'
        rw [eval_vb_mul τ _ m rate hb (by omega) (by omega) (by omega), h0, Nat.sub_zero]
      · simp only [Exp.sub_def, v_def, eval, BinOp.apply, hb, cst]
        rw [UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (by
            rw [UInt64.le_iff_toNat_le, toNat_toUInt64_lt m (by omega),
              toNat_toUInt64_lt full (by omega)]; exact hact.1),
          toNat_toUInt64_lt m (by omega), toNat_toUInt64_lt full (by omega),
          toNat_toUInt64_lt rate (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
    have hoff : (eval τ (addOff outOff ((if full = 0 then v (pfx ++ "b") else
        v (pfx ++ "b") - cst full) * cst rate))).toNat = oo + (m - full) * rate := by
      rw [toNat_eval_addOff _ _ _ (by rw [hoo, hoffb]; omega), hoo, hoffb]
    have := run_extractLanesS pfx (pfx ++ "f") outA (addOff outOff ((if full = 0 then
        v (pfx ++ "b") else v (pfx ++ "b") - cst full) * cst rate)) rate τ hr hjL
      (fun y hy => by
        rcases mem_vars_addOff hy with h | h
        · exact hoffV y h
        · split at h
          · simp [Exp.vars, v_def, cst] at h; subst h; simp
          · simp [Exp.vars, v_def, cst] at h; subst h; simp)
      (by rw [hoff]; omega)
    rw [hoff] at this
    refine ⟨fun _ _ i hi => this.1 i hi, fun c hc' => ?_, this.2.2.1, this.2.2.2⟩
    rcases hc' with h | h
    · exact absurd hact h
    · exact this.2.1 c h
  · rw [run_ifNZ_neg _ _ _ _ (by rw [hc, ite_eq_right hact])]
    exact ⟨fun h1 h2 => absurd ⟨h1, h2⟩ hact, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem step_outLast (pfx : String) (outA : Arr) (outOff : Exp) (rate full nOut lastOut : Nat)
    (τ : State) (m oo : Nat) (hb : τ.get (pfx ++ "b") = m.toUInt64)
    (hoo : (eval τ outOff).toNat = oo)
    (hjL : ∀ k < 25, lane (pfx ++ "f") k ≠ pfx ++ "j")
    (hoffV : ∀ y ∈ outOff.vars, y ≠ pfx ++ "j")
    (hl : lastOut ≤ 200) (hm : m < 2 ^ 64) (hN : full + nOut < 2 ^ 64)
    (hfit : oo + (nOut - 1) * rate + lastOut < 2 ^ 64) :
    (m = full + nOut - 1 → ∀ i < lastOut,
      (run (outLastS pfx outA outOff rate full nOut lastOut) τ).cell outA
        (oo + (nOut - 1) * rate + i) = (byteAt (lanesV τ (pfx ++ "f")) i).toUInt64) ∧
    (∀ c, (m ≠ full + nOut - 1 ∨ c < oo + (nOut - 1) * rate ∨
        oo + (nOut - 1) * rate + lastOut ≤ c) →
      (run (outLastS pfx outA outOff rate full nOut lastOut) τ).cell outA c = τ.cell outA c) ∧
    (∀ a, a ≠ outA →
      (run (outLastS pfx outA outOff rate full nOut lastOut) τ).arr a = τ.arr a) ∧
    (∀ y, y ≠ pfx ++ "j" →
      (run (outLastS pfx outA outOff rate full nOut lastOut) τ).get y = τ.get y) := by
  have heq := eval_eqBit_v τ (pfx ++ "b") m (full + nOut - 1) hb hm (by omega)
  unfold outLastS
  by_cases hact : m = full + nOut - 1
  · rw [run_ifNZ_pos _ _ _ _ (by rw [heq, ite_eq_left hact]; decide)]
    have hoff : (eval τ (addOff outOff (cst ((nOut - 1) * rate)))).toNat =
        oo + (nOut - 1) * rate := by
      rw [toNat_eval_addOff _ _ _ (by rw [hoo, eval_cst _ _ (by omega)]; omega), hoo,
        eval_cst _ _ (by omega)]
    have := run_extractLanesS pfx (pfx ++ "f") outA (addOff outOff (cst ((nOut - 1) * rate)))
      lastOut τ hl hjL
      (fun y hy => by
        rcases mem_vars_addOff hy with h | h
        · exact hoffV y h
        · simp [Exp.vars, cst] at h)
      (by rw [hoff]; omega)
    rw [hoff] at this
    refine ⟨fun _ i hi => this.1 i hi, fun c hc' => ?_, this.2.2.1, this.2.2.2⟩
    rcases hc' with h | h
    · exact absurd hact h
    · exact this.2.1 c h
  · rw [run_ifNZ_neg _ _ _ _ (by rw [heq, ite_eq_right hact])]
    exact ⟨fun h => absurd h hact, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## For the array sponge

`KemImpl.Keccak.sponge` (the other families) zeroes a state array; `run_zero` is that loop. -/

theorem run_zero (z : Var) (S : Arr) (σ : State) :
    lanesOf (run (forR z 0 25 (st S (v z) 0)) σ) S = Array.replicate 25 0 ∧
    (∀ a, a ≠ S → (run (forR z 0 25 (st S (v z) 0)) σ).arr a = σ.arr a) ∧
    (∀ y, y ≠ z → (run (forR z 0 25 (st S (v z) 0)) σ).get y = σ.get y) := by
  simp only [forR, run_loop]
  have h0 : eval σ (0 : Exp) = 0 := rfl
  have h25 : eval σ (25 : Exp) = (25 : Nat).toUInt64 := rfl
  rw [h0, h25, iters_const 25 (by decide)]
  let P : Nat → State → Prop := fun m τ =>
    (∀ c < m, τ.cell S c = 0) ∧ (∀ a, a ≠ S → τ.arr a = σ.arr a) ∧
    (∀ y, y ≠ z → τ.get y = σ.get y)
  have := runLoop_inv0 (run (st S (v z) 0)) z 0 P 25 σ
    ⟨fun c hc => absurd hc (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl⟩ (by
      intro m hm τ ⟨hc, ha, hv⟩
      have hidx : (eval (τ.set z (0 + m.toUInt64)) (v z)).toNat = m := by
        simp only [v_def, eval, State.get_set_self]
        rw [UInt64.zero_add]; exact toNat_toUInt64_lt m (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro c hc'
        simp only [st, run]
        rw [State.cell_store_self, hidx]
        by_cases h : c = m
        · rw [ite_eq_left h]; rfl
        · rw [ite_eq_right h, State.cell_set]; exact hc c (by omega)
      · intro a ha'
        simp only [st, run, State.arr_store, Ne.symm ha', ite_false]
        rw [State.arr_set, ha a ha']
      · intro y hy
        simp only [st, run]
        show (τ.set z (0 + m.toUInt64)).get y = σ.get y
        rw [State.get_set_ne _ _ _ _ (Ne.symm hy), hv y hy])
  refine ⟨?_, this.2.1, this.2.2⟩
  apply lanes_ext _ _ (by simp [lanesOf]) (by simp)
  intro j hj
  simp only [lanesOf, getElem!_ofFn25 _ j hj]
  rw [this.1 j hj]
  simp [getElem!_pos (Array.replicate 25 (0 : UInt64)) j (by simpa using hj)]

theorem lanesOf_congr (σ τ : State) (S : Arr) (h : τ.arr S = σ.arr S) :
    lanesOf τ S = lanesOf σ S := by
  unfold lanesOf State.cell; rw [h]

theorem mul_add_le (a b r : Nat) (h : a < b) : a * r + r ≤ b * r := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r h

/-! ## The state after `c` blocks -/

/-- The state after block `c` of `spongeS`: the absorbed state while `c ≤ full`, then the
permutation applied once per output block. -/
def stAt (rate : Nat) (ds : UInt8) (M : Bytes) (full c : Nat) : Lanes :=
  if c ≤ full then absorbA rate ds M c else iterF (c - full - 1) (absorbA rate ds M (full + 1))

theorem stAt_step_le (rate : Nat) (ds : UInt8) (M : Bytes) (full m : Nat) (hm : m ≤ full) :
    keccakF (xorPrefix (stAt rate ds M full m) (fun i => padByte rate ds M (m * rate + i)) rate) =
      stAt rate ds M full (m + 1) := by
  unfold stAt
  rw [ite_eq_left hm, ← absorbA_succ]
  by_cases h : m + 1 ≤ full
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, show m + 1 - full - 1 = 0 by omega, show m + 1 = full + 1 by omega]; rfl

theorem stAt_step_gt (rate : Nat) (ds : UInt8) (M : Bytes) (full m : Nat) (hm : full < m) :
    keccakF (stAt rate ds M full m) = stAt rate ds M full (m + 1) := by
  unfold stAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), keccakF_iterF, show m + 1 - full - 1 = m - full - 1 + 1 by omega]

/-! ## The loop invariant -/

def SpInv (pfx : String) (T outA : Arr) (inOff outOff : Exp) (rate : Nat) (ds : UInt8)
    (M : Bytes) (full outLen oo : Nat) (σ : State) (c : Nat) (τ : State) : Prop :=
  lanesV τ (pfx ++ "f") = stAt rate ds M full c ∧
  (∀ i < outLen, i / rate + full < c →
    τ.cell outA (oo + i) =
      (byteAt (iterF (i / rate) (absorbA rate ds M (full + 1))) (i % rate)).toUInt64) ∧
  (∀ k, (k < oo ∨ oo + outLen ≤ k) → τ.cell outA k = σ.cell outA k) ∧
  (∀ a, a ≠ T → a ≠ outA → τ.arr a = σ.arr a) ∧
  (∀ r < 24, τ.cell T r = roundConstant r) ∧
  (∀ y ∈ inOff.vars ++ outOff.vars, τ.get y = σ.get y)

/-- The names `spongeS pfx T` uses besides its own (which are apart for every `pfx`:
`roundNames_all`, `not_mem_permuteVars_f`): the round-constant table `T` differs from the input
and output arrays, and the offsets' variables are none of the program's own. `inRC` and `outRC`
name the round-constant table of the array sponge that `spongeS` replaced; the proof does not
use them, and they keep the callers' frames (`SpongeResult`) as they were. -/
structure SpongeNames (pfx : String) (T inA outA : Arr) (inOff outOff : Exp) : Prop where
  inS : inA ≠ T
  outS : outA ≠ T
  inOut : inA ≠ outA
  inRC : inA ≠ pfx ++ "f" ++ "RC"
  outRC : outA ≠ pfx ++ "f" ++ "RC"
  offK : ∀ y ∈ inOff.vars ++ outOff.vars, y ∉ permuteVars (pfx ++ "f")
  offV : ∀ y ∈ inOff.vars ++ outOff.vars, y ≠ pfx ++ "b" ∧ y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x"

theorem not_lane_of_not_mem {q : String} {y : Var} (h : y ∉ permuteVars q) :
    ∀ k < 25, y ≠ lane q k := fun k hk he => h (by rw [he]; exact lane_mem_permuteVars q k hk)

theorem sponge_step (pfx : String) (T : Arr) (rate : Nat) (ds : UInt64) (inA : Arr) (inOff : Exp)
    (outA : Arr) (outOff : Exp) (inLen outLen full rest nOut lastOut io oo : Nat) (σ : State)
    (hn : SpongeNames pfx T inA outA inOff outOff)
    (hr0 : 0 < rate) (hr : rate ≤ 200) (hds : ds.toNat < 0x80)
    (hio : (eval σ inOff).toNat = io) (hoo : (eval σ outOff).toNat = oo)
    (hin64 : io + inLen < 2 ^ 64) (hout64 : oo + outLen < 2 ^ 64)
    (hdiv : inLen / rate = full) (hmod : inLen % rate = rest)
    (hnO : (nOut - 1) * rate + lastOut = outLen) (hl0 : 0 < lastOut) (hlr : lastOut ≤ rate)
    (hN : full + nOut < 2 ^ 63) (hbytes : IsBytes σ inA io inLen)
    (m : Nat) (hm : m < full + nOut) (τ : State)
    (hP : SpInv pfx T outA inOff outOff rate ds.toUInt8 (bytesOf σ inA io inLen) full outLen oo σ
      m τ) :
    SpInv pfx T outA inOff outOff rate ds.toUInt8 (bytesOf σ inA io inLen) full outLen oo σ (m + 1)
      (run (spongeBody pfx T rate ds inA inOff outA outOff full rest nOut lastOut)
        (τ.set (pfx ++ "b") (0 + m.toUInt64))) := by
  obtain ⟨hinS, houtS, hinOut, -, -, hoffK, hoffV⟩ := hn
  have hR := roundNames_all (pfx ++ "f")
  have hbP := not_mem_permuteVars_f pfx "b" (by decide +kernel)
  have hjP := not_mem_permuteVars_f pfx "j" (by decide +kernel)
  have hxP := not_mem_permuteVars_f pfx "x" (by decide +kernel)
  obtain ⟨hL, hO, hOf, hA, hT, hV⟩ := hP
  have hjL : ∀ k < 25, lane (pfx ++ "f") k ≠ pfx ++ "j" := fun k hk =>
    Ne.symm (not_lane_of_not_mem hjP k hk)
  have hxL : ∀ k < 25, lane (pfx ++ "f") k ≠ pfx ++ "x" := fun k hk =>
    Ne.symm (not_lane_of_not_mem hxP k hk)
  have hbL : ∀ k < 25, pfx ++ "b" ≠ lane (pfx ++ "f") k := not_lane_of_not_mem hbP
  -- the variables every statement keeps: the counter and the offsets' variables
  have hK : ∀ y ∈ (pfx ++ "b") :: (inOff.vars ++ outOff.vars), y ≠ pfx ++ "j" ∧
      y ≠ pfx ++ "x" ∧ (∀ k < 25, y ≠ lane (pfx ++ "f") k) ∧ y ∉ permuteVars (pfx ++ "f") := by
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · subst h; exact ⟨by simp, by simp, hbL, hbP⟩
    · exact ⟨(hoffV y h).2.1, (hoffV y h).2.2, not_lane_of_not_mem (hoffK y h), hoffK y h⟩
  have hfr : full * rate + rest = inLen := by
    rw [← hdiv, ← hmod]; exact Nat.div_add_mod' inLen rate
  have hrest : rest < rate := hmod ▸ Nat.mod_lt inLen hr0
  have hm64 : m < 2 ^ 64 := by omega
  have hds8 : ds.toUInt8.toNat = ds.toNat := by simp; omega
  generalize hM : bytesOf σ inA io inLen = M at *
  have hMsize : M.size = inLen := by rw [← hM, size_bytesOf]
  have hMget : ∀ k < inLen, M[k]! = (σ.cell inA (io + k)).toUInt8 := fun k hk => by
    rw [← hM, bytesOf_get _ _ _ _ _ hk]
  unfold spongeBody
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons]
  simp only [block]
  -- the counter
  generalize hτ1 : τ.set (pfx ++ "b") (0 + m.toUInt64) = τ1
  have hb1 : τ1.get (pfx ++ "b") = m.toUInt64 := by
    rw [← hτ1, State.get_set_self, UInt64.zero_add]
  have hV1 : ∀ y ∈ inOff.vars ++ outOff.vars, τ1.get y = σ.get y := fun y hy => by
    rw [← hτ1, State.get_set_ne _ _ _ _ (Ne.symm (hoffV y hy).1), hV y hy]
  have hA1 : ∀ a, τ1.arr a = τ.arr a := fun a => by rw [← hτ1]; rfl
  have hL1 : lanesV τ1 (pfx ++ "f") = stAt rate ds.toUInt8 M full m := by
    rw [← hτ1, lanesV_set _ _ _ _ (fun k hk => Ne.symm (hbL k hk)), hL]
  have hin1 : ∀ k, τ1.cell inA k = σ.cell inA k := fun k => by
    unfold State.cell; rw [hA1, hA inA hinS hinOut]
  have hio1 : (eval τ1 inOff).toNat = io := by
    rw [eval_congr σ τ1 inOff (fun y hy => hV1 y (List.mem_append_left _ hy)), hio]
  have hoffI : ∀ y ∈ inOff.vars,
      y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ ∀ k < 25, y ≠ lane (pfx ++ "f") k := fun y hy =>
    ⟨(hK y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))).1,
      (hK y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))).2.1,
      (hK y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))).2.2.1⟩
  -- input block
  obtain ⟨i1, i2, i3⟩ := step_in pfx inA inOff rate full τ1 m io hb1 hio1 hjL hxL hbL hoffI
    hr (by omega) (by omega) (fun hmf => by
      have := mul_add_le m full rate hmf
      refine ⟨by omega, fun i hi => ?_⟩
      rw [hin1, Nat.add_assoc]; exact hbytes _ (by omega))
  generalize hτ2 : run (inBlkS pfx inA inOff rate full) τ1 = τ2 at i1 i2 i3 ⊢
  have hkeep2 : ∀ y ∈ (pfx ++ "b") :: (inOff.vars ++ outOff.vars), τ2.get y = τ1.get y :=
    fun y hy => i3 y (hK y hy).1 (hK y hy).2.1 (hK y hy).2.2.1
  have hb2 : τ2.get (pfx ++ "b") = m.toUInt64 := by rw [hkeep2 _ (List.mem_cons_self ..), hb1]
  have hV2 : ∀ y ∈ inOff.vars ++ outOff.vars, τ2.get y = σ.get y := fun y hy => by
    rw [hkeep2 y (List.mem_cons_of_mem _ hy), hV1 y hy]
  have hin2 : ∀ k, τ2.cell inA k = σ.cell inA k := fun k => by
    unfold State.cell; rw [i2 inA]; exact hin1 k
  have hio2 : (eval τ2 inOff).toNat = io := by
    rw [eval_congr σ τ2 inOff (fun y hy => hV2 y (List.mem_append_left _ hy)), hio]
  -- last block
  obtain ⟨l1, l2, l3⟩ := step_last pfx inA inOff rate full rest ds τ2 m io hb2 hio2 hjL hxL hoffI
    hr0 hr hrest (by omega) hm64 (by omega) (by omega) (fun _ => by
      refine ⟨by omega, fun i hi => ?_⟩
      rw [hin2, Nat.add_assoc]; exact hbytes _ (by omega))
  generalize hτ3 : run (lastBlkS pfx inA inOff rate full rest ds) τ2 = τ3 at l1 l2 l3 ⊢
  have hkeep3 : ∀ y ∈ (pfx ++ "b") :: (inOff.vars ++ outOff.vars), τ3.get y = τ2.get y :=
    fun y hy => l3 y (hK y hy).1 (hK y hy).2.1 (hK y hy).2.2.1
  have hT3 : ∀ r < 24, τ3.cell T r = roundConstant r := fun r hr' => by
    unfold State.cell; rw [l2 T, i2 T, hA1 T]; exact hT r hr'
  -- the permutation
  obtain ⟨k1, k2⟩ := run_permuteS (pfx ++ "f") T hR τ3 hT3
  have hkeep4 : ∀ y ∈ (pfx ++ "b") :: (inOff.vars ++ outOff.vars),
      (run (permuteS (pfx ++ "f") T) τ3).get y = τ3.get y := fun y hy =>
    get_permuteS _ _ y (hK y hy).2.2.2 τ3
  generalize hτ4 : run (permuteS (pfx ++ "f") T) τ3 = τ4 at k1 k2 hkeep4 ⊢
  have hb4 : τ4.get (pfx ++ "b") = m.toUInt64 := by
    rw [hkeep4 _ (List.mem_cons_self ..), hkeep3 _ (List.mem_cons_self ..), hb2]
  have hV4 : ∀ y ∈ inOff.vars ++ outOff.vars, τ4.get y = σ.get y := fun y hy => by
    rw [hkeep4 y (List.mem_cons_of_mem _ hy), hkeep3 y (List.mem_cons_of_mem _ hy), hV2 y hy]
  have hoo4 : (eval τ4 outOff).toNat = oo := by
    rw [eval_congr σ τ4 outOff (fun y hy => hV4 y (List.mem_append_right _ hy)), hoo]
  have hout4 : ∀ k, τ4.cell outA k = τ.cell outA k := fun k => by
    unfold State.cell
    rw [k2 outA, l2 outA, i2 outA, hA1]
  -- the lanes after the permutation
  have hL4 : lanesV τ4 (pfx ++ "f") = stAt rate ds.toUInt8 M full (m + 1) := by
    rw [k1, l1, i1, hL1]
    by_cases hlt : m < full
    · rw [ite_eq_left hlt, ite_eq_right (by omega), ← stAt_step_le _ _ _ _ _ (by omega)]
      refine congrArg keccakF ?_
      apply xorPrefix_congr
      intro i hi
      have := mul_add_le m full rate hlt
      unfold padByte
      rw [ite_eq_left (by rw [hMsize]; omega), hMget _ (by omega), hin1, Nat.add_assoc]
    · rw [ite_eq_right hlt]
      by_cases heq : m = full
      · subst heq
        rw [ite_eq_left rfl, ← stAt_step_le _ _ _ _ _ (Nat.le_refl _)]
        refine congrArg keccakF ?_
        have hlb := lastBlock (stAt rate ds.toUInt8 M m m) rate ds.toUInt8 M
          (by rw [← hL1]; exact size_lanesV _ _) hr0 hr
          (by rw [hds8]; exact hds)
        rw [hMsize, hdiv, hmod] at hlb
        rw [hlb, xorPrefix_congr _ (fun i => M[m * rate + i]!)
          (fun i => (τ2.cell inA (io + m * rate + i)).toUInt8) rest (fun i hi => by
            show M[m * rate + i]! = _
            rw [hMget _ (by omega), hin2, Nat.add_assoc])]
      · rw [ite_eq_right heq, stAt_step_gt _ _ _ _ _ (by omega)]
  -- output block
  have hoffO : ∀ y ∈ outOff.vars, y ≠ pfx ++ "j" := fun y hy =>
    (hoffV y (List.mem_append_right _ hy)).2.1
  obtain ⟨o1, o2, o3, o4⟩ := step_out pfx outA outOff rate full nOut τ4 m oo hb4 hoo4 hjL hoffO hr
    (by omega) (by omega) (fun h1 h2 => by
      have := mul_add_le (m - full) (nOut - 1) rate (by omega)
      omega)
  generalize hτ5 : run (outBlkS pfx outA outOff rate full nOut) τ4 = τ5 at o1 o2 o3 o4 ⊢
  have hb5 : τ5.get (pfx ++ "b") = m.toUInt64 := by rw [o4 _ (by simp), hb4]
  have hV5 : ∀ y ∈ inOff.vars ++ outOff.vars, τ5.get y = σ.get y := fun y hy => by
    rw [o4 y (hoffV y hy).2.1, hV4 y hy]
  have hoo5 : (eval τ5 outOff).toNat = oo := by
    rw [eval_congr σ τ5 outOff (fun y hy => hV5 y (List.mem_append_right _ hy)), hoo]
  have hL5 : lanesV τ5 (pfx ++ "f") = lanesV τ4 (pfx ++ "f") :=
    lanesV_congr fun l hl => o4 _ (hjL l hl)
  -- last output block
  obtain ⟨p1, p2, p3, p4⟩ := step_outLast pfx outA outOff rate full nOut lastOut τ5 m oo hb5
    hoo5 hjL hoffO (by omega) hm64 (by omega) (by omega)
  generalize hτ6 : run (outLastS pfx outA outOff rate full nOut lastOut) τ5 = τ6 at p1 p2 p3 p4 ⊢
  have hL6 : lanesV τ6 (pfx ++ "f") = lanesV τ4 (pfx ++ "f") := by
    rw [lanesV_congr fun l hl => p4 _ (hjL l hl), hL5]
  refine ⟨by rw [hL6, hL4], ?_, ?_, ?_, ?_, ?_⟩
  · -- outputs
    intro i hi hic
    have hq := Nat.div_add_mod' i rate
    have hmr := Nat.mod_lt i hr0
    have hq0 : 0 ≤ i / rate := Nat.zero_le _
    by_cases hold : i / rate + full < m
    · have hlt : i < (m - full) * rate := (Nat.div_lt_iff_lt_mul hr0).mp (by omega)
      rw [p2 _ (by
          by_cases hlast : m = full + nOut - 1
          · right; left
            have : i < (nOut - 1) * rate := (Nat.div_lt_iff_lt_mul hr0).mp (by omega)
            omega
          · left; exact hlast),
        o2 _ (by right; left; omega), hout4, hO i hi hold]
    · have hqm : i / rate = m - full := by omega
      have hval : byteAt (lanesV τ4 (pfx ++ "f")) (i % rate) =
          byteAt (iterF (i / rate) (absorbA rate ds.toUInt8 M (full + 1))) (i % rate) := by
        rw [hL4, stAt, ite_eq_right (by omega), hqm, show m + 1 - full - 1 = m - full by omega]
      by_cases hlast : m = full + nOut - 1
      · have hq' : i / rate = nOut - 1 := by omega
        rw [hq'] at hq
        have := p1 hlast (i % rate) (by omega)
        rw [show oo + (nOut - 1) * rate + i % rate = oo + i by omega, hL5, hval] at this
        exact this
      · have := o1 (by omega) (by omega) (i % rate) hmr
        rw [← hqm, show oo + i / rate * rate + i % rate = oo + i by omega, hval] at this
        rw [p2 _ (Or.inl hlast), this]
  · -- the output frame
    intro k hk
    rw [p2 _ (by right; omega)]
    by_cases hact : full ≤ m ∧ m < full + nOut - 1
    · have := mul_add_le (m - full) (nOut - 1) rate (by omega)
      rw [o2 _ (by omega), hout4, hOf k hk]
    · rw [o2 _ (Or.inl hact), hout4, hOf k hk]
  · -- other arrays
    intro a h1 h2
    rw [p3 a h2, o3 a h2, k2 a, l2 a, i2 a, hA1, hA a h1 h2]
  · -- the round constants
    intro r hr'
    unfold State.cell
    rw [p3 T (Ne.symm houtS), o3 T (Ne.symm houtS), k2 T]
    exact hT3 r hr'
  · intro y hy
    rw [p4 y (hoffV y hy).2.1, hV5 y hy]

theorem nOut_facts (outLen rate : Nat) (hr : 0 < rate) (ho : 0 < outLen) :
    0 < (outLen + rate - 1) / rate ∧
    ((outLen + rate - 1) / rate - 1) * rate < outLen ∧
    outLen ≤ ((outLen + rate - 1) / rate - 1) * rate + rate := by
  have h1 := Nat.div_add_mod' (outLen + rate - 1) rate
  have h2 := Nat.mod_lt (outLen + rate - 1) hr
  generalize (outLen + rate - 1) / rate = q at *
  generalize (outLen + rate - 1) % rate = r at *
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; rw [Nat.zero_mul] at h1; omega
    · exact h
  have hle : rate ≤ q * rate := Nat.le_mul_of_pos_left rate hq
  refine ⟨hq, ?_, ?_⟩ <;> rw [Nat.sub_mul, Nat.one_mul] <;> omega

/-- `spongeS` computes the FIPS 202 sponge: the `outLen` bytes it writes at `outOff` are
`sponge rate ds` of the `inLen` bytes at `inOff`, and it changes no array but its round-constant
table and the output outside the output, and no variable of the offsets. -/
theorem run_spongeS (pfx : String) (T : Arr) (rate : Nat) (ds : UInt64) (inA : Arr) (inOff : Exp)
    (inLen : Nat) (outA : Arr) (outOff : Exp) (outLen : Nat) (σ : State)
    (hn : SpongeNames pfx T inA outA inOff outOff)
    (hr0 : 0 < rate) (hr : rate ≤ 200) (hds : ds.toNat < 0x80) (hout : 0 < outLen)
    (hin64 : (eval σ inOff).toNat + inLen < 2 ^ 64)
    (hout64 : (eval σ outOff).toNat + outLen < 2 ^ 64)
    (hN : inLen / rate + (outLen + rate - 1) / rate < 2 ^ 63)
    (hbytes : IsBytes σ inA (eval σ inOff).toNat inLen) :
    bytesOf (run (spongeS pfx T rate ds inA inOff inLen outA outOff outLen) σ) outA
        (eval σ outOff).toNat outLen =
      sponge rate ds.toUInt8 (bytesOf σ inA (eval σ inOff).toNat inLen) outLen ∧
    IsBytes (run (spongeS pfx T rate ds inA inOff inLen outA outOff outLen) σ) outA
        (eval σ outOff).toNat outLen ∧
    (∀ k, (k < (eval σ outOff).toNat ∨ (eval σ outOff).toNat + outLen ≤ k) →
      (run (spongeS pfx T rate ds inA inOff inLen outA outOff outLen) σ).cell outA k =
        σ.cell outA k) ∧
    (∀ a, a ≠ T → a ≠ outA →
      (run (spongeS pfx T rate ds inA inOff inLen outA outOff outLen) σ).arr a = σ.arr a) ∧
    (∀ y ∈ inOff.vars ++ outOff.vars,
      (run (spongeS pfx T rate ds inA inOff inLen outA outOff outLen) σ).get y = σ.get y) := by
  have hn' := hn
  obtain ⟨-, houtS, -, -, -, hoffK, -⟩ := hn'
  obtain ⟨hn0, hnlt, hnge⟩ := nOut_facts outLen rate hr0 hout
  rw [spongeS_eq, run_block_cons, run_block_cons]
  simp only [block]
  obtain ⟨t1, -, t3, t4⟩ := run_tableS T σ
  generalize run (tableS T) σ = σ1 at t1 t3 t4 ⊢
  obtain ⟨z1, z2, z3⟩ := run_zeroLanesS (pfx ++ "f") σ1
  generalize run (zeroLanesS (pfx ++ "f")) σ1 = σ2 at z1 z2 z3 ⊢
  simp only [forR, run_loop]
  have h0 : eval σ2 (0 : Exp) = 0 := rfl
  rw [h0, show eval σ2 (cst (inLen / rate + (outLen + rate - 1) / rate)) =
    (inLen / rate + (outLen + rate - 1) / rate).toUInt64 from rfl, iters_const _ (by omega)]
  have hsq := squeeze_eq rate (absorbA rate ds.toUInt8 (bytesOf σ inA (eval σ inOff).toNat inLen)
    (inLen / rate + 1)) outLen hr0
  have hab := absorb_eq rate ds.toUInt8 (bytesOf σ inA (eval σ inOff).toNat inLen) hr0
  rw [size_bytesOf] at hab
  generalize hio : (eval σ inOff).toNat = io at *
  generalize hoo : (eval σ outOff).toNat = oo at *
  generalize hfull : inLen / rate = full at *
  generalize hrest : inLen % rate = rest at *
  generalize hnOut : (outLen + rate - 1) / rate = nOut at *
  generalize hlast : outLen - (nOut - 1) * rate = lastOut at *
  have hP := runLoop_inv0
    (run (spongeBody pfx T rate ds inA inOff outA outOff full rest nOut lastOut)) (pfx ++ "b") 0
    (SpInv pfx T outA inOff outOff rate ds.toUInt8 (bytesOf σ inA io inLen) full outLen oo σ)
    (full + nOut) σ2
    ⟨by rw [z1]; unfold stAt absorbA; simp,
      fun i _ h => absurd h (by have := Nat.zero_le (i / rate); omega),
      fun k _ => by unfold State.cell; rw [z3, t3 outA houtS],
      fun a h1 _ => by rw [z3, t3 a h1],
      fun r hr' => by unfold State.cell; rw [z3]; exact t1 r hr',
      fun y hy => by rw [z2 y (fun k hk => Ne.symm (not_lane_of_not_mem (hoffK y hy) k hk)), t4 y]⟩
    (fun m hm τ hτ => sponge_step pfx T rate ds inA inOff outA outOff inLen outLen full rest nOut
      lastOut io oo σ hn hr0 hr hds hio hoo hin64 hout64 hfull hrest (by omega) (by omega)
      (by omega) hN hbytes m hm τ hτ)
  generalize runLoop _ _ _ _ _ _ = σ' at hP ⊢
  obtain ⟨-, hO, hOf, hA, -, hV⟩ := hP
  have hval : ∀ i < outLen, σ'.cell outA (oo + i) =
      (byteAt (iterF (i / rate) (absorbA rate ds.toUInt8 (bytesOf σ inA io inLen) (full + 1)))
        (i % rate)).toUInt64 := fun i hi => by
    apply hO i hi
    have : i / rate < nOut := (Nat.div_lt_iff_lt_mul hr0).mpr (by
      rw [show nOut = nOut - 1 + 1 by omega, Nat.succ_mul]; omega)
    omega
  refine ⟨?_, fun i hi => ?_, hOf, hA, hV⟩
  · rw [sponge, hab, hsq]
    apply bytes_ext
    simp only [bytesOf, sqOut]
    exact congrArg (Array.ofFn (n := outLen)) (funext fun i => by rw [hval i i.2]; simp <;> rfl)
  · rw [hval i hi, UInt8.toNat_toUInt64]
    exact Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)

/-! ## SHA3-256, SHA3-512 and SHAKE256 -/

/-- What a sponge program `p` guarantees from `σ`: the `outLen` bytes at `outOff` in `outA` are
`f` of the `inLen` bytes at `inOff` in `inA`, they are bytes, the rest of `outA` and every other
array but the round-constant table `S` are unchanged, and so are the offsets' variables. The
frame also allows `pfx ++ "f" ++ "RC"`, the table of the array sponge that `spongeS` replaced,
which `spongeS` does not write; this keeps the callers' frames as they were. -/
def SpongeResult (p : Stmt) (pfx : String) (S inA outA : Arr) (inOff outOff : Exp)
    (inLen outLen : Nat) (f : Bytes → Bytes) (σ : State) : Prop :=
  bytesOf (run p σ) outA (eval σ outOff).toNat outLen =
      f (bytesOf σ inA (eval σ inOff).toNat inLen) ∧
    IsBytes (run p σ) outA (eval σ outOff).toNat outLen ∧
    (∀ k, (k < (eval σ outOff).toNat ∨ (eval σ outOff).toNat + outLen ≤ k) →
      (run p σ).cell outA k = σ.cell outA k) ∧
    (∀ a, a ≠ S → a ≠ outA → a ≠ pfx ++ "f" ++ "RC" → (run p σ).arr a = σ.arr a) ∧
    (∀ y ∈ inOff.vars ++ outOff.vars, (run p σ).get y = σ.get y)

theorem run_sha3_256S (pfx : String) (S inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr)
    (outOff : Exp) (σ : State) (hn : SpongeNames pfx S inA outA inOff outOff)
    (hin64 : (eval σ inOff).toNat + inLen < 2 ^ 64) (hout64 : (eval σ outOff).toNat + 32 < 2 ^ 64)
    (hlen : inLen < 2 ^ 62) (hbytes : IsBytes σ inA (eval σ inOff).toNat inLen) :
    SpongeResult (KemImpl.MLKEM.sha3_256S pfx S inA inOff inLen outA outOff) pfx S inA outA inOff
      outOff inLen 32 sha3_256 σ := by
  have h := run_spongeS pfx S 136 0x06 inA inOff inLen outA outOff 32 σ hn (by decide)
    (by decide) (by decide) (by decide) hin64 hout64 (by omega) hbytes
  rw [show (0x06 : UInt64).toUInt8 = 0x06 by decide] at h
  exact ⟨h.1, h.2.1, h.2.2.1, fun a h1 h2 _ => h.2.2.2.1 a h1 h2, h.2.2.2.2⟩

theorem run_sha3_512S (pfx : String) (S inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr)
    (outOff : Exp) (σ : State) (hn : SpongeNames pfx S inA outA inOff outOff)
    (hin64 : (eval σ inOff).toNat + inLen < 2 ^ 64) (hout64 : (eval σ outOff).toNat + 64 < 2 ^ 64)
    (hlen : inLen < 2 ^ 62) (hbytes : IsBytes σ inA (eval σ inOff).toNat inLen) :
    SpongeResult (KemImpl.MLKEM.sha3_512S pfx S inA inOff inLen outA outOff) pfx S inA outA inOff
      outOff inLen 64 sha3_512 σ := by
  have h := run_spongeS pfx S 72 0x06 inA inOff inLen outA outOff 64 σ hn (by decide)
    (by decide) (by decide) (by decide) hin64 hout64 (by omega) hbytes
  rw [show (0x06 : UInt64).toUInt8 = 0x06 by decide] at h
  exact ⟨h.1, h.2.1, h.2.2.1, fun a h1 h2 _ => h.2.2.2.1 a h1 h2, h.2.2.2.2⟩

theorem run_shake256S (pfx : String) (S inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr)
    (outOff : Exp) (outLen : Nat) (σ : State) (hn : SpongeNames pfx S inA outA inOff outOff)
    (hout : 0 < outLen)
    (hin64 : (eval σ inOff).toNat + inLen < 2 ^ 64)
    (hout64 : (eval σ outOff).toNat + outLen < 2 ^ 64)
    (hlen : inLen < 2 ^ 62) (hbytes : IsBytes σ inA (eval σ inOff).toNat inLen) :
    SpongeResult (KemImpl.MLKEM.shake256S pfx S inA inOff inLen outA outOff outLen) pfx S inA outA
      inOff outOff inLen outLen (fun m => shake256 m outLen) σ := by
  have h := run_spongeS pfx S 136 0x1F inA inOff inLen outA outOff outLen σ hn (by decide)
    (by decide) (by decide) hout hin64 hout64 (by omega) hbytes
  rw [show (0x1F : UInt64).toUInt8 = 0x1F by decide] at h
  exact ⟨h.1, h.2.1, h.2.2.1, fun a h1 h2 _ => h.2.2.2.1 a h1 h2, h.2.2.2.2⟩

/-! The name conditions at the programs' sponge calls. -/

example : SpongeNames "MH" "MHS" "Mgi" "Mgo" 0 0 := by names_ok
example : SpongeNames "MH" "MHS" "ek" "dk" 0 0 := by names_ok
example : SpongeNames "MH" "MHS" "ek" "Mgi" 0 0 := by names_ok
example : SpongeNames "MH" "MHS" "Mji" "Mkb" 0 0 := by names_ok
example : SpongeNames "WH" "WHS" "Wcin" "WssX" 0 0 := by names_ok
example : SpongeNames "WH" "WHS" "sk" "Wexp" 0 0 := by names_ok

end KemImpl.Correct.Sponge
