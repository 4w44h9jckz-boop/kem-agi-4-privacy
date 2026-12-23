import KemImpl.Correct.Sponge

/-!
# The XOF of SampleNTT computes SHAKE128

The programs `KemImpl.MLKEM.keccakTablesS`, `xofAbsorbS` and `xofBlockS`
(`KemImpl/MLKEM/Hash.lean`), which `genMatrixS` uses for XOF.Init, XOF.Absorb and XOF.Squeeze,
keep the state in cells 0–24 of an array `S` between blocks and in the lane variables within a
block:

- `run_keccakTablesS`: the table `pfx ++ "K"` holds the 24 round constants;
- `run_xofAbsorbS`: the lanes stored to `S` are `xofPre m` for the input bytes `m`, and
  `absorb_xofPre`: SHAKE128's absorbed state is `keccakF (xofPre m)`;
- `run_xofBlockS`, `run_xofBlockS_shake`: a block loads the lanes, permutes them
  (`run_permuteS`, Keccak-f[1600] on the lanes), stores them back and writes bytes
  `[168 t, 168 t + 168)` of `shake128 m n` to `outA[0 .. 168)` after `t` earlier blocks;
- `run_xofSeq`: absorbing and then `t + 1` blocks in a row;
- `genMatrix_xofNames`: the name conditions hold at the names `genMatrixS pfx` uses, for every
  `pfx`, and `xofVars_pre` reduces membership in `xofVars` to the suffixes.

The frame of `run_xofBlockS` also allows the arrays `pfx ++ "f" ++ "C"` and `pfx ++ "f" ++ "B"`,
the work arrays of the loop version of Keccak-f that the lane version replaced. The program
writes neither; the frame keeps the statements of `KemImpl.Correct.GenMatrix` as they were.
-/

namespace KemImpl.Correct.Xof
open CT KemSpec KemSpec.Keccak
open KemImpl.Keccak (lane)
open KemImpl.MLKEM (cst addOff keccakTablesS xofAbsorbS xofBlockS xofVars permuteVars permuteS
  loadLanesS storeLanesS zeroLanesS xorLanesS xorConstS extractLanesS)
open KemImpl.Correct.Keccak (lanesOf lanes_ext getElem!_ofFn25 toNat_toUInt64_lt)
open KemImpl.Correct.Sponge (lanesV size_lanesV lanesV_congr run_tableS run_permuteS get_permuteS
  run_zeroLanesS run_loadLanesS run_storeLanesS run_xorConstS run_xorLanesS run_extractLanesS
  roundNames_all permuteVars_pre not_mem_permuteVars_f not_lane_of_not_mem xorPrefix padByte
  lastBlock stepX absorb_eq absorbA absorbA_succ xorPrefix_congr squeeze_eq sqOut iterF byteAt
  keccakF_iterF bget! eval_cst)

theorem run_block_one (s : Stmt) (σ : State) : run (block [s]) σ = run s σ := rfl
theorem cell_eq_of_arr {τ σ : State} {a : Arr} (h : τ.arr a = σ.arr a) (j : Nat) :
    τ.cell a j = σ.cell a j := by unfold State.cell; rw [h]

/-! ## The round-constant table -/

theorem run_keccakTablesS (pfx : String) (σ : State) :
    (∀ r < 24, (run (keccakTablesS pfx) σ).cell (pfx ++ "K") r = roundConstant r) ∧
    (∀ j, 24 ≤ j → (run (keccakTablesS pfx) σ).cell (pfx ++ "K") j = σ.cell (pfx ++ "K") j) ∧
    (∀ a, a ≠ pfx ++ "K" → (run (keccakTablesS pfx) σ).arr a = σ.arr a) ∧
    (∀ y, (run (keccakTablesS pfx) σ).get y = σ.get y) :=
  run_tableS (pfx ++ "K") σ

/-! ## The variables -/

/-- What follows the prefix in the names of `xofVars`. -/
def xofSfx : List String := ["j", "x"] ++ (permuteVars "").map ("f" ++ ·)

theorem xofVars_pre (q : String) : xofVars q = xofSfx.map (q ++ ·) := by
  rw [xofVars, permuteVars_pre]
  simp [xofSfx, List.map_map, Function.comp_def, String.append_assoc]

/-- `pfx ++ "h" ++ s`-style names: `pfx ++ s` is not in `xofVars (pfx ++ "h")` when `s` is no
`"h" ++ a` for a suffix `a`; `decide` settles the condition. -/
theorem not_mem_xofVars_h (pfx s : String) (h : ∀ a ∈ xofSfx, "h" ++ a ≠ s) :
    pfx ++ s ∉ xofVars (pfx ++ "h") := by
  rw [xofVars_pre]
  simp only [List.mem_map, not_exists, not_and]
  intro a ha he
  simp only [String.append_assoc, String.append_right_inj] at he
  exact h a ha he

theorem not_mem_xofVars (pfx : String) (y : Var) (hy : y ∉ xofVars pfx) :
    y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ y ∉ permuteVars (pfx ++ "f") := by
  refine ⟨?_, ?_, ?_⟩
  · intro e; apply hy; simp [xofVars, e]
  · intro e; apply hy; simp [xofVars, e]
  · intro e; apply hy; simp only [xofVars, List.mem_append]; exact Or.inr e

theorem lane_ne_j (pfx : String) : ∀ k < 25, lane (pfx ++ "f") k ≠ pfx ++ "j" := fun k hk =>
  Ne.symm (not_lane_of_not_mem (not_mem_permuteVars_f pfx "j" (by decide +kernel)) k hk)

theorem lane_ne_x (pfx : String) : ∀ k < 25, lane (pfx ++ "f") k ≠ pfx ++ "x" := fun k hk =>
  Ne.symm (not_lane_of_not_mem (not_mem_permuteVars_f pfx "x" (by decide +kernel)) k hk)

/-! ## XOF.Absorb -/

/-- The state after XOF.Init and XOF.Absorb of `m` (fewer than 168 bytes) and the SHAKE128
padding, before the permutation: the one padded block XORed into the zero state. -/
def xofPre (m : Bytes) : Lanes :=
  xorPrefix (Array.replicate 25 0) (fun i => padByte 168 0x1F m i) 168

/-- SHAKE128's absorbed state for a message of fewer than 168 bytes. -/
theorem absorb_xofPre (m : Bytes) (hm : m.size < 168) :
    absorb 168 0x1F m = keccakF (xofPre m) := by
  rw [absorb_eq 168 0x1F m (by decide), Nat.div_eq_of_lt hm, absorbA_succ]
  have h0 : absorbA 168 0x1F m 0 = Array.replicate 25 0 := rfl
  rw [h0]
  simp only [Nat.zero_mul, Nat.zero_add]
  rfl

/-- XOF.Init and XOF.Absorb of `inLen < 168` bytes with the SHAKE128 padding: the lanes stored
to `S` are `xofPre` of the input bytes. -/
theorem run_xofAbsorbS (pfx : String) (S inA : Arr) (inOff : Exp) (inLen : Nat) (σ : State)
    (hoff : ∀ y ∈ inOff.vars,
      y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ ∀ k < 25, y ≠ lane (pfx ++ "f") k)
    (hlen : inLen < 168) (ho : (eval σ inOff).toNat + inLen < 2 ^ 64)
    (hbytes : IsBytes σ inA (eval σ inOff).toNat inLen) :
    lanesOf (run (xofAbsorbS pfx S inA inOff inLen) σ) S =
      xofPre (bytesOf σ inA (eval σ inOff).toNat inLen) ∧
    (∀ a, a ≠ S → (run (xofAbsorbS pfx S inA inOff inLen) σ).arr a = σ.arr a) ∧
    (∀ y, y ∉ xofVars pfx → (run (xofAbsorbS pfx S inA inOff inLen) σ).get y = σ.get y) := by
  rw [xofAbsorbS, run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_one]
  obtain ⟨z1, z2, z3⟩ := run_zeroLanesS (pfx ++ "f") σ
  generalize run (zeroLanesS (pfx ++ "f")) σ = σ1 at z1 z2 z3
  have hio : eval σ1 inOff = eval σ inOff :=
    eval_congr _ _ _ (fun y hy => z2 y (fun k hk => Ne.symm ((hoff y hy).2.2 k hk)))
  have hb1 : IsBytes σ1 inA (eval σ inOff).toNat inLen := fun i hi => by
    rw [cell_eq_of_arr (z3 inA)]; exact hbytes i hi
  obtain ⟨x1, x2, x3⟩ := run_xorLanesS pfx (pfx ++ "f") inA inOff inLen σ1 (by omega)
    (lane_ne_j pfx) (lane_ne_x pfx) hoff (by rw [hio]; exact ho) (by rw [hio]; exact hb1)
  generalize run (xorLanesS pfx (pfx ++ "f") inA inOff inLen) σ1 = σ2 at x1 x2 x3
  obtain ⟨y1, y2, y3⟩ := run_xorConstS (pfx ++ "f") inLen 0x1F σ2 (by omega) (by decide)
  generalize run (xorConstS (pfx ++ "f") inLen 0x1F) σ2 = σ3 at y1 y2 y3
  obtain ⟨w1, w2, w3⟩ := run_xorConstS (pfx ++ "f") 167 0x80 σ3 (by decide) (by decide)
  generalize run (xorConstS (pfx ++ "f") 167 0x80) σ3 = σ4 at w1 w2 w3
  obtain ⟨s1, s2, s3, s4⟩ := run_storeLanesS (pfx ++ "f") S σ4
  refine ⟨?_, fun a ha => ?_, fun y hy => ?_⟩
  · rw [s1, w1, y1, x1, z1, hio, show (0x1F : UInt64).toUInt8 = 0x1F by decide,
      show (0x80 : UInt64).toUInt8 = 0x80 by decide]
    have hM : (bytesOf σ inA (eval σ inOff).toNat inLen).size = inLen := size_bytesOf _ _ _ _
    have hlb := lastBlock (Array.replicate 25 0) 168 0x1F (bytesOf σ inA (eval σ inOff).toNat inLen)
      (by simp) (by decide) (by decide) (by decide)
    rw [hM, Nat.div_eq_of_lt hlen, Nat.mod_eq_of_lt hlen] at hlb
    simp only [Nat.zero_mul, Nat.zero_add] at hlb
    rw [xofPre, hlb, xorPrefix_congr _ (fun i => (bytesOf σ inA (eval σ inOff).toNat inLen)[i]!)
      (fun i => (σ1.cell inA ((eval σ inOff).toNat + i)).toUInt8)
      inLen (fun i hi => by rw [bytesOf_get _ _ _ _ _ hi, cell_eq_of_arr (z3 inA)])]
  · rw [s3 a ha, w3 a, y3 a, x2 a, z3 a]
  · obtain ⟨hj, hx, hp⟩ := not_mem_xofVars pfx y hy
    have hl : ∀ k < 25, y ≠ lane (pfx ++ "f") k := not_lane_of_not_mem hp
    rw [s4 y, w2 y (hl _ (by decide)), y2 y (hl _ (by omega)), x3 y hj hx hl,
      z2 y (fun k hk => Ne.symm (hl k hk))]

/-! ## One block of XOF.Squeeze -/

/-- The names `xofBlockS pfx S outA` needs apart besides its own variables (which are apart
for every `pfx`). -/
structure XofNames (pfx : String) (S outA : Arr) : Prop where
  kS : pfx ++ "f" ++ "K" ≠ S
  oS : outA ≠ S
  oK : outA ≠ pfx ++ "f" ++ "K"

/-- One `xofBlockS`: the lanes are permuted, and the first 168 bytes of the permuted state go to
`outA[0 .. 168)`. -/
theorem run_xofBlockS (pfx : String) (S outA : Arr) (hn : XofNames pfx S outA) (σ : State)
    (hK : ∀ r < 24, σ.cell (pfx ++ "f" ++ "K") r = roundConstant r) :
    lanesOf (run (xofBlockS pfx S outA) σ) S = keccakF (lanesOf σ S) ∧
    (∀ i < 168, (run (xofBlockS pfx S outA) σ).cell outA i =
      (byteAt (keccakF (lanesOf σ S)) i).toUInt64) ∧
    (∀ c, 168 ≤ c → (run (xofBlockS pfx S outA) σ).cell outA c = σ.cell outA c) ∧
    (∀ j, 25 ≤ j → (run (xofBlockS pfx S outA) σ).cell S j = σ.cell S j) ∧
    (∀ a, a ≠ S → a ≠ outA → a ≠ pfx ++ "f" ++ "C" → a ≠ pfx ++ "f" ++ "B" →
      (run (xofBlockS pfx S outA) σ).arr a = σ.arr a) ∧
    (∀ y, y ∉ xofVars pfx → (run (xofBlockS pfx S outA) σ).get y = σ.get y) := by
  rw [xofBlockS, run_block_cons, run_block_cons, run_block_cons, run_block_one]
  obtain ⟨l1, l2, l3⟩ := run_loadLanesS (pfx ++ "f") S σ
  generalize run (loadLanesS (pfx ++ "f") S) σ = τ1 at l1 l2 l3
  obtain ⟨k1, k2⟩ := run_permuteS (pfx ++ "f") (pfx ++ "f" ++ "K") (roundNames_all _) τ1
    (fun r hr => by rw [cell_eq_of_arr (l3 _)]; exact hK r hr)
  have k3 : ∀ y, y ∉ permuteVars (pfx ++ "f") →
      (run (permuteS (pfx ++ "f") (pfx ++ "f" ++ "K")) τ1).get y = τ1.get y := fun y hy =>
    get_permuteS _ _ y hy τ1
  rw [l1] at k1
  generalize run (permuteS (pfx ++ "f") (pfx ++ "f" ++ "K")) τ1 = τ2 at k1 k2 k3
  obtain ⟨s1, s2, s3, s4⟩ := run_storeLanesS (pfx ++ "f") S τ2
  have hL3 : lanesV (run (storeLanesS (pfx ++ "f") S) τ2) (pfx ++ "f") =
      keccakF (lanesOf σ S) := by rw [lanesV_congr fun l _ => s4 _, k1]
  rw [k1] at s1
  generalize run (storeLanesS (pfx ++ "f") S) τ2 = τ3 at s1 s2 s3 s4 hL3
  have h0 : (eval τ3 (0 : Exp)).toNat = 0 := rfl
  obtain ⟨e1, e2, e3, e4⟩ := run_extractLanesS pfx (pfx ++ "f") outA 0 168 τ3 (by decide)
    (lane_ne_j pfx) (fun y hy => by simp [Exp.vars] at hy) (by rw [h0]; decide)
  rw [h0, hL3] at e1
  rw [h0] at e2
  refine ⟨?_, fun i hi => ?_, fun c hc => ?_, fun j hj => ?_, fun a h1 h2 _ _ => ?_,
    fun y hy => ?_⟩
  · unfold lanesOf State.cell; rw [e3 S (Ne.symm hn.oS)]; exact s1
  · have := e1 i hi; rwa [Nat.zero_add] at this
  · rw [e2 c (Or.inr (by omega)), cell_eq_of_arr (s3 outA hn.oS), cell_eq_of_arr (k2 outA),
      cell_eq_of_arr (l3 outA)]
  · rw [cell_eq_of_arr (e3 S (Ne.symm hn.oS)), s2 j hj, cell_eq_of_arr (k2 S),
      cell_eq_of_arr (l3 S)]
  · rw [e3 a h2, s3 a h1, k2 a, l3 a]
  · obtain ⟨hj, -, hp⟩ := not_mem_xofVars pfx y hy
    rw [e4 y hj, s4 y, k3 y hp, l2 y (fun k hk => Ne.symm (not_lane_of_not_mem hp k hk))]

/-! ## SHAKE128 -/

/-- Byte `168 t + i` of SHAKE128 is byte `i` of the state after `t + 1` permutations of
`xofPre`. -/
theorem shake128_get (m : Bytes) (hm : m.size < 168) (n t i : Nat) (hi : i < 168)
    (hn : 168 * t + i < n) :
    (shake128 m n)[168 * t + i]! = byteAt (iterF (t + 1) (xofPre m)) i := by
  have hs : shake128 m n = sqOut 168 (absorb 168 0x1F m) n := squeeze_eq 168 _ n (by decide)
  rw [hs, absorb_xofPre m hm, bget!]
  simp only [sqOut]
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]
  have h1 : (168 * t + i) / 168 = t := by omega
  have h2 : (168 * t + i) % 168 = i := by omega
  simp only [h1, h2]
  rfl

/-- After `t` blocks the lanes are `iterF t (xofPre m)`; the next `xofBlockS` writes bytes
`[168 t, 168 t + 168)` of SHAKE128 of `m` to `outA[0 .. 168)`. -/
theorem run_xofBlockS_shake (pfx : String) (S outA : Arr) (hn : XofNames pfx S outA)
    (σ : State) (hK : ∀ r < 24, σ.cell (pfx ++ "f" ++ "K") r = roundConstant r)
    (m : Bytes) (hm : m.size < 168) (t : Nat) (hS : lanesOf σ S = iterF t (xofPre m)) :
    lanesOf (run (xofBlockS pfx S outA) σ) S = iterF (t + 1) (xofPre m) ∧
    ∀ n, 168 * (t + 1) ≤ n → ∀ i < 168,
      (run (xofBlockS pfx S outA) σ).cell outA i = ((shake128 m n)[168 * t + i]!).toUInt64 := by
  obtain ⟨b1, b2, -⟩ := run_xofBlockS pfx S outA hn σ hK
  rw [hS, keccakF_iterF] at b1 b2
  refine ⟨b1, fun n hn i hi => ?_⟩
  rw [b2 i hi, shake128_get m hm n t i hi (by omega)]

/-- XOF.Init and XOF.Absorb, then `t + 1` blocks of XOF.Squeeze in a row: the lanes are the
absorbed state permuted `t` more times, and `outA[0 .. 168)` holds bytes `[168 t, 168 t + 168)` of
SHAKE128 of the input, for any output length `n ≥ 168 (t + 1)`. -/
theorem run_xofSeq (pfx : String) (S inA outA : Arr) (inOff : Exp) (inLen : Nat) (σ : State)
    (hn : XofNames pfx S outA)
    (hoff : ∀ y ∈ inOff.vars,
      y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "x" ∧ ∀ k < 25, y ≠ lane (pfx ++ "f") k)
    (hlen : inLen < 168) (ho : (eval σ inOff).toNat + inLen < 2 ^ 64)
    (hbytes : IsBytes σ inA (eval σ inOff).toNat inLen)
    (hK : ∀ r < 24, σ.cell (pfx ++ "f" ++ "K") r = roundConstant r) (t : Nat) :
    lanesOf (run (block (xofAbsorbS pfx S inA inOff inLen ::
        List.replicate (t + 1) (xofBlockS pfx S outA))) σ) S =
      iterF (t + 1) (xofPre (bytesOf σ inA (eval σ inOff).toNat inLen)) ∧
    ∀ n, 168 * (t + 1) ≤ n → ∀ i < 168,
      (run (block (xofAbsorbS pfx S inA inOff inLen ::
        List.replicate (t + 1) (xofBlockS pfx S outA))) σ).cell outA i =
        ((shake128 (bytesOf σ inA (eval σ inOff).toNat inLen) n)[168 * t + i]!).toUInt64 := by
  rw [run_block_cons]
  obtain ⟨a1, a2, -⟩ := run_xofAbsorbS pfx S inA inOff inLen σ hoff hlen ho hbytes
  have hM : (bytesOf σ inA (eval σ inOff).toNat inLen).size < 168 := by
    rw [size_bytesOf]; exact hlen
  generalize bytesOf σ inA (eval σ inOff).toNat inLen = M at a1 hM ⊢
  generalize run (xofAbsorbS pfx S inA inOff inLen) σ = ρ at a1 a2
  have hKC : pfx ++ "f" ++ "K" ≠ pfx ++ "f" ++ "C" := by simp
  have hKB : pfx ++ "f" ++ "K" ≠ pfx ++ "f" ++ "B" := by simp
  have claim : ∀ k, lanesOf (run (block (List.replicate k (xofBlockS pfx S outA))) ρ) S =
      iterF k (xofPre M) ∧ ∀ r < 24,
        (run (block (List.replicate k (xofBlockS pfx S outA))) ρ).cell (pfx ++ "f" ++ "K") r =
          roundConstant r := by
    intro k
    induction k with
    | zero =>
      refine ⟨a1, fun r hr => ?_⟩
      show ρ.cell _ r = _
      rw [cell_eq_of_arr (a2 _ hn.kS), hK r hr]
    | succ k ih =>
      rw [List.replicate_succ', run_block_append, run_block_one]
      obtain ⟨b1, -, -, -, b5, -⟩ := run_xofBlockS pfx S outA hn _ ih.2
      refine ⟨by rw [b1, ih.1, keccakF_iterF], fun r hr => ?_⟩
      rw [cell_eq_of_arr (b5 _ hn.kS (Ne.symm hn.oK) hKC hKB), ih.2 r hr]
  rw [List.replicate_succ', run_block_append, run_block_one]
  obtain ⟨c1, c2⟩ := run_xofBlockS_shake pfx S outA hn _ (claim t).2 M hM t (claim t).1
  exact ⟨c1, c2⟩

/-! ## The names at `genMatrixS` -/

/-- `genMatrixS pfx` absorbs from `pfx ++ "B"` and squeezes to `pfx ++ "C"` with prefix
`pfx ++ "h"` and state `pfx ++ "S"`: the names are apart whatever `pfx` is. -/
theorem genMatrix_xofNames (pfx : String) :
    XofNames (pfx ++ "h") (pfx ++ "S") (pfx ++ "C") := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [String.append_assoc, ne_eq, String.append_right_inj]; decide)

end KemImpl.Correct.Xof
