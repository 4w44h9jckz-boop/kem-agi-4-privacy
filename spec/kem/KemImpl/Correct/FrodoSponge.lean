import KemImpl.Correct.Sponge
import KemImpl.Correct.PolyCommon
import KemImpl.Frodo

/-!
# `KemImpl.Keccak.sponge` computes FIPS 202's sponge

The FrodoKEM programs hash with `KemImpl.Keccak.sponge` (absorb, then squeeze, each in its own
loops), not with ML-KEM's single-loop `spongeS`. `run_kSponge`: when the input and output
offsets are constants that do not wrap around, the rate is at most 200 bytes and the domain bits
are below `0x80`, the program writes at the output offset the bytes `KemSpec.Keccak.sponge`
computes from the input bytes, and changes no other array than its state, its round-constant
table and the output array outside the output. The proof reuses the pieces of
`KemImpl.Correct.Sponge`: `run_xorBytesS` and `run_extractS` (the byte loops), `run_keccakF`,
and the closed forms `absorb_eq`, `lastBlock` and `squeeze_eq`.
-/

namespace KemImpl.Correct.KSponge
open CT KemSpec KemSpec.Keccak
open KemImpl.Correct.Keccak (lanesOf toNat_toUInt64_lt KeccakNames run_keccakF)
open KemImpl.Correct.Sponge
open KemImpl.MLKEM (xorBytesS extractS addOff cst)

/-- The names the sponge with prefix `pfx` needs apart from its input and output arrays. -/
structure KSpongeNames (pfx : String) (inA outA : Arr) : Prop where
  keccak : KeccakNames (pfx ++ "f_") (pfx ++ "S")
  inS : inA ≠ pfx ++ "S"
  outS : outA ≠ pfx ++ "S"
  inRC : inA ≠ pfx ++ "f_" ++ "RC"
  outRC : outA ≠ pfx ++ "f_" ++ "RC"

theorem cell_of_arr' {σ τ : State} {a : Arr} (h : τ.arr a = σ.arr a) (j : Nat) :
    τ.cell a j = σ.cell a j := by
  unfold State.cell; rw [h]

/-- The input loop of a full block is `xorBytesS` at offset `inOff + blk · rate`. -/
theorem inLoop_eq (pfx : String) (S inA : Arr) (inOff : Exp) (rate : Nat) :
    forR (pfx ++ "j") 0 (.const rate.toUInt64) (block [
        ld (pfx ++ "x") inA (inOff + v (pfx ++ "blk") * .const rate.toUInt64 + v (pfx ++ "j")),
        KemImpl.Keccak.xorByte pfx S (v (pfx ++ "j")) (v (pfx ++ "x"))]) =
      xorBytesS pfx S inA (inOff + v (pfx ++ "blk") * cst rate) rate := rfl

theorem restLoop_eq (pfx : String) (S inA : Arr) (inOff : Exp) (full rate rest : Nat) :
    forR (pfx ++ "j") 0 (.const rest.toUInt64) (block [
        ld (pfx ++ "x") inA (inOff + .const (full * rate).toUInt64 + v (pfx ++ "j")),
        KemImpl.Keccak.xorByte pfx S (v (pfx ++ "j")) (v (pfx ++ "x"))]) =
      xorBytesS pfx S inA (inOff + cst (full * rate)) rest := rfl

theorem outLoop_eq (pfx : String) (S outA : Arr) (off : Exp) (n : Nat) (h : ∀ w, off ≠ .const w) :
    KemImpl.Keccak.squeezeBlock pfx S n outA off =
      block [KemImpl.Keccak.keccakF (pfx ++ "f_") S, extractS pfx S outA off n] := by
  unfold KemImpl.Keccak.squeezeBlock extractS
  congr
  unfold addOff
  split
  · rename_i w; exact absurd rfl (h 0)
  · rfl

/-- The loop over the full input blocks: block `m` XORs in bytes `[m rate, m rate + rate)` and
permutes. -/
theorem run_fullBlocks (pfx : String) (S : Arr) (rate : Nat) (ds : UInt8) (inA : Arr)
    (io inLen : Nat) (σ σ1 : State) (hK : KeccakNames (pfx ++ "f_") S) (hS : inA ≠ S)
    (hinRC : inA ≠ pfx ++ "f_" ++ "RC") (hr0 : 0 < rate) (hr : rate ≤ 200)
    (hin : io + inLen < 2 ^ 64) (hbytes : IsBytes σ inA io inLen)
    (z1 : lanesOf σ1 S = Array.replicate 25 0) (z2 : ∀ a, a ≠ S → σ1.arr a = σ.arr a) :
    lanesOf (run (forR (pfx ++ "blk") 0 (.const (inLen / rate).toUInt64)
      (block [forR (pfx ++ "j") 0 (.const rate.toUInt64) (block [
        ld (pfx ++ "x") inA (cst io + v (pfx ++ "blk") * .const rate.toUInt64 + v (pfx ++ "j")),
        KemImpl.Keccak.xorByte pfx S (v (pfx ++ "j")) (v (pfx ++ "x"))]),
      KemImpl.Keccak.keccakF (pfx ++ "f_") S])) σ1) S =
      absorbA rate ds (bytesOf σ inA io inLen) (inLen / rate) ∧
    (∀ a, a ≠ S → a ≠ pfx ++ "f_" ++ "RC" → (run (forR (pfx ++ "blk") 0
      (.const (inLen / rate).toUInt64)
      (block [forR (pfx ++ "j") 0 (.const rate.toUInt64) (block [
        ld (pfx ++ "x") inA (cst io + v (pfx ++ "blk") * .const rate.toUInt64 + v (pfx ++ "j")),
        KemImpl.Keccak.xorByte pfx S (v (pfx ++ "j")) (v (pfx ++ "x"))]),
      KemImpl.Keccak.keccakF (pfx ++ "f_") S])) σ1).arr a = σ.arr a) := by
  have hfull : inLen / rate < 2 ^ 64 := by
    have := Nat.div_le_self inLen rate; omega
  generalize hM : bytesOf σ inA io inLen = M
  have hMsz : M.size = inLen := by rw [← hM, size_bytesOf]
  have hMget : ∀ i < inLen, M[i]! = (σ.cell inA (io + i)).toUInt8 := fun i hi => by
    rw [← hM, bytesOf_get _ _ _ _ _ hi]
  rw [inLoop_eq]
  refine PolyProof.run_forR (pfx ++ "blk") (.const (inLen / rate).toUInt64)
    (block [xorBytesS pfx S inA (cst io + v (pfx ++ "blk") * cst rate) rate,
      KemImpl.Keccak.keccakF (pfx ++ "f_") S]) σ1 (inLen / rate) hfull rfl
    (fun m τ => lanesOf τ S = absorbA rate ds M m ∧
      ∀ a, a ≠ S → a ≠ pfx ++ "f_" ++ "RC" → τ.arr a = σ.arr a)
    ⟨by rw [z1]; unfold absorbA; simp, fun a h1 _ => z2 a h1⟩ ?_
  intro m hm τ ⟨l1, l2⟩
  rw [run_block_cons, run_block_cons, run_block_nil]
  have hb : (τ.set (pfx ++ "blk") m.toUInt64).get (pfx ++ "blk") = m.toUInt64 :=
    State.get_set_self _ _ _
  have hmr : m * rate + rate ≤ inLen := by
    have := mul_add_le m (inLen / rate) rate hm
    have := Nat.div_mul_le_self inLen rate
    omega
  have hoff : (eval (τ.set (pfx ++ "blk") m.toUInt64)
      (cst io + v (pfx ++ "blk") * cst rate)).toNat = io + m * rate := by
    have e := eval_vb_mul (τ.set (pfx ++ "blk") m.toUInt64) (pfx ++ "blk") m rate hb
      (by omega) (by omega) (by omega)
    show (eval _ (cst io) + eval _ (v (pfx ++ "blk") * cst rate)).toNat = _
    rw [UInt64.toNat_add, e, eval_cst _ io (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨x1, -, x3⟩ := run_xorBytesS pfx S inA (cst io + v (pfx ++ "blk") * cst rate) rate
    (τ.set (pfx ++ "blk") m.toUInt64) hr hS
    (fun y hy => by
      simp [Exp.vars, cst] at hy; subst hy
      refine ⟨?_, ?_, ?_⟩ <;> sne)
    (by rw [hoff]; omega)
    (by
      rw [hoff]; intro i hi
      rw [State.cell_set, cell_of_arr' (l2 inA hS hinRC)]
      have := hbytes (m * rate + i) (by omega); rwa [Nat.add_assoc])
  rw [hoff] at x1
  generalize run (xorBytesS pfx S inA (cst io + v (pfx ++ "blk") * cst rate) rate)
    (τ.set (pfx ++ "blk") m.toUInt64) = τ2 at x1 x3
  obtain ⟨k1, -, k3⟩ := run_keccakF (pfx ++ "f_") S hK τ2
  refine ⟨?_, fun a h1 h2 => by rw [k3 a h1 h2, x3 a h1]; exact l2 a h1 h2⟩
  rw [k1, x1, absorbA_succ]
  apply congrArg keccakF
  have hl : lanesOf (τ.set (pfx ++ "blk") m.toUInt64) S = lanesOf τ S := rfl
  rw [hl, l1]
  apply xorPrefix_congr
  intro i hi
  unfold padByte
  rw [ite_eq_left (by rw [hMsz]; omega), hMget _ (by omega), State.cell_set,
    cell_of_arr' (l2 inA hS hinRC), Nat.add_assoc]

/-- After the absorbing loops: one more permutation gives FIPS 202's absorbed state. -/
theorem run_absorb (pfx : String) (rate : Nat) (ds : UInt64) (inA : Arr) (io inLen : Nat)
    (σ : State) (hK : KeccakNames (pfx ++ "f_") (pfx ++ "S")) (hS : inA ≠ pfx ++ "S")
    (hinRC : inA ≠ pfx ++ "f_" ++ "RC") (hr0 : 0 < rate) (hr : rate ≤ 200)
    (hds : ds.toNat < 0x80) (hin : io + inLen < 2 ^ 64) (hbytes : IsBytes σ inA io inLen) :
    keccakF (lanesOf (run (KemImpl.Keccak.absorb pfx (pfx ++ "S") rate ds inA (cst io) inLen) σ)
        (pfx ++ "S")) =
      absorbA rate ds.toUInt8 (bytesOf σ inA io inLen) (inLen / rate + 1) ∧
    (∀ a, a ≠ pfx ++ "S" → a ≠ pfx ++ "f_" ++ "RC" →
      (run (KemImpl.Keccak.absorb pfx (pfx ++ "S") rate ds inA (cst io) inLen) σ).arr a =
        σ.arr a) := by
  generalize hSdef : pfx ++ "S" = S at hK hS ⊢
  have hfr : inLen / rate * rate ≤ inLen := Nat.div_mul_le_self inLen rate
  have hrest : inLen % rate < rate := Nat.mod_lt _ hr0
  have hdm : inLen / rate * rate + inLen % rate = inLen := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod inLen rate
  have hMsz : (bytesOf σ inA io inLen).size = inLen := size_bytesOf _ _ _ _
  have hMget : ∀ i < inLen, (bytesOf σ inA io inLen)[i]! = (σ.cell inA (io + i)).toUInt8 :=
    fun i hi => bytesOf_get _ _ _ _ _ hi
  unfold KemImpl.Keccak.absorb
  rw [run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_nil]
  obtain ⟨z1, z2, -⟩ := run_zero (pfx ++ "z") S σ
  obtain ⟨l1, l2⟩ := run_fullBlocks pfx S rate ds.toUInt8 inA io inLen σ _ hK hS hinRC hr0 hr hin
    hbytes z1 z2
  generalize run (forR (pfx ++ "blk") 0 (.const (inLen / rate).toUInt64) _)
    (run (forR (pfx ++ "z") 0 25 (st S (v (pfx ++ "z")) 0)) σ) = σ2 at l1 l2
  rw [restLoop_eq]
  have hoff : (eval σ2 (cst io + cst (inLen / rate * rate))).toNat = io + inLen / rate * rate := by
    show (eval σ2 (cst io) + eval σ2 (cst (inLen / rate * rate))).toNat = _
    rw [UInt64.toNat_add, eval_cst _ io (by omega), eval_cst _ _ (by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨x1, -, x3⟩ := run_xorBytesS pfx S inA (cst io + cst (inLen / rate * rate)) (inLen % rate)
    σ2 (by omega) hS (fun y hy => by simp [Exp.vars, cst] at hy) (by rw [hoff]; omega)
    (by
      rw [hoff]; intro i hi
      rw [cell_of_arr' (l2 inA hS hinRC)]
      have := hbytes (inLen / rate * rate + i) (by omega); rwa [Nat.add_assoc])
  rw [hoff, l1] at x1
  generalize run (xorBytesS pfx S inA (cst io + cst (inLen / rate * rate)) (inLen % rate)) σ2 = σ3
    at x1 x3
  obtain ⟨y1, -, y3⟩ := run_xorByte pfx S (.const (inLen % rate).toUInt64) (.const ds) σ3 ds.toUInt8
    (by show ((inLen % rate).toUInt64).toNat < 200; rw [toNat_toUInt64_lt _ (by omega)]; omega)
    (by show ds = _; rw [toUInt8_toUInt64 _ (by omega)])
    (by simp [Exp.vars]) (by simp [Exp.vars])
  rw [show (eval σ3 (.const (inLen % rate).toUInt64)).toNat = inLen % rate from
    toNat_toUInt64_lt _ (by omega), x1] at y1
  generalize run (KemImpl.Keccak.xorByte pfx S (.const (inLen % rate).toUInt64) (.const ds)) σ3 = σ4
    at y1 y3
  obtain ⟨w1, -, w3⟩ := run_xorByte pfx S (.const (rate - 1).toUInt64) 0x80 σ4 0x80
    (by show ((rate - 1).toUInt64).toNat < 200; rw [toNat_toUInt64_lt _ (by omega)]; omega) rfl
    (by simp [Exp.vars]) (by simp [Exp.vars])
  rw [show (eval σ4 (.const (rate - 1).toUInt64)).toNat = rate - 1 from
    toNat_toUInt64_lt _ (by omega), y1] at w1
  refine ⟨?_, fun a h1 h2 => ?_⟩
  · rw [w1, absorbA_succ]
    have hs : (absorbA rate ds.toUInt8 (bytesOf σ inA io inLen) (inLen / rate)).size = 25 := by
      rw [← l1]; simp [lanesOf]
    have LB := lastBlock _ rate ds.toUInt8 (bytesOf σ inA io inLen) hs hr0 hr
      (by rw [UInt64.toNat_toUInt8]; omega)
    rw [hMsz] at LB
    rw [LB]
    apply congrArg keccakF
    apply congrArg (fun s => stepX (stepX s ds.toUInt8 (inLen % rate)) 0x80 (rate - 1))
    apply xorPrefix_congr
    intro i hi
    rw [hMget _ (by omega), cell_of_arr' (l2 inA hS hinRC), Nat.add_assoc]
  · rw [w3 a h1, y3 a h1, x3 a h1, l2 a h1 h2]

theorem divmod_block (rate m t : Nat) (_hr : 0 < rate) (ht : t < rate) :
    (m * rate + t) / rate = m ∧ (m * rate + t) % rate = t := by
  refine ⟨Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega), ?_⟩
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt ht]

theorem squeezeBlock_eq (pfx : String) (S outA : Arr) (o e : Exp) (n : Nat) :
    KemImpl.Keccak.squeezeBlock pfx S n outA (o + e) =
      block [KemImpl.Keccak.keccakF (pfx ++ "f_") S, extractS pfx S outA (o + e) n] := rfl

/-- One output block: permute, then write `n` bytes of the state at `off`. -/
theorem run_squeezeBlock (pfx : String) (S outA : Arr) (o e : Exp) (n : Nat) (σ : State)
    (hK : KeccakNames (pfx ++ "f_") S) (hS : outA ≠ S) (hRC : outA ≠ pfx ++ "f_" ++ "RC")
    (hn : n ≤ 200) (hoff : ∀ y ∈ (o + e).vars, y ≠ pfx ++ "j" ∧ y ≠ pfx ++ "l")
    (hk : ∀ y ∈ (o + e).vars, y ∉ (KemImpl.Keccak.keccakF (pfx ++ "f_") S).wv)
    (ho : (eval σ (o + e)).toNat + n < 2 ^ 64) :
    lanesOf (run (KemImpl.Keccak.squeezeBlock pfx S n outA (o + e)) σ) S =
      keccakF (lanesOf σ S) ∧
    (∀ i < n, (run (KemImpl.Keccak.squeezeBlock pfx S n outA (o + e)) σ).cell outA
      ((eval σ (o + e)).toNat + i) = (byteAt (keccakF (lanesOf σ S)) i).toUInt64) ∧
    (∀ c, (c < (eval σ (o + e)).toNat ∨ (eval σ (o + e)).toNat + n ≤ c) →
      (run (KemImpl.Keccak.squeezeBlock pfx S n outA (o + e)) σ).cell outA c = σ.cell outA c) ∧
    (∀ a, a ≠ S → a ≠ outA → a ≠ pfx ++ "f_" ++ "RC" →
      (run (KemImpl.Keccak.squeezeBlock pfx S n outA (o + e)) σ).arr a = σ.arr a) := by
  rw [squeezeBlock_eq, run_block_cons, run_block_cons, run_block_nil]
  obtain ⟨k1, -, k3⟩ := run_keccakF (pfx ++ "f_") S hK σ
  have hev : eval (run (KemImpl.Keccak.keccakF (pfx ++ "f_") S) σ) (o + e) = eval σ (o + e) :=
    eval_congr _ _ _ (fun y hy => run_get_of_not_mem _ _ (hk y hy) σ)
  obtain ⟨x1, x2, x3⟩ := run_extractS pfx S outA (o + e) n
    (run (KemImpl.Keccak.keccakF (pfx ++ "f_") S) σ) hn hS hoff (by rw [hev]; exact ho)
  rw [hev, k1] at x1
  rw [hev] at x2
  have hS' : (run (KemImpl.Keccak.keccakF (pfx ++ "f_") S) σ).arr outA = σ.arr outA :=
    k3 outA hS hRC
  refine ⟨?_, x1, fun c hc => by rw [x2 c hc, cell_of_arr' hS'], fun a h1 h2 h3 => ?_⟩
  · rw [lanesOf_congr _ _ S (x3 S (Ne.symm hS)), k1]
  · rw [x3 a h2, k3 a h1 h3]

/-- The squeezing loops: from a state whose permutation is `A1`, the `outLen` bytes at `oo`
are FIPS 202's output from `A1`. -/
theorem run_squeeze (pfx : String) (S outA : Arr) (rate oo outLen : Nat) (σ : State)
    (hK : KeccakNames (pfx ++ "f_") S) (hS : outA ≠ S) (hRC : outA ≠ pfx ++ "f_" ++ "RC")
    (hr0 : 0 < rate) (hr : rate ≤ 200) (hout : oo + outLen < 2 ^ 64)
    (hob : pfx ++ "ob" ∉ (KemImpl.Keccak.keccakF (pfx ++ "f_") S).wv) :
    (∀ i < outLen, (run (KemImpl.Keccak.squeeze pfx S rate outA (cst oo) outLen) σ).cell outA
      (oo + i) = (byteAt (iterF (i / rate) (keccakF (lanesOf σ S))) (i % rate)).toUInt64) ∧
    (∀ c, (c < oo ∨ oo + outLen ≤ c) →
      (run (KemImpl.Keccak.squeeze pfx S rate outA (cst oo) outLen) σ).cell outA c =
        σ.cell outA c) ∧
    (∀ a, a ≠ S → a ≠ outA → a ≠ pfx ++ "f_" ++ "RC" →
      (run (KemImpl.Keccak.squeeze pfx S rate outA (cst oo) outLen) σ).arr a = σ.arr a) := by
  have hfr : outLen / rate * rate ≤ outLen := Nat.div_mul_le_self outLen rate
  have hrest : outLen % rate < rate := Nat.mod_lt _ hr0
  have hdm : outLen / rate * rate + outLen % rate = outLen := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod outLen rate
  have hfull : outLen / rate < 2 ^ 64 := by
    have := Nat.div_le_self outLen rate; omega
  generalize hP : lanesOf σ S = P
  unfold KemImpl.Keccak.squeeze
  rw [run_block_cons, run_block_cons, run_block_nil]
  have L := PolyProof.run_forR (pfx ++ "ob") (.const (outLen / rate).toUInt64)
    (KemImpl.Keccak.squeezeBlock pfx S rate outA (cst oo + v (pfx ++ "ob") * .const rate.toUInt64))
    σ (outLen / rate) hfull rfl
    (fun m τ => lanesOf τ S = iterF m P ∧
      (∀ i < m * rate, τ.cell outA (oo + i) =
        (byteAt (iterF (i / rate) (keccakF P)) (i % rate)).toUInt64) ∧
      (∀ c, (c < oo ∨ oo + m * rate ≤ c) → τ.cell outA c = σ.cell outA c) ∧
      (∀ a, a ≠ S → a ≠ outA → a ≠ pfx ++ "f_" ++ "RC" → τ.arr a = σ.arr a))
    ⟨hP, fun i hi => absurd hi (by simp), fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    (by
      intro m hm τ ⟨l1, l2, l3, l4⟩
      have hmr : m * rate + rate ≤ outLen := by
        have := mul_add_le m (outLen / rate) rate hm; omega
      have hb : (τ.set (pfx ++ "ob") m.toUInt64).get (pfx ++ "ob") = m.toUInt64 :=
        State.get_set_self _ _ _
      have hoff : (eval (τ.set (pfx ++ "ob") m.toUInt64)
          (cst oo + v (pfx ++ "ob") * .const rate.toUInt64)).toNat = oo + m * rate := by
        have e := eval_vb_mul (τ.set (pfx ++ "ob") m.toUInt64) (pfx ++ "ob") m rate hb
          (by omega) (by omega) (by omega)
        show (eval _ (cst oo) + eval _ (v (pfx ++ "ob") * cst rate)).toNat = _
        rw [UInt64.toNat_add, e, eval_cst _ oo (by omega), Nat.mod_eq_of_lt (by omega)]
      obtain ⟨s1, s2, s3, s4⟩ := run_squeezeBlock pfx S outA (cst oo)
        (v (pfx ++ "ob") * .const rate.toUInt64) rate (τ.set (pfx ++ "ob") m.toUInt64) hK hS hRC hr
        (fun y hy => by
          simp [Exp.vars, cst] at hy; subst hy; refine ⟨?_, ?_⟩ <;> sne)
        (fun y hy => by simp [Exp.vars, cst] at hy; subst hy; exact hob)
        (by rw [hoff]; omega)
      rw [hoff] at s2 s3
      have hl : lanesOf (τ.set (pfx ++ "ob") m.toUInt64) S = lanesOf τ S := rfl
      rw [hl, l1, keccakF_iterF] at s1 s2
      refine ⟨s1, fun i hi => ?_, fun c hc => ?_, fun a h1 h2 h3 => ?_⟩
      · by_cases him : i < m * rate
        · rw [s3 _ (Or.inl (by omega)), State.cell_set, l2 i him]
        · rw [Nat.add_mul, Nat.one_mul] at hi
          have hi1 : i - m * rate < rate := by omega
          have := s2 (i - m * rate) hi1
          rw [show oo + m * rate + (i - m * rate) = oo + i by omega] at this
          rw [this]
          obtain ⟨e1, e2⟩ := divmod_block rate m (i - m * rate) hr0 hi1
          rw [show m * rate + (i - m * rate) = i by omega] at e1 e2
          rw [e1, e2]; rfl
      · rw [Nat.add_mul, Nat.one_mul] at hc
        rw [s3 c (by omega), State.cell_set, l3 c (by omega)]
      · rw [s4 a h1 h2 h3]; exact l4 a h1 h2 h3)
  obtain ⟨l1, l2, l3, l4⟩ := L
  generalize run (forR (pfx ++ "ob") 0 (.const (outLen / rate).toUInt64) _) σ = σ1 at l1 l2 l3 l4
  by_cases h0 : outLen % rate = 0
  · simp only [h0, ite_true, run]
    rw [h0, Nat.add_zero] at hdm
    rw [hdm] at l2 l3
    exact ⟨l2, l3, l4⟩
  · simp only [h0, ite_false]
    have hoff : (eval σ1 (cst oo + .const (outLen / rate * rate).toUInt64)).toNat =
        oo + outLen / rate * rate := by
      show (eval σ1 (cst oo) + eval σ1 (cst (outLen / rate * rate))).toNat = _
      rw [UInt64.toNat_add, eval_cst _ oo (by omega), eval_cst _ _ (by omega),
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨s1, s2, s3, s4⟩ := run_squeezeBlock pfx S outA (cst oo)
      (.const (outLen / rate * rate).toUInt64) (outLen % rate) σ1 hK hS hRC (by omega)
      (fun y hy => by simp [Exp.vars, cst] at hy) (fun y hy => by simp [Exp.vars, cst] at hy)
      (by rw [hoff]; omega)
    rw [hoff] at s2 s3
    rw [l1, keccakF_iterF] at s2
    refine ⟨fun i hi => ?_, fun c hc => ?_, fun a h1 h2 h3 => ?_⟩
    · by_cases him : i < outLen / rate * rate
      · rw [s3 _ (Or.inl (by omega)), l2 i him]
      · have hi1 : i - outLen / rate * rate < rate := by omega
        have := s2 (i - outLen / rate * rate) (by omega)
        rw [show oo + outLen / rate * rate + (i - outLen / rate * rate) = oo + i by omega] at this
        rw [this]
        obtain ⟨e1, e2⟩ := divmod_block rate (outLen / rate) (i - outLen / rate * rate) hr0 hi1
        rw [show outLen / rate * rate + (i - outLen / rate * rate) = i by omega] at e1 e2
        rw [e1, e2]; rfl
    · rw [s3 c (by omega), l3 c (by omega)]
    · rw [s4 a h1 h2 h3]; exact l4 a h1 h2 h3

/-- **The sponge.** `KemImpl.Keccak.sponge` with constant offsets writes FIPS 202's sponge output
of its input bytes, and changes no other array than its state, its round-constant table, and
the output array outside the output. -/
theorem run_kSponge (pfx : String) (rate : Nat) (ds : UInt64) (inA : Arr) (io inLen : Nat)
    (outA : Arr) (oo outLen : Nat) (σ : State) (hn : KSpongeNames pfx inA outA)
    (hob : pfx ++ "ob" ∉ (KemImpl.Keccak.keccakF (pfx ++ "f_") (pfx ++ "S")).wv)
    (hr0 : 0 < rate) (hr : rate ≤ 200) (hds : ds.toNat < 0x80) (hin : io + inLen < 2 ^ 64)
    (hout : oo + outLen < 2 ^ 64) (hbytes : IsBytes σ inA io inLen) :
    bytesOf (run (KemImpl.Keccak.sponge pfx rate ds inA (cst io) inLen outA (cst oo) outLen) σ)
        outA oo outLen = sponge rate ds.toUInt8 (bytesOf σ inA io inLen) outLen ∧
    IsBytes (run (KemImpl.Keccak.sponge pfx rate ds inA (cst io) inLen outA (cst oo) outLen) σ)
      outA oo outLen ∧
    (∀ c, (c < oo ∨ oo + outLen ≤ c) →
      (run (KemImpl.Keccak.sponge pfx rate ds inA (cst io) inLen outA (cst oo) outLen) σ).cell
        outA c = σ.cell outA c) ∧
    (∀ a, a ≠ pfx ++ "S" → a ≠ outA → a ≠ pfx ++ "f_" ++ "RC" →
      (run (KemImpl.Keccak.sponge pfx rate ds inA (cst io) inLen outA (cst oo) outLen) σ).arr a =
        σ.arr a) := by
  obtain ⟨hK, hinS, houtS, hinRC, houtRC⟩ := hn
  unfold KemImpl.Keccak.sponge
  rw [run_block_cons, run_block_cons, run_block_nil]
  obtain ⟨a1, a2⟩ := run_absorb pfx rate ds inA io inLen σ hK hinS hinRC hr0 hr hds hin hbytes
  generalize run (KemImpl.Keccak.absorb pfx (pfx ++ "S") rate ds inA (cst io) inLen) σ = σ1
    at a1 a2
  obtain ⟨q1, q2, q3⟩ := run_squeeze pfx (pfx ++ "S") outA rate oo outLen σ1 hK houtS houtRC hr0 hr
    hout hob
  rw [a1] at q1
  have hval : ∀ i < outLen, (run (KemImpl.Keccak.squeeze pfx (pfx ++ "S") rate outA (cst oo)
      outLen) σ1).cell outA (oo + i) = (byteAt (iterF (i / rate)
        (absorbA rate ds.toUInt8 (bytesOf σ inA io inLen) (inLen / rate + 1))) (i % rate)).toUInt64 :=
    q1
  refine ⟨?_, fun i hi => ?_, fun c hc => by rw [q2 c hc, cell_of_arr' (a2 outA houtS houtRC)],
    fun a h1 h2 h3 => by rw [q3 a h1 h2 h3, a2 a h1 h3]⟩
  · have hab := absorb_eq rate ds.toUInt8 (bytesOf σ inA io inLen) hr0
    rw [size_bytesOf] at hab
    rw [sponge, hab, squeeze_eq _ _ _ hr0]
    apply bytes_ext
    simp only [bytesOf, sqOut]
    exact congrArg (Array.ofFn (n := outLen)) (funext fun i => by rw [hval i i.2]; simp <;> rfl)
  · rw [hval i hi, UInt8.toNat_toUInt64]
    exact Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)

/-! ## The variables the sponge writes -/

/-- Every variable the sponge with prefix `pfx` writes is one of its own. -/
def spongeVars (pfx : String) : List Var :=
  [pfx ++ "z", pfx ++ "blk", pfx ++ "j", pfx ++ "x", pfx ++ "l", pfx ++ "ob"] ++
    (KemImpl.Keccak.keccakF (pfx ++ "f_") (pfx ++ "S")).wv

theorem wv_xorByte (pfx : String) (S : Arr) (j b : Exp) :
    (KemImpl.Keccak.xorByte pfx S j b).wv = [pfx ++ "l"] := by
  simp [KemImpl.Keccak.xorByte, Stmt.wv_block, Stmt.wv, ld, st]

theorem mem_wv_sponge (pfx : String) (rate : Nat) (ds : UInt64) (inA : Arr) (inOff : Exp)
    (inLen : Nat) (outA : Arr) (outOff : Exp) (outLen : Nat) (y : Var)
    (hy : y ∈ (KemImpl.Keccak.sponge pfx rate ds inA inOff inLen outA outOff outLen).wv) :
    y ∈ spongeVars pfx := by
  unfold KemImpl.Keccak.sponge KemImpl.Keccak.absorb KemImpl.Keccak.squeeze
    KemImpl.Keccak.squeezeBlock at hy
  unfold spongeVars
  simp only [Stmt.wv_block, Stmt.wv, forR, ld, st, List.flatMap_cons, List.flatMap_nil,
    List.mem_append, List.mem_cons, wv_xorByte, List.append_nil] at hy
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  split at hy <;> (revert hy; simp +contextual [block, Stmt.wv, or_imp])

/-! ## FrodoKEM's `SHAKE` -/

/-- `KemImpl.Frodo.shake p`: SHAKE128 or SHAKE256 as `p` says, from `inLen` bytes at `io` of
`inA` to `outLen` bytes at `oo` of `outA`, with the prefix `h_`. -/
theorem run_fshake (p : KemSpec.Frodo.Params) (inA : Arr) (io inLen : Nat) (outA : Arr)
    (oo outLen : Nat) (σ : State) (hn : KSpongeNames "h_" inA outA)
    (hin : io + inLen < 2 ^ 64) (hout : oo + outLen < 2 ^ 64) (hbytes : IsBytes σ inA io inLen) :
    bytesOf (run (KemImpl.Frodo.shake p inA io inLen outA oo outLen) σ) outA oo outLen =
      p.shake (bytesOf σ inA io inLen) outLen ∧
    IsBytes (run (KemImpl.Frodo.shake p inA io inLen outA oo outLen) σ) outA oo outLen ∧
    (∀ c, (c < oo ∨ oo + outLen ≤ c) →
      (run (KemImpl.Frodo.shake p inA io inLen outA oo outLen) σ).cell outA c = σ.cell outA c) ∧
    (∀ a, a ≠ "h_S" → a ≠ outA → a ≠ "h_f_RC" →
      (run (KemImpl.Frodo.shake p inA io inLen outA oo outLen) σ).arr a = σ.arr a) := by
  have hob : "h_" ++ "ob" ∉ (KemImpl.Keccak.keccakF ("h_" ++ "f_") ("h_" ++ "S")).wv := by
    decide +kernel
  unfold KemImpl.Frodo.shake KemSpec.Frodo.Params.shake
  split
  · have := run_kSponge "h_" 136 0x1F inA io inLen outA oo outLen σ hn hob (by decide) (by decide)
      (by decide) hin hout hbytes
    exact this
  · have := run_kSponge "h_" 168 0x1F inA io inLen outA oo outLen σ hn hob (by decide) (by decide)
      (by decide) hin hout hbytes
    exact this

theorem wv_fshake (p : KemSpec.Frodo.Params) (inA : Arr) (io inLen : Nat) (outA : Arr)
    (oo outLen : Nat) (y : Var) (hy : y ∈ (KemImpl.Frodo.shake p inA io inLen outA oo outLen).wv) :
    y ∈ spongeVars "h_" := by
  unfold KemImpl.Frodo.shake at hy
  split at hy <;> exact mem_wv_sponge _ _ _ _ _ _ _ _ _ y hy
