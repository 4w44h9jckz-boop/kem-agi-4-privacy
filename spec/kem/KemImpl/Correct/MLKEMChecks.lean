import KemImpl.Correct.MLKEMRefine

/-!
# The input checks of FIPS 203 Sections 7.2 and 7.3

`ekCheckProg p` and `dkCheckProg p` (`KemImpl/MLKEM.lean`) read a key of fixed length, one byte
per cell, and set the variable `Mok`. A program's lengths are fixed when it is built, so the type
checks on the lengths are the caller's: `progCheckEk` and `progCheckDk` run them first and then
the program, as `KemCheck/MLKEM.lean` does on the test vectors.

- `mlkem_ekCheck`: on every encapsulation key of `384k + 32` bytes, `ekCheckProg` sets `Mok` to
  1 if `checkEncapsKey` holds (Section 7.2, the modulus check
  `ByteEncode_12(ByteDecode_12(ek[0 : 384k])) = ek[0 : 384k]`) and to 0 if it does not.
- `mlkem_dkCheck`: on every decapsulation key of `768k + 96` bytes, `dkCheckProg` sets `Mok` to
  1 if `H(dk[384k : 768k + 32]) = dk[768k + 32 : 768k + 64]` (Section 7.3, the hash check) and to
  0 if not.
- `mlkem_inputChecks`: with the type checks, `progCheckEk` and `progCheckDk` return what
  `checkEncapsKey` and `checkDecapsInput` return, on every input.

The modulus check runs ByteDecode_12 and ByteEncode_12 (`Codec.run_decodeS_12`,
`Codec.run_encodeS_12`) over the `k` slices and compares with `memEq` (`run_memEq`); the hash
check runs SHA3-256 through the sponge program (`Sponge.run_sha3_256S`).
-/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc cst polyAt decodeS encodeS copyS sha3_256S ekCheckProg dkCheckProg)
open KemImpl.Correct (bytesOf polyOf IsBytes IsCoeffs Loc.base progInputs bytesOf_progInputs
  isBytes_progInputs)
open KemImpl.Correct.Codec (EncodeNames DecodeNames CopyNames run_encodeS_12 run_decodeS_12
  run_copyS)
open KemImpl.Correct.Sponge (SpongeNames run_sha3_256S)

/-! ## The modulus check (Section 7.2) -/

/-- The loop of `ekCheckProg`, over the `k` slices of 384 bytes. -/
def ekCheckLoop (k : Nat) : Stmt :=
  forR ("M" ++ "i") 0 (cst k) (block [
    decodeS ("M" ++ "d") 12 ⟨"ek", v ("M" ++ "i") * 384⟩ (polyAt ("M" ++ "T") (v ("M" ++ "i"))),
    encodeS ("M" ++ "e") 12 (polyAt ("M" ++ "T") (v ("M" ++ "i")))
      ⟨"M" ++ "B", v ("M" ++ "i") * 384⟩])

theorem ekCheckProg_eq (p : Params) : ekCheckProg p = block [
    ekCheckLoop p.k, memEq ("M" ++ "q") "Mok" "ek" ("M" ++ "B") (384 * p.k)] := rfl

theorem ite_of_iff {α : Type} {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a b : α) :
    (if P then a else b) = if Q then a else b := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

theorem base_mul384 (τ : State) (A : Arr) (i : Var) (m : Nat) (h : τ.get i = m.toUInt64)
    (hm : m < 2 ^ 50) : Loc.base τ (⟨A, v i * 384⟩ : Loc) = 384 * m := by
  unfold Loc.base
  rw [eval_mulc τ i m 384 384 rfl h, w_toNat _ (by omega), Nat.mul_comm]

/-- The loop of `ekCheckProg`: for each `j < k`, cells `[384 j, 384 j + 384)` of `MB` hold
ByteEncode_12(ByteDecode_12) of the same cells of `ek`, and `ek` does not change. -/
theorem run_ekCheckLoop (k : Nat) (hk : k ≤ 4) (σ : State) (hB : IsBytes σ "ek" 0 (384 * k)) :
    (run (ekCheckLoop k) σ).arr "ek" = σ.arr "ek" ∧
    ∀ j < k,
      bytesOf (run (ekCheckLoop k) σ) ("M" ++ "B") (384 * j) 384 =
        byteEncode 12 (byteDecode 12 (bytesOf σ "ek" (384 * j) 384)) ∧
      IsBytes (run (ekCheckLoop k) σ) ("M" ++ "B") (384 * j) 384 := by
  unfold ekCheckLoop
  have dN : DecodeNames ("M" ++ "d") 12 ⟨"ek", v ("M" ++ "i") * 384⟩
      (polyAt ("M" ++ "T") (v ("M" ++ "i"))) := by names_ok
  have eN : EncodeNames ("M" ++ "e") (polyAt ("M" ++ "T") (v ("M" ++ "i")))
      ⟨"M" ++ "B", v ("M" ++ "i") * 384⟩ := by names_ok
  have iD : ("M" ++ "i") ∉ (decodeS ("M" ++ "d") 12 ⟨"ek", v ("M" ++ "i") * 384⟩
      (polyAt ("M" ++ "T") (v ("M" ++ "i")))).wv := by decide +kernel
  have hTB : ("M" ++ "T" : Arr) ≠ "M" ++ "B" := by decide
  have hTE : ("M" ++ "T" : Arr) ≠ "ek" := by decide
  have hBE : ("M" ++ "B" : Arr) ≠ "ek" := by decide
  refine PolyProof.run_forR ("M" ++ "i") (cst k) _ σ k (by omega) rfl
    (fun m τ => τ.arr "ek" = σ.arr "ek" ∧ ∀ j < m,
      bytesOf τ ("M" ++ "B") (384 * j) 384 =
        byteEncode 12 (byteDecode 12 (bytesOf σ "ek" (384 * j) 384)) ∧
      IsBytes τ ("M" ++ "B") (384 * j) 384)
    ⟨rfl, fun j hj => absurd hj (by omega)⟩ ?_
  intro m hm τ ⟨R, I⟩
  rw [run_block_cons, run_block_cons, run_block_nil]
  have g1 : (τ.set ("M" ++ "i") m.toUInt64).get ("M" ++ "i") = m.toUInt64 := State.get_set_self _ _ _
  have r1 : (τ.set ("M" ++ "i") m.toUInt64).arr "ek" = σ.arr "ek" := R
  have rB : (τ.set ("M" ++ "i") m.toUInt64).arr ("M" ++ "B") = τ.arr ("M" ++ "B") := rfl
  generalize τ.set ("M" ++ "i") m.toUInt64 = τ1 at g1 r1 rB
  have bS : Loc.base τ1 (⟨"ek", v ("M" ++ "i") * 384⟩ : Loc) = 384 * m :=
    base_mul384 τ1 "ek" _ m g1 (by omega)
  have bT : Loc.base τ1 (polyAt ("M" ++ "T") (v ("M" ++ "i"))) = 256 * m :=
    base_polyAt _ _ _ m g1 (by omega)
  obtain ⟨D1, D2, -, D4⟩ := run_decodeS_12 ("M" ++ "d") _ _ dN τ1 (by rw [bS]; omega)
    (by rw [bT]; omega) (by
      rw [bS]; intro j hj
      show (τ1.cell "ek" (384 * m + j)).toNat < 256
      rw [cell_of_arr r1]
      have := hB (384 * m + j) (by omega)
      rwa [Nat.zero_add] at this)
  rw [bS, bT] at D1
  rw [bT] at D2
  have g2 : (run (decodeS ("M" ++ "d") 12 ⟨"ek", v ("M" ++ "i") * 384⟩
      (polyAt ("M" ++ "T") (v ("M" ++ "i")))) τ1).get ("M" ++ "i") = m.toUInt64 :=
    (run_get_of_not_mem _ _ iD τ1).trans g1
  generalize run (decodeS ("M" ++ "d") 12 ⟨"ek", v ("M" ++ "i") * 384⟩
    (polyAt ("M" ++ "T") (v ("M" ++ "i")))) τ1 = τ2 at D1 D2 D4 g2
  have bT2 : Loc.base τ2 (polyAt ("M" ++ "T") (v ("M" ++ "i"))) = 256 * m :=
    base_polyAt _ _ _ m g2 (by omega)
  have bB2 : Loc.base τ2 (⟨"M" ++ "B", v ("M" ++ "i") * 384⟩ : Loc) = 384 * m :=
    base_mul384 τ2 _ _ m g2 (by omega)
  obtain ⟨E1, E2, E3, E4⟩ := run_encodeS_12 ("M" ++ "e") _ _ eN τ2 (by rw [bT2]; omega)
    (by rw [bB2]; omega) (by rw [bT2]; exact D2)
  rw [bB2, bT2] at E1
  rw [bB2] at E2 E3
  simp only [polyAt_arr] at D1 D2 D4 E1 E2 E3 E4
  rw [D1, bytesOf_of_arr r1] at E1
  generalize run (encodeS ("M" ++ "e") 12 (polyAt ("M" ++ "T") (v ("M" ++ "i")))
    ⟨"M" ++ "B", v ("M" ++ "i") * 384⟩) τ2 = τ3 at E1 E2 E3 E4
  refine ⟨by rw [E4 _ hBE.symm, D4 _ hTE.symm, r1], fun j hj => ?_⟩
  by_cases hjm : j < m
  · have hc : ∀ i < 384, τ3.cell ("M" ++ "B") (384 * j + i) = τ.cell ("M" ++ "B") (384 * j + i) :=
      fun i hi => by
        rw [E3 _ (Or.inl (by omega)), cell_of_arr (D4 _ hTB.symm), cell_of_arr rB]
    obtain ⟨I1, I2⟩ := I j hjm
    exact ⟨by rw [bytesOf_congr' hc, I1], fun i hi => by rw [hc i hi]; exact I2 i hi⟩
  · have : j = m := by omega
    subst this
    exact ⟨E1, E2⟩

/-- Section 7.2: on an encapsulation key of `384k + 32` bytes, `ekCheckProg` sets `Mok` to 1 if
the key passes `checkEncapsKey` and to 0 if not. -/
theorem run_ekCheckProg (p : Params) (hk : p.k ≤ 4) (ek : Bytes) (hek : ek.size = p.ekLen) :
    (run (ekCheckProg p) (progInputs [("ek", ek)])).get "Mok" =
      if checkEncapsKey p ek then 1 else 0 := by
  have hEL : p.ekLen = 384 * p.k + 32 := rfl
  have hnd : ([("ek", ek)].map Prod.fst).Nodup := by simp
  have bE := bytesOf_progInputs _ "ek" ek hnd (by simp)
  have iE := isBytes_progInputs _ "ek" ek hnd (by simp)
  rw [hek, hEL] at bE iE
  have hck : checkEncapsKey p ek =
      (encodeVec 12 (decodeVec 12 p.k (ek.extract 0 (384 * p.k))) ==
        ek.extract 0 (384 * p.k)) := by
    unfold checkEncapsKey
    rw [hek, beq_self_eq_true, Bool.true_and]
  rw [hck]
  generalize progInputs [("ek", ek)] = σ0 at bE iE
  have t : ek.extract 0 (384 * p.k) = bytesOf σ0 "ek" 0 (384 * p.k) := by
    rw [← bE]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) rfl (by omega)
  rw [t, ekCheckProg_eq, run_block_cons, run_block_cons, run_block_nil]
  obtain ⟨L1, L2⟩ := run_ekCheckLoop p.k hk σ0 (isBytes_sub0' iE 0 _ (by omega))
  generalize run (ekCheckLoop p.k) σ0 = τ at L1 L2
  rw [run_memEq _ _ _ _ _ (by omega)]
  have hB : IsBytes τ ("M" ++ "B") 0 (384 * p.k) := fun i hi => by
    have := (L2 (i / 384) (by omega)).2 (i % 384) (Nat.mod_lt _ (by decide))
    rwa [Nat.div_add_mod, ← Nat.zero_add i] at this
  have hE : IsBytes τ "ek" 0 (384 * p.k) := fun i hi => by
    rw [cell_of_arr L1]; exact iE i (by omega)
  have e384 : (32 * 12 : Nat) = 384 := rfl
  have dv := decodeVec_bytesOf σ0 "ek" 0 12 p.k (384 * p.k) (by omega)
  have ev := bytesOf_encodeVec τ ("M" ++ "B") 0 12
    (fun j => byteDecode 12 (bytesOf σ0 "ek" (0 + 32 * 12 * j) (32 * 12))) p.k (fun j hj => by
      rw [e384, Nat.zero_add]; exact (L2 j hj).1)
  rw [e384] at dv ev
  rw [dv, ← ev, bytesOf_of_arr L1.symm]
  apply ite_of_iff
  rw [beq_iff_eq, bytesOf_eq_iff τ _ _ 0 0 _ hB hE]
  simp only [Nat.zero_add]
  exact ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩

/-! ## The hash check (Section 7.3) -/

theorem dkCheckProg_eq (p : Params) : dkCheckProg p = block [
    sha3_256S ("M" ++ "H") ("M" ++ "HS") "dk" (cst (384 * p.k)) (384 * p.k + 32) ("M" ++ "h") 0,
    copyS ("M" ++ "c") ⟨"M" ++ "g", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩ 32,
    memEq ("M" ++ "q") "Mok" ("M" ++ "h") ("M" ++ "g") 32] := rfl

/-- Section 7.3: on a decapsulation key of `768k + 96` bytes, `dkCheckProg` sets `Mok` to 1 if
`H(dk[384k : 768k + 32]) = dk[768k + 32 : 768k + 64]` and to 0 if not. -/
theorem run_dkCheckProg (p : Params) (hk : p.k ≤ 4)
    (hS : SpongeNames ("M" ++ "H") ("M" ++ "HS") "dk" ("M" ++ "h") (cst (384 * p.k)) 0)
    (hC : CopyNames ("M" ++ "c") ⟨"M" ++ "g", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩)
    (dk : Bytes) (hdk : dk.size = p.dkLen) :
    (run (dkCheckProg p) (progInputs [("dk", dk)])).get "Mok" =
      if H (dk.extract (384 * p.k) (768 * p.k + 32)) = dk.extract (768 * p.k + 32) (768 * p.k + 64)
      then 1 else 0 := by
  have hDL : p.dkLen = 768 * p.k + 96 := rfl
  have hnd : ([("dk", dk)].map Prod.fst).Nodup := by simp
  have bD := bytesOf_progInputs _ "dk" dk hnd (by simp)
  have iD := isBytes_progInputs _ "dk" dk hnd (by simp)
  rw [hdk, hDL] at bD iD
  generalize progInputs [("dk", dk)] = σ0 at bD iD
  have x1 : dk.extract (384 * p.k) (768 * p.k + 32) = bytesOf σ0 "dk" (384 * p.k) (384 * p.k + 32) := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have x2 : dk.extract (768 * p.k + 32) (768 * p.k + 64) = bytesOf σ0 "dk" (768 * p.k + 32) 32 := by
    rw [← bD]; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  rw [x1, x2, dkCheckProg_eq, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  have e384 : (eval σ0 (cst (384 * p.k))).toNat = 384 * p.k := w_toNat _ (by omega)
  obtain ⟨H1, H2, -, H4, -⟩ := run_sha3_256S ("M" ++ "H") ("M" ++ "HS") "dk" (cst (384 * p.k))
    (384 * p.k + 32) ("M" ++ "h") 0 σ0 hS (by rw [e384]; omega) (by rw [eval_zero_toNat]; omega)
    (by omega) (by rw [e384]; exact isBytes_sub0' iD _ _ (by omega))
  rw [e384, eval_zero_toNat] at H1
  rw [eval_zero_toNat] at H2
  generalize run (sha3_256S ("M" ++ "H") ("M" ++ "HS") "dk" (cst (384 * p.k)) (384 * p.k + 32)
    ("M" ++ "h") 0) σ0 = σ1 at H1 H2 H4
  have d1 : σ1.arr "dk" = σ0.arr "dk" := H4 _ hS.inS hS.inOut hS.inRC
  have bC : Loc.base σ1 (⟨"dk", cst (768 * p.k + 32)⟩ : Loc) = 768 * p.k + 32 :=
    base_cst _ _ _ (by omega)
  obtain ⟨C1, -, -, C4⟩ := run_copyS ("M" ++ "c") ⟨"M" ++ "g", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩ 32
    hC σ1 (by rw [bC]; omega) (by rw [base_zero]; omega)
  rw [bC, base_zero] at C1
  generalize run (copyS ("M" ++ "c") ⟨"M" ++ "g", 0⟩ ⟨"dk", cst (768 * p.k + 32)⟩ 32) σ1 = σ2
    at C1 C4
  have h2 : σ2.arr ("M" ++ "h") = σ1.arr ("M" ++ "h") := C4 _ (by decide)
  have gB : IsBytes σ2 ("M" ++ "g") 0 32 := fun i hi => by
    rw [C1 i hi, cell_of_arr d1]
    have := iD (768 * p.k + 32 + i) (by omega)
    rwa [Nat.zero_add] at this
  have g : bytesOf σ2 ("M" ++ "g") 0 32 = bytesOf σ0 "dk" (768 * p.k + 32) 32 :=
    bytesOf_congr' (fun i hi => by rw [C1 i hi, cell_of_arr d1])
  rw [run_memEq _ _ _ _ _ (by omega)]
  unfold H
  apply ite_of_iff
  rw [← H1, ← g, ← bytesOf_of_arr h2, bytesOf_eq_iff σ2 _ _ 0 0 _ (isBytes_of_arr h2 H2) gB]
  simp only [Nat.zero_add]

end KemImpl.Correct.KPKE

namespace KemImpl.Correct
open CT KemSpec
open KemSpec.MLKEM (mlkem512 mlkem768 mlkem1024)

/-- Section 7.2 as a caller runs it: the type check on the length, then `ekCheckProg`, which
leaves its result in `Mok`. -/
def progCheckEk (p : MLKEM.Params) (ek : Bytes) : Bool :=
  ek.size == p.ekLen && (run (MLKEM.ekCheckProg p) (progInputs [("ek", ek)])).get "Mok" == 1

/-- Section 7.3 as a caller runs it: the type checks on the lengths of the ciphertext and the
decapsulation key, then `dkCheckProg`, which leaves its result in `Mok`. -/
def progCheckDk (p : MLKEM.Params) (dk c : Bytes) : Bool :=
  c.size == p.ctLen && dk.size == p.dkLen &&
    (run (MLKEM.dkCheckProg p) (progInputs [("dk", dk)])).get "Mok" == 1

/-- ML-KEM-512, -768 and -1024, FIPS 203 Section 7.2: on every encapsulation key of `384k + 32`
bytes, `ekCheckProg` sets `Mok` to 1 if the key passes `checkEncapsKey` (the modulus check) and
to 0 if it does not. -/
theorem mlkem_ekCheck (p : MLKEM.Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (ek : Bytes) (hek : ek.size = p.ekLen) :
    (run (MLKEM.ekCheckProg p) (progInputs [("ek", ek)])).get "Mok" =
      if MLKEM.checkEncapsKey p ek then 1 else 0 :=
  KPKE.run_ekCheckProg p (KPKE.paramsOK_of p hp).k4 ek hek

/-- ML-KEM-512, -768 and -1024, FIPS 203 Section 7.3: on every decapsulation key of `768k + 96`
bytes, `dkCheckProg` sets `Mok` to 1 if `H(dk[384k : 768k + 32]) = dk[768k + 32 : 768k + 64]`
(the hash check) and to 0 if not. -/
theorem mlkem_dkCheck (p : MLKEM.Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (dk : Bytes) (hdk : dk.size = p.dkLen) :
    (run (MLKEM.dkCheckProg p) (progInputs [("dk", dk)])).get "Mok" =
      if MLKEM.H (dk.extract (384 * p.k) (768 * p.k + 32)) =
          dk.extract (768 * p.k + 32) (768 * p.k + 64) then 1 else 0 := by
  have hS : Sponge.SpongeNames ("M" ++ "H") ("M" ++ "HS") "dk" ("M" ++ "h")
      (MLKEM.cst (384 * p.k)) 0 := by
    rcases hp with rfl | rfl | rfl <;> names_ok
  have hC : Codec.CopyNames ("M" ++ "c") ⟨"M" ++ "g", 0⟩ ⟨"dk", MLKEM.cst (768 * p.k + 32)⟩ := by
    rcases hp with rfl | rfl | rfl <;> names_ok
  exact KPKE.run_dkCheckProg p (KPKE.paramsOK_of p hp).k4 hS hC dk hdk

/-- ML-KEM-512, -768 and -1024: with the caller's type checks, the programs return what FIPS
203's input checks return, on every input: `checkEncapsKey` (Section 7.2) and
`checkDecapsInput` (Section 7.3). -/
theorem mlkem_inputChecks (p : MLKEM.Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    (∀ ek, progCheckEk p ek = MLKEM.checkEncapsKey p ek) ∧
    (∀ dk c, progCheckDk p dk c = MLKEM.checkDecapsInput p dk c) := by
  refine ⟨fun ek => ?_, fun dk c => ?_⟩
  · unfold progCheckEk
    by_cases h : ek.size = p.ekLen
    · rw [mlkem_ekCheck p hp ek h]
      cases MLKEM.checkEncapsKey p ek <;> simp [h] <;> decide
    · have hb : (ek.size == p.ekLen) = false := beq_eq_false_iff_ne.mpr h
      unfold MLKEM.checkEncapsKey
      simp only [hb, Bool.false_and]
  · unfold progCheckDk MLKEM.checkDecapsInput
    by_cases h : dk.size = p.dkLen
    · rw [mlkem_dkCheck p hp dk h]
      by_cases hh : MLKEM.H (dk.extract (384 * p.k) (768 * p.k + 32)) =
          dk.extract (768 * p.k + 32) (768 * p.k + 64)
      · simp [hh]
      · simp [hh]
    · have hb : (dk.size == p.dkLen) = false := beq_eq_false_iff_ne.mpr h
      simp only [hb, Bool.and_false, Bool.false_and]

end KemImpl.Correct
