import KemImpl.Correct.PreparedScan
import KemImpl.Correct.MLKEMEncapsPrepared
import KemImpl.XWingEncapsPrepared

/-!
# Encapsulation with a prepared key refines the specification

`progMLKEMEncPrepared p` and `progXWingEncPrepared` are `progMLKEM p` and `progXWing` with an
encapsulation that runs the sender's preparation program on the recipient's key, then the
prepared encapsulation on the key, the array the preparation left (`carryArrs`), fresh
temporaries and the randomness. Their key generation and decapsulation are the current ones.

- `mlkem_encaps_prepared_refines_prog` and `xwing_encaps_prepared_refines_prog` state that they
  agree with `progMLKEM p` and `progXWing` on the current domain, with no further condition. The
  encapsulation cases are proved through the specification: the prepared encapsulation computes
  `Encaps_internal` (`mlkem_encaps_prepared`, `xwing_encaps_prepared`), and so does the current
  one (`mlkem_encaps`, `xwing_encaps`). `mlkem_encaps_prepared_refines` and
  `xwing_encaps_prepared_refines` follow with `RefinesOn.trans` and `mlkem_refines`,
  `xwing_refines`.
- No store of the prepared encapsulation writes an array of the prepared key: `ek` and `Â` for
  ML-KEM (`MLKEM.ekKeyArrs`), `pk` and `Â` for X-Wing (`XWing.ekKeyArrs`).
  `mlkem512_encaps_prepared_keeps`, `mlkem768_encaps_prepared_keeps`,
  `mlkem1024_encaps_prepared_keeps` and `xwing_encaps_prepared_keeps` evaluate the write set
  `Stmt.wa` in the kernel, and `run_encapsPrepared_ekKeyArrs` and `exec_encapsPrepared_ekKeyArrs`
  give the arrays after a run.
- `encapsManyPrepared prog keep rnd ctLen σ rs` encapsulates once for each randomness in `rs`, in
  turn, as a sender who pays one recipient several times does with one prepared key. Each run
  starts from the arrays `keep` as the run before left them (the first run, as `σ` holds them),
  the randomness in `rnd`, every other array empty and every variable 0, as `scanPrepared` does
  for decapsulation (`KemImpl/Correct/PreparedScan.lean`); the theorems do not cover a run that
  keeps the other arrays or the variables. `encapsManyPrepared_eq`: if `prog` writes none of
  `keep`, each run returns what one run from `σ` returns. `mlkem_encaps_many_prepared` and
  `xwing_encaps_many_prepared` apply it to the key that `prepareEkProg` leaves (`mlkemPrepareEk`,
  `xwingPrepareEk`): each run returns what `progMLKEMEncPrepared p` or `progXWingEncPrepared`
  returns, on every input. `mlkem_encaps_many_prepared_refines_prog` and
  `xwing_encaps_many_prepared_refines_prog` give what the current encapsulation returns, and
  `mlkem_encaps_many_prepared_refines` and `xwing_encaps_many_prepared_refines` what the
  specification returns, on the current domain.
-/

namespace KemImpl.Correct
open CT KemSpec

/-- ML-KEM with a prepared encapsulation key. Encapsulation runs `prepareEkProg` on `ek`, then
`encapsPreparedProg` on `ek`, `m` and the matrix `prepareEkProg` left. Key generation and
decapsulation are `progMLKEM`'s. -/
def progMLKEMEncPrepared (p : MLKEM.Params) : DetKEM where
  keyGen := (progMLKEM p).keyGen
  encaps ek m :=
    let σ := run (MLKEM.encapsPreparedProg p)
      (carryArrs MLKEM.preparedArrs (run (MLKEM.prepareEkProg p) (progInputs [("ek", ek)]))
        (progInputs [("ek", ek), ("m", m)]))
    (progOutput σ "ss" 32, progOutput σ "ct" p.ctLen)
  decaps := (progMLKEM p).decaps

/-- X-Wing with a prepared encapsulation key. Encapsulation runs `prepareEkProg` on `pk`, then
`encapsPreparedProg` on `pk`, `eseed` and the matrix `prepareEkProg` left. Key generation and
decapsulation are `progXWing`'s. -/
def progXWingEncPrepared : DetKEM where
  keyGen := progXWing.keyGen
  encaps pk e :=
    let σ := run XWing.encapsPreparedProg
      (carryArrs XWing.preparedEkArrs (run XWing.prepareEkProg (progInputs [("pk", pk)]))
        (progInputs [("pk", pk), ("eseed", e)]))
    (progOutput σ "ss" 32, progOutput σ "ct" 1120)
  decaps := progXWing.decaps

end KemImpl.Correct

/-! ## ML-KEM -/

namespace KemImpl.Correct.KPKE
open CT KemSpec KemSpec.MLKEM
open KemImpl.MLKEM (Loc cst genMatrixS encapsPreparedProg preparedArrs sampleBlocks sampleFuel)
open KemImpl.Correct (bytesOf IsBytes IsCoeffs Loc.base GenMatrixOK progInputs progOutput
  progMLKEM progMLKEMEncPrepared carryArrs arr_carryArrs arr_progInputs bytesOf_progInputs
  isBytes_progInputs progOutput_eq)

/-- ML-KEM encapsulation with a prepared key agrees with `Encaps_internal`. -/
theorem mlkem_encaps_prepared (p : Params) (hp3 : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (hE : GenMatrixOK ("ME" ++ "a") p.k ("ME" ++ "A")) (ek m : Bytes) (hek : ek.size = p.ekLen)
    (hm : m.size = 32) (hd : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (ek.extract (384 * p.k) (384 * p.k + 32))) :
    (progMLKEMEncPrepared p).encaps ek m = (MLKEM.det p).encaps ek m := by
  have hp := paramsOK_of p hp3
  have hk4 := hp.k4
  have hcl := ctLen_le p hp
  have hnd := nodup2 "ek" "m" ek m (by decide)
  have be := bytesOf_progInputs _ "ek" ek hnd (by simp)
  have bm := bytesOf_progInputs _ "m" m hnd (by simp)
  have ie := isBytes_progInputs _ "ek" ek hnd (by simp)
  have im := isBytes_progInputs _ "m" m hnd (by simp)
  have hEL : p.ekLen = 384 * p.k + 32 := rfl
  rw [hek, hEL] at be ie
  rw [hm] at bm im
  have hE' : GenMatrixOK ("M" ++ "E" ++ "a") p.k ("M" ++ "E" ++ "A") := by
    rw [show ("M" ++ "E" ++ "a" : String) = "ME" ++ "a" by decide,
      show ("M" ++ "E" ++ "A" : String) = "ME" ++ "A" by decide]
    exact hE
  -- the input of the preparation holds the same `ek`
  have hnd1 : ([("ek", ek)].map Prod.fst).Nodup := by simp
  have eEi : (progInputs [("ek", ek)]).arr "ek" = (progInputs [("ek", ek), ("m", m)]).arr "ek" := by
    rw [arr_progInputs _ "ek" ek hnd1 (by simp), arr_progInputs _ "ek" ek hnd (by simp)]
  show (progOutput (run (encapsPreparedProg p) (carryArrs preparedArrs
      (run (genMatrixS ("M" ++ "E" ++ "a") p.k (Loc.plusN ⟨"ek", 0⟩ (384 * p.k)) ("M" ++ "E" ++ "A"))
        (progInputs [("ek", ek)])) (progInputs [("ek", ek), ("m", m)]))) "ss" 32,
    progOutput (run (encapsPreparedProg p) (carryArrs preparedArrs
      (run (genMatrixS ("M" ++ "E" ++ "a") p.k (Loc.plusN ⟨"ek", 0⟩ (384 * p.k)) ("M" ++ "E" ++ "A"))
        (progInputs [("ek", ek)])) (progInputs [("ek", ek), ("m", m)]))) "ct" p.ctLen) =
      encapsInternal p ek m
  generalize progInputs [("ek", ek), ("m", m)] = σi at be bm ie im eEi ⊢
  generalize progInputs [("ek", ek)] = σe at eEi ⊢
  have be' : bytesOf σi "ek" 0 (384 * p.k + 32) = ek := be
  have x4 : ek.extract (384 * p.k) (384 * p.k + 32) = bytesOf σi "ek" (0 + 384 * p.k) 32 := by
    rw [← be']; exact bytesOf_extract' _ _ _ _ _ _ _ _ (by omega) (by omega) rfl (by omega)
  -- the preparation: `Â` from `ρ = ek[384k : 384k + 32]`
  have hb : Loc.base σe (Loc.plusN ⟨"ek", 0⟩ (384 * p.k)) = 0 + 384 * p.k := by
    rw [base_plusN _ _ _ (by rw [base_zero]; omega), base_zero]
  have G := hE' (Loc.plusN ⟨"ek", 0⟩ (384 * p.k)) σe
    (by rcases hp3 with rfl | rfl | rfl <;> decide +kernel)
    (fun x hx => by rw [plusN_vars _ _ rfl] at hx; cases hx) (by rw [hb]; omega)
    (by rw [hb]; exact isBytes_of_arr eEi (isBytes_sub0' ie _ _ (by omega)))
    (by rw [hb]; simp only [loc_plusN_arr]; rw [bytesOf_of_arr eEi, ← x4]; exact hd)
  rw [hb] at G
  simp only [loc_plusN_arr] at G
  generalize run (genMatrixS ("M" ++ "E" ++ "a") p.k (Loc.plusN ⟨"ek", 0⟩ (384 * p.k))
    ("M" ++ "E" ++ "A")) σe = σp at G ⊢
  -- the state the prepared encapsulation starts from
  have aE : (carryArrs preparedArrs σp σi).arr "ek" = σi.arr "ek" := by
    rw [arr_carryArrs]; exact ite_eq_right (by decide)
  have aM : (carryArrs preparedArrs σp σi).arr "m" = σi.arr "m" := by
    rw [arr_carryArrs]; exact ite_eq_right (by decide)
  have aA : (carryArrs preparedArrs σp σi).arr ("M" ++ "E" ++ "A") = σp.arr ("M" ++ "E" ++ "A") := by
    rw [arr_carryArrs]; exact ite_eq_left (by decide)
  generalize carryArrs preparedArrs σp σi = σ0 at aE aM aA ⊢
  have eE0 : σ0.arr "ek" = σe.arr "ek" := aE.trans eEi.symm
  have R := run_encapsAS p hp "M" ⟨"ek", 0⟩ ⟨"m", 0⟩ ⟨"ct", 0⟩ ⟨"ss", 0⟩ (encapsNames_M p hp3)
    (by rcases hp3 with rfl | rfl | rfl <;> decide +kernel) σ0
    (by rw [base_zero]; omega) (by rw [base_zero]; omega) (by rw [base_zero]; omega)
    (by rw [base_zero]; omega) (isBytes_of_arr aE ie) (isBytes_of_arr aM im)
    (fun i hi j hj => by
      simp only [base_zero]
      rw [polyOf_of_arr aA, bytesOf_of_arr eE0]
      exact ⟨(G i hi j hj).1, isCoeffs_of_arr aA (G i hi j hj).2⟩)
  simp only [base_zero] at R
  rw [bytesOf_of_arr aE, bytesOf_of_arr aM, be', bm] at R
  show (progOutput (run (encapsPreparedProg p) σ0) "ss" 32,
    progOutput (run (encapsPreparedProg p) σ0) "ct" p.ctLen) = encapsInternal p ek m
  rw [progOutput_eq, progOutput_eq]
  exact Prod.ext R.1 R.2.1

end KemImpl.Correct.KPKE

/-! ## X-Wing -/

namespace KemImpl.Correct.XWingProof
open CT KemSpec KemImpl.MLKEM
open KemImpl.Correct (bytesOf IsBytes IsCoeffs polyOf Loc.base bytesOf_congr size_bytesOf
  GenMatrixOK progInputs progOutput progXWingEncPrepared carryArrs arr_carryArrs arr_progInputs
  bytesOf_progInputs isBytes_progInputs progOutput_eq)

/-- ML-KEM-768 encapsulation with `Â` given, as `encapsPreparedProg` runs it. -/
def enAS : Stmt :=
  encapsAS KemSpec.MLKEM.mlkem768 "Me" ⟨"pk", 0⟩ ⟨"eseed", 0⟩ ⟨"ct", 0⟩ ⟨"WssM", 0⟩

theorem encapsPreparedProg_eq :
    KemImpl.XWing.encapsPreparedProg = block [copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32,
    copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32, KemImpl.XWing.basePointS "Wbase",
    KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs", KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX",
    enAS, copyS "Wc" ⟨"ct", 1088⟩ ⟨"WctXs", 0⟩ 32,
    KemImpl.XWing.combinerS "WssM" "WssX" "WctXs" "WpkX" "ss"] := rfl

theorem prepareEkProg_eq : KemImpl.XWing.prepareEkProg =
    genMatrixS ("Me" ++ "E" ++ "a") KemSpec.MLKEM.mlkem768.k
      (Loc.plusN ⟨"pk", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) ("Me" ++ "E" ++ "A") := rfl

/-- What `enAS` computes, when `MeEA` holds `Â` for the `ρ` in `pk`. -/
theorem run_enAS (σ : State) (hpk : IsBytes σ "pk" 0 1184) (he : IsBytes σ "eseed" 0 32)
    (hA : ∀ i < KemSpec.MLKEM.mlkem768.k, ∀ j < KemSpec.MLKEM.mlkem768.k,
      polyOf σ ("Me" ++ "E" ++ "A") (256 * (KemSpec.MLKEM.mlkem768.k * i + j)) =
        KemSpec.MLKEM.sampleNTT (((bytesOf σ "pk" 1152 32).push j.toUInt8).push i.toUInt8) ∧
      IsCoeffs σ ("Me" ++ "E" ++ "A") (256 * (KemSpec.MLKEM.mlkem768.k * i + j))) :
    bytesOf (run enAS σ) "WssM" 0 32 = (KemSpec.MLKEM.encapsInternal KemSpec.MLKEM.mlkem768
      (bytesOf σ "pk" 0 1184) (bytesOf σ "eseed" 0 32)).1 ∧
    bytesOf (run enAS σ) "ct" 0 1088 = (KemSpec.MLKEM.encapsInternal KemSpec.MLKEM.mlkem768
      (bytesOf σ "pk" 0 1184) (bytesOf σ "eseed" 0 32)).2 ∧
    IsBytes (run enAS σ) "WssM" 0 32 ∧ IsBytes (run enAS σ) "ct" 0 1088 :=
  KPKE.run_encapsAS KemSpec.MLKEM.mlkem768 KPKE.paramsOK_768 "Me" ⟨"pk", 0⟩ ⟨"eseed", 0⟩ ⟨"ct", 0⟩
    ⟨"WssM", 0⟩ KPKE.encapsNames_Me (by decide +kernel) σ
    (by rw [KPKE.base_zero]; decide) (by rw [KPKE.base_zero]; decide)
    (by rw [KPKE.base_zero]; decide) (by rw [KPKE.base_zero]; decide) hpk he
    (fun i hi j hj => by rw [KPKE.base_zero]; exact hA i hi j hj)

/-- X-Wing encapsulation with a prepared key agrees with draft-06's `EncapsulateDerand`. -/
theorem xwing_encaps_prepared (pk e : Bytes) (hpk : pk.size = 1216) (he : e.size = 64)
    (hdom : (KemSpec.XWing.domain nbAll).encaps pk e) :
    progXWingEncPrepared.encaps pk e = KemSpec.XWing.det.encaps pk e := by
  have hG : GenMatrixOK ("Me" ++ "E" ++ "a") KemSpec.MLKEM.mlkem768.k ("Me" ++ "E" ++ "A") :=
    KPKE.genOK ("Me" ++ "E") KemSpec.MLKEM.mlkem768 KPKE.paramsOK_768
      (by (repeat' constructor) <;> decide +kernel)
  have nd : ([("pk", pk), ("eseed", e)].map Prod.fst).Nodup := by simp
  have bP := bytesOf_progInputs [("pk", pk), ("eseed", e)] "pk" pk nd (by simp)
  have iP := isBytes_progInputs [("pk", pk), ("eseed", e)] "pk" pk nd (by simp)
  have bE := bytesOf_progInputs [("pk", pk), ("eseed", e)] "eseed" e nd (by simp)
  have iE := isBytes_progInputs [("pk", pk), ("eseed", e)] "eseed" e nd (by simp)
  rw [hpk] at bP iP; rw [he] at bE iE
  have eP : (progInputs [("pk", pk)]).arr "pk" = (progInputs [("pk", pk), ("eseed", e)]).arr "pk" := by
    rw [arr_progInputs _ "pk" pk (nodup1 _ _) (by simp), arr_progInputs _ "pk" pk nd (by simp)]
  show (progOutput (run KemImpl.XWing.encapsPreparedProg (carryArrs KemImpl.XWing.preparedEkArrs
      (run KemImpl.XWing.prepareEkProg (progInputs [("pk", pk)])) (progInputs [("pk", pk), ("eseed", e)])))
      "ss" 32,
    progOutput (run KemImpl.XWing.encapsPreparedProg (carryArrs KemImpl.XWing.preparedEkArrs
      (run KemImpl.XWing.prepareEkProg (progInputs [("pk", pk)])) (progInputs [("pk", pk), ("eseed", e)])))
      "ct" 1120) =
    KemSpec.XWing.encapsulateDerand KemSpec.XWing.spec pk e
  rw [prepareEkProg_eq]
  generalize progInputs [("pk", pk), ("eseed", e)] = σi at bP iP bE iE eP ⊢
  generalize progInputs [("pk", pk)] = σe at eP ⊢
  -- the preparation: `Â` from `ρ = pk[1152 : 1184]`
  have hb : Loc.base σe (Loc.plusN ⟨"pk", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) = 1152 := by
    rw [KPKE.base_plusN _ _ _ (by rw [KPKE.base_zero]; decide), KPKE.base_zero]; rfl
  have G := hG (Loc.plusN ⟨"pk", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) σe (by decide +kernel)
    (fun x hx => by rw [KPKE.plusN_vars _ _ rfl] at hx; cases hx) (by rw [hb]; decide)
    (by rw [hb]; exact isBytes_of_arr eP (isBytes_sub0 iP 1152 32 (by decide)))
    (by
      rw [hb]; simp only [KPKE.loc_plusN_arr]
      rw [bytesOf_of_arr eP, bytesOf_sub0 bP 1152 32 (by decide)]
      exact hdom)
  rw [hb] at G
  simp only [KPKE.loc_plusN_arr] at G
  generalize run (genMatrixS ("Me" ++ "E" ++ "a") KemSpec.MLKEM.mlkem768.k
    (Loc.plusN ⟨"pk", 0⟩ (384 * KemSpec.MLKEM.mlkem768.k)) ("Me" ++ "E" ++ "A")) σe = σp at G ⊢
  -- the state the prepared encapsulation starts from
  have fA0 : (carryArrs KemImpl.XWing.preparedEkArrs σp σi).arr ("Me" ++ "E" ++ "A") =
      σp.arr ("Me" ++ "E" ++ "A") := by
    rw [arr_carryArrs]; exact ite_eq_left (by decide)
  have fP0 : (carryArrs KemImpl.XWing.preparedEkArrs σp σi).arr "pk" = σi.arr "pk" := by
    rw [arr_carryArrs]; exact ite_eq_right (by decide)
  have fE0 : (carryArrs KemImpl.XWing.preparedEkArrs σp σi).arr "eseed" = σi.arr "eseed" := by
    rw [arr_carryArrs]; exact ite_eq_right (by decide)
  generalize carryArrs KemImpl.XWing.preparedEkArrs σp σi = σ0 at fA0 fP0 fE0 ⊢
  have ePe : σ0.arr "pk" = σe.arr "pk" := fP0.trans eP.symm
  replace bP : bytesOf σ0 "pk" 0 1216 = pk := by rw [bytesOf_of_arr fP0]; exact bP
  replace iP : IsBytes σ0 "pk" 0 1216 := isBytes_of_arr fP0 iP
  replace bE : bytesOf σ0 "eseed" 0 64 = e := by rw [bytesOf_of_arr fE0]; exact bE
  replace iE : IsBytes σ0 "eseed" 0 64 := isBytes_of_arr fE0 iE
  rw [encapsPreparedProg_eq, run_block_cons, run_block_cons, run_block_cons, run_block_cons,
    run_block_cons, run_block_cons, run_block_cons, run_block_cons, run_block_nil]
  -- 1: WpkX := pk[1184 : 1216]
  have c1 : bytesOf (run (copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32) σ0) "WpkX" 0 32 = bytesOf σ0 "pk" 1184 32 ∧
      IsBytes (run (copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32) σ0) "WpkX" 0 32 ∧ _ ∧ _ :=
    copyC "Wq" "WpkX" "pk" 0 1184 32 (by decide) (by decide) (by decide) σ0
      (isBytes_sub0 iP 1184 32 (by decide))
  have k1 : ∀ a, a ≠ "WpkX" → (run (copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32) σ0).arr a = σ0.arr a := c1.2.2.2
  generalize run (copyS "Wq" ⟨"WpkX", 0⟩ ⟨"pk", 1184⟩ 32) σ0 = σ1 at c1 k1 ⊢
  -- 2: WekX := eseed[32 : 64]
  have c2 : bytesOf (run (copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32) σ1) "WekX" 0 32 = bytesOf σ1 "eseed" 32 32 ∧
      IsBytes (run (copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32) σ1) "WekX" 0 32 ∧ _ ∧ _ :=
    copyC "Wc" "WekX" "eseed" 0 32 32 (by decide) (by decide) (by decide) σ1
      (isBytes_of_arr (k1 _ (by decide)) (isBytes_sub0 iE 32 32 (by decide)))
  have k2 : ∀ a, a ≠ "WekX" → (run (copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32) σ1).arr a = σ1.arr a := c2.2.2.2
  generalize run (copyS "Wc" ⟨"WekX", 0⟩ ⟨"eseed", 32⟩ 32) σ1 = σ2 at c2 k2 ⊢
  -- 3: the base point
  have h3 := run_basePointS "Wbase" σ2
  have k3 : ∀ a, a ≠ "Wbase" → (run (KemImpl.XWing.basePointS "Wbase") σ2).arr a = σ2.arr a := h3.2.2.1
  generalize run (KemImpl.XWing.basePointS "Wbase") σ2 = σ3 at h3 k3 ⊢
  -- 4: ct_X := X25519(ek_X, 9)
  have x3 : IsBytes σ3 "WekX" 0 32 := isBytes_of_arr (k3 _ (by decide)) c2.2.1
  have h4 := X25519Proof.run_x25519 "Xe_" "WekX" "Wbase" "WctXs" (by names_ok) σ3 x3 h3.2.1
  have k4 : ∀ a, a ∉ (KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs").wa → (run (KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs") σ3).arr a = σ3.arr a :=
    fun a h => run_arr_of_not_mem _ a h σ3
  generalize run (KemImpl.X25519.x25519 "Xe_" "WekX" "Wbase" "WctXs") σ3 = σ4 at h4 k4 ⊢
  -- 5: ss_X := X25519(ek_X, pk_X)
  have x4 : IsBytes σ4 "WekX" 0 32 := isBytes_of_arr (k4 _ (by decide +kernel)) x3
  have p4 : IsBytes σ4 "WpkX" 0 32 :=
    isBytes_of_arr (k4 _ (by decide +kernel)) (isBytes_of_arr (k3 _ (by decide))
      (isBytes_of_arr (k2 _ (by decide)) c1.2.1))
  have h5 := X25519Proof.run_x25519 "Xs_" "WekX" "WpkX" "WssX" (by names_ok) σ4 x4 p4
  have k5 : ∀ a, a ∉ (KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX").wa → (run (KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX") σ4).arr a = σ4.arr a :=
    fun a h => run_arr_of_not_mem _ a h σ4
  generalize run (KemImpl.X25519.x25519 "Xs_" "WekX" "WpkX" "WssX") σ4 = σ5 at h5 k5 ⊢
  -- the inputs and the prepared matrix are still in place
  have fP : σ5.arr "pk" = σ0.arr "pk" := by
    rw [k5 _ (by decide +kernel), k4 _ (by decide +kernel), k3 _ (by decide), k2 _ (by decide),
      k1 _ (by decide)]
  have fE : σ5.arr "eseed" = σ0.arr "eseed" := by
    rw [k5 _ (by decide +kernel), k4 _ (by decide +kernel), k3 _ (by decide), k2 _ (by decide),
      k1 _ (by decide)]
  have fA : σ5.arr ("Me" ++ "E" ++ "A") = σp.arr ("Me" ++ "E" ++ "A") := by
    rw [k5 _ (by decide +kernel), k4 _ (by decide +kernel), k3 _ (by decide), k2 _ (by decide),
      k1 _ (by decide), fA0]
  -- 6: (ss_M, ct_M) := ML-KEM-768.Encaps_internal(pk_M, eseed[0 : 32]), with `Â` from the
  -- prepared key
  have bPM : bytesOf σ5 "pk" 0 1184 = pk.slice 0 1184 := by
    rw [bytesOf_of_arr fP]; exact bytesOf_sub0 bP 0 1184 (by decide)
  have bEM : bytesOf σ5 "eseed" 0 32 = e.slice 0 32 := by
    rw [bytesOf_of_arr fE]; exact bytesOf_sub0 bE 0 32 (by decide)
  have h6 := run_enAS σ5 (isBytes_of_arr fP (isBytes_prefix iP 1184 (by decide)))
    (isBytes_of_arr fE (isBytes_prefix iE 32 (by decide)))
    (fun i hi j hj => by
      rw [KPKE.polyOf_of_arr fA, bytesOf_of_arr (fP.trans ePe)]
      exact ⟨(G i hi j hj).1, KPKE.isCoeffs_of_arr fA (G i hi j hj).2⟩)
  rw [bPM, bEM] at h6
  have k6 : ∀ a, a ∉ enAS.wa → (run enAS σ5).arr a = σ5.arr a :=
    fun a h => run_arr_of_not_mem _ a h σ5
  generalize run enAS σ5 = σ6 at h6 k6 ⊢
  -- 7: ct[1088 : 1120] := ct_X
  have fC6 : σ6.arr "WctXs" = σ4.arr "WctXs" := by
    rw [k6 _ (by decide +kernel), k5 _ (by decide +kernel)]
  have c7 := copyC "Wc" "ct" "WctXs" 1088 0 32 (by decide) (by decide) (by decide) σ6
    (isBytes_of_arr fC6 h4.2.1)
  generalize run (copyS "Wc" ⟨"ct", 1088⟩ ⟨"WctXs", 0⟩ 32) σ6 = σ7 at c7 ⊢
  have k7 : ∀ a, a ≠ "ct" → σ7.arr a = σ6.arr a := c7.2.2.2
  -- 8: ss := Combiner(ss_M, ss_X, ct_X, pk_X)
  have fM : σ7.arr "WssM" = σ6.arr "WssM" := k7 _ (by decide)
  have fX : σ7.arr "WssX" = σ5.arr "WssX" := by rw [k7 _ (by decide), k6 _ (by decide +kernel)]
  have fC : σ7.arr "WctXs" = σ4.arr "WctXs" := by rw [k7 _ (by decide), fC6]
  have fK : σ7.arr "WpkX" = σ4.arr "WpkX" := by
    rw [k7 _ (by decide), k6 _ (by decide +kernel), k5 _ (by decide +kernel)]
  have h8 := run_combinerS "WssM" "WssX" "WctXs" "WpkX" "ss" (by names_ok) σ7
    (isBytes_of_arr fM h6.2.2.1) (isBytes_of_arr fX h5.2.1) (isBytes_of_arr fC h4.2.1)
    (isBytes_of_arr fK p4)
  generalize run (KemImpl.XWing.combinerS "WssM" "WssX" "WctXs" "WpkX" "ss") σ7 = σ8 at h8 ⊢
  have k8 : σ8.arr "ct" = σ7.arr "ct" := h8.2.2 _ (by decide) (by decide) (by decide) (by decide)
  -- the values
  have vEk3 : bytesOf σ3 "WekX" 0 32 = e.slice 32 32 := by
    rw [bytesOf_of_arr (k3 _ (by decide)), c2.1, bytesOf_of_arr (k1 _ (by decide))]
    exact bytesOf_sub0 bE 32 32 (by decide)
  have vEk4 : bytesOf σ4 "WekX" 0 32 = e.slice 32 32 := by
    rw [bytesOf_of_arr (k4 _ (by decide +kernel))]; exact vEk3
  have vPk4 : bytesOf σ4 "WpkX" 0 32 = pk.slice 1184 32 := by
    rw [bytesOf_of_arr (k4 _ (by decide +kernel)), bytesOf_of_arr (k3 _ (by decide)),
      bytesOf_of_arr (k2 _ (by decide)), c1.1]
    exact bytesOf_sub0 bP 1184 32 (by decide)
  have e1 : bytesOf σ7 "ct" 0 1120 = bytesOf σ7 "ct" 0 1088 ++ bytesOf σ7 "ct" 1088 32 :=
    bytesOf_append σ7 "ct" 0 1088 32
  have p1 : bytesOf σ7 "ct" 0 1088 = bytesOf σ6 "ct" 0 1088 :=
    bytesOf_congr _ _ _ _ _ _ _ (fun i hi => c7.2.2.1 _ (Or.inl (by omega)))
  rw [progOutput_eq, progOutput_eq, h8.1, bytesOf_of_arr k8, e1, p1, c7.1]
  rw [bytesOf_of_arr fM, bytesOf_of_arr fX, bytesOf_of_arr fC, bytesOf_of_arr fK,
    bytesOf_of_arr fC6, h6.1, h6.2.1, h5.1, h4.1, vEk4, vPk4, vEk3, h3.1]
  rfl

end KemImpl.Correct.XWingProof

/-! ## Refinement -/

namespace KemImpl.Correct
open KemImpl.MLKEM (sampleBlocks sampleFuel)
open KemSpec.MLKEM (mlkem512 mlkem768 mlkem1024)

/-- ML-KEM-512, -768 and -1024 with a prepared encapsulation key agree with the current programs
(`progMLKEM`) on the current domain. -/
theorem mlkem_encaps_prepared_refines_prog (p : KemSpec.MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    KemSpec.RefinesOn (KemSpec.MLKEM.sizes p) (KemSpec.MLKEM.domain p (sampleBlocks + sampleFuel))
      (progMLKEMEncPrepared p) (progMLKEM p) where
  keyGen _ _ _ := rfl
  encaps ek m hek hm hd :=
    have hE := KPKE.genOK "ME" p (KPKE.paramsOK_of p hp) (by (repeat' constructor) <;> decide +kernel)
    (KPKE.mlkem_encaps_prepared p hp hE ek m hek hm hd).trans
      (KPKE.mlkem_encaps p hp hE ek m hek hm hd).symm
  decaps _ _ _ _ _ := rfl

/-- ML-KEM-512, -768 and -1024 with a prepared encapsulation key refine FIPS 203's
`KeyGen_internal`, `Encaps_internal` and `Decaps_internal` on the domain of `mlkem_refines`. -/
theorem mlkem_encaps_prepared_refines (p : KemSpec.MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    KemSpec.RefinesOn (KemSpec.MLKEM.sizes p) (KemSpec.MLKEM.domain p (sampleBlocks + sampleFuel))
      (progMLKEMEncPrepared p) (KemSpec.MLKEM.det p) :=
  (mlkem_encaps_prepared_refines_prog p hp).trans (mlkem_refines p hp)

/-- X-Wing with a prepared encapsulation key agrees with the current programs (`progXWing`) on
the current domain. -/
theorem xwing_encaps_prepared_refines_prog :
    KemSpec.RefinesOn KemSpec.XWing.sizes (KemSpec.XWing.domain (sampleBlocks + sampleFuel))
      progXWingEncPrepared progXWing where
  keyGen _ _ _ := rfl
  encaps pk e hs he hd :=
    (XWingProof.xwing_encaps_prepared pk e hs he hd).trans
      (XWingProof.xwing_encaps KPKE.encapsC pk e hs he hd).symm
  decaps _ _ _ _ _ := rfl

/-- X-Wing with a prepared encapsulation key refines draft-06's X-Wing on the domain of
`xwing_refines`. -/
theorem xwing_encaps_prepared_refines :
    KemSpec.RefinesOn KemSpec.XWing.sizes (KemSpec.XWing.domain (sampleBlocks + sampleFuel))
      progXWingEncPrepared KemSpec.XWing.det :=
  xwing_encaps_prepared_refines_prog.trans xwing_refines

end KemImpl.Correct

/-! ## The prepared encapsulation writes no array of the prepared key -/

namespace KemImpl.MLKEM
open CT KemSpec.MLKEM

theorem mlkem512_encaps_prepared_keeps :
    ∀ a ∈ ekKeyArrs, a ∉ (encapsPreparedProg mlkem512).wa := by
  decide +kernel
theorem mlkem768_encaps_prepared_keeps :
    ∀ a ∈ ekKeyArrs, a ∉ (encapsPreparedProg mlkem768).wa := by
  decide +kernel
theorem mlkem1024_encaps_prepared_keeps :
    ∀ a ∈ ekKeyArrs, a ∉ (encapsPreparedProg mlkem1024).wa := by
  decide +kernel

theorem encapsPrepared_keeps (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (a : Arr) (ha : a ∈ ekKeyArrs) : a ∉ (encapsPreparedProg p).wa := by
  rcases hp with rfl | rfl | rfl
  · exact mlkem512_encaps_prepared_keeps a ha
  · exact mlkem768_encaps_prepared_keeps a ha
  · exact mlkem1024_encaps_prepared_keeps a ha

/-- ML-KEM-512, -768 and -1024: the prepared encapsulation leaves `ek` and `Â` as they were. -/
theorem run_encapsPrepared_ekKeyArrs (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (a : Arr) (ha : a ∈ ekKeyArrs) (σ : State) : (run (encapsPreparedProg p) σ).arr a = σ.arr a :=
  run_arr_of_not_mem _ a (encapsPrepared_keeps p hp a ha) σ

/-- `run_encapsPrepared_ekKeyArrs` for `exec`, the semantics of the constant-time theorems. -/
theorem exec_encapsPrepared_ekKeyArrs (lk : LeakModel) (p : Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) (a : Arr) (ha : a ∈ ekKeyArrs) (σ : State) :
    (exec lk (encapsPreparedProg p) σ).1.arr a = σ.arr a :=
  exec_arr_of_not_mem lk _ a (encapsPrepared_keeps p hp a ha) σ

end KemImpl.MLKEM

namespace KemImpl.XWing
open CT

theorem xwing_encaps_prepared_keeps : ∀ a ∈ ekKeyArrs, a ∉ encapsPreparedProg.wa := by
  decide +kernel

/-- X-Wing: the prepared encapsulation leaves `pk` and `Â` as they were. -/
theorem run_encapsPrepared_ekKeyArrs (a : Arr) (ha : a ∈ ekKeyArrs) (σ : State) :
    (run encapsPreparedProg σ).arr a = σ.arr a :=
  run_arr_of_not_mem _ a (xwing_encaps_prepared_keeps a ha) σ

/-- `run_encapsPrepared_ekKeyArrs` for `exec`. -/
theorem exec_encapsPrepared_ekKeyArrs (lk : LeakModel) (a : Arr) (ha : a ∈ ekKeyArrs)
    (σ : State) : (exec lk encapsPreparedProg σ).1.arr a = σ.arr a :=
  exec_arr_of_not_mem lk _ a (xwing_encaps_prepared_keeps a ha) σ

end KemImpl.XWing

/-! ## Many payments to one recipient -/

namespace KemImpl.Correct
open CT KemSpec
open KemImpl.MLKEM (sampleBlocks sampleFuel)
open KemSpec.MLKEM (mlkem512 mlkem768 mlkem1024)

/-- A sender that encapsulates to one recipient once for each randomness in `rs`, in turn, with
one prepared key, as the crate's `encaps_prepared_derand` does: each run of `prog` starts from the
arrays `keep` as the run before left them (the first run, as `σ` holds them), the randomness in
`rnd`, every other array empty and every variable 0, and returns the first 32 bytes of `ss` and
the first `ctLen` bytes of `ct`. -/
def encapsManyPrepared (prog : Stmt) (keep : List Arr) (rnd : Arr) (ctLen : Nat) (σ : State) :
    List Bytes → List (Bytes × Bytes)
  | [] => []
  | r :: rs =>
    let τ := run prog (carryArrs keep σ (progInputs [(rnd, r)]))
    (progOutput τ "ss" 32, progOutput τ "ct" ctLen) :: encapsManyPrepared prog keep rnd ctLen τ rs

/-- If `prog` writes none of the arrays `keep`, every run of `encapsManyPrepared` starts from the
arrays `keep` as `σ` holds them, so it returns what one run from `σ` returns. -/
theorem encapsManyPrepared_eq (prog : Stmt) (keep : List Arr) (rnd : Arr) (ctLen : Nat)
    (hk : ∀ a ∈ keep, a ∉ prog.wa) (σ : State) (rs : List Bytes) :
    encapsManyPrepared prog keep rnd ctLen σ rs = rs.map fun r =>
      (progOutput (run prog (carryArrs keep σ (progInputs [(rnd, r)]))) "ss" 32,
       progOutput (run prog (carryArrs keep σ (progInputs [(rnd, r)]))) "ct" ctLen) := by
  suffices h : ∀ σ', (∀ a ∈ keep, σ'.arr a = σ.arr a) → encapsManyPrepared prog keep rnd ctLen σ' rs =
      rs.map fun r =>
        (progOutput (run prog (carryArrs keep σ (progInputs [(rnd, r)]))) "ss" 32,
         progOutput (run prog (carryArrs keep σ (progInputs [(rnd, r)]))) "ct" ctLen) from
    h σ (fun _ _ => rfl)
  induction rs with
  | nil => intro _ _; rfl
  | cons r rs ih =>
    intro σ' h'
    simp only [encapsManyPrepared, List.map_cons]
    rw [carryArrs_congr keep σ' σ h']
    refine congrArg _ (ih _ (fun a ha => ?_))
    rw [run_arr_of_not_mem prog a (hk a ha), arr_carryArrs, ite_eq_left ha]

/-- The prepared key `pre`'s arrays and the key `key`, carried into a state that holds the
randomness `rnd`, give a state that agrees on every name with the one where the inputs hold the
key and the randomness and `pre`'s arrays are carried. -/
theorem carryKey_agree (pre : List Arr) (key rnd : Arr) (hkr : key ≠ rnd) (σp : State)
    (k r : Bytes) :
    (carryArrs (key :: pre) (carryArrs pre σp (progInputs [(key, k)])) (progInputs [(rnd, r)])).Agree
      (carryArrs pre σp (progInputs [(key, k), (rnd, r)])) := by
  refine ⟨fun x => by
    rw [get_carryArrs, get_carryArrs, get_progInputs, get_progInputs], fun a => ?_⟩
  have n2 : ([(key, k), (rnd, r)].map Prod.fst).Nodup := by simp [hkr]
  have n1k : ([(key, k)].map Prod.fst).Nodup := by simp
  have n1r : ([(rnd, r)].map Prod.fst).Nodup := by simp
  rw [arr_carryArrs (key :: pre) _ a, arr_carryArrs pre σp a (progInputs [(key, k), (rnd, r)])]
  by_cases hA : a ∈ pre
  · rw [ite_eq_left (List.mem_cons_of_mem _ hA), arr_carryArrs pre σp a, ite_eq_left hA, ite_eq_left hA]
  · rw [ite_eq_right hA]
    by_cases hK : a = key
    · subst hK
      rw [ite_eq_left List.mem_cons_self, arr_carryArrs pre σp a, ite_eq_right hA,
        arr_progInputs _ _ k n1k (by simp), arr_progInputs _ _ k n2 (by simp)]
    · have hK' : a ∉ key :: pre := by simp [hK, hA]
      rw [ite_eq_right hK']
      by_cases hR : a = rnd
      · subst hR
        rw [arr_progInputs _ _ r n1r (by simp), arr_progInputs _ _ r n2 (by simp)]
      · rw [arr_progInputs_not_mem _ a (by simp [hR]),
          arr_progInputs_not_mem _ a (by simp [hK, hR])]

/-! ### ML-KEM -/

/-- The prepared encapsulation key as a state, as the crate's `prepare_ek` builds it: `ek`, and
`Â` in `MEA`, from `prepareEkProg p` on that `ek`. -/
def mlkemPrepareEk (p : MLKEM.Params) (ek : Bytes) : State :=
  carryArrs MLKEM.preparedArrs (run (MLKEM.prepareEkProg p) (progInputs [("ek", ek)]))
    (progInputs [("ek", ek)])

/-- ML-KEM-512, -768 and -1024: encapsulating once for each randomness in turn with one prepared
key returns, for each, what encapsulation with a freshly prepared key returns. -/
theorem mlkem_encaps_many_prepared (p : MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) (ek : Bytes) (ms : List Bytes) :
    encapsManyPrepared (MLKEM.encapsPreparedProg p) MLKEM.ekKeyArrs "m" p.ctLen
      (mlkemPrepareEk p ek) ms = ms.map ((progMLKEMEncPrepared p).encaps ek) := by
  rw [encapsManyPrepared_eq _ _ _ _ (MLKEM.encapsPrepared_keeps p hp)]
  refine List.map_congr_left fun m _ => ?_
  have h := run_agree (MLKEM.encapsPreparedProg p) _ _
    (carryKey_agree MLKEM.preparedArrs "ek" "m" (by decide)
      (run (MLKEM.prepareEkProg p) (progInputs [("ek", ek)])) ek m)
  exact Prod.ext (progOutput_agree h "ss" 32) (progOutput_agree h "ct" p.ctLen)

/-- On the current domain, each encapsulation with one prepared key returns what the current
encapsulation (`progMLKEM p`) returns. -/
theorem mlkem_encaps_many_prepared_refines_prog (p : MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) (ek : Bytes) (ms : List Bytes)
    (hek : ek.size = (MLKEM.sizes p).ek) (hm : ∀ m ∈ ms, m.size = (MLKEM.sizes p).encCoins)
    (hd : ∀ m ∈ ms, (MLKEM.domain p (sampleBlocks + sampleFuel)).encaps ek m) :
    encapsManyPrepared (MLKEM.encapsPreparedProg p) MLKEM.ekKeyArrs "m" p.ctLen
      (mlkemPrepareEk p ek) ms = ms.map ((progMLKEM p).encaps ek) := by
  rw [mlkem_encaps_many_prepared p hp]
  exact List.map_congr_left fun m h =>
    (mlkem_encaps_prepared_refines_prog p hp).encaps ek m hek (hm m h) (hd m h)

/-- On the current domain, each encapsulation with one prepared key returns FIPS 203's
`Encaps_internal` (`MLKEM.det p`). -/
theorem mlkem_encaps_many_prepared_refines (p : MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) (ek : Bytes) (ms : List Bytes)
    (hek : ek.size = (MLKEM.sizes p).ek) (hm : ∀ m ∈ ms, m.size = (MLKEM.sizes p).encCoins)
    (hd : ∀ m ∈ ms, (MLKEM.domain p (sampleBlocks + sampleFuel)).encaps ek m) :
    encapsManyPrepared (MLKEM.encapsPreparedProg p) MLKEM.ekKeyArrs "m" p.ctLen
      (mlkemPrepareEk p ek) ms = ms.map ((MLKEM.det p).encaps ek) := by
  rw [mlkem_encaps_many_prepared p hp]
  exact List.map_congr_left fun m h =>
    (mlkem_encaps_prepared_refines p hp).encaps ek m hek (hm m h) (hd m h)

/-! ### X-Wing -/

/-- The prepared X-Wing encapsulation key as a state, as the crate's `prepare_ek` builds it:
`pk`, and `Â` in `MeEA`, from `prepareEkProg` on that `pk`. -/
def xwingPrepareEk (pk : Bytes) : State :=
  carryArrs XWing.preparedEkArrs (run XWing.prepareEkProg (progInputs [("pk", pk)]))
    (progInputs [("pk", pk)])

/-- X-Wing: encapsulating once for each `eseed` in turn with one prepared key returns, for each,
what encapsulation with a freshly prepared key returns. -/
theorem xwing_encaps_many_prepared (pk : Bytes) (es : List Bytes) :
    encapsManyPrepared XWing.encapsPreparedProg XWing.ekKeyArrs "eseed" 1120 (xwingPrepareEk pk) es =
      es.map (progXWingEncPrepared.encaps pk) := by
  rw [encapsManyPrepared_eq _ _ _ _ XWing.xwing_encaps_prepared_keeps]
  refine List.map_congr_left fun e _ => ?_
  have h := run_agree XWing.encapsPreparedProg _ _
    (carryKey_agree XWing.preparedEkArrs "pk" "eseed" (by decide)
      (run XWing.prepareEkProg (progInputs [("pk", pk)])) pk e)
  exact Prod.ext (progOutput_agree h "ss" 32) (progOutput_agree h "ct" 1120)

/-- On the current domain, each encapsulation with one prepared key returns what the current
encapsulation (`progXWing`) returns. -/
theorem xwing_encaps_many_prepared_refines_prog (pk : Bytes) (es : List Bytes)
    (hs : pk.size = XWing.sizes.ek) (he : ∀ e ∈ es, e.size = XWing.sizes.encCoins)
    (hd : ∀ e ∈ es, (XWing.domain (sampleBlocks + sampleFuel)).encaps pk e) :
    encapsManyPrepared XWing.encapsPreparedProg XWing.ekKeyArrs "eseed" 1120 (xwingPrepareEk pk) es =
      es.map (progXWing.encaps pk) := by
  rw [xwing_encaps_many_prepared]
  exact List.map_congr_left fun e h =>
    xwing_encaps_prepared_refines_prog.encaps pk e hs (he e h) (hd e h)

/-- On the current domain, each encapsulation with one prepared key returns draft-06's
`EncapsulateDerand` (`XWing.det`). -/
theorem xwing_encaps_many_prepared_refines (pk : Bytes) (es : List Bytes)
    (hs : pk.size = XWing.sizes.ek) (he : ∀ e ∈ es, e.size = XWing.sizes.encCoins)
    (hd : ∀ e ∈ es, (XWing.domain (sampleBlocks + sampleFuel)).encaps pk e) :
    encapsManyPrepared XWing.encapsPreparedProg XWing.ekKeyArrs "eseed" 1120 (xwingPrepareEk pk) es =
      es.map (XWing.det.encaps pk) := by
  rw [xwing_encaps_many_prepared]
  exact List.map_congr_left fun e h =>
    xwing_encaps_prepared_refines.encaps pk e hs (he e h) (hd e h)

end KemImpl.Correct
